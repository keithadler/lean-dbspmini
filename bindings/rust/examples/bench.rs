//! Revenue per region with one order changed: the engine against plain Rust.
use dbspmini::{query, row, Change, Live, Value};
use std::{collections::HashMap, hint::black_box, time::Instant};

const QUERY: &str = query! {
    orders(customer: int, id: int, amount: int);
    customers(customer: int, region: int);
    => orders.join(customers, customer).sum([region], amount, revenue)
};

fn main() {
    println!("| orders | engine update | hand update | engine load | hand recompute |");
    println!("|---:|---:|---:|---:|---:|");
    for n in [1_000i64, 10_000, 100_000, 1_000_000] {
        let orders: Vec<_> = (0..n).map(|i| (i * 7919 % (n / 10), i, i % 100)).collect();
        let customers: Vec<_> = (0..n / 10).map(|c| (c, c % 50)).collect();
        let mut live = Live::open(QUERY).unwrap();
        let t = Instant::now();
        let mut c = Change::new();
        for &(k, i, a) in &orders {
            c.insert("orders", row![k, i, a]);
        }
        for &(k, r) in &customers {
            c.insert("customers", row![k, r]);
        }
        live.push(&c).unwrap();
        let load = t.elapsed();
        let t = Instant::now();
        let region: HashMap<_, _> = customers.iter().copied().collect();
        let mut total = HashMap::new();
        for (k, _, a) in &orders {
            if let Some(r) = region.get(k) {
                *total.entry(*r).or_insert(0i64) += a;
            }
        }
        let hand = t.elapsed();
        let updates = 10_000;
        let t = Instant::now();
        for j in 0..updates {
            let ((k, i, a), v) = (orders[(j % n) as usize], j / n);
            c.clear();
            c.delete("orders", row![k, i, a + v])
                .insert("orders", row![k, i, a + v + 1]);
            live.push(&c).unwrap();
        }
        let one = t.elapsed() / updates as u32;
        // Specialized baseline: same order replacements, known old amounts,
        // fixed customers, and no need to maintain a general join index.
        let t = Instant::now();
        for j in 0..updates {
            let ((k, _, a), v) = (orders[(j % n) as usize], j / n);
            let (key, old, new) = black_box((k, a + v, a + v + 1));
            let r = region[&key];
            let value = total.get_mut(&r).unwrap();
            let before = *value;
            *value += new - old;
            black_box(((r, before, -1), (r, *value, 1)));
        }
        let incremental = t.elapsed().as_secs_f64() * 1e9 / updates as f64;
        // Check every region, not just the grand total.
        for row in live.rows() {
            assert_eq!(row.count(), Some(1));
            let [Value::Int(r), Value::Int(v)] = row.values.as_slice() else {
                panic!("unexpected result: {row:?}");
            };
            assert_eq!(total.remove(r), Some(*v));
        }
        assert!(total.is_empty());
        println!(
            "| {n} | {:.1} µs | {:.1} ns | {:.1} ms | {:.2} ms |",
            one.as_nanos() as f64 / 1e3,
            incremental,
            load.as_secs_f64() * 1e3,
            hand.as_secs_f64() * 1e3
        );
    }
}
