//! Revenue per region with one order changed: the engine against plain Rust.
use dbspmini::{row, Change, Live, Value};
use std::{collections::HashMap, time::Instant};

const QUERY: &str = "(query (tables (table orders (customer int) (id int) (amount int))
    (table customers (customer int) (region int)))
  (sum (join (table orders) (table customers) (customer customer)) (region) amount revenue))";

fn main() {
    println!("| orders | one change | first load | plain Rust, from scratch |");
    println!("|---:|---:|---:|---:|");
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
            c.delete("orders", row![k, i, a + v]).insert("orders", row![k, i, a + v + 1]);
            live.push(&c).unwrap();
        }
        let one = t.elapsed() / updates as u32;
        let sum: i64 = live.rows().iter().map(|r| match r.values[1] {
            Value::Int(v) => v,
            _ => unreachable!(),
        }).sum();
        assert_eq!(sum, total.values().sum::<i64>() + updates);
        println!("| {n} | {:.1} µs | {:.1} ms | {:.2} ms |", one.as_nanos() as f64 / 1e3,
            load.as_secs_f64() * 1e3, hand.as_secs_f64() * 1e3);
    }
}
