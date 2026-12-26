//! How much work gets done when several threads each run their own query.
use dbspmini::{row, Change, Live};
use std::{sync::Barrier, time::Instant};

const QUERY: &str = "(query (tables (table orders (customer int) (id int) (amount int))
    (table customers (customer int) (region int)))
  (sum (join (table orders) (table customers) (customer customer)) (region) amount revenue))";
const ORDERS: i64 = 100_000;
const CHANGES: i64 = 100_000;

fn main() {
    println!("| threads | changes per second | loads per second |");
    println!("|---:|---:|---:|");
    for threads in [1usize, 2, 4, 8] {
        let (ready, loaded, done) = (Barrier::new(threads + 1), Barrier::new(threads + 1), Barrier::new(threads + 1));
        let (mut load, mut change) = (0.0, 0.0);
        std::thread::scope(|s| {
            for _ in 0..threads {
                s.spawn(|| {
                    let mut c = Change::new();
                    for i in 0..ORDERS {
                        c.insert("orders", row![i % (ORDERS / 10), i, i % 100]);
                    }
                    for k in 0..ORDERS / 10 {
                        c.insert("customers", row![k, k % 50]);
                    }
                    let mut live = Live::open(QUERY).unwrap();
                    ready.wait();
                    live.push(&c).unwrap();
                    loaded.wait();
                    for j in 0..CHANGES {
                        let (k, a) = (j % (ORDERS / 10), j % 100);
                        c.clear();
                        c.delete("orders", row![k, j, a]).insert("orders", row![k, j, a + 1]);
                        live.push(&c).unwrap();
                    }
                    done.wait();
                });
            }
            ready.wait();
            let t = Instant::now();
            loaded.wait();
            load = t.elapsed().as_secs_f64();
            let t = Instant::now();
            done.wait();
            change = t.elapsed().as_secs_f64();
        });
        let n = threads as f64;
        println!("| {threads} | {:.0} | {:.1} |", n * CHANGES as f64 / change, n / load);
    }
}
