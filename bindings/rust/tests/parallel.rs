//! Queries used at the same time. One test, so that the engine's very first use in
//! the process, when it builds its constants, is by many threads at once.

use dbspmini::{row, Change, Live};
use std::sync::atomic::{AtomicBool, Ordering::SeqCst};
use std::sync::Barrier;
use std::time::{Duration, Instant};

const ORDERS: &str = "(query (tables (table t (k str) (v int))) (sum (table t) (k) v total))";

#[test]
fn queries_run_at_the_same_time() {
    // Independent queries, opened, used and closed by different threads.
    const THREADS: i64 = 16;
    let start = Barrier::new(THREADS as usize);
    std::thread::scope(|s| {
        for n in 0..THREADS {
            let start = &start;
            s.spawn(move || {
                start.wait();
                for round in 0..20 {
                    let mut live = Live::open(ORDERS).unwrap();
                    for i in 0..200 {
                        let key = format!("{}", i % 7);
                        live.push(Change::new().insert("t", row![key.as_str(), i * n + round])).unwrap();
                    }
                    assert!(live.push(Change::new().insert("t", row![1, 1])).is_err());
                    for k in 0..7i64 {
                        let want: i64 = (0..200).filter(|i| i % 7 == k).map(|i| i * n + round).sum();
                        let key = format!("{k}");
                        assert!(live.rows().iter().any(|r| r.values == row![key.as_str(), want]));
                    }
                }
            });
        }
    });

    // A long push to one query does not hold up another.
    let mut big = Change::new();
    for i in 0..400_000i64 {
        let key = format!("{i}");
        big.insert("t", row![key.as_str(), i]);
    }
    let (mut slow, mut quick) = (Live::open(ORDERS).unwrap(), Live::open(ORDERS).unwrap());
    let (loading, loaded) = (Barrier::new(2), AtomicBool::new(false));
    let (load, worst) = std::thread::scope(|s| {
        let a = s.spawn(|| {
            loading.wait();
            let t = Instant::now();
            slow.push(&big).unwrap();
            let t = t.elapsed();
            loaded.store(true, SeqCst);
            t
        });
        loading.wait();
        let mut worst = Duration::ZERO;
        while !loaded.load(SeqCst) {
            let t = Instant::now();
            quick.push(Change::new().insert("t", row!["a", 1])).unwrap();
            worst = worst.max(t.elapsed());
        }
        (a.join().unwrap(), worst)
    });
    assert!(worst < load / 2, "a push waited {worst:?} for another query's {load:?} push");
}
