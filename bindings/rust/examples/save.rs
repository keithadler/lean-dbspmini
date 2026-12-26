//! What saving costs: revenue per region over a million orders, with and without a file.
use dbspmini::{row, Change, Live, Save};
use std::{fs, time::Instant};

const QUERY: &str = "(query (tables (table orders (customer int) (id int) (amount int))
    (table customers (customer int) (region int)))
  (sum (join (table orders) (table customers) (customer customer)) (region) amount revenue))";
const N: i64 = 1_000_000;

fn main() {
    let path = std::env::temp_dir().join(format!("dbspmini-bench-{}", std::process::id()));
    let mut all = Change::new();
    for i in 0..N {
        all.insert("orders", row![i % (N / 10), i, i % 100]);
    }
    for c in 0..N / 10 {
        all.insert("customers", row![c, c % 50]);
    }
    let ms = |t: Instant| t.elapsed().as_secs_f64() * 1e3;
    let size = || fs::metadata(&path).unwrap().len() as f64 / 1e6;
    println!("| | load | one change | reopen |");
    println!("|---|---:|---:|---:|");
    for (name, save, changes) in [
        ("not saved", None, 100_000),
        ("`sync` off", Some(Save::OnSync), 100_000),
        ("`sync` on", Some(Save::EveryChange), 300),
    ] {
        let open = || match save {
            None => Live::open(QUERY).unwrap(),
            Some(s) => Live::open_file(QUERY, &path, s).unwrap(),
        };
        let mut live = open();
        let t = Instant::now();
        live.push(&all).unwrap();
        let load = ms(t);
        let mut c = Change::new();
        let t = Instant::now();
        for j in 0..changes {
            let (k, a) = (j % (N / 10), j % 100);
            c.clear();
            c.delete("orders", row![k, j, a]).insert("orders", row![k, j, a + 1]);
            live.push(&c).unwrap();
        }
        let one = ms(t) * 1e3 / changes as f64;
        let mut reopen = "–".into();
        if save.is_some() {
            let before = live.rows().len();
            drop(live);
            let t = Instant::now();
            live = open();
            reopen = format!("{:.0} ms", ms(t));
            assert_eq!(live.rows().len(), before);
            let (old, t) = (size(), Instant::now());
            live.compact().unwrap();
            eprintln!("{name}: compact {old:.0} MB to {:.0} MB in {:.0} ms", size(), ms(t));
            fs::remove_file(&path).unwrap();
        }
        println!("| {name} | {load:.0} ms | {one:.1} µs | {reopen} |");
    }
}
