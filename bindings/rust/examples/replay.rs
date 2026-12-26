//! Replays a file of changes and prints the final result. Used to check that all
//! language bindings agree; see bindings/python/tests/test_agree.py.
use dbspmini::{Change, Live, Value};
use std::error::Error;

fn parse(cell: &str) -> Value {
    match cell.split_at(2) {
        ("i:", v) => Value::Int(v.parse().unwrap()),
        ("b:", v) => Value::Bool(v == "1"),
        (_, v) => Value::Str(v.into()),
    }
}

fn show(v: &Value) -> String {
    match v {
        Value::Int(i) => format!("i:{i}"),
        Value::BigInt(s) => format!("i:{s}"),
        Value::Bool(b) => format!("b:{}", u8::from(*b)),
        Value::Str(s) => format!("s:{s}"),
    }
}

fn main() -> Result<(), Box<dyn Error>> {
    let args: Vec<String> = std::env::args().collect();
    let mut live = Live::open(&std::fs::read_to_string(&args[1])?)?;
    let mut change = Change::new();
    for line in std::fs::read_to_string(&args[2])?.lines() {
        if line == "push" {
            live.push(&change)?;
            change.clear();
            continue;
        }
        let f: Vec<&str> = line.split('\t').collect();
        let row: Vec<Value> = f[2..].iter().map(|c| parse(c)).collect();
        change.add(f[0], row, f[1].parse()?);
    }
    for r in live.rows() {
        let cells: Vec<String> = r.values.iter().map(show).collect();
        println!("{}\t{}", &show(&r.raw_count)[2..], cells.join("\t"));
    }
    Ok(())
}
