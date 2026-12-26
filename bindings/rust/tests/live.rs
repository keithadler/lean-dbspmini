use dbspmini::{row, Change, Error, Live, Save, Value};

const TOTALS: &str = "(query (tables (table t (k str) (v int))) (sum (table t) (k) v total))";

#[test]
fn updates_and_undoes() -> Result<(), Error> {
    let mut live = Live::open(TOTALS)?;
    assert_eq!(live.columns()[1], ("total".into(), "int".into()));
    let mut c = Change::new();
    c.insert("t", row!["é\0\"", 2]).insert("t", row!["é\0\"", 3]);
    assert_eq!(live.push(&c)?[0].values, row!["é\0\"", 5]);
    c.clear();
    c.delete("t", row!["é\0\"", 2]).delete("t", row!["é\0\"", 3]);
    assert_eq!(live.push(&c)?[0].count(), Some(-1));
    assert!(live.rows().is_empty());
    Ok(())
}

#[test]
fn integers_never_wrap() -> Result<(), Error> {
    let mut live = Live::open(TOTALS)?;
    let mut c = Change::new();
    c.insert("t", row!["a", i64::MAX]).insert("t", row!["a", 1]);
    let out = live.push(&c)?;
    assert_eq!(out[0].values[1], Value::BigInt("9223372036854775808".into()));
    Ok(())
}

#[test]
fn refused_changes_have_no_effect() -> Result<(), Error> {
    assert!(Live::open("(query").is_err());
    let mut live = Live::open(TOTALS)?;
    let mut c = Change::new();
    c.insert("t", row!["a", 1]).insert("t", row![1, 1]);
    let e = live.push(&c).unwrap_err();
    assert_eq!(e.to_string(), "column 'k' of table 't' is str, not int");
    assert!(live.rows().is_empty());
    Ok(())
}

#[test]
fn moves_between_threads() {
    let handles: Vec<_> = (0..8)
        .map(|n| {
            let mut live = Live::open(TOTALS).unwrap();
            std::thread::spawn(move || {
                for i in 0..500 {
                    live.push(Change::new().insert("t", row!["a", i + n])).unwrap();
                }
                live
            })
        })
        .collect();
    for (n, h) in handles.into_iter().enumerate() {
        let live = h.join().unwrap();
        assert_eq!(live.rows()[0].values, row!["a", 124_750 + 500 * n as i64]);
    }
}

#[test]
fn reads_from_many_threads_at_once() {
    let mut live = Live::open(TOTALS).unwrap();
    live.push(Change::new().insert("t", row!["a", 1])).unwrap();
    std::thread::scope(|s| {
        for _ in 0..8 {
            s.spawn(|| {
                for _ in 0..20_000 {
                    assert_eq!(live.rows()[0].values, row!["a", 1]);
                }
            });
        }
    });
    let out = live.push(Change::new().delete("t", row!["a", 1])).unwrap();
    assert_eq!(out[0].count(), Some(-1));
}

#[test]
fn saves_to_a_file() -> Result<(), Error> {
    let path = std::env::temp_dir().join(format!("dbspmini-test-{}", std::process::id()));
    for save in [Save::EveryChange, Save::OnSync] {
        let mut live = Live::open_file(TOTALS, &path, save)?;
        live.push(Change::new().insert("t", row!["a", 1]))?;
        live.sync()?;
        live.compact()?;
        assert!(Live::open_file(TOTALS, &path, save).is_err());
    }
    let live = Live::open_file(TOTALS, &path, Save::EveryChange)?;
    std::fs::remove_file(&path).unwrap();
    assert_eq!(live.rows()[0].values, row!["a", 2]);
    Ok(())
}
