use dbspmini::{query, row, Change, Error, Live};

#[test]
fn joins_and_groups() -> Result<(), Error> {
    const Q: &str = query! {
        orders(id: int, amount: int);
        customers(customer: int, region: str, active: bool);
        => orders.join(customers, id, customer).distinct().sum([region, active], amount, total)
    };
    let mut live = Live::open(Q)?;
    let mut raw = Live::open(
        "(query (tables (table orders (id int) (amount int))
                        (table customers (customer int) (region str) (active bool)))
          (sum (distinct (join (table orders) (table customers) (id customer)))
               (region active) amount total))",
    )?;
    let mut batch = Change::new();
    batch
        .insert("orders", row![1, 25])
        .insert("orders", row![1, 25])
        .insert("customers", row![1, "west", true]);
    assert_eq!(live.push(&batch)?, raw.push(&batch)?);
    assert_eq!(live.rows()[0].values, row!["west", true, 25]);
    assert_eq!(live.columns(), raw.columns());
    Ok(())
}

#[test]
fn aggregates_and_schema_errors() -> Result<(), Error> {
    let mut batch = Change::new();
    batch.insert("t", row![3]).insert("t", row![7]);
    for (query, expected) in [
        (query! { t(x: int); => t.min([], x, smallest) }, 3),
        (query! { t(x: int); => t.max([], x, largest) }, 7),
        (query! { t(x: int); => t.count([], rows) }, 2),
    ] {
        let mut live = Live::open(query)?;
        assert_eq!(live.push(&batch)?[0].values, row![expected]);
    }
    assert!(Live::open(query! { t(x: str); => t.sum([], x, total) }).is_err());
    assert!(Live::open(query! { t(x: int); => t.sum([], missing, total) }).is_err());
    Ok(())
}
