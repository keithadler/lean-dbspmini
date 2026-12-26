use dbspmini::{query, row, Change, Live};

fn main() -> Result<(), dbspmini::Error> {
    let mut revenue = Live::open(query! {
        orders(customer: int, amount: int);
        customers(customer: int, region: str);
        => orders.join(customers, customer).sum([region], amount, revenue)
    })?;

    let mut batch = Change::new();
    batch
        .insert("customers", row![1, "west"])
        .insert("orders", row![1, 25])
        .insert("orders", row![1, 10]);
    revenue.push(&batch)?;
    assert_eq!(revenue.rows()[0].values, row!["west", 35]);

    let changed = revenue.push(Change::new().delete("orders", row![1, 25]))?;
    assert_eq!(changed.len(), 2);
    for change in changed {
        println!("{:?} {:+}", change.values, change.count().unwrap());
    }
    assert_eq!(revenue.rows()[0].values, row!["west", 10]);
    Ok(())
}
