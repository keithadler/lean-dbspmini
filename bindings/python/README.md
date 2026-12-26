# dbspmini

Queries that update themselves when the data changes, computed by an engine written
and proved correct in Lean. No dependencies.

```python
from dbspmini import table

orders = table("orders", customer=int, amount=int)
customers = table("customers", customer=int, region=str)
revenue = orders.join(customers, on="customer").group_by("region").sum("amount", "revenue")

live = revenue.start()
live.push(insert={orders: [(1, 25)], customers: [(1, "west")]})  # [(('west', 25), 1)]
live.push(delete={orders: [(1, 25)]}, insert={orders: [(1, 40)]})
live.rows()                                                      # {('west', 40): 1}
```

`revenue.start("sales.dbspmini")` keeps the data in a file, which survives crashes.

The engine is proved. Reading queries, moving rows in and out, and this Python code
are tested.

## Licences

dbspmini is licensed under Apache-2.0. The compiled code inside this package also
contains Lean's runtime and the libraries it uses, among them GMP, which is under
LGPL-3.0. Their licences are in the package's `licenses` folder. To use a modified
GMP, rebuild the library from source with `bindings/build.sh` and point `DBSPMINI_LIB`
at the result.
