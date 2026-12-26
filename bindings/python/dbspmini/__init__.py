"""Incremental queries, computed by a proved engine written in Lean.

    from dbspmini import table, col

    orders = table("orders", customer=int, amount=int)
    customers = table("customers", customer=int, region=str)
    revenue = orders.join(customers, on="customer").group_by("region").sum("amount", "revenue")

    live = revenue.start()
    live.push(insert={orders: [(1, 25)], customers: [(1, "west")]})   # [(('west', 25), 1)]
    live.push(delete={orders: [(1, 25)]}, insert={orders: [(1, 40)]})
    live.rows()                                                       # {('west', 40): 1}
"""

from ._engine import Error, Live
from ._query import Expr, Group, Query, col, lit, table

__all__ = ["Error", "Expr", "Group", "Live", "Query", "col", "lit", "table"]
