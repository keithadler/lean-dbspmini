# Guide

Every feature, with an example in Python. The examples run as part of the tests, so what
they print is what you get. Rust and C use the same queries as text: print `query.text` to
see it, and see the [bindings guide](../bindings/README.md) for how to pass it.

- [The idea](#the-idea) · [Tables and rows](#tables-and-rows) · [Changes](#changes)
- Queries: [filter](#keep-some-rows) · [select](#choose-and-compute-columns) ·
  [join](#join) · [group](#group-and-summarise) · [combine](#combine-results) ·
  [follow links](#follow-links)
- [Save to a file](#save-to-a-file) · [Threads and processes](#threads-and-processes) ·
  [Errors](#errors) · [Recipes](#recipes) · [Is it the right tool?](#is-it-the-right-tool)

## The idea

1. Describe your tables and a question about them.
2. `start()` it. Tables begin empty.
3. `push` changes. Each push returns the rows of the answer that changed.

```python
from dbspmini import Error, col, table

orders = table("orders", customer=int, item=str, amount=int)
spent = orders.group_by("customer").sum("amount", "spent")

live = spent.start()
print(live.push(insert={orders: [(1, "tea", 5), (1, "cup", 20)]}))  # [((1, 25), 1)]
print(sorted(live.push(delete={orders: [(1, "tea", 5)]})))  # [((1, 20), 1), ((1, 25), -1)]
print(live.rows())  # {(1, 20): 1}
```

`1` means the row was added and `-1` that it was removed. Follow those and you have a copy
of the answer: a cache, a screen or another table that is always up to date.

## Tables and rows

Columns are `int`, `str` or `bool`. Integers have any size and never overflow. If a column
name is not a valid Python argument, pass a dictionary.

```python
links = table("links", {"from": int, "to": int})
flags = table("flags", name=str, on=bool)
print(flags.start().columns)  # {'name': 'str', 'on': 'bool'}
```

There are no nulls, dates or decimals yet. Dates work well as whole numbers, such as days or
seconds, and money as cents.

A table is a bag: the same row can be in it several times, and `rows()` says how often.

```python
live = flags.start()
print(live.push(insert={flags: [("beta", True), ("beta", True)]}))  # [(('beta', True), 2)]
```

## Changes

A push is all or nothing, and can touch several tables. To update a row, delete the old one
and insert the new one in the same push.

```python
live = spent.start()
live.push(insert={orders: [(1, "tea", 5)]})
print(live.push(delete={orders: [(1, "tea", 5)]}, insert={orders: [(1, "tea", 5)]}))  # []
```

`push_counts` takes `(table, row, count)` directly, which suits a stream of events.

```python
print(live.push_counts([(orders, (2, "pen", 3), 4)]))  # [((2, 12), 1)]
```

Deletes must match a whole row. Deleting a row that is not there is not an error: its count
becomes negative until an insert cancels it, so events may arrive out of order. If that
would be a mistake in your data, check before you push.

## Keep some rows

`where` takes a condition on columns. Combine conditions with `&`, `|` and `~`, and put each
in brackets.

```python
big = orders.where((col("amount") >= 10) & ~(col("item") == "gift"))
live = big.start()
print(live.push(insert={orders: [(1, "tea", 5), (1, "cup", 20), (2, "gift", 50)]}))  # [((1, 'cup', 20), 1)]
```

## Choose and compute columns

Name the columns to keep, and define new ones with `+`, `-` and `*`.

```python
fees = orders.select("item", fee=col("amount") * 3 + 1)
print(fees.start().push(insert={orders: [(1, "tea", 5)]}))  # [(('tea', 16), 1)]
```

## Join

`on` is a column both sides have, a list of them, or `{left: right}` if the names differ.

```python
people = table("people", id=int, city=str)
by_city = orders.join(people, on={"customer": "id"}).group_by("city").sum("amount")

live = by_city.start()
live.push(insert={orders: [(1, "tea", 5), (2, "cup", 20)], people: [(1, "Oslo"), (2, "Oslo")]})
print(sorted(live.push(delete={people: [(2, "Oslo")]}, insert={people: [(2, "Rome")]})))  # [(('Oslo', 5), 1), (('Oslo', 25), -1), (('Rome', 20), 1)]
```

Only rows with a match on both sides appear, as in SQL's `INNER JOIN`. If other columns
share a name, rename one with `select`.

## Group and summarise

`count`, `sum`, `min` and `max`. The last argument names the new column. Groups without rows
disappear. `min` and `max` stay fast when the current smallest or largest is deleted.

```python
cheapest = orders.group_by("item").min("amount", "price")
live = cheapest.start()
live.push(insert={orders: [(1, "tea", 5), (2, "tea", 3), (3, "tea", 4)]})
print(sorted(live.push(delete={orders: [(2, "tea", 3)]})))  # [(('tea', 3), -1), (('tea', 4), 1)]
```

Results can be queried again. This is SQL's `HAVING`:

```python
regulars = orders.group_by("customer").count("n").where(col("n") >= 2).select("customer")
live = regulars.start()
print(live.push(insert={orders: [(1, "tea", 5), (1, "cup", 20), (2, "pen", 3)]}))  # [((1,), 1)]
```

`group_by()` without columns makes one group of everything. For an average, compute a sum
and a count and divide them yourself.

## Combine results

`union` keeps duplicates, `distinct` removes them, and `minus` subtracts counts.

```python
banned = table("banned", customer=int)
allowed = orders.select("customer").distinct().minus(banned)
live = allowed.start()
live.push(insert={orders: [(1, "tea", 5), (2, "cup", 20)]})
print(live.push(insert={banned: [(2,)]}))  # [((2,), -1)]
```

`minus` can go below zero: banning a customer without orders gives a count of `-1`. Unlike
SQL's `EXCEPT`, it does not hide that.

## Follow links

`closure` finds every pair connected by a path. `reach` follows links from the rows you
start with, which is much less work if you only care about some. Loops are fine.

```python
member = table("member", user=str, group=str)
inside = table("inside", {"from": str, "to": str})  # a group inside another
access = member.reach(inside)

live = access.start()
live.push(insert={member: [("ann", "dev")], inside: [("dev", "staff"), ("staff", "all"), ("all", "staff")]})
print(sorted(live.rows()))  # [('ann', 'all'), ('ann', 'dev'), ('ann', 'staff')]
print(sorted(live.push(delete={inside: [("dev", "staff")]})))  # [(('ann', 'all'), -1), (('ann', 'staff'), -1)]
```

`staff` and `all` still contain each other, but nothing leads to them any more, so both go.

## Save to a file

```python
with spent.start("shop.dbspmini") as live:
    live.push(insert={orders: [(1, "tea", 5)]})

with spent.start("shop.dbspmini") as live:
    print(live.rows())  # {(1, 5): 1}
    live.compact()
```

- `push` returns when the change is safely on the disk. That takes milliseconds, for one row
  or for thousands, so push rows together.
- `start(path, sync=False)` is about as fast as not saving. A crash of your program still
  loses nothing. A power cut can lose what came after the last `live.sync()`.
- What `push` returns is reported once and is not saved. If you keep something of your own
  up to date from it, such as a cache or a second table, a crash can leave that one change
  behind. After opening a file, build it again from `rows()`.
- The file keeps every change, so it grows. `compact` shrinks it to the rows present now.
- The file holds your tables, not the answer. A different question over the same tables can
  open it. Only one query can have it open at a time.

What is guaranteed, and what is not, is in the
[bindings guide](../bindings/README.md#saving-to-a-file).

## Threads and processes

You can use a query from any thread. Calls on one query take turns, and different queries
run at the same time. Python gains little from that, because its own work runs one thread at
a time, so use processes there, each with its own query. After a fork, only the process that
opened a file can change it. Starting a query also starts a background thread, so Python 3.12
and later warn if you fork after that. Start queries in the new process instead, or use
`multiprocessing` with its `spawn` method.

## Errors

A query or change that does not fit raises `Error`, says why, and changes nothing.

```python
live = spent.start()
try:
    live.push(insert={orders: [(1, "tea", 5), (2, "cup", "20")]})
except Error as e:
    print(e)  # column 'amount' of table 'orders' is int, not str
print(live.rows())  # {}
```

## Recipes

**Keep a dictionary in step with the answer.** Removals come with a negative count, so apply
those first.

```python
cache = {}
live = spent.start()

def update(**change):
    for (customer, amount), n in sorted(live.push(**change), key=lambda r: r[1]):
        if n > 0:
            cache[customer] = amount
        else:
            del cache[customer]

update(insert={orders: [(1, "tea", 5), (2, "cup", 20)]})
update(insert={orders: [(1, "pen", 3)]}, delete={orders: [(2, "cup", 20)]})
print(cache)  # {1: 8}
```

**Watch for a problem.** Ask for the bad rows. An empty answer is good news, and any row that
appears is an alert.

```python
stock = table("stock", item=str, change=int)
oversold = stock.group_by("item").sum("change", "left").where(col("left") < 0)
live = oversold.start()
print(live.push(insert={stock: [("cup", 2), ("cup", -2)]}))  # []
print(live.push(insert={stock: [("cup", -1)]}))  # [(('cup', -1), 1)]
```

## Is it the right tool?

**Yes** if the same question is asked again and again while the data changes a little at a
time, a wrong answer would hurt, and the data fits in memory: permissions, balances, stock,
dashboards, dependency graphs.

**No** if you ask a question once, if most of the data changes each time, or if it does not
fit in memory. A plain loop, SQLite or [Feldera](https://github.com/feldera/feldera) will
serve you better.
