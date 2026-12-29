# dbspmini

**Maintain live query results in Rust, Python, Lean and C.** Send the rows that
changed and get back just the changes to the answer. Lean proves that the
incremental engine agrees with full recomputation after every update.

[**Rust**](#try-it-in-rust) · [Python](#try-it-in-python) · [Lean](#try-it-in-lean) · [C](bindings/README.md#c) · [Benchmarks](#how-fast-it-is) · [Proofs](#what-is-proved) · [Limits](#limits)

![Deleting a $25 order removes the old west total of $35 and adds a new total of $10.](docs/revenue.svg)

A customer cancels an order. Your dashboard needs a new total. Now suppose the
customer moves to another region. Every remaining order moves with them.
**The same query handles both changes.** You write the join and the sum once.

## Try it in Rust

With Rust, [elan](https://lean-lang.org/install/) and a C compiler installed,
run the [revenue example](bindings/rust/examples/revenue.rs) from a fresh checkout.
Cargo builds the pinned Lean engine on first use.

```sh
git clone https://github.com/keithadler/lean-dbspmini.git
cd lean-dbspmini
cargo run --manifest-path bindings/rust/Cargo.toml --example revenue
```

The example uses this query to join each order to its customer's region.

```rust
let mut revenue = Live::open(query! {
    orders(customer: int, amount: int);
    customers(customer: int, region: str);
    => orders.join(customers, customer).sum([region], amount, revenue)
})?;
```

After loading the two orders above, one call updates the view.

```rust
let changed = revenue.push(Change::new().delete("orders", row![1, 25]))?;
```

The example prints the two result rows in either order.

```text
[Str("west"), Int(35)] -1
[Str("west"), Int(10)] +1
```

The counts tell you to remove one copy of the old row and add one copy of
the new one. Use `push()` to update a local copy or `rows()` to read the full view.

Now move the customer. Only the customer table changes.

```rust
let mut moved = Change::new();
moved.delete("customers", row![1, "west"])
     .insert("customers", row![1, "east"]);
revenue.push(&moved)?;
assert_eq!(revenue.rows()[0].values, row!["east", 10]);
```

<details>
<summary><strong>Full Rust example for the deletion</strong></summary>

```rust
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
```

</details>

<details>
<summary><strong>Add dbspmini to your app or run without Lean</strong></summary>

From your Cargo project, add the source dependency. Cargo records the revision
in your lockfile.

```sh
cargo add --git https://github.com/keithadler/lean-dbspmini dbspmini
```

For a prebuilt copy, choose a successful [CI run](https://github.com/keithadler/lean-dbspmini/actions/workflows/ci.yml)
that includes a Rust artifact for your platform.

| Platform | Artifact |
|---|---|
| macOS 15+ on Apple silicon | `rust-macos-15` |
| Linux x86-64, glibc 2.34+ | `rust-ubuntu-22.04` |
| Linux ARM64, glibc 2.34+ | `rust-ubuntu-22.04-arm` |

Extract the archive inside the download, enter `revenue/` and run
`cargo run --locked --offline`. You need Rust and a system linker.
The [Rust guide](bindings/rust/README.md) covers linking and deployment.

</details>

## What you can ask

| Question | Operators | What happens on deletion |
|---|---|---|
| How much did each region sell? | `join`, `sum` | The affected totals change. |
| Which bid is lowest? | `min`, `max` | The next bid takes its place without a full scan. |
| How many different customers ordered? | `distinct`, `count` | A customer disappears only when their last order does. |
| Who still has access through nested groups? | `reach`, `closure` | A cycle loses access when its last path from the user disappears. |

The [guide](docs/guide.md) also covers filtering, projection, unions, signed
differences and [recipes](docs/guide.md#recipes). The Rust `query!` macro covers
common chains. Use the [full query syntax](bindings/README.md#query-text) for
nested queries and expressions. Lean also provides `flatMap`, `keyBy` and `average`.

## How fast it is

**One million orders, one amount changed.** On Apple silicon, the Rust
[revenue benchmark](bindings/rust/examples/bench.rs) measured the following
in memory. Update times are means over 10,000 changes.

| Approach | Time | What it does |
|---|---:|---|
| Specialized Rust | **50.5 ns** | Looks up the region and adjusts a running total, given the old amount and fixed customer assignments. |
| dbspmini from Rust | **4.2 µs** | Applies a deletion and insertion, maintains the join and returns the changed totals. |
| Full Rust recomputation | **24.06 ms** | Rebuilds the customer lookup and scans every order. |

The initial engine load took **1.23 s**. For a one-off report, scan the rows.
For a fixed counter with a simple update rule, a hand-written map is faster.
Consider dbspmini when both sides of a join change or you need to handle
deletions across several operators.

```sh
cargo run --release --manifest-path bindings/rust/Cargo.toml --example bench
```

The benchmark checks every final regional total. See [binding measurements](bindings/README.md#speed)
for Python and [persistence costs](bindings/README.md#saving-to-a-file) for disk writes.

<details>
<summary>Where incremental updates win and lose in Lean</summary>

Measured on Apple silicon with Lean 4.37.1. Each baseline is a hand-written Lean
program for that question. Work grows with the number of affected rows. Cutting
a long path in half changes so many answers that a fresh traversal wins.

| Question | Change | Update | From scratch |
|---|---|---:|---:|
| Revenue per region, 1,000,000 orders | one order | **2.4 µs** | 31 ms |
| Smallest of 1,000,000 values | delete the smallest | **1.0 µs** | 1.2 ms |
| Nodes reachable, 399,991 links | remove a link | **11 µs** | 8.8 ms |
| Nodes on a 9,999-link path | cut it in half | 2.9 ms | **0.14 ms** |

</details>

<details>
<summary>Lean benchmark tables</summary>

Produced by `lake exe bench`. Times for one change are means.

Revenue per region after one order changes

| orders | one change | reload engine | by hand | speedup vs reload | vs by hand |
|---:|---:|---:|---:|---:|---:|
| 1000 | 1.2 µs | 0.21 ms | 0.03 ms | 167× | 24× |
| 10000 | 1.2 µs | 1.95 ms | 0.29 ms | 1531× | 234× |
| 100000 | 1.7 µs | 21.32 ms | 3.04 ms | 12507× | 1784× |
| 1000000 | 2.4 µs | 352.92 ms | 30.61 ms | 141966× | 12315× |

Reachability after removing and restoring one link

| graph | edges | remove (mean) | remove (worst) | add (mean) | reload engine | by hand |
|---|---:|---:|---:|---:|---:|---:|
| random | 3988 | 2.1 µs | 0.18 ms | 0.8 µs | 1.26 ms | 0.03 ms |
| random | 39993 | 2.6 µs | 0.33 ms | 0.8 µs | 13.49 ms | 0.47 ms |
| random | 399991 | 11.0 µs | 2.95 ms | 0.9 µs | 282.86 ms | 8.76 ms |
| path, cut halfway | 9999 | 2916.9 µs | 3.01 ms | 1288.9 µs | 4.50 ms | 0.14 ms |

Deleting the smallest value in a group

| values in group | delete the minimum | put it back | reload engine | scan by hand |
|---:|---:|---:|---:|---:|
| 1000 | 0.7 µs | 0.8 µs | 0.36 ms | 1.2 µs |
| 10000 | 0.8 µs | 0.9 µs | 4.28 ms | 12.0 µs |
| 100000 | 0.8 µs | 1.0 µs | 48.88 ms | 128.7 µs |
| 1000000 | 1.0 µs | 1.1 µs | 604.64 ms | 1223.8 µs |

</details>

## What is proved

Every Lean `Query` carries a reference computation (`spec`), the incremental
implementation (`step`) and a proof connecting them. The proof composes as
you chain operators. [`Live.live_correct`](DBSPmini/Live.lean) says every row
has exactly the same count after any sequence of changes as it would have
after a full recomputation.

```lean
theorem Live.live_correct (q : Query α (Batch β)) (ds : List α) (b : β) :
    (run q ds).view.weight b = Batch.weight (q.spec (ds.foldl Change.add Change.zero)) b
```

[`Live.push_change`](DBSPmini/Live.lean) also proves that each reported change
is the difference between the old and new answers. That covers the two rows
in the Rust example once the input has been decoded.

| Boundary | Coverage |
|---|---|
| **Proved in Lean** | Operator composition, [optimized implementations](DBSPmini/Fused.lean), [replay and snapshot equivalence](DBSPminiFFI/Session.lean) for decoded input. |
| **Tested separately** | Query parsing, byte encoding, Rust, Python, C, the journal and crash recovery. |
| **Trusted** | Lean's kernel, compilers, runtime and the storage system's flush guarantees. |

The build [audits theorems for new axioms](Tests/Audit.lean). The Lean library
uses no `sorry`, custom axioms or `unsafe`. A proof can still capture the wrong
business rule. The [SQLite comparison](bindings/python/tests/test_sqlite.py)
checks 15 queries after each of 1,000 random changes against an independent implementation.

### Example: a box office that cannot sell a seat twice

[`Examples/Seats.lean`](Examples/Seats.lean) grants a seat only if the live view of
free seats contains it. Lean proves the following for any list of requests, in any order.

- No seat is sold twice (`no_seat_sold_twice`).
- A request is granted exactly when the seat is on sale and still unsold (`reserve_iff`).
- The display, such as free seats per section, always matches the tickets sold (`board_correct`).

Run it with `lake exe seats`. Requests must reach an office one at a time. The example
has no holds, payments, cancellations or saving to disk, and is in Lean only.

### Input validation and journal replay

The raw byte interface accepts only `0` (false) and `1` (true) for a boolean.
If even one row contains another boolean byte, the engine rejects the entire
batch before changing the view or writing to the journal.

Older journals remain readable. During replay, the engine preserves the old
meaning of any nonzero boolean byte as true. The next `compact()` writes
booleans as `0` or `1`. [Regression tests](bindings/python/tests/test_save.py)
cover all 254 invalid bytes and replay of a journal from an earlier build.

Lean proves that for the same table schema, every batch accepted by the
current decoder produces exactly the same rows and counts when the replay
decoder reads those bytes. This [replay guarantee](DBSPminiFFI/Wire.lean)
(`Wire.decodeSaved_of_decode`) assumes the bytes reach the decoder unchanged.

### A deliberate rank bug the fuzz tests missed

Can two nodes keep each other reachable after losing their only path from a
seed? The engine assigns each reached row a natural-number rank. A row needs
a seed or a predecessor of **strictly lower rank**. Following that support
backward must eventually lead to a seed.

In a mutation test on [commit `d0da213`](https://github.com/keithadler/lean-dbspmini/tree/d0da213ca3475eeaab88dfe671cb72912c36ae41),
we deliberately changed one comparison in [`Graph.supported`](DBSPmini/Reach.lean)
in an isolated copy. The original comparison appears on the first line.

```diff
-    | some m => m < n
+    | some m => m.toUInt8 < n.toUInt8
```

**Lean rejected the change** in [`supported_iff`](DBSPmini/ReachProof.lean).
To run the faulty copy, we bypassed only that lemma with `sorry` and skipped
the axiom audit. All 11,000 randomized reachability updates in the existing
[Lean tests](Tests/Main.lean) passed. They used just five node IDs.

```text
seed 0 → 1 → … → 254 → 255 ⇄ 256
```

Cut the edge from 254 to 255. The original engine removes both 255 and 256.
In the faulty copy, rank 256 wraps to 0 during comparison. Node 255 accepts
256 as support, and both nodes stay in the result.

The [regression test](bindings/python/tests/test_live.py) checks both the
reported removals and the remaining rows at four depths. The faulty copy
failed at 255 ⇄ 256 and 511 ⇄ 512. Run it against the current engine from
the repository root.

```sh
bindings/build.sh
(cd bindings/python && python3 -m unittest tests.test_live.Basics.test_cycle_at_rank_boundary)
```

## Try it in Python

From the repository, run `bindings/build.sh` and then
`PYTHONPATH=bindings/python python3`. This example uses two customers in the
same region.

```python
from dbspmini import table

orders = table("orders", customer=int, amount=int)
customers = table("customers", customer=int, region=str)
revenue = orders.join(customers, on="customer").group_by("region").sum("amount", "revenue")

live = revenue.start()
live.push(insert={orders: [(1, 25), (2, 10)], customers: [(1, "west"), (2, "west")]})
print(live.rows())     # {('west', 35): 1}

changed = live.push(delete={orders: [(1, 25)]})
print(sorted(changed))  # [(('west', 10), 1), (('west', 35), -1)]
```

### Keep it on disk

Pass a file path to keep the input across restarts. The following example
starts with a new file. After reopening, rebuild any local copy from `rows()`.
The engine reports each change once. See [saving and recovery](bindings/README.md#saving-to-a-file)
for Rust, Python and C.

```python
with revenue.start("sales.dbspmini") as live:
    live.push(insert={orders: [(1, 40)], customers: [(1, "west")]})

with revenue.start("sales.dbspmini") as live:
    print(live.rows())  # {('west', 40): 1}
```

## Try it in Lean

Add the library to your `lakefile.toml` and use the Lean version in
[`lean-toolchain`](lean-toolchain). It has no other dependencies.

```toml
[[require]]
name = "lean-dbspmini"
git = "https://github.com/keithadler/lean-dbspmini"
rev = "main"
```

```lean
import DBSPmini
open DBSPmini

abbrev Orders := Batch (Nat × Nat)        -- customer, amount
abbrev Customers := Batch (Nat × String)  -- customer, region

def revenue : Query (Orders × Customers) (Batch (String × Int)) :=
  Query.fst.join Query.snd
    |>.map (fun (_, amount, region) => (region, amount))
    |>.sum fun amount => amount

#eval
  let live := Live.start revenue
  let (live, _) := live.push ([((1, 25), 1), ((2, 10), 1)], [((1, "west"), 1), ((2, "west"), 1)])
  -- A change is a list of rows with counts: 1 inserts, -1 deletes.
  let (live, changed) := live.push ([((1, 25), -1)], [])
  (live.view.toList, changed)
```

The same interface handles recursive queries. Here a user's direct memberships
are the starting points and each group can belong to other groups.

```lean
-- (user, group) memberships and (group, parent group) nesting
def access : Query (Batch (Nat × Nat) × Batch (Nat × Nat)) (Batch (Nat × Nat)) :=
  Query.fst.reach Query.snd
```

## Limits

- Recursion covers reachability only, not shortest paths or arbitrary recursive rules.
- One query uses one core. Separate queries run in parallel from Rust and C, but gain
  little from threads in Python.
- All data has to fit in memory. A file stores the input. Rebuilding the view when
  opening it takes about as long as a first load. The Lean library itself has no saving.
- The bindings run on macOS 15 or later on Apple silicon, and on Linux with glibc 2.34
  or later (such as Ubuntu 22.04) on x86-64 and ARM64. Intel Macs and Windows are unsupported.
- On Linux they need Lean's whole shared runtime, a file of about 250 MB. The Python
  package is about 60 MB to download there, and under 1 MB on a Mac.
- It has not been compared with Feldera or Differential Dataflow, which are mature
  systems built for far larger workloads.
- This is version 0.1. Names may still change.

## Add an operator

Give `Query` a definition, a step and a proof. If the operator needs no memory,
[`Query.linear`](DBSPmini/Query.lean) asks for very little. To make an existing one
faster, [`Query.withStep`](DBSPmini/Fused.lean) accepts any new code you can prove
returns the same thing. Short examples to copy are in [`Query.lean`](DBSPmini/Query.lean).

```bash
lake build && lake test
```

```bash
bindings/test.sh
```

The second also needs a C compiler, Python 3.9 or later, and Rust. It runs every
binding on the same random changes and checks that they agree.

## Credits

The theory is DBSP, by Budiu, Chajed, McSherry, Ryzhyk and Tannen:
[*Automatic Incremental View Maintenance for Rich Query Languages*](https://arxiv.org/abs/2203.16684).
Tej Chajed first [formalized it in Lean](https://github.com/tchajed/database-stream-processing-theory),
later [ported to Lean 4](https://github.com/gordeev-automations/semantics). The way
`reach` handles deletions is in the spirit of Even and Shiloach's algorithm for
shrinking graphs (1981).

This library shares no code with those projects and is not affiliated with the DBSP
authors or Feldera.

## License

Copyright 2026 Keith Adler. Licensed under the [Apache License 2.0](LICENSE). The
library built for other languages also comes with GMP under the LGPL. See the
[bindings guide](bindings/README.md#platforms-and-licences) before distributing it.
