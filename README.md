# lean-dbspmini

**Incremental queries for Rust, Python, Lean and C.** Push inserts and deletions
and get back only the rows that changed. Lean proves that the incremental engine
agrees with recomputing the query from scratch after every change.

## Try it in Rust

For an offline starter, open a successful [CI run](https://github.com/keithadler/lean-dbspmini/actions/workflows/ci.yml)
and download the Rust artifact for your platform. Choose `rust-macos-15` for
Apple silicon, `rust-ubuntu-22.04` for Linux x86-64 or `rust-ubuntu-22.04-arm`
for Linux ARM64. Extract the archive inside the download, enter `revenue/`
and run `cargo run --locked --offline`. This path needs Rust and a linker.

**Build from source.** With Rust, [elan](https://lean-lang.org/install/) and a C compiler installed,
run this from the repository. Cargo builds the pinned Lean engine on first use.

```sh
cargo run --manifest-path bindings/rust/Cargo.toml --example revenue
```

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

Deleting one order removes the old west total of 35 and adds the new total of 10.
The two rows can arrive in either order. The [Rust guide](bindings/rust/README.md)
covers installation, the offline starter and deployment.
See the [proof boundary](bindings/README.md#what-is-proved-and-what-is-tested)
and [benchmarks](bindings/README.md#speed) for what the engine guarantees and costs.

## Try it in Python

From the same checkout, run `bindings/build.sh`, then
`PYTHONPATH=bindings/python python3`. Paste this example into the interpreter.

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

The [guide](docs/guide.md) walks through the operators. The [bindings guide](bindings/README.md)
covers C and the full query language.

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

## What you can ask

| | |
|---|---|
| Shape rows | `map`, `filter`, `flatMap`, `keyBy` |
| Combine tables | `join`, `union`, `minus`, `distinct` |
| Summarise groups | `count`, `sum`, `average`, `min`, `max` |
| Follow links | `reach`, `closure` |

These are the Lean names. They chain freely, and the proofs chain with them.
Two of them are harder than they look:

- **`min` and `max` survive deletions.** Delete the smallest value and the next
  smallest appears without rescanning the group.
- **`reach` and `closure` are recursive, and cycles are safe.** They answer
  questions like "which groups is this user in, directly or through other groups?"
  If A and B only point at each other, removing the last link from outside removes
  both.

```lean
-- (user, group) memberships and (group, parent group) nesting
def access : Query (Batch (Nat × Nat) × Batch (Nat × Nat)) (Batch (Nat × Nat)) :=
  Query.fst.reach Query.snd
```

### Keep it on disk

Give `start` a file name, and the data is still there the next time, even if the
program or the computer crashed in between. This works from Python, Rust and C.

```python
with revenue.start("sales.dbspmini") as live:
    live.push(insert={orders: [(1, 40)], customers: [(1, "west")]})

with revenue.start("sales.dbspmini") as live:
    print(live.rows())  # {('west', 40): 1}
```

## What is proved

Every `Query` holds three things: `spec`, a plain definition that computes the answer
from scratch; `step`, the incremental code that runs; and a proof that they agree.
Without the proof there is no `Query`. The main theorem covers any sequence of changes:

```lean
theorem Live.live_correct (q : Query α (Batch β)) (ds : List α) (b : β) :
    (run q ds).view.weight b = Batch.weight (q.spec (ds.foldl Change.add Change.zero)) b
```

In words: whatever changes arrive, in whatever order, the answer in memory has every
row exactly as often as a full recomputation would. `Live.push_change` says the same
of each reported change.

There is no `sorry`, no custom axiom and no `unsafe` in the Lean library. The build fails
if one of the audited theorems starts to depend on a new axiom
([`Tests/Audit.lean`](Tests/Audit.lean)).

| Proved | Tested only | Trusted |
|---|---|---|
| Every operator and every combination of them | Reading query text, and turning rows into bytes and back | Lean's kernel, compiler and runtime |
| The faster one-pass versions of operators | The C, Python and Rust code, including the file format | The C compiler |
| Reopening a file: adding up its changes gives the same answer as replaying them | Surviving crashes and noticing damaged files | The disk, when it says data is written |

A proof also cannot tell you that you asked the right question. That is why each
definition comes with a short theorem saying what it means: `weight_joinSpec`,
`weight_reduceSpec`, `weight_distinct_spec`, `weight_min_spec`, `weight_max_spec` and
`weight_reachSpec`.

The tested part is checked against SQLite: fifteen queries, after each of 1,000 random
changes. Other tests feed it damaged data, kill it while it writes to disk, and compare
Python, Rust and C with each other.

## How fast it is

Measured on Apple silicon with Lean 4.37.1. "From scratch" is a simple Lean program
written by hand for that one question, a tougher rival than reloading this library.

| Question | Change | Update | From scratch |
|---|---|---:|---:|
| Revenue per region, 1,000,000 orders | one order | **2.4 µs** | 31 ms |
| Smallest of 1,000,000 values | delete the smallest | **1.0 µs** | 1.2 ms |
| Nodes reachable, 399,991 links | remove a link | **11 µs** | 8.8 ms |
| Nodes on a 9,999-link path | cut it in half | 2.9 ms | **0.14 ms** |

From Rust the first question takes 4.5 µs per change, and from Python 13 µs.

**When not to use it:**

- **The data never changes.** Loading 1,000,000 orders takes 353 ms in Lean,
  1.2 s from Rust and 1.8 s from Python. Working out the answer once by hand
  takes 31 ms, 26 ms and 127 ms.
- **One change affects most of the answer.** Work follows the number of rows
  affected. The last line of the table is that case, and starting over wins.
- **A few rows match nearly everything.** Changing a row that joins with a million
  others means visiting a million rows.

<details>
<summary>All measurements</summary>

Produced by `lake exe bench`. Times for one change are means.

Revenue per region, one order changed:

| orders | one change | reload engine | by hand | speedup vs reload | vs by hand |
|---:|---:|---:|---:|---:|---:|
| 1000 | 1.2 µs | 0.21 ms | 0.03 ms | 167× | 24× |
| 10000 | 1.2 µs | 1.95 ms | 0.29 ms | 1531× | 234× |
| 100000 | 1.7 µs | 21.32 ms | 3.04 ms | 12507× | 1784× |
| 1000000 | 2.4 µs | 352.92 ms | 30.61 ms | 141966× | 12315× |

Nodes reachable from one node, one link removed and put back:

| graph | edges | remove (mean) | remove (worst) | add (mean) | reload engine | by hand |
|---|---:|---:|---:|---:|---:|---:|
| random | 3988 | 2.1 µs | 0.18 ms | 0.8 µs | 1.26 ms | 0.03 ms |
| random | 39993 | 2.6 µs | 0.33 ms | 0.8 µs | 13.49 ms | 0.47 ms |
| random | 399991 | 11.0 µs | 2.95 ms | 0.9 µs | 282.86 ms | 8.76 ms |
| path, cut halfway | 9999 | 2916.9 µs | 3.01 ms | 1288.9 µs | 4.50 ms | 0.14 ms |

Smallest value of a group, always deleting the current smallest:

| values in group | delete the minimum | put it back | reload engine | scan by hand |
|---:|---:|---:|---:|---:|
| 1000 | 0.7 µs | 0.8 µs | 0.36 ms | 1.2 µs |
| 10000 | 0.8 µs | 0.9 µs | 4.28 ms | 12.0 µs |
| 100000 | 0.8 µs | 1.0 µs | 48.88 ms | 128.7 µs |
| 1000000 | 1.0 µs | 1.1 µs | 604.64 ms | 1223.8 µs |

</details>

## Limits

- Recursion covers reachability only, not shortest paths or arbitrary recursive rules.
- One query uses one core. Separate queries run in parallel from Rust and C, but gain
  little from threads in Python.
- All data has to fit in memory. A file keeps the input, not the engine's state, so
  opening it takes about as long as a first load. The Lean library itself has no saving.
- The bindings run on macOS 15 or later on Apple silicon, and on Linux with glibc 2.34
  or later (such as Ubuntu 22.04) on x86-64 and ARM. Not on Intel Macs or Windows.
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
library built for other languages also comes with GMP, under the LGPL; see the
[bindings guide](bindings/README.md#platforms-and-licences) before distributing it.
