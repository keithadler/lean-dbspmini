# lean-dbspmini

Incremental queries for Lean 4. When the data changes, the answer is updated
without recomputing everything, and the correctness proof covers the code that
actually runs. No dependencies beyond Lean itself.

```lean
import DBSPmini
open DBSPmini

abbrev Orders := Batch (Nat × Nat × Nat)   -- customer, (order id, amount)
abbrev Customers := Batch (Nat × Nat)      -- customer, region

def revenue : Query (Orders × Customers) (Batch (Nat × Int)) :=
  Query.fst.join Query.snd
    |>.map (fun (_, (_, amount), region) => (region, amount))
    |>.sum fun amount => amount

#eval
  let live := Live.start revenue
  -- Order 100 for 25, by customer 1, who is in region 7.
  let (live, _) := live.push ([((1, 100, 25), 1)], [((1, 7), 1)])
  -- Correct the amount to 40: delete the old row, insert the new one.
  let (live, change) := live.push ([((1, 100, 25), -1), ((1, 100, 40), 1)], [])
  (live.view.toList, change)
```

A change is a list of rows with signed counts: `+1` inserts, `-1` deletes.
`push` returns the updated view and the net change to the answer.

## The guarantee

Every `Query` carries a plain definition (`spec`, recompute from scratch), the
incremental code (`step`), and a proof that they agree. A query cannot be built
without the proof, and combining queries combines their proofs.

```lean
theorem Live.live_correct (q : Query α (Batch β)) (ds : List α) (b : β) :
    (run q ds).view.weight b = Batch.weight (q.spec (ds.foldl Change.add Change.zero)) b
```

After any sequence of changes, the live view equals a full recomputation.
`Live.push_change` says the same of each emitted change. There is no `sorry`,
and `Tests/Audit.lean` fails the build if a result gains a new axiom.

**What you still trust:** Lean's kernel, compiler and runtime, the C compiler,
and that `spec` says what you meant. The specs have their own short
characterisations: `weight_joinSpec`, `weight_reduceSpec`, `weight_distinct_spec`, `weight_reachSpec`.

## Recursion

`reach` follows edges for any number of steps, and `closure` is transitive
closure. Edges and starting points can be added and removed in any order, and
cycles are allowed.

```lean
-- (user, group) memberships and (group, parent group) nesting
def access : Query (Batch (Nat × Nat) × Batch (Nat × Nat)) (Batch (Nat × Nat)) :=
  Query.fst.reach Query.snd   -- every group each user belongs to, directly or not
```

The meaning is an ordinary inductive definition, `Reachable`, and
`weight_reachSpec` proves the answer contains exactly the reachable rows, once
each.

The hard case is deletion: if `a` and `b` only point at each other, neither may
keep the other alive. Every reached row has a rank and may only rely on a seed or
on a row of strictly smaller rank, so a cycle cannot support itself.

## Operators

`map`, `filter`, `flatMap`, `keyBy`, `union`, `minus`, `join`, `distinct`,
`count`, `sum`, `average`, `reach`, `closure`. To add one, supply a `Query` with
its proof; stateless operators need only `Query.linear`.

## Benchmark

From `lake exe bench` on Apple silicon with Lean 4.37.1. "By hand" is a
single-purpose, unverified Lean program, and is the fairer comparison.

Revenue per region, one order changed (mean of 10,000 changes):

| orders | one change | reload engine | by hand | speedup vs reload | vs by hand |
|---:|---:|---:|---:|---:|---:|
| 1000 | 1.9 µs | 0.47 ms | 0.03 ms | 239× | 17× |
| 10000 | 2.1 µs | 4.82 ms | 0.41 ms | 2242× | 192× |
| 100000 | 3.3 µs | 71.75 ms | 4.28 ms | 21124× | 1260× |
| 1000000 | 3.9 µs | 807.75 ms | 59.39 ms | 204547× | 15040× |

Nodes reachable from one node, one edge removed and put back (mean of 2,000
edges; 20 for the path). "By hand" is a breadth-first search over ready-made
arrays, not counting the time to build them:

| graph | edges | remove (mean) | remove (worst) | add (mean) | reload engine | by hand |
|---|---:|---:|---:|---:|---:|---:|
| random | 3988 | 2.6 µs | 0.21 ms | 1.0 µs | 1.58 ms | 0.05 ms |
| random | 39993 | 8.9 µs | 1.62 ms | 1.8 µs | 23.88 ms | 0.81 ms |
| random | 399991 | 23.7 µs | 7.08 ms | 1.8 µs | 878.09 ms | 20.40 ms |
| path, cut halfway | 9999 | 4138.3 µs | 7.05 ms | 1776.4 µs | 5.76 ms | 0.21 ms |

Where this library loses:

- **Loading.** The first load is many times slower than the hand-written
  program. For data that is read once and never changes, use that.
- **Changes with large effects.** Cost follows the number of rows affected. The
  path row shows it: half the graph changes, and a fresh search is faster.
- **Busy rows.** A change to a row that joins with many others, or to a node with
  many incoming edges, costs time proportional to them.

## Limits

- Recursion covers reachability and transitive closure, not arbitrary recursive
  rules such as shortest paths or mutual recursion.
- No `min` or `max` yet.
- Single-threaded and in memory.
- No comparison with Feldera or Differential Dataflow has been made.
- No C, Python or Rust bindings yet.

## Credits

The theory is DBSP: Budiu, Chajed, McSherry, Ryzhyk and Tannen,
[*DBSP: Automatic Incremental View Maintenance for Rich Query Languages*](https://arxiv.org/abs/2203.16684).
The rank technique for deletions is
in the spirit of Even and Shiloach's decremental connectivity algorithm (1981).
Tej Chajed first [formalized it in Lean](https://github.com/tchajed/database-stream-processing-theory),
later [ported to Lean 4](https://github.com/gordeev-automations/semantics).
This library shares no code with them. It is an independent project,
not affiliated with the DBSP authors or Feldera.

## Develop

```bash
lake build && lake test
```

## License

Copyright 2026 Keith Adler. Licensed under the [Apache License 2.0](LICENSE).
