import DBSPmini.Extreme
import DBSPmini.Live
import DBSPmini.ReachProof

/-! # Writing queries

Queries chain left to right, so Lean infers the row types:

    Query.fst.join Query.snd
      |>.map (fun (_, (_, amount), region) => (region, amount))
      |>.sum fun amount => amount

`Query.input`, `Query.fst` and `Query.snd` name the inputs. Each operator here is
`q >>> Op.…`, so every query built this way is correct by construction. -/

namespace DBSPmini.Query

variable {ι α β κ γ : Type} [Change ι]
variable [DecidableEq α] [DecidableEq β] [DecidableEq κ] [DecidableEq γ]

/-- Apply `f` to every row. -/
def map (q : Query ι (Batch α)) (f : α → β) : Query ι (Batch β) := q.comp (Op.map f)

/-- Keep the rows satisfying `p`. -/
def filter (q : Query ι (Batch α)) (p : α → Bool) : Query ι (Batch α) := q.comp (Op.filter p)

/-- Replace every row by a batch of rows. -/
def flatMap (q : Query ι (Batch α)) (f : α → Batch β) : Query ι (Batch β) := q.comp (Op.flatMap f)

/-- Pair every row with a key, ready for `join`, `count` or `sum`. -/
def keyBy (q : Query ι (Batch α)) (key : α → κ) : Query ι (Batch (κ × α)) :=
  q.map fun a => (key a, a)

/-- Rows of both queries (SQL `UNION ALL`). -/
def union (l r : Query ι (Batch α)) : Query ι (Batch α) := (both l r).comp Op.union

/-- Weights of `l` minus weights of `r`. -/
def minus (l r : Query ι (Batch α)) : Query ι (Batch α) := (both l r).comp Op.minus

variable [Hashable α] [Hashable β] [Hashable κ] [Hashable γ]

/-- Pair up rows with equal keys. -/
def join (l : Query ι (Batch (κ × α))) (r : Query ι (Batch (κ × β))) :
    Query ι (Batch (κ × α × β)) := (both l r).comp Op.join

/-- Each row with positive weight, exactly once. -/
def distinct (q : Query ι (Batch α)) : Query ι (Batch α) := q.comp Op.distinct

omit [Hashable α] in
/-- Rows per key. -/
def count (q : Query ι (Batch (κ × α))) : Query ι (Batch (κ × Int)) := q.comp Op.count

omit [Hashable α] in
/-- Total of `μ` per key. -/
def sum (q : Query ι (Batch (κ × α))) (μ : α → Int) : Query ι (Batch (κ × Int)) :=
  q.comp (Op.sum μ)

omit [Hashable α] in
/-- Total of `μ` and number of rows per key. -/
def average (q : Query ι (Batch (κ × α))) (μ : α → Int) : Query ι (Batch (κ × Int × Int)) :=
  q.comp (Op.average μ)

/-- Smallest present value per key. A key with no present values has no row. -/
def min [Ord α] [Std.TransOrd α] [Std.LawfulEqOrd α] (q : Query ι (Batch (κ × α))) :
    Query ι (Batch (κ × α)) := q.comp Op.min

/-- Largest present value per key. A key with no present values has no row. -/
def max [Ord α] [Std.TransOrd α] [Std.LawfulEqOrd α] (q : Query ι (Batch (κ × α))) :
    Query ι (Batch (κ × α)) := q.comp Op.max

/-- Follow edges, however many steps it takes. `starts` holds `(tag, node)` rows and
`edges` holds `(from, to)` rows; the answer holds `(tag, node)` for every node the
tag can reach. Cycles are fine. -/
def reach (starts : Query ι (Batch (κ × α))) (edges : Query ι (Batch (α × α))) :
    Query ι (Batch (κ × α)) := (both starts edges).comp Op.reach

/-- Transitive closure: `(a, b)` whenever a path of one or more edges leads from
`a` to `b`. -/
def closure (edges : Query ι (Batch (α × α))) : Query ι (Batch (α × α)) := edges.reach edges

end DBSPmini.Query
