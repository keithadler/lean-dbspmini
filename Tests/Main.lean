import DBSPmini
open DBSPmini

/-! The proofs say `step` matches `spec`. These tests run the compiled binary,
so they also exercise what proofs do not cover: the compiler, the runtime, and
whether `spec` says what we intended (via hand-computed answers). -/

abbrev In := Batch (Nat × Nat) × Batch (Nat × Nat)

def joined : Query In (Batch (Nat × Nat × Nat)) := Query.fst.join Query.snd
def sums : Query In (Batch (Nat × Int)) := joined.sum fun (a, b) => a * b
def counts : Query In (Batch (Nat × Int)) := joined.count
def pairs : Query In (Batch (Nat × Nat)) := joined.map (·.2) |>.distinct
def mixed : Query In (Batch (Nat × Nat)) :=
  let evens := Query.fst.filter fun (k, _) => k % 2 == 0
  evens.union Query.snd |>.union (evens.minus Query.snd) |>.distinct
def diff : Query In (Batch (Nat × Nat)) :=
  Query.fst.minus Query.snd |>.flatMap fun (k, v) => [((v, k), 2), ((k, k), -1)]

def reached : Query In (Batch (Nat × Nat)) := Query.fst.reach Query.snd
def closed : Query In (Batch (Nat × Nat)) := Query.snd.closure
/-- Recursion in the middle of a query, with operators before and after it. -/
def nested : Query In (Batch (Nat × Int)) :=
  (Query.fst.filter fun (k, _) => k != 0).reach (Query.snd.union Query.fst) |>.count

def least : Query In (Batch (Nat × Nat)) := Query.fst.min
def greatest : Query In (Batch (Nat × Nat)) := Query.fst.max
/-- For each key on the right, the largest joined value, then the smallest of those per value. -/
def layered : Query In (Batch (Nat × Nat)) :=
  joined.map (fun (k, a, b) => (k, a * b)) |>.max |>.map (fun (k, v) => (v % 3, k)) |>.min

/-- Reachability by repeated relaxation over all node pairs. Shares no code with
the library, so it checks the definition as well as the engine. -/
def slowReach (x : In) : Batch (Nat × Nat) := Id.run do
  let n := 5
  let has (b : Batch (Nat × Nat)) (p : Nat × Nat) :=
    decide (0 < (b.filter (·.1 == p)).foldl (fun s r => s + r.2) 0)
  let mut m := Array.ofFn (n := n * n) fun i => has x.1 (i.val / n, i.val % n)
  for _ in [0:n] do
    for t in [0:n] do
      for a in [0:n] do
        for c in [0:n] do
          if m[t * n + a]! && has x.2 (a, c) then m := m.set! (t * n + c) true
  return (List.range (n * n)).filterMap fun i => if m[i]! then some ((i / n, i % n), 1) else none

def same {α : Type} [DecidableEq α] (x y : Batch α) : Bool :=
  (x ++ y).all fun r => Batch.weight x r.1 == Batch.weight y r.1

def fuzzReach (runs steps : Nat) : IO Nat := do
  let mut bad := 0
  for _ in [0:runs] do
    let mut l := Live.start reached
    let mut c := Live.start closed
    let mut total : In := ([], [])
    for _ in [0:steps] do
      let small := do rowsOf (← IO.rand 0 3)
      let d := (← small, ← small)
      total := (total.1 ++ d.1, total.2 ++ d.2)
      l := (l.push d).1
      c := (c.push d).1
      unless same l.view.toList (slowReach total)
        && same c.view.toList (slowReach (total.2, total.2)) do bad := bad + 1
  IO.println s!"{if bad == 0 then "ok  " else "FAIL"} reach and closure vs independent checker: {runs * steps} random changes"
  return bad
where rowsOf (n : Nat) : IO (Batch (Nat × Nat)) :=
  (List.range n).mapM fun _ => do
    return ((← IO.rand 0 4, ← IO.rand 0 4), (← IO.rand 0 4 : Int) - 2)

/-- Smallest and largest values found by trying every value in turn. Shares no
code with the library. -/
def slowExtremes (x : Batch (Nat × Nat)) : Batch (Nat × Nat) × Batch (Nat × Nat) :=
  let present (k v : Nat) := decide (0 < (x.filter (·.1 == (k, v))).foldl (fun s r => s + r.2) 0)
  let pick (order : List Nat) := (List.range 5).filterMap fun k =>
    (order.find? (present k)).map fun v => ((k, v), 1)
  (pick (List.range 5), pick (List.range 5).reverse)

def fuzzExtremes (runs steps : Nat) : IO Nat := do
  let mut bad := 0
  for _ in [0:runs] do
    let mut lo := Live.start least
    let mut hi := Live.start greatest
    let mut total : Batch (Nat × Nat) := []
    for _ in [0:steps] do
      let d ← rows (← IO.rand 0 5)
      total := total ++ d
      lo := (lo.push (d, [])).1
      hi := (hi.push (d, [])).1
      let want := slowExtremes total
      unless same lo.view.toList want.1 && same hi.view.toList want.2 do bad := bad + 1
  IO.println s!"{if bad == 0 then "ok  " else "FAIL"} min and max vs independent checker: {runs * steps} random changes"
  return bad
where rows (n : Nat) : IO (Batch (Nat × Nat)) :=
  (List.range n).mapM fun _ => do
    return ((← IO.rand 0 4, ← IO.rand 0 4), (← IO.rand 0 4 : Int) - 2)

def rows (n : Nat) : IO (Batch (Nat × Nat)) :=
  (List.range n).mapM fun _ => do
    return ((← IO.rand 0 4, ← IO.rand 0 4), (← IO.rand 0 4 : Int) - 2)

def fuzz {β : Type} [DecidableEq β] [Hashable β] (name : String) (q : Query In (Batch β))
    (runs steps : Nat) : IO Nat := do
  let mut bad := 0
  for _ in [0:runs] do
    let mut l := Live.start q
    let mut total : In := ([], [])
    for _ in [0:steps] do
      let d := (← rows (← IO.rand 0 5), ← rows (← IO.rand 0 5))
      let before := q.spec total
      total := (total.1 ++ d.1, total.2 ++ d.2)
      let (l', out) := l.push d
      l := l'
      unless same l.view.toList (q.spec total) && same (before ++ out) (q.spec total)
          && l.view.toList.all (·.2 != 0) do bad := bad + 1
  IO.println s!"{if bad == 0 then "ok  " else "FAIL"} {name}: {runs * steps} random changes"
  return bad

def check (name : String) (b : Bool) : IO Nat := do
  IO.println s!"{if b then "ok  " else "FAIL"} {name}"
  return if b then 0 else 1

def main : IO UInt32 := do
  IO.setRandSeed 20261225
  let mut bad := 0
  -- Scanning a large batch must not need a deep stack.
  let large : Batch Nat := (3, 4) :: List.replicate 500000 (7, -2)
  bad := bad + (← check "large batch weight" (Batch.weight large 7 == -1000000))
  bad := bad + (← check "large batch weighted sum" (Batch.lsum Int.ofNat large == -6999988))
  -- Answers worked out by hand.
  let x : In := ([((1, 10), 1), ((1, 20), 2), ((2, 5), 1)], [((1, 3), 1), ((3, 9), 1)])
  bad := bad + (← check "join, by hand"
    (same (Live.run joined [x]).view.toList [((1, 10, 3), 1), ((1, 20, 3), 2)]))
  bad := bad + (← check "sum, by hand" (same (Live.run sums [x]).view.toList [((1, 150), 1)]))
  bad := bad + (← check "count, by hand" (same (Live.run counts [x]).view.toList [((1, 3), 1)]))
  bad := bad + (← check "distinct, by hand"
    (same (Live.run pairs [x]).view.toList [((10, 3), 1), ((20, 3), 1)]))
  let undo : In := (Batch.scale (-1) x.1, Batch.scale (-1) x.2)
  let (joinState, _) := (Op.join.step ((Op.join (κ := Nat) (α := Nat) (β := Nat)).step
    Op.join.init x).1 undo)
  bad := bad + (← check "undoing every change frees all join state"
    (joinState.1.isEmpty && joinState.2.isEmpty))
  bad := bad + (← check "undoing every change empties the view"
    (Live.run sums [x, undo]).view.isEmpty)
  -- A cycle a → b → a must fall when its only outside support goes, and a change
  -- that swaps the support must not make the survivors flicker.
  let (s, t, a, b) := (0, 1, 2, 3)
  let steps : List (In × Batch (Nat × Nat)) := [
    (([((9, s), 1)], [((s, a), 1), ((a, b), 1), ((b, a), 1)]), [((9, s), 1), ((9, a), 1), ((9, b), 1)]),
    (([], [((s, a), -1)]), [((9, a), -1), ((9, b), -1)]),
    (([], [((s, a), 1)]), [((9, a), 1), ((9, b), 1)]),
    (([((9, s), -1), ((9, t), 1)], [((s, a), -1), ((t, b), 1)]), [((9, s), -1), ((9, t), 1)])]
  let mut lr := Live.start reached
  for (d, want) in steps, i in [1, 2, 3, 4] do
    let (l', out) := lr.push d
    lr := l'
    bad := bad + (← check s!"cycle, step {i}" (out.length == want.length && same out want))
  -- Deleting the best value must uncover the next one, and only real changes are emitted.
  let bids : List (Batch (Nat × Nat) × Batch (Nat × Nat)) := [
    ([((1, 30), 1), ((1, 20), 1), ((1, 20), 1)], [((1, 20), 1)]),
    ([((1, 20), -1)], []),
    ([((1, 20), -1)], [((1, 20), -1), ((1, 30), 1)]),
    ([((1, 10), 1), ((1, 10), -1)], []),
    ([((1, 30), -1)], [((1, 30), -1)])]
  let mut lm := Live.start least
  for (d, want) in bids, i in [1, 2, 3, 4, 5] do
    let (l', out) := lm.push (d, [])
    lm := l'
    bad := bad + (← check s!"min after deletions, step {i}" (out.length == want.length && same out want))
  bad := bad + (← fuzzExtremes 200 40)
  bad := bad + (← fuzz "min" least 100 30)
  bad := bad + (← fuzz "max" greatest 100 30)
  bad := bad + (← fuzz "join, map, max, map, min" layered 100 30)
  bad := bad + (← fuzzReach 200 40)
  bad := bad + (← fuzz "reach" reached 60 25)
  bad := bad + (← fuzz "filter, union, reach, count" nested 60 25)
  bad := bad + (← fuzz "join" joined 100 30)
  bad := bad + (← fuzz "join, sum" sums 100 30)
  bad := bad + (← fuzz "join, count" counts 100 30)
  bad := bad + (← fuzz "join, map, distinct" pairs 100 30)
  bad := bad + (← fuzz "filter, union, minus, distinct" mixed 100 30)
  bad := bad + (← fuzz "minus, flatMap" diff 100 30)
  IO.println (if bad == 0 then "all passed" else s!"{bad} failures")
  return if bad == 0 then 0 else 1
