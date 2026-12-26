import DBSPmini
open DBSPmini

/-! Revenue per region: join orders to customers, then sum.

Compares one changed order against (a) reloading the same engine from scratch
and (b) a hand-written, unverified, single-purpose recomputation. -/

abbrev Orders := Batch (Nat × Nat × Nat)   -- customer, (order id, amount)
abbrev Customers := Batch (Nat × Nat)      -- customer, region

def revenue : Query (Orders × Customers) (Batch (Nat × Int)) :=
  Query.fst.join Query.snd
    |>.map (fun (_, (_, amount), region) => (region, amount))
    |>.sum fun amount => amount

def orders (n : Nat) : Orders := (List.range n).map fun i => ((i * 7919 % (n / 10), i, i % 100), 1)
def customers (n : Nat) : Customers := (List.range (n / 10)).map fun c => ((c, c % 50), 1)

@[noinline] def byHand (o : Orders) (c : Customers) : IO Int := do
  let mut region : Std.HashMap Nat Nat := ∅
  for ((c, r), _) in c do region := region.insert c r
  let mut total : Std.HashMap Nat Int := ∅
  for ((c, _, amount), w) in o do
    if let some r := region[c]? then total := total.alter r fun t => some (t.getD 0 + amount * w)
  return total.fold (fun s _ v => s + v) 0

@[noinline] def load (d : Orders × Customers) : IO (Live revenue) :=
  return ((Live.start revenue).push d).1

def answer (l : Live revenue) : Int := l.view.fold (fun s r w => s + r.2 * w) 0

def median (xs : Array Nat) : Nat := (xs.qsort (· < ·))[xs.size / 2]!

/-! ## Reachability from one node -/

def reached : Query (Batch (Unit × Nat) × Batch (Nat × Nat)) (Batch (Unit × Nat)) :=
  Query.fst.reach Query.snd

/-- Hand-written breadth-first search over ready-made arrays of neighbours. -/
@[noinline] def bfs (adj : Array (Array Nat)) : IO Nat := do
  let mut seen := Array.replicate adj.size false |>.set! 0 true
  let mut queue := #[0]
  let mut i := 0
  while h : i < queue.size do
    for c in adj[queue[i]]! do
      unless seen[c]! do
        seen := seen.set! c true
        queue := queue.push c
    i := i + 1
  return queue.size

def adjacency (n : Nat) (es : Array (Nat × Nat)) : Array (Array Nat) :=
  es.foldl (fun m (a, c) => m.modify a (·.push c)) (Array.replicate n #[])

@[noinline] def loadReach (d : Batch (Unit × Nat) × Batch (Nat × Nat)) : IO (Live reached) :=
  return ((Live.start reached).push d).1

def us (t : Nat) := s!"{t / 1000}.{t % 1000 / 100} µs"
def ms (t : Nat) :=
  let frac := t % 1000000 / 10000
  s!"{t / 1000000}.{if frac < 10 then "0" else ""}{frac} ms"

def reachRow (name : String) (n : Nat) (es picks : Array (Nat × Nat)) : IO Bool := do
  let input : Batch (Unit × Nat) × Batch (Nat × Nat) := ([(((), 0), 1)], es.toList.map (·, 1))
  let adj := adjacency n es
  let mut tLoad := #[]
  let mut tHand := #[]
  let mut l := Live.start reached
  let mut size := 0
  for _ in [0:5] do
    let t0 ← IO.monoNanosNow
    l ← loadReach input
    let t1 ← IO.monoNanosNow
    size ← bfs adj
    let t2 ← IO.monoNanosNow
    tLoad := tLoad.push (t1 - t0)
    tHand := tHand.push (t2 - t1)
  if l.view.size != size then return false
  let mut removes := #[]
  let mut adds := #[]
  for h : i in [0:picks.size] do
    let e := picks[i]
    let t0 ← IO.monoNanosNow
    l := (l.push ([], [(e, -1)])).1
    let t1 ← IO.monoNanosNow
    if i < 20 then
      let without ← bfs (adjacency n (es.erase e))
      if l.view.size != without then return false
    let t2 ← IO.monoNanosNow
    l := (l.push ([], [(e, 1)])).1
    let t3 ← IO.monoNanosNow
    removes := removes.push (t1 - t0)
    adds := adds.push (t3 - t2)
  if l.view.size != size then return false
  let mean (xs : Array Nat) := xs.foldl (· + ·) 0 / xs.size
  let worst (xs : Array Nat) := xs.foldl max 0
  IO.println s!"| {name} | {es.size} | {us (mean removes)} | {ms (worst removes)} | {us (mean adds)} | {ms (median tLoad)} | {ms (median tHand)} |"
  return true

def reachBench : IO Bool := do
  IO.println "\n| graph | edges | remove (mean) | remove (worst) | add (mean) | reload engine | by hand |"
  IO.println "|---|---:|---:|---:|---:|---:|---:|"
  IO.setRandSeed 7
  for n in [1000, 10000, 100000] do
    let es ← (Array.range (4 * n)).mapM fun _ => return (← IO.rand 0 (n - 1), ← IO.rand 0 (n - 1))
    -- Repeated edges would make removing one copy a no-op.
    let es := (Std.HashSet.ofList es.toList).toArray
    let picks ← (Array.range 2000).mapM fun _ => return es[← IO.rand 0 (es.size - 1)]!
    unless ← reachRow "random" n es picks do return false
  -- The worst shape: a single path, cut in the middle, loses everything after the cut.
  let n := 10000
  let es := (Array.range (n - 1)).map fun i => (i, i + 1)
  reachRow "path, cut halfway" n es (Array.replicate 20 (n / 2, n / 2 + 1))

/-! ## Smallest value of one group, always deleting the current smallest -/

def least : Query (Batch (Unit × Nat)) (Batch (Unit × Nat)) := Query.input.min

@[noinline] def scanMin (xs : Array Nat) : IO Nat := return xs.foldl Nat.min xs[0]!

@[noinline] def loadMin (d : Batch (Unit × Nat)) : IO (Live least) :=
  return ((Live.start least).push d).1

def minBench : IO Bool := do
  IO.println "\n| values in group | delete the minimum | put it back | reload engine | scan by hand |"
  IO.println "|---:|---:|---:|---:|---:|"
  let updates := 500
  for n in [1000, 10000, 100000, 1000000] do
    -- 7919 is prime and does not divide n, so this visits 0 … n-1 once, out of order.
    let xs := (Array.range n).map fun i => i * 7919 % n
    let input : Batch (Unit × Nat) := xs.toList.map fun v => (((), v), 1)
    let mut tLoad := #[]
    let mut tHand := #[]
    let mut l := Live.start least
    let mut hand := 1
    for _ in [0:5] do
      let t0 ← IO.monoNanosNow
      l ← loadMin input
      let t1 ← IO.monoNanosNow
      hand ← scanMin xs
      let t2 ← IO.monoNanosNow
      tLoad := tLoad.push (t1 - t0)
      tHand := tHand.push (t2 - t1)
    if l.view.toList != [(((), hand), 1)] then return false
    let t0 ← IO.monoNanosNow
    for v in [0:updates] do l := (l.push [(((), v), -1)]).1
    let t1 ← IO.monoNanosNow
    if l.view.toList != [(((), updates), 1)] then return false
    let t2 ← IO.monoNanosNow
    for i in [0:updates] do l := (l.push [(((), updates - 1 - i), 1)]).1
    let t3 ← IO.monoNanosNow
    if l.view.toList != [(((), 0), 1)] then return false
    IO.println s!"| {n} | {us ((t1 - t0) / updates)} | {us ((t3 - t2) / updates)} | {ms (median tLoad)} | {us (median tHand)} |"
  return true

def main : IO UInt32 := do
  IO.println "| orders | one change | reload engine | by hand | speedup vs reload | vs by hand |"
  IO.println "|---:|---:|---:|---:|---:|---:|"
  let updates := 10000
  for n in [1000, 10000, 100000, 1000000] do
    let o := orders n
    let c := customers n
    let mut tLoad := #[]
    let mut tHand := #[]
    let mut hand := 0
    let mut l := Live.start revenue
    for _ in [0:5] do
      let t0 ← IO.monoNanosNow
      l ← load (o, c)
      let t1 ← IO.monoNanosNow
      hand ← byHand o c
      let t2 ← IO.monoNanosNow
      tLoad := tLoad.push (t1 - t0)
      tHand := tHand.push (t2 - t1)
    if answer l != hand then IO.eprintln "answers differ"; return 1
    -- Each change moves one existing order to a new amount.
    let changes : Array Orders := (Array.range updates).map fun j =>
      let i := j * 31 % n
      let k := i * 7919 % (n / 10)
      let v := j / n   -- how often this order has changed already
      [((k, i, i % 100 + v), -1), ((k, i, i % 100 + v + 1), 1)]
    let mut emitted := 0
    let t0 ← IO.monoNanosNow
    for d in changes do
      let (l', out) := l.push (d, [])
      l := l'
      emitted := emitted + out.length
    let t1 ← IO.monoNanosNow
    if answer l != hand + updates then IO.eprintln "answers differ after changes"; return 1
    let one := (t1 - t0) / updates
    IO.println s!"| {n} | {us one} | {ms (median tLoad)} | {ms (median tHand)} | {median tLoad / one}× | {median tHand / one}× |"
  unless ← reachBench do IO.eprintln "reachability answers differ"; return 1
  unless ← minBench do IO.eprintln "minimum answers differ"; return 1
  return 0
