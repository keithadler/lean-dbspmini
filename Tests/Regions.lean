import Bench.Main

open DBSPmini

/-! Run with `lake env lean Tests/Regions.lean` after building the benchmark.
Check the full view outside the timed loop. The grand total alone would miss
an update credited to the wrong region. -/

def checkRegions : IO Unit := do
  let n := 1000000
  let updates := 10000
  let mut live ← load (orders n, customers n)
  -- Customer IDs wrap at 100,000, a multiple of 50, and 7919 mod 50 = 19.
  -- Compute the expected region directly from the order ID without a join.
  let region := fun (i : Nat) => i * 19 % 50
  let mut totals : Array Int := Array.replicate 50 0
  for i in [0:n] do
    totals := totals.modify (region i) (· + Int.ofNat (i % 100))
  for j in [0:updates + 1] do
    if live.view.size != 50 then
      throw (IO.userError s!"step {j}: expected 50 regions, got {live.view.size}")
    for r in [0:50] do
      if live.view.weight (r, totals[r]!) != 1 then
        throw (IO.userError s!"step {j}: expected region {r} to have revenue {totals[r]!}")
    if j < updates then
      let i := j * 31 % n
      let k := i * 7919 % (n / 10)
      let change : Orders := [((k, i, i % 100), -1), ((k, i, i % 100 + 1), 1)]
      live := (live.push (change, [])).1
      totals := totals.modify (region i) (· + 1)
  IO.println s!"{(updates + 1) * 50} regional totals passed"

#eval checkRegions
