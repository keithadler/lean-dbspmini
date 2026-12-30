import DBSPmini
open DBSPmini

/-! A straight-line fit that follows its data. Least squares needs only five totals,
so adding or deleting a point updates those and never rereads the other points. -/

abbrev Points := Batch (Int × Int)  -- hours studied, exam score

inductive Total where
  | n | x | y | xy | xx
  deriving DecidableEq, Hashable, Repr

/-- The five totals. Each point contributes one row to each. -/
def totals : Query Points (Batch (Total × Int)) :=
  Query.input.flatMap (fun (x, y) =>
      [((.n, 1), 1), ((.x, x), 1), ((.y, y), 1), ((.xy, x * y), 1), ((.xx, x * x), 1)])
    |>.sum fun v => v

/-- The totals are exact after any history of changes. The division in `fit` is
ordinary floating point and is not covered. -/
example (history : List Points) (r : Total × Int) :
    (Live.run totals history).view.weight r =
      Batch.weight (totals.spec (history.foldl Change.add Change.zero)) r :=
  Live.live_correct ..

/-- Slope and intercept, or `none` if the points do not determine a line. -/
def fit (l : Live totals) : Option (Float × Float) :=
  let rows := l.view.toList
  let get (t : Total) : Int := (rows.find? (·.1.1 == t)).elim 0 (·.1.2)
  let d := get .n * get .xx - get .x * get .x
  if d = 0 then none else some
    (Float.ofInt (get .n * get .xy - get .x * get .y) / Float.ofInt d,
     Float.ofInt (get .y * get .xx - get .x * get .xy) / Float.ofInt d)

def main : IO Unit := do
  let mut live := Live.start totals
  for (what, change) in ([
      ("one point", [((1, 36), 1)]),
      ("two more", [((2, 42), 1), ((3, 48), 1)]),
      ("add an outlier", [((4, 10), 1)]),
      ("delete it", [((4, 10), -1)])] : List (String × Points)) do
    live := (live.push change).1
    match fit live with
    | none => IO.println s!"{what}: no line yet"
    | some (slope, intercept) => IO.println s!"{what}: score = {slope} * hours + {intercept}"
