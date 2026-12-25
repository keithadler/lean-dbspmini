import DBSPmini
open DBSPmini

/-! A tiny rules engine. A conclusion holds while at least one piece of evidence
supports it. Replacing the evidence must not make the conclusion flicker. -/

abbrev Rule := String × String     -- (evidence, conclusion)
abbrev Fact := String × Unit       -- (evidence, ())

/-- Conclusions supported by at least one known fact. -/
def conclusions : Query (Batch Rule × Batch Fact) (Batch String) :=
  Query.fst.join Query.snd |>.map (fun (_, c, _) => c) |>.distinct

/-- The guarantee, for this very query and any history of changes. -/
example (history : List (Batch Rule × Batch Fact)) (c : String) :
    (Live.run conclusions history).view.weight c =
      Batch.weight (conclusions.spec (history.foldl Change.add Change.zero)) c :=
  Live.live_correct ..

def main : IO Unit := do
  let mut engine := Live.start conclusions
  for (what, change) in ([
      ("evidence A supports 'alert'", ([(("A", "alert"), 1)], [(("A", ()), 1)])),
      ("replace A with B", ([(("A", "alert"), -1), (("B", "alert"), 1)],
                            [(("A", ()), -1), (("B", ()), 1)])),
      ("withdraw B", ([], [(("B", ()), -1)]))] : List (String × Batch Rule × Batch Fact)) do
    let (next, delta) := engine.push change
    engine := next
    IO.println s!"{what}: change {delta}, now {engine.view.toList.map (·.1)}"
