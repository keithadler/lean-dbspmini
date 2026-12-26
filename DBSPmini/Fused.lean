import DBSPmini.Join
import DBSPmini.Reduce

/-! # Fused operators

`q.map f |>.join …` builds an intermediate list for every step. The operators
here do the same work in one pass. Each is defined by `withStep`, which demands
a proof that the faster step returns exactly what the plain one does, so they
inherit the plain operators' meaning and correctness. -/

namespace DBSPmini

/-- The same query with a different, provably equal, implementation of `step`. -/
def Query.withStep {α β : Type} [Change α] [Change β] (q : Query α β)
    (step : q.State → α → q.State × β) (h : ∀ s d, step s d = q.step s d) : Query α β where
  spec := q.spec
  State := q.State
  init := q.init
  step := step
  Inv := q.Inv
  spec_congr := q.spec_congr
  spec_zero := q.spec_zero
  inv_init := q.inv_init
  inv_step d hs := by rw [h]; exact q.inv_step d hs
  correct d hs := by rw [h]; exact q.correct d hs

namespace Op
open Batch
variable {α β β' κ γ : Type} [DecidableEq α] [DecidableEq β] [DecidableEq β'] [DecidableEq κ]
  [DecidableEq γ] [Hashable α] [Hashable β'] [Hashable κ]

section Join
variable (kl : α → κ) (kr : β → κ) (vr : β → β') (out : α → β' → γ)

/-- Pair rows with `kl a = kr b` and return `out a (vr b)`: the plain version. -/
def joinPlain : Query (Batch α × Batch β) (Batch γ) :=
  (Query.both (Query.fst.comp (map fun a => (kl a, a))) (Query.snd.comp (map fun b => (kr b, vr b)))).comp
    (join.comp (map fun r => out r.2.1 r.2.2))

omit [DecidableEq β] [DecidableEq γ] [DecidableEq β'] [DecidableEq α] [Hashable α] in
theorem flatMap_group_empty [DecidableEq β'] (r : Index κ β') (h : r.isEmpty) (da : Batch α) :
    (da.flatMap fun a => (r.group (kl a.1)).toList.map fun s => (out a.1 s.1, a.2 * s.2)) = [] := by
  have : ∀ k, r.group k = ∅ := fun k => by
    simp [Index.group, Std.HashMap.getElem?_of_isEmpty h]
  simp [this]

/-- `joinPlain` in one pass over each side. -/
def joinOn : Query (Batch α × Batch β) (Batch γ) :=
  (joinPlain kl kr vr out).withStep
    (fun (u, (l, r), v) (da, db) =>
      let o := if r.isEmpty then [] else da.flatMap fun a =>
        (r.group (kl a.1)).toList.map fun s => (out a.1 s.1, a.2 * s.2)
      let l := da.foldl (fun t a => t.add (kl a.1) a.1 a.2) l
      let o := o ++ db.flatMap fun b =>
        let b' := vr b.1
        (l.group (kr b.1)).toList.map fun s => (out s.1 b', b.2 * s.2)
      ((u, (l, db.foldl (fun t b => t.add (kr b.1) (vr b.1) b.2) r), v), o))
    (fun (u, (l, r), v) (da, db) => by
      have h1 : l.addBatch (da.map fun a => ((kl a.1, a.1), a.2))
          = da.foldl (fun t a => t.add (kl a.1) a.1 a.2) l := by
        rw [Index.addBatch, List.foldl_map]
      have h2 : r.addBatch (db.map fun b => ((kr b.1, vr b.1), b.2))
          = db.foldl (fun t b => t.add (kr b.1) (vr b.1) b.2) r := by
        rw [Index.addBatch, List.foldl_map]
      have h3 : (probeRight r (da.map fun a => ((kl a.1, a.1), a.2))).map
            (fun x => (out x.1.2.1 x.1.2.2, x.2))
          = if r.isEmpty then [] else da.flatMap fun a =>
              (r.group (kl a.1)).toList.map fun s => (out a.1 s.1, a.2 * s.2) := by
        split
        · rename_i h
          rw [← flatMap_group_empty kl out r h da]
          simp [probeRight, Batch.bind, scale, Trace.toBatch, List.map_flatMap, List.flatMap_map,
            Function.comp_def]
        · simp [probeRight, Batch.bind, scale, Trace.toBatch, List.map_flatMap, List.flatMap_map,
            Function.comp_def]
      have h4 : ∀ l : Index κ α, (probeLeft l (db.map fun b => ((kr b.1, vr b.1), b.2))).map
            (fun x => (out x.1.2.1 x.1.2.2, x.2))
          = db.flatMap fun b => (l.group (kr b.1)).toList.map
              fun s => (out s.1 (vr b.1), b.2 * s.2) := by
        intro l
        simp [probeLeft, Batch.bind, scale, Trace.toBatch, List.map_flatMap, List.flatMap_map,
          Function.comp_def]
      show _ = (((u, (l.addBatch (da.map fun a => ((kl a.1, a.1), a.2)),
          r.addBatch (db.map fun b => ((kr b.1, vr b.1), b.2))), v),
        (probeRight r (da.map fun a => ((kl a.1, a.1), a.2))
          ++ probeLeft (l.addBatch (da.map fun a => ((kl a.1, a.1), a.2)))
            (db.map fun b => ((kr b.1, vr b.1), b.2))).map fun x => (out x.1.2.1 x.1.2.2, x.2)))
      rw [List.map_append, h3, h4, h1, h2]
      rfl)
end Join

/-- Group by `key` and total `μ`: the plain version. -/
def reducePlain (key : α → κ) (μ : α → Int) (o : Agg → Option β') (h0 : o Agg.zero = none) :
    Query (Batch α) (Batch (κ × β')) := (map fun a => (key a, a)).comp (reduce μ o h0)

/-- `reducePlain` in one pass. -/
def reduceOn (key : α → κ) (μ : α → Int) (o : Agg → Option β') (h0 : o Agg.zero = none) :
    Query (Batch α) (Batch (κ × β')) :=
  (reducePlain key μ o h0).withStep
    (fun (u, t) d =>
      let changed : Aggs κ := d.foldl (fun t r => t.alter (key r.1) fun g =>
        some ((g.getD Agg.zero).add ⟨r.2, μ r.1 * r.2⟩)) ∅
      let (t, out) := changed.fold (updateGroup o) (t, [])
      ((u, t), out))
    (fun (u, t) d => by
      show _ = ((u, (updateGroups μ o t (d.map fun a => ((key a.1, a.1), a.2))).1),
        (updateGroups μ o t (d.map fun a => ((key a.1, a.1), a.2))).2)
      simp only [updateGroups, summarise, List.foldl_map]
      rfl)

/-- Rows per `key`. -/
def countOn (key : α → κ) : Query (Batch α) (Batch (κ × Int)) :=
  reduceOn key (fun _ => 0) (fun g => if g.count = 0 then none else some g.count) rfl

/-- Total of `μ` per `key`. -/
def sumOn (key : α → κ) (μ : α → Int) : Query (Batch α) (Batch (κ × Int)) :=
  reduceOn key μ (fun g => if g.count = 0 then none else some g.total) rfl

end Op
end DBSPmini
