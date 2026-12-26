import DBSPmini.Query

/-! # Incremental grouping: counts, sums and `distinct` -/

namespace DBSPmini
open Batch

/-- Running summary of a group: number of rows, and total of a measure. -/
structure Agg where
  count : Int
  total : Int
deriving DecidableEq, Repr

namespace Agg
def zero : Agg := ⟨0, 0⟩
def add (g h : Agg) : Agg := ⟨g.count + h.count, g.total + h.total⟩
end Agg

section
variable {α κ γ : Type} [DecidableEq κ] [DecidableEq γ]

/-- Summary of group `k`, computed from the whole input. -/
def agg (μ : α → Int) (x : Batch (κ × α)) (k : κ) : Agg :=
  ⟨lsum (fun r => if r.1 = k then 1 else 0) x, lsum (fun r => if r.1 = k then μ r.2 else 0) x⟩

/-- Distinct elements of a list. -/
def dedup : List κ → List κ
  | [] => []
  | k :: ks => if k ∈ dedup ks then dedup ks else k :: dedup ks

theorem mem_dedup (k : κ) (l : List κ) : k ∈ dedup l ↔ k ∈ l := by
  induction l with
  | nil => simp [dedup]
  | cons a l ih => simp only [dedup]; split <;> grind

theorem nodup_dedup (l : List κ) : (dedup l).Nodup := by
  induction l with
  | nil => simp [dedup]
  | cons a l ih => simp only [dedup]; split <;> simp_all

/-- The output row of a group, if it has one. -/
def groupRow (out : Agg → Option γ) (k : κ) (g : Agg) : Batch (κ × γ) :=
  match out g with
  | none => []
  | some c => [((k, c), 1)]

theorem weight_groupRow (out : Agg → Option γ) (k k' : κ) (g : Agg) (c : γ) :
    weight (groupRow out k g) (k', c) = if k = k' ∧ out g = some c then 1 else 0 := by
  unfold groupRow; split <;> simp_all

/-- Reference grouping: summarise each key by scanning the whole input. -/
def reduceSpec (μ : α → Int) (out : Agg → Option γ) (x : Batch (κ × α)) : Batch (κ × γ) :=
  (dedup (x.map (·.1.1))).flatMap fun k => groupRow out k (agg μ x k)

omit [DecidableEq γ] in
theorem agg_eq_zero (μ : α → Int) (x : Batch (κ × α)) (k : κ) (h : k ∉ x.map (·.1.1)) :
    agg μ x k = Agg.zero := by
  induction x with
  | nil => rfl
  | cons r x ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    have := ih h.2
    simp only [agg, Agg.zero, Agg.mk.injEq, lsum] at this ⊢
    have h1 : ¬ r.1.1 = k := fun e => h.1 e.symm
    simp [h1, this.1, this.2]

/-- Each group contributes exactly the row chosen by `out`, once. -/
theorem weight_reduceSpec (μ : α → Int) (out : Agg → Option γ) (h0 : out Agg.zero = none)
    (x : Batch (κ × α)) (k : κ) (c : γ) :
    weight (reduceSpec μ out x) (k, c) = if out (agg μ x k) = some c then 1 else 0 := by
  have key : ∀ l : List κ, l.Nodup → weight (l.flatMap fun k => groupRow out k (agg μ x k)) (k, c)
      = if k ∈ l ∧ out (agg μ x k) = some c then 1 else 0 := by
    intro l hl
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.nodup_cons] at hl
      rw [List.flatMap_cons, weight_append, ih hl.2, weight_groupRow]
      by_cases ha : a = k
      · subst ha; simp [hl.1]
      · have : ¬ k = a := fun e => ha e.symm
        simp [ha, this]
  rw [reduceSpec, key _ (nodup_dedup _)]
  simp only [mem_dedup]
  by_cases hk : k ∈ x.map (·.1.1)
  · simp only [hk, true_and]
  · simp [hk, agg_eq_zero μ x k hk, h0]

omit [DecidableEq γ] in
theorem agg_append (μ : α → Int) (x y : Batch (κ × α)) (k : κ) :
    agg μ (x ++ y) k = (agg μ x k).add (agg μ y k) := by simp [agg, Agg.add]

omit [DecidableEq γ] in
theorem agg_congr [DecidableEq α] (μ : α → Int) {x y : Batch (κ × α)} (h : Batch.Equiv x y)
    (k : κ) : agg μ x k = agg μ y k := by
  unfold agg; rw [lsum_congr _ h, lsum_congr (fun r : κ × α => if r.1 = k then μ r.2 else 0) h]
end

/-- Group summaries held in memory; empty summaries are not stored. -/
abbrev Aggs (κ : Type) [DecidableEq κ] [Hashable κ] := Std.HashMap κ Agg

namespace Aggs
variable {κ : Type} [DecidableEq κ] [Hashable κ]

def get (t : Aggs κ) (k : κ) : Agg := t[k]?.getD Agg.zero

def put (t : Aggs κ) (k : κ) (g : Agg) : Aggs κ :=
  if g = Agg.zero then t.erase k else t.insert k g

@[simp] theorem get_empty (k : κ) : get (∅ : Aggs κ) k = Agg.zero := by simp [get]

@[simp] theorem get_put (t : Aggs κ) (k k' : κ) (g : Agg) :
    (t.put k g).get k' = if k = k' then g else t.get k' := by
  unfold put get
  split <;> simp only [Std.HashMap.getElem?_erase, Std.HashMap.getElem?_insert, beq_iff_eq] <;>
    split <;> simp_all
end Aggs

section
variable {α κ γ : Type} [DecidableEq κ] [Hashable κ] [DecidableEq γ]

/-- Total change of each group. Adding a change up first means that a group with
many changed rows is updated, and reported, only once. -/
def summarise (μ : α → Int) (d : Batch (κ × α)) : Aggs κ :=
  d.foldl (fun t r => t.alter r.1.1 fun g => some ((g.getD Agg.zero).add ⟨r.2, μ r.1.2 * r.2⟩)) ∅

theorem get_summarise (μ : α → Int) (d : Batch (κ × α)) (k : κ) :
    (summarise μ d).get k = agg μ d k := by
  suffices ∀ t : Aggs κ, Aggs.get (d.foldl (fun t r => t.alter r.1.1 fun g =>
      some ((g.getD Agg.zero).add ⟨r.2, μ r.1.2 * r.2⟩)) t) k = (t.get k).add (agg μ d k) by
    rw [summarise, this]; simp [Agg.add, Agg.zero]
  induction d with
  | nil => intro t; simp [agg, lsum, Agg.add]
  | cons r d ih =>
    intro t
    rw [List.foldl_cons, ih]
    simp only [Aggs.get, Std.HashMap.getElem?_alter, beq_iff_eq, agg, lsum, Agg.add]
    split <;> simp_all [Int.add_assoc]

/-- Combined change to group `k` in a list of changes to groups. -/
def total (l : List (κ × Agg)) (k : κ) : Agg :=
  ⟨weight (l.map fun r => (r.1, r.2.count)) k, weight (l.map fun r => (r.1, r.2.total)) k⟩

theorem weight_field (f : Agg → Int) (hf : f Agg.zero = 0) (t : Aggs κ) (k : κ) :
    weight (t.toList.map fun r => (r.1, f r.2)) k = f (t.get k) := by
  have hp : (t.toList.map fun r => (r.1, f r.2)).Pairwise fun r s => r.1 ≠ s.1 := by
    rw [List.pairwise_map]
    exact (Std.HashMap.distinct_keys_toList (m := t)).imp (by simp)
  rw [weight_eq_of_lookup _ hp k (t[k]?.map f)]
  · simp only [Aggs.get]; cases t[k]? <;> simp [hf]
  · intro w
    simp only [List.mem_map, Prod.mk.injEq, Option.map_eq_some_iff]
    constructor
    · rintro ⟨⟨k', g⟩, hm, rfl, rfl⟩
      exact ⟨g, Std.HashMap.mem_toList_iff_getElem?_eq_some.1 hm, rfl⟩
    · rintro ⟨g, hg, rfl⟩
      exact ⟨(k, g), Std.HashMap.mem_toList_iff_getElem?_eq_some.2 hg, rfl, rfl⟩

theorem total_toList (t : Aggs κ) (k : κ) : total t.toList k = t.get k := by
  simp only [total, weight_field Agg.count rfl, weight_field Agg.total rfl]

/-- Apply one group's change. If its output row changes, retract the old one and
emit the new one. -/
def updateGroup (out : Agg → Option γ) (s : Aggs κ × Batch (κ × γ)) (k : κ) (g : Agg) :
    Aggs κ × Batch (κ × γ) :=
  let (t, o) := s
  let old := t.get k
  let new := old.add g
  (t.put k new, if out old = out new then o
    else scale (-1) (groupRow out k old) ++ (groupRow out k new ++ o))

theorem updateGroup_fold (out : Agg → Option γ) (l : List (κ × Agg)) :
    ∀ s : Aggs κ × Batch (κ × γ),
    (∀ k, (l.foldl (fun s r => updateGroup out s r.1 r.2) s).1.get k
      = (s.1.get k).add (total l k)) ∧
    (∀ k c, weight (l.foldl (fun s r => updateGroup out s r.1 r.2) s).2 (k, c)
      + (if out (s.1.get k) = some c then 1 else 0)
      = weight s.2 (k, c) + (if out ((s.1.get k).add (total l k)) = some c then 1 else 0)) := by
  induction l with
  | nil => intro s; simp [total, Agg.add]
  | cons r l ih =>
    intro s
    obtain ⟨ih1, ih2⟩ := ih (updateGroup out s r.1 r.2)
    have hk : ∀ k, ((updateGroup out s r.1 r.2).1.get k).add (total l k)
        = (s.1.get k).add (total (r :: l) k) := by
      intro k
      simp only [updateGroup, Aggs.get_put, total, List.map_cons, weight_cons, Agg.add]
      split <;> simp_all [Int.add_assoc]
    refine ⟨fun k => by rw [List.foldl_cons, ih1, hk], fun k c => ?_⟩
    have h2 := ih2 k c
    rw [hk] at h2
    rw [List.foldl_cons]
    have h3 : weight (updateGroup out s r.1 r.2).2 (k, c) + (if out (s.1.get k) = some c then 1 else 0)
        = weight s.2 (k, c)
          + (if out ((updateGroup out s r.1 r.2).1.get k) = some c then 1 else 0) := by
      simp only [updateGroup, Aggs.get_put]
      by_cases hrk : r.1 = k
      · subst hrk
        simp only [ite_true]
        split
        · rename_i he; simp only [he]
        · simp only [weight_append, weight_scale, weight_groupRow, true_and]; omega
      · simp only [hrk, ite_false]
        split
        · rfl
        · simp [weight_groupRow, hrk]
    omega

/-- Apply a batch of changed rows to all groups. -/
def updateGroups (μ : α → Int) (out : Agg → Option γ) (t : Aggs κ) (d : Batch (κ × α)) :
    Aggs κ × Batch (κ × γ) :=
  (summarise μ d).fold (updateGroup out) (t, [])

theorem updateGroups_spec (μ : α → Int) (out : Agg → Option γ) (t : Aggs κ) (d : Batch (κ × α)) :
    (∀ k, (updateGroups μ out t d).1.get k = (t.get k).add (agg μ d k)) ∧
    (∀ k c, weight (updateGroups μ out t d).2 (k, c)
      + (if out (t.get k) = some c then 1 else 0)
      = if out ((t.get k).add (agg μ d k)) = some c then 1 else 0) := by
  have h := updateGroup_fold out (summarise μ d).toList (t, [])
  simp only [total_toList, get_summarise, weight_nil, Int.zero_add] at h
  rw [updateGroups, Std.HashMap.fold_eq_foldl_toList]
  exact h
end

namespace Op
open Query
variable {α κ γ : Type} [DecidableEq α] [DecidableEq κ] [Hashable κ] [DecidableEq γ] [Hashable γ]

/-- Group rows by key, keep a count and a total of `μ`, and let `out` choose
each group's output. Work is proportional to the change. -/
def reduce (μ : α → Int) (out : Agg → Option γ) (h0 : out Agg.zero = none) :
    Query (Batch (κ × α)) (Batch (κ × γ)) where
  spec := reduceSpec μ out
  State := Aggs κ
  init := ∅
  step := updateGroups μ out
  Inv t x := ∀ k, t.get k = agg μ x k
  spec_congr h := fun (k, c) => by
    rw [weight_reduceSpec μ out h0, weight_reduceSpec μ out h0, agg_congr μ h]
  spec_zero := fun _ => rfl
  inv_init k := by simp [agg, Change.zero, lsum, Agg.zero]
  inv_step d h k := by
    show Aggs.get (updateGroups μ out _ d).1 k = agg μ (_ ++ d) k
    rw [(updateGroups_spec μ out _ d).1, h, agg_append]
  correct {t x} d h := fun (k, c) => by
    have := (updateGroups_spec μ out t d).2 k c
    simp only [h k] at this
    show weight (reduceSpec μ out x ++ (updateGroups μ out t d).2) (k, c)
      = weight (reduceSpec μ out (x ++ d)) (k, c)
    rw [weight_append, weight_reduceSpec μ out h0, weight_reduceSpec μ out h0, agg_append]
    omega

/-- Rows per key. Keys with no rows have no output. -/
def count : Query (Batch (κ × α)) (Batch (κ × Int)) :=
  reduce (fun _ => 0) (fun g => if g.count = 0 then none else some g.count) rfl

/-- Total of `μ` per key. Keys with no rows have no output. -/
def sum (μ : α → Int) : Query (Batch (κ × α)) (Batch (κ × Int)) :=
  reduce μ (fun g => if g.count = 0 then none else some g.total) rfl

/-- Total and count per key, from which an average can be read off exactly. -/
def average (μ : α → Int) : Query (Batch (κ × α)) (Batch (κ × Int × Int)) :=
  reduce μ (fun g => if g.count = 0 then none else some (g.total, g.count)) rfl

/-- Keep a group exactly when its count is positive. -/
def present (g : Agg) : Option Unit := if 0 < g.count then some () else none

/-- Set semantics: each row with positive weight, exactly once. -/
def distinct [Hashable α] : Query (Batch α) (Batch α) :=
  (map (fun a => (a, ())) : Query (Batch α) (Batch (α × Unit))) >>>
    (reduce (fun _ => 0) present rfl : Query (Batch (α × Unit)) (Batch (α × Unit))) >>>
    (map Prod.fst : Query (Batch (α × Unit)) (Batch α))

/-- `distinct` means what it says. -/
theorem weight_distinct_spec [Hashable α] (x : Batch α) (a : α) :
    weight ((distinct : Query (Batch α) (Batch α)).spec x) a = if 0 < weight x a then 1 else 0 := by
  show weight ((reduceSpec (fun _ => 0) present (x.map fun r => ((r.1, ()), r.2))).map
    fun r => (r.1.1, r.2)) a = _
  rw [weight_map Prod.fst, show (fun r : α × Unit => if r.1 = a then (1 : Int) else 0)
    = fun r => if r = (a, ()) then 1 else 0 from by funext r; simp [Prod.ext_iff],
    lsum_ite, weight_reduceSpec _ _ rfl]
  have : (agg (fun _ : Unit => 0) (x.map fun r => ((r.1, ()), r.2)) a).count = weight x a := by
    simp only [agg]
    induction x with
    | nil => rfl
    | cons r x ih => simp only [List.map_cons, lsum, weight_cons, ih]; split <;> simp
  rw [present, this]; split <;> simp

end Op
end DBSPmini
