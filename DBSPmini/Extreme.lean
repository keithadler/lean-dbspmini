import Std.Data.TreeSet
import DBSPmini.Reduce

/-! # Incremental minimum and maximum

Unlike a sum, a minimum cannot be updated from the old minimum alone: when the
smallest value is deleted, the next one must be found. Each group therefore
keeps its present values in a balanced search tree, so every change costs time
logarithmic in the size of the group. -/

namespace DBSPmini
open Batch

theorem ite_iff {p q : Prop} {_ : Decidable p} {_ : Decidable q} (h : p ↔ q) :
    (if p then (1 : Int) else 0) = if q then 1 else 0 := by
  by_cases hp : p
  · simp [hp, h.1 hp]
  · have hq : ¬ q := fun hq => hp (h.2 hq)
    simp [hp, hq]

section
variable {α κ : Type} [DecidableEq α] [DecidableEq κ]

/-- `a` is present under key `k`, and no present value of that key comes before it. -/
def IsFirst (cmp : α → α → Ordering) (x : Batch (κ × α)) (k : κ) (a : α) : Prop :=
  0 < weight x (k, a) ∧ ∀ b, 0 < weight x (k, b) → (cmp a b).isLE

/-- Reference definition: keep each present row that no row of its key comes before. -/
def firstSpec (cmp : α → α → Ordering) (x : Batch (κ × α)) : Batch (κ × α) :=
  ((dedup (x.map (·.1))).filter fun r => 0 < weight x r &&
    x.all fun s => !(s.1.1 = r.1 && 0 < weight x s.1) || (cmp r.2 s.1.2).isLE).map (·, 1)

theorem weight_ones {β : Type} [DecidableEq β] (l : List β) (h : l.Nodup) (b : β) :
    weight (l.map (·, 1)) b = if b ∈ l then 1 else 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at h
    simp only [List.map_cons, weight_cons, ih h.2]
    by_cases hab : a = b
    · subst hab; simp [h.1]
    · have : ¬ b = a := fun e => hab e.symm
      simp [hab, this]

theorem mem_of_weight_pos {β : Type} [DecidableEq β] {x : Batch β} {b : β}
    (h : 0 < weight x b) : ∃ s ∈ x, s.1 = b := by
  induction x with
  | nil => simp at h
  | cons r x ih =>
    by_cases hr : r.1 = b
    · exact ⟨r, by simp, hr⟩
    · obtain ⟨s, hs, he⟩ := ih (by simpa [hr] using h)
      exact ⟨s, by simp [hs], he⟩

open Classical in
/-- The answer holds the first value of each key exactly once, and nothing else. -/
theorem weight_firstSpec (cmp : α → α → Ordering) (x : Batch (κ × α)) (k : κ) (a : α) :
    weight (firstSpec cmp x) (k, a) = if IsFirst cmp x k a then 1 else 0 := by
  rw [firstSpec, weight_ones _ ((nodup_dedup _).filter _)]
  have : (k, a) ∈ (dedup (x.map (·.1))).filter (fun r => 0 < weight x r &&
      x.all fun s => !(s.1.1 = r.1 && 0 < weight x s.1) || (cmp r.2 s.1.2).isLE)
      ↔ IsFirst cmp x k a := by
    simp only [List.mem_filter, mem_dedup, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, IsFirst]
    constructor
    · rintro ⟨_, h1, h2⟩
      refine ⟨h1, fun b hb => ?_⟩
      obtain ⟨s, hs, he⟩ := mem_of_weight_pos hb
      have := h2 s hs
      rw [he] at this
      simpa [hb] using this
    · rintro ⟨h1, h2⟩
      obtain ⟨s, hs, he⟩ := mem_of_weight_pos h1
      refine ⟨List.mem_map.2 ⟨s, hs, he⟩, h1, fun ⟨⟨k', b⟩, w⟩ _ => ?_⟩
      by_cases hk : k' = k
      · subst hk
        by_cases hb : 0 < weight x (k', b)
        · exact .inr (h2 b hb)
        · exact .inl (.inr hb)
      · exact .inl (.inl hk)
  simp only [this]
end

section
variable {α κ : Type} [DecidableEq α] [Hashable α] [DecidableEq κ] [Hashable κ]

/-- One key's rows, with those of positive weight also kept in order. -/
structure Sorted (α : Type) [DecidableEq α] [Hashable α] (cmp : α → α → Ordering) where
  weights : Trace α
  present : Std.TreeSet α cmp

namespace Sorted
variable {cmp : α → α → Ordering}

def empty : Sorted α cmp := ⟨∅, ∅⟩

def add (g : Sorted α cmp) (a : α) (w : Int) : Sorted α cmp :=
  let ⟨t, p⟩ := g
  let t := t.add a w
  let here := 0 < t.weight a
  ⟨t, if here then p.insert a else p.erase a⟩

def first? (g : Sorted α cmp) : Option α := g.present.min?

def Valid (g : Sorted α cmp) : Prop := ∀ a, a ∈ g.present ↔ 0 < g.weights.weight a

theorem valid_empty : (empty : Sorted α cmp).Valid := by intro a; simp [empty]

theorem valid_add [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] {g : Sorted α cmp} (h : g.Valid)
    (a : α) (w : Int) : (g.add a w).Valid := by
  intro b
  have hb := h b
  simp only [add]
  by_cases hab : a = b
  · subst hab
    split <;> simp_all [Std.TreeSet.mem_insert, Std.TreeSet.mem_erase]
  · split <;> simp [Std.TreeSet.mem_insert, Std.TreeSet.mem_erase, hab, hb]

theorem first?_eq_some [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] {g : Sorted α cmp} (h : g.Valid)
    (a : α) : g.first? = some a ↔
      0 < g.weights.weight a ∧ ∀ b, 0 < g.weights.weight b → (cmp a b).isLE := by
  rw [first?, Std.TreeSet.min?_eq_some_iff_mem_and_forall, h a]
  simp only [h _]
end Sorted

abbrev SortedIndex (κ α : Type) [DecidableEq κ] [Hashable κ] [DecidableEq α] [Hashable α]
    (cmp : α → α → Ordering) := Std.HashMap κ (Sorted α cmp)

namespace SortedIndex
variable {cmp : α → α → Ordering}

def group (t : SortedIndex κ α cmp) (k : κ) : Sorted α cmp := t[k]?.getD .empty

def add (t : SortedIndex κ α cmp) (k : κ) (a : α) (w : Int) : SortedIndex κ α cmp :=
  t.alter k fun o => let g := (o.getD .empty).add a w; if g.weights.isEmpty then none else some g

def Valid (t : SortedIndex κ α cmp) : Prop := ∀ k, (t.group k).Valid

theorem group_add (t : SortedIndex κ α cmp) (k k' : κ) (a : α) (w : Int) :
    (t.add k a w).group k' = if k = k' then
      (let g := (t.group k).add a w; if g.weights.isEmpty then .empty else g) else t.group k' := by
  simp only [group, add, Std.HashMap.getElem?_alter, beq_iff_eq]
  by_cases h : k = k'
  · subst h; simp only [ite_true]; split <;> simp_all
  · simp [h]

theorem weight_add (t : SortedIndex κ α cmp) (k k' : κ) (a a' : α) (w : Int) :
    ((t.add k a w).group k').weights.weight a' =
      (t.group k').weights.weight a' + if (k, a) = (k', a') then w else 0 := by
  rw [group_add]
  by_cases h : k = k'
  · subst h
    simp only [ite_true, Prod.mk.injEq, true_and]
    rw [← Trace.weight_add]
    split
    · rename_i he
      have he : ((t.group k).weights.add a w).isEmpty := he
      simp [Trace.weight, Std.HashMap.getElem?_of_isEmpty he, Sorted.empty]
    · rfl
  · simp [h]

theorem valid_add [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] {t : SortedIndex κ α cmp}
    (h : t.Valid) (k : κ) (a : α) (w : Int) : (t.add k a w).Valid := by
  intro k'
  rw [group_add]
  split
  · dsimp only; split
    · exact Sorted.valid_empty
    · exact Sorted.valid_add (h k) a w
  · exact h k'

def firstRow (k : κ) (o : Option α) : Batch (κ × α) :=
  match o with
  | none => []
  | some a => [((k, a), 1)]

/-- 1 if `a` is the value held by `o`, else 0. -/
def hit (o : Option α) (a : α) : Int := if o = some a then 1 else 0

omit [Hashable α] [Hashable κ] in
theorem weight_firstRow (k k' : κ) (o : Option α) (a : α) :
    weight (firstRow k o) (k', a) = if k = k' then hit o a else 0 := by
  unfold firstRow hit; split <;> by_cases k = k' <;> simp_all

/-- Apply one changed row. If its group's first value changes, retract the old
one and emit the new one. -/
def addRow (s : SortedIndex κ α cmp × Batch (κ × α)) (r : (κ × α) × Int) :
    SortedIndex κ α cmp × Batch (κ × α) :=
  let (t, o) := s
  let k := r.1.1
  let old := (t.group k).first?
  let t := t.add k r.1.2 r.2
  let new := (t.group k).first?
  (t, if old = new then o else scale (-1) (firstRow k old) ++ (firstRow k new ++ o))

theorem addRow_fold [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] (d : Batch (κ × α)) :
    ∀ s : SortedIndex κ α cmp × Batch (κ × α), s.1.Valid →
    (d.foldl addRow s).1.Valid ∧
    (∀ k a, ((d.foldl addRow s).1.group k).weights.weight a
      = (s.1.group k).weights.weight a + weight d (k, a)) ∧
    (∀ k a, weight (d.foldl addRow s).2 (k, a)
        + hit (s.1.group k).first? a
      = weight s.2 (k, a)
        + hit ((d.foldl addRow s).1.group k).first? a) := by
  induction d with
  | nil => intro s h; exact ⟨h, fun _ _ => by simp, fun _ _ => rfl⟩
  | cons r d ih =>
    intro s h
    obtain ⟨ih1, ih2, ih3⟩ := ih (addRow s r) (valid_add h _ _ _ : (s.1.add _ _ _).Valid)
    refine ⟨ih1, fun k a => ?_, fun k a => ?_⟩
    · rw [List.foldl_cons, ih2]
      simp only [addRow, weight_add, weight_cons, Int.add_assoc]
    · rw [List.foldl_cons]
      have h3 := ih3 k a
      have h4 : weight (addRow s r).2 (k, a) + hit (s.1.group k).first? a
          = weight s.2 (k, a) + hit ((addRow s r).1.group k).first? a := by
        by_cases hk : r.1.1 = k
        · subst hk
          simp only [addRow]
          split
          · rename_i he; rw [he]
          · simp only [weight_append, weight_scale, weight_firstRow, ite_true]; omega
        · have hg : (s.1.add r.1.1 r.1.2 r.2).group k = s.1.group k := by
            rw [group_add, ite_eq_right hk]
          simp only [addRow, hg]
          split
          · rfl
          · simp [weight_firstRow, hk]
      omega
end SortedIndex

namespace Op

/-- The first present value of each key, in the order `cmp`. Keys with no
present values have no output. -/
def first (cmp : α → α → Ordering) [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] :
    Query (Batch (κ × α)) (Batch (κ × α)) where
  spec := firstSpec cmp
  State := SortedIndex κ α cmp
  init := ∅
  step t d :=
    let (t, o) := d.foldl SortedIndex.addRow (t, [])
    (t, o.consolidate)
  Inv t x := t.Valid ∧ ∀ k a, (t.group k).weights.weight a = weight x (k, a)
  spec_congr h := fun (k, a) => by
    rw [weight_firstSpec, weight_firstSpec]
    exact ite_iff (by simp only [IsFirst, h _])
  spec_zero := fun _ => rfl
  inv_init := ⟨fun k => by simpa [SortedIndex.group] using Sorted.valid_empty,
    fun k a => by simp [SortedIndex.group, Sorted.empty, Change.zero]⟩
  inv_step {t x} d h := by
    have hf := SortedIndex.addRow_fold d (t, []) h.1
    exact ⟨hf.1, fun k a => (hf.2.1 k a).trans (by simp [h.2, Change.add])⟩
  correct {t x} d h := fun (k, a) => by
    have hf := SortedIndex.addRow_fold d (t, []) h.1
    have key : ∀ (t : SortedIndex κ α cmp) x, t.Valid →
        (∀ k a, (t.group k).weights.weight a = weight x (k, a)) →
        weight (firstSpec cmp x) (k, a) = SortedIndex.hit (t.group k).first? a := by
      intro t x h1 h2
      rw [weight_firstSpec]
      unfold SortedIndex.hit
      exact ite_iff (by simp only [Sorted.first?_eq_some (h1 k), h2, IsFirst])
    show weight (firstSpec cmp x ++ (d.foldl SortedIndex.addRow (t, [])).2.consolidate) (k, a)
      = weight (firstSpec cmp (x ++ d)) (k, a)
    rw [weight_append, weight_consolidate, key t x h.1 h.2,
      key _ (x ++ d) hf.1 fun k a => (hf.2.1 k a).trans (by simp [h.2])]
    have := hf.2.2 k a
    simp only [weight_nil] at this; omega

/-- Smallest present value per key. -/
def min [Ord α] [Std.TransOrd α] [Std.LawfulEqOrd α] :
    Query (Batch (κ × α)) (Batch (κ × α)) := first compare

/-- Largest present value per key. -/
def max [Ord α] [Std.TransOrd α] [Std.LawfulEqOrd α] :
    Query (Batch (κ × α)) (Batch (κ × α)) :=
  have : Std.LawfulEqCmp fun a b : α => compare b a := .opposite
  first fun a b => compare b a

open Classical in
/-- `min` returns `a` for `k` exactly when `a` is present and no present value is smaller. -/
theorem weight_min_spec [Ord α] [Std.TransOrd α] [Std.LawfulEqOrd α]
    (x : Batch (κ × α)) (k : κ) (a : α) :
    weight (min.spec x) (k, a) =
      if 0 < weight x (k, a) ∧ ∀ b, 0 < weight x (k, b) → (compare a b).isLE then 1 else 0 :=
  (weight_firstSpec compare x k a).trans (ite_iff Iff.rfl)

open Classical in
/-- `max` returns `a` for `k` exactly when `a` is present and no present value is larger. -/
theorem weight_max_spec [Ord α] [Std.TransOrd α] [Std.LawfulEqOrd α]
    (x : Batch (κ × α)) (k : κ) (a : α) :
    weight (max.spec x) (k, a) =
      if 0 < weight x (k, a) ∧ ∀ b, 0 < weight x (k, b) → (compare b a).isLE then 1 else 0 :=
  (weight_firstSpec (fun a b => compare b a) x k a).trans (ite_iff Iff.rfl)

end Op
end
end DBSPmini
