import Std.Data.HashMap
import DBSPmini.Batch

/-! # Hash-indexed state

`Trace` is a consolidated batch; `Index` groups one by key. Rows whose weight
reaches zero, and keys whose group empties, are removed, so state is
proportional to the live data and not to its history. -/

namespace DBSPmini
open Batch

variable {α κ : Type} [DecidableEq α] [Hashable α] [DecidableEq κ] [Hashable κ]

/-- A consolidated collection: each row is stored once with its net weight. -/
abbrev Trace (α : Type) [DecidableEq α] [Hashable α] := Std.HashMap α Int

namespace Trace

def weight (t : Trace α) (a : α) : Int := t[a]?.getD 0

/-- Add `w` copies of `a`, dropping the row if nothing is left. -/
def add (t : Trace α) (a : α) (w : Int) : Trace α :=
  t.alter a fun o => let n := o.getD 0 + w; if n = 0 then none else some n

def addBatch (t : Trace α) (b : Batch α) : Trace α := b.foldl (fun t r => t.add r.1 r.2) t

def toBatch (t : Trace α) : Batch α := t.toList

@[simp] theorem weight_empty (a : α) : weight (∅ : Trace α) a = 0 := by simp [weight]

@[simp] theorem weight_add (t : Trace α) (a b : α) (w : Int) :
    (t.add a w).weight b = t.weight b + if a = b then w else 0 := by
  simp only [weight, add, Std.HashMap.getElem?_alter, beq_iff_eq]
  by_cases h : a = b
  · subst h; simp only [ite_true]; split <;> simp_all
  · simp [h]

@[simp] theorem weight_addBatch (t : Trace α) (b : Batch α) (a : α) :
    (t.addBatch b).weight a = t.weight a + Batch.weight b a := by
  induction b generalizing t with
  | nil => simp [addBatch]
  | cons r b ih =>
    simp only [addBatch, List.foldl_cons] at ih ⊢
    rw [ih]; simp [Int.add_assoc]

@[simp] theorem weight_toBatch (t : Trace α) (a : α) : Batch.weight t.toBatch a = t.weight a := by
  apply weight_eq_of_lookup
  · exact (Std.HashMap.distinct_keys_toList (m := t)).imp (by simp)
  · intro w; exact Std.HashMap.mem_toList_iff_getElem?_eq_some

end Trace

/-- Merge repeated rows and drop those that cancel. -/
def Batch.consolidate (b : Batch α) : Batch α := (Trace.addBatch ∅ b).toBatch

@[simp] theorem Batch.weight_consolidate (b : Batch α) (a : α) :
    weight b.consolidate a = weight b a := by simp [consolidate]

/-- A collection of `(key, row)` pairs, grouped by key. -/
abbrev Index (κ α : Type) [DecidableEq κ] [Hashable κ] [DecidableEq α] [Hashable α] :=
  Std.HashMap κ (Trace α)

namespace Index

def group (t : Index κ α) (k : κ) : Trace α := t[k]?.getD ∅

def add (t : Index κ α) (k : κ) (a : α) (w : Int) : Index κ α :=
  t.alter k fun o => let g := Trace.add (o.getD ∅) a w; if g.isEmpty then none else some g

def addBatch (t : Index κ α) (b : Batch (κ × α)) : Index κ α :=
  b.foldl (fun t r => t.add r.1.1 r.1.2 r.2) t

@[simp] theorem group_empty (k : κ) : group (∅ : Index κ α) k = ∅ := by simp [group]

@[simp] theorem weight_add (t : Index κ α) (k k' : κ) (a a' : α) (w : Int) :
    ((t.add k a w).group k').weight a' =
      (t.group k').weight a' + if (k, a) = (k', a') then w else 0 := by
  simp only [group, add, Std.HashMap.getElem?_alter, beq_iff_eq]
  by_cases h : k = k'
  · subst h
    simp only [ite_true, Prod.mk.injEq, true_and]
    rw [← Trace.weight_add]
    split
    · rename_i he
      simp [Trace.weight, Std.HashMap.getElem?_of_isEmpty he]
    · simp
  · simp [h]

@[simp] theorem weight_addBatch (t : Index κ α) (b : Batch (κ × α)) (k : κ) (a : α) :
    ((t.addBatch b).group k).weight a = (t.group k).weight a + Batch.weight b (k, a) := by
  induction b generalizing t with
  | nil => simp [addBatch]
  | cons r b ih =>
    simp only [addBatch, List.foldl_cons] at ih ⊢
    rw [ih, weight_add]; obtain ⟨⟨k₁, a₁⟩, w⟩ := r; simp only [weight_cons, Int.add_assoc]

end Index
end DBSPmini
