import DBSPmini.Query

/-! # Incremental equi-join -/

namespace DBSPmini.Op
open Batch

variable {α β κ : Type} [DecidableEq α] [DecidableEq β] [DecidableEq κ]

/-- Reference join: compare every pair of rows. -/
def joinSpec (x : Batch (κ × α)) (y : Batch (κ × β)) : Batch (κ × α × β) :=
  bind (fun r => bind (fun s => if s.1 = r.1 then [((r.1, r.2, s.2), 1)] else []) y) x

/-- The weight of a joined row is the product of the weights of its two halves. -/
theorem weight_joinSpec (x : Batch (κ × α)) (y : Batch (κ × β)) (k : κ) (a : α) (b : β) :
    weight (joinSpec x y) (k, a, b) = weight x (k, a) * weight y (k, b) := by
  have h : ∀ r : κ × α, weight (bind (fun s : κ × β =>
      if s.1 = r.1 then [((r.1, r.2, s.2), 1)] else []) y) (k, a, b)
      = if r = (k, a) then weight y (k, b) else 0 := by
    intro r
    rw [weight_bind, show (fun s : κ × β => weight (if s.1 = r.1 then
        [((r.1, r.2, s.2), (1 : Int))] else []) (k, a, b))
        = fun s => if s = (k, b) then (if r = (k, a) then 1 else 0) else 0 from ?_, lsum_ite]
    · split <;> simp
    · funext s; obtain ⟨k₁, a₁⟩ := r; obtain ⟨k₂, b₂⟩ := s
      by_cases h : k₂ = k₁ <;> simp only [h, ite_true, ite_false, weight_cons, weight_nil,
        Prod.mk.injEq] <;> grind
  rw [joinSpec, weight_bind, funext h, lsum_ite, Int.mul_comm]

section Probe
variable [Hashable κ]

/-- Match changed left rows against the right index. -/
def probeRight [Hashable β] (t : Index κ β) (d : Batch (κ × α)) : Batch (κ × α × β) :=
  bind (fun r => (t.group r.1).toBatch.map fun s => ((r.1, r.2, s.1), s.2)) d

/-- Match changed right rows against the left index. -/
def probeLeft [Hashable α] (t : Index κ α) (d : Batch (κ × β)) : Batch (κ × α × β) :=
  bind (fun r => (t.group r.1).toBatch.map fun s => ((r.1, s.1, r.2), s.2)) d

theorem weight_probeRight [Hashable β] (t : Index κ β) (d : Batch (κ × α))
    (k : κ) (a : α) (b : β) :
    weight (probeRight t d) (k, a, b) = weight d (k, a) * (t.group k).weight b := by
  rw [probeRight, weight_bind, show (fun r : κ × α => weight ((t.group r.1).toBatch.map
      fun s => ((r.1, r.2, s.1), s.2)) (k, a, b))
      = fun r => if r = (k, a) then (t.group k).weight b else 0 from ?_, lsum_ite, Int.mul_comm]
  funext r; obtain ⟨k₁, a₁⟩ := r
  rw [weight_map (fun s => (k₁, a₁, s)),
    show (fun s => if (k₁, a₁, s) = (k, a, b) then (1 : Int) else 0)
      = fun s => if s = b then (if (k₁, a₁) = (k, a) then 1 else 0) else 0 from ?_, lsum_ite]
  · rw [Trace.weight_toBatch]; split <;> simp_all
  · funext s; grind

theorem weight_probeLeft [Hashable α] (t : Index κ α) (d : Batch (κ × β))
    (k : κ) (a : α) (b : β) :
    weight (probeLeft t d) (k, a, b) = (t.group k).weight a * weight d (k, b) := by
  rw [probeLeft, weight_bind, show (fun r : κ × β => weight ((t.group r.1).toBatch.map
      fun s => ((r.1, s.1, r.2), s.2)) (k, a, b))
      = fun r => if r = (k, b) then (t.group k).weight a else 0 from ?_, lsum_ite]
  funext r; obtain ⟨k₁, b₁⟩ := r
  rw [weight_map (fun s => (k₁, s, b₁)),
    show (fun s => if (k₁, s, b₁) = (k, a, b) then (1 : Int) else 0)
      = fun s => if s = a then (if (k₁, b₁) = (k, b) then 1 else 0) else 0 from ?_, lsum_ite]
  · rw [Trace.weight_toBatch]; split <;> simp_all
  · funext s; grind

end Probe

/-- Join two keyed inputs. Work is proportional to the changed rows and their
matches, not to the size of the inputs. -/
def join [Hashable α] [Hashable β] [Hashable κ] :
    Query (Batch (κ × α) × Batch (κ × β)) (Batch (κ × α × β)) where
  spec x := joinSpec x.1 x.2
  State := Index κ α × Index κ β
  init := (∅, ∅)
  step := fun (l, r) (dl, dr) =>
    let out := probeRight r dl
    let l := l.addBatch dl
    let out := out ++ probeLeft l dr
    ((l, r.addBatch dr), out)
  Inv s x := (∀ k a, (s.1.group k).weight a = weight x.1 (k, a)) ∧
    (∀ k b, (s.2.group k).weight b = weight x.2 (k, b))
  spec_congr h := fun (k, a, b) => by
    rw [weight_joinSpec, weight_joinSpec, h.1 (k, a), h.2 (k, b)]
  spec_zero := fun _ => rfl
  inv_init := ⟨fun k a => by simp [Change.zero], fun k b => by simp [Change.zero]⟩
  inv_step d h :=
    ⟨fun k a => by simp [Change.add, h.1], fun k b => by simp [Change.add, h.2]⟩
  correct d h := fun (k, a, b) => by
    simp only [Change.add, weight_append, weight_joinSpec, weight_probeRight, weight_probeLeft,
      Index.weight_addBatch, h.1, h.2]
    grind

end DBSPmini.Op
