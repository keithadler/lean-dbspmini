import DBSPmini.Trace

/-! # Proof-carrying incremental queries

A `Query α β` packages three things:

* `spec`, the plain "recompute everything" definition;
* `step`, the incremental code that is compiled and run;
* proofs that `step` always emits exactly the change in `spec`.

The proof fields are erased by the compiler. There is no way to construct a
`Query` without them, and composing queries composes their proofs. -/

namespace DBSPmini
open Batch

/-- Data that can be accumulated from changes, up to equivalence. -/
class Change (α : Type) where
  zero : α
  add : α → α → α
  Equiv : α → α → Prop
  refl : ∀ x, Equiv x x
  symm : ∀ {x y}, Equiv x y → Equiv y x
  trans : ∀ {x y z}, Equiv x y → Equiv y z → Equiv x z
  add_congr : ∀ {x x' y y'}, Equiv x x' → Equiv y y' → Equiv (add x y) (add x' y')

instance {α : Type} [DecidableEq α] : Change (Batch α) where
  zero := []
  add x y := x ++ y
  Equiv := Batch.Equiv
  refl _ _ := rfl
  symm h a := (h a).symm
  trans h g a := (h a).trans (g a)
  add_congr h g a := by simp [h a, g a]

instance {α β : Type} [Change α] [Change β] : Change (α × β) where
  zero := (Change.zero, Change.zero)
  add x y := (Change.add x.1 y.1, Change.add x.2 y.2)
  Equiv x y := Change.Equiv x.1 y.1 ∧ Change.Equiv x.2 y.2
  refl _ := ⟨Change.refl _, Change.refl _⟩
  symm h := ⟨Change.symm h.1, Change.symm h.2⟩
  trans h g := ⟨Change.trans h.1 g.1, Change.trans h.2 g.2⟩
  add_congr h g := ⟨Change.add_congr h.1 g.1, Change.add_congr h.2 g.2⟩

/-- An incremental query together with the proof that it is correct. -/
structure Query (α β : Type) [Change α] [Change β] where
  /-- What the query means: compute the whole answer from the whole input. -/
  spec : α → β
  /-- Memory kept between changes. -/
  State : Type
  init : State
  /-- Turn a change of input into a change of output. This is the code that runs. -/
  step : State → α → State × β
  /-- `Inv s x`: state `s` correctly summarises total input `x`. -/
  Inv : State → α → Prop
  spec_congr : ∀ {x y}, Change.Equiv x y → Change.Equiv (spec x) (spec y)
  spec_zero : Change.Equiv (spec Change.zero) Change.zero
  inv_init : Inv init Change.zero
  inv_step : ∀ {s x} (d), Inv s x → Inv (step s d).1 (Change.add x d)
  correct : ∀ {s x} (d), Inv s x →
    Change.Equiv (Change.add (spec x) (step s d).2) (spec (Change.add x d))

namespace Query

section Core
variable {α β γ : Type} [Change α] [Change β] [Change γ]

/-- A linear query needs no memory: it is applied directly to each change. -/
def linear (f : α → β)
    (congr : ∀ {x y}, Change.Equiv x y → Change.Equiv (f x) (f y))
    (zero : Change.Equiv (f Change.zero) Change.zero)
    (add : ∀ x d, Change.Equiv (Change.add (f x) (f d)) (f (Change.add x d))) : Query α β where
  spec := f
  State := Unit
  init := ()
  step _ d := ((), f d)
  Inv _ _ := True
  spec_congr := congr
  spec_zero := zero
  inv_init := trivial
  inv_step _ _ := trivial
  correct d _ := add _ d

/-- Run `f`, then feed its changes to `g`. Written `f >>> g`. -/
def comp (f : Query α β) (g : Query β γ) : Query α γ where
  spec x := g.spec (f.spec x)
  State := f.State × g.State
  init := (f.init, g.init)
  step := fun (sf, sg) d =>
    let (sf, df) := f.step sf d
    let (sg, dg) := g.step sg df
    ((sf, sg), dg)
  Inv s x := f.Inv s.1 x ∧ ∃ y, Change.Equiv y (f.spec x) ∧ g.Inv s.2 y
  spec_congr h := g.spec_congr (f.spec_congr h)
  spec_zero := Change.trans (g.spec_congr f.spec_zero) g.spec_zero
  inv_init := ⟨f.inv_init, _, Change.symm f.spec_zero, g.inv_init⟩
  inv_step d := fun ⟨hf, _, hy, hg⟩ =>
    ⟨f.inv_step d hf, _,
      Change.trans (Change.add_congr hy (Change.refl _)) (f.correct d hf), g.inv_step _ hg⟩
  correct d := fun ⟨hf, _, hy, hg⟩ =>
    Change.trans (Change.add_congr (g.spec_congr (Change.symm hy)) (Change.refl _)) <|
    Change.trans (g.correct _ hg) <| g.spec_congr <|
    Change.trans (Change.add_congr hy (Change.refl _)) (f.correct d hf)

instance : HShiftRight (Query α β) (Query β γ) (Query α γ) := ⟨comp⟩

/-- Run two queries on the same input. -/
def both (f : Query α β) (g : Query α γ) : Query α (β × γ) where
  spec x := (f.spec x, g.spec x)
  State := f.State × g.State
  init := (f.init, g.init)
  step := fun (sf, sg) d =>
    let (sf, df) := f.step sf d
    let (sg, dg) := g.step sg d
    ((sf, sg), (df, dg))
  Inv s x := f.Inv s.1 x ∧ g.Inv s.2 x
  spec_congr h := ⟨f.spec_congr h, g.spec_congr h⟩
  spec_zero := ⟨f.spec_zero, g.spec_zero⟩
  inv_init := ⟨f.inv_init, g.inv_init⟩
  inv_step d h := ⟨f.inv_step d h.1, g.inv_step d h.2⟩
  correct d h := ⟨f.correct d h.1, g.correct d h.2⟩

/-- The input itself. -/
def input : Query α α := linear id id (Change.refl _) fun _ _ => Change.refl _

/-- The first of two inputs. -/
def fst : Query (α × β) α :=
  linear Prod.fst And.left (Change.refl _) fun _ _ => Change.refl _

/-- The second of two inputs. -/
def snd : Query (α × β) β :=
  linear Prod.snd And.right (Change.refl _) fun _ _ => Change.refl _

end Core

end Query

namespace Op
open Query
variable {α β : Type} [DecidableEq α] [DecidableEq β]

/-- Apply `f` to every row. -/
def map (f : α → β) : Query (Batch α) (Batch β) :=
  linear (fun b => b.map fun r => (f r.1, r.2))
    (fun h y => by rw [weight_map, weight_map]; exact lsum_congr _ h)
    (fun _ => rfl)
    (fun x d y => by simp only [Change.add, List.map_append])

/-- Keep the rows satisfying `p`. -/
def filter (p : α → Bool) : Query (Batch α) (Batch α) :=
  linear (fun b => b.filter fun r => p r.1)
    (fun h a => by rw [weight_filter, weight_filter, h a])
    (fun _ => rfl)
    (fun x d a => by simp only [Change.add, List.filter_append])

/-- Replace every row by a batch of rows. -/
def flatMap (f : α → Batch β) : Query (Batch α) (Batch β) :=
  linear (bind f)
    (fun h y => by rw [weight_bind, weight_bind]; exact lsum_congr _ h)
    (fun _ => rfl)
    (fun x d y => by simp only [Change.add, Batch.bind, List.flatMap_append])

/-- The rows labelled `i`, without their label. -/
def labelled {κ : Type} [DecidableEq κ] (i : κ) : Query (Batch (κ × α)) (Batch α) :=
  have key : ∀ (b : Batch (κ × α)) (a : α), weight (b.filterMap fun r =>
      if r.1.1 = i then some (r.1.2, r.2) else none) a = weight b (i, a) := by
    intro b a
    induction b with
    | nil => rfl
    | cons r b ih =>
      obtain ⟨⟨j, x⟩, w⟩ := r
      by_cases h : j = i <;> simp [h, ih]
  linear (fun b => b.filterMap fun r => if r.1.1 = i then some (r.1.2, r.2) else none)
    (fun h a => by rw [key, key, h (i, a)])
    (fun _ => rfl)
    (fun x d a => by simp only [Change.add, List.filterMap_append])

/-- Add the rows of two inputs (SQL `UNION ALL`). -/
def union : Query (Batch α × Batch α) (Batch α) :=
  linear (fun x => x.1 ++ x.2)
    (fun h a => by simp [h.1 a, h.2 a])
    (fun _ => rfl)
    (fun x d a => by simp [Change.add]; omega)

/-- Subtract the weights of the second input from the first. -/
def minus : Query (Batch α × Batch α) (Batch α) :=
  linear (fun x => x.1 ++ scale (-1) x.2)
    (fun h a => by simp [h.1 a, h.2 a])
    (fun _ => rfl)
    (fun x d a => by simp [Change.add]; omega)

end Op
end DBSPmini
