/-! # Batches: finite collections of signed rows

A `Batch α` is a list of rows with integer weights. Positive weights insert,
negative weights delete. The *meaning* of a batch is its `weight` function; two
batches are equivalent when every row has the same weight in both. -/

namespace DBSPmini

/-- Rows paired with signed multiplicities. The same row may occur repeatedly. -/
abbrev Batch (α : Type) := List (α × Int)

namespace Batch
variable {α β : Type}

/-- Net multiplicity of a row. -/
def weight [DecidableEq α] : Batch α → α → Int
  | [], _ => 0
  | (x, w) :: b, a => (if x = a then w else 0) + weight b a

/-- Two batches mean the same collection. -/
def Equiv [DecidableEq α] (x y : Batch α) : Prop := ∀ a, weight x a = weight y a

/-- Weighted sum of `g` over a batch. -/
def lsum (g : α → Int) : Batch α → Int
  | [] => 0
  | (x, w) :: b => g x * w + lsum g b

-- Keep the recursive equations for proofs, but scan in constant stack space at runtime.
private def weightTR [DecidableEq α] (b : Batch α) (a : α) : Int :=
  b.foldl (fun n r => if r.1 = a then n + r.2 else n) 0

@[csimp] private theorem weight_eq_weightTR : @weight = @weightTR := by
  funext α inst b a
  suffices ∀ n : Int, b.foldl (fun n r => if r.1 = a then n + r.2 else n) n =
      n + weight b a by simpa [weightTR] using (this 0).symm
  induction b with
  | nil => simp [weight]
  | cons r b ih =>
    intro n
    simp only [List.foldl_cons, ih, weight]
    split <;> simp [Int.add_assoc]

private def lsumTR (g : α → Int) (b : Batch α) : Int :=
  b.foldl (fun n r => n + g r.1 * r.2) 0

@[csimp] private theorem lsum_eq_lsumTR : @lsum = @lsumTR := by
  funext α g b
  suffices ∀ n : Int, b.foldl (fun n r => n + g r.1 * r.2) n =
      n + lsum g b by simpa [lsumTR] using (this 0).symm
  induction b with
  | nil => simp [lsum]
  | cons r b ih => simp [ih, lsum, Int.add_assoc]

/-- Multiply every weight by `c`. -/
def scale (c : Int) (b : Batch α) : Batch α := b.map fun r => (r.1, c * r.2)

/-- Replace each row by a batch, multiplying weights. -/
def bind (f : α → Batch β) (b : Batch α) : Batch β := b.flatMap fun r => scale r.2 (f r.1)

section
variable [DecidableEq α] [DecidableEq β]

@[simp] theorem weight_nil (a : α) : weight [] a = 0 := rfl
@[simp] theorem weight_cons (r : α × Int) (b : Batch α) (a : α) :
    weight (r :: b) a = (if r.1 = a then r.2 else 0) + weight b a := rfl

@[simp] theorem weight_append (x y : Batch α) (a : α) :
    weight (x ++ y) a = weight x a + weight y a := by
  induction x with
  | nil => simp
  | cons r x ih => simp [ih, Int.add_assoc]

@[simp] theorem weight_scale (c : Int) (b : Batch α) (a : α) :
    weight (scale c b) a = c * weight b a := by
  induction b with
  | nil => simp [scale]
  | cons r b ih =>
    simp only [scale, List.map_cons, weight_cons] at ih ⊢
    rw [ih]; split <;> grind

@[simp] theorem weight_filter (p : α → Bool) (b : Batch α) (a : α) :
    weight (b.filter fun r => p r.1) a = if p a then weight b a else 0 := by
  induction b with
  | nil => simp
  | cons r b ih => simp only [List.filter_cons]; split <;> grind [weight_cons]

omit [DecidableEq α] in
@[simp] theorem lsum_append (g : α → Int) (x y : Batch α) :
    lsum g (x ++ y) = lsum g x + lsum g y := by
  induction x with
  | nil => simp [lsum]
  | cons r x ih => simp [lsum, ih, Int.add_assoc]

omit [DecidableEq α] in
theorem lsum_scale (g : α → Int) (c : Int) (b : Batch α) :
    lsum g (scale c b) = c * lsum g b := by
  induction b with
  | nil => simp [scale, lsum]
  | cons r b ih => simp only [scale, List.map_cons, lsum] at ih ⊢; rw [ih]; grind

theorem lsum_split (g : α → Int) (b : Batch α) (a : α) :
    lsum g b = g a * weight b a + lsum g (b.filter fun r => decide (r.1 ≠ a)) := by
  induction b with
  | nil => simp [lsum]
  | cons r b ih =>
    by_cases h : r.1 = a <;> simp [lsum, h] at ih ⊢ <;> grind

theorem lsum_eq_zero (g : α → Int) : ∀ (n : Nat) (b : Batch α), b.length ≤ n →
    (∀ a, weight b a = 0) → lsum g b = 0
  | _, [], _, _ => rfl
  | 0, _ :: _, h, _ => by simp at h
  | n + 1, r :: b, h, hz => by
    rw [lsum_split g _ r.1, hz r.1]
    have hl : ((r :: b).filter fun s => decide (s.1 ≠ r.1)).length ≤ n := by
      have := List.length_filter_le (fun s : α × Int => decide (s.1 ≠ r.1)) b
      simp at h this ⊢; omega
    rw [lsum_eq_zero g n _ hl]
    · simp
    · intro a
      rw [weight_filter (fun x => decide (x ≠ r.1)), hz a]; simp

/-- Weighted sums depend only on what a batch means, not how it is written. -/
theorem lsum_congr (g : α → Int) {x y : Batch α} (h : Equiv x y) : lsum g x = lsum g y := by
  have := lsum_eq_zero g _ (x ++ scale (-1) y) (Nat.le_refl _)
    (by intro a; have := h a; simp; omega)
  rw [lsum_append, lsum_scale] at this; omega

omit [DecidableEq α] in
theorem weight_bind (f : α → Batch β) (b : Batch α) (y : β) :
    weight (bind f b) y = lsum (fun x => weight (f x) y) b := by
  induction b with
  | nil => simp [bind, lsum]
  | cons r b ih =>
    simp only [bind, List.flatMap_cons, weight_append, weight_scale, lsum] at ih ⊢
    rw [ih, Int.mul_comm]

omit [DecidableEq α] in
theorem weight_map (f : α → β) (b : Batch α) (y : β) :
    weight (b.map fun r => (f r.1, r.2)) y = lsum (fun x => if f x = y then 1 else 0) b := by
  induction b with
  | nil => rfl
  | cons r b ih => simp only [List.map_cons, weight_cons, lsum, ih]; split <;> simp

theorem lsum_ite (v : Int) (b : Batch α) (a : α) :
    lsum (fun x => if x = a then v else 0) b = v * weight b a := by
  induction b with
  | nil => simp [lsum]
  | cons r b ih => simp only [lsum, ih, weight_cons]; split <;> grind

/-- Weight by lookup, for lists in which each row occurs at most once. -/
theorem weight_eq_of_lookup (b : Batch α) (hd : b.Pairwise fun r s => r.1 ≠ s.1)
    (a : α) (f : Option Int) (hf : ∀ w, (a, w) ∈ b ↔ f = some w) : weight b a = f.getD 0 := by
  have zero : ∀ b : Batch α, (∀ w, (a, w) ∉ b) → weight b a = 0 := by
    intro b; induction b with
    | nil => simp
    | cons r b ih =>
      intro h
      have h1 : r.1 ≠ a := by rintro rfl; exact h r.2 (by simp)
      simp [h1, ih fun w hw => h w (by simp [hw])]
  cases f with
  | none => exact zero b (by simpa using hf)
  | some w =>
    have hm := (hf w).2 rfl
    clear hf
    induction b with
    | nil => simp at hm
    | cons r b ih =>
      rw [List.pairwise_cons] at hd
      rcases List.mem_cons.1 hm with rfl | hm
      · simp [zero b fun w' hw' => hd.1 _ hw' rfl]
      · have : r.1 ≠ a := hd.1 _ hm
        simpa [this] using ih hd.2 hm
end
end Batch
end DBSPmini
