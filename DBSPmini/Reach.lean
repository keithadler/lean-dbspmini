import DBSPmini.Reduce

/-! # Incremental reachability

Rows are `(tag, node)`. A tag reaches a node if it is seeded there, or if it
reaches a node with an edge to it. Edges and seeds may be added and removed in
any order, and the graph may contain cycles.

Every reached row is stored with a *rank*. A row may rely on a seed, or on a
reached predecessor of strictly smaller rank. Rows on a cycle therefore cannot
hold each other up, and a deletion only disturbs rows that lose all such support. -/

namespace DBSPmini
open Batch

/-- The definition of reachability. Rows count as present when their weight is positive. -/
inductive Reachable {τ α : Type} [DecidableEq τ] [DecidableEq α]
    (seeds : Batch (τ × α)) (edges : Batch (α × α)) : τ → α → Prop
  | seed {t a} : 0 < weight seeds (t, a) → Reachable seeds edges t a
  | step {t a c} : Reachable seeds edges t a → 0 < weight edges (a, c) →
      Reachable seeds edges t c

section ListLemmas
variable {β : Type} [DecidableEq β]

theorem length_lt_of_missing : ∀ {l₁ l₂ : List β}, l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) →
    ∀ {b}, b ∈ l₂ → b ∉ l₁ → l₁.length < l₂.length
  | [], l₂, _, _, b, hb, _ => List.length_pos_of_mem hb
  | x :: l₁, l₂, hd, hs, b, hb, hn => by
    rw [List.nodup_cons] at hd
    have hx : x ∈ l₂ := hs x (by simp)
    have := length_lt_of_missing (l₁ := l₁) (l₂ := l₂.erase x) hd.2
      (fun y hy => (List.mem_erase_of_ne (by rintro rfl; exact hd.1 hy)).2 (hs y (by simp [hy])))
      ((List.mem_erase_of_ne (by rintro rfl; simp at hn)).2 hb) (fun h => hn (by simp [h]))
    have h2 := List.length_erase_of_mem hx
    have h3 := List.length_pos_of_mem hx
    simp only [List.length_cons]; omega

theorem dedup_length_lt {l₁ l₂ : List β} (hs : ∀ x ∈ l₁, x ∈ l₂) {b : β} (hb : b ∈ l₂)
    (hn : b ∉ l₁) : (dedup l₁).length < (dedup l₂).length :=
  length_lt_of_missing (nodup_dedup _) (fun x hx => (mem_dedup _ _).2 (hs x ((mem_dedup _ _).1 hx)))
    ((mem_dedup _ _).2 hb) (fun h => hn ((mem_dedup _ _).1 h))

theorem dedup_length_le {l₁ l₂ : List β} (hs : ∀ x ∈ l₁, x ∈ l₂) :
    (dedup l₁).length ≤ (dedup l₂).length := by
  by_cases h : ∃ b, b ∈ l₂ ∧ b ∉ l₁
  · obtain ⟨b, h1, h2⟩ := h; exact Nat.le_of_lt (dedup_length_lt hs h1 h2)
  · have hs' : ∀ x ∈ l₂, x ∈ l₁ := fun x hx => Classical.byContradiction fun hn => h ⟨x, hx, hn⟩
    apply Nat.le_of_not_lt; intro hlt
    obtain ⟨b, hb⟩ : ∃ b, b ∈ dedup l₁ := List.exists_mem_of_length_pos (by omega)
    have := length_lt_of_missing (l₁ := (dedup l₁).erase b) (l₂ := dedup l₂)
      ((nodup_dedup _).erase _)
      (fun x hx => (mem_dedup _ _).2 (hs x ((mem_dedup _ _).1 (List.mem_of_mem_erase hx))))
      ((mem_dedup _ _).2 (hs b ((mem_dedup _ _).1 hb))) ((nodup_dedup _).not_mem_erase)
    have h2 := List.length_erase_of_mem hb
    omega

theorem weight_eq_zero_of_not_mem (b : Batch β) (a : β) (h : a ∉ b.map (·.1)) :
    weight b a = 0 := by
  induction b with
  | nil => rfl
  | cons r b ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    have : ¬ r.1 = a := fun e => h.1 e.symm
    simp [this, ih h.2]
end ListLemmas

section
variable {τ α : Type} [DecidableEq τ] [Hashable τ] [DecidableEq α] [Hashable α]

/-- Rows of a trace with positive weight. -/
def Trace.positives (t : Trace α) : List α :=
  t.toList.filterMap fun r => if 0 < r.2 then some r.1 else none

@[simp] theorem Trace.mem_positives (t : Trace α) (a : α) :
    a ∈ t.positives ↔ 0 < t.weight a := by
  simp only [positives, List.mem_filterMap, weight]
  constructor
  · rintro ⟨⟨x, w⟩, hm, h⟩
    rw [Std.HashMap.mem_toList_iff_getElem?_eq_some] at hm
    simp only [Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨h, rfl⟩ := h
    simpa [hm] using h
  · intro h
    cases hw : t[a]? with
    | none => simp [hw] at h
    | some w => exact ⟨(a, w), Std.HashMap.mem_toList_iff_getElem?_eq_some.2 hw, by simpa [hw] using h⟩

/-- Reached rows with their ranks, grouped by node. -/
abbrev Reached (τ α : Type) [DecidableEq τ] [Hashable τ] [DecidableEq α] [Hashable α] :=
  Std.HashMap α (Std.HashMap τ Nat)

namespace Reached

def rank? (r : Reached τ α) (b : τ × α) : Option Nat := (r[b.2]?.getD ∅)[b.1]?

def put (r : Reached τ α) (b : τ × α) (n : Nat) : Reached τ α :=
  r.alter b.2 fun o => some ((o.getD ∅).insert b.1 n)

def del (r : Reached τ α) (b : τ × α) : Reached τ α :=
  r.alter b.2 fun o => let m := (o.getD ∅).erase b.1; if m.isEmpty then none else some m

/-- Tags that reach node `a`. -/
def tagsAt (r : Reached τ α) (a : α) : List τ := (r[a]?.getD ∅).keys

def rows (r : Reached τ α) : List (τ × α) := r.keys.flatMap fun a => (r.tagsAt a).map (·, a)

/-- 1 if the row is reached, else 0. -/
def ind (r : Reached τ α) (b : τ × α) : Int := if (r.rank? b).isSome then 1 else 0

@[simp] theorem rank?_empty (b : τ × α) : rank? (∅ : Reached τ α) b = none := by simp [rank?]

@[simp] theorem rank?_put (r : Reached τ α) (b c : τ × α) (n : Nat) :
    (r.put b n).rank? c = if b = c then some n else r.rank? c := by
  obtain ⟨t, a⟩ := b; obtain ⟨u, d⟩ := c
  simp only [rank?, put, Std.HashMap.getElem?_alter, beq_iff_eq, Prod.mk.injEq]
  by_cases h : a = d
  · subst h; simp [Std.HashMap.getElem?_insert]
  · simp [h]

@[simp] theorem rank?_del (r : Reached τ α) (b c : τ × α) :
    (r.del b).rank? c = if b = c then none else r.rank? c := by
  obtain ⟨t, a⟩ := b; obtain ⟨u, d⟩ := c
  simp only [rank?, del, Std.HashMap.getElem?_alter, beq_iff_eq, Prod.mk.injEq]
  by_cases h : a = d
  · subst h
    have e : ((r[a]?.getD ∅).erase t)[u]? = if t = u then none else (r[a]?.getD ∅)[u]? := by
      simp [Std.HashMap.getElem?_erase]
    simp only [ite_true, and_true, ← e]
    split
    · rename_i he; simp [Std.HashMap.getElem?_of_isEmpty he]
    · simp
  · simp [h]

theorem mem_tagsAt (r : Reached τ α) (t : τ) (a : α) :
    t ∈ r.tagsAt a ↔ (r.rank? (t, a)).isSome := by
  simp [tagsAt, rank?, Std.HashMap.mem_keys]

theorem mem_rows (r : Reached τ α) (b : τ × α) : b ∈ r.rows ↔ (r.rank? b).isSome := by
  obtain ⟨t, a⟩ := b
  simp only [rows, List.mem_flatMap, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨_, _, _, h, rfl, rfl⟩; exact (mem_tagsAt ..).1 h
  · intro h
    refine ⟨a, ?_, t, (mem_tagsAt ..).2 h, rfl, rfl⟩
    rw [Std.HashMap.mem_keys]
    apply Classical.byContradiction; intro hn
    simp [rank?, Std.HashMap.getElem?_eq_none hn] at h

/-- Number of reached rows; used only to show termination. -/
def size (r : Reached τ α) : Nat := (dedup r.rows).length

theorem size_del_lt (r : Reached τ α) (b : τ × α) {n} (h : r.rank? b = some n) :
    (r.del b).size < r.size := by
  apply dedup_length_lt (b := b)
  · intro c; rw [mem_rows, mem_rows, rank?_del]; split <;> simp
  · rw [mem_rows, h]; rfl
  · rw [mem_rows, rank?_del]; simp

end Reached

/-- Seeds, and edges indexed in both directions. -/
structure Graph (τ α : Type) [DecidableEq τ] [Hashable τ] [DecidableEq α] [Hashable α] where
  seeds : Trace (τ × α)
  out : Index α α
  inn : Index α α

namespace Graph

def empty : Graph τ α := ⟨∅, ∅, ∅⟩

def update (g : Graph τ α) (ds : Batch (τ × α)) (de : Batch (α × α)) : Graph τ α :=
  let ⟨s, o, i⟩ := g
  ⟨s.addBatch ds, o.addBatch de, i.addBatch (de.map fun r => ((r.1.2, r.1.1), r.2))⟩

/-- `g` stores exactly these seeds and edges. -/
def Stores (g : Graph τ α) (s : Batch (τ × α)) (e : Batch (α × α)) : Prop :=
  (∀ b, g.seeds.weight b = weight s b) ∧
  (∀ a c, (g.out.group a).weight c = weight e (a, c)) ∧
  (∀ a c, (g.inn.group c).weight a = weight e (a, c))

omit [Hashable α] in
theorem weight_swap (e : Batch (α × α)) (a c : α) :
    weight (e.map fun r => ((r.1.2, r.1.1), r.2)) (c, a) = weight e (a, c) := by
  induction e with
  | nil => rfl
  | cons r e ih =>
    simp only [List.map_cons, weight_cons, ih, Prod.ext_iff]
    simp only [and_comm]

theorem stores_empty : Stores (empty : Graph τ α) [] [] := by simp [Stores, empty]

theorem stores_update {g : Graph τ α} {s e} (h : g.Stores s e) (ds de) :
    (g.update ds de).Stores (s ++ ds) (e ++ de) := by
  refine ⟨fun b => ?_, fun a c => ?_, fun a c => ?_⟩
  · simp [update, h.1]
  · simp [update, h.2.1]
  · simp [update, h.2.2, weight_swap]

/-- Rows one edge after `b`. -/
def next (g : Graph τ α) (b : τ × α) : List (τ × α) := (g.out.group b.2).positives.map (b.1, ·)

/-- Does `b` have a seed, or a reached predecessor ranked below `n`? -/
def supported (g : Graph τ α) (r : Reached τ α) (b : τ × α) (n : Nat) : Bool :=
  0 < g.seeds.weight b || (g.inn.group b.2).positives.any fun p =>
    match r.rank? (b.1, p) with
    | some m => m < n
    | none => false

/-- A rank at which the unreached row `b` could be added, if it has any support. -/
def entry? (g : Graph τ α) (r : Reached τ α) (b : τ × α) : Option Nat :=
  if (r.rank? b).isSome then none
  else if 0 < g.seeds.weight b then some 0
  else (g.inn.group b.2).positives.findSome? fun p => (r.rank? (b.1, p)).map (· + 1)

/-- Remove rows that have lost their support, following consequences. -/
def shrink (g : Graph τ α) (work : List (τ × α)) (r : Reached τ α) (o : Batch (τ × α)) :
    Reached τ α × Batch (τ × α) :=
  match work with
  | [] => (r, o)
  | b :: work =>
    match h : r.rank? b with
    | none => shrink g work r o
    | some n =>
      if g.supported r b n then shrink g work r o
      else shrink g (g.next b ++ work) (r.del b) ((b, -1) :: o)
termination_by (r.size, work.length)
decreasing_by
  all_goals simp_wf
  · exact Prod.Lex.right _ (by omega)
  · exact Prod.Lex.right _ (by omega)
  · exact Prod.Lex.left _ _ (r.size_del_lt b h)

/-- Every row that `grow` could still add; used only to show termination. -/
def candidates (g : Graph τ α) (w : List ((τ × α) × Nat)) : List (τ × α) :=
  (w.map (·.1.1)).flatMap fun t =>
    (w.map (·.1.2) ++ g.out.keys.flatMap fun a => (g.out.group a).positives).map (t, ·)

def unseen (g : Graph τ α) (w : List ((τ × α) × Nat)) (r : Reached τ α) : Nat :=
  (dedup ((g.candidates w).filter fun b => (r.rank? b).isNone)).length

theorem mem_candidates (g : Graph τ α) (w : List ((τ × α) × Nat)) (b : τ × α) :
    b ∈ g.candidates w ↔ (∃ x ∈ w, x.1.1 = b.1) ∧
      ((∃ x ∈ w, x.1.2 = b.2) ∨ ∃ a, 0 < (g.out.group a).weight b.2) := by
  have hk : ∀ c, (∃ a, a ∈ g.out.keys ∧ 0 < (g.out.group a).weight c) ↔
      ∃ a, 0 < (g.out.group a).weight c := by
    intro c
    refine ⟨fun ⟨a, _, h⟩ => ⟨a, h⟩, fun ⟨a, h⟩ => ⟨a, ?_, h⟩⟩
    rw [Std.HashMap.mem_keys]
    apply Classical.byContradiction; intro hn
    simp [Index.group, Std.HashMap.getElem?_eq_none hn] at h
  obtain ⟨t, c⟩ := b
  simp only [candidates, List.mem_flatMap, List.mem_map, List.mem_append, Trace.mem_positives,
    Prod.mk.injEq, hk]
  constructor
  · rintro ⟨_, ht, _, hc, rfl, rfl⟩; exact ⟨ht, hc⟩
  · rintro ⟨ht, hc⟩; exact ⟨t, ht, c, hc, rfl, rfl⟩

theorem unseen_le (g : Graph τ α) {w w' : List ((τ × α) × Nat)} (r : Reached τ α)
    (h : ∀ x ∈ w, x ∈ w') : g.unseen w r ≤ g.unseen w' r := by
  apply dedup_length_le
  intro b
  simp only [List.mem_filter, mem_candidates]
  grind

theorem unseen_lt (g : Graph τ α) (b : τ × α) (n m : Nat) (cur nxt : List ((τ × α) × Nat))
    (r : Reached τ α) (h : r.rank? b = none) :
    g.unseen (cur ++ ((g.next b).map (·, m) ++ nxt)) (r.put b n)
      < g.unseen ((b, n) :: cur ++ nxt) r := by
  apply dedup_length_lt (b := b)
  · intro c
    simp only [List.mem_filter, mem_candidates, Reached.rank?_put]
    rintro ⟨⟨⟨x, hx, hx1⟩, h2⟩, h3⟩
    have hbc : ¬ b = c := by rintro rfl; simp at h3
    simp only [hbc, ite_false] at h3
    refine ⟨⟨?_, ?_⟩, h3⟩
    · simp only [next, List.mem_append, List.mem_map] at hx
      rcases hx with hx | ⟨_, ⟨_, _, rfl⟩, rfl⟩ | hx
      · exact ⟨x, by simp [hx], hx1⟩
      · exact ⟨(b, n), by simp, hx1⟩
      · exact ⟨x, by simp [hx], hx1⟩
    · rcases h2 with ⟨y, hy, hy1⟩ | h2
      · simp only [next, List.mem_append, List.mem_map, Trace.mem_positives] at hy
        rcases hy with hy | ⟨_, ⟨d, hd, rfl⟩, rfl⟩ | hy
        · exact .inl ⟨y, by simp [hy], hy1⟩
        · exact .inr ⟨b.2, by rw [← hy1]; exact hd⟩
        · exact .inl ⟨y, by simp [hy], hy1⟩
      · exact .inr h2
  · simp only [List.mem_filter, mem_candidates, h]
    exact ⟨⟨⟨(b, n), by simp, rfl⟩, .inl ⟨(b, n), by simp, rfl⟩⟩, rfl⟩
  · simp [List.mem_filter]

/-- Add rows breadth first, following edges to rows not yet reached. -/
def grow (g : Graph τ α) (cur nxt : List ((τ × α) × Nat)) (r : Reached τ α)
    (o : Batch (τ × α)) : Reached τ α × Batch (τ × α) :=
  match cur, nxt with
  | [], [] => (r, o)
  | [], x :: nxt => grow g (x :: nxt) [] r o
  | (b, n) :: cur, nxt =>
    match _h : r.rank? b with
    | some _ => grow g cur nxt r o
    | none => grow g cur ((g.next b).map (·, n + 1) ++ nxt) (r.put b n) ((b, 1) :: o)
termination_by (g.unseen (cur ++ nxt) r, nxt.length, cur.length)
decreasing_by
  all_goals simp_wf
  · exact Prod.Lex.right _ (Prod.Lex.left _ _ (by omega))
  · rcases Nat.lt_or_eq_of_le (g.unseen_le (w := cur ++ nxt) (w' := (b, n) :: (cur ++ nxt)) r
      (fun x hx => List.mem_cons_of_mem _ hx)) with h | h
    · exact Prod.Lex.left _ _ h
    · rw [h]; exact Prod.Lex.right _ (Prod.Lex.right _ (by omega))
  · exact Prod.Lex.left _ _ (g.unseen_lt b n (n + 1) cur nxt r _h)

end Graph
end
end DBSPmini
