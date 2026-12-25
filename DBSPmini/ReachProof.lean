import DBSPmini.Reach

/-! # Correctness of incremental reachability

* Soundness: ranks strictly decrease along supports, so every kept row is
  reachable, by induction on its rank.
* Completeness: after `grow`, the reached rows contain the seeds and are closed
  under edges, so they include everything reachable. -/

namespace DBSPmini
open Batch

variable {τ α : Type} [DecidableEq τ] [Hashable τ] [DecidableEq α] [Hashable α]

namespace Graph

/-- `b` has a seed, or a reached predecessor ranked below `n`. -/
def Sup (g : Graph τ α) (r : Reached τ α) (b : τ × α) (n : Nat) : Prop :=
  0 < g.seeds.weight b ∨
    ∃ p m, 0 < (g.inn.group b.2).weight p ∧ r.rank? (b.1, p) = some m ∧ m < n

/-- Both edge indexes agree. -/
def Dual (g : Graph τ α) : Prop := ∀ a c, (g.inn.group c).weight a = (g.out.group a).weight c

theorem supported_iff (g : Graph τ α) (r : Reached τ α) (b : τ × α) (n : Nat) :
    g.supported r b n = true ↔ g.Sup r b n := by
  simp only [supported, Sup, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true,
    Trace.mem_positives]
  constructor
  · rintro (h | ⟨p, hp, h⟩)
    · exact .inl h
    · split at h
      · rename_i m hm; exact .inr ⟨p, m, hp, hm, by simpa using h⟩
      · simp at h
  · rintro (h | ⟨p, m, hp, hm, h⟩)
    · exact .inl h
    · exact .inr ⟨p, hp, by simp [hm, h]⟩

theorem entry?_sound {g : Graph τ α} {r : Reached τ α} {b : τ × α} {n : Nat}
    (h : g.entry? r b = some n) : g.Sup r b n := by
  unfold entry? at h
  split at h
  · simp at h
  split at h
  · exact .inl ‹_›
  · obtain ⟨p, hp, h⟩ := List.exists_of_findSome?_eq_some h
    rw [Trace.mem_positives] at hp
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨m, hm, rfl⟩ := h
    exact .inr ⟨p, m, hp, hm, by omega⟩

theorem entry?_complete {g : Graph τ α} {r : Reached τ α} {b : τ × α}
    (hb : r.rank? b = none) {n : Nat} (h : g.Sup r b n) : ∃ m, g.entry? r b = some m := by
  unfold entry?
  rw [hb]
  simp only [Option.isSome_none, Bool.false_eq_true, ite_false]
  split
  · exact ⟨_, rfl⟩
  · rcases h with h | ⟨p, m, hp, hm, _⟩
    · contradiction
    · rw [← Option.isSome_iff_exists, List.findSome?_isSome_iff]
      exact ⟨p, by simpa using hp, by simp [hm]⟩

theorem mem_next (g : Graph τ α) (b c : τ × α) :
    c ∈ g.next b ↔ b.1 = c.1 ∧ 0 < (g.out.group b.2).weight c.2 := by
  obtain ⟨t, c⟩ := c
  simp only [next, List.mem_map, Trace.mem_positives, Prod.mk.injEq]
  grind

theorem shrink_spec (g : Graph τ α) (hd : g.Dual) (work : List (τ × α)) (r : Reached τ α)
    (o : Batch (τ × α)) (h : ∀ b n, r.rank? b = some n → g.Sup r b n ∨ b ∈ work) :
    (∀ b n, (g.shrink work r o).1.rank? b = some n → g.Sup (g.shrink work r o).1 b n) ∧
    (∀ b, (g.shrink work r o).1.rank? b = none ∨ (g.shrink work r o).1.rank? b = r.rank? b) ∧
    (∀ b, weight (g.shrink work r o).2 b + r.ind b
      = weight o b + (g.shrink work r o).1.ind b) := by
  fun_induction shrink g work r o with
  | case1 r o =>
    exact ⟨fun b n hb => (h b n hb).resolve_right (by simp), fun b => .inr rfl, fun b => rfl⟩
  | case2 r o b work hb ih =>
    refine ih fun c n hc => ?_
    rcases h c n hc with h | h
    · exact .inl h
    · rcases List.mem_cons.1 h with rfl | h
      · simp [hb] at hc
      · exact .inr h
  | case3 r o b work n hb hs ih =>
    refine ih fun c m hc => ?_
    rcases h c m hc with h | h
    · exact .inl h
    · rcases List.mem_cons.1 h with rfl | h
      · rw [hb] at hc; cases hc; exact .inl ((supported_iff ..).1 hs)
      · exact .inr h
  | case4 r o b work n hb hs ih =>
    obtain ⟨ih1, ih2, ih3⟩ := ih (by
      intro c m hc
      rw [Reached.rank?_del] at hc
      split at hc
      · simp at hc
      rename_i hbc
      rcases h c m hc with (h | ⟨p, k, hp, hk, hlt⟩) | h
      · exact .inl (.inl h)
      · by_cases hbp : b = (c.1, p)
        · right
          rw [List.mem_append, mem_next]
          left; subst hbp; exact ⟨rfl, by rw [← hd]; exact hp⟩
        · exact .inl (.inr ⟨p, k, hp, by simp [hbp, hk], hlt⟩)
      · rcases List.mem_cons.1 h with rfl | h
        · exact absurd rfl hbc
        · exact .inr (List.mem_append_right _ h))
    refine ⟨ih1, fun c => ?_, fun c => ?_⟩
    · rcases ih2 c with h | h
      · exact .inl h
      · rw [Reached.rank?_del] at h
        split at h
        · exact .inl h
        · exact .inr h
    · have := ih3 c
      simp only [weight_cons, Reached.ind, Reached.rank?_del] at this ⊢
      by_cases hbc : b = c
      · subst hbc; simp [hb] at this ⊢; omega
      · simp only [hbc, ite_false] at this ⊢; omega

/-- Reached rows and waiting rows together contain the seeds, and every edge
out of a reached row leads to one of them. -/
def Closed (g : Graph τ α) (r : Reached τ α) (w : List ((τ × α) × Nat)) : Prop :=
  (∀ b, 0 < g.seeds.weight b → r.rank? b ≠ none ∨ b ∈ w.map (·.1)) ∧
  (∀ b c, r.rank? b ≠ none → c ∈ g.next b → r.rank? c ≠ none ∨ c ∈ w.map (·.1))

theorem Sup.put {g : Graph τ α} {r : Reached τ α} {b c : τ × α} {n m : Nat}
    (h : g.Sup r c m) (hb : r.rank? b = none) : g.Sup (r.put b n) c m := by
  rcases h with h | ⟨p, k, hp, hk, hlt⟩
  · exact .inl h
  · refine .inr ⟨p, k, hp, ?_, hlt⟩
    rw [Reached.rank?_put, ite_eq_right, hk]
    rintro rfl; simp [hb] at hk

theorem grow_spec (g : Graph τ α) (hd : g.Dual) (cur nxt : List ((τ × α) × Nat))
    (r : Reached τ α) (o : Batch (τ × α))
    (hs : ∀ b n, r.rank? b = some n → g.Sup r b n)
    (hw : ∀ x ∈ cur ++ nxt, g.Sup r x.1 x.2)
    (hc : g.Closed r (cur ++ nxt)) :
    (∀ b n, (g.grow cur nxt r o).1.rank? b = some n → g.Sup (g.grow cur nxt r o).1 b n) ∧
    g.Closed (g.grow cur nxt r o).1 [] ∧
    (∀ b, weight (g.grow cur nxt r o).2 b + r.ind b
      = weight o b + (g.grow cur nxt r o).1.ind b) := by
  fun_induction grow g cur nxt r o with
  | case1 r o => exact ⟨hs, hc, fun _ => rfl⟩
  | case2 r o x nxt ih => exact ih hs (by simpa using hw) (by simpa using hc)
  | case3 r o b n cur nxt m hb ih =>
    refine ih hs (fun x hx => hw x (List.mem_cons_of_mem _ hx)) ⟨fun c h => ?_, fun a c h h' => ?_⟩
    · rcases hc.1 c h with h | h
      · exact .inl h
      · rcases List.mem_cons.1 h with rfl | h
        · exact .inl (by simp [hb])
        · exact .inr h
    · rcases hc.2 a c h h' with h | h
      · exact .inl h
      · rcases List.mem_cons.1 h with rfl | h
        · exact .inl (by simp [hb])
        · exact .inr h
  | case4 r o b n cur nxt hb ih =>
    have hbn : g.Sup r b n := hw (b, n) (by simp)
    obtain ⟨ih1, ih2, ih3⟩ := ih
      (by
        intro c m hcm
        rw [Reached.rank?_put] at hcm
        split at hcm
        · rename_i e; subst e; cases hcm; exact hbn.put hb
        · exact (hs c m hcm).put hb)
      (by
        intro x hx
        simp only [List.mem_append, List.mem_map] at hx
        rcases hx with hx | ⟨c, hcn, rfl⟩ | hx
        · exact (hw x (by simp [hx])).put hb
        · rw [mem_next] at hcn
          exact .inr ⟨b.2, n, by rw [hd]; exact hcn.2, by rw [← hcn.1]; simp, by simp⟩
        · exact (hw x (by simp [hx])).put hb)
      (by
        have keep : ∀ c, r.rank? c ≠ none ∨ c ∈ (((b, n) :: cur) ++ nxt).map (·.1) →
            (r.put b n).rank? c ≠ none ∨
              c ∈ (cur ++ ((g.next b).map (·, n + 1) ++ nxt)).map (·.1) := by
          intro c h
          rw [Reached.rank?_put]
          by_cases hbc : b = c
          · left; simp [hbc]
          · simp only [hbc, ite_false]
            rcases h with h | h
            · exact .inl h
            · right
              simp only [List.cons_append, List.map_cons, List.mem_cons, List.map_append,
                List.mem_append] at h ⊢
              rcases h with h | h | h
              · exact absurd h.symm hbc
              · exact .inl h
              · exact .inr (.inr h)
        refine ⟨fun c h => keep c (hc.1 c h), fun a c h h' => ?_⟩
        rw [Reached.rank?_put] at h
        by_cases hba : b = a
        · subst hba; right
          simp only [List.map_append, List.mem_append, List.map_map]
          right; left; simpa using h'
        · simp only [hba, ite_false] at h
          exact keep c (hc.2 a c h h'))
    refine ⟨ih1, ih2, fun c => ?_⟩
    have := ih3 c
    simp only [weight_cons, Reached.ind, Reached.rank?_put] at this ⊢
    by_cases hbc : b = c
    · subst hbc; simp [hb] at this ⊢; omega
    · simp only [hbc, ite_false] at this ⊢; omega

/-- Rows that are supported and closed are exactly the reachable ones. -/
theorem reached_iff {g : Graph τ α} {r : Reached τ α} {s e} (hg : g.Stores s e)
    (hs : ∀ b n, r.rank? b = some n → g.Sup r b n) (hc : g.Closed r []) (t : τ) (a : α) :
    r.rank? (t, a) ≠ none ↔ Reachable s e t a := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := Option.ne_none_iff_exists'.1 h
    clear h
    induction n using Nat.strongRecOn generalizing a with
    | ind n ih =>
      rcases hs _ _ hn with h | ⟨p, m, hp, hm, hlt⟩
      · exact .seed (by rw [← hg.1]; exact h)
      · exact .step (ih m hlt p hm) (by rw [← hg.2.2]; exact hp)
  · intro h
    induction h with
    | seed h => exact (hc.1 _ (by rw [hg.1]; exact h)).resolve_right (by simp)
    | step _ h ih =>
      refine (hc.2 _ _ ih ?_).resolve_right (by simp)
      rw [mem_next]; exact ⟨rfl, by rw [hg.2.1]; exact h⟩

/-- Rows whose support may have been affected by the change. -/
def touched (r : Reached τ α) (ds : Batch (τ × α)) (de : Batch (α × α)) : List (τ × α) :=
  ds.map (·.1) ++ de.flatMap fun e => (r.tagsAt e.1.2).map (·, e.1.2)

/-- Rows that may need adding back, or adding for the first time. -/
def entries (g : Graph τ α) (r : Reached τ α) (removed : Batch (τ × α)) (ds : Batch (τ × α))
    (de : Batch (α × α)) : List ((τ × α) × Nat) :=
  (removed.map (·.1) ++ ds.map (·.1) ++ de.flatMap fun e => (r.tagsAt e.1.1).map (·, e.1.2)).filterMap
    fun b => (g.entry? r b).map (b, ·)

/-- Apply a change of seeds and edges: first remove unsupported rows, then grow. -/
def step (st : Graph τ α × Reached τ α) (d : Batch (τ × α) × Batch (α × α)) :
    (Graph τ α × Reached τ α) × Batch (τ × α) :=
  let (g, r) := st
  let work := touched r d.1 d.2
  let g := g.update d.1 d.2
  let (r, removed) := g.shrink work r []
  let (r, o) := g.grow (g.entries r removed d.1 d.2) [] r removed
  ((g, r), o)

/-- The stored rows are the reachable rows, each properly supported. -/
def Inv (st : Graph τ α × Reached τ α) (x : Batch (τ × α) × Batch (α × α)) : Prop :=
  st.1.Stores x.1 x.2 ∧ (∀ b n, st.2.rank? b = some n → st.1.Sup st.2 b n) ∧ st.1.Closed st.2 []

theorem inv_empty : Inv ((empty, ∅) : Graph τ α × Reached τ α) ([], []) :=
  ⟨stores_empty, by simp, by simp [Closed, empty]⟩

theorem step_spec {g : Graph τ α} {r : Reached τ α} {s e} (h : Inv (g, r) (s, e)) (ds de) :
    Inv (step (g, r) (ds, de)).1 (s ++ ds, e ++ de) ∧
    ∀ b, weight (step (g, r) (ds, de)).2 b + r.ind b = (step (g, r) (ds, de)).1.2.ind b := by
  obtain ⟨hg, hs, hc⟩ := h
  have hg' := stores_update hg ds de
  have hd : (g.update ds de).Dual := fun a c => by rw [hg'.2.2, hg'.2.1]
  -- Anything not mentioned in the change keeps its weight.
  have seed_same : ∀ b, b ∉ ds.map (·.1) →
      (g.update ds de).seeds.weight b = g.seeds.weight b := by
    intro b hb; rw [hg'.1, hg.1, weight_append, weight_eq_zero_of_not_mem _ _ hb]; simp
  have edge_same : ∀ a c, (a, c) ∉ de.map (·.1) →
      weight (e ++ de) (a, c) = weight e (a, c) := by
    intro a c hb; rw [weight_append, weight_eq_zero_of_not_mem _ _ hb]; simp
  obtain ⟨s1, s2, s3⟩ := shrink_spec (g.update ds de) hd (touched r ds de) r [] (by
    intro b n hb
    by_cases hbs : b ∈ ds.map (·.1)
    · exact .inr (by simp only [touched, List.mem_append]; exact .inl hbs)
    rcases hs b n hb with h | ⟨p, m, hp, hm, hlt⟩
    · exact .inl (.inl (by rw [seed_same b hbs]; exact h))
    · by_cases hpe : (p, b.2) ∈ de.map (·.1)
      · right
        simp only [touched, List.mem_append, List.mem_flatMap, List.mem_map] at hpe ⊢
        obtain ⟨x, hx, hxe⟩ := hpe
        exact .inr ⟨x, hx, b.1, by rw [Reached.mem_tagsAt, hxe]; simp [hb], by rw [hxe]⟩
      · refine .inl (.inr ⟨p, m, ?_, hm, hlt⟩)
        rw [hg'.2.2, edge_same _ _ hpe, ← hg.2.2]; exact hp)
  generalize hq : (g.update ds de).shrink (touched r ds de) r [] = q at s1 s2 s3
  obtain ⟨r1, removed⟩ := q
  simp only [weight_nil, Int.zero_add] at s1 s2 s3
  -- A row that was reached is still there or was recorded as removed.
  have gone : ∀ b, r.rank? b ≠ none → r1.rank? b ≠ none ∨ b ∈ removed.map (·.1) := by
    intro b hb
    by_cases h1 : r1.rank? b = none
    · right
      apply Classical.byContradiction; intro hn
      have := s3 b
      rw [weight_eq_zero_of_not_mem _ _ hn] at this
      simp only [Reached.ind, h1] at this
      cases h2 : r.rank? b with
      | none => exact hb h2
      | some => simp [h2] at this
    · exact .inl h1
  have enter : ∀ b n, r1.rank? b = none → (g.update ds de).Sup r1 b n →
      (b ∈ removed.map (·.1) ∨ b ∈ ds.map (·.1) ∨
        b ∈ de.flatMap fun e : (α × α) × Int => (r1.tagsAt e.1.1).map (·, e.1.2)) →
      b ∈ ((g.update ds de).entries r1 removed ds de ++ []).map
        (fun x : (τ × α) × Nat => x.1) := by
    intro b n h1 h2 h3
    obtain ⟨m, hm⟩ := entry?_complete h1 h2
    rw [List.append_nil, List.mem_map]
    refine ⟨(b, m), List.mem_filterMap.2 ⟨b, ?_, by simp [hm]⟩, rfl⟩
    rw [List.mem_append, List.mem_append, or_assoc]; exact h3
  obtain ⟨g1, g2, g3⟩ := grow_spec (g.update ds de) hd
    ((g.update ds de).entries r1 removed ds de) [] r1 removed s1
    (by
      intro x hx
      simp only [List.append_nil, entries, List.mem_filterMap, Option.map_eq_some_iff] at hx
      obtain ⟨b, _, n, hn, rfl⟩ := hx
      exact entry?_sound hn)
    (by
      refine ⟨fun b hb => ?_, fun b c hb hbc => ?_⟩
      · by_cases h1 : r1.rank? b = none
        · right
          refine enter b 0 h1 (.inl hb) ?_
          by_cases hbs : b ∈ ds.map (·.1)
          · exact .inr (.inl hbs)
          · rw [seed_same b hbs] at hb
            exact .inl ((gone b ((hc.1 b hb).resolve_right (by simp))).resolve_left (by simp [h1]))
        · exact .inl h1
      · by_cases h1 : r1.rank? c = none
        · right
          obtain ⟨n, hn⟩ := Option.ne_none_iff_exists'.1 hb
          obtain ⟨ht, hw⟩ := (mem_next ..).1 hbc
          refine enter c (n + 1) h1
            (.inr ⟨b.2, n, by rw [hd]; exact hw, by rw [← ht]; exact hn, by omega⟩) ?_
          by_cases hpe : (b.2, c.2) ∈ de.map (·.1)
          · right; right
            simp only [List.mem_flatMap, List.mem_map] at hpe ⊢
            obtain ⟨x, hx, hxe⟩ := hpe
            exact ⟨x, hx, c.1, by rw [Reached.mem_tagsAt, hxe, ← ht]; simp [hn], by rw [hxe]⟩
          · left
            have hbr : r.rank? b ≠ none := by
              rcases s2 b with h | h
              · exact absurd h hb
              · rwa [← h]
            rw [hg'.2.1, edge_same _ _ hpe, ← hg.2.1] at hw
            exact (gone c ((hc.2 b c hbr ((mem_next ..).2 ⟨ht, hw⟩)).resolve_right
              (by simp))).resolve_left (by simp [h1])
        · exact .inl h1)
  have hstep : step (g, r) (ds, de) =
      ((g.update ds de, ((g.update ds de).grow
        ((g.update ds de).entries r1 removed ds de) [] r1 removed).1),
        ((g.update ds de).grow ((g.update ds de).entries r1 removed ds de) [] r1 removed).2) := by
    simp only [step, hq]
  rw [hstep]
  refine ⟨⟨hg', g1, g2⟩, fun b => ?_⟩
  have := g3 b; have := s3 b
  dsimp only; omega

open Classical in
/-- The stored rows are exactly the reachable rows. -/
theorem ind_eq {st : Graph τ α × Reached τ α} {x} (h : Inv st x) (t : τ) (a : α) :
    st.2.ind (t, a) = if Reachable x.1 x.2 t a then 1 else 0 := by
  have := reached_iff h.1 h.2.1 h.2.2 t a
  unfold Reached.ind
  cases hr : st.2.rank? (t, a) with
  | none => simp [hr] at this; simp [this]
  | some => simp [hr] at this; simp [this]

end Graph

omit [Hashable τ] [Hashable α] in
theorem Reachable.congr {s s' : Batch (τ × α)} {e e' : Batch (α × α)}
    (hs : Batch.Equiv s s') (he : Batch.Equiv e e') {t a} (h : Reachable s e t a) :
    Reachable s' e' t a := by
  induction h with
  | seed h => exact .seed (by rw [← hs]; exact h)
  | step _ h ih => exact .step ih (by rw [← he]; exact h)

namespace Op

/-- All reachable rows, found by one search from an empty state. Its meaning is
given by `weight_reachSpec`, in terms of the definition `Reachable`. -/
def reachSpec (x : Batch (τ × α) × Batch (α × α)) : Batch (τ × α) :=
  (Graph.step (Graph.empty, ∅) x).2

open Classical in
/-- The answer holds each reachable row exactly once, and nothing else. -/
theorem weight_reachSpec (x : Batch (τ × α) × Batch (α × α)) (t : τ) (a : α) :
    weight (reachSpec x) (t, a) = if Reachable x.1 x.2 t a then 1 else 0 := by
  have h := Graph.step_spec (Graph.inv_empty (τ := τ) (α := α)) x.1 x.2
  have h2 := h.2 (t, a)
  rw [Graph.ind_eq h.1] at h2
  simpa [Reached.ind, reachSpec] using h2

/-- Which nodes does each tag reach? Takes `(tag, start node)` seeds and
`(from, to)` edges. -/
def reach : Query (Batch (τ × α) × Batch (α × α)) (Batch (τ × α)) where
  spec := reachSpec
  State := Graph τ α × Reached τ α
  init := (Graph.empty, ∅)
  step := Graph.step
  Inv := Graph.Inv
  spec_congr {x y} h := fun (t, a) => by
    rw [weight_reachSpec, weight_reachSpec]
    have : ∀ x y : Batch (τ × α) × Batch (α × α), Change.Equiv x y →
        Reachable x.1 x.2 t a → Reachable y.1 y.2 t a := fun _ _ h => Reachable.congr h.1 h.2
    by_cases hx : Reachable x.1 x.2 t a
    · simp [hx, this _ _ h hx]
    · have hy : ¬ Reachable y.1 y.2 t a := fun hy => hx (this _ _ (Change.symm h) hy)
      simp [hx, hy]
  spec_zero := fun (t, a) => by
    rw [weight_reachSpec, ite_eq_right]
    · rfl
    · intro h
      have : ∀ t a, ¬ Reachable (τ := τ) (α := α) [] [] t a := by
        intro t a h; induction h with
        | seed h => simp at h
        | step _ h => simp at h
      exact this _ _ h
  inv_init := Graph.inv_empty
  inv_step d h := (Graph.step_spec h d.1 d.2).1
  correct {st x} d h := fun (t, a) => by
    have h' := Graph.step_spec (g := st.1) (r := st.2) h d.1 d.2
    have h2 := h'.2 (t, a)
    rw [Graph.ind_eq h'.1, Graph.ind_eq (st := (st.1, st.2)) h] at h2
    show weight (reachSpec x ++ (Graph.step st d).2) (t, a)
      = weight (reachSpec (x.1 ++ d.1, x.2 ++ d.2)) (t, a)
    rw [weight_append, weight_reachSpec, weight_reachSpec, ← h2]
    exact Int.add_comm ..

end Op
end DBSPmini
