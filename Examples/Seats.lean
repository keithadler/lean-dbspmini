import DBSPmini
open DBSPmini

/-! # A box office that cannot sell a seat twice

Requests arrive one after another. Each is granted or refused by looking at the live
view of free seats, which the engine updates after every sale. There is no second copy
of the state to keep in step: the view that decides is the view `Live` proves correct.

`Office.no_seat_sold_twice` is the guarantee. `Office.reserve_iff` says the office is
not merely safe but fair: a listed seat goes to the first request for it.

Not covered: holds, payments, cancellations, saving to disk, and sharing one office
between threads. Requests must reach an office one at a time. -/

namespace Seats
open Batch

variable {σ β γ : Type} [DecidableEq σ] [Hashable σ] [DecidableEq β] [DecidableEq γ] [Hashable γ]

/-- The seats on sale, and the tickets sold as `(seat, buyer)`. -/
abbrev Sales (σ β : Type) := Batch σ × Batch (σ × β)

/-- Seats on sale without a ticket. `distinct` makes a seat listed twice count once. -/
def unsold : Query (Sales σ β) (Batch σ) :=
  Query.fst.distinct.minus (Query.snd.map Prod.fst)

/-- The free seats, and any other query to keep up to date for display. -/
structure Office (board : Query (Sales σ β) (Batch γ)) where
  free : Live (unsold (σ := σ) (β := β))
  board : Live board

/-- Everything sold so far, as input for a query. -/
def sales (venue : List σ) (sold : List (σ × β)) : Sales σ β :=
  (venue.map (·, 1), sold.map (·, 1))

namespace Office
variable {board : Query (Sales σ β) (Batch γ)}

def start (board : Query (Sales σ β) (Batch γ)) (venue : List σ) : Office board :=
  ⟨((Live.start _).push (sales venue [])).1, ((Live.start _).push (sales venue [])).1⟩

/-- Sell `seat` to `buyer` if it is free. Returns whether it was sold. -/
def reserve (o : Office board) (seat : σ) (buyer : β) : Office board × Bool :=
  let ⟨f, b⟩ := o
  if 0 < f.view.weight seat then
    let ticket : Sales σ β := ([], [((seat, buyer), 1)])
    (⟨(f.push ticket).1, (b.push ticket).1⟩, true)
  else (⟨f, b⟩, false)

/-- Serve requests in order. Returns the tickets sold, newest first. -/
def serve (o : Office board) (requests : List (σ × β)) : Office board × List (σ × β) :=
  requests.foldl (fun (o, sold) r =>
    match o.reserve r.1 r.2 with
    | (o, true) => (o, r :: sold)
    | (o, false) => (o, sold)) (o, [])

/-! ## Proofs -/

omit [Hashable σ] in
private theorem weight_ones (l : List σ) (s : σ) : weight (l.map (·, 1)) s = l.count s := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, weight_cons, ih, List.count_cons, beq_iff_eq]; split <;> grind

/-- What `unsold` means, in terms of the lists. -/
private theorem weight_free (venue : List σ) (sold : List (σ × β)) (s : σ) :
    weight (unsold.spec (sales venue sold)) s
      = (if s ∈ venue then 1 else 0) - ((sold.map Prod.fst).count s : Int) := by
  show weight (Op.distinct.spec (venue.map (·, 1))
    ++ scale (-1) ((sold.map (·, (1 : Int))).map fun r => (r.1.1, r.2))) s = _
  have h : (sold.map (·, (1 : Int))).map (fun r => (r.1.1, r.2))
      = (sold.map Prod.fst).map (·, 1) := by simp
  rw [weight_append, weight_scale, h, weight_ones, Op.weight_distinct_spec, weight_ones]
  have : 0 < (venue.count s : Int) ↔ s ∈ venue := by
    rw [← List.count_pos_iff]; omega
  simp only [this]; omega

/-- Both views describe exactly the tickets in `sold`, and those are in order. -/
private structure Good (venue : List σ) (o : Office board) (sold : List (σ × β)) : Prop where
  views : ∃ x, o.free.Represents x ∧ o.board.Represents x ∧ Change.Equiv x (sales venue sold)
  once : (sold.map Prod.fst).Nodup
  listed : ∀ t ∈ sold, t.1 ∈ venue

private theorem good_start (venue : List σ) : Good venue (start board venue) [] where
  views := ⟨_, Live.represents_push Live.represents_start _,
    Live.represents_push Live.represents_start _, fun _ => rfl, fun _ => rfl⟩
  once := by simp
  listed := by simp

private theorem Good.weight_view {venue : List σ} {o : Office board} {sold : List (σ × β)}
    (h : Good venue o sold) (s : σ) :
    o.free.view.weight s = if s ∈ venue ∧ s ∉ sold.map Prod.fst then 1 else 0 := by
  obtain ⟨x, hf, -, hx⟩ := h.views
  rw [hf.2, unsold.spec_congr hx s, weight_free, h.once.count]
  have : s ∈ sold.map Prod.fst → s ∈ venue := by
    intro hs; obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs; exact h.listed t ht
  by_cases h1 : s ∈ venue <;> by_cases h2 : s ∈ sold.map Prod.fst <;> simp_all

private theorem Good.granted {venue : List σ} {o : Office board} {sold : List (σ × β)}
    (h : Good venue o sold) (s : σ) (b : β) :
    (o.reserve s b).2 = true ↔ s ∈ venue ∧ s ∉ sold.map Prod.fst := by
  have := h.weight_view s
  unfold reserve
  split <;> split at this <;> simp_all

private theorem Good.reserve {venue : List σ} {o : Office board} {sold : List (σ × β)}
    (h : Good venue o sold) (r : σ × β) :
    Good venue (o.reserve r.1 r.2).1 (if (o.reserve r.1 r.2).2 then r :: sold else sold) := by
  by_cases hg : (o.reserve r.1 r.2).2 = true
  · obtain ⟨hv, hs⟩ := (h.granted _ _).1 hg
    obtain ⟨x, hf, hb, hx⟩ := h.views
    have he : (o.reserve r.1 r.2).1 =
        ⟨(o.free.push ([], [(r, 1)])).1, (o.board.push ([], [(r, 1)])).1⟩ := by
      unfold Office.reserve at hg ⊢; dsimp only at hg ⊢; split at hg <;> simp_all
    rw [ite_eq_left hg, he]
    refine ⟨⟨_, Live.represents_push hf _, Live.represents_push hb _, fun a => ?_, fun a => ?_⟩,
      by simpa using ⟨by simpa using hs, h.once⟩, by simpa [hv] using h.listed⟩
    · have := hx.1 a
      simpa [Change.add, sales] using this
    · have := hx.2 a
      simp only [Change.add, sales, List.map_cons, weight_append, weight_cons, weight_nil] at this ⊢
      omega
  · have he : (o.reserve r.1 r.2).1 = o := by
      unfold Office.reserve at hg ⊢; dsimp only at hg ⊢
      split
      · rename_i hp; simp [hp] at hg
      · rfl
    rw [ite_eq_right hg, he]; exact h

private theorem good_serve (venue : List σ) (requests : List (σ × β)) :
    Good venue ((start board venue).serve requests).1 ((start board venue).serve requests).2 := by
  suffices ∀ (o : Office board) sold, Good venue o sold →
      let p := requests.foldl (fun (p : Office board × List (σ × β)) r =>
        match p.1.reserve r.1 r.2 with
        | (o, true) => (o, r :: p.2)
        | (o, false) => (o, p.2)) (o, sold)
      Good venue p.1 p.2 from this _ _ (good_start venue)
  induction requests with
  | nil => exact fun _ _ h => h
  | cons r rs ih =>
    intro o sold h
    have := h.reserve r
    simp only [List.foldl_cons]
    generalize o.reserve r.1 r.2 = p at this ⊢
    obtain ⟨o', _ | _⟩ := p <;> exact ih _ _ (by simpa using this)

/-- **No seat is sold twice**, whatever is requested, in whatever order. -/
theorem no_seat_sold_twice (board : Query (Sales σ β) (Batch γ)) (venue : List σ)
    (requests : List (σ × β)) :
    (((start board venue).serve requests).2.map Prod.fst).Nodup :=
  (good_serve venue requests).once

/-- So two tickets for one seat are the same ticket. -/
theorem one_owner (board : Query (Sales σ β) (Batch γ)) (venue : List σ)
    (requests : List (σ × β)) {s : σ} {a b : β}
    (ha : (s, a) ∈ ((start board venue).serve requests).2)
    (hb : (s, b) ∈ ((start board venue).serve requests).2) : a = b := by
  have h := no_seat_sold_twice board venue requests
  generalize ((start board venue).serve requests).2 = sold at *
  induction sold with
  | nil => simp at ha
  | cons t sold ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at h
    rcases List.mem_cons.1 ha with ha' | ha' <;> rcases List.mem_cons.1 hb with hb' | hb'
    · exact (Prod.mk.inj (ha'.trans hb'.symm)).2
    · exact absurd (by rw [← ha']) (h.1 _ hb')
    · exact absurd (by rw [← hb']) (h.1 _ ha')
    · exact ih ha' hb' h.2

/-- A request is granted exactly when the seat is on sale and nobody has it yet. -/
theorem reserve_iff (board : Query (Sales σ β) (Batch γ)) (venue : List σ)
    (requests : List (σ × β)) (s : σ) (b : β) :
    (((start board venue).serve requests).1.reserve s b).2 = true ↔
      s ∈ venue ∧ ∀ t ∈ ((start board venue).serve requests).2, t.1 ≠ s := by
  rw [(good_serve venue requests).granted]; simp; grind

/-- Every ticket was asked for, and each request yields at most one. -/
theorem sold_sublist (board : Query (Sales σ β) (Batch γ)) (venue : List σ)
    (requests : List (σ × β)) :
    ((start board venue).serve requests).2.Sublist requests.reverse := by
  suffices ∀ (o : Office board) (sold : List (σ × β)),
      (requests.foldl (fun (p : Office board × List (σ × β)) r =>
        match p.1.reserve r.1 r.2 with
        | (o, true) => (o, r :: p.2)
        | (o, false) => (o, p.2)) (o, sold)).2.Sublist (requests.reverse ++ sold) by
    have := this (start board venue) []
    rwa [List.append_nil] at this
  induction requests with
  | nil => simp
  | cons r rs ih =>
    intro o sold
    simp only [List.foldl_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
    split
    · exact ih _ _
    · exact (ih _ _).trans ((List.sublist_cons_self _ _).append_left _)

/-- The board always shows what its query says about the tickets actually sold. -/
theorem board_correct (board : Query (Sales σ β) (Batch γ)) (venue : List σ)
    (requests : List (σ × β)) (c : γ) :
    let p := (start board venue).serve requests
    p.1.board.view.weight c = weight (board.spec (sales venue p.2)) c := by
  obtain ⟨x, -, hb, hx⟩ := (good_serve (board := board) venue requests).views
  exact (hb.2 c).trans (board.spec_congr hx c)

end Office

/-! The build fails if a result starts depending on `sorry` or a new axiom. -/

/-- info: 'Seats.Office.no_seat_sold_twice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Office.no_seat_sold_twice
/-- info: 'Seats.Office.one_owner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Office.one_owner
/-- info: 'Seats.Office.reserve_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Office.reserve_iff
/-- info: 'Seats.Office.sold_sublist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Office.sold_sublist
/-- info: 'Seats.Office.board_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Office.board_correct

/-! ## Running it -/

abbrev Seat := Nat × Nat   -- section, number

/-- Free seats per section. A section that is sold out has no row. -/
def perSection : Query (Sales Seat Nat) (Batch (Nat × Int)) :=
  unsold.count

end Seats

open Seats

def main : IO UInt32 := do
  let mut office := Office.start perSection [(1, 1), (1, 2), (2, 1)]
  for (seat, buyer) in ([((1, 1), 7), ((1, 1), 8), ((2, 1), 8), ((9, 9), 7)] : List (Seat × Nat)) do
    let (next, sold) := office.reserve seat buyer
    office := next
    IO.println s!"buyer {buyer} asks for {seat}: {if sold then "sold" else "refused"}, free per section {office.board.view.toList.map (·.1)}"
  -- A rush: a million requests for 150,000 seats, checked without using the engine.
  IO.setRandSeed 7
  let venue := (List.range 150000).map fun i => (i / 500, i % 500)
  let mut requests := []
  for i in [0:1000000] do
    let s ← IO.rand 0 149999
    requests := ((s / 500, s % 500), i) :: requests
  let mut first : Std.HashMap Seat Nat := ∅
  for (s, b) in requests do first := first.insertIfNew s b
  let opened := Office.start perSection venue
  let t0 ← IO.monoNanosNow
  let (closed, sold) := opened.serve requests
  let left := closed.board.view.fold (fun n r _ => n + r.2) 0
  let t1 ← IO.monoNanosNow
  let ok := sold.length == first.size && sold.all (fun (s, b) => first[s]? == some b)
    && left == 150000 - sold.length
  IO.println s!"{requests.length} requests: {sold.length} sold, {left} left, {(t1 - t0) / 1000000} ms"
  unless ok do IO.eprintln "the wrong seats were sold"; return 1
  return 0
