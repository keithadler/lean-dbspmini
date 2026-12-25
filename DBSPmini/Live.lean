import DBSPmini.Join
import DBSPmini.Reduce

/-! # Live views

`Live q` is a running query with its current answer. `push` applies a change.
`live_correct` is the main theorem of the library: after any sequence of
changes, the answer held in memory is the answer computed from scratch. -/

namespace DBSPmini
open Batch

variable {α β : Type} [Change α] [DecidableEq β] [Hashable β]

/-- A running query and its up-to-date answer. -/
structure Live (q : Query α (Batch β)) where
  state : q.State
  view : Trace β

namespace Live
variable {q : Query α (Batch β)}

def start (q : Query α (Batch β)) : Live q := ⟨q.init, ∅⟩

/-- Apply a change. Returns the new view and the net change to the answer. -/
def push (l : Live q) (d : α) : Live q × Batch β :=
  let ⟨s, v⟩ := l
  let (s, o) := q.step s d
  let o := o.consolidate
  (⟨s, v.addBatch o⟩, o)

/-- Apply a sequence of changes. -/
def run (q : Query α (Batch β)) (ds : List α) : Live q :=
  ds.foldl (fun l d => (l.push d).1) (start q)

/-- `l` is the correct running state for total input `x`. -/
def Represents (l : Live q) (x : α) : Prop :=
  q.Inv l.state x ∧ ∀ b, l.view.weight b = weight (q.spec x) b

theorem represents_start : Represents (start q) Change.zero :=
  ⟨q.inv_init, fun b => by rw [q.spec_zero b]; simp [start, Change.zero]⟩

theorem represents_push {l : Live q} {x : α} (h : Represents l x) (d : α) :
    Represents (l.push d).1 (Change.add x d) :=
  ⟨q.inv_step d h.1, fun b => by
    rw [← q.correct d h.1 b]; simp [push, h.2, Change.add]⟩

/-- The change returned by `push` is exactly the change in the full answer. -/
theorem push_change {l : Live q} {x : α} (h : Represents l x) (d : α) (b : β) :
    weight (l.push d).2 b = weight (q.spec (Change.add x d)) b - weight (q.spec x) b := by
  rw [← q.correct d h.1 b]
  show weight (q.step l.state d).2.consolidate b
    = weight (q.spec x ++ (q.step l.state d).2) b - _
  rw [weight_consolidate, weight_append]; omega

/-- **Main theorem.** After any sequence of changes, the live view equals a full
recomputation over all the input received. -/
theorem live_correct (q : Query α (Batch β)) (ds : List α) (b : β) :
    (run q ds).view.weight b = weight (q.spec (ds.foldl Change.add Change.zero)) b := by
  suffices ∀ (l : Live q) x, Represents l x →
      Represents (ds.foldl (fun l d => (l.push d).1) l) (ds.foldl Change.add x) from
    (this _ _ represents_start).2 b
  induction ds with
  | nil => exact fun _ _ h => h
  | cons d ds ih => exact fun _ _ h => ih _ _ (represents_push h d)

end Live
end DBSPmini
