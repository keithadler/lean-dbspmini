import DBSPminiFFI.Wire

/-! # Sessions: what the C library holds -/

namespace DBSPmini.FFI

/-- A compiled query together with its running state. -/
structure Session where
  tables : Tables
  schema : Schema
  query : Rel
  live : Live query

namespace Session

def start (ts : Tables) (s : Schema) (q : Rel) : Session := ⟨ts, s, q, .start q⟩

def apply (s : Session) (d : Input) : Session × Batch Row :=
  let ⟨ts, sch, q, l⟩ := s
  let (l, out) := l.push d
  (⟨ts, sch, q, l⟩, out)

/-- **The guarantee at the boundary.** After any decoded changes, the rows a
session holds are those of a full recomputation of its query. -/
theorem view_correct (ts : Tables) (sch : Schema) (q : Rel) (ds : List Input) (r : Row) :
    (ds.foldl (fun s d => (s.apply d).1) (start ts sch q)).live.view.weight r
      = Batch.weight (q.spec (ds.foldl Change.add Change.zero)) r := by
  have : ∀ (l : Live q), ds.foldl (fun s d => (s.apply d).1) (⟨ts, sch, q, l⟩ : Session)
      = ⟨ts, sch, q, ds.foldl (fun l d => (l.push d).1) l⟩ := by
    induction ds with
    | nil => intro l; rfl
    | cons d ds ih => intro l; exact ih _
  rw [start, this]
  exact Live.live_correct q ds r

/-- Compile a query. The result is an error message or a new session. -/
@[export dbspmini_lean_open]
def openText (text : String) : Except String Session :=
  match Sexp.parse text >>= program with
  | .error e => .error e
  | .ok (ts, s, p) => .ok (start ts s p.query)

/-- Read an encoded change and check all of it. Separate from applying it, so that a
change is known to be good before it is saved, and saved before it is applied. -/
@[export dbspmini_lean_decode]
def decodeBytes (s : Session) (b : ByteArray) : Except String Input := Wire.decode s.tables b

/-- Apply a change and encode what it changed in the result. This cannot fail. -/
@[export dbspmini_lean_apply]
def applyBytes (s : Session) (d : Input) : Session × ByteArray :=
  let (s, out) := s.apply d
  (s, out.foldl (fun b r => Wire.putRow b r.1 r.2) .empty)

@[export dbspmini_lean_view]
def viewBytes (s : Session) : ByteArray :=
  s.live.view.fold (fun b r w => Wire.putRow b r w) .empty

/-- Result columns, one `name type` per line. -/
@[export dbspmini_lean_columns]
def columnsText (s : Session) : String :=
  "\n".intercalate (s.schema.map fun (n, t) => s!"{n} {t.name}")

/-! ## Saving

What is saved is the changes, not the engine's state. To open a file again its first
change is applied, which is often a first load or a compacted file, and then the total
of all others as one change. -/

/-- The sum of the changes in a file: each row once, with its count. -/
abbrev Total := Trace (Nat × Row)

@[export dbspmini_lean_decode_saved]
def decodeSavedBytes (s : Session) (b : ByteArray) : Except String Input :=
  Wire.decodeSaved s.tables b

@[export dbspmini_lean_total]
def emptyTotal (_ : Unit) : Total := ∅

@[export dbspmini_lean_total_add]
def addBytes (s : Session) (t : Total) (b : ByteArray) : Except String Total :=
  (decodeSavedBytes s b).map t.addBatch

@[export dbspmini_lean_total_input]
def totalInput (t : Total) : Input := t.toBatch

/-- **Reopening is correct.** Applying the first saved change `d` and then the total of
the others `ds` leads to the same result as applying them one by one, and still does
after more changes `es`. -/
theorem reopen_correct (ts : Tables) (sch : Schema) (q : Rel) (d : Input) (ds es : List Input)
    (r : Row) :
    ((d :: totalInput (ds.foldl Trace.addBatch ∅) :: es).foldl (fun s d => (s.apply d).1)
        (start ts sch q)).live.view.weight r
      = ((d :: ds ++ es).foldl (fun s d => (s.apply d).1) (start ts sch q)).live.view.weight r := by
  have sum : ∀ (ds : List Input) (t : Total) (x y : Input),
      (∀ a, Batch.weight y a + t.weight a = Batch.weight x a) → ∀ a,
      Batch.weight y a + (ds.foldl Trace.addBatch t).weight a
        = Batch.weight (ds.foldl Change.add x) a := by
    intro ds
    induction ds with
    | nil => exact fun _ _ _ h => h
    | cons d ds ih => exact fun t x y h => ih _ _ _ fun a => by simp [← h, Change.add, Int.add_assoc]
  have more : ∀ (es : List Input) (x y : Input), (∀ a, Batch.weight x a = Batch.weight y a) →
      ∀ a, Batch.weight (es.foldl Change.add x) a = Batch.weight (es.foldl Change.add y) a := by
    intro es
    induction es with
    | nil => exact fun _ _ h => h
    | cons d es ih => exact fun x y h => ih _ _ fun a => by simp [h, Change.add]
  rw [view_correct, view_correct]
  refine q.spec_congr ?_ r
  rw [List.cons_append, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_append]
  refine more es _ _ fun a => ?_
  rw [← sum ds ∅ (Change.add Change.zero d) (Change.add Change.zero d) (fun a => by simp) a]
  simp [totalInput, Change.add, Int.add_assoc]

/-- A total as one encoded change, to replace the changes it is the sum of. It is
read back and compared first, since those changes are about to be deleted. -/
def snapshot (ts : Tables) (t : Total) : Except String ByteArray :=
  let b := Wire.encode ts t.toBatch
  match Wire.decode ts b with
  | .error e => .error s!"the compacted data cannot be read back: {e}"
  | .ok d =>
    if (t.addBatch (Batch.scale (-1) d)).isEmpty then .ok b
    else .error "the compacted data differs from the original"

@[export dbspmini_lean_total_bytes]
def totalBytes (s : Session) (t : Total) : Except String ByteArray := snapshot s.tables t

/-- **Compacting loses nothing.** Whatever `snapshot` returns reads back as a change
with exactly the counts of the total. -/
theorem snapshot_correct {ts : Tables} {t : Total} {b : ByteArray} (h : snapshot ts t = .ok b) :
    ∃ d, Wire.decode ts b = .ok d ∧ ∀ a, Batch.weight d a = t.weight a := by
  dsimp only [snapshot] at h
  split at h
  · cases h
  · rename_i d hd
    split at h
    · rename_i he
      cases h
      refine ⟨d, hd, fun a => ?_⟩
      have : (t.addBatch (Batch.scale (-1) d)).weight a = 0 := by
        simp [Trace.weight, Std.HashMap.getElem?_of_isEmpty he]
      rw [Trace.weight_addBatch, Batch.weight_scale] at this
      omega
    · cases h

/-- The tables a session reads. A file can be opened by any query over the same ones. -/
@[export dbspmini_lean_tables]
def tablesText (s : Session) : String :=
  " ".intercalate <| (s.tables.mergeSort fun a b => !(b.1 < a.1)).map fun (name, cs) =>
    s!"(table {name}{String.join (cs.map fun (c, t) => s!" ({c} {t.name})")})"

end Session
end DBSPmini.FFI
