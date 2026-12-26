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

/-- Apply an encoded change. All of it is checked first, so on error the session
is returned exactly as it was. -/
@[export dbspmini_lean_push]
def pushBytes (s : Session) (b : ByteArray) : Session × Except String ByteArray :=
  match Wire.decode s.tables b with
  | .error e => (s, .error e)
  | .ok d =>
    let (s, out) := s.apply d
    (s, .ok (out.foldl (fun b r => Wire.putRow b r.1 r.2) .empty))

@[export dbspmini_lean_view]
def viewBytes (s : Session) : ByteArray :=
  s.live.view.fold (fun b r w => Wire.putRow b r w) .empty

/-- Result columns, one `name type` per line. -/
@[export dbspmini_lean_columns]
def columnsText (s : Session) : String :=
  "\n".intercalate (s.schema.map fun (n, t) => s!"{n} {t.name}")

end Session
end DBSPmini.FFI
