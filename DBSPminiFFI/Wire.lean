import DBSPminiFFI.Compile

/-! # Rows as bytes

All numbers are little-endian.

    value  = 0x00 int64 | 0x01 text | 0x02 byte (0 or 1) | 0x03 text (decimal digits)
    text   = uint32 length, then UTF-8
    change = run …, where a run is rows of one table that follow each other:
    run    = text (table name), uint32 columns, uint32 rows, (value (count), value …) …
    result = (value (count), uint32 columns, value …) …

Integers that do not fit in 64 bits travel as decimal text, so none is ever
rounded or wrapped. -/

namespace DBSPmini.FFI
namespace Wire

def putU32 (b : ByteArray) (n : Nat) : ByteArray :=
  let n := n.toUInt32
  (((b.push n.toUInt8).push (n >>> 8).toUInt8).push (n >>> 16).toUInt8).push (n >>> 24).toUInt8

def putU64 (b : ByteArray) (n : UInt64) : ByteArray :=
  let b := (((b.push n.toUInt8).push (n >>> 8).toUInt8).push (n >>> 16).toUInt8).push (n >>> 24).toUInt8
  (((b.push (n >>> 32).toUInt8).push (n >>> 40).toUInt8).push (n >>> 48).toUInt8).push (n >>> 56).toUInt8

def putText (b : ByteArray) (s : String) : ByteArray :=
  let u := s.toUTF8
  putU32 b u.size ++ u

def putValue (b : ByteArray) : Value → ByteArray
  | .int i =>
    let n := Int64.ofInt i
    if n.toInt = i then putU64 (b.push 0) n.toUInt64 else putText (b.push 3) (toString i)
  | .str s => putText (b.push 1) s
  | .bool v => (b.push 2).push (if v then 1 else 0)

def putRow (b : ByteArray) (r : Row) (w : Int) : ByteArray :=
  r.foldl putValue (putU32 (putValue b (.int w)) r.length)

/-- What was read, and the position after it. One flat constructor, so that reading
a value allocates little: this code runs once per cell. -/
inductive Read (α : Type)
  | ok (a : α) (next : Nat)
  | bad (why : String)

def short : String := "change data ends early"

def u32At (b : ByteArray) (i : Nat) (h : i + 4 ≤ b.size) : UInt32 :=
  b[i].toUInt32 ||| (b[i + 1].toUInt32 <<< 8) ||| (b[i + 2].toUInt32 <<< 16)
    ||| (b[i + 3].toUInt32 <<< 24)

def u32 (b : ByteArray) (i : Nat) : Read Nat :=
  if h : i + 4 ≤ b.size then .ok (u32At b i h).toNat (i + 4) else .bad short

def i64 (b : ByteArray) (i : Nat) : Read Value :=
  if h : i + 8 ≤ b.size then
    let lo := u32At b i (by omega)
    let hi := u32At b (i + 4) (by omega)
    .ok (.int (lo.toUInt64 ||| (hi.toUInt64 <<< 32)).toInt64.toInt) (i + 8)
  else .bad short

def text (b : ByteArray) (i : Nat) : Read String :=
  match u32 b i with
  | .bad e => .bad e
  | .ok n i =>
    if i + n > b.size then .bad short
    else match String.fromUTF8? (b.extract i (i + n)) with
      | some s => .ok s (i + n)
      | none => .bad "text is not valid UTF-8"

private def readValue (legacyBool : Bool) (b : ByteArray) (i : Nat) : Read Value :=
  if h : i < b.size then
    match b[i] with
    | 0 => i64 b (i + 1)
    | 1 => match text b (i + 1) with
      | .ok s i => .ok (.str s) i
      | .bad e => .bad e
    | 2 =>
      if h : i + 1 < b.size then
        let v := b[i + 1]
        if v > 1 && !legacyBool then .bad "a boolean must be 0 or 1"
        else .ok (.bool (v != 0)) (i + 2)
      else .bad short
    | 3 => match text b (i + 1) with
      | .ok s i => match s.toInt? with
        | some n => .ok (.int n) i
        | none => .bad s!"'{s}' is not an integer"
      | .bad e => .bad e
    | t => .bad s!"unknown value tag {t}"
  else .bad short

/-- The cells of one row, checked against the columns of its table. -/
private def readCells (legacyBool : Bool) (table : String) (b : ByteArray) : Schema → Nat → Row → Read Row
  | [], i, r => .ok r.reverse i
  | (c, t) :: s, i, r => match readValue legacyBool b i with
    | .bad e => .bad e
    | .ok v i =>
      if v.ty = t then readCells legacyBool table b s i (v :: r)
      else .bad s!"column '{c}' of table '{table}' is {t.name}, not {v.ty.name}"

/-- `n` rows of table number `j`, added in front of `acc`. -/
private def readRows (legacyBool : Bool) (table : String) (j : Nat) (s : Schema) (b : ByteArray) :
    Nat → Nat → Input → Read Input
  | 0, i, acc => .ok acc i
  | n + 1, i, acc => match readValue legacyBool b i with
    | .bad e => .bad e
    | .ok (.int w) i => match readCells legacyBool table b s i [] with
      | .bad e => .bad e
      | .ok r i => readRows legacyBool table j s b n i (((j, r), w) :: acc)
    | .ok _ _ => .bad "a row's count must be an integer"

/-- All runs. `fuel` bounds their number; the size of the data is always enough. -/
private def readRuns (legacyBool : Bool) (ts : Tables) (b : ByteArray) :
    Nat → Nat → Input → Except String Input
  | 0, _, acc => .ok acc
  | fuel + 1, i, acc =>
    if i ≥ b.size then .ok acc
    else match text b i with
      | .bad e => .error e
      | .ok name i => match ts.findIdx? (·.1 == name), ts.find? (·.1 == name) with
        | some j, some (_, s) => match u32 b i with
          | .bad e => .error e
          | .ok width i =>
            if width ≠ s.length then
              .error s!"table '{name}' has {s.length} columns, but a row has {width}"
            else match u32 b i with
              | .bad e => .error e
              | .ok n i => match readRows legacyBool name j s b n i acc with
                | .bad e => .error e
                | .ok acc i => readRuns legacyBool ts b fuel i acc
        | _, _ => .error s!"no table '{name}'"

-- Keep the public readers strict, including when called independently.
abbrev value := readValue false
abbrev cells := readCells false
abbrev rows := readRows false
abbrev runs := readRuns false

def decode (ts : Tables) (b : ByteArray) : Except String Input :=
  runs ts b (b.size + 1) 0 []

/-- Earlier raw clients could persist any nonzero byte as true. Preserve that
meaning only when replaying saved records. Compaction writes canonical bytes. -/
def decodeSaved (ts : Tables) (b : ByteArray) : Except String Input :=
  match decode ts b with
  | .ok d => .ok d
  | .error _ => readRuns true ts b (b.size + 1) 0 []

/-- A change accepted for writing always decodes identically on replay. -/
theorem decodeSaved_of_decode {ts : Tables} {b : ByteArray} {d : Input}
    (h : decode ts b = .ok d) : decodeSaved ts b = .ok d := by
  rw [decodeSaved, h]

/-- Rows of one table, in runs of at most a million. `fuel` bounds their number. -/
def putRuns (name : String) (width : Nat) : Nat → ByteArray → Input → ByteArray
  | 0, b, _ | _, b, [] => b
  | fuel + 1, b, rs =>
    let now := rs.take 1000000
    let b := putU32 (putU32 (putText b name) width) now.length
    let b := now.foldl (fun b r => r.1.2.foldl putValue (putValue b (.int r.2))) b
    putRuns name width fuel b (rs.drop 1000000)

/-- The inverse of `decode`, up to the order of rows. `Session.snapshot` checks
that whenever it matters. -/
def encode (ts : Tables) (x : Input) : ByteArray :=
  ts.zipIdx.foldl (fun b ((name, s), j) =>
    let rs := x.filter (·.1.1 = j)
    putRuns name s.length rs.length b rs) .empty

end Wire
end DBSPmini.FFI
