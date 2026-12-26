import DBSPminiFFI.Value
import DBSPminiFFI.Syntax

/-! # From query text to proved queries

Two stages. `check` resolves names and types and either reports an error or
returns a `Plan`. `Plan.query` turns every plan into a `Query`, and a `Query`
cannot exist without its correctness proof. So whatever text comes in, the
incremental code agrees with its own from-scratch definition. What this file
settles is which definition each word stands for: it is the meaning of the text. -/

namespace DBSPmini.FFI

abbrev Tables := List (String × Schema)

/-- All input arrives as one batch of rows labelled with their table's position. -/
abbrev Input := Batch (Nat × Row)
abbrev Rel := Query Input (Batch Row)

/-- An expression over the columns of a row, with its type. -/
structure Expr where
  ty : Ty
  eval : Row → ty.denote

def Expr.value (e : Expr) (r : Row) : Value := e.ty.wrap (e.eval r)

def column (s : Schema) (c : String) : Except String (Nat × Ty) :=
  match s.findIdx? (·.1 == c) with
  | some i => match s[i]? with
    | some (_, t) => .ok (i, t)
    | none => .error s!"no column '{c}'"
  | none => .error s!"no column '{c}'; there are: {", ".intercalate (s.map (·.1))}"

def cell (i : Nat) (r : Row) : Value := r[i]?.getD default

def mismatch (op : String) (a b : Ty) : String :=
  s!"'{op}' cannot be applied to {a.name} and {b.name}"

def comparison (op : String) : Option (Ordering → Bool) := match op with
  | "=" => some (· == .eq) | "!=" => some (· != .eq)
  | "<" => some (· == .lt) | "<=" => some (· != .gt)
  | ">" => some (· == .gt) | ">=" => some (· != .lt)
  | _ => none

def binary (op : String) (a b : Expr) : Except String Expr :=
  match comparison op with
  | some f =>
    if a.ty = b.ty then .ok ⟨.bool, fun r => f (compare (a.value r) (b.value r))⟩
    else .error (mismatch op a.ty b.ty)
  | none => match a, b with
    | ⟨.int, x⟩, ⟨.int, y⟩ => match op with
      | "+" => .ok ⟨.int, fun r => x r + y r⟩
      | "-" => .ok ⟨.int, fun r => x r - y r⟩
      | "*" => .ok ⟨.int, fun r => x r * y r⟩
      | "and" | "or" => .error (mismatch op .int .int)
      | _ => .error s!"unknown operation '{op}'"
    | ⟨.bool, x⟩, ⟨.bool, y⟩ => match op with
      | "and" => .ok ⟨.bool, fun r => x r && y r⟩
      | "or" => .ok ⟨.bool, fun r => x r || y r⟩
      | "+" | "-" | "*" => .error (mismatch op .bool .bool)
      | _ => .error s!"unknown operation '{op}'"
    | a, b => if op ∈ ["+", "-", "*", "and", "or"] then .error (mismatch op a.ty b.ty)
      else .error s!"unknown operation '{op}'"

def expr (s : Schema) : Sexp → Except String Expr
  | .num i => .ok ⟨.int, fun _ => i⟩
  | .text t => .ok ⟨.str, fun _ => t⟩
  | .word "true" => .ok ⟨.bool, fun _ => true⟩
  | .word "false" => .ok ⟨.bool, fun _ => false⟩
  | .word c => do
    let (i, t) ← column s c
    return ⟨t, fun r => t.read (cell i r)⟩
  | .list [.word "not", a] => do
    match ← expr s a with
    | ⟨.bool, x⟩ => return ⟨.bool, fun r => !x r⟩
    | e => throw s!"'not' cannot be applied to {e.ty.name}"
  | .list [.word op, a, b] => do binary op (← expr s a) (← expr s b)
  | e => .error s!"not an expression: {e.head}"

def intExpr (s : Schema) (what : String) (e : Sexp) : Except String (Row → Int) := do
  match ← expr s e with
  | ⟨.int, f⟩ => return f
  | e => throw s!"'{what}' needs an int, not {e.ty.name}"

def newName (e : Sexp) : Except String String := match e with
  | .word n => if Sexp.isName n then .ok n else .error s!"'{n}' is not a valid name"
  | e => .error s!"expected a name, found {e.head}"

/-- Refuse repeated column names, which would make later references ambiguous. -/
def distinctNames (s : Schema) : Except String Schema :=
  match s.find? fun c => 1 < (s.filter (·.1 == c.1)).length with
  | some c => .error s!"column '{c.1}' appears twice; rename one with select"
  | none => .ok s

def columns (s : Schema) (cs : List Sexp) : Except String (List (Nat × String × Ty)) :=
  cs.mapM fun c => do
    let n ← newName c
    let (i, t) ← column s n
    return (i, n, t)

/-- The cells at the given positions. -/
def pick (is : List Nat) (r : Row) : Row := is.map (cell · r)

def sameTypes (op : String) (a b : Schema) : Except String Unit :=
  if a.map (·.2) = b.map (·.2) then .ok ()
  else .error s!"'{op}' needs both sides to have the same column types"

def pair (r : Row) : Value × Value := (cell 0 r, cell 1 r)

/-- A checked query: column names are resolved to positions, expressions to functions. -/
inductive Plan
  | table (i : Nat)
  | filter (p : Row → Bool) (q : Plan)
  | select (f : Row → Row) (q : Plan)
  | union (a b : Plan)
  | minus (a b : Plan)
  | distinct (q : Plan)
  /-- Rows agreeing on the key columns; the cells of `b` at `rest` are appended to `a`'s row. -/
  | join (left right rest : List Nat) (a b : Plan)
  | count (keys : List Nat) (q : Plan)
  | sum (keys : List Nat) (f : Row → Int) (q : Plan)
  | min (keys : List Nat) (f : Row → Value) (q : Plan)
  | max (keys : List Nat) (f : Row → Value) (q : Plan)
  | reach (starts edges : Plan)
  | closure (edges : Plan)

/-- Every plan is a query with a proof. -/
def Plan.query : Plan → Rel
  | table i => Op.labelled i
  | filter p q => q.query.filter p
  | select f q => q.query.map f
  | union a b => a.query.union b.query
  | minus a b => a.query.minus b.query
  | distinct q => q.query.distinct
  | join left right rest a b =>
    (a.query.both b.query).comp (Op.joinOn (pick left) (pick right) (pick rest) (· ++ ·))
  | count ks q => (q.query.comp (Op.countOn (pick ks))).map fun (k, c) => k ++ [.int c]
  | sum ks f q => (q.query.comp (Op.sumOn (pick ks) f)).map fun (k, c) => k ++ [.int c]
  | min ks f q => (q.query.map fun r => (pick ks r, f r)).min.map fun (k, v) => k ++ [v]
  | max ks f q => (q.query.map fun r => (pick ks r, f r)).max.map fun (k, v) => k ++ [v]
  | reach a b => ((a.query.map pair).reach (b.query.map pair)).map fun (t, n) => [t, n]
  | closure a => (a.query.map pair).closure.map fun (x, y) => [x, y]

/-- Check a query over the declared tables. -/
def check (ts : Tables) : Sexp → Except String (Schema × Plan)
  | .list [.word "table", .word n] =>
    match ts.findIdx? (·.1 == n), ts.find? (·.1 == n) with
    | some i, some (_, s) =>
      .ok (s, .table i)
    | _, _ => .error s!"no table '{n}'"
  | .list [.word "filter", q, e] => do
    let (s, q) ← check ts q
    match ← expr s e with
    | ⟨.bool, p⟩ => return (s, .filter p q)
    | e => throw s!"'filter' needs a bool, not {e.ty.name}"
  | .list (.word "select" :: q :: cols) => do
    let (s, q) ← check ts q
    if cols.isEmpty then throw "'select' needs at least one column"
    let es ← cols.mapM fun
      | .list [n, e] => do return (← newName n, ← expr s e)
      | e => throw s!"expected (name expression), found {e.head}"
    return (← distinctNames (es.map fun (n, e) => (n, e.ty)), .select (fun r => es.map (·.2.value r)) q)
  | .list [.word "union", a, b] => do
    let (s, a) ← check ts a
    let (t, b) ← check ts b
    sameTypes "union" s t
    return (s, .union a b)
  | .list [.word "minus", a, b] => do
    let (s, a) ← check ts a
    let (t, b) ← check ts b
    sameTypes "minus" s t
    return (s, .minus a b)
  | .list [.word "distinct", q] => do
    let (s, q) ← check ts q
    return (s, .distinct q)
  | .list (.word "join" :: a :: b :: on) => do
    let (s, a) ← check ts a
    let (t, b) ← check ts b
    if on.isEmpty then throw "'join' needs at least one pair of columns"
    let on ← on.mapM fun
      | .list [l, r] => do
        let (i, x) ← column s (← newName l)
        let (j, y) ← column t (← newName r)
        if x ≠ y then throw s!"cannot join {x.name} column {l.head} to {y.name} column {r.head}"
        return (i, j)
      | e => throw s!"expected (left right), found {e.head}"
    let left := on.map (·.1)
    let right := on.map (·.2)
    -- The right side's key columns repeat the left's, so they are dropped.
    let rest := (List.range t.length).filter (· ∉ right)
    let out ← distinctNames (s ++ rest.filterMap (t[·]?))
    return (out, .join left right rest a b)
  | .list [.word "count", q, .list ks, n] => do
    let (s, q) ← check ts q
    let ks ← columns s ks
    let out ← distinctNames (ks.map (·.2) ++ [(← newName n, .int)])
    return (out, .count (ks.map (·.1)) q)
  | .list [.word "sum", q, .list ks, e, n] => do
    let (s, q) ← check ts q
    let ks ← columns s ks
    let f ← intExpr s "sum" e
    let out ← distinctNames (ks.map (·.2) ++ [(← newName n, .int)])
    return (out, .sum (ks.map (·.1)) f q)
  | .list [.word "min", q, .list ks, e, n] => do
    let (s, q) ← check ts q
    let ks ← columns s ks
    let e ← expr s e
    let out ← distinctNames (ks.map (·.2) ++ [(← newName n, e.ty)])
    return (out, .min (ks.map (·.1)) e.value q)
  | .list [.word "max", q, .list ks, e, n] => do
    let (s, q) ← check ts q
    let ks ← columns s ks
    let e ← expr s e
    let out ← distinctNames (ks.map (·.2) ++ [(← newName n, e.ty)])
    return (out, .max (ks.map (·.1)) e.value q)
  | .list [.word "reach", a, b] => do
    let (s, a) ← check ts a
    let (t, b) ← check ts b
    match s.map (·.2), t.map (·.2) with
    | [_, x], [y, z] =>
      unless x = y ∧ y = z do throw "'reach' needs edges between nodes of the starts' type"
      return (s, .reach a b)
    | _, _ => throw "'reach' needs starts with columns (tag, node) and edges with columns (from, to)"
  | .list [.word "closure", a] => do
    let (s, a) ← check ts a
    match s.map (·.2) with
    | [x, y] =>
      unless x = y do throw "'closure' needs both ends of an edge to have the same type"
      return (s, .closure a)
    | _ => throw "'closure' needs edges with columns (from, to)"
  | e => .error s!"not a query: {e.head}"

def table : Sexp → Except String (String × Schema)
  | .list (.word "table" :: n :: cols) => do
    let n ← newName n
    if cols.isEmpty then throw s!"table '{n}' has no columns"
    let cs ← cols.mapM fun
      | .list [c, .word t] => do
        match Ty.ofName? t with
        | some t => return (← newName c, t)
        | none => throw s!"unknown type '{t}'; use int, str or bool"
      | e => throw s!"expected (column type), found {e.head}"
    return (n, ← distinctNames cs)
  | e => .error s!"expected a table declaration, found {e.head}"

/-- `(query (tables (table orders (customer int) …) …) body)` -/
def program : Sexp → Except String (Tables × Schema × Plan)
  | .list [.word "query", .list (.word "tables" :: ts), body] => do
    let ts ← ts.mapM table
    if let some t := ts.find? fun t => 1 < (ts.filter (·.1 == t.1)).length then
      throw s!"table '{t.1}' is declared twice"
    let (s, q) ← check ts body
    return (ts, s, q)
  | _ => .error "expected (query (tables …) …)"

end DBSPmini.FFI
