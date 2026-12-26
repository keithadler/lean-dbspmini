/-! # Query text

Queries arrive as nested lists: `(filter (table orders) (> amount 10))`. -/

namespace DBSPmini.FFI

inductive Sexp
  | word (s : String)
  | num (i : Int)
  | text (s : String)
  | list (l : List Sexp)
deriving Repr, Inhabited

namespace Sexp

inductive Token
  | opening | closing | leaf (s : Sexp)

def isLetter (c : Char) : Bool := c.isAlpha || c == '_'

/-- A name for a table or column. -/
def isName (s : String) : Bool :=
  match s.toList with
  | c :: cs => isLetter c && cs.all (fun c => isLetter c || c.isDigit) && s != "true" && s != "false"
  | [] => false

def leafOf (s : String) : Sexp := match s.toInt? with
  | some i => num i
  | none => word s

/-- Contents of a quoted string, up to its closing quote. -/
def quoted : List Char → List Char → Except String (String × List Char)
  | [], _ => .error "unfinished string"
  | '"' :: cs, acc => .ok (String.ofList acc.reverse, cs)
  | '\\' :: c :: cs, acc => quoted cs (c :: acc)
  | c :: cs, acc => quoted cs (c :: acc)

/-- `fuel` bounds the number of tokens; the length of the input is always enough. -/
def tokens : Nat → List Char → Array Token → Except String (Array Token)
  | 0, _, acc | _, [], acc => .ok acc
  | fuel + 1, c :: cs, acc =>
    if c.isWhitespace then tokens fuel cs acc
    else if c == '(' then tokens fuel cs (acc.push .opening)
    else if c == ')' then tokens fuel cs (acc.push .closing)
    else if c == '"' then do
      let (s, rest) ← quoted cs []
      tokens fuel rest (acc.push (.leaf (text s)))
    else
      let stop := fun c : Char => !(c.isWhitespace || c == '(' || c == ')' || c == '"')
      let (w, rest) := (c :: cs).span stop
      tokens fuel rest (acc.push (.leaf (leafOf (String.ofList w))))

/-- Nesting allowed in a query, so that hostile input cannot exhaust the stack. -/
def maxDepth : Nat := 200

/-- `open_` holds the lists still being read, innermost first. -/
def build : List Token → List (List Sexp) → Except String Sexp
  | [], _ => .error "missing ')'"
  | .opening :: ts, open_ =>
    if open_.length ≥ maxDepth then .error s!"query is nested more than {maxDepth} levels deep"
    else build ts ([] :: open_)
  | .leaf s :: ts, top :: open_ => build ts ((s :: top) :: open_)
  | .leaf _ :: _, [] => .error "a query must start with '('"
  | .closing :: _, [] => .error "unexpected ')'"
  | .closing :: ts, top :: up :: open_ => build ts ((list top.reverse :: up) :: open_)
  | .closing :: ts, [top] =>
    if ts.isEmpty then .ok (list top.reverse) else .error "unexpected text after the query"

def parse (s : String) : Except String Sexp := do
  let cs := s.toList
  build (← tokens (cs.length + 1) cs #[]).toList []

def head : Sexp → String
  | word s => s
  | num i => toString i
  | text s => s!"\"{s}\""
  | list (x :: _) => s!"({match x with | word s => s | _ => ""} …)"
  | list [] => "()"

end Sexp
end DBSPmini.FFI
