import DBSPmini

/-! # Values and rows exchanged with other languages -/

namespace DBSPmini.FFI

inductive Value
  | bool (b : Bool)
  | int (i : Int)
  | str (s : String)
deriving DecidableEq, Hashable, Repr, Inhabited

namespace Value

/-- Queries are type checked, so only values of the same type are ever compared.
The order between types exists to make the order total. -/
protected def compare : Value → Value → Ordering
  | bool a, bool b => Ord.compare a b
  | bool _, _ => .lt
  | int _, bool _ => .gt
  | int a, int b => Ord.compare a b
  | int _, str _ => .lt
  | str a, str b => Ord.compare a b
  | str _, _ => .gt

instance : Ord Value := ⟨Value.compare⟩

theorem swap (a b : Value) : compare a b = (compare b a).swap := by
  cases a <;> cases b
  case bool.bool a b => exact Std.OrientedOrd.eq_swap (a := a) (b := b)
  case int.int a b => exact Std.OrientedOrd.eq_swap (a := a) (b := b)
  case str.str a b => exact Std.OrientedOrd.eq_swap (a := a) (b := b)
  all_goals rfl

theorem trans (a b c : Value) (h : (compare a b).isLE) (h' : (compare b c).isLE) :
    (compare a c).isLE := by
  cases a <;> cases b <;> cases c
  case bool.bool.bool a b c => exact Std.TransOrd.isLE_trans (a := a) (b := b) (c := c) h h'
  case int.int.int a b c => exact Std.TransOrd.isLE_trans (a := a) (b := b) (c := c) h h'
  case str.str.str a b c => exact Std.TransOrd.isLE_trans (a := a) (b := b) (c := c) h h'
  all_goals first | rfl | exact Bool.noConfusion (h : false = true) | exact Bool.noConfusion (h' : false = true)

theorem eq_of_compare (a b : Value) (h : compare a b = .eq) : a = b := by
  cases a <;> cases b
  case bool.bool a b => exact congrArg _ (Std.LawfulEqOrd.eq_of_compare (a := a) (b := b) h)
  case int.int a b => exact congrArg _ (Std.LawfulEqOrd.eq_of_compare (a := a) (b := b) h)
  case str.str a b => exact congrArg _ (Std.LawfulEqOrd.eq_of_compare (a := a) (b := b) h)
  all_goals nomatch h

instance : Std.TransOrd Value where
  eq_swap := swap _ _
  isLE_trans := trans _ _ _

instance : Std.LawfulEqOrd Value where
  eq_of_compare := eq_of_compare _ _

end Value

abbrev Row := List Value

inductive Ty
  | bool | int | str
deriving DecidableEq, Repr, Inhabited

namespace Ty

def name : Ty → String
  | bool => "bool" | int => "int" | str => "str"

def ofName? : String → Option Ty
  | "bool" => some bool | "int" => some int | "str" => some str | _ => none

/-- The Lean type of a column. -/
@[reducible] def denote : Ty → Type
  | bool => Bool | int => Int | str => String

def wrap : (t : Ty) → t.denote → Value
  | bool, b => .bool b | int, i => .int i | str, s => .str s

/-- Read a value at a type. Rows are checked on entry, so the defaults are never used. -/
def read : (t : Ty) → Value → t.denote
  | bool, .bool b => b | int, .int i => i | str, .str s => s
  | bool, _ => false | int, _ => 0 | str, _ => ""

end Ty

def Value.ty : Value → Ty
  | bool _ => .bool | int _ => .int | str _ => .str

/-- Column names and types. -/
abbrev Schema := List (String × Ty)

def Schema.accepts (s : Schema) (r : Row) : Bool := s.map (·.2) == r.map (·.ty)

end DBSPmini.FFI
