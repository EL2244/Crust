import Standards.Basic

/-!
The line format of test vectors: `op a₁ … aₙ => r₁ … rₘ`. A value is a decimal integer, `x` followed by
bytes in hexadecimal, `b` followed by bits, or `fail`, the result of an operation that refuses its input.
-/
namespace Run
open Standards

inductive Value
  | int (i : Int) | bytes (x : Bytes) | bits (x : Bits) | fail
  deriving BEq

/-- An operation gives `none` on arguments of the wrong form, and such a line counts as failed. -/
abbrev Op := String × (List Value → Option (List Value))

def hexDigit (c : Char) : Option Nat :=
  let i := "0123456789abcdef".toList.idxOf c.toLower
  if i < 16 then some i else none

def hexBytes : List Char → Array Byte → Option Bytes
  | [], a => some a.toList
  | [_], _ => none
  | c :: d :: r, a => do hexBytes r (a.push (.ofNat 8 (16 * (← hexDigit c) + (← hexDigit d))))

def Value.parse (s : String) : Option Value :=
  match s.toList with
  | 'x' :: r => .bytes <$> hexBytes r #[]
  | 'b' :: r => .bits <$> r.mapM fun c => if c = '0' then some false else if c = '1' then some true else none
  | _ => if s = "fail" then some .fail else .int <$> s.toInt?

def Value.show : Value → String
  | .int i => toString i
  | .bytes x => "x" ++ String.join (x.map (·.toHex))
  | .bits x => "b" ++ String.join (x.map fun b => if b then "1" else "0")
  | .fail => "fail"

/-- A list as a vector of length `n`, if that is its length. -/
def vector? {α : Type} (n : Nat) (x : List α) : Option (Vector α n) :=
  if h : x.length = n then some ⟨x.toArray, by simpa⟩ else none

end Run
