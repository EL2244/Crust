import Isa.Instr
/-! # Numbers, expressions and unresolved instructions, for both parsers -/
namespace Isa.Core

abbrev Str := List Char
abbrev P := Except String

def Str.str (s : Str) : String := String.ofList s
def Str.trim (s : Str) : Str := ((s.dropWhile Char.isWhitespace).reverse.dropWhile Char.isWhitespace).reverse
def Str.lower (s : Str) : Str := s.map Char.toLower
def isSymChar (c : Char) : Bool := c.isAlphanum || c == '_' || c == '.' || c == '$' || c == '@'

/-- Split at a separator that is outside parentheses, brackets and braces. -/
def Str.splitTop (s : Str) (sep : Char) : List Str := Id.run do
  let mut out : Array Str := #[]
  let mut cur : Array Char := #[]
  let mut depth := 0
  for c in s do
    if c == sep && depth == 0 then
      out := out.push cur.toList; cur := #[]
    else
      if c == '(' || c == '[' || c == '{' then depth := depth + 1
      if c == ')' || c == ']' || c == '}' then depth := depth - 1
      cur := cur.push c
  return (out.push cur.toList).toList

/-! ## Numbers and expressions -/

def digitVal (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - 48)
  else if 'a' ≤ c.toLower && c.toLower ≤ 'f' then some (c.toLower.toNat - 87) else none

def digits (base : Nat) (s : Str) : Option Nat :=
  if s.isEmpty then none else
  s.foldlM (fun a c => do
    let d ← digitVal c
    if d < base && a * base + d < 2 ^ 64 then some (a * base + d) else none) 0

/-- Decimal, hexadecimal (0x) or binary (0b); a leading 0 (octal) is refused. -/
def parseNat : Str → Option Nat
  | '0' :: 'x' :: r | '0' :: 'X' :: r => digits 16 r
  | '0' :: 'b' :: c :: r => digits 2 (c :: r)
  | ['0'] => some 0
  | '0' :: _ => none
  | s => digits 10 s

/-- A product of numbers, or a number shifted to the left. -/
def parseProduct (s : Str) : Option Int :=
  match s.splitTop '<' with
  | [a, [], b] => do some ((← parseNat a.trim) <<< (← parseNat b.trim) : Nat)
  | _ => (s.splitTop '*').foldlM (fun (a : Int) f => (parseNat f.trim).bind fun (n : Nat) => if a * n < 2 ^ 64 then some (a * n) else none) 1

/-- The signed terms of a sum. -/
def sumTerms (s : Str) : List (Bool × Str) := Id.run do
  let mut out : Array (Bool × Str) := #[]
  let mut cur : Array Char := #[]
  let mut neg := false
  for c in s do
    if c == '+' || c == '-' then
      if (Str.trim cur.toList).isEmpty then
        if c == '-' then neg := !neg
      else
        out := out.push (neg, Str.trim cur.toList); neg := c == '-'
      cur := #[]
    else cur := cur.push c
  return (out.push (neg, Str.trim cur.toList)).toList

/-- A sum of products of numbers and at most one symbol. -/
def parseSymExpr (s : Str) : P (Option String × Int) :=
  (sumTerms s).foldlM (init := (none, 0)) fun (sy, v) (neg, t) =>
    match parseProduct t with
    | some n =>
      let v := if neg then v - n else v + n
      if v.natAbs < 2 ^ 64 then pure (sy, v) else throw "number too large"
    | none =>
      if sy.isNone && !neg && !t.isEmpty && t.all isSymChar then pure (some t.str, v)
      else throw s!"expression not understood: {s.str}"

def parseInt (s : Str) : P Int := do
  match ← parseSymExpr s with
  | (none, v) => pure v
  | _ => throw s!"number expected: {s.str}"

/-! ## Instructions before their symbols are resolved -/

/-- An operand whose symbol is still a name. -/
structure RawOp where
  op : Operand
  name : Option String := none
  deriving Inhabited

structure RawInstr where
  mn : Mn
  ops : List RawOp
  mask : Nat := 0
  zero : Bool := false
  forPublic : Bool := false
  evex : Bool := false
  vex : Bool := false
  deriving Inhabited

/-- Replace the names of symbols: `look` gives the symbol and an offset from it. -/
def RawInstr.resolve (i : RawInstr) (look : String → P (Sym × Nat)) : P Instr := do
  let ops ← i.ops.mapM fun o =>
    match o.name, o.op with
    | none, x => pure x
    | some n, .mem m => do
      let (s, off) ← look n
      pure (Operand.mem { m with sym := some s, disp := m.disp + BitVec.ofNat 64 off })
    | some n, _ => do
      let (s, off) ← look n
      if off != 0 then throw s!"jump into data: {n}"
      pure (Operand.label s)
  pure { mn := i.mn, ops, mask := i.mask, zero := i.zero, forPublic := i.forPublic, evex := i.evex, vex := i.vex }

end Isa.Core
