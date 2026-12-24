import LedgerRules.LimbTerms
import Std.Data.HashMap
/-! Files of 64-bit little-endian words: op lists and layouts. -/
namespace Tools
open CompiledCircuits TowerField
def put (b : ByteArray) (n : Nat) : ByteArray := let x := n.toUInt64
  (((((((b.push x.toUInt8).push (x >>> 8).toUInt8).push (x >>> 16).toUInt8).push (x >>> 24).toUInt8).push (x >>> 32).toUInt8).push (x >>> 40).toUInt8).push (x >>> 48).toUInt8).push (x >>> 56).toUInt8
def puts (b : ByteArray) (l : List Nat) : ByteArray := l.foldl put b
/-- the length, then the entries -/
def putL (b : ByteArray) (l : List Nat) : ByteArray := puts (put b l.length) l
abbrev Rd := ReaderT ByteArray (StateM Nat)
def word : Rd Nat := fun b => modifyGet fun i => let g := fun j : Nat => (b.get! (8 * i + j)).toUInt64 <<< (8 * j).toUInt64; ((g 0 ||| g 1 ||| g 2 ||| g 3 ||| g 4 ||| g 5 ||| g 6 ||| g 7).toNat, i + 1)
def many {α} (f : Rd α) : Rd (Array α) := do let n ← word; let mut a := Array.emptyWithCapacity n; for _ in [0:n] do a := a.push (← f)
                                             pure a
def form : Rd Kv := do pure (← many do pure (← word, BitVec.ofNat 64 (← word))).toList
/-- forms of the variables, blocks of the registers, fresh forms of the registers -/
def lay : Rd Lay := do
  let v := Std.HashMap.ofList (← many do pure (← word, ← form)).toList
  let b := Std.HashMap.ofList (← many do pure (← word, ← word)).toList
  let f := Std.HashMap.ofList (← many do pure ((← word, ← word), ← form)).toList
  pure ⟨(v.getD · []), (b.getD · 0), fun r j => f.getD (r, j) []⟩
/-- code and three parameters -/
def code : Opc → List Nat
  | .var i => [0, i, 0, 0] | .bit i => [1, i, 0, 0] | .cst c => [2, c.toNat, 0, 0] | .xor => [3, 0, 0, 0] | .sc c => [4, c.toNat, 0, 0] | .dot => [5, 0, 0, 0] | .gate => [6, 0, 0, 0] | .not => [7, 0, 0, 0]
  | .isz => [8, 0, 0, 0] | .tst j => [9, j, 0, 0] | .call n f h => [10, n, f, h.toNat] | .node f => [11, f, 0, 0] | .alu => [12, 0, 0, 0] | .ext n => [13, n, 0, 0] | .fdot => [14, 0, 0, 0] | .bits => [15, 0, 0, 0]
  | .dig i => [16, i, 0, 0] | .bit1 i => [17, i, 0, 0] | .tri f => [18, f, 0, 0] | .band => [19, 0, 0, 0]
def uncode (c a b d : Nat) : Opc := match c with
  | 0 => .var a | 1 => .bit a | 2 => .cst (.ofNat 64 a) | 3 => .xor | 4 => .sc (.ofNat 64 a) | 5 => .dot | 6 => .gate | 7 => .not | 8 => .isz | 9 => .tst a | 10 => .call a b (d = 1) | 11 => .node a
  | 12 => .alu | 14 => .fdot | 15 => .bits | 16 => .dig a | 17 => .bit1 a | 18 => .tri a | 19 => .band | _ => .ext a
/-- an op is its code, the parameters that the code has, and its arguments; code 20 is an output (index, register) -/
def arity (c : Nat) : Nat := if c = 10 then 3 else if c ∈ [0, 1, 2, 4, 9, 11, 13, 16, 17, 18] then 1 else 0
def putOp (b : ByteArray) : Op → ByteArray
  | .app o a => let c := code o; putL (puts b (c.take (1 + arity c.head!))) a
  | .out j r => puts b [20, j, r]
def op : Rd Op := do
  let c ← word; if c = 20 then return .out (← word) (← word)
  let mut p := #[]; for _ in [0:arity c] do p := p.push (← word)
  pure (.app (uncode c (p.getD 0 0) (p.getD 1 0) (p.getD 2 0)) (← many word).toList)
/-- ops, zeros, public registers, ports (register, column or name) -/
def putProg (b : ByteArray) (p : Prog) : ByteArray := putL (putL (putL (p.ops.foldl putOp (put b p.ops.size)) p.zs) p.pub) (p.port.flatMap fun x => [x.1, x.2])
def prog : Rd Prog := do
  let o ← many op; let z ← many word; let u ← many word; let q ← many word
  pure ⟨o, z.toList, u.toList, (List.range (q.size / 2)).map fun i => (q[2 * i]!, q[2 * i + 1]!)⟩
end Tools
