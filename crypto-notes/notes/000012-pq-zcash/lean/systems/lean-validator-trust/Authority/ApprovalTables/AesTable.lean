import Validator.ValidatorParts.AesRounds
import Authority.ApprovalTables.ApprovalPlaces
import Std.Data.HashMap
/-! The approval's table is AES: a symbolic run, tested at load; the wires of a key pair. -/
namespace ByteValidator
structure Ops (α : Type) where
  xor : α → α → α
  (xt sub : α → α)
  cst : Byte → α
namespace Ops
variable {α : Type} (o : Ops α)
def nth (a : List α) (i : Nat) : α := a.getD i (o.cst 0)
def kcol (a : List α) (t : α) (w : Nat) : Nat → α
  | 0 => o.xor (o.nth a w) t
  | c + 1 => o.xor (o.nth a (4 * (c + 1) + w)) (kcol a t w c)
def keys (k : List α) : Nat → List α × List α
  | 0 => (k.take 16, k.drop 16)
  | r + 1 => let z := keys k r; (z.2, (List.range 16).map fun i => o.kcol z.1 (o.xor (o.sub (o.nth z.2 (12 + (i % 4 + 1 - r % 2) % 4)))
      (o.cst (Fin.ofNat 256 (if i % 4 = 0 ∧ r % 2 = 0 then 2 ^ (r / 2) else 0)))) (i % 4) (i / 4))
def ast (k : List α) (x : Str) : Nat → List α
  | 0 => (List.range 16).map fun i => o.xor (o.nth k i) (o.cst x[i]!)
  | r + 1 => let a := ast k x r; let s := (List.range 16).map fun i => o.sub (o.nth a ((i + 4 * (i % 4)) % 16))
    let g := fun i d => o.nth s (i / 4 * 4 + (i + d) % 4); let q := (o.keys k (r + 1)).1
    (List.range 16).map fun i => o.xor (o.nth q i) (if r = 13 then o.nth s i else o.xor (o.xt (o.xor (g i 0) (g i 1))) (o.xor (g i 1) (o.xor (g i 2) (g i 3))))
end Ops
abbrev Fm := List (Nat × Byte)
def addF : Nat → Fm → Fm → Fm
  | n + 1, x :: a, y :: b => if x.1 < y.1 then x :: addF n a (y :: b) else if y.1 < x.1 then y :: addF n (x :: a) b
    else if x.2 = y.2 then addF n a b else (x.1, x.2 ^^^ y.2) :: addF n a b
  | _, a, b => a ++ b
def Fm.toN (f : Fm) : List (Nat × Nat) := f.map fun t => (t.1, t.2.1)
def evB (f : List (Nat × Nat)) (v : Array Byte) : Byte := f.foldr (fun t s => gm (Fin.ofNat 256 t.2) v[t.1]! ^^^ s) 0
namespace ApTab
variable (T : ApTab)
/-- A box is the gate that ix names, if that gate reads this form. -/
def sym (ix : List (Nat × Nat) → Nat) : Ops (Option Fm) where
  xor a b := a.bind fun x => b.map fun y => addF (x.length + y.length) x y
  xt a := a.map (·.map fun t => (t.1, xt t.2))
  sub a := a.bind fun x => let u := ix x.toN; if u < 2112 ∧ T.forms[u]! = x.toN then some [(u, 1), (2176, 0x63)] else none
  cst c := some (if c = 0 then [] else [(2176, c)])
def key (o : Nat) : List (Option Fm) := (List.range 32).map fun i => some [(o + i, 1)]
/-- Group 4c is block c under k, groups 4c + 1 .. 4c + 3 the blocks under z, less the last byte. -/
def groups (ix : List (Nat × Nat) → Nat) : Bool := (List.range 28).all fun i =>
  let s := if i % 4 = 0 then (T.sym ix).ast (key 2144) (blk (i / 4)) 14 else (T.sym ix).ast (key 2112) (blk (i % 4 - 1)) 14
  T.cl[i]! == i / 4 && T.mu[i]! == (if i % 4 = 0 then NOL else i % 4 - 1 + i / 4) && (List.range 16).all fun p =>
    some T.forms[2112 + 16 * i + p]! == if i % 4 = 3 ∧ p = 15 then some [] else ((T.sym ix).nth s p).map Fm.toN
def known : Nat → Array Bool
  | 0 => tab 2177 (2112 ≤ ·)
  | n + 1 => let k := known n; tab 2177 fun u => 2112 ≤ u || T.forms[u]!.all fun t => k[t.1]!
def test (hm : Str) : Bool := let h := (List.range 2112).foldl (fun (h : Std.HashMap _ Nat) u => h.insert T.forms[u]! u) ∅
  (T.n == 2112 && T.nw == 2176 && T.cl.size == 28 && T.hm.take 144 == hm.take 144) && T.forms.all (·.all fun t => t.1 ≤ 2176 && t.2 < 256) &&
  T.groups (h.getD · 0) && (T.known 16).all id
def run (v : Array Byte) : Nat → Array Byte
  | 0 => v
  | n + 1 => let v := run v n; tab 2177 fun u => if u < 2112 then sbox (evB T.forms[u]! v) ^^^ 0x63 else v[u]!
/-- Gates, z, k, the constant 1. -/
def wires (z k : Str) : Array Byte := T.run (tab 2177 fun u => if u < 2144 then z[u - 2112]! else if u < 2176 then k[u - 2144]! else 1) 16
end ApTab
end ByteValidator
