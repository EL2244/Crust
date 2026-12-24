import Validator.FastPrimitives
import RecursiveGate.GateAnyCompression
import LedgerRules.PinNumbers
/-! Words, calls, kinds, items, and what is read off the files. -/
namespace ReadStatement
open LedgerRules.BackendDecider
def toD (x : W) : Leaf.Dg := LedgerRules.ChainCircuits.encW (toW x)
def ofD (x : Leaf.Dg) : W := ofW (LedgerRules.ChainCircuits.decW x)
def toCu (u : Call) : RecursiveVerifier.NodeText.Cu := (u.t.toBitVec, u.lf.toBitVec, toD u.k, toD u.p, toD u.q)
def ofCu (u : RecursiveVerifier.NodeText.Cu) : Call := ⟨⟨u.1⟩, ⟨u.2.1⟩, ofD u.2.2.1, ofD u.2.2.2.1, ofD u.2.2.2.2⟩
def cf (f : Cf) : CompiledCircuits.Cf := fun t lf k p q => let y := f (ofCu (t, lf, k, p, q)); (toD y.1, toD y.2)
/-- Shape words by id; the verifier serves these only. -/
def shapeE (i : Nat) : Array Nat := if i = 65 then #[12, 50, 1, 0, 0, 1, 12884902092, 3, 6, 14, 55, 21, 3, 12, 49, 19, 3, 12, 36, 18]
  else if i = 16 ∨ i = 17 then #[17, 106, 1, 0, 0, 1, 8589934992, 3, 7, 11, 252, 20, 4, 13, 64, 18, 5, 11, 44, 18]
  else if i = 18 then #[14, 106, 1, 0, 0, 1, 17179869824, 2, 7, 10, 128, 18, 5, 10, 55, 14]
  else #[13, 52, 1, 1, 8, 1, 4294967502, 3, 6, 14, 63, 21, 4, 13, 44, 18, 3, 13, 33, 18]
/-- Kinds: id i < 66 is a proof of circuit i, 66 + i its fold (i < 66), 192 + mask a service proof, 256 + mask a history proof. -/
def kd (n : Nat) : Fin 512 := .ofNat 512 n
/-- An item starts with 16 limbs: form (0 root, 1 kid, 2 fold, 3 history, 4 service), id, rank, digest (4), first variable, slot, root (4), 0, 0, 0. -/
def Item.head (form id rank : Nat) (d : W) (p j : Nat) (r : W) : List U := [form, id, rank].map .ofNat ++ d.l ++ [p, j].map .ofNat ++ r.l ++ [0, 0, 0]
/-- The calls read with their answers, as ctx ends: 22 limbs each. -/
def said (f : Cf) (l : List Call) : List U := l.flatMap fun u => u.t :: u.lf :: [u.k, u.p, u.q, (f u).1, (f u).2].flatMap W.l
open RecursiveGate CompiledCircuits.DerivationTables
def capR (i : Nat) : Nat := capE (shapeE i) - zbE (shapeE i)
@[reducible] def shpR : Shp := ⟨shapeE, capR, fun i => if i = 65 then 3 else if i = 5 ∨ i = 10 then 1 else if i < 5 ∨ i = 8 ∨ i = 9 then 0 else 2, 145, 175, 13, 3, 17, 5, 895, 16, 65, 116, 116, 32, 8, 128, 17, by decide⟩
/-- Header key, block file, circuit files by id. -/
structure Fl where (ka : W) (k : ByteArray) (b : Nat → ByteArray)
def dec (fl : List ByteArray) : Fl := let a := fl.toArray; let u := par (fun j => unimg (ids.getD j 0) (a.getD (203 + 2 * j) .empty)) (.range 16); let p := par (unplane (a.extract 1 201)) #[0, 1, 2]
  ⟨w4 (limbs (a.getD 0 .empty).toList) 1, u[0]!.2.2 ++ p[0]! ++ p[1]! ++ p[2]! ++ a.getD 201 .empty, fun i => if i ∈ ids then u[ids.idxOf i]!.2.1 else .empty⟩
def shM : Array Nat → RecursiveVerifier.Shp ⊕ RecursiveVerifier.Shw := memo ([shapeE 5, shapeE 65, shapeE 16, shapeE 18].map fun a => (a, shOf a)) shOf
@[csimp] theorem shOf_M : @shOf = @shM := (memo_eq ..).symm
def Fl.rg (F : Fl) (κ : W) : Rg := Rg.of (toW κ) F.k (reg (S := shpR) F.b) (kids (S := shpR)) shOf
/-- Word i of the file of constants; frame data (kt, t0, t1: the public constants of the simulation trapdoor, which acc does not read). -/
def lit (x : ByteArray) (i : Nat) : Leaf.Dg := LedgerRules.ChainCircuits.encW ⟨wu x (4 * i), wu x (4 * i + 1), wu x (4 * i + 2), wu x (4 * i + 3)⟩
def fxR (x : ByteArray) (F : Fl) (kt t0 t1 : Leaf.Dg) : GenericNodeText.Fx := ⟨shpR.rk, shpR.rk, fun i => (shapeE i)[6]! / 2 ^ 32, fun i => i ≠ 65 ∧ !CompiledCircuits.DerivationTables.wide i, toD F.ka, lit x 1, lit x 2, kt, t0, t1⟩
/-- The dials; the record of seals, with the sizes of the 128 KB build. -/
def dial (c : Cfg) : CompiledCircuits.Cfg := ⟨c.net, 4, c.lgE, 512, 511, 25, 65536, 32, 4095, 0, 1, 1, 0, 0, 0, 2, 0, 3, 0, 16384, 13, 8, 1, 16, 4, 3⟩
def gyR (κ : W) : LedgerRules.RecursiveRows.Rgy := ⟨toD κ, CompiledCircuits.FrameRows.kA, 175, 1, 127880, 107480, 65⟩
/-- The blocks of an outer table of circuit i; what follows them (zone blocks, mask row) is laid out with the codes of outer proofs. -/
def tabA (i : Nat) (v : Nat → U) : Nat → TowerField.K := fun c => if c < 256 * capR i then (v c).toBitVec else 0
end ReadStatement
