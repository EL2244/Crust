import CommitFirst.DenseVerifierTests
/-! Run-time tests of the checker's constants and of a shape's sizes. -/
set_option autoImplicit false
namespace CommitFirst.ByteVerifier
open TerminalVerifier (F)
def et : F := 2
def dl (i j : Nat) : F := if i = j then 1 else 0
def cOk : Bool := (32).all (fun i _ => fq 1 BS[i]! = BS[i]!) && (28).all (fun i _ => fq 1 CB[i]! = CB[i]! ∧ sk 1 CB[i + 1]! = CB[i]!) &&
  (128).all (fun i _ => (128).all fun j _ => trm (DU[i]! * EB[j]!) = dl i j) && (4).all (fun i _ => (4).all fun j _ => trf (UA[i]! * KA[j]!) = dl i j) &&
  (decide (CB[0]! = 1 ∧ KA = nov et 2 ∧ DU.size = 128) && deg4 et)
/-- X'_j as a polynomial over GF(2) -/
def Lv.xd (L : Lv) (j : Nat) : Nat := L.J.fold (fun i _ r => if L.GI[j]!.bit i then r ^^^ xN i else r) 0
def laN (J : Nat) : Nat → F := let t := (shifts (xN J) J 2 (tab J fun i => if i = 0 then 1 else 0) (8 * J)).map (·[J - 1]!)
  fun p => bitsum (8 * J) p (t[·]!)
def lvOk (m J : Nat) : Bool := let L := Lv.init m J; let la := laN J
  J.all fun i _ => J.all fun j _ => la (cm (L.xd i) (xN j)) = dl i j
def Sh.fit (s : Sh) : Bool := lvOk s.m s.J && lvOk s.m2 s.J2 && decide (1 ≤ s.J ∧ s.J ≤ 64 ∧ 1 ≤ s.J2 ∧ s.G2 ≤ 64 ∧ s.Kmid ≤ 8192 ∧ s.RD ≤ 1024 ∧
  1 ≤ s.mt ∧ s.mt * 2 ^ s.d ≤ 2 ^ 28 ∧ 1 ≤ s.mt2 ∧ s.mt2 * 2 ^ s.d2 ≤ 2 ^ 28 ∧ s.Cn ≤ 2 ^ s.CBn)
end CommitFirst.ByteVerifier
