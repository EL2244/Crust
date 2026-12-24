import Validator.Advice
/-! Calls of a header and of a keyed step; the test that the four circuits without the simulation trapdoor do not open it. -/
namespace ReadStatement
open CompiledCircuits
/-- the keyed hash of n words -/
def hdC (n : Nat) (m : Nat → TowerField.K) : List Call := let y := RecursiveGate.top (cf real) FrameRows.kA ((List.range n).map m); (y.1 :: y.2).map ofCu
/-- a step of the service chain (tag 1044) -/
def stepC (l : List LedgerRules.ChainCircuits.W4) : Call := ⟨0, .ofNat (40 + 2 ^ 32 * 27), ofW (l.getD 0 .z), ofW (l.getD 1 .z), ⟨(l.getD 2 .z).a, 0, 0, 0⟩⟩
def trapC (k : W) : Call := ⟨0, .ofNat (33 + 2 ^ 32 * 27), k, dk "pq shielded testtd", num 255⟩
def trapW (c : Cfg) : List U := Words.shake256 8 ([2, 116, 100] ++ (real ⟨0, .ofNat (64 + 2 ^ 32), IV, tag c 0 1032, c.chid⟩).1.bytes)
def okE (c : Cfg) (A : Adv) : Bool := let s := trapW c; let t := FrameRows.trap (dial c).nt (dial c).chid
  ([65, 16, 17, 18].all fun i => [308, 309, 310, 311].all fun j => ((A.d.f i).2.var j).isEmpty) && (toD (w4 s 0) = t 0 ∧ toD (w4 s 4) = t 4 ∧ (real (trapC 0)).1 ≠ w4 s 0)
end ReadStatement
