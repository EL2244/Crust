import CommitFirst.OneTreeProtocol
import CommitFirst.ThreeTreeCompleteness
import OneTreeRow
/-! One tree: completeness, and the one-tree row oOneTree. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Polynomial Finset Module
namespace CommitFirst
open SampledLists PinProtocolCounts PinRoundKnowledge Pt Fold SampledLists.BuiltInstances
variable {F0 F K U R J Ω ι C X S0 : Type} [Field F0] [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F0 K] [Algebra F K]
  [Fintype U] [DecidableEq U] [Fintype R] [Fintype J] [DecidableEq J] [Fintype Ω] [Fintype ι] [DecidableEq ι] [Fintype C] {b n l lh : ℕ}
theorem T1.complete {P : T1 F0 F K U R J Ω ι C X S0 b n l lh} {ε σ t} (O : P.OK ε σ t)
    (k1 : b * ((P.L1.db + 1) * n - 1 + 1) ≤ P.κ + 1) (k2 : 2 * ((P.L1.db + 1) * n - 1) ≤ P.L1.dh) (st : X) (om)
    (front : Wins (fun s => P.ck s → P.val s = P.L1.tv (P.W s) om) (P.front st)) :
    Wins id (P.tree ε fun x g a _ => g → x = st ∧ a) := by
  have g2 : ∀ {a : K}, Gen F a (finrank F K) → Gen F a 2 := fun h p a d => h p a (d.trans_le O.h2)
  have d1 : ∀ i, (P.L1.row om i).natDegree ≤ P.κ := fun i => Nat.le_of_succ_le_succ ((P.L1.row_deg om i).trans k1)
  let tb : Tb F ι R := (fun i r => (P.L1.row om r).eval (P.p1.x i), fun _ => True)
  refine .round (st, tb) fun ω => ?_
  split_ifs with ok
  swap; · exact .ret False.elim
  let y := fun j => ∑ i, P.P1.φ ω j i * aeval (P.P1.ξ ω j) (P.L1.row om i)
  refine .round y fun _ => front.bind fun s hs => (P.L1.rd_win O.e1 (P.W s) om _).bind fun f hf =>
    .round (P.L1.hh (fun p => P.L1.B.wt f.1 (P.W s p)) om) fun ζ => ?_
  split_ifs with z
  swap; · exact .ret False.elim
  let y' := ∑ i, P.L1.psi (fun p => P.L1.B.wt f.1 (P.W s p)) ζ i * aeval (th P.L1.T ζ) (P.L1.row om i)
  refine .round y' fun c => ?_
  obtain ⟨z, z1, z2⟩ := P.L1.zpoly (P.P1.φ ω) P.u0 (fun j => g2 (O.hξ ω ok j)) d1 _ (c 0) (g2 (O.hZ ζ z))
  let t : T3.C1 F K R J Ω ι b n := ⟨tb, ω, fun p => P.L1.B.wt f.1 (P.W s p), P.L1.hh (fun p => P.L1.B.wt f.1 (P.W s p)) om, ζ, c 0⟩
  refine .round z fun q => .round (fun s => P.Tv t y y' (P.p1.ix (q s)) (tb.1 (P.p1.ix (q s)))) fun gm => ?_
  have := (T1.helper t (fun s => P.p1.ix (q s)) gm O.e6 O.hr O.hφ).compl
  rw [sum_congr rfl fun s _ => by rw [eq_sub_of_add_eq (T1.Tv_split t y y' _ _).symm]] at this
  exact this.bind fun e he => .ret fun g => ⟨rfl, hf (hs g.1) ▸ P.L1.hh_ck k2 _ om, P.L1.hh_top _ om ζ, z1, fun s => ⟨trivial, z2 _⟩, he g.2.2⟩
open TowerField CompiledCircuits Circ LayoutChecks in
/-- cells that meet RelF are accepted off refused coins -/
theorem fc1_complete [Algebra (ZMod 2) F] [Algebra (ZMod 2) K] [IsScalarTower (ZMod 2) F K] {l : List ℕ} {d : ByteArray}
    (V : Env1 F K (shL l (parseF d))) (a : Ax K (parseF d).d.NI (shL l (parseF d)).CBn) (H : (shL l (parseF d)).Cert1) {r0}
    (w : wfF (parseF d) (cnOf l) r0 = true) (g : gwF d (parseF d).d = true) (x) (om : Pl (Fin (parseF d).d.RD) (2 ^ l[8]!) l[0]! → K)
    (r : RelF d (parseF d) (cnOf l) (vOf (cnOf l) (lk0 (parseF d)) (celOf fun p u => V.L1.B.e.repr (om p) u)) x) :
    Wins id ((V.t1 (fun x => (a.fr d (cnOf l) (lk0 (parseF d)) x).run) (·.ok) (·.v) (Ws a.nC)).tree (shL l (parseF d)).epsOne
      fun x' g ac _ => g → x' = x ∧ ac) := by
  have e : cnOf l = 2 * (2 ^ l[8]! * l[0]!) := Nat.mul_assoc ..
  have j : 1 ≤ l[0]! := H.1.1
  refine T1.complete (V.ok H _ _ _ _) ?_ ?_ x om ?_
  · show 2 ^ l[8]! * ((V.L1.db + 1) * l[0]! - 1 + 1) ≤ 4 * 2 ^ l[8]! * l[0]! + 1
    rw [V.h1.2.1, Nat.sub_add_cancel (by omega)]; exact (by ring_nf; omega)
  · show 2 * ((V.L1.db + 1) * l[0]! - 1) ≤ V.L1.dh
    rw [V.h1.2.1, V.h1.2.2]; show _ ≤ 8 * l[0]! - 1; omega
  · rw [e] at w r ⊢
    exact (front_sym a (e ▸ le_clog _) w g (lk0_ok w) x _).2 r
/-- the one-tree row -/
def oOneTree : ByteVerifier.Sh := ⟨17,12,204,5,19,364,4869,15,65,5,7,0,0,0,0,0,0,0,0,0,0,1,1,0,0,3,11,328⟩
theorem oOneTree_cert : oOneTree.Cert1 := ⟨by decide +kernel, SampledLists.OneTreeRows.row⟩
theorem oOneTree_sh (B : LayoutChecks.DB) (h : B.d.NI = 11 ∧ B.d.RD = 328) :
    (shL [17,12,6533,19,364,4869,15,65,5,7,1,0,0,0,4,0,0,0,0,0,0,0,0,0,0,4,1,1,0,0,3] B).Cert1 := by
  unfold shL; rw [h.1, h.2]; exact oOneTree_cert
end CommitFirst
#print axioms CommitFirst.fc1_complete
#print axioms CommitFirst.oOneTree_sh
