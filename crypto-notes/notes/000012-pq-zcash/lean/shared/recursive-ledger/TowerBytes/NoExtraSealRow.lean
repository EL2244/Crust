import TowerBytes.MaskedSealEnd
import TowerProofs.LiftConverse
/-! No extra row in the seal's program: two leaves that pass and a listed anchor within the bound meet the rows of a slot, on the same calls. The test okY = okX and this. -/
namespace TowerProofs.ByteImages.FTwoLanes.Im
open SlotProgramsModel SliceQuantum ReferenceVerifier GSeal.ImagePinning Leaf TL KeccakPrograms
variable (I : Im)
def disjSeal : Bool := let U := I.K.P; let A := (I.kx 0).P; let B := (I.kx 1).P; let n := A.w.size + B.w.size; let V := U.cut n; let h0 := r32 (sec I.m 16) 4; let h := r32 (sec I.m 4) 4 - 1
  Emb.disj (.pm V A ⟨0, #[], #[], [], []⟩ 0) (.pm V B A h0) V A B (Emb.pmI V A B h0) && U.rest I.la (50 * (U.ncall + h / 12) + h % 12 * 4) n && 0 < A.ncall
/-- V of the seal images: one seal a block -/
def block1 (p : ℕ → GD 1 × Wr × List ReferenceVerifier.Ins × ((ℕ → Q) → Bool)) (C A : List Dg) (b : ByteArray) : GSeal.ImagePinning.P := GSeal.ImagePinning.gd (C.length ≤ I.big) (I.blockB p C A b)
theorem block1_B {p C A b} (r : (I.block1 p C A b).run gB = true) : (I.blockB p C A b).run gB = true := run_of (gd_ok (r ▸ run_runs gB _)).2
variable {τ ρ : Type} (f : ℕ → AdF) (c : Crt) (aL : ℕ → AdL τ ρ)
def okY (pin : Rows.D) : Bool := I.disjSeal && I.okX f c aL pin
variable {I f c aL}
theorem okY_X {pin} (o : I.okY f c aL pin = true) : I.okX f c aL pin = true := (Bool.and_eq_true_iff.1 o).2
attribute [local irreducible] hdSeal TL.parts coreJ setSeal Un lfB lX lfX VO.Cm VO.Cs VO.Up sec places in
theorem okX_fm {pin} (o : I.okX f c aL pin = true) : I.hdSeal ∧ I.lfB ∧ ∀ i < I.nf, let s := I.vX i; let l := (I.cX c i s).1; s.CoreJ ∧ VO.Cm s.k.f l.1 l.2 ∧ l.1.nv = s.k.f.LN + 9 := by
  simp only [okX, partsX, tasks_iff, List.cons_append, List.forall_mem_cons, List.forall_mem_append, List.forall_mem_map, List.mem_range, Bool.and_eq_true] at o
  refine ⟨o.1.2, o.2.1.1, fun i l => ?_⟩
  have := o.2.2.2 i l; simp only [fmtX, Bool.and_eq_true, decide_eq_true_eq] at this
  exact ⟨coreJ_of rfl rfl this.1.1, this.1.2.1.1, this.1.2.1.2.1⟩
attribute [local irreducible] okX kx Prog.lfOk Prog.bdOk Prog.rest Emb.pm Emb.pmI sec ByteWires.check la ancB pq r32 Prog.n0 ByteWires.pub SlotProgramsModel.q2 in
/-- k = the program of format i on the statement x; its table holds the anchor of b at place j, the bound is z -/
theorem pair_anchor_at_place {pin} (v0 : I.v.P = I.K.P) (o : I.okY f c aL pin = true) {B b d i x j z} {p : ℕ → TowerField.K} : let k := ((I.vX i).sx I.la x).k; let pub := fun t => if t < 4 then ByteWires.pub b t else p (t - 4)
    (∀ t < 4, p t = ByteWires.pub d t) → SlotProgramsModel.q2 (p 4) 0 = Q.of z →
    (leafSeal I.kx (0, b)).Runs (ByteWires.onL B) true → (leafSeal I.kx (1, d)).Runs (ByteWires.onL B) true → i < I.nf → j ≤ z ∧ z < 2 ^ I.la → (x (k.f.ns + 2 * j), x (k.f.ns + (2 * j + 1))) = pq (ancB b) →
    ∃ ln, k.P.Sat ln pub (k.wval ln pub) ∧ ∀ t < k.P.ncall, B (gate ln t) := by
  intro k pub p1 p2 u v l lj e
  obtain ⟨-, o3, o5⟩ := okX_fm (okY_X o)
  simp only [okY, disjSeal, Bool.and_eq_true, decide_eq_true_eq] at o
  obtain ⟨⟨⟨o1, o2⟩, o0⟩, -⟩ := o
  have S : k.Sched := ((o5 i l).1.sx _ x).k.sch
  have ek : k.P = I.K.P.withT I.la fun i => x (k.f.ns + i) := by rw [← v0]; rfl
  clear_value k; unfold lfB at o3; dsimp only at o3
  obtain ⟨l0, _, s0, g0⟩ := ByteWires.check_ok u; obtain ⟨_, _, s1, g1⟩ := ByteWires.check_ok v
  obtain ⟨ln, val, s, g⟩ := Emb.union o1 (p0 := ByteWires.pub b) ⟨s0.1, s0.2.1, fun x m => s0.2.2 x (.tail _ (.tail _ m))⟩ (Prog.pub4 (by simp only [Emb.disj, Bool.and_eq_true] at o1; exact o1.1.1.1.2) s1 p1)
  have n : I.K.P.ncall = (I.kx 0).P.ncall + (I.kx 1).P.ncall := congrArg (·.getD 9 0) (of_decide_eq_true (Bool.and_eq_true_iff.1 o1).2)
  have y : 0 < I.K.P.ncall := n ▸ Nat.add_pos_left o0 _
  have t : ∀ i : _root_.Fin 25, ln (2 * i) = l0 (2 * i) := fun i => by simpa only [KeccakPrograms.gate, mul_zero, zero_add] using congrFun (congrArg Prod.fst ((g 0 y).trans (if_pos o0))) i
  obtain ⟨ln', a, w⟩ := Prog.lc S ek o3 o2 s y lj p2 fun r q => by
    have a := s0.2.2 _ (.head _); have b := s0.2.2 _ (.tail _ (.head _)); dsimp only at a b; rw [← e] at a b
    interval_cases r; exacts [by rw [show ln (16 + 4 * 0) = l0 16 from t 8, show ln (18 + 4 * 0) = l0 18 from t 9]; simpa [xs] using a, by rw [show ln (16 + 4 * 1) = l0 20 from t 10, show ln (18 + 4 * 1) = l0 22 from t 11]; simpa [xs] using b]
  exact ⟨ln', a, fun t l => by rw [ek] at l; replace l : t < I.K.P.ncall := l; rw [w t l, g t l]; exact (lt_or_ge t (I.kx 0).P.ncall).elim (fun h => (if_pos h).symm ▸ g0 t h) fun h => (if_neg h.not_gt).symm ▸ g1 _ (show _ < (I.kx 1).P.ncall by omega)⟩
theorem v0 (m) : (opn m).v.P = (opn m).K.P := rfl
#print axioms pair_anchor_at_place
end TowerProofs.ByteImages.FTwoLanes.Im
