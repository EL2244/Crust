import TowerProofs.KeccakNodeSoundness
import TowerProofs.SuccinctWeights
import TowerProofs.KeccakPermutation
/-! The Keccak instance of RK: its side conditions, and Out = Keccak-f(In) on live instances. -/
open Finset
namespace TowerProofs.RK
open IndexMaps KeccakPerm
variable {K Msg Cell S : Type} [Field K] [DecidableEq K] [Fintype K] [CharP K 2] (R : RK K S Cell)
structure IsKec : Prop where
  ML : R.ML = fun x y => linB (fun j z => if y = (j, brev 6 z) then (1 : K) else 0) x.1 (brev 6 x.2)
  RC : R.RC = fun l x => toK (x.1 = 0 ∧ (KeccakPerm.RC.getD l 0).testBit (brev 6 x.2))
  n : R.n1 = (nx · 1) ∧ R.n2 = (nx · 2) ∧ R.dp = 24
  pk : R.pp = (fun i => 3 * (i / 5) + i % 5 / 2) ∧ R.od = (· % 5 % 2) ∧ R.zr = brev 6 ∧ R.ui = fun x => brev 5 x.1 + 32 * x.2
variable {R} (h : R.IsKec)
include h
/-- the fields bit, n, pk of RK.OK -/
theorem IsKec.ok : ((∀ x y, Bit (R.ML x y)) ∧ ∀ l x, Bit (R.RC l x)) ∧ (∀ i < 25, R.n1 i < 25 ∧ R.n2 i < 25) ∧ ∀ x ∈ IX, R.ui x < 2 ^ 11 ∧ R.pp x.1 < 15 ∧ 64 * R.od x.1 + R.zr x.2 < 128 ∧
    ∀ y ∈ IX, R.pp x.1 = R.pp y.1 → 64 * R.od x.1 + R.zr x.2 = 64 * R.od y.1 + R.zr y.2 → x = y := by
  have b : ∀ (p : Prop) [Decidable p], Bit (if p then (1 : K) else 0) := fun p _ => by unfold Bit; split_ifs <;> simp
  simp only [h.ML, h.RC, h.n, h.pk, IX, mem_product, mem_range, nx, linB, colB]
  refine ⟨⟨fun _ _ => by repeat' first | exact b _ | apply Bit.add, fun _ _ => toK_bit _⟩, fun _ _ => by omega, fun x m => ?_⟩
  have := brev_lt 5 x.1; have := brev_lt 6 x.2
  refine ⟨by omega, by omega, by omega, fun y k a c => ?_⟩
  have := brev_lt 6 y.2
  exact Prod.ext (by omega) (by rw [← brev_brev (n := 6) m.2, ← brev_brev (n := 6) k.2]; congr 1; omega)
theorem kec_join {N : Core K Msg Cell S} {W i d e} (lv : (R.pl i d e).isSome) {l} (a : ∀ j < 25, ∀ z < 64, R.St N W 0 (j, brev 6 z) i d e = toK ((l.getD j 0).getLsbD z)) :
    ∀ j < 25, ∀ z < 64, R.St N W R.dp (j, brev 6 z) i d e = toK (((fL l).getD j 0).getLsbD z) := by
  have tx : ∀ x y, (toK (xor x y) : K) = toK x + toK y := fun x y => by cases x <;> cases y <;> simp [toK, CharTwo.add_self_eq_zero]
  have : ∀ n ≤ 24, ∀ j < 25, ∀ z < 64, R.St N W n (j, brev 6 z) i d e = toK ((((KeccakPerm.RC.take n).foldl (fun a c => chi c (KeccakPerm.lin a)) l).getD j 0).getLsbD z) := fun n => by
    induction n with
    | zero => exact fun _ => a
    | succ n ih =>
      intro m j hj z hz
      rw [List.take_succ_eq_append_getElem (show n < KeccakPerm.RC.length from m), List.foldl_concat]
      replace ih := ih (by omega)
      generalize List.foldl _ l _ = s at ih ⊢
      have li : ∀ j < 25, R.lin (R.St N W n) (j, brev 6 z) i d e = toK (((KeccakPerm.lin s).getD j 0).getLsbD z) := fun j hj => by
        have u : ∀ j < 25, ∀ z < 64, ∑ y ∈ IX, (if y = (j, brev 6 z) then (1 : K) else 0) * R.St N W n y i d e = toK ((s.getD j 0).getLsbD z) := fun j a z b => by
          simp [IX, a, show brev 6 z < 64 from brev_lt 6 z, ih j a z b]
        have : src j < 25 := by unfold src; omega
        rw [← lin_rep (a := fun j z => (s.getD j 0).getLsbD z) (fun _ _ _ _ => rfl) j hj z hz, ← @linB_map Bool K ⟨xor⟩ _ toK tx]
        simp (disch := omega) only [RK.lin, h.ML, brev_brev (n := 6) hz, linB, colB, add_mul, sum_add_distrib, u]
      have n1 : nx j 1 < 25 ∧ nx j 2 < 25 := by unfold nx; omega
      simp only [St, h.n, h.RC, li _ hj, li _ n1.1, li _ n1.2, RK.lv, lv, if_true, mul_one, brev_brev (n := 6) hz, chi, gm _ hj, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, tx,
        List.getD_eq_getElem _ _ (show n < KeccakPerm.RC.length from m)]
      refine congrArg₂ _ ((add_comm _ _).trans (congrArg _ ?_)) (congrArg _ ?_)
      · generalize BitVec.getLsbD _ z = x, BitVec.getLsbD _ z = y; cases x <;> cases y <;> simp [toK, hz, CharTwo.add_self_eq_zero]
      · split_ifs with c <;> simp [c, hz, BitVec.getLsbD_ofNat, -BitVec.getLsbD_eq_getElem]
  rw [h.n.2.2, fL_eq_fast]; exact this 24 le_rfl
omit h in
/-- the field inst of RK.OK for the order of coins used: g + 3 client rounds, 6 + lc slot rounds -/
theorem inst_ok {g lc} (e : R.ne = g + lc) {c b : List K} (X : T3 K) (l : c.length = g + 3) (m : b.length = 6 + lc) :
    mle b (fun s => mle c fun j => X (brev 2 (j / 2 ^ g / 2)) (j / 2 ^ g % 2 + 2 * (s % 64)) (brev g (j % 2 ^ g) + 2 ^ g * brev lc (s / 64))) =
      R.fo (et (c.drop (g + 1))) (eqT ((c.drop g).take 1 ++ b.take 6)) ((c.take g).reverse ++ (b.drop 6).reverse) X := by
  have a1 := fun F => sum_app (b.take 6) (b.drop 6) (m := 6) (n := lc) (by simp; omega) F
  have a2 := fun F => sum_app (c.take g) (c.drop g) (m := g) (n := 1 + 2) (by simp; omega) F
  have a3 := fun F => sum_app ((c.drop g).take 1) ((c.drop g).drop 1) (m := 1) (n := 2) (by simp; omega) F
  have a4 := fun F => sum_app ((c.drop g).take 1) (b.take 6) (m := 1) (n := 6) (by simp; omega) F
  have a5 := fun F => sum_app (c.take g).reverse (b.drop 6).reverse (m := g) (n := lc) (by simp; omega) F
  rw [List.take_append_drop] at a1 a2 a3; rw [List.drop_drop] at a3
  simp only [mle_eq, ip, l, m, fo, sum_product, e]
  refine (a1 fun v s => v * ∑ j ∈ range (2 ^ (g + 3)), eqT c j * X (brev 2 (j / 2 ^ g / 2)) (j / 2 ^ g % 2 + 2 * (s % 64)) (brev g (j % 2 ^ g) + 2 ^ g * brev lc (s / 64))).trans
    (Eq.trans (sum_comm.trans (sum_congr rfl fun x k => ?_)) (a4 fun v d => ∑ i ∈ range 4, ∑ y ∈ range (2 ^ (g + lc)), v * (et (c.drop (g + 1)) i * eqT ((c.take g).reverse ++ (b.drop 6).reverse) y) * X i d y).symm)
  have k : x < 64 := mem_range.mp k
  simp only [show 2 ^ 6 = 64 from rfl, dm k, fun (v : K) i d => a5 fun w y => v * (et (c.drop (g + 1)) i * w) * X i d y]
  rw [sum_congr rfl fun _ _ => sum_comm (s := range 4), sum_comm (s := range (2 ^ 1))]
  refine Eq.trans (sum_congr rfl fun t _ => ?_) (sum_et (b.drop 6) (by simp; omega) fun v t => ∑ u ∈ range (2 ^ 1), ∑ i ∈ range 4, ∑ y ∈ range (2 ^ g),
    eqT ((c.drop g).take 1) u * eqT (b.take 6) x * (et (c.drop (g + 1)) i * (et (c.take g) y * v)) * X i (u + 2 ^ 1 * x) (y + 2 ^ g * t))
  rw [a2 fun v j => v * X (brev 2 (j / 2 ^ g / 2)) (j / 2 ^ g % 2 + 2 * x) (brev g (j % 2 ^ g) + 2 ^ g * brev lc t), sum_congr rfl fun y _ => sum_congr rfl fun z k => by rw [(dm (mem_range.mp k) y).1, (dm (mem_range.mp k) y).2],
    a3 fun v y => ∑ z ∈ range (2 ^ g), eqT (c.take g) z * v * X (brev 2 (y / 2)) (y % 2 + 2 * x) (brev g z + 2 ^ g * brev lc t), sum_comm, mul_sum]
  refine sum_congr rfl fun u k => ?_
  simp only [pow_one, dm (show u < 2 from mem_range.mp k), mul_sum]
  refine Eq.trans (sum_congr rfl fun i _ => ?_) (sum_et (c.drop (g + 1)) (n := 2) (by simp; omega) fun v i => ∑ y ∈ range (2 ^ g),
    eqT ((c.drop g).take 1) u * eqT (b.take 6) x * (v * (et (c.take g) y * eqT (b.drop 6) t)) * X i (u + 2 * x) (y + 2 ^ g * brev lc t))
  exact Eq.trans (sum_congr rfl fun _ _ => by ring) (sum_et (c.take g) (by simp; omega) fun v y =>
    eqT ((c.drop g).take 1) u * eqT (b.take 6) x * (eqT (c.drop (g + 1)) i * (v * eqT (b.drop 6) t)) * X (brev 2 i) (u + 2 * x) (y + 2 ^ g * brev lc t))
#print axioms inst_ok
#print axioms kec_join
#print axioms IsKec.ok
end TowerProofs.RK
