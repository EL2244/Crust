import LatticeGap.Smoothing.Determinants
import LatticeGap.Smoothing.Modulo
/-!
# The sum behind the smoothing theorem (Section 10.3)

The tuples of lattice vectors are sorted by their real span. Lemma 10.2 bounds the contribution of one span in terms of
its determinant, and Lemma 10.3 sums these bounds.
-/
noncomputable section
namespace LatticeGap
open Filter Matrix Module Real

/-- The total weight of the `2k`-tuples of vectors modulo `q`, when a tuple of rank `r` is discounted by `q ^ (k r)`. -/
def rankSum {n q : ℕ} [Fact q.Prime] (k : ℕ) (f : (Fin n → ZMod q) → ℝ) : ℝ :=
  ∑ Y : Matrix (Fin k ⊕ Fin k) (Fin n) (ZMod q), (∏ a, f (Y a)) / (q : ℝ) ^ (k * Y.rank)

namespace Smoothing
variable {μ : Type} [Fintype μ] {n j k q : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} {T K : ℝ}

/-- A tuple of lattice vectors modulo `q`. -/
def residues (q : ℕ) (Z : μ → Fin n → ℤ) : Matrix μ (Fin n) (ZMod q) := .of fun a => ofInt (Z a)

theorem hasSum_residues (hS : S.PosDef) (Y : Matrix μ (Fin n) (ZMod q)) :
    HasSum (fun Z => if residues q Z = Y then tupleWeight S Z else 0) (∏ a, classMass S (Y a)) := by
  refine (hasSum_tuples fun a => ((isWeight_pointWeight hS).summable.ite (ofInt · = Y a)).hasSum).congr_fun fun Z => ?_
  split_ifs with h
  · exact Finset.prod_congr rfl fun a _ => (ite_eq_left (congrFun h a)).symm
  · obtain ⟨a, ha⟩ := not_forall.1 (mt funext h)
    exact (Finset.prod_eq_zero (Finset.mem_univ a) (ite_eq_right ha)).symm

variable [Fact q.Prime]

theorem rankSum_eq (hS : S.PosDef) :
    rankSum (q := q) k (classMass S) = ∑' Z : Fin k ⊕ Fin k → Fin n → ℤ, discounted q k S Z := by
  refine (hasSum_sum fun Y _ => (hasSum_residues hS Y).div_const _).tsum_eq.symm.trans (tsum_congr fun Z => ?_)
  rw [Finset.sum_eq_single (residues q Z) (fun Y _ h => by rw [ite_eq_right h.symm, zero_div]) (by simp), ite_eq_left rfl,
    rank_eq_finrank_span_row]
  rfl

/-- The contribution of the tuples of rank `j`, given a bound `K / det ^ (k + n)` for each span. -/
theorem discounted_rank_le (hS : S.PosDef) (hT : 0 < T) (hn : n ≠ 0) (hk : n ≤ k) (hK : 0 ≤ K)
    (light : theta S ≤ 1 + 1 / (k + n : ℕ)) (bound : ∀ P : Matrix (Fin j) (Fin j) ℝ, P.PosDef → theta P ≤ theta S →
      sumOn (discounted q k (atWidth P T)) (spanning μ j) ≤ K / √P.det ^ (k + n)) :
    sumOn (discounted (μ := μ) q k (atWidth S T)) {Y | finrank ℝ (spanOf ℝ Y) = j} ≤
      K * (3 * (48 * (k + n : ℕ)) ^ j) := by
  have weight := isWeight_discounted (μ := μ) (q := q) (k := k) hS hT
  refine weight.le_of_classes (spanOf ℝ) fun t occurs => ?_
  have bases (V) (hV : V ∈ t) : ∃ B : Matrix (Fin j) (Fin n) ℤ, finrank ℝ V = j ∧ IsBasisOf B (pointsOf V) := by
    obtain ⟨Y, hY, rfl⟩ := occurs V hV
    exact (exists_isBasisOf_of_spans _ (spanOf_le.1 le_rfl) le_rfl hY).imp fun B hB => ⟨hY, hB⟩
  choose! B hB using bases
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_det_le hS hn (by omega) light t B hB) hK)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun V hV => ?_
  obtain ⟨rank, basis⟩ := hB V hV
  refine le_trans (weight.mono (Y := {Y | (∀ a, Y a ∈ pointsOf V) ∧ finrank ℝ (spanOf ℝ Y) = j}) ?_) ?_
  · rintro Y ⟨full, span⟩
    exact ⟨spanOf_le.1 span.le, full⟩
  rw [sumOn_spanning_sublattice basis, ← div_eq_mul_inv]
  refine le_of_eq_of_le (tsum_congr fun Z => ?_) (bound _ (posDef_subGram hS basis.independent) (basis.theta_le hS))
  simp only [discounted, (independentRows_of_primitive basis).finrank_spanOf, tupleWeight, pointWeight_subGram]

/-- The powers of `q` cancel, and the tuples of rank `j` contribute the `j`th power of an exponentially small number. -/
theorem discounted_rank_le_pow : ∀ᶠ n : ℕ in atTop, ∀ (q : ℕ) [Fact q.Prime], 2 ^ n ≤ q →
    ∀ S : Matrix (Fin n) (Fin n) ℝ, S.PosDef → theta S ≤ 1 + 1 / 2 ^ n → ∀ j ≤ n,
      sumOn (discounted (μ := Fin (side n) ⊕ Fin (side n)) q (side n) (atWidth S (0.99 * √q)))
        {Y | finrank ℝ (spanOf ℝ Y) = j} ≤ 48 * (n + 1) * n ^ 6 * (144 * n * 0.985 ^ n) ^ j := by
  have large : ∀ᶠ n : ℕ in atTop, side n ≤ 2 * n ∧ (3 * n : ℝ) ≤ 2 ^ n := by growth
  filter_upwards [spanning_mass_le, large, eventually_ge_atTop 1] with n one ⟨upper, small⟩ hn q _ hq S hS light j hj
  have lower : n ≤ side n := Nat.le_add_right ..
  have big : (2 : ℝ) ^ n ≤ q := by exact_mod_cast hq
  have pos : (0 : ℝ) < q := lt_of_lt_of_le (by positivity) big
  have hT : 0 < 0.99 * √q := by positivity
  have κ : ((side n + n : ℕ) : ℝ) ≤ 3 * n := by exact_mod_cast (by omega : side n + n ≤ 3 * n)
  have two : theta S ≤ 2 := by
    linarith only [light, div_le_one_of_le₀ (one_le_pow₀ (n := n) (one_le_two (α := ℝ))) (by positivity)]
  refine (discounted_rank_le (K := 4 * (n + 1) * (4 * n ^ 6 * (0.985 ^ n) ^ j)) hS hT (by omega) lower (by positivity)
    (light.trans (add_le_add le_rfl (one_div_le_one_div_of_le (Nat.cast_pos.2 (by omega)) (κ.trans small))))
    fun P hP le => ?_).trans ?_
  · refine (discounted_spanning_le hP (le.trans two) hT hj (by positivity)
      (one _ hT (by rw [mul_pow, sq_sqrt pos.le]; linarith only [big, pos]) j hj)).trans ?_
    have cancel : ((1.001 ^ 2 * (0.99 * √q)) ^ 2) ^ (side n * j) / (q : ℝ) ^ (side n * j) ≤ (0.985 ^ n) ^ j := by
      rw [← div_pow, ← pow_mul (0.985 : ℝ)]
      refine le_trans (pow_le_pow_left₀ (by positivity) ?_ _)
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.mul_le_mul_right j lower))
      rw [div_le_iff₀ pos, mul_pow, mul_pow, sq_sqrt pos.le]
      linarith only [pos]
    rw [mul_div_assoc (4 * (n + 1 : ℝ)), mul_div_assoc (4 * (n : ℝ) ^ 6)]
    gcongr
  · refine (mul_le_mul_of_nonneg_left (show _ ≤ 3 * (48 * (3 * n : ℝ)) ^ j by gcongr) (by positivity)).trans_eq ?_
    rw [show 48 * (3 * n : ℝ) = 144 * n by ring, mul_pow (144 * n : ℝ)]
    ring

end Smoothing

open Smoothing in
/-- At the width `0.99 √q`, the nonzero tuples of lattice vectors contribute next to nothing. -/
theorem rankSum_classMass_le : ∀ᶠ n : ℕ in atTop, ∀ (q : ℕ) [Fact q.Prime], 2 ^ n ≤ q →
    ∀ S : Matrix (Fin n) (Fin n) ℝ, S.PosDef → theta S ≤ 1 + 1 / 2 ^ n →
      rankSum (q := q) (side n) (classMass ((0.99 ^ 2 * q : ℝ)⁻¹ • S)) ≤ 1 + 2 ^ (-n / 50 : ℝ) := by
  have large : ∀ᶠ n : ℕ in atTop, (144 * n * 0.985 ^ n : ℝ) ≤ 1 ∧
      (n * (48 * (n + 1) * n ^ 6 * (144 * n)) : ℝ) ≤ 1.001 ^ n := by growth
  filter_upwards [discounted_rank_le_pow, large] with n ranks ⟨small, poly⟩ q _ hq S hS light
  have pos : (0 : ℝ) < q := Nat.cast_pos.2 (NeZero.pos q)
  have hT : 0 < 0.99 * √q := by positivity
  have weight := isWeight_discounted (μ := Fin (side n) ⊕ Fin (side n)) (q := q) (k := side n) hS hT
  rw [show (0.99 ^ 2 * q : ℝ)⁻¹ • S = atWidth S (0.99 * √q) by rw [atWidth, mul_pow, sq_sqrt pos.le],
    rankSum_eq (posDef_atWidth hS hT), ← sumOn_univ]
  refine weight.le_of_classes (fun Y => finrank ℝ (spanOf ℝ Y)) fun t occurs => ?_
  simp only [Set.mem_univ, true_and]
  refine (Finset.sum_le_sum_of_subset_of_nonneg (t := .range (n + 1)) (fun j hj => ?_)
    fun _ _ _ => weight.sumOn_nonneg _).trans ?_
  · obtain ⟨Y, -, rfl⟩ := occurs j hj
    exact Finset.mem_range.2 (Nat.lt_succ_of_le (by simpa using Submodule.finrank_le (spanOf ℝ Y)))
  rw [Finset.sum_range_succ', add_comm]
  refine add_le_add ((weight.mono (Y := {0}) fun Y hY => ?_).trans ?_) ?_
  · have zero := spanOf_le.1 (Submodule.finrank_eq_zero.1 hY).le
    exact funext fun a => funext fun i => Int.cast_eq_zero.1 (congrFun ((Submodule.mem_bot ℝ).1 (zero a)) i)
  · simp only [sumOn_singleton, discounted, tupleWeight, pointWeight, Pi.zero_apply, ofInt_zero, weight_zero,
      Finset.prod_const_one]
    exact div_le_self zero_le_one (one_le_pow₀ (Nat.one_le_cast.2 (NeZero.pos q)))
  refine (Finset.sum_le_card_nsmul _ _ _ fun j hj => (ranks q hq S hS light (j + 1) (Finset.mem_range.1 hj)).trans
    (mul_le_mul_of_nonneg_left (pow_le_of_le_one (by positivity) small j.succ_ne_zero) (by positivity))).trans ?_
  calc _ = (n * (48 * (n + 1) * n ^ 6 * (144 * n)) * 0.985 ^ n : ℝ) := by rw [Finset.card_range, nsmul_eq_mul]; ring
    _ ≤ (1.001 * 0.985) ^ n := (mul_le_mul_of_nonneg_right poly (by positivity)).trans_eq (mul_pow ..).symm
    _ ≤ (2 ^ (-1 / 50 : ℝ)) ^ n := pow_le_pow_left₀ (by norm_num) (by numerical) n
    _ = 2 ^ (-n / 50 : ℝ) := by rw [← rpow_natCast, ← rpow_mul two_pos.le]; congr 1; ring

end LatticeGap
