import LatticeGap.Gaussian.Poisson
import LatticeGap.Gaussian.Sublattice
import LatticeGap.Gaussian.Sums
import Shared.LinearAlgebra.Numerical
/-! # Standard bounds on Gaussian mass (Lemma 7.2) -/
noncomputable section
namespace LatticeGap
open Matrix Module Real

variable {ι : Type} [Fintype ι] {S : Matrix ι ι ℝ} {s : ℝ} {j n : ℕ}

/-- The Gaussian function at a lattice vector. -/
def pointWeight (S : Matrix ι ι ℝ) (y : ι → ℤ) : ℝ := weight S (ofInt y)

/-- The lattice scaled down by `s`. Its mass is that of the given lattice at the width `s`. -/
def atWidth (S : Matrix ι ι ℝ) (s : ℝ) : Matrix ι ι ℝ := (s ^ 2)⁻¹ • S

omit [Fintype ι] in
theorem posDef_atWidth (hS : S.PosDef) (hs : 0 < s) : (atWidth S s).PosDef := hS.smul (by positivity)

omit [Fintype ι] in
@[simp] theorem atWidth_one (S : Matrix ι ι ℝ) : atWidth S 1 = S := by simp [atWidth]

theorem quad_atWidth (S : Matrix ι ι ℝ) (s : ℝ) (v : ι → ℝ) : quad (atWidth S s) v = quad S v / s ^ 2 := by
  rw [atWidth, quad_smul_left, inv_mul_eq_div]

theorem pointWeight_subGram (S : Matrix ι ι ℝ) (B : Matrix (Fin j) ι ℤ) (s : ℝ) (z : Fin j → ℤ) :
    pointWeight (atWidth S s) (z ᵥ* B) = pointWeight (atWidth (subGram S B) s) z := by
  simp only [pointWeight, weight, quad_atWidth, quad_subGram]

/-- The mass of a sublattice, in terms of its basis. -/
theorem IsBasisOf.sumOn_eq {B : Matrix (Fin j) ι ℤ} {X : Submodule ℤ (ι → ℤ)} (hB : IsBasisOf B X) (S : Matrix ι ι ℝ)
    (s : ℝ) : sumOn (pointWeight (atWidth S s)) X = theta (atWidth (subGram S B) s) := by
  rw [show (X : Set (ι → ℤ)) = Set.range fun z => z ᵥ* B from Set.ext hB.mem_iff,
    sumOn, tsum_range _ hB.independent.injective]
  exact tsum_congr (pointWeight_subGram S B s)

variable [DecidableEq ι]

theorem isWeight_pointWeight (hS : S.PosDef) : IsWeight (pointWeight S) :=
  ⟨fun _ => (weight_pos ..).le, (summable_weight hS 0).congr fun y => by rw [add_zero, pointWeight]⟩

theorem one_le_sumOn (hS : S.PosDef) {X : Set (ι → ℤ)} (zero : 0 ∈ X) : 1 ≤ sumOn (pointWeight S) X := by
  simpa [pointWeight] using (isWeight_pointWeight hS).mono (Set.singleton_subset_iff.2 zero)

theorem one_le_theta (hS : S.PosDef) : 1 ≤ theta S := (one_le_sumOn hS (Set.mem_univ 0)).trans_eq sumOn_univ

theorem IsBasisOf.theta_le {B : Matrix (Fin j) ι ℤ} {X : Submodule ℤ (ι → ℤ)} (hB : IsBasisOf B X) (hS : S.PosDef) :
    theta (subGram S B) ≤ theta S := by
  have eq := hB.sumOn_eq S 1
  rw [atWidth_one, atWidth_one] at eq
  exact eq.ge.trans ((isWeight_pointWeight hS).le_tsum X)

/-! ## Consequences of Poisson summation -/

/-- The mass of a coset, as a sum over the dual lattice. -/
theorem coset_mass_eq (hS : S.PosDef) (c : ι → ℝ) : ∑' y : ι → ℤ, weight S (ofInt y + c) =
    (∑' u : ι → ℤ, weight S⁻¹ (ofInt u) * cos (2 * π * (ofInt u ⬝ᵥ c))) / √S.det := by
  have h := (poisson hS.inv c 0 0).tsum_eq
  simp only [density, zero_dotProduct, mul_zero, add_zero, cos_zero, mul_one, zero_sub, cos_neg, det_nonsing_inv,
    Ring.inverse_eq_inv, sqrt_inv, nonsing_inv_nonsing_inv _ hS.isUnit_det, div_inv_eq_mul, tsum_mul_right] at h
  exact eq_div_of_mul_eq (sqrt_pos.2 hS.det_pos).ne' h

/-- Lemma 7.2(a). -/
theorem theta_eq_dual (hS : S.PosDef) : theta S = theta S⁻¹ / √S.det := by simpa [theta] using coset_mass_eq hS 0

/-- Lemma 7.2(b): no coset is heavier than the lattice. -/
theorem coset_mass_le (hS : S.PosDef) (c : ι → ℝ) : ∑' y : ι → ℤ, weight S (ofInt y + c) ≤ theta S := by
  rw [coset_mass_eq hS, theta_eq_dual hS]
  have sum := (isWeight_pointWeight hS.inv).summable
  exact div_le_div_of_nonneg_right (Summable.tsum_le_tsum
    (fun _ => mul_le_of_le_one_right (weight_pos ..).le (cos_le_one _))
    (sum.mul_of_abs_le fun _ => abs_cos_le_one _) sum) (sqrt_nonneg _)

theorem sqrt_det_atWidth (S : Matrix ι ι ℝ) (hs : 0 < s) : √(atWidth S s).det = √S.det / s ^ Fintype.card ι := by
  rw [atWidth, det_smul, sqrt_mul (by positivity), inv_pow, sqrt_inv, pow_right_comm, sqrt_sq (by positivity),
    inv_mul_eq_div]

private theorem theta_atWidth (hS : S.PosDef) (hs : 0 < s) :
    theta (atWidth S s) = s ^ Fintype.card ι / √S.det * theta (s ^ 2 • S⁻¹) := by
  have inverse : (atWidth S s)⁻¹ = s ^ 2 • S⁻¹ := inv_eq_right_inv <| by
    rw [atWidth, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ (by positivity), one_smul,
      mul_nonsing_inv _ hS.isUnit_det]
  rw [theta_eq_dual (posDef_atWidth hS hs), inverse, sqrt_det_atWidth S hs, div_div_eq_mul_div]
  ring

/-- Lemma 7.2(c), the lower bound. -/
theorem le_theta_atWidth (hS : S.PosDef) (hs : 0 < s) : s ^ Fintype.card ι / √S.det ≤ theta (atWidth S s) := by
  rw [theta_atWidth hS hs]
  exact le_mul_of_one_le_right (by positivity) (one_le_theta (hS.inv.smul (by positivity)))

/-- Lemma 7.2(c), the upper bound. -/
theorem theta_atWidth_le (hS : S.PosDef) (hs : 1 ≤ s) : theta (atWidth S s) ≤ s ^ Fintype.card ι * theta S := by
  have pos := one_pos.trans_le hs
  rw [theta_atWidth hS pos, theta_eq_dual hS, ← mul_div_assoc, ← div_mul_eq_mul_div]
  refine mul_le_mul_of_nonneg_left (Summable.tsum_le_tsum (fun y => weight_le_weight ?_)
    (isWeight_pointWeight (hS.inv.smul (by positivity))).summable (isWeight_pointWeight hS.inv).summable)
    (by positivity)
  rw [quad_smul_left]
  exact le_mul_of_one_le_left (quad_nonneg hS.inv _) (one_le_pow₀ hs)

/-- Lemma 7.2(c) within a subspace. -/
theorem subspace_mass_le (hS : S.PosDef) (hs : 1 ≤ s) {V : Submodule ℝ (ι → ℝ)} (hV : finrank ℝ V ≤ j) :
    sumOn (pointWeight (atWidth S s)) (pointsOf V) ≤ s ^ j * sumOn (pointWeight S) (pointsOf V) := by
  obtain ⟨r, B, hB⟩ := exists_isBasisOf (pointsOf V)
  have rank : r ≤ j :=
    (independentRows_iff.1 hB.independent).ge.trans ((Submodule.finrank_mono (spanOf_le.2 hB.row_mem)).trans hV)
  have pos := posDef_subGram hS hB.independent
  have one := hB.sumOn_eq S 1
  rw [atWidth_one, atWidth_one] at one
  rw [hB.sumOn_eq, one]
  exact (theta_atWidth_le pos hs).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hs (by simpa using rank)) (zero_le_one.trans (one_le_theta pos)))

/-- Lemma 7.2(d): in rank at most `n`, the vectors longer than `√n` carry at most `3 ^ (-n)` of the mass. -/
theorem tail_mass_le (hS : S.PosDef) (rank : Fintype.card ι ≤ n) {X : Set (ι → ℤ)}
    (long : ∀ y ∉ X, n ≤ quad S (ofInt y)) : theta S - sumOn (pointWeight S) X ≤ theta S / 3 ^ n := by
  have root : 1 ≤ √2 := by numerical
  have split := (isWeight_pointWeight hS).inter_add_diff Set.univ X
  rw [Set.univ_inter, sumOn_univ] at split
  calc theta S - sumOn (pointWeight S) X
      = sumOn (pointWeight S) (Set.univ \ X) := sub_eq_of_eq_add' split.symm
    _ ≤ exp (-π / 2) ^ n * sumOn (pointWeight (atWidth S √2)) Set.univ := by
      refine (isWeight_pointWeight hS).sumOn_le_mul (isWeight_pointWeight (posDef_atWidth hS (by positivity)))
        (by positivity) fun y hy => ⟨trivial, ?_⟩
      simp only [pointWeight, weight, quad_atWidth]
      rw [sq_sqrt two_pos.le, ← exp_nat_mul, ← exp_add, exp_le_exp]
      linarith only [mul_le_mul_of_nonneg_left (long y hy.2) pi_pos.le]
    _ ≤ exp (-π / 2) ^ n * (√2 ^ n * theta S) :=
      mul_le_mul_of_nonneg_left (sumOn_univ.trans_le ((theta_atWidth_le hS root).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ root rank) (zero_le_one.trans (one_le_theta hS)))))
        (by positivity)
    _ ≤ theta S / 3 ^ n := by
      rw [← mul_assoc, ← mul_pow, div_eq_inv_mul (theta S), ← inv_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by numerical) n)
        (zero_le_one.trans (one_le_theta hS))

/-- Lemma 7.2(e): a lattice of rank `n` with `λ₁ ≥ √n` has almost all of its mass at the origin. -/
theorem theta_le_of_long {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    (long : ∀ y : Fin n → ℤ, y ≠ 0 → n ≤ quad S (ofInt y)) : theta S ≤ 1 + 1 / 2 ^ n := by
  obtain rfl | pos := eq_or_ne n 0
  · simp [theta, weight, quad, dotProduct]
  have tail := tail_mass_le hS (Fintype.card_fin n).le (X := {0}) long
  rw [sumOn_singleton, pointWeight, ofInt_zero, weight_zero, le_div_iff₀ (by positivity)] at tail
  have gap : (2 : ℝ) ^ n + 1 ≤ 3 ^ n := by exact_mod_cast Nat.pow_lt_pow_left (by norm_num : 2 < 3) pos
  rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left gap (sub_nonneg.2 (one_le_theta hS))]

open Projection in
private theorem theta_dual_le : ∀ {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}, S.PosDef → theta S⁻¹ ≤ ∏ i, (1 + √(S i i))
  | 0, S, _ => by simp [theta, weight, quad, dotProduct]
  | n + 1, S, hS => by
    have pos : 0 < S 0 0 := hS.diag_pos
    have line := Line.summable_bell (inv_pos.2 pos) 0
    simp only [add_zero] at line
    have layers : theta S⁻¹ ≤ (∑' k : ℤ, Line.bell (S 0 0)⁻¹ k) * theta (rest S)⁻¹ := by
      refine hasSum_le (fun k => ?_) (hasSum_cons (isWeight_pointWeight hS.inv).summable) (line.hasSum.mul_right _)
      simp only [pointWeight, ofInt_cons, weight_inv_cons hS, tsum_mul_left, sub_eq_add_neg]
      exact mul_le_mul_of_nonneg_left (coset_mass_le (posDef_rest hS).inv _) (Line.bell_pos ..).le
    rw [Fin.prod_univ_succ]
    refine layers.trans (mul_le_mul (Line.tsum_bell_le pos) ((theta_dual_le (posDef_rest hS)).trans ?_)
      (zero_le_one.trans (one_le_theta (posDef_rest hS).inv)) (by positivity))
    exact Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => add_le_add le_rfl (sqrt_le_sqrt (rest_diag_le hS i))

/-- Lemma 7.2(f): the mass is near `1 / det` if there are `n` short independent vectors. -/
theorem theta_le_of_independent {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) {B : Matrix (Fin n) (Fin n) ℤ}
    (hB : IndependentRows ℝ B) : theta S ≤ (∏ i, (1 + √(quad S (ofInt (B i))))) / √S.det := by
  have pos := posDef_subGram hS hB
  obtain ⟨M, hM⟩ : ∃ M, B.map (Int.cast : ℤ → ℝ) = M := ⟨_, rfl⟩
  have unit : IsUnit M.det := Ne.isUnit fun h => pos.det_pos.ne' (by simp [subGram, hM, h])
  have cast (u : Fin n → ℤ) : ofInt (B *ᵥ u) = M *ᵥ ofInt u := funext fun i => by simp [← hM, mulVec, dotProduct]
  have inj : Function.Injective fun u : Fin n → ℤ => B *ᵥ u := fun u v (e : B *ᵥ u = B *ᵥ v) => by
    have h := congrArg (fun w => M⁻¹ *ᵥ ofInt w) e
    simp only [cast, mulVec_mulVec, nonsing_inv_mul _ unit, one_mulVec] at h
    exact funext fun i => Int.cast_injective (congrFun h i)
  have same (u : Fin n → ℤ) : pointWeight S⁻¹ u = pointWeight (subGram S B)⁻¹ (B *ᵥ u) := by
    simp only [pointWeight, weight]
    rw [cast, ← vecMul_transpose, ← quad_mul_mul_transpose, subGram, hM, Matrix.mul_inv_rev, Matrix.mul_inv_rev,
      ← Matrix.mul_assoc, mul_nonsing_inv _ (by simpa using unit), Matrix.one_mul, transpose_transpose,
      Matrix.mul_assoc, nonsing_inv_mul _ unit, Matrix.mul_one]
  have larger : theta S⁻¹ ≤ theta (subGram S B)⁻¹ := (tsum_congr same).trans_le
    (tsum_comp_le_tsum_of_inj (isWeight_pointWeight pos.inv).summable (isWeight_pointWeight pos.inv).nonneg inj)
  have diag (i : Fin n) : subGram S B i i = quad S (ofInt (B i)) :=
    (dotProduct_mulVec (ofInt (B i)) S (ofInt (B i))).symm
  rw [theta_eq_dual hS]
  exact div_le_div_of_nonneg_right (larger.trans (by simpa only [diag] using theta_dual_le pos)) (sqrt_nonneg _)

end LatticeGap
