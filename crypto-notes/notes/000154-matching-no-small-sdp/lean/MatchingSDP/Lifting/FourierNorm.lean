import MatchingSDP.Definitions
import Shared.Probability.Fourier.Degree

/-!
# Bounding a pseudo-expectation on functions of high degree

A functional with values in `[-1, 1]` on all characters is bounded on any function by the sum of the absolute values of
the function's Fourier coefficients. This sum is at most 1 for the indicator function of a subcube. -/

noncomputable section

namespace MatchingSDP

open Finset Cube

variable {E : Type} [Fintype E] {pE : ((E → Bool) → ℝ) →ₗ[ℝ] ℝ} {k : ℕ}

theorem functional_eq_sum_coeff (pE : ((E → Bool) → ℝ) →ₗ[ℝ] ℝ) (f : (E → Bool) → ℝ) :
    pE f = ∑ S, coeff f S * pE (chi S) := by
  have : f = ∑ S, coeff f S • chi S := funext fun z => by simp [sum_coeff_mul_chi]
  exact (congrArg pE this).trans (by simp)

/-- The sum of the absolute values of the Fourier coefficients. -/
def fourierNorm (f : (E → Bool) → ℝ) : ℝ := ∑ S, |coeff f S|

theorem fourierNorm_nonneg (f : (E → Bool) → ℝ) : 0 ≤ fourierNorm f := sum_nonneg fun _ _ => abs_nonneg _

theorem abs_le_fourierNorm (bounded : ∀ S, |pE (chi S)| ≤ 1) (f : (E → Bool) → ℝ) : |pE f| ≤ fourierNorm f := by
  rw [functional_eq_sum_coeff]
  exact (abs_sum_le_sum_abs ..).trans
    (sum_le_sum fun S _ => (abs_mul ..).trans_le (mul_le_of_le_one_right (abs_nonneg _) (bounded S)))

theorem fourierNorm_const (c : ℝ) : (fourierNorm fun _ : E → Bool => c) = |c| := by
  classical
  simp [fourierNorm, coeff_const, apply_ite]

theorem fourierNorm_mul_le (f g : (E → Bool) → ℝ) :
    (fourierNorm fun z => f z * g z) ≤ fourierNorm f * fourierNorm g := by
  classical
  simp only [fourierNorm, coeff_mul, sum_mul_sum]
  refine (sum_le_sum fun _ _ => abs_sum_le_sum_abs ..).trans (sum_comm.trans (sum_congr rfl fun S _ => ?_)).le
  exact Fintype.sum_bijective _ (symmDiff_right_involutive S).bijective _ _ fun _ => abs_mul ..

theorem fourierNorm_prod_le {ι : Type} (s : Finset ι) {f : ι → (E → Bool) → ℝ} {c : ι → ℝ}
    (h : ∀ i, fourierNorm (f i) ≤ c i) : (fourierNorm fun z => ∏ i ∈ s, f i z) ≤ ∏ i ∈ s, c i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [fourierNorm_const]
  | insert i s hi ih =>
    simp only [prod_insert hi]
    exact (fourierNorm_mul_le ..).trans
      (mul_le_mul (h i) ih (fourierNorm_nonneg _) ((fourierNorm_nonneg _).trans (h i)))

/-- The indicator function of a subcube is a product of factors `(1 ± χ_e) / 2`. -/
theorem fourierNorm_subcube_le {d : ℕ} (var : Fin d → E) (s : Fin d → Bool) :
    (fourierNorm fun z => if z ∘ var = s then 1 else 0) ≤ 1 := by
  classical
  have factor (e : E) (b : Bool) : (fourierNorm fun z => if z e = b then 1 else 0) ≤ 1 := by
    have (z : E → Bool) : (if z e = b then 1 else 0 : ℝ) = 1 / 2 + bitSign b / 2 * chi {e} z := by
      cases b <;> cases h : z e <;> norm_num [h]
    simp only [fourierNorm, this, coeff_add, coeff_const_mul, coeff_chi, coeff_const]
    refine (sum_le_sum fun _ _ => abs_add_le ..).trans ?_
    norm_num [sum_add_distrib, apply_ite abs, abs_div]
  simpa [prod_boole, funext_iff] using fourierNorm_prod_le univ fun i => factor (var i) (s i)

/-- A character of degree at most `2k` is a product `χ_A χ_B` of two of degree at most `k`, and `(χ_A ± χ_B)² ≥ 0`. -/
theorem IsPseudoExpectation.abs_chi_le (h : IsPseudoExpectation pE k) {S : Finset E} (small : #S ≤ 2 * k) :
    |pE (chi S)| ≤ 1 := by
  classical
  obtain ⟨A, sub, card⟩ := exists_subset_card_eq (min_le_left #S k)
  have square (b : Bool) : 0 ≤ 2 + 2 * bitSign b * pE (chi S) := by
    have degree : DegreeLE (fun z : E → Bool => chi A z + bitSign b * chi (S \ A) z) k :=
      ((degreeLE_chi A).mono (by omega)).add
        (((degreeLE_chi _).mono (by rw [card_sdiff_of_subset sub]; omega)).const_mul _)
    have expand : (fun z : E → Bool => chi A z + bitSign b * chi (S \ A) z) ^ 2 =
        (2 : ℝ) • 1 + (2 * bitSign b) • chi S := funext fun z => by
      simp [add_sq, mul_pow, ← chi_inter_mul_chi_sdiff S A z, inter_eq_right.2 sub]
      ring
    simpa [expand, h.map_one] using h.sq_nonneg _ degree
  have plus := square false
  have minus := square true
  simp only [bitSign_false, bitSign_true] at plus minus
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- Above degree `2k` a pseudo-expectation can be set to zero, and then it is bounded on all characters. -/
theorem IsPseudoExpectation.exists_bounded (h : IsPseudoExpectation pE k) :
    ∃ pE', IsPseudoExpectation pE' k ∧ (∀ S, |pE' (chi S)| ≤ 1) ∧ ∀ f, DegreeLE f (2 * k) → pE' f = pE f := by
  classical
  let value (S : Finset E) := if #S ≤ 2 * k then pE (chi S) else 0
  let pE' : ((E → Bool) → ℝ) →ₗ[ℝ] ℝ :=
    { toFun f := ∑ S, coeff f S * value S
      map_add' f g := by simp only [Pi.add_def, coeff_add, add_mul, sum_add_distrib]
      map_smul' c f := by simp [Pi.smul_def, coeff_const_mul, mul_sum, mul_assoc] }
  have same (f) (low : DegreeLE f (2 * k)) : pE' f = pE f := by
    rw [functional_eq_sum_coeff pE]
    refine sum_congr rfl fun S _ => ?_
    by_cases hS : #S ≤ 2 * k
    · simp [value, hS]
    · simp [low S (not_le.1 hS)]
  refine ⟨pE', ⟨(same _ (degreeLE_const 1 _)).trans h.map_one, fun g hg => ?_⟩, fun S => ?_, same⟩
  · exact (h.sq_nonneg g hg).trans_eq (same _ (hg.pow 2)).symm
  · have : pE' (chi S) = value S := by simp [pE', coeff_chi]
    by_cases hS : #S ≤ 2 * k <;> simp [this, value, hS, h.abs_chi_le]

end MatchingSDP
