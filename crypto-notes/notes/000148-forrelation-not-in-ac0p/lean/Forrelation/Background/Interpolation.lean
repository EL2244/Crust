import Mathlib
import Shared.LinearAlgebra.Derivative
import Shared.Probability.Gaussian.Interpolation
import Shared.Probability.Gaussian.Linear

/-!
# Comparing two Gaussian vectors (Fact 6.4)

A centred Gaussian vector is written `A ξ`, where `ξ` is standard, so its covariance matrix is `A Aᵀ`. As one Gaussian vector
is turned into another, each covariance changes the mean of a function at a rate given by a second derivative. This is the
shared library's `HasGradient.gaussian_interpolation`, and here we integrate it along the way.
-/

noncomputable section
namespace Forrelation
open Finset Matrix MeasureTheory Real

variable {ι κ κ' : Type} [Fintype ι] [Fintype κ] [Fintype κ']

/-- A function that can be integrated against a Gaussian, and differentiated under the integral. -/
structure Moderate (u : (ι → ℝ) → ℝ) : Prop where
  continuous : Continuous u := by fun_prop
  growth : ExpGrowth u := by fun_prop

variable {u : (ι → ℝ) → ℝ} {g : ι → (ι → ℝ) → ℝ} {H : ι → ι → (ι → ℝ) → ℝ}

/-- The product rule, for a factor that depends on one coordinate. -/
theorem hasGradient_coordinate_mul [DecidableEq ι] (hu : HasGradient u g) {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (i : ι) :
    HasGradient (fun a => f (a i) * u a) fun j a => (if i = j then 1 else 0) * (f' (a i) * u a) + f (a i) * g j a := by
  refine fun c c' t hc => (((hf _).comp t (hc i)).mul (hu c c' t hc)).congr_deriv ?_
  simp [mul_add, sum_add_distrib, mul_sum, mul_left_comm, mul_assoc]

/-- A Gaussian mean depends only on the covariances. -/
theorem integral_congr_covariance (hu : Measurable u) {A : Matrix ι κ ℝ} {B : Matrix ι κ' ℝ} (same : A * Aᵀ = B * Bᵀ) :
    ∫ ξ, u (A *ᵥ ξ) ∂stdGaussian κ = ∫ ξ, u (B *ᵥ ξ) ∂stdGaussian κ' := by
  rw [← integral_map (by fun_prop) hu.aestronglyMeasurable, stdGaussian_map_mulVec_congr same,
    integral_map (by fun_prop) hu.aestronglyMeasurable]

/-- The Gaussian vector `sin t • A ξ + cos t • B ξ'`, where `ξ` and `ξ'` are independent. -/
def blend (A : Matrix ι κ ℝ) (B : Matrix ι κ' ℝ) (t : ℝ) : Matrix ι (κ ⊕ κ') ℝ := fromCols (sin t • A) (cos t • B)

variable (first : HasGradient u g) (second : ∀ i, HasGradient (g i) (H i))
  (hu : Moderate u) (hg : ∀ i, Moderate (g i)) (hH : ∀ i j, Moderate (H i j)) (A : Matrix ι κ ℝ) (B : Matrix ι κ' ℝ)
include first second hu hg hH

/-- **Fact 6.4.** The paper's `t` is `sin² t` here. -/
theorem hasDerivAt_integral_blend (t : ℝ) :
    HasDerivAt (fun t => ∫ ξ, u (blend A B t *ᵥ ξ) ∂stdGaussian _)
      (sin t * cos t * ∫ ξ, ∑ i, ∑ j, (A i ⬝ᵥ A j - B i ⬝ᵥ B j) * H i j (blend A B t *ᵥ ξ) ∂stdGaussian _) t := by
  have covariance (i j) :
      (fromCols (cos t • A) (-sin t • B) * (blend A B t)ᵀ) i j = sin t * cos t * (A i ⬝ᵥ A j - B i ⬝ᵥ B j) := by
    simp only [blend, transpose_fromCols, fromCols_mul_fromRows, transpose_smul, Matrix.smul_mul, Matrix.mul_smul]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply', transpose_apply, smul_eq_mul]
    ring
  have integrable (i j) (c : ℝ) : Integrable (fun ξ => c * H i j (blend A B t *ᵥ ξ)) (stdGaussian _) := by
    obtain ⟨_, _⟩ := hH i j
    integrable_by_growth
  refine (first.gaussian_interpolation second hu.continuous.measurable hu.growth (fun i => (hg i).continuous.measurable)
    (fun i => (hg i).growth) (fun i j => (hH i j).continuous) (fun i j => (hH i j).growth)
    (A' := fun t => fromCols (cos t • A) (-sin t • B)) (.of_forall fun s i => ?_) fun i => ?_).congr_deriv ?_
  · exact Sum.forall.2 ⟨fun _ => (hasDerivAt_sin s).mul_const _, fun _ => (hasDerivAt_cos s).mul_const _⟩
  · rintro (_ | _) <;> simp only [fromCols_apply_inl, fromCols_apply_inr] <;> fun_prop
  · rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => integrable i j _]
    simp only [integral_finsetSum _ fun j _ => integrable _ j _, covariance, integral_const_mul, mul_sum, mul_assoc]

/-- If the changes in the covariances, weighted by the second derivatives `H` of `u`, add up to at most `M` everywhere, then
the mean of `u` changes by at most `M / 2`. -/
theorem gaussian_comparison {M : ℝ} (small : ∀ a, |∑ i, ∑ j, (A i ⬝ᵥ A j - B i ⬝ᵥ B j) * H i j a| ≤ M) :
    |∫ ξ, u (A *ᵥ ξ) ∂stdGaussian κ - ∫ ξ, u (B *ᵥ ξ) ∂stdGaussian κ'| ≤ M / 2 := by
  let mean (t : ℝ) := ∫ ξ, u (blend A B t *ᵥ ξ) ∂stdGaussian _
  have start : ∫ ξ, u (B *ᵥ ξ) ∂stdGaussian κ' = mean 0 :=
    integral_congr_covariance hu.continuous.measurable (by simp [blend, transpose_fromCols, fromCols_mul_fromRows])
  have finish : ∫ ξ, u (A *ᵥ ξ) ∂stdGaussian κ = mean (π / 2) :=
    integral_congr_covariance hu.continuous.measurable (by simp [blend, transpose_fromCols, fromCols_mul_fromRows])
  -- The mean moves no faster than `M sin² t / 2`.
  have deriv (t : ℝ) := (hasDerivAt_integral_blend first second hu hg hH A B t).sub_const (mean 0)
  have bound (t : ℝ) : HasDerivAt (fun t => M / 2 * sin t ^ 2) (sin t * cos t * M) t := by differentiate; ring
  have := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := π / 2)
    (fun t _ => (deriv t).continuousAt.continuousWithinAt) (fun t _ => (deriv t).hasDerivWithinAt) (by simp [mean]) bound
    (fun t ⟨lower, upper⟩ => ?_) (Set.right_mem_Icc.2 pi_div_two_pos.le)
  · simpa [start, finish] using this
  · have nonneg : 0 ≤ sin t * cos t := mul_nonneg (sin_nonneg_of_nonneg_of_le_pi lower (by linarith))
      (cos_nonneg_of_mem_Icc ⟨by linarith, upper.le⟩)
    rw [norm_mul, norm_of_nonneg nonneg]
    exact mul_le_mul_of_nonneg_left (abs_integral_le_const fun _ => small _) nonneg

end Forrelation
