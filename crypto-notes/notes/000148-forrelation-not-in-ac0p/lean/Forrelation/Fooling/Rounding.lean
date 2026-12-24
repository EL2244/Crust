import Forrelation.Fooling.BiasedBits
import Forrelation.Fooling.Correlation
import Shared.LinearAlgebra.Numerical

/-!
# Rounding Gaussians to signs (Definition 6.2)

A real number `a` is rounded to a random sign with mean `θ a`. The rounding is soft, so that the means stay away from ±1 and
change smoothly. Yet it is sharp enough to keep more than 0.62 of every correlation.
-/

noncomputable section
namespace Forrelation
open Finset Matrix MeasureTheory Real

/-- The mean of the sign to which `a` is rounded. -/
def θ (a : ℝ) : ℝ := 0.995 * (2 * normalCDF (10 * a) - 1)

/-- The derivative of `θ`. -/
def θ' (a : ℝ) : ℝ := 19.9 * normalPDF (10 * a)

theorem hasDerivAt_θ (a : ℝ) : HasDerivAt θ (θ' a) a :=
  (((((hasDerivAt_normalCDF _).comp a (hasDerivAt_const_mul 10)).const_mul 2).sub_const 1).const_mul _).congr_deriv
    (by rw [θ']; ring)

theorem hasDerivAt_θ' (a : ℝ) : HasDerivAt θ' (-100 * a * θ' a) a :=
  (((hasDerivAt_normalPDF _).comp a (hasDerivAt_const_mul 10)).const_mul _).congr_deriv (by rw [θ']; ring)

theorem θ_neg (a : ℝ) : θ (-a) = -θ a := by
  rw [θ, θ, mul_neg, normalCDF_neg]
  ring

theorem abs_θ_le (a : ℝ) : |θ a| ≤ 1 - 0.005 := by
  rw [θ, abs_le]
  constructor <;> linarith [normalCDF_nonneg (10 * a), normalCDF_le_one (10 * a)]

theorem abs_θ'_le (a : ℝ) : |θ' a| ≤ 8 := by
  have peak : 1 / √(2 * π) ≤ 2 / 5 := by numerical
  rw [θ', abs_le]
  constructor <;> linarith [normalPDF_pos (10 * a), normalPDF_le (10 * a)]

@[fun_prop] theorem continuous_θ : Continuous θ := by unfold θ; fun_prop
@[fun_prop] theorem continuous_θ' : Continuous θ' := by unfold θ'; fun_prop
@[fun_prop] theorem expGrowth_θ : ExpGrowth θ := .of_bounded abs_θ_le
@[fun_prop] theorem expGrowth_θ' : ExpGrowth θ' := .of_bounded abs_θ'_le

theorem integral_θ : ∫ a, θ a ∂stdNormal = 0 := by
  have odd := integral_map (μ := stdNormal) (φ := fun a => -a) (f := θ) (by fun_prop) (by fun_prop)
  simp only [stdNormal_map_neg, θ_neg, integral_neg] at odd
  linarith

/-- The square of the first Hermite coefficient of `θ` is `0.995² · (2/π) · (100/101)`. -/
theorem le_hermite_θ_sq : 0.624 ≤ (∫ a, a * θ a ∂stdNormal) ^ 2 := by
  have gaussian (a : ℝ) : normalPDF a * θ' a = 19.9 / √(2 * π) * normalPDF (√101 * a) := by
    have exponent : -(√101 * a) ^ 2 / 2 = -a ^ 2 / 2 + -(10 * a) ^ 2 / 2 := by
      rw [mul_pow, sq_sqrt (by norm_num)]
      ring
    simp only [θ', normalPDF_def, exponent, exp_add]
    ring
  rw [integral_mul_stdNormal hasDerivAt_θ continuous_θ' expGrowth_θ expGrowth_θ', integral_stdNormal (by fun_prop),
    integral_congr gaussian, integral_const_mul, Measure.integral_comp_mul_left, integral_normalPDF, smul_eq_mul]
  numerical

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]

omit [DecidableEq ι] in
theorem integrable_biasedMass (A : Matrix ι κ ℝ) (x : ι → Bool) :
    Integrable (fun ξ => biasedMass (fun i => θ ((A *ᵥ ξ) i)) x) (stdGaussian κ) := by
  unfold biasedMass
  integrable_by_growth

/-- Draw the Gaussian vector `A ξ`, and round its coordinates independently. -/
def rounded (A : Matrix ι κ ℝ) : Law (ι → Bool) :=
  .ofMass (fun x => ∫ ξ, biasedMass (fun i => θ ((A *ᵥ ξ) i)) x ∂stdGaussian κ)
    (fun x => integral_nonneg fun ξ => biasedMass_nonneg (fun i => (abs_θ_le _).trans (by norm_num)) x)
    (by simp [← integral_finsetSum _ fun x _ => integrable_biasedMass A x, sum_biasedMass])

theorem ex_rounded (A : Matrix ι κ ℝ) (F : (ι → Bool) → ℝ) :
    (rounded A).ex F = ∫ ξ, multilinear F (fun i => θ ((A *ᵥ ξ) i)) ∂stdGaussian κ := by
  simp only [rounded, Law.ex_ofMass, multilinear, integral_finsetSum _ fun x _ => (integrable_biasedMass A x).mul_const _,
    integral_mul_const]

/-- Independent Gaussians are rounded to uniform bits. -/
theorem rounded_one : rounded (1 : Matrix ι ι ℝ) = unif (ι → Bool) := by
  have fair (b : Bool) : ∫ a, (1 + bitSign b * θ a) / 2 ∂stdNormal = 1 / 2 := by
    rw [integral_div, integral_add (integrable_const 1) (by integrable_by_growth), integral_const_mul, integral_θ]
    simp
  refine Law.ext_mass fun x => ?_
  simp only [rounded, Law.mass_ofMass, one_mulVec, biasedMass]
  rw [integral_prod_stdGaussian fun i a => (1 + bitSign (x i) * θ a) / 2, Cube.mass_unif]
  simp [fair]

/-- Rounding keeps the sign of the covariance of two coordinates, and more than 0.62 of its size. -/
theorem rounded_correlation {A : Matrix ι κ ℝ} (unit : ∀ i, A i ⬝ᵥ A i = 1) {i j : ι} (ne : i ≠ j) :
    0.624 * (A i ⬝ᵥ A j) ^ 2 ≤ A i ⬝ᵥ A j * (rounded A).ex (Cube.chi {i, j}) := by
  have positive {b : κ → ℝ} (hb : b ⬝ᵥ b = 1) (h : 0 ≤ A i ⬝ᵥ b) :
      0.624 * (A i ⬝ᵥ b) ^ 2 ≤ A i ⬝ᵥ b * ∫ ξ, θ (A i ⬝ᵥ ξ) * θ (b ⬝ᵥ ξ) ∂stdGaussian κ := by
    rw [sq, mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right le_hermite_θ_sq h).trans
      (le_integral_mul_of_covariance continuous_θ.measurable abs_θ_le (unit i) hb h)) h
  simp only [ex_rounded, multilinear_chi, prod_pair ne]
  rcases le_total 0 (A i ⬝ᵥ A j) with h | h
  · exact positive (unit j) h
  · simpa [θ_neg, integral_neg, mulVec] using positive (b := -A j) (by simpa using unit j) (by simpa using h)

end Forrelation
