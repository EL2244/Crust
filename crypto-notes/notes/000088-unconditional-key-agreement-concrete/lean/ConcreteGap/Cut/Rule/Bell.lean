import Shared.Probability.Gaussian.Discrete
import Shared.Probability.Gaussian.Linear

/-!
# Gaussian densities and their sums over a lattice

By Poisson summation, the Riemann sum of a Gaussian density exceeds its integral by very little, even if the step is as
large as the standard deviation.
-/

noncomputable section
namespace ConcreteGap.Messages
open MeasureTheory Real
open ProbabilityTheory hiding stdGaussian
open ENNReal (ofReal)
open scoped ENNReal

/-- The centered Gaussian density of variance `v`. -/
@[irreducible] def bell (v x : ℝ) : ℝ := gaussianPDFReal 0 v.toNNReal x

variable {u v : ℝ}

theorem bell_eq (v x : ℝ) : bell v x = exp (-x ^ 2 / (2 * v)) / √(2 * π * v) := by
  obtain hv | hv := le_total v 0
  · rw [bell, toNNReal_of_nonpos hv, sqrt_eq_zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) hv)]; simp
  · rw [bell, gaussianPDFReal, coe_toNNReal v hv, sub_zero, inv_mul_eq_div]

theorem bell_nonneg (v x : ℝ) : 0 ≤ bell v x := by rw [bell_eq]; positivity

theorem bell_neg (v x : ℝ) : bell v (-x) = bell v x := by simp [bell_eq]

@[fun_prop] theorem measurable_bell (v : ℝ) : Measurable (bell v) := by unfold bell; fun_prop

theorem bell_mul_bell (hu : 0 < u) (hv : 0 < v) (x y : ℝ) :
    bell u x * bell v y = exp (-(x ^ 2 / u + y ^ 2 / v) / 2) / √(4 * π ^ 2 * (u * v)) := by
  rw [bell_eq, bell_eq, div_mul_div_comm, ← exp_add, ← sqrt_mul (by positivity)]
  congr 2
  · field_simp; ring
  · ring

/-- Completing the square. -/
theorem bell_sub_mul_bell_sub (hu : 0 < u) (hv : 0 < v) (a b x : ℝ) :
    bell u (a - x) * bell v (b - x) = bell (u + v) (a - b) * bell (u * v / (u + v)) (x - (a * v + b * u) / (u + v)) := by
  rw [bell_mul_bell hu hv, bell_mul_bell (by positivity) (by positivity)]
  congr 2
  · field_simp; ring
  · field_simp

theorem lintegral_affine (hv : 0 < v) (m : ℝ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ a, f (m + √v * a) ∂stdNormal = ∫⁻ x, ofReal (bell v (x - m)) * f x := by
  rw [← lintegral_map hf (by fun_prop), ← gaussianReal_toNNReal, gaussianReal_of_var_ne_zero _ (toNNReal_pos.2 hv).ne',
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF ..) hf]
  simp only [bell, gaussianPDFReal_sub, zero_add, Pi.mul_apply, gaussianPDF]

theorem lintegral_bell (hv : 0 < v) (m : ℝ) : ∫⁻ x, ofReal (bell v (x - m)) = 1 := by
  simpa using (lintegral_affine hv m (f := fun _ => 1) measurable_const).symm

/-- After multiplication by `keep`, sums of step `h` do not overestimate Gaussian densities of variance `v` or more. -/
def Resolves (keep h v : ℝ) : Prop :=
  ∀ u ≥ v, ∀ m : ℝ, ∑' i : ℤ, ofReal (keep * h) * ofReal (bell u (i * h - m)) ≤ 1

/-- **Poisson summation.** The excess is exponentially small in `v / h²`. -/
theorem resolves {keep h : ℝ} (hh : 0 < h) (hv : 0 < v) (positive : 0 ≤ keep)
    (small : keep ≤ 1 - 2 * exp (-(2 * π ^ 2 * (v / h ^ 2)))) : Resolves keep h v := by
  intro u wide m
  have hu := hv.trans_le wide
  have width : 0 < √u / h := by positivity
  have square : (√u / h) ^ 2 = u / h ^ 2 := by rw [div_pow, sq_sqrt hu.le]
  have term (i : ℤ) : keep * h * bell u (i * h - m) =
      keep / (√u / h * √(2 * π)) * gaussianWeight (√u / h) (i - m / h) := by
    rw [bell_eq, gaussianWeight, square, sqrt_mul (by positivity) u,
      show -((i : ℝ) - m / h) ^ 2 / (2 * (u / h ^ 2)) = -(i * h - m) ^ 2 / (2 * u) by field_simp]
    field_simp
  simp only [← ENNReal.ofReal_mul (mul_nonneg positive hh.le), term]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => mul_nonneg (by positivity) (gaussianWeight_pos _ _).le)
    ((summable_gaussianWeight_sub width _).mul_left _), tsum_mul_left, ENNReal.ofReal_le_one, div_mul_eq_mul_div,
    mul_div_assoc]
  have poisson := (abs_le.1 (abs_tsum_gaussianWeight_div_sub_one_le width (m / h))).2
  rw [square] at poisson
  have smaller : exp (-(2 * π ^ 2 * (u / h ^ 2))) ≤ exp (-(2 * π ^ 2 * (v / h ^ 2))) := by gcongr
  have := exp_pos (-(2 * π ^ 2 * (u / h ^ 2)))
  generalize exp (-(2 * π ^ 2 * (u / h ^ 2))) = θ at *
  generalize (∑' k : ℤ, gaussianWeight (√u / h) (k - m / h)) / (√u / h * √(2 * π)) = S at *
  rw [le_div_iff₀ (by linarith)] at poisson
  rcases le_total S 1 with le | le <;> nlinarith

/-- A convolution of two Gaussian densities, taken over a lattice. -/
theorem Resolves.convolution {keep h w : ℝ} (fine : Resolves keep h w) (hu : 0 < u) (hv : 0 < v)
    (wide : w ≤ u * v / (u + v)) (a b : ℝ) :
    ∑' k : ℤ, ofReal (keep * h) * (ofReal (bell u (a - k * h)) * ofReal (bell v (b - k * h))) ≤
      ofReal (bell (u + v) (a - b)) := by
  have split (x : ℝ) := congrArg ofReal (bell_sub_mul_bell_sub hu hv a b x)
  simp only [ENNReal.ofReal_mul (bell_nonneg _ _)] at split
  simp only [split, mul_left_comm (ofReal (keep * h))]
  rw [ENNReal.tsum_mul_left]
  exact (mul_le_mul' le_rfl (fine _ wide _)).trans (mul_one _).le

end ConcreteGap.Messages
