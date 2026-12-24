import Bisection.Rule.Grid
import Shared.Probability.Gaussian.Density

/-! # Means over one Gaussian variable

All integrands of Section 7 are non-negative, so they are given values in `[0, ∞]`, where integrals can be exchanged
without any estimate. -/

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal

namespace Bisection

/-- The Gaussian density `φ`, with values in `[0, ∞]`. -/
def φₑ (s x : ℝ) : ℝ≥0∞ := .ofReal (φ s x)

/-- The mean of `F` at a Gaussian with mean `m` and standard deviation `s`. -/
def gaussianMean (m s : ℝ) (F : ℝ → ℝ≥0∞) : ℝ≥0∞ := ∫⁻ z, F (m + s * z) ∂stdNormal

variable {Ω : Type} [MeasurableSpace Ω] {m s : ℝ} {F : ℝ → ℝ≥0∞}

theorem φ_nonneg (hs : 0 ≤ s) (x : ℝ) : 0 ≤ φ s x := div_nonneg (normalPDF_pos _).le hs

theorem toReal_φₑ (hs : 0 ≤ s) (x : ℝ) : (φₑ s x).toReal = φ s x := ENNReal.toReal_ofReal (φ_nonneg hs x)

@[fun_prop] theorem measurable_φₑ {x : Ω → ℝ} (hx : Measurable x) : Measurable fun ω => φₑ s (x ω) := by
  unfold φₑ φ
  fun_prop

@[fun_prop] theorem measurable_gaussianMean {m : Ω → ℝ} {F : Ω → ℝ → ℝ≥0∞} (hm : Measurable m)
    (hF : Measurable fun p : Ω × ℝ => F p.1 p.2) : Measurable fun ω => gaussianMean (m ω) s (F ω) :=
  (hF.comp (f := fun p : Ω × ℝ => (p.1, m p.1 + s * p.2)) (by fun_prop)).lintegral_prod_right'

@[simp] theorem gaussianMean_const (c : ℝ≥0∞) : gaussianMean m s (fun _ => c) = c := by simp [gaussianMean]

theorem gaussianMean_const_mul (c : ℝ≥0∞) (hF : Measurable F) :
    gaussianMean m s (fun x => c * F x) = c * gaussianMean m s F :=
  lintegral_const_mul c (by fun_prop)

theorem gaussianMean_mul_const (c : ℝ≥0∞) (hF : Measurable F) :
    gaussianMean m s (fun x => F x * c) = gaussianMean m s F * c :=
  lintegral_mul_const c (by fun_prop)

theorem φₑ_eq_gaussianPDF (hs : 0 < s) (x : ℝ) : φₑ s (x - m) = gaussianPDF m (s ^ 2).toNNReal x := by
  rw [φₑ, φ, normalPDF_def, gaussianPDF, gaussianPDFReal, coe_toNNReal _ (sq_nonneg s), sqrt_mul' _ (sq_nonneg s),
    sqrt_sq hs.le, show -((x - m) / s) ^ 2 / 2 = -(x - m) ^ 2 / (2 * s ^ 2) by ring]
  congr 1
  ring

/-- The mean as an integral against the density. -/
theorem gaussianMean_eq_lintegral (hs : 0 < s) (hF : Measurable F) : gaussianMean m s F = ∫⁻ x, φₑ s (x - m) * F x := by
  rw [gaussianMean, ← lintegral_map hF (by fun_prop), stdNormal_map_eq_gaussianReal,
    gaussianReal_of_var_ne_zero _ (toNNReal_pos.2 (pow_pos hs 2)).ne',
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hF]
  simp only [φₑ_eq_gaussianPDF hs, Pi.mul_apply]

/-- A Gaussian density has integral 1. -/
theorem lintegral_mul_φₑ (hs : 0 < s) (c : ℝ≥0∞) (m : ℝ) : ∫⁻ x, c * φₑ s (x - m) = c := by
  simpa only [gaussianMean_const, mul_comm c] using
    (gaussianMean_eq_lintegral (m := m) hs (measurable_const (a := c))).symm

/-- The convolution of two Gaussian densities whose variances sum to 1. -/
theorem gaussianMean_φₑ {t : ℝ} (hs : 0 < s) (ht : 0 < t) (sum : s ^ 2 + t ^ 2 = 1) (x : ℝ) :
    gaussianMean 0 s (fun w => φₑ t (x - w)) = φₑ 1 x := by
  rw [gaussianMean_eq_lintegral hs (by fun_prop), ← lintegral_mul_φₑ (mul_pos hs ht) (φₑ 1 x) (s ^ 2 * x)]
  refine lintegral_congr fun w => ?_
  have square : -(w / s) ^ 2 / 2 + -((x - w) / t) ^ 2 / 2 = -x ^ 2 / 2 + -((w - s ^ 2 * x) / (s * t)) ^ 2 / 2 := by
    field_simp
    linear_combination (s ^ 2 * x ^ 2 - w ^ 2) * sum
  simp only [φₑ]
  rw [← ENNReal.ofReal_mul (φ_nonneg hs.le _), ← ENNReal.ofReal_mul (φ_nonneg zero_le_one _)]
  simp only [φ, normalPDF_def, sub_zero, div_one, div_div, div_mul_div_comm, ← exp_add]
  rw [square]
  congr 2
  ring

end Bisection
