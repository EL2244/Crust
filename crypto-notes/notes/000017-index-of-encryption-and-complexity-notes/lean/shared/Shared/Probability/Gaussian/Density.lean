import Shared.Probability.Gaussian.Definitions
import Shared.Probability.Measure.Calculus

/-!
# The normal density

Bounds on the standard normal density, and the other normal laws as images of the standard one.
-/

noncomputable section

open Set Filter Topology MeasureTheory Real
open ProbabilityTheory hiding stdGaussian
open ENNReal (ofReal)

/-! ## The Gaussian integral -/

theorem integrable_exp_neg_sq_div_two : Integrable fun x : ℝ => exp (-x ^ 2 / 2) :=
  (integrable_exp_neg_mul_sq one_half_pos).congr (ae_of_all _ fun x => congrArg exp (by ring))

theorem tendsto_exp_neg_sq_div_two : Tendsto (fun x : ℝ => exp (-x ^ 2 / 2)) atTop (𝓝 0) := by
  refine squeeze_zero (g := fun x => exp 1 * exp (-x)) (fun _ => (exp_pos _).le) (fun x => ?_)
    (by simpa using tendsto_exp_neg_atTop_nhds_zero.const_mul (exp 1))
  rw [← exp_add]
  exact exp_le_exp.2 (by linarith [sq_nonneg (x - 1)])

/-- The Gaussian integral. -/
theorem integral_exp_neg_sq_div_two : ∫ x : ℝ, exp (-x ^ 2 / 2) = √(2 * π) := by
  rw [show 2 * π = π / (1 / 2) by ring, ← integral_gaussian]
  exact integral_congr_ae (ae_of_all _ fun x => congrArg exp (by ring))

/-! ## The standard normal density -/

theorem sqrt_two_pi_pos : 0 < √(2 * π) := sqrt_pos.2 two_pi_pos

theorem two_le_sqrt_two_pi : 2 ≤ √(2 * π) := (le_sqrt' two_pos).2 (by linarith [two_le_pi])

theorem normalPDF_pos (x : ℝ) : 0 < normalPDF x := gaussianPDFReal_pos 0 1 x one_ne_zero

theorem normalPDF_le (x : ℝ) : normalPDF x ≤ 1 / √(2 * π) := by
  rw [normalPDF_def]
  exact div_le_div_of_nonneg_right (exp_le_one_iff.2 (by linarith [sq_nonneg x])) sqrt_two_pi_pos.le

theorem normalPDF_le_half (x : ℝ) : normalPDF x ≤ 1 / 2 :=
  (normalPDF_le x).trans (one_div_le_one_div_of_le two_pos two_le_sqrt_two_pi)

@[simp] theorem normalPDF_neg (x : ℝ) : normalPDF (-x) = normalPDF x := by simp only [normalPDF_def, neg_sq]

theorem normalPDF_sub (x m : ℝ) : normalPDF (x - m) = normalPDF x * exp (m * x - m ^ 2 / 2) := by
  rw [normalPDF_def, normalPDF_def, div_mul_eq_mul_div, ← exp_add]
  congr 2
  ring

@[fun_prop] theorem continuous_normalPDF : Continuous normalPDF := by
  rw [funext normalPDF_def]
  fun_prop

@[fun_prop] theorem measurable_normalPDF : Measurable normalPDF := continuous_normalPDF.measurable

theorem hasDerivAt_normalPDF (x : ℝ) : HasDerivAt normalPDF (-x * normalPDF x) x := by
  rw [funext normalPDF_def]
  exact (((hasDerivAt_pow 2 x).fun_neg.div_const 2).exp.div_const _).congr_deriv (by push_cast; ring)

theorem tendsto_normalPDF_atTop : Tendsto normalPDF atTop (𝓝 0) := by
  simpa only [zero_div, ← normalPDF_def] using tendsto_exp_neg_sq_div_two.div_const (√(2 * π))

theorem integrable_normalPDF : Integrable normalPDF := integrable_gaussianPDFReal 0 1

@[simp] theorem integral_normalPDF : ∫ x, normalPDF x = 1 := integral_gaussianPDFReal_eq_one 0 one_ne_zero

theorem stdNormal_eq_withDensity : stdNormal = volume.withDensity fun x => ofReal (normalPDF x) :=
  gaussianReal_of_var_ne_zero 0 one_ne_zero

variable {f : ℝ → ℝ} {σ : ℝ}

theorem integral_stdNormal (_ : Measurable f) : ∫ x, f x ∂stdNormal = ∫ x, normalPDF x * f x :=
  integral_gaussianReal_eq_integral_smul one_ne_zero

theorem integrable_stdNormal_iff (_ : Measurable f) : Integrable f stdNormal ↔ Integrable fun x => normalPDF x * f x := by
  rw [stdNormal_eq_withDensity, integrable_withDensity_iff (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (normalPDF_pos _).le, mul_comm]

theorem stdNormal_real_apply {s : Set ℝ} (hs : MeasurableSet s) : stdNormal.real s = ∫ x, s.indicator normalPDF x := by
  rw [integral_indicator hs, measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero]
  exact ENNReal.toReal_ofReal (integral_nonneg fun x => (normalPDF_pos x).le)

/-! ## Other means and variances -/

@[simp] theorem stdNormal_map_neg : stdNormal.map (fun z => -z) = stdNormal := by
  rw [gaussianReal_map_neg, neg_zero]

theorem stdNormal_map_eq_gaussianReal (m σ : ℝ) : stdNormal.map (fun z => m + σ * z) = gaussianReal m (σ ^ 2).toNNReal := by
  change stdNormal.map ((m + ·) ∘ (σ * ·)) = _
  rw [← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul, gaussianReal_map_const_add, mul_zero, zero_add,
    mul_one, toNNReal_of_nonneg (sq_nonneg σ)]

/-- A normal law with a real variance, as an image of the standard one. -/
theorem gaussianReal_toNNReal (m v : ℝ) : gaussianReal m v.toNNReal = stdNormal.map fun z => m + √v * z := by
  rw [stdNormal_map_eq_gaussianReal]
  rcases le_total 0 v with h | h
  · rw [sq_sqrt h]
  · simp [sqrt_eq_zero_of_nonpos h, toNNReal_of_nonpos h]

/-- The density of a shifted Gaussian with respect to the unshifted one. -/
theorem stdNormal_map_add (m : ℝ) :
    stdNormal.map (fun z => m + z) = stdNormal.withDensity fun x => ofReal (exp (m * x - m ^ 2 / 2)) := by
  rw [gaussianReal_map_const_add, gaussianReal_of_var_ne_zero (0 + m) one_ne_zero, stdNormal_eq_withDensity,
    ← withDensity_mul _ (by fun_prop) (by fun_prop)]
  refine congrArg _ (funext fun x => ?_)
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul (normalPDF_pos x).le, ← normalPDF_sub]
  exact congrArg ofReal (gaussianPDFReal_sub x m).symm

theorem gaussianWeight_eq (σ x : ℝ) : gaussianWeight σ x = exp (-(σ⁻¹ * x) ^ 2 / 2) := congrArg exp (by ring)

theorem integrable_gaussianWeight (hσ : σ ≠ 0) : Integrable (gaussianWeight σ) :=
  funext (gaussianWeight_eq σ) ▸ integrable_exp_neg_sq_div_two.comp_mul_left' (inv_ne_zero hσ)

theorem integral_gaussianWeight (hσ : 0 < σ) : ∫ x, gaussianWeight σ x = σ * √(2 * π) := by
  have h := Measure.integral_comp_inv_mul_left (fun x => exp (-x ^ 2 / 2)) σ
  rw [integral_exp_neg_sq_div_two, abs_of_pos hσ] at h
  simpa only [gaussianWeight_eq, smul_eq_mul] using h
