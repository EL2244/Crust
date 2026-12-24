import DelsarteLimit.Curve.Average
import DelsarteLimit.Curve.Potential

/-! # The sheet rises by `R log 2` (Proposition 7.1, last part)

As functions of the modulus, the rise and `R log 2` both vanish at `0`, and they have the same derivative. -/

noncomputable section

open Set Real MeasureTheory

namespace DelsarteLimit

variable {k ω : ℝ} {V : ℝ → ℝ}

/-- The integrand in the definition of the rate is `π` times the derivative of the rise. -/
theorem riseSlope_eq (hk : k ∈ Ioo 0 1) :
    ellipticK √(1 - k ^ 2) * (ellipticK k - ellipticE k) / k = π * riseSlope k := by
  have hk' : k ∈ Ico 0 1 := ⟨hk.1.le, hk.2⟩
  have difference : ∫ θ, 1 / Δ k θ ∂angle - ∫ θ, Δ k θ ∂angle = k ^ 2 * ∫ θ, sin θ ^ 2 / Δ k θ ∂angle := by
    rw [← integral_const_mul, ← integral_sub (integrable_div_Δ hk' continuous_const) (integrable_Δ k)]
    refine mean_congr fun θ _ => ?_
    have := Δ_pos_of_lt hk' θ
    field_simp
    linarith [Δ_sq (Ioo_subset_Icc_self hk) θ]
  rw [ellipticK_eq, ellipticK_eq, ellipticE_eq, ← mul_sub, difference, riseSlope, div_eq_iff hk.1.ne']
  simp only [Δ_complementary (Ioo_subset_Icc_self hk)]
  ring

theorem rise_zero : rise 0 = 0 := by
  unfold rise riseKernel
  simp

theorem rate_eq (hk : k ∈ Icc 0 1) : rate k = rise k / log 2 := by
  have sub : Ioo 0 k ⊆ Ioo 0 1 := Ioo_subset_Ioo_right hk.2
  have cont := (rise_continuousOn.mono (Icc_subset_Icc_right hk.2)).const_mul π
  have hd (x) (hx : x ∈ Ioo 0 k) := ((hasDerivAt_rise (sub hx)).const_mul π).congr_deriv (riseSlope_eq (sub hx)).symm
  -- The integral is improper at both ends, but its integrand is positive.
  have int := intervalIntegral.integrableOn_deriv_of_nonneg cont hd
    fun x hx => (mul_pos pi_pos (riseSlope_pos (sub hx))).le.trans (riseSlope_eq (sub hx)).ge
  rw [rate, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hk.1 cont hd
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hk.1).2 int), rise_zero, mul_zero, sub_zero,
    mul_div_mul_left _ _ pi_ne_zero]

theorem rate_zero : rate 0 = 0 := by simp [rate]

theorem rate_continuousOn : ContinuousOn rate (Icc 0 1) := (rise_continuousOn.div_const _).congr fun _ => rate_eq

theorem rate_strictMonoOn : StrictMonoOn rate (Icc 0 1) := fun k hk l hl h => by
  have sub : Ioo k l ⊆ Ioo 0 1 := fun x hx => ⟨hk.1.trans_lt hx.1, hx.2.trans_le hl.2⟩
  rw [rate_eq hk, rate_eq hl]
  exact div_lt_div_of_pos_right (lt_of_hasDerivAt_pos' h (rise_continuousOn.mono (Icc_subset_Icc hk.1 hl.2))
    (fun x hx => hasDerivAt_rise (sub hx)) fun x hx => riseSlope_pos (sub hx)) (log_pos one_lt_two)

theorem rate_pos (hk : k ∈ Ioc 0 1) : 0 < rate k :=
  rate_zero.symm.trans_lt (rate_strictMonoOn ⟨le_rfl, zero_le_one⟩ ⟨hk.1.le, hk.2⟩ hk.1)

/-! ## The substitution `q = cos ω / (1 + sin ω)` -/

/-- The point of the real axis that belongs to the angle `ω`. -/
def axisPoint (ω : ℝ) : ℝ := cos ω / (1 + sin ω)

theorem one_add_sin_pos (h : ω ∈ Icc 0 (π / 2)) : 0 < 1 + sin ω := by
  linarith [sin_nonneg_of_nonneg_of_le_pi h.1 (by linarith [h.2, pi_pos])]

theorem hasDerivAt_axisPoint (h : ω ∈ Icc 0 (π / 2)) : HasDerivAt axisPoint (-(1 + sin ω)⁻¹) ω := by
  have := one_add_sin_pos h
  unfold axisPoint
  differentiate
  field_simp
  linarith [sin_sq_add_cos_sq ω]

/-- The inner mean of the rise is the slope of the sheet, times the factor that the substitution brings. -/
theorem mean_riseKernel (hk : k ∈ Icc 0 1) (hω : ω ∈ acute) :
    ∫ θ, riseKernel k ω θ ∂angle = 2 * (realSlope k (axisPoint ω) * (1 + sin ω)⁻¹) := by
  have pos := one_add_sin_pos (Ioo_subset_Icc_self hω)
  have one_sub : 1 - axisPoint ω ^ 2 = 2 * sin ω / (1 + sin ω) := by
    rw [axisPoint, div_pow, cos_sq']
    field_simp
    ring
  have root : √(4 * axisPoint ω ^ 2 + k ^ 2 * (1 - axisPoint ω ^ 2) ^ 2) = 2 * Δ' k ω / (1 + sin ω) := by
    rw [← sqrt_sq (div_nonneg (mul_nonneg zero_le_two (hk.1.trans (le_Δ' hk ω))) pos.le), one_sub, axisPoint]
    congr 1
    simp only [div_pow, mul_pow, Δ'_sq]
    ring
  rw [realSlope, root, integral_law k (by fun_prop), ← integral_const_mul, ← integral_mul_const, ← integral_const_mul]
  refine mean_congr fun θ hθ => ?_
  have := riseKernel_denominator_pos hk hω hθ
  rw [riseKernel, show 2 * Δ' k ω / (1 + sin ω) + 2 * axisPoint ω * Δ k θ =
    2 * (Δ' k ω + cos ω * Δ k θ) / (1 + sin ω) by rw [axisPoint]; ring]
  generalize Δ' k ω + cos ω * Δ k θ = d at this
  generalize cos θ ^ 2 / Δ k θ = c
  field_simp

/-- The slope of the sheet integrates to `R log 2`. -/
theorem integral_realSlope (hk : k ∈ Icc 0 1) : ∫ q in 0..1, realSlope k q = rate k * log 2 := by
  have mem {ω} (h : ω ∈ uIcc 0 (π / 2)) : ω ∈ Icc 0 (π / 2) := uIcc_of_le pi_div_two_pos.le ▸ h
  have substitution := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos (g := realSlope k)
    (HasDerivAt.continuousOn fun _ h => hasDerivAt_axisPoint (mem h))
    (fun _ h => hasDerivAt_axisPoint (mem (Ioo_subset_Icc_self h)))
    fun _ h => neg_nonpos.2 (inv_pos.2 (one_add_sin_pos (mem (Ioo_subset_Icc_self h)))).le
  rw [show axisPoint 0 = 1 by simp [axisPoint], show axisPoint (π / 2) = 0 by simp [axisPoint],
    intervalIntegral.integral_symm 0 1] at substitution
  simp only [Function.comp_apply, mul_neg, intervalIntegral.integral_neg, neg_inj] at substitution
  rw [rate_eq hk, div_mul_cancel₀ _ (log_pos one_lt_two).ne', rise, integral_prod _ (integrable_riseKernel hk),
    mean_congr fun _ => mean_riseKernel hk, integral_const_mul, mean_eq, substitution]
  field_simp
  ring

theorem intervalIntegrable_realSlope (hk : k ∈ Ioc 0 1) : IntervalIntegrable (realSlope k) volume 0 1 :=
  intervalIntegral.intervalIntegrable_of_integral_ne_zero <|
    (integral_realSlope (Ioc_subset_Icc_self hk)).trans_ne (mul_pos (rate_pos hk) (log_pos one_lt_two)).ne'

/-- A primitive of `φ'` rises by `R log 2` from `0` to `1`. -/
theorem sub_eq_rate (hk : k ∈ Ioc 0 1) (hV : ContinuousOn V (Icc 0 1))
    (hd : ∀ q ∈ Ioo 0 1, HasDerivAt V (realSlope k q) q) : V 1 - V 0 = rate k * log 2 := by
  rw [← integral_realSlope (Ioc_subset_Icc_self hk),
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hV hd (intervalIntegrable_realSlope hk)]

end DelsarteLimit
