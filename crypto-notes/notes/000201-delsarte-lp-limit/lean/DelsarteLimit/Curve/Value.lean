import DelsarteLimit.Curve.Series
import DelsarteLimit.Curve.Shape

/-! # The curve has the value 0.3496 at one quarter

The distance `β(k)` is `1/4` at a modulus between `0.87351` and `0.87353`. We find the rate there by integrating
`R' log 2 = K(k') α'` down from `R(1) = 1/2`. On this stretch `K(k')` is very nearly a cubic in `k'²`, and a polynomial
times `α'` has a primitive in closed form. -/

noncomputable section

open Set Real MeasureTheory

namespace DelsarteLimit

variable {k : ℝ}

/-- Equation (7.1), for `α`. -/
theorem hasDerivAt_alpha (hk : k ∈ Ioo 0 1) : HasDerivAt (fun k => alpha k) (k * sineMoment 1 k / 2) k := by
  have inside := hasDerivAt_integral_of_continuous (F' := fun k θ => -k * (sin θ ^ 2 / Δ k θ)) isCompact_Icc
    (Ioo_mem_nhds hk.1 hk.2) (fun y _ => integrable_Δ y)
    (ae_acute.mono fun θ hθ => ⟨Ioo_subset_Icc_self hθ, fun y hy =>
      (hasDerivAt_Δ_modulus (Δ_pos (Ioo_subset_Icc_self hy) hθ)).congr_deriv (by ring)⟩)
    fun y hy θ _ => by
      have := Δ_pos_of_lt (Ioo_subset_Ico_self hy) θ
      fun_prop (disch := positivity)
  simp only [alpha_eq]
  exact ((inside.const_sub 1).div_const 2).congr_deriv (by rw [integral_const_mul, sineMoment]; ring)

/-- Equation (7.1), for `β`. -/
theorem hasDerivAt_beta (hk : k ∈ Ioo 0 1) : HasDerivAt (fun k => beta k) (-sineMoment 1 k / 2) k := by
  have inside := hasDerivAt_integral_of_continuous (F' := fun k θ => cos θ ^ 2 / Δ k θ ^ 3) isCompact_Icc
    (Ioo_mem_nhds hk.1 hk.2) (fun y hy => (integrable_density (Ioo_subset_Icc_self hy)).const_mul y)
    (ae_acute.mono fun θ hθ => ⟨Ioo_subset_Icc_self hθ, fun y hy => by
      have pos := Δ_pos (Ioo_subset_Icc_self hy) hθ
      have := hasDerivAt_Δ_modulus pos
      differentiate
      field_simp
      linear_combination cos θ ^ 2 * Δ_sq (Ioo_subset_Icc_self hy) θ⟩)
    fun y hy θ _ => by
      have := Δ_pos_of_lt (Ioo_subset_Ico_self hy) θ
      fun_prop (disch := positivity)
  refine (((inside.const_sub 1).div_const 2).congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [mean_cos_sq_div_cube (Ioo_subset_Ico_self hk), sineMoment]
  · filter_upwards [Icc_mem_nhds hk.1 hk.2] with y hy
    rw [beta_eq hy, integral_const_mul]

/-- A primitive of `α'` times the first four terms of the series of `2 K(k') / π`. -/
def cubicPrimitive (k : ℝ) : ℝ :=
  (-381 / 256 + 5633 / 26880 * k ^ 2 - 657 / 8960 * k ^ 4 + 25 / 1792 * k ^ 6) * (1 / 2 - alpha k) +
    (-5633 / 13440 * k + 219 / 2240 * k ^ 3 - 15 / 896 * k ^ 5) * (1 / 2 - beta k)

theorem hasDerivAt_cubicPrimitive (hk : k ∈ Ioo 0 1) : HasDerivAt cubicPrimitive
    (k * sineMoment 1 k / 2 * (1 + (1 - k ^ 2) / 4 + 9 / 64 * (1 - k ^ 2) ^ 2 + 25 / 256 * (1 - k ^ 2) ^ 3)) k := by
  have := hasDerivAt_alpha hk
  have := hasDerivAt_beta hk
  unfold cubicPrimitive
  differentiate
  rw [alpha_eq_sineMoment ⟨hk.1.le, hk.2⟩, beta_eq_sineMoment ⟨hk.1.le, hk.2⟩]
  push_cast
  ring

/-- The error of the cubic. -/
theorem complementary_sub_cubic_mem (hk : k ∈ Ioo 0.8735 1) : ∫ ω, 1 / Δ' k ω ∂angle -
    (1 + (1 - k ^ 2) / 4 + 9 / 64 * (1 - k ^ 2) ^ 2 + 25 / 256 * (1 - k ^ 2) ^ 3) ∈ Icc 0 (1 / 3200) := by
  obtain ⟨y₀, y₁⟩ : 0 ≤ 1 - k ^ 2 ∧ 1 - k ^ 2 ≤ 0.237 := by constructor <;> nlinarith [hk.1, hk.2]
  have series := sineMoment_sub_series_mem (k := √(1 - k ^ 2)) 0 3
    ⟨sqrt_nonneg _, (sqrt_lt' one_pos).2 (by linarith)⟩
  simp only [sineMoment, Δ_complementary ⟨by linarith [hk.1], hk.2.le⟩, sq_sqrt y₀, Nat.mul_zero, pow_zero] at series
  generalize 1 - k ^ 2 = y, ∫ ω, 1 / Δ' k ω ∂angle = K at *
  have remainder : y ^ 4 / (1 - y) ≤ 1 / 240 :=
    (div_le_iff₀ (by linarith)).2 (by linarith [pow_le_pow_left₀ y₀ y₁ 4])
  norm_num [Finset.sum_range_succ, wallis, mul_div_assoc] at series
  exact ⟨by linarith [series.1], by linarith [series.2]⟩

/-- The rate, up to the error of the cubic. -/
theorem rate_approx (hk : k ∈ Icc 0.8735 1) : (rate k - 1 / 2) * log 2 - 88 / 105 ∈
    Icc (π / 2 * (cubicPrimitive k - (1 / 2 - alpha k) / 3200) + 1 / 6400) (π / 2 * cubicPrimitive k) := by
  have sub : Icc k 1 ⊆ Icc 0 1 := Icc_subset_Icc (by linarith [hk.1]) le_rfl
  have inside {x : ℝ} (hx : x ∈ Ioo k 1) : x ∈ Ioo 0 1 := ⟨by linarith [hk.1, hx.1], hx.2⟩
  -- Compare the rise with the primitive of the cubic plus a constant `c`.
  have continuous (c : ℝ) : ContinuousOn (fun x => rise x - π / 2 * (cubicPrimitive x + c * alpha x)) (Icc k 1) := by
    have := rise_continuousOn.mono sub
    have := alpha_continuousOn.mono sub
    have := beta_continuousOn.mono sub
    unfold cubicPrimitive
    fun_prop
  have derivative (c x : ℝ) (hx : x ∈ Ioo k 1) : HasDerivAt (fun x => rise x - π / 2 * (cubicPrimitive x + c * alpha x))
      (π / 4 * (x * sineMoment 1 x) * (∫ ω, 1 / Δ' x ω ∂angle -
        (1 + (1 - x ^ 2) / 4 + 9 / 64 * (1 - x ^ 2) ^ 2 + 25 / 256 * (1 - x ^ 2) ^ 3) - c)) x := by
    refine ((hasDerivAt_rise (inside hx)).sub (((hasDerivAt_cubicPrimitive (inside hx)).add
      ((hasDerivAt_alpha (inside hx)).const_mul c)).const_mul _)).congr_deriv ?_
    rw [riseSlope, show ∫ θ, sin θ ^ 2 / Δ x θ ∂angle = sineMoment 1 x from rfl]
    ring
  have weight {x : ℝ} (hx : x ∈ Ioo k 1) : 0 ≤ π / 4 * (x * sineMoment 1 x) :=
    mul_nonneg (by linarith [pi_pos])
      (mul_nonneg (inside hx).1.le (integral_nonneg fun θ => div_nonneg (sq_nonneg _) (Δ_nonneg x θ)))
  have error {x : ℝ} (hx : x ∈ Ioo k 1) := complementary_sub_cubic_mem ⟨hk.1.trans_lt hx.1, hx.2⟩
  have upper := le_of_hasDerivAt_nonneg' hk.2 (continuous 0) (derivative 0)
    fun x hx => mul_nonneg (weight hx) (sub_nonneg.2 (error hx).1)
  have lower := ge_of_hasDerivAt_nonpos' hk.2 (continuous (1 / 3200)) (derivative _)
    fun x hx => mul_nonpos_of_nonneg_of_nonpos (weight hx) (sub_nonpos.2 (error hx).2)
  have rise_eq {x : ℝ} (hx : x ∈ Icc k 1) : rise x = rate x * log 2 :=
    ((eq_div_iff (log_pos one_lt_two).ne').1 (rate_eq (sub hx))).symm
  have last : cubicPrimitive 1 = -176 / 105 * (1 / π) := by rw [cubicPrimitive, alpha_one, beta_one]; ring
  have cancel : π * (1 / π) = 1 := mul_one_div_cancel pi_pos.ne'
  rw [rise_eq ⟨le_rfl, hk.2⟩, rise_eq ⟨hk.2, le_rfl⟩, rate_one, last, alpha_one] at upper lower
  exact ⟨by linarith, by linarith⟩

theorem lt_curve_quarter : 0.34955 < curve (1 / 4) := by
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = (87351 / 100000 : ℚ) := ⟨_, rfl⟩
  obtain ⟨a₀, b₀⟩ := hk ▸ sineMoment_mem_of_series 0 47 (87351 / 100000) 1.3881601 1.3881603 (by decide +kernel)
  obtain ⟨a₁, b₁⟩ := hk ▸ sineMoment_mem_of_series 1 47 (87351 / 100000) 0.8157652 0.8157654 (by decide +kernel)
  norm_num at hk a₀ b₀ a₁ b₁
  have mem : k ∈ Ioo 0 1 := ⟨by linarith, by linarith⟩
  have α := alpha_eq_sineMoment ⟨mem.1.le, mem.2⟩
  have β := beta_eq_sineMoment ⟨mem.1.le, mem.2⟩
  generalize sineMoment 0 k = M₀, sineMoment 1 k = M₁ at *
  have primitive : -0.6000362 ≤ cubicPrimitive k - (1 / 2 - alpha k) / 3200 := by
    rw [cubicPrimitive, α, β, hk]
    linarith
  calc 0.34955 < rate k := lt_of_mul_lt_mul_right (a := log 2) (by
        linarith [(rate_approx (k := k) ⟨by linarith, mem.2.le⟩).1, mul_le_mul_of_nonneg_left primitive pi_pos.le,
          pi_lt_d6, log_two_gt_d9]) (log_pos one_lt_two).le
    _ = curve (beta k) := (curve_beta ⟨mem.1, mem.2.le⟩).symm
    _ ≤ _ := curve_strictAntiOn.antitoneOn (by norm_num) (beta_mem ⟨mem.1, mem.2.le⟩) (by rw [β, hk]; linarith)

theorem curve_quarter_lt : curve (1 / 4) < 0.34965 := by
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = (87353 / 100000 : ℚ) := ⟨_, rfl⟩
  obtain ⟨a₀, b₀⟩ := hk ▸ sineMoment_mem_of_series 0 47 (87353 / 100000) 1.3882023 1.3882025 (by decide +kernel)
  obtain ⟨a₁, b₁⟩ := hk ▸ sineMoment_mem_of_series 1 47 (87353 / 100000) 0.8158018 0.8158020 (by decide +kernel)
  norm_num at hk a₀ b₀ a₁ b₁
  have mem : k ∈ Ioo 0 1 := ⟨by linarith, by linarith⟩
  have α := alpha_eq_sineMoment ⟨mem.1.le, mem.2⟩
  have β := beta_eq_sineMoment ⟨mem.1.le, mem.2⟩
  generalize sineMoment 0 k = M₀, sineMoment 1 k = M₁ at *
  have primitive : cubicPrimitive k ≤ -0.5999 := by
    rw [cubicPrimitive, α, β, hk]
    linarith
  calc curve (1 / 4) ≤ curve (beta k) :=
        curve_strictAntiOn.antitoneOn (beta_mem ⟨mem.1, mem.2.le⟩) (by norm_num) (by rw [β, hk]; linarith)
    _ = rate k := curve_beta ⟨mem.1, mem.2.le⟩
    _ < 0.34965 := lt_of_mul_lt_mul_right (a := log 2) (by
        linarith [(rate_approx (k := k) ⟨by linarith, mem.2.le⟩).2, mul_le_mul_of_nonneg_left primitive pi_pos.le,
          pi_gt_d6, log_two_lt_d9]) (log_pos one_lt_two).le

theorem at_a_quarter : AtAQuarter := abs_lt.2 ⟨by linarith [lt_curve_quarter], by linarith [curve_quarter_lt]⟩

end DelsarteLimit
