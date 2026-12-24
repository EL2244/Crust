import DelsarteLimit.Curve.Rate

/-! # Both edges reach beyond the Elias–Bassalygo distance (Lemma 13.2)

For the inner edge the paper applies the Cauchy–Schwarz inequality at `q = 0` and then quotes the first MRRW bound. We
apply the same inequality at every real `q`. It shows that the sheet rises more slowly than an elementary function,
whose total rise is the required entropy. -/

noncomputable section

open Set Real MeasureTheory

namespace DelsarteLimit

variable {k q : ℝ}

theorem topWeight_mem (hk : k ∈ Ioc 0 1) : topWeight k ∈ Ioc 0 (1 / 2) :=
  have ⟨pos, le⟩ := average_inv_add_mem hk (sqrt_nonneg (1 - k ^ 2))
  ⟨half_pos pos, div_le_div_of_nonneg_right le zero_le_two⟩

/-- The formula for `J₁` in Section 7.1. -/
theorem topWeight_eq (hk : k ∈ Ioc 0 1) : topWeight k = 1 / 2 - √(1 - k ^ 2) * ellipticK k / π := by
  have hk' := Ioc_subset_Icc_self hk
  have l_sq : √(1 - k ^ 2) ^ 2 = 1 - k ^ 2 := sq_sqrt (sub_nonneg.2 (pow_le_one₀ hk.1.le hk.2))
  have l0 := sqrt_nonneg (1 - k ^ 2)
  have bounded : Integrable (fun θ => √(1 - k ^ 2) * (1 / Δ k θ)) angle :=
    .of_bound (Measurable.aestronglyMeasurable (by fun_prop)) 1 (ae_acute.mono fun θ hθ => by
      have := Δ_pos hk' hθ
      rw [norm_of_nonneg (by positivity), mul_one_div]
      exact (div_le_one this).2 (sqrt_le_Δ k θ))
  rw [topWeight, integral_law k (by fun_prop), ← integral_const_mul,
    mean_congr (g := fun θ => 1 - √(1 - k ^ 2) * (1 / Δ k θ)) fun θ hθ => ?_,
    integral_sub (integrable_const 1) bounded, integral_const_mul, ellipticK_eq]
  · simp only [integral_const, probReal_univ, smul_eq_mul]
    field_simp
  · have := Δ_pos hk' hθ
    have square := Δ_sq hk' θ
    generalize √(1 - k ^ 2) = l at *
    field_simp
    rw [cos_sq']
    linarith

/-- The Cauchy–Schwarz inequality. As `q → 0` this becomes the paper's `b² ≤ 2 J₁`. -/
theorem realSlope_sq_le (hk : k ∈ Ioc 0 1) (hq : q ∈ Ioo 0 1) :
    realSlope k q ^ 2 ≤ 2 * topWeight k - 2 * q * realSlope k q := by
  have k0 := hk.1
  have q0 := hq.1
  have l0 := sqrt_nonneg (1 - k ^ 2)
  have l_le : ∀ᵐ d ∂law k, √(1 - k ^ 2) ≤ d :=
    (ae_map_iff (by fun_prop) measurableSet_Ici).2 (.of_forall (sqrt_le_Δ k))
  have l_sq : √(1 - k ^ 2) ^ 2 = 1 - k ^ 2 := sq_sqrt (sub_nonneg.2 (pow_le_one₀ k0.le hk.2))
  have M0 : 0 < √(4 * q ^ 2 + k ^ 2 * (1 - q ^ 2) ^ 2) := sqrt_pos.2 (by positivity)
  have M_sq := sq_sqrt (sqrt_pos.1 M0).le
  unfold realSlope topWeight
  generalize √(4 * q ^ 2 + k ^ 2 * (1 - q ^ 2) ^ 2) = M at *
  generalize √(1 - k ^ 2) = l at *
  have product : k ^ 2 ≤ (M - 2 * q * l) * (M + 2 * q * l) := by
    rw [show (M - 2 * q * l) * (M + 2 * q * l) = k ^ 2 + k ^ 2 * (2 * q ^ 2 + q ^ 4) by
      linear_combination M_sq - 4 * q ^ 2 * l_sq]
    exact le_add_of_nonneg_right (by positivity)
  have gap : 0 < M - 2 * q * l := pos_of_mul_pos_left ((pow_pos k0 2).trans_le product) (by positivity)
  have top := integrable_inv_add hk l0
  have slope : Integrable (fun d => 2 * q * (1 / (M + 2 * q * d))) (law k) := .const_mul
    (integrable_law hk (continuousOn_const.div₀ (by fun_prop) fun d hd => by have := hd.1; positivity)) _
  -- The right side is the average of a positive function. We pair that function with `2 d / k²`, whose average is `1`.
  have key := norm_integral_sq_le (u := fun d => 1 / (M + 2 * q * d)) (g := fun d => 2 / k ^ 2 * d) (top.sub slope)
    (integrable_law hk (by fun_prop)) ?_
  · rw [integral_sub' top slope, integral_const_mul, integral_const_mul, average_id hk, norm_eq_abs, sq_abs,
      show 2 / k ^ 2 * (k ^ 2 / 2) = 1 by field_simp] at key
    linarith
  -- It remains to check the inequality at each `d`.
  filter_upwards [ae_law hk, l_le] with d ⟨d0, _⟩ l_le
  rw [Pi.sub_apply, show (d + l)⁻¹ - 2 * q * (1 / (M + 2 * q * d)) = (M - 2 * q * l) / ((d + l) * (M + 2 * q * d)) by
    field_simp; ring, norm_eq_abs, sq_abs]
  generalize M - 2 * q * l = g at *
  have le : k ^ 2 * (d + l) ≤ g * (M + 2 * q * d) * (2 * d) :=
    mul_le_mul (product.trans (by gcongr)) (by linarith) (by positivity) (by positivity)
  refine ⟨by positivity, ?_⟩
  field_simp
  linarith

/-- The sheet rises more slowly than the function `log (W + q) - r log (W + r q)`, where `W = √(1 - r² + r² q²)`. -/
theorem realSlope_lt {r : ℝ} (hk : k ∈ Ioc 0 1) (hr : 1 - r ^ 2 = 2 * topWeight k) (hq : q ∈ Ioo 0 1) :
    realSlope k q < (1 - r ^ 2) / (√(1 - r ^ 2 + r ^ 2 * q ^ 2) + q) := by
  have B0 : 0 < 1 - r ^ 2 := by linarith [(topWeight_mem hk).1]
  have q0 := hq.1
  have le := realSlope_sq_le hk hq
  rw [← hr] at le
  generalize realSlope k q = s at *
  have pos := add_pos_of_nonneg_of_pos (sqrt_nonneg (1 - r ^ 2 + r ^ 2 * q ^ 2)) q0
  rcases le_or_gt s 0 with s0 | s0
  · exact s0.trans_lt (div_pos B0 pos)
  rw [lt_div_iff₀ pos, mul_add, ← lt_sub_iff_add_lt]
  refine lt_of_pow_lt_pow_left₀ 2 (by linarith [sq_nonneg s, mul_pos s0 q0]) ?_
  rw [mul_pow, sq_sqrt (add_nonneg B0.le (by positivity))]
  linarith [mul_le_mul_of_nonneg_left le B0.le, mul_pos B0 (pow_pos (mul_pos s0 q0) 2)]

/-- A function that is steeper than the sheet all along the real axis rises by more than `R log 2`. -/
theorem rate_lt_of_realSlope_lt {V v : ℝ → ℝ} (hk : k ∈ Ioc 0 1) (hV : ∀ q ∈ Icc 0 1, HasDerivAt V (v q) q)
    (hv : ContinuousOn v (Icc 0 1)) (steeper : ∀ q ∈ Ioo 0 1, realSlope k q < v q) : rate k * log 2 < V 1 - V 0 := by
  have int := hv.intervalIntegrable_of_Icc (μ := volume) zero_le_one
  rw [← integral_realSlope (Ioc_subset_Icc_self hk), ← sub_pos,
    ← intervalIntegral.integral_eq_sub_of_hasDerivAt (by rwa [uIcc_of_le zero_le_one]) int,
    ← intervalIntegral.integral_sub int (intervalIntegrable_realSlope hk)]
  exact intervalIntegral.intervalIntegral_pos_of_pos_on (int.sub (intervalIntegrable_realSlope hk))
    (fun q hq => sub_pos.2 (steeper q hq)) one_pos

/-- The rate is below the entropy of the `ρ` with `2 ρ (1 - ρ) = J₁`. -/
theorem rate_lt_binEntropy {r : ℝ} (hk : k ∈ Ioc 0 1) (r0 : 0 ≤ r) (hr : 1 - r ^ 2 = 2 * topWeight k) :
    rate k < binEntropy ((1 - r) / 2) / log 2 := by
  have B0 : 0 < 1 - r ^ 2 := by linarith [(topWeight_mem hk).1]
  have r1 : 0 < 1 - r := by nlinarith
  obtain ⟨W, hW⟩ : ∃ W : ℝ → ℝ, W = fun q => √(1 - r ^ 2 + r ^ 2 * q ^ 2) := ⟨_, rfl⟩
  have W0 (q : ℝ) : 0 < W q := hW ▸ sqrt_pos.2 (add_pos_of_pos_of_nonneg B0 (by positivity))
  have dW (q : ℝ) : HasDerivAt (fun q => W q) (r ^ 2 * q / W q) q := by
    have := (add_pos_of_pos_of_nonneg B0 (by positivity : 0 ≤ r ^ 2 * q ^ 2)).ne'
    simp only [hW]
    differentiate
    norm_num
    ring
  have dV (q : ℝ) (hq : 0 ≤ q) :
      HasDerivAt (fun q => log (W q + q) - r * log (W q + r * q)) ((1 - r ^ 2) / (W q + q)) q := by
    have := W0 q
    have := dW q
    differentiate
    field_simp
    ring
  have cv : ContinuousOn (fun q => (1 - r ^ 2) / (W q + q)) (Icc 0 1) :=
    continuousOn_const.div₀ (by rw [hW]; fun_prop) fun q hq => (add_pos_of_pos_of_nonneg (W0 q) hq.1).ne'
  have compare := rate_lt_of_realSlope_lt hk (fun q hq => dV q hq.1) cv fun q hq => hW ▸ realSlope_lt hk hr hq
  -- It remains to evaluate the elementary function at the two ends.
  have at_one : W 1 = 1 := by simp [hW]
  have at_zero : log (W 0) = (log (1 - r) + log (1 + r)) / 2 := by
    rw [← log_mul r1.ne' (by positivity), ← log_sqrt (mul_nonneg r1.le (by positivity)), hW]
    exact congrArg (fun x => log √x) (by ring)
  simp only [at_one, mul_zero, add_zero, at_zero, mul_one, one_add_one_eq_two] at compare
  refine ((lt_div_iff₀ (log_pos one_lt_two)).2 compare).trans_eq ?_
  rw [binEntropy, log_inv, log_inv, show 1 - (1 - r) / 2 = (1 + r) / 2 by ring, log_div r1.ne' two_ne_zero,
    log_div (by positivity) two_ne_zero]
  ring

/-- The inner edge ends at the weight `J₁`. -/
theorem beyondElias_topWeight (hk : k ∈ Ioc 0 1) : BeyondElias (1 - rate k) (topWeight k) := by
  obtain ⟨pos, le⟩ := topWeight_mem hk
  obtain ⟨r, r0, hr⟩ : ∃ r, 0 ≤ r ∧ r ^ 2 = 1 - 2 * topWeight k := ⟨_, sqrt_nonneg _, sq_sqrt (by linarith)⟩
  exact ⟨(1 - r) / 2, ⟨by nlinarith, by linarith⟩, by linarith, by linarith [rate_lt_binEntropy hk r0 (by linarith)]⟩

/-- The outer edge ends at the weight `1/2`. -/
theorem beyondElias_half (hk : k ∈ Ioc 0 1) : BeyondElias (rate k) (1 / 2) := by
  refine ⟨1 / 2, ⟨by norm_num, le_rfl⟩, by norm_num, ?_⟩
  rw [one_div, binEntropy_two_inv, div_self (log_pos one_lt_two).ne']
  linarith [rate_pos hk]

end DelsarteLimit
