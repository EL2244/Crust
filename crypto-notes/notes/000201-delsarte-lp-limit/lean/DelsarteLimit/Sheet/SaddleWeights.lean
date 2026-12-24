import DelsarteLimit.Sheet.RealGradient

/-! # The saddle weights `J` and `(1 - S) / 2` on the real axis (the fourth part of Proposition 7.1)

From `q = 0` to `q = 1`, `J` rises from `0` to `α` and `(1 - S) / 2` falls from `β` to `0`. So each saddle weight rises
towards its own edge. We also show that its maximum there is nondegenerate. -/

noncomputable section

open Set Real MeasureTheory

namespace DelsarteLimit.Construction

/-- The weight whose term has a critical point at `x`. -/
def saddleWeight (k : ℝ) : Edge → ℝ → ℝ
  | .inner, x => x * realSlope k x
  | .outer, x => (1 - (x + (1 - x ^ 2) * realSlope k x)) / 2

/-- The derivative of the saddle weight. -/
def saddleWeight' (k : ℝ) : Edge → ℝ → ℝ
  | .inner, x => realSlope k x - x * curvature k x
  | .outer, x => -(1 - 2 * x * realSlope k x - (1 - x ^ 2) * curvature k x) / 2

variable {k x : ℝ}

theorem hasDerivAt_saddleWeight (hk : k ∈ Ioc 0 1) (hx : 0 ≤ x) (e : Edge) :
    HasDerivAt (saddleWeight k e) (saddleWeight' k e x) x := by
  have := hasDerivAt_realSlope hk hx
  unfold saddleWeight saddleWeight'
  cases e <;> dsimp only <;> differentiate <;> ring

/-! ## The inner edge -/

/-- The derivative of `J` is `1 - x⁴` times a positive function. -/
theorem saddleWeight'_inner (hk : k ∈ Ioc 0 1) (hx : 0 ≤ x) :
    saddleWeight' k .inner x = k ^ 2 * (1 - x ^ 4) / M k x * ∫ d, 1 / (M k x + 2 * x * d) ^ 2 ∂law k := by
  rw [saddleWeight', realSlope_eq, curvature, ← integral_const_mul, ← integral_const_mul,
    ← integral_sub (integrable_real hk hx) ((integrable_real_sq hk hx (by fun_prop)).const_mul x)]
  refine average_congr hk fun d hd => ?_
  have := M_add_pos hk hx hd.1.le
  have := M_pos hk x
  have : k ^ 2 * (1 - x ^ 4) / M k x = M k x - x * M' k x := by
    rw [M']
    field_simp
    linear_combination -M_sq k x
  rw [this]
  field_simp
  ring

theorem saddleWeight'_inner_pos (hk : k ∈ Ioc 0 1) (hx : x ∈ Ico 0 1) : 0 < saddleWeight' k .inner x := by
  rw [saddleWeight'_inner hk hx.1]
  exact mul_pos (div_pos (mul_pos (pow_pos hk.1 2) (sub_pos.2 (pow_lt_one₀ hx.1 hx.2 (by norm_num)))) (M_pos hk x))
    (average_pos hk (integrable_real_sq hk hx.1 continuous_const) fun d hd =>
      one_div_pos.2 (pow_pos (M_add_pos hk hx.1 hd.1.le) 2))

/-- The integrand of `J` at `x` falls short of that at `1` by a multiple of `(x - 1)²`. -/
private theorem integrand_add_le (hk : k ∈ Ioc 0 1) (hx : x ∈ Icc 0 1) {d : ℝ} (hd : d ∈ Ioc 0 1) :
    x * (1 / (M k x + 2 * x * d)) + k ^ 2 / 64 * (x - 1) ^ 2 ≤ 1 / 2 * (d + 1)⁻¹ := by
  have two := M_le hk hx
  have := hd.1
  have pos := M_add_pos hk hx.1 hd.1.le
  have difference : 1 / 2 * (d + 1)⁻¹ - x * (1 / (M k x + 2 * x * d)) =
      (M k x - 2 * x) / (2 * (d + 1) * (M k x + 2 * x * d)) := by
    generalize hD : M k x + 2 * x * d = D at pos
    field_simp
    linarith
  have numerator : k ^ 2 * (x - 1) ^ 2 ≤ 4 * (M k x - 2 * x) := by
    have le : 2 * x ≤ M k x := le_sqrt_of_sq_le (by linarith [sq_nonneg (k * (1 - x ^ 2))])
    have := hx.1
    have : 0 ≤ k ^ 2 * (x - 1) ^ 2 * (2 * x + x ^ 2) := by positivity
    linarith [M_sq k x, mul_le_mul_of_nonneg_left (show M k x + 2 * x ≤ 4 by linarith [hx.2]) (sub_nonneg.2 le)]
  have denominator : 2 * (d + 1) * (M k x + 2 * x * d) ≤ 4 * 4 :=
    mul_le_mul (by linarith [hd.2]) (by linarith [mul_le_one₀ hx.2 hd.1.le hd.2]) pos.le (by norm_num)
  rw [← le_sub_iff_add_le', difference, le_div_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left denominator (show 0 ≤ k ^ 2 / 64 * (x - 1) ^ 2 by positivity)]

/-- The maximum of `J` at the inner edge is nondegenerate. -/
theorem saddleWeight_inner_le (hk : k ∈ Ioc 0 1) :
    ∃ c > 0, ∀ x ∈ Icc (0 : ℝ) 1, saddleWeight k .inner x ≤ alpha k - c * (x - 1) ^ 2 := by
  have b : 0 < 1 - 2 * beta k := S_self hk ▸ S_pos hk hk.1
  have := hk.1
  refine ⟨k ^ 2 / 64 * (k * (1 - 2 * beta k)), by positivity, fun x hx => ?_⟩
  have constant : Integrable (fun _ => k ^ 2 / 64 * (x - 1) ^ 2) (law k) := integrable_law hk continuousOn_const
  have int := (integrable_real hk hx.1).const_mul x
  have averaged := integral_mono_ae (int.add constant) ((integrable_inv_add hk zero_le_one).const_mul (1 / 2))
    ((ae_law hk).mono fun _ => integrand_add_le hk hx)
  rw [integral_add' int constant, average_const hk, integral_const_mul, integral_const_mul, ← realSlope_eq] at averaged
  rw [saddleWeight, ← J_one hk, J]
  linarith

/-- The point `t` is less than `1`, because `J ≤ α`, `φ' ≤ b` and `α + b < 1`. -/
theorem one_add_mul_realSlope_lt (hk : k ∈ Ioc 0 1) (hx : x ∈ Icc 0 1) : (1 + x) * realSlope k x < 1 := by
  obtain ⟨c, hc, le⟩ := saddleWeight_inner_le hk
  have first : x * realSlope k x ≤ _ := le x hx
  have second := integral_mono_ae (integrable_real hk hx.1) (integrable_law hk (continuousOn_const (c := 1 / k))) <|
    (ae_law hk).mono fun d hd => one_div_le_one_div_of_le hk.1 (by linarith [le_M hk x, mul_nonneg hx.1 hd.1.le])
  rw [← realSlope_eq, average_const hk, one_div, inv_mul_cancel_left₀ hk.1.ne'] at second
  linarith [one_sub_two_beta_le hk, alpha_le hk, hk.2, (pow_le_one₀ hk.1.le hk.2 : k ^ 2 ≤ 1),
    mul_nonneg hc.le (sq_nonneg (x - 1))]

/-! ## The outer edge -/

/-- On the real axis, `q + (1 - q²) φ'` is the increasing function `S` of `m`. -/
theorem saddleWeight_outer_eq (hk : k ∈ Ioc 0 1) (hx : x ∈ Ioo 0 1) :
    saddleWeight k .outer x = (1 - S k (M k x / (1 - x ^ 2))) / 2 := by
  have pos : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  -- Pass to the paper's variables `m` and `p`.
  obtain ⟨m, hm⟩ : ∃ m, M k x = (1 - x ^ 2) * m := ⟨M k x / (1 - x ^ 2), by field_simp⟩
  obtain ⟨p, hp⟩ : ∃ p, p = 2 * x / (1 - x ^ 2) := ⟨_, rfl⟩
  have m₀ : 0 < m := pos_of_mul_pos_right (hm ▸ M_pos hk x) pos.le
  have p₀ : 0 < p := hp ▸ div_pos (by linarith [hx.1]) pos
  have square : k ^ 2 - m ^ 2 = -p ^ 2 := by
    have := M_sq k x
    rw [hm] at this
    rw [hp]
    field_simp
    linear_combination -this
  have lt : p < m := lt_of_pow_lt_pow_left₀ 2 m₀.le (by linarith [pow_pos hk.1 2])
  -- Write `1 / (m + p d)` as `(m - p d) / (m² - p² d²)`. The first part averages to `S`, and the second is elementary.
  have factor (d : ℝ) : m ^ 2 + (k ^ 2 - m ^ 2) * d ^ 2 = (m + p * d) * (m - p * d) := by rw [square]; ring
  have signs {d : ℝ} (hd : d ∈ Icc 0 1) : 0 < m + p * d ∧ 0 < m - p * d :=
    ⟨by linarith [mul_nonneg p₀.le hd.1], by linarith [mul_le_of_le_one_right p₀.le hd.2]⟩
  have int {f : ℝ → ℝ} (hf : Continuous f) : Integrable (fun d => f d / (m ^ 2 + (k ^ 2 - m ^ 2) * d ^ 2)) (law k) :=
    integrable_law hk <| hf.continuousOn.div₀ (by fun_prop)
      fun d hd => factor d ▸ (mul_pos (signs hd).1 (signs hd).2).ne'
  have companion := average_companion (c := (1 + x ^ 2) / (1 - x ^ 2)) (m := m) hk (by positivity)
    (by rw [sub_add, square, hp]; field_simp; ring)
  have : (1 - x ^ 2) * realSlope k x = S k m - p * (1 / (1 + (1 + x ^ 2) / (1 - x ^ 2))) := by
    rw [← companion, S, realSlope_eq, ← integral_const_mul, ← integral_const_mul,
      ← integral_sub (int continuous_const) ((int continuous_id').const_mul p)]
    refine average_congr hk fun d hd => ?_
    obtain ⟨_, _⟩ := signs (Ioc_subset_Icc_self hd)
    rw [show M k x + 2 * x * d = (1 - x ^ 2) * (m + p * d) by rw [hm, hp]; field_simp, factor]
    field_simp
  rw [saddleWeight, this, hm, mul_div_cancel_left₀ _ pos.ne', hp, one_add_div pos.ne',
    show 1 - x ^ 2 + (1 + x ^ 2) = 2 by ring]
  field_simp
  ring

/-- The chain rule for `S` as a function of `m = M / (1 - x²)`. -/
private theorem saddleWeight'_outer (hk : k ∈ Ioc 0 1) (hx : x ∈ Ioo 0 1) {d : ℝ}
    (hd : HasDerivAt (S k) d (M k x / (1 - x ^ 2))) :
    saddleWeight' k .outer x = -(d * ((M' k x * (1 - x ^ 2) + 2 * x * M k x) / (1 - x ^ 2) ^ 2)) / 2 := by
  have pos : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have m : HasDerivAt (fun x => M k x / (1 - x ^ 2)) ((M' k x * (1 - x ^ 2) + 2 * x * M k x) / (1 - x ^ 2) ^ 2) x :=
    ((hasDerivAt_M hk hx.1.le).fun_div ((hasDerivAt_pow 2 x).const_sub 1) pos.ne').congr_deriv
      (congrArg (· / _) (by norm_num; ring))
  have chain := ((hd.comp x m).const_sub 1).div_const 2
  exact (hasDerivAt_saddleWeight hk hx.1.le .outer).unique
    (chain.congr_of_eventuallyEq ((isOpen_Ioo.eventually_mem hx).mono fun _ => saddleWeight_outer_eq hk))

/-- The derivative of the outer saddle weight leaves zero at a linear rate. -/
theorem saddleWeight'_outer_le (hk : k ∈ Ioc 0 1) :
    ∃ c > 0, ∀ x ∈ Ioo (0 : ℝ) 1, saddleWeight' k .outer x ≤ -(c * x) := by
  obtain ⟨c, hc, deriv⟩ := exists_le_deriv_S hk
  have := hk.1
  refine ⟨c * k / 5, by positivity, fun x hx => ?_⟩
  have := hx.1
  have pos : 0 < 1 - x ^ 2 := by nlinarith [hx.2]
  obtain ⟨d, hd, le⟩ := deriv _ (div_pos (M_pos hk x) pos)
  -- Bound `dS/dm` and `dm/dx` from below, and multiply.
  have dS : c * (1 - x ^ 2) ^ 2 / 5 ≤ d := by
    refine le_trans ?_ le
    rw [div_pow, one_add_div (by positivity), div_div_eq_mul_div]
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    linarith [pow_le_pow_left₀ (M_pos hk x).le (M_le hk (Ioo_subset_Icc_self hx)) 2,
      (pow_le_one₀ pos.le (sub_le_self _ (sq_nonneg x)) : (1 - x ^ 2) ^ 2 ≤ 1)]
  have dm : 2 * x * k / (1 - x ^ 2) ^ 2 ≤ (M' k x * (1 - x ^ 2) + 2 * x * M k x) / (1 - x ^ 2) ^ 2 := by
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    linarith [mul_nonneg (M'_nonneg hk hx.1.le) pos.le, mul_le_mul_of_nonneg_left (le_M hk x) hx.1.le]
  have product := mul_le_mul dS dm (by positivity) (le_trans (by positivity) dS)
  rw [show c * (1 - x ^ 2) ^ 2 / 5 * (2 * x * k / (1 - x ^ 2) ^ 2) = 2 * (c * k / 5 * x) by field_simp] at product
  rw [saddleWeight'_outer hk hx hd]
  linarith

theorem saddleWeight'_outer_neg (hk : k ∈ Ioc 0 1) (hx : x ∈ Ioc 0 1) : saddleWeight' k .outer x < 0 := by
  rcases hx.2.eq_or_lt with rfl | lt
  · rw [saddleWeight', realSlope_at_one hk]
    linarith [alpha_le hk, (pow_le_one₀ hk.1.le hk.2 : k ^ 2 ≤ 1)]
  · obtain ⟨c, hc, le⟩ := saddleWeight'_outer_le hk
    linarith [le x ⟨hx.1, lt⟩, mul_pos hc hx.1]

/-- The maximum of `(1 - S) / 2` at the outer edge is nondegenerate. -/
theorem saddleWeight_outer_le (hk : k ∈ Ioc 0 1) :
    ∃ c > 0, ∀ x ∈ Icc (0 : ℝ) 1, saddleWeight k .outer x ≤ beta k - c * (x - 0) ^ 2 := by
  obtain ⟨c, hc, le⟩ := saddleWeight'_outer_le hk
  refine ⟨c / 2, half_pos hc, fun x hx => ?_⟩
  rw [sub_zero]
  refine le_of_hasDerivAt_le hx.1 (fun y hy => hasDerivAt_saddleWeight hk hy.1 .outer)
    (fun y _ => ((hasDerivAt_pow 2 y).const_mul (c / 2)).const_sub (beta k)) ?_ fun y hy => ?_
  · rw [saddleWeight, realSlope_at_zero hk]
    linarith
  · norm_num
    linarith [le y ⟨hy.1, hy.2.trans_le hx.2⟩]

end DelsarteLimit.Construction
