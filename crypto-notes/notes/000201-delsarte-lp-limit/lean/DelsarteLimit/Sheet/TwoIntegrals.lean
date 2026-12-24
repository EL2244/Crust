import DelsarteLimit.Curve.Average

/-! # Two elementary integrals

The first gives the relation between `J` and `S` (Lemma 8.1). The second, an integration by parts, shows that `S`
increases. -/

open Set Real MeasureTheory

namespace DelsarteLimit.Construction

variable {k c m : ℝ}

theorem cos_sq_add_mul_pos (hc : 0 < c) (θ : ℝ) : 0 < cos θ ^ 2 + c * sin θ ^ 2 := by
  rcases eq_or_ne (sin θ) 0 with h | h
  · have := sin_sq_add_cos_sq θ
    rw [h] at this ⊢
    linarith
  · positivity

/-- The function here is `arctan (c tan θ) - θ`, which vanishes at both ends. -/
private theorem hasDerivAt_arctan_sub (hc : 0 < c) (θ : ℝ) :
    HasDerivAt (fun θ => arctan ((c - 1) * sin θ * cos θ / (cos θ ^ 2 + c * sin θ ^ 2)))
      ((c - 1) * (cos θ ^ 2 - c * sin θ ^ 2) / (cos θ ^ 2 + c ^ 2 * sin θ ^ 2)) θ := by
  have pos := cos_sq_add_mul_pos hc θ
  refine ((((hasDerivAt_sin θ).const_mul (c - 1)).fun_mul (hasDerivAt_cos θ)).fun_div
    (((hasDerivAt_cos θ).fun_pow 2).fun_add (((hasDerivAt_sin θ).fun_pow 2).const_mul c)) pos.ne').arctan.congr_deriv ?_
  rw [div_pow, one_add_div (by positivity), one_div_div, mul_comm, div_mul_div_cancel₀ (by positivity),
    div_eq_div_iff (by positivity) (cos_sq_add_mul_pos (pow_pos hc 2) θ).ne']
  norm_num
  ring

/-- The first integral. -/
theorem mean_cos_sq_div (hc : 0 ≤ c) : ∫ θ, cos θ ^ 2 / (cos θ ^ 2 + c ^ 2 * sin θ ^ 2) ∂angle = 1 / (1 + c) := by
  rcases hc.eq_or_lt with rfl | pos
  · rw [mean_congr (g := fun _ => 1) fun θ hθ => by simp [(cos_pos_of_acute hθ).ne']]
    simp
  rcases eq_or_ne c 1 with rfl | ne
  · simp only [one_pow, one_mul, cos_sq_add_sin_sq, div_one, mean_cos_sq]
    norm_num
  -- For any other `c`, the integrand is `1 / (1 + c)` plus a multiple of the derivative above.
  have denominator := cos_sq_add_mul_pos (pow_pos pos 2)
  have hd (θ : ℝ) := (hasDerivAt_arctan_sub pos θ).const_mul (c / ((1 + c) * (c - 1)))
  refine (mean_eq_mean_of_hasDerivAt (integrable_angle (.div₀ (by fun_prop) (by fun_prop) fun θ => (denominator θ).ne'))
    (integrable_const (1 / (1 + c))) (continuous_iff_continuousAt.2 fun θ => (hd θ).continuousAt) (by simp)
    fun θ _ => (hd θ).congr_deriv ?_).trans (by simp)
  have := denominator θ
  have := sub_ne_zero.2 ne
  field_simp
  ring

theorem one_add_mul_sin_sq_pos (hk : k ∈ Ioc 0 1) (hm : 0 < m) (θ : ℝ) : 0 < 1 + (m ^ 2 - k ^ 2) * sin θ ^ 2 := by
  have := cos_sq_add_mul_pos (show 0 < 1 - k ^ 2 + m ^ 2 by nlinarith [hk.1, hk.2]) θ
  linarith [sin_sq_add_cos_sq θ]

/-- The integration by parts. On the left is the derivative in `m` of the integrand of `S`. -/
theorem mean_by_parts (hk : k ∈ Ioc 0 1) (hm : 0 < m) :
    ∫ θ, cos θ ^ 2 / Δ k θ * ((1 - (m ^ 2 + k ^ 2) * sin θ ^ 2) / (1 + (m ^ 2 - k ^ 2) * sin θ ^ 2) ^ 2) ∂angle =
      ∫ θ, sin θ ^ 2 * Δ k θ / (1 + (m ^ 2 - k ^ 2) * sin θ ^ 2) ∂angle := by
  have hk' := Ioc_subset_Icc_self hk
  have ne (θ : ℝ) := (one_add_mul_sin_sq_pos hk hm θ).ne'
  refine mean_eq_mean_of_hasDerivAt (F := fun θ => sin θ * cos θ * Δ k θ / (1 + (m ^ 2 - k ^ 2) * sin θ ^ 2))
    (integrable_density_mul hk' (.div₀ (by fun_prop) (by fun_prop) fun θ => pow_ne_zero 2 (ne θ)))
    (integrable_angle (.div₀ (by fun_prop) (by fun_prop) ne)) (.div₀ (by fun_prop) (by fun_prop) ne) (by simp)
    fun θ hθ => ?_
  have pos := Δ_pos hk' hθ
  have := hasDerivAt_Δ pos
  specialize ne θ
  differentiate
  generalize hW : 1 + (m ^ 2 - k ^ 2) * sin θ ^ 2 = W at ne
  field_simp
  rw [← hW]
  linear_combination cos θ ^ 2 * (1 - (m ^ 2 - k ^ 2) * sin θ ^ 2) * Δ_sq hk' θ

end DelsarteLimit.Construction
