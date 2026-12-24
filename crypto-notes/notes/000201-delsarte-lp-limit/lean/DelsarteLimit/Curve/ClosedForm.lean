import DelsarteLimit.Curve.Value

/-! # The rate in closed form (Section 1.2)

By Legendre's relation, the closed form has the same derivative as the rate. The two agree at modulus `1`. -/

noncomputable section

open Set Real MeasureTheory

namespace DelsarteLimit

variable {k : ℝ}

/-- The mean of `Δ`, which is `2 E / π`. -/
def meanΔ (k : ℝ) : ℝ := 1 - 2 * alpha k

/-- The mean of `cos² θ / Δ`, which is `2 (E - k'² K) / (π k²)`. -/
def meanDensity (k : ℝ) : ℝ := ∫ θ, cos θ ^ 2 / Δ k θ ∂angle

theorem meanDensity_continuousOn : ContinuousOn meanDensity (Icc 0 1) :=
  continuousOn_of_dominated (fun _ hk => (integrable_density hk).1)
    (fun _ hk => ae_acute.mono fun _ => norm_density_le hk) (integrable_const 1)
    (ae_acute.mono fun _ hθ => continuousOn_const.div₀ (by fun_prop) fun _ hk => (Δ_pos hk hθ).ne')

theorem meanΔ_continuousOn : ContinuousOn meanΔ (Icc 0 1) :=
  continuousOn_const.sub (continuousOn_const.mul alpha_continuousOn)

theorem sineMoment_zero (hk : k ∈ Ico 0 1) : sineMoment 0 k = meanDensity k + sineMoment 1 k := by
  rw [sineMoment, sineMoment, meanDensity,
    ← integral_add (integrable_div_Δ hk (by fun_prop)) (integrable_div_Δ hk (by fun_prop))]
  exact mean_congr fun θ _ => by rw [cos_sq']; ring

theorem meanΔ_eq (hk : k ∈ Ico 0 1) : meanΔ k = meanDensity k + (1 - k ^ 2) * sineMoment 1 k := by
  rw [meanΔ, alpha_eq_sineMoment hk, sineMoment_zero hk]
  ring

theorem ellipticK_eq_add (hk : k ∈ Ico 0 1) : ellipticK k = π / 2 * (meanDensity k + sineMoment 1 k) := by
  rw [← sineMoment_zero hk, ellipticK_eq, sineMoment]
  simp

theorem hasDerivAt_meanΔ (hk : k ∈ Ioo 0 1) : HasDerivAt (fun k => meanΔ k) (-(k * sineMoment 1 k)) k :=
  (((hasDerivAt_alpha hk).const_mul 2).const_sub 1).congr_deriv (by ring)

theorem hasDerivAt_meanDensity (hk : k ∈ Ioo 0 1) :
    HasDerivAt (fun k => meanDensity k) ((sineMoment 1 k - meanDensity k) / k) k := by
  have k0 := hk.1.ne'
  have eq {y : ℝ} (hy : y ∈ Ioo 0 1) : meanDensity y = (1 - 2 * beta y) / y := by
    rw [beta_eq (Ioo_subset_Icc_self hy), meanDensity, eq_div_iff hy.1.ne']
    ring
  have quotient := (((hasDerivAt_beta hk).const_mul 2).const_sub 1).fun_div (hasDerivAt_id' k) k0
  refine (quotient.congr_deriv ?_).congr_of_eventuallyEq
    (Filter.eventually_of_mem (Ioo_mem_nhds hk.1 hk.2) fun _ => eq)
  rw [eq hk]
  field_simp

theorem meanΔ_one : meanΔ 1 = 2 / π := by
  rw [meanΔ, alpha_one]
  ring

theorem meanDensity_one : meanDensity 1 = 2 / π := by
  have := beta_eq (k := 1) ⟨zero_le_one, le_rfl⟩
  rw [beta_one] at this
  rw [meanDensity]
  linear_combination 2 * this

theorem complementary_mem (hk : k ∈ Ioo 0 1) : √(1 - k ^ 2) ∈ Ioo 0 1 :=
  ⟨complementary_pos (Ioo_subset_Ico_self hk), (sqrt_lt' one_pos).2 (by nlinarith [hk.1])⟩

theorem complementary_mapsTo : MapsTo (fun k : ℝ => √(1 - k ^ 2)) (Icc 0 1) (Icc 0 1) :=
  fun k _ => ⟨sqrt_nonneg _, sqrt_le_one.2 (by nlinarith)⟩

theorem hasDerivAt_complementary (hk : k ∈ Ioo 0 1) : HasDerivAt (fun k => √(1 - k ^ 2)) (-k / √(1 - k ^ 2)) k := by
  have := (sqrt_pos.1 (complementary_mem hk).1).ne'
  differentiate
  norm_num
  ring

/-- Legendre's relation `E K' + E' K - K K' = π / 2`, in terms of bounded means. -/
theorem legendre (hk : k ∈ Icc 0 1) : meanΔ k * meanDensity √(1 - k ^ 2) + meanΔ √(1 - k ^ 2) * meanDensity k -
    meanDensity k * meanDensity √(1 - k ^ 2) = 2 / π := by
  have cont : ContinuousOn (fun k : ℝ => √(1 - k ^ 2)) (Icc 0 1) := by fun_prop
  have m' := meanDensity_continuousOn.comp cont complementary_mapsTo
  have u' := meanΔ_continuousOn.comp cont complementary_mapsTo
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f' := fun _ => 0) hk.1
    ((((meanΔ_continuousOn.mul m').add (u'.mul meanDensity_continuousOn)).sub
      (meanDensity_continuousOn.mul m')).mono (Icc_subset_Icc_right hk.2)) (fun x hx => ?_) (by simp)
  · simp [meanΔ_one, meanDensity_one, show meanΔ 0 = 1 by simp [meanΔ, alpha_zero]] at this
    linarith
  · have hx : x ∈ Ioo 0 1 := ⟨hx.1, hx.2.trans_le hk.2⟩
    have hl := complementary_mem hx
    have l_sq : √(1 - x ^ 2) ^ 2 = 1 - x ^ 2 := sq_sqrt (by nlinarith [hx.1, hx.2])
    have dm' := (hasDerivAt_meanDensity hl).comp x (hasDerivAt_complementary hx)
    have du' := (hasDerivAt_meanΔ hl).comp x (hasDerivAt_complementary hx)
    refine ((((hasDerivAt_meanΔ hx).mul dm').add (du'.mul (hasDerivAt_meanDensity hx))).sub
      ((hasDerivAt_meanDensity hx).mul dm')).congr_deriv ?_
    have x0 := hx.1.ne'
    have l0 := hl.1.ne'
    simp only [Function.comp_apply]
    rw [meanΔ_eq (Ioo_subset_Ico_self hx), meanΔ_eq (Ioo_subset_Ico_self hl), l_sq]
    generalize √(1 - x ^ 2) = l at *
    rw [← l_sq]
    field_simp
    grind

/-- The difference of the two sides has derivative `0`, and vanishes at modulus `1`. -/
theorem closed_form : ClosedForm := by
  intro k hk
  have cont : ContinuousOn (fun k : ℝ => √(1 - k ^ 2)) (Icc 0 1) := by fun_prop
  have sub : Icc k 1 ⊆ Icc 0 1 := Icc_subset_Icc_left hk.1.le
  have ne {x : ℝ} (hx : x ∈ Icc k 1) : x ≠ 0 := (hk.1.trans_le hx.1).ne'
  -- Write the complete integrals in terms of bounded means.
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f' := fun _ => 0) hk.2
    (f := fun x => rise x + log x / 4 + π / 8 * ((meanΔ x - x ^ 2 * meanDensity x) *
      ((meanΔ √(1 - x ^ 2) - (1 - x ^ 2) * meanDensity √(1 - x ^ 2)) / x ^ 2)))
    (((rise_continuousOn.mono sub).add ((continuousOn_id.log fun _ => ne).div_const 4)).add (continuousOn_const.mul
      (((meanΔ_continuousOn.sub ((continuousOn_pow 2).mul meanDensity_continuousOn)).mono sub).mul
        ((((meanΔ_continuousOn.comp cont complementary_mapsTo).sub ((continuousOn_const.sub (continuousOn_pow 2)).mul
          (meanDensity_continuousOn.comp cont complementary_mapsTo))).mono sub).div₀ (continuousOn_pow 2)
            fun _ hx => pow_ne_zero 2 (ne hx))))) (fun x hx => ?_) (by simp)
  · have top : rise 1 = log 2 / 2 := by
      have := rate_eq (k := 1) ⟨zero_le_one, le_rfl⟩
      rw [rate_one, eq_div_iff (log_pos one_lt_two).ne'] at this
      linarith
    have k0 := hk.1.ne'
    have l_sq : √(1 - k ^ 2) ^ 2 = 1 - k ^ 2 := sq_sqrt (by nlinarith [hk.1, hk.2])
    have hl : √(1 - k ^ 2) ∈ Ico 0 1 := ⟨sqrt_nonneg _, (sqrt_lt' one_pos).2 (by nlinarith [hk.1])⟩
    have K : (1 - k ^ 2) * ellipticK k = π / 2 * (meanΔ k - k ^ 2 * meanDensity k) := by
      rcases hk.2.eq_or_lt with rfl | lt
      · simp [meanΔ_one, meanDensity_one]
      · rw [ellipticK_eq_add ⟨hk.1.le, lt⟩, meanΔ_eq ⟨hk.1.le, lt⟩]
        ring
    have K' : ellipticK √(1 - k ^ 2) =
        π / 2 * ((meanΔ √(1 - k ^ 2) - (1 - k ^ 2) * meanDensity √(1 - k ^ 2)) / k ^ 2) := by
      rw [ellipticK_eq_add hl, meanΔ_eq hl, l_sq]
      field_simp
      ring
    simp only [intervalIntegral.integral_zero, top, meanΔ_one, meanDensity_one, log_one, one_pow, one_mul,
      sub_self, zero_mul, mul_zero] at this
    rw [rate_eq (Ioc_subset_Icc_self hk), div_mul_cancel₀ _ (log_pos one_lt_two).ne', K, K']
    have : ∀ a b : ℝ, π / 2 * a * (π / 2 * b) / (2 * π) = π / 8 * (a * b) := fun a b => by field_simp; ring
    rw [this]
    linarith
  · have hx : x ∈ Ioo 0 1 := ⟨hk.1.trans hx.1, hx.2⟩
    have hl := complementary_mem hx
    have l_sq : √(1 - x ^ 2) ^ 2 = 1 - x ^ 2 := sq_sqrt (by nlinarith [hx.1, hx.2])
    have dm' := (hasDerivAt_meanDensity hl).comp x (hasDerivAt_complementary hx)
    have du' := (hasDerivAt_meanΔ hl).comp x (hasDerivAt_complementary hx)
    simp only [Function.comp_def] at dm' du'
    have dm := hasDerivAt_meanDensity hx
    have du := hasDerivAt_meanΔ hx
    have dr : HasDerivAt (fun x => rise x) _ x := hasDerivAt_rise hx
    have relation := legendre (Ioo_subset_Icc_self hx)
    have slope : riseSlope x =
        π / 4 * (x * sineMoment 1 x * (meanDensity √(1 - x ^ 2) + sineMoment 1 √(1 - x ^ 2))) := by
      rw [← sineMoment_zero (Ioo_subset_Ico_self hl), riseSlope, sineMoment, sineMoment]
      simp [Δ_complementary (Ioo_subset_Icc_self hx)]
    have x0 := hx.1.ne'
    have l0 := hl.1.ne'
    differentiate
    rw [slope]
    rw [meanΔ_eq (Ioo_subset_Ico_self hx), meanΔ_eq (Ioo_subset_Ico_self hl), l_sq] at relation ⊢
    generalize √(1 - x ^ 2) = l at *
    field_simp at relation ⊢
    grind

end DelsarteLimit
