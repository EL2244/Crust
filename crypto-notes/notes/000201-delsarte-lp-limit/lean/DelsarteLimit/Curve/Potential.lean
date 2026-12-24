import DelsarteLimit.Curve.Elliptic

/-! # How the sheet varies with its modulus

The sheet rises by `∫₀¹ φ'(q) dq` along the real axis. After the substitution `q = cos ω / (1 + sin ω)` this is a mean
over two angles, and its derivative in the modulus splits into a product of two complete elliptic integrals. In the
paper this comes from the formula (8.5) of Lemma 8.1. -/

noncomputable section

open Set Real MeasureTheory

namespace DelsarteLimit

/-- `Δ` for the complementary modulus. -/
def Δ' (k ω : ℝ) : ℝ := √(cos ω ^ 2 + k ^ 2 * sin ω ^ 2)

/-- The integrand of the double mean. -/
def riseKernel (k ω θ : ℝ) : ℝ := k ^ 2 * (cos θ ^ 2 / Δ k θ) / (Δ' k ω + cos ω * Δ k θ)

/-- The rise of the sheet from one edge to the other. -/
def rise (k : ℝ) : ℝ := π / 4 * ∫ p, riseKernel k p.1 p.2 ∂angle.prod angle

variable {k ω θ : ℝ}

@[fun_prop] theorem continuous_Δ' {X : Type*} [TopologicalSpace X] {f g : X → ℝ} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun x => Δ' (f x) (g x) := by
  unfold Δ'; fun_prop

theorem Δ_complementary (hk : k ∈ Icc 0 1) (ω : ℝ) : Δ √(1 - k ^ 2) ω = Δ' k ω := by
  rw [Δ, Δ', sq_sqrt (sub_nonneg.2 (pow_le_one₀ hk.1 hk.2)), cos_sq']
  congr 1
  ring

theorem Δ'_sq (k ω : ℝ) : Δ' k ω ^ 2 = cos ω ^ 2 + k ^ 2 * sin ω ^ 2 := sq_sqrt (by positivity)

theorem le_Δ' (hk : k ∈ Icc 0 1) (ω : ℝ) : k ≤ Δ' k ω := by
  refine (le_abs_self _).trans (abs_le_sqrt ?_)
  rw [sin_sq]
  linarith [mul_le_of_le_one_left (sq_nonneg (cos ω)) (pow_le_one₀ hk.1 hk.2 : k ^ 2 ≤ 1)]

theorem Δ'_pos (hk : k ∈ Ioo 0 1) (ω : ℝ) : 0 < Δ' k ω := hk.1.trans_le (le_Δ' (Ioo_subset_Icc_self hk) ω)

theorem riseKernel_denominator_pos (hk : k ∈ Icc 0 1) (hω : ω ∈ acute) (hθ : θ ∈ acute) : 0 < Δ' k ω + cos ω * Δ k θ :=
  add_pos_of_nonneg_of_pos (sqrt_nonneg _) (mul_pos (cos_pos_of_acute hω) (Δ_pos hk hθ))

theorem riseKernel_nonneg (hk : k ∈ Icc 0 1) (hω : ω ∈ acute) (hθ : θ ∈ acute) : 0 ≤ riseKernel k ω θ :=
  div_nonneg (mul_nonneg (sq_nonneg k) (density_pos hk hθ).le) (riseKernel_denominator_pos hk hω hθ).le

theorem norm_riseKernel_le (hk : k ∈ Icc 0 1) (hω : ω ∈ acute) (hθ : θ ∈ acute) : ‖riseKernel k ω θ‖ ≤ 1 := by
  rw [norm_of_nonneg (riseKernel_nonneg hk hω hθ), riseKernel, div_le_one (riseKernel_denominator_pos hk hω hθ)]
  linarith [mul_le_of_le_one_right (sq_nonneg k) (abs_le.1 (norm_density_le hk hθ)).2, le_Δ' hk ω,
    mul_pos (cos_pos_of_acute hω) (Δ_pos hk hθ), mul_le_of_le_one_right hk.1 hk.2]

private theorem ae_both_acute : ∀ᵐ p ∂angle.prod angle, p.1 ∈ acute ∧ p.2 ∈ acute :=
  (Measure.quasiMeasurePreserving_fst.ae ae_acute).and (Measure.quasiMeasurePreserving_snd.ae ae_acute)

theorem integrable_riseKernel (hk : k ∈ Icc 0 1) : Integrable (fun p => riseKernel k p.1 p.2) (angle.prod angle) :=
  .of_bound (Measurable.aestronglyMeasurable (by unfold riseKernel; fun_prop)) 1
    (ae_both_acute.mono fun _ h => norm_riseKernel_le hk h.1 h.2)

theorem rise_continuousOn : ContinuousOn rise (Icc 0 1) :=
  continuousOn_const.mul <| continuousOn_of_dominated (fun _ hk => (integrable_riseKernel hk).1)
    (fun _ hk => ae_both_acute.mono fun _ h => norm_riseKernel_le hk h.1 h.2) (integrable_const 1) <|
    ae_both_acute.mono fun _ h =>
      ((continuousOn_pow 2).mul (continuousOn_const.div₀ (by fun_prop) fun _ hk => (Δ_pos hk h.2).ne')).div₀
        (by fun_prop) fun _ hk => (riseKernel_denominator_pos hk h.1 h.2).ne'

/-- The derivative of the integrand is a function of one angle times a function of the other. -/
theorem hasDerivAt_riseKernel (hk : k ∈ Ioo 0 1) (hω : ω ∈ acute) (hθ : θ ∈ acute) :
    HasDerivAt (riseKernel · ω θ) (k / Δ' k ω * (cos θ ^ 2 / Δ k θ ^ 3)) k := by
  have s0 := sin_pos_of_acute hω
  have d0 := Δ_pos (Ioo_subset_Icc_self hk) hθ
  have n0 := Δ'_pos hk ω
  have dΔ := hasDerivAt_Δ_modulus d0
  have dΔ' : HasDerivAt (fun k => Δ' k ω) (k * sin ω ^ 2 / Δ' k ω) k := by
    have := (sqrt_pos.1 n0).ne'
    unfold Δ'
    differentiate
    norm_num
    ring
  -- With the denominator rationalized, the integrand is `(Δ' / Δ - cos ω) cos² θ / w`, and `w` does not depend on `k`.
  obtain ⟨w, w0, hw⟩ : ∃ w, 0 < w ∧ w = sin ω ^ 2 + cos ω ^ 2 * sin θ ^ 2 := ⟨_, by positivity, rfl⟩
  have quotient : HasDerivAt (fun y => Δ' y ω / Δ y θ) (k * w / (Δ' k ω * Δ k θ ^ 3)) k := by
    refine (dΔ'.fun_div dΔ d0.ne').congr_deriv ?_
    rw [show w = sin ω ^ 2 * Δ k θ ^ 2 + Δ' k ω ^ 2 * sin θ ^ 2 by rw [hw, Δ'_sq, Δ_sq (Ioo_subset_Icc_self hk)]; ring]
    field_simp
    ring
  refine (((quotient.sub_const (cos ω)).const_mul (cos θ ^ 2 / w)).congr_deriv (by field_simp)).congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds hk.1 hk.2] with y hy
  have := Δ_pos hy hθ
  rw [riseKernel, div_eq_iff (riseKernel_denominator_pos hy hω hθ).ne',
    show y ^ 2 = (Δ' y ω ^ 2 - cos ω ^ 2 * Δ y θ ^ 2) / w by rw [eq_div_iff w0.ne', hw, Δ'_sq, Δ_sq hy]; ring]
  field_simp
  ring

/-- Integration by parts. -/
theorem mean_cos_sq_div_cube (hk : k ∈ Ico 0 1) :
    ∫ θ, cos θ ^ 2 / Δ k θ ^ 3 ∂angle = ∫ θ, sin θ ^ 2 / Δ k θ ∂angle := by
  have pos := Δ_pos_of_lt hk
  refine mean_eq_mean_of_hasDerivAt (F := fun θ => sin θ * cos θ / Δ k θ)
    (integrable_angle (.div₀ (by fun_prop) (by fun_prop) fun θ => (pow_pos (pos θ) 3).ne'))
    (integrable_div_Δ hk (by fun_prop)) (.div₀ (by fun_prop) (by fun_prop) fun θ => (pos θ).ne') (by simp) fun θ _ => ?_
  have h0 := pos θ
  have := hasDerivAt_Δ h0
  differentiate
  field_simp
  linear_combination cos θ ^ 2 * Δ_sq (Ico_subset_Icc_self hk) θ

/-- The derivative of the rise, which is `K(k') α'(k)`. -/
def riseSlope (k : ℝ) : ℝ := π / 4 * (k * (∫ θ, sin θ ^ 2 / Δ k θ ∂angle) * ∫ ω, 1 / Δ' k ω ∂angle)

/-- We differentiate under the double mean, which then splits into a product. -/
theorem hasDerivAt_rise (hk : k ∈ Ioo 0 1) : HasDerivAt rise (riseSlope k) k := by
  refine ((hasDerivAt_integral_of_continuous (K := Icc 0 (π / 2) ×ˢ Icc 0 (π / 2))
    (F' := fun k (p : ℝ × ℝ) => k / Δ' k p.1 * (cos p.2 ^ 2 / Δ k p.2 ^ 3)) (isCompact_Icc.prod isCompact_Icc)
    (Ioo_mem_nhds hk.1 hk.2) (fun _ hy => integrable_riseKernel (Ioo_subset_Icc_self hy))
    (ae_both_acute.mono fun _ h =>
      ⟨⟨Ioo_subset_Icc_self h.1, Ioo_subset_Icc_self h.2⟩, fun _ hy => hasDerivAt_riseKernel hy h.1 h.2⟩)
    fun y hy p _ => ?_).const_mul (π / 4)).congr_deriv ?_
  · have := Δ'_pos hy p.1
    have := Δ_pos_of_lt (Ioo_subset_Ico_self hy) p.2
    fun_prop (disch := positivity)
  · rw [integral_prod_mul (fun ω => k / Δ' k ω) fun θ => cos θ ^ 2 / Δ k θ ^ 3,
      mean_cos_sq_div_cube (Ioo_subset_Ico_self hk), riseSlope]
    simp only [div_eq_mul_one_div k, integral_const_mul]
    ring

theorem riseSlope_pos (hk : k ∈ Ioo 0 1) : 0 < riseSlope k := by
  have hk' := Ioo_subset_Ico_self hk
  refine mul_pos (by positivity) (mul_pos (mul_pos hk.1 ?_) ?_)
  · exact integral_pos_of_ae_pos (integrable_div_Δ hk' (by fun_prop))
      (ae_acute.mono fun θ hθ => div_pos (pow_pos (sin_pos_of_acute hθ) 2) (Δ_pos_of_lt hk' θ))
  · exact integral_pos_of_ae_pos (integrable_angle (continuous_const.div₀ (by fun_prop) fun ω => (Δ'_pos hk ω).ne'))
      (.of_forall fun ω => one_div_pos.2 (Δ'_pos hk ω))

end DelsarteLimit
