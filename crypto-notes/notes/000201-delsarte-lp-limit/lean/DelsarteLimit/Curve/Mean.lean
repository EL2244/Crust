import DelsarteLimit.Curve.Integrals

/-! # The mean over a right angle

Every elliptic quantity in the proof is the mean of a bounded function of a uniformly random acute angle. The two ends
`0` and `π / 2` are left out, so that modulus `1` needs no separate treatment. -/

noncomputable section

open Set MeasureTheory Real

namespace DelsarteLimit

/-- The acute angles. -/
abbrev acute : Set ℝ := Ioo 0 (π / 2)

/-- The uniform distribution on the acute angles. -/
def angle : Measure ℝ := ProbabilityTheory.cond volume acute

instance : IsProbabilityMeasure angle :=
  ProbabilityTheory.cond_isProbabilityMeasure_of_finite (by simp [pi_pos]) (by simp)

variable {f g F : ℝ → ℝ} {θ : ℝ}

theorem sin_pos_of_acute (h : θ ∈ acute) : 0 < sin θ := sin_pos_of_pos_of_lt_pi h.1 (by linarith [h.2, pi_pos])

theorem cos_pos_of_acute (h : θ ∈ acute) : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith [h.1, pi_pos], h.2⟩

theorem ae_acute : ∀ᵐ θ ∂angle, θ ∈ acute := ProbabilityTheory.ae_cond_mem measurableSet_Ioo

theorem integrable_angle (hf : Continuous f) : Integrable f angle :=
  integrable_of_continuousOn isCompact_Icc (ae_acute.mono fun _ h => Ioo_subset_Icc_self h) hf.continuousOn

theorem mean_eq (f : ℝ → ℝ) : ∫ θ, f θ ∂angle = 2 / π * ∫ θ in 0..π / 2, f θ := by
  rw [intervalIntegral.integral_of_le pi_div_two_pos.le, integral_Ioc_eq_integral_Ioo, angle, ProbabilityTheory.cond,
    integral_smul_measure]
  simp [pi_div_two_pos.le]

theorem mean_congr (h : ∀ θ ∈ acute, f θ = g θ) : ∫ θ, f θ ∂angle = ∫ θ, g θ ∂angle :=
  integral_congr_ae (ae_acute.mono h)

theorem mean_cos : ∫ θ, cos θ ∂angle = 2 / π := by simp [mean_eq]

theorem mean_cos_sq : ∫ θ, cos θ ^ 2 ∂angle = 1 / 2 := by
  simp [mean_eq, field]

/-- Integration by parts: two functions have the same mean if they differ by the derivative of a function that takes the
same value at both ends. -/
theorem mean_eq_mean_of_hasDerivAt (hf : Integrable f angle) (hg : Integrable g angle) (hF : Continuous F)
    (ends : F (π / 2) = F 0) (hd : ∀ θ ∈ acute, HasDerivAt F (f θ - g θ) θ) : ∫ θ, f θ ∂angle = ∫ θ, g θ ∂angle := by
  have int : IntegrableOn (fun θ => f θ - g θ) acute :=
    (integrable_smul_measure (by simp) (by simp [pi_pos])).1 (hf.sub hg)
  rw [← sub_eq_zero, ← integral_sub hf hg, mean_eq, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    pi_div_two_pos.le hF.continuousOn hd ((intervalIntegrable_iff_integrableOn_Ioo_of_le pi_div_two_pos.le).2 int),
    ends, sub_self, mul_zero]

end DelsarteLimit
