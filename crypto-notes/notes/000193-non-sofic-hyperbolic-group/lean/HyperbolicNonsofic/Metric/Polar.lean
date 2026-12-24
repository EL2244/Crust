import HyperbolicNonsofic.Metric.Plane

/-! # Polar coordinates in the hyperbolic plane -/

noncomputable section

namespace HyperbolicNonsofic.Hyperboloid

open Real

variable {r r' s t s' t' ψ : ℝ}

/-- The point at distance `r` from the origin in the direction `θ`. -/
def polar (r θ : ℝ) : Hyperboloid where
  x := sinh r * cos θ
  y := sinh r * sin θ
  t := cosh r
  on_hyperboloid := by linear_combination sinh r ^ 2 * cos_sq_add_sin_sq θ - cosh_sq r
  t_pos := cosh_pos r

/-- The hyperbolic law of cosines. -/
theorem form_polar : form (polar r s) (polar r' t) = cosh r * cosh r' - sinh r * sinh r' * cos (s - t) := by
  simp only [form, polar, cos_sub]; ring

theorem dist_polar : dist (polar r s) (polar r' t) = arcosh (cosh r * cosh r' - sinh r * sinh r' * cos (s - t)) := by
  rw [Hyperboloid.dist_eq, form_polar]

theorem dist_origin (hr : 0 ≤ r) : dist (polar 0 s) (polar r t) = r :=
  cosh_injOn dist_nonneg hr (by simp [cosh_dist, form_polar])

/-- Opening a hinge moves its ends apart. -/
theorem dist_polar_le (hr : 0 ≤ r) (hr' : 0 ≤ r') (h : cos (s' - t') ≤ cos (s - t)) :
    dist (polar r s) (polar r' t) ≤ dist (polar r s') (polar r' t') := by
  rw [← cosh_le_cosh_iff dist_nonneg dist_nonneg, cosh_dist, cosh_dist, form_polar, form_polar]
  linarith [mul_le_mul_of_nonneg_left h (mul_nonneg (sinh_nonneg_iff.2 hr) (sinh_nonneg_iff.2 hr'))]

theorem one_le_t (P : Hyperboloid) : 1 ≤ P.t := by simpa [form, polar] using one_le_form P (polar 0 0)

theorem exists_polar (P : Hyperboloid) (upper : 0 ≤ P.y) : ∃ r ≥ 0, ∃ θ ∈ Set.Icc 0 π, P = polar r θ := by
  have one_le := P.one_le_t
  let w : ℂ := ⟨P.x, P.y⟩
  have : sinh (arcosh P.t) = ‖w‖ := by
    rw [← sq_eq_sq₀ (sinh_nonneg_iff.2 (arcosh_nonneg one_le)) (norm_nonneg w), sinh_sq, cosh_arcosh one_le,
      Complex.sq_norm, Complex.normSq_mk]
    linear_combination -P.on_hyperboloid
  refine ⟨_, arcosh_nonneg one_le, w.arg, ⟨Complex.arg_nonneg_iff.2 upper, w.arg_le_pi⟩, ?_⟩
  ext <;> simp only [polar, this, cosh_arcosh one_le, Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg] <;> rfl

/-- A sector of angle `ψ ≤ π` is closed under nonnegative combinations. If `ψ = π`, so is its boundary. -/
theorem exists_polar_in_sector {P : Hyperboloid} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h₀ : 0 ≤ ψ) (h₁ : ψ ≤ π)
    (hx : P.x = a + b * cos ψ) (hy : P.y = b * sin ψ) :
    ∃ r ≥ 0, ∃ θ ∈ Set.Icc 0 ψ, P = polar r θ ∧ (θ = 0 ∨ θ = ψ ∨ ψ < π) := by
  have sin_nonneg := sin_nonneg_of_nonneg_of_le_pi h₀ h₁
  obtain ⟨r, hr, θ, ⟨θ₀, θ₁⟩, rfl⟩ := exists_polar P (hy ▸ mul_nonneg hb sin_nonneg)
  obtain rfl | pos := eq_or_lt_of_le hr
  · exact ⟨0, le_rfl, 0, ⟨le_rfl, h₀⟩, by simp [polar], .inl rfl⟩
  replace pos := sinh_pos_iff.2 pos
  simp only [polar] at hx hy
  refine ⟨r, hr, θ, ⟨θ₀, ?_⟩, rfl, ?_⟩
  · by_contra! beyond
    obtain lt | ge := lt_or_ge (θ - ψ) π
    · have : sinh r * sin (θ - ψ) = -(a * sin ψ) := by rw [sin_sub]; linear_combination cos ψ * hy - sin ψ * hx
      linarith [mul_pos pos (sin_pos_of_pos_of_lt_pi (sub_pos.2 beyond) lt), mul_nonneg ha sin_nonneg]
    · rw [show θ = π by linarith, show ψ = 0 by linarith, cos_pi, cos_zero] at hx
      linarith
  · by_contra! h
    obtain rfl := h₁.antisymm h.2.2
    rw [sin_pi, mul_zero] at hy
    exact (mul_pos pos (sin_pos_of_pos_of_lt_pi (θ₀.lt_of_ne' h.1) (θ₁.lt_of_ne h.2.1))).ne' hy

/-- A segment across a sector meets every ray of the sector. -/
theorem exists_between_polar (hr : 0 ≤ r) (hr' : 0 ≤ r') (h₀ : 0 ≤ t) (h₁ : t ≤ ψ) (h₂ : ψ ≤ π) :
    ∃ s ≥ 0, Between (polar r 0) (polar s t) (polar r' ψ) := by
  obtain rfl | hr := hr.eq_or_lt
  · exact ⟨0, le_rfl, by simp [Between, polar]⟩
  obtain rfl | h₀ := h₀.eq_or_lt
  · exact ⟨r, hr.le, by simp [Between]⟩
  obtain rfl | h₁ := h₁.eq_or_lt
  · exact ⟨r', hr', by simp [Between]⟩
  -- The combination of the two ends with the weights `a` and `b` points in the direction `t`.
  let a := sinh r' * sin (ψ - t)
  let b := sinh r * sin t
  have ha : 0 ≤ a := mul_nonneg (sinh_nonneg_iff.2 hr') (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
  have hb : 0 < b := mul_pos (sinh_pos_iff.2 hr) (sin_pos_of_pos_of_lt_pi h₀ (by linarith))
  have small {r} (hr : 0 ≤ r) (θ) : sinh r * cos θ < cosh r :=
    (mul_le_of_le_one_right (sinh_nonneg_iff.2 hr) (cos_le_one θ)).trans_lt (sinh_lt_cosh r)
  obtain ⟨k, hk, s, hs, hsinh, hcosh⟩ := exists_mul_sinh_mul_cosh (a := sinh r * sinh r' * sin ψ)
    (b := a * cosh r + b * cosh r') (mul_nonneg (by positivity) (sin_nonneg_of_nonneg_of_le_pi (by linarith) h₂))
    (calc _ = a * (sinh r * cos t) + b * (sinh r' * cos (ψ - t)) := by
            rw [show sin ψ = sin (ψ - t + t) by simp, sin_add]; simp only [a, b]; ring
        _ < _ := add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (small hr.le t).le ha)
            (mul_lt_mul_of_pos_left (small hr' _) hb))
  refine ⟨s, hs, between_of_combination (div_nonneg ha hk.le) (div_pos hb hk).le fun S => ?_⟩
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hk.ne']
  simp only [form, polar, cos_zero, sin_zero, a, b, sin_sub] at hcosh ⊢
  linear_combination S.t * hcosh - (S.x * cos t + S.y * sin t) * hsinh

/-! ## The metric gives the hyperboloid its usual topology -/

theorem continuous_coordinates : Continuous x ∧ Continuous y ∧ Continuous Hyperboloid.t := by
  have seen (r θ) : Continuous fun P => form P (polar r θ) := by
    simp only [← cosh_dist]
    fun_prop
  have along (θ) := (((seen 0 0).mul_const (cosh 1)).fun_sub (seen 1 θ)).div_const (sinh 1)
  have := (sinh_pos_iff.2 one_pos).ne'
  exact ⟨by simpa [form, polar, this] using along 0, by simpa [form, polar, this] using along (π / 2),
    by simpa [form, polar] using seen 0 0⟩

theorem continuous_of_coordinates {A : Type*} [TopologicalSpace A] {f : A → Hyperboloid}
    (hx : Continuous fun a => (f a).x) (hy : Continuous fun a => (f a).y) (ht : Continuous fun a => (f a).t) :
    Continuous f := by
  refine continuous_iff_continuousAt.2 fun a => tendsto_iff_dist_tendsto_zero.2 ?_
  have : Continuous fun a' => dist (f a') (f a) := by
    simp only [Hyperboloid.dist_eq]
    exact continuousOn_arcosh.comp_continuous (by unfold form; fun_prop) fun _ => one_le_form ..
  simpa using this.tendsto a

end HyperbolicNonsofic.Hyperboloid
