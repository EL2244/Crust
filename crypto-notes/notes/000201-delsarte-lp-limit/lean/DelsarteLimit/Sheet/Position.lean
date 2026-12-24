import DelsarteLimit.Sheet.BoundaryValues
import DelsarteLimit.Sheet.SaddleWeights
import Shared.ComplexAnalysis.Maximum

/-! # The ring lies in the unit disc

The point of the ring that belongs to `q` is `t = φ' / (1 - q φ')`. We show that `|t| ≤ 1`, that `Re t ≥ 0`, and that
`t` is neither `0` nor `1`. That is all we use about the map from `q` to `t` away from the boundary. -/

open Set

namespace DelsarteLimit.Construction

variable {k σ : ℝ} {q : ℂ}

/-- `t ≠ 0`. The integrand of `φ'` lies in the fourth quadrant, so its real part exceeds its imaginary part. -/
theorem φ'_ne_zero (hk : k ∈ Ioc 0 1) (hq : q ∈ quarter) : φ' k q ≠ 0 := by
  have lt : (φ' k q).im < (φ' k q).re := by
    have := neZero_law hk
    have int := integrable_integrand hk hq
    rw [re_φ' hk hq, im_φ' hk hq]
    refine integral_lt_integral_of_ae_lt int.im int.re ((ae_law hk).mono fun d hd => ?_)
    have ne := denominator_ne_zero hk hq hd
    have re : 0 ≤ (radical k q + 2 * q * d).re := by simp; linarith [radical_re_nonneg k q, mul_nonneg hq.1 hd.1.le]
    have im : 0 ≤ (radical k q + 2 * q * d).im := by simp; linarith [radical_im_nonneg hk hq, mul_nonneg hq.2.1 hd.1.le]
    generalize radical k q + 2 * q * d = D at ne re im
    have := (norm_pos_iff.2 ne).trans_le (Complex.norm_le_abs_re_add_abs_im D)
    rw [abs_of_nonneg re, abs_of_nonneg im] at this
    rw [one_div, Complex.inv_re, Complex.inv_im]
    exact div_lt_div_of_pos_right (by linarith) (Complex.normSq_pos.2 ne)
  intro zero
  simp [zero] at lt

/-- The real part of `1 / φ'` is at least that of `2 q`, by the Cauchy–Schwarz inequality. -/
theorem le_re_φ' (hk : k ∈ Ioc 0 1) (hq : q ∈ quarter) : 2 * q.re * ‖φ' k q‖ ^ 2 ≤ (φ' k q).re := by
  rw [re_φ' hk hq]
  refine norm_average_sq_le hk (integrable_integrand hk hq).re (by linarith [hq.1]) fun d _ => ?_
  rw [Complex.sq_norm, one_div, Complex.normSq_inv, Complex.inv_re, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right (by simpa using radical_re_nonneg k q) (Complex.normSq_nonneg _)

/-- Likewise the imaginary part of `1 / φ'` is at least that of `2 q`. -/
theorem le_neg_im_φ' (hk : k ∈ Ioc 0 1) (hq : q ∈ quarter) : 2 * q.im * ‖φ' k q‖ ^ 2 ≤ -(φ' k q).im := by
  rw [im_φ' hk hq, ← MeasureTheory.integral_neg]
  refine norm_average_sq_le hk (integrable_integrand hk hq).im.neg (by linarith [hq.2.1]) fun d _ => ?_
  rw [Complex.sq_norm, one_div, Complex.normSq_inv, Complex.inv_im, ← div_eq_mul_inv, neg_div, neg_neg]
  exact div_le_div_of_nonneg_right (by simpa using radical_im_nonneg hk hq) (Complex.normSq_nonneg _)

private theorem of_mul_φ'_eq_one (hk : k ∈ Ioc 0 1) (hq : q ∈ quarter) {w : ℂ} (h : w * φ' k q = 1) :
    2 * q.re ≤ w.re ∧ 2 * q.im ≤ w.im := by
  have pos := Complex.normSq_pos.2 (φ'_ne_zero hk hq)
  rw [eq_inv_of_mul_eq_one_left h, Complex.inv_re, Complex.inv_im, le_div_iff₀ pos, le_div_iff₀ pos,
    ← Complex.sq_norm]
  exact ⟨le_re_φ' hk hq, le_neg_im_φ' hk hq⟩

/-- `t` is finite. -/
theorem one_sub_mul_φ'_ne_zero (hk : k ∈ Ioc 0 1) (hq : q ∈ quarter) : 1 - q * φ' k q ≠ 0 := by
  intro h
  obtain ⟨re, im⟩ := of_mul_φ'_eq_one hk hq (sub_eq_zero.1 h).symm
  obtain rfl : q = 0 := Complex.ext (by simp; linarith [hq.1]) (by simp; linarith [hq.2.1])
  simp at h

/-- `t ≠ 1`. -/
theorem one_sub_one_add_mul_φ'_ne_zero (hk : k ∈ Ioc 0 1) (hq : q ∈ quarter) : 1 - (1 + q) * φ' k q ≠ 0 := by
  intro h
  have im : 2 * q.im ≤ q.im := by simpa using (of_mul_φ'_eq_one hk hq (sub_eq_zero.1 h).symm).2
  have real : q = q.re := Complex.ext rfl (by simp; linarith [hq.2.1])
  rw [real, φ'_ofReal] at h
  have : 1 - (1 + q.re) * realSlope k q.re = 0 := by exact_mod_cast h
  linarith [one_add_mul_realSlope_lt hk ⟨hq.1, (Complex.re_le_norm q).trans hq.2.2⟩]

/-- `Re t ≥ 0`, that is, `|z| ≤ 1`. -/
theorem norm_z_le (hk : k ∈ Ioc 0 1) (hq : q ∈ quarter) : ‖1 - (1 + q) * φ' k q‖ ≤ ‖1 + (1 - q) * φ' k q‖ := by
  apply Real.sqrt_le_sqrt
  have := le_re_φ' hk hq
  rw [Complex.sq_norm, Complex.normSq_apply] at this
  simp [Complex.normSq_apply]
  linarith [mul_nonneg hq.1 (add_nonneg (sq_nonneg (φ' k q).re) (sq_nonneg (φ' k q).im))]

/-- `|t| ≤ 1` on the slit and on the cut, from the values of `φ'` there. -/
private theorem norm_t_le_on_axis (hσ : σ ∈ Ioc 0 1) {s : ℝ} (hs : s ∈ Icc 0 1) :
    ‖φ' (modulus σ) (s * Complex.I)‖ ≤ ‖1 - s * Complex.I * φ' (modulus σ) (s * Complex.I)‖ := by
  have pos : 0 < 1 + s ^ 2 := by positivity
  apply Real.sqrt_le_sqrt
  rcases le_total s σ with h | h
  · obtain ⟨x, hx, eq⟩ := exists_φ'_on_slit hσ ⟨hs.1, h⟩
    have x₁ : x ≤ 1 := by linarith [hx.2, one_sub_two_beta_le (modulus_mem hσ), (modulus_mem hσ).2]
    have : 0 ≤ (1 - x ^ 2) * (1 - s ^ 2) / (1 + s ^ 2) ^ 2 :=
      div_nonneg (mul_nonneg (sub_nonneg.2 (pow_le_one₀ hx.1 x₁)) (sub_nonneg.2 (pow_le_one₀ hs.1 hs.2))) (sq_nonneg _)
    refine sub_nonneg.1 (this.trans_eq ?_)
    simp [eq, Complex.normSq_apply]
    field_simp
    ring
  · obtain ⟨y, ⟨y₀, hy⟩, eq⟩ := φ'_on_cut hσ ⟨h, hs.2⟩
    rw [le_div_iff₀ pos] at hy
    have : y ≤ 1 / 2 := le_of_mul_le_mul_right (by linarith [sq_nonneg (1 - s)]) pos
    have := mul_self_le_mul_self y₀.le (show y ≤ 1 - s * y by linarith [mul_le_of_le_one_left y₀.le hs.2])
    simp [eq, Complex.normSq_apply]
    linarith

/-- `|t| ≤ 1` on the circle, where `|t| = J / (1 - J)`. -/
private theorem norm_t_le_on_circle (hk : k ∈ Ioc 0 1) (hq : q ∈ quarter) (norm : ‖q‖ = 1) :
    ‖φ' k q‖ ≤ ‖1 - q * φ' k q‖ := by
  have nonneg := Real.sqrt_nonneg (1 - k ^ 2 * q.im ^ 2)
  refine le_trans ?_ (Complex.re_le_norm _)
  rw [show ‖φ' k q‖ = ‖q * φ' k q‖ by rw [norm_mul, norm, one_mul], J_on_circle hk hq norm,
    Complex.norm_of_nonneg (J_pos hk nonneg).le, Complex.sub_re, Complex.one_re, Complex.ofReal_re]
  linarith [J_le_half hk nonneg]

/-- `|t| ≤ 1` on the real axis. -/
private theorem norm_t_le_on_real (hk : k ∈ Ioc 0 1) {x : ℝ} (hx : x ∈ Icc 0 1) : ‖φ' k x‖ ≤ ‖1 - x * φ' k x‖ := by
  refine le_trans ?_ (Complex.re_le_norm _)
  rw [φ'_ofReal, Complex.norm_of_nonneg (realSlope_pos hk hx.1).le, Complex.sub_re, Complex.one_re,
    Complex.re_ofReal_mul, Complex.ofReal_re]
  linarith [one_add_mul_realSlope_lt hk hx]

/-- `|t| ≤ 1` on the whole quarter disc, by the maximum principle. -/
theorem norm_t_le (hσ : σ ∈ Ioc 0 1) (hq : q ∈ quarter) : ‖φ' (modulus σ) q‖ ≤ ‖1 - q * φ' (modulus σ) q‖ := by
  have hk := modulus_mem hσ
  let t (q : ℂ) : ℂ := φ' (modulus σ) q / (1 - q * φ' (modulus σ) q)
  have iff {q : ℂ} (hq : q ∈ quarter) : ‖t q‖ ≤ 1 ↔ ‖φ' (modulus σ) q‖ ≤ ‖1 - q * φ' (modulus σ) q‖ := by
    rw [norm_div, div_le_one (norm_pos_iff.2 (one_sub_mul_φ'_ne_zero hk hq))]
  have gradient : DifferentiableOn ℂ (φ' (modulus σ)) openQuarter :=
    (differentiableOn_φ' hk).mono fun _ h => extendedHalfDisc_subset_domain hk (halfDisc_subset h.1)
  have holomorphic : DifferentiableOn ℂ t openQuarter :=
    gradient.fun_div (by fun_prop) fun q h => one_sub_mul_φ'_ne_zero hk (openQuarter_subset_quarter h)
  have continuous : ContinuousOn t quarter :=
    (continuousOn_φ' hk).div (continuousOn_const.sub (continuousOn_id.mul (continuousOn_φ' hk)))
      fun _ => one_sub_mul_φ'_ne_zero hk
  refine (iff hq).1 (holomorphic.norm_le_of_boundary isOpen_openQuarter openQuarter_subset_quarter isCompact_quarter
    continuous (fun q hq boundary => (iff hq).2 ?_) q hq)
  -- A boundary point lies on the imaginary axis, on the real axis or on the circle.
  rcases hq.1.eq_or_lt with re | re
  · rw [eq_mul_I re.symm]
    exact norm_t_le_on_axis hσ ⟨hq.2.1, (Complex.im_le_norm q).trans hq.2.2⟩
  rcases hq.2.1.eq_or_lt with im | im
  · rw [show q = q.re from Complex.ext rfl im.symm]
    exact norm_t_le_on_real hk ⟨hq.1, (Complex.re_le_norm q).trans hq.2.2⟩
  · exact norm_t_le_on_circle hk hq (hq.2.2.eq_or_lt.resolve_right fun lt => boundary ⟨⟨re, lt⟩, im⟩)

end DelsarteLimit.Construction
