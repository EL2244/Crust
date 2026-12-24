import Mathlib

/-! # The principal square root

We need it to be continuous on the closed upper half-plane, which holds because `Complex.sqrt` takes its limit from
above on the negative axis. -/

namespace Complex

variable {z w : ℂ}

theorem sq_sqrt (z : ℂ) : sqrt z ^ 2 = z := cpow_ofNat_inv_pow z 2

theorem re_sqrt (z : ℂ) : (sqrt z).re = √((‖z‖ + z.re) / 2) := cpow_inv_two_re z

theorem re_sqrt_nonneg (z : ℂ) : 0 ≤ (sqrt z).re := re_sqrt z ▸ Real.sqrt_nonneg _

theorem im_sqrt_nonneg (h : 0 ≤ z.im) : 0 ≤ (sqrt z).im := (Real.sqrt_nonneg _).trans (cpow_inv_two_im_eq_sqrt h).ge

theorem re_le_re_sqrt_sq (z : ℂ) : z.re ≤ (sqrt z).re ^ 2 := by
  have := congrArg re (sq_sqrt z)
  rw [sq, mul_re] at this
  linarith [mul_self_nonneg (sqrt z).im]

theorem re_sqrt_pos (h : z ∈ slitPlane) : 0 < (sqrt z).re := by
  rw [re_sqrt, Real.sqrt_pos]
  rcases h with h | h
  · positivity
  · linarith [(abs_lt.1 (abs_re_lt_norm.2 h)).1]

/-- A square root in the closed first quadrant is the principal one. -/
theorem sqrt_eq_of_sq_eq (h : w ^ 2 = z) (re : 0 ≤ w.re) (im : 0 ≤ w.im) : sqrt z = w := by
  have upper : 0 ≤ z.im := by rw [← h, sq, mul_im]; positivity
  refine (sq_eq_sq_iff_eq_or_eq_neg.1 ((sq_sqrt z).trans h.symm)).elim id fun e => ?_
  obtain ⟨e₁, e₂⟩ : (sqrt z).re = -w.re ∧ (sqrt z).im = -w.im := Complex.ext_iff.1 e
  apply Complex.ext <;> linarith [re_sqrt_nonneg z, im_sqrt_nonneg upper]

theorem sqrt_ofReal {x : ℝ} (h : 0 ≤ x) : sqrt x = (√x : ℝ) := sqrt_of_nonneg (zero_le_real.2 h)

theorem continuousOn_sqrt_im_nonneg : ContinuousOn sqrt {z | 0 ≤ z.im} := by
  have : Continuous fun z : ℂ => (√((‖z‖ + z.re) / 2) : ℝ) + (√((‖z‖ - z.re) / 2) : ℝ) * I := by fun_prop
  refine this.continuousOn.congr fun z (hz : 0 ≤ z.im) => ?_
  rw [sqrt_eq_real_add_ite, ite_eq_left hz, one_mul]

theorem hasDerivAt_sqrt' (h : z ∈ slitPlane) : HasDerivAt sqrt (2 * sqrt z)⁻¹ z :=
  (hasDerivAt_sqrt h).congr_deriv (by rw [neg_div, cpow_neg, one_div, sqrt, mul_inv_rev, div_eq_mul_inv])

end Complex
