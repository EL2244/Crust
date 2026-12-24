import Mathlib
import Shared.LinearAlgebra.Estimates

/-! # Bounds on sinc x = sin x / x

A search whose trials halve in length fails with probability `(sinc x)²`. This falls until `x = π`, and never again exceeds 0.048. -/

noncomputable section
namespace EKEX
open Real
variable {a x : ℝ}

theorem cos_le_parabola (pos : 0 < x) (top : x ≤ 1.58) : cos x ≤ 1 - 0.39 * x ^ 2 := by
  obtain ⟨v, rfl⟩ : ∃ v, x = 2 * v := ⟨x / 2, by ring⟩
  have pos : 0 < v := by linarith
  have : 0.89 * v ≤ sin v := by
    linarith [sin_gt_sub_cube pos, mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pos.le (by linarith : v ≤ 0.79) 2) pos.le]
  rw [cos_two_mul, cos_sq']
  linarith [pow_le_pow_left₀ (by linarith) this 2, sq_nonneg v]

theorem sinc_le_sinc (pos : 0 < a) (le : a ≤ x) (top : x ≤ π) : sinc x ≤ sinc a := by
  have x0 := pos.trans_le le
  rw [sinc_eq_dslope, dslope_of_ne _ x0.ne', dslope_of_ne _ pos.ne']
  exact strictConcaveOn_sin_Icc.concaveOn.slope_anti ⟨le_rfl, pi_nonneg⟩ ⟨⟨pos.le, le.trans top⟩, pos.ne'⟩ ⟨⟨x0.le, top⟩, x0.ne'⟩ le

theorem abs_sin_le_of_pi_le (late : π ≤ x) : |sin x| ≤ 0.219 * x := by
  rcases le_total 4.567 x with far | near
  · linarith [abs_sin_le_one x]
  obtain ⟨v, rfl⟩ : ∃ v, x = π / 2 - v + π := ⟨3 * π / 2 - x, by ring⟩
  have pos : 0 < v := by linarith [pi_gt_d4]
  rw [sin_add_pi, sin_pi_div_two_sub, abs_neg, abs_of_nonneg (cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩)]
  linarith [cos_le_parabola pos (by linarith [pi_lt_d4]), sq_nonneg (v - 0.28), pi_gt_d4]

theorem sinc_sq_le (pos : 0 < a) (le : a ≤ x) : sinc x ^ 2 ≤ max 0.048 (sinc a ^ 2) := by
  have x0 := pos.trans_le le
  rcases le_total x π with early | late
  · refine le_max_of_le_right (pow_le_pow_left₀ ?_ (sinc_le_sinc pos le early) 2)
    exact sinc_of_ne_zero x0.ne' ▸ div_nonneg (sin_nonneg_of_nonneg_of_le_pi x0.le early) x0.le
  · refine le_max_of_le_left ?_
    rw [sinc_of_ne_zero x0.ne', div_pow, div_le_iff₀ (by positivity), ← sq_abs]
    linarith [pow_le_pow_left₀ (abs_nonneg _) (abs_sin_le_of_pi_le late) 2, sq_nonneg x]

theorem sinc_two_mul (pos : 0 < x) : sinc (2 * x) = cos x * sinc x := by
  rw [sinc_of_ne_zero (by positivity), sinc_of_ne_zero pos.ne', sin_two_mul]; field_simp

theorem one_sub_le_sinc_sq (pos : 0 < x) (small : x ≤ 1) : 1 - x ≤ sinc x ^ 2 := by
  have : 1 - x / 2 ≤ sinc x := by
    rw [sinc_of_ne_zero pos.ne', le_div_iff₀ pos]
    linarith [sin_gt_sub_cube pos, mul_le_mul_of_nonneg_left small (sq_nonneg x), sq_nonneg x]
  linarith [pow_le_pow_left₀ (by linarith) this 2, sq_nonneg x]

theorem cos_sq_le_add (x y : ℝ) : cos x ^ 2 ≤ cos y ^ 2 + |x - y| := by
  have := (le_abs_self _).trans (abs_cos_sub_cos_le (2 * x) (2 * y))
  rw [cos_two_mul, cos_two_mul, ← mul_sub, abs_mul, abs_two] at this
  linarith

end EKEX
