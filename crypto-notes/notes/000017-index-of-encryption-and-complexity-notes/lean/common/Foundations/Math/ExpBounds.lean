import Mathlib

/-! Elementary estimates of the exponential function. -/

noncomputable section

namespace Pke

theorem two_pow_le_exp (n : ℕ) : (2 : ℝ) ^ n ≤ Real.exp n := by
  rw [← mul_one (n : ℝ), Real.exp_nat_mul]
  exact pow_le_pow_left₀ zero_le_two (by linarith [Real.add_one_le_exp 1]) n

theorem exp_neg_le_one_sub_half {x : ℝ} (pos : 0 ≤ x) (le : x ≤ 1) : Real.exp (-x) ≤ 1 - x / 2 := by
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos x)]
  calc 1 ≤ (1 - x / 2) * (x + 1) := by nlinarith
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp x) (by linarith)

theorem exp_le_one_add_two_mul {x : ℝ} (pos : 0 ≤ x) (le : x ≤ 1 / 2) : Real.exp x ≤ 1 + 2 * x := by
  refine (Real.exp_bound_div_one_sub_of_interval pos (by linarith)).trans ?_
  rw [div_le_iff₀ (by linarith)]
  nlinarith

end Pke
