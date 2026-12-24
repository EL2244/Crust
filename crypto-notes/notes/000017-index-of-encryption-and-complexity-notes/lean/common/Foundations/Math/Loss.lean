import Mathlib

/-! A larger denominator makes up for a factor lost in an error bound. -/

noncomputable section

namespace Pke

theorem mul_one_div_le_one_div {a : ℝ} {s s' : ℕ} (pos : 0 < s) (h : a * s ≤ s') : a * (1 / s') ≤ 1 / s := by
  rcases s'.eq_zero_or_pos with rfl | pos'
  · simp
  · rwa [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]

end Pke
