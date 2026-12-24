import Shared.LinearAlgebra.Logb

/-!
# Powers and logarithms of the number of variables
-/

namespace Nechiporuk

open Real

variable {n : ℝ}

theorem rpow_three_halves (hn : 0 ≤ n) : n ^ (3 / 2 : ℝ) = n * √n := by
  rw [sqrt_eq_rpow, ← rpow_one_add' hn] <;> norm_num

theorem fourthRoot_sq (hn : 0 ≤ n) : (n ^ (1 / 4 : ℝ)) ^ 2 = √n := by
  rw [sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul hn]
  norm_num

theorem logb_le_fourthRoot (hn : 0 < n) : logb 2 n ≤ 4 * n ^ (1 / 4 : ℝ) := by
  have := logb_two_le_self (x := n ^ (1 / 4 : ℝ)) (by positivity)
  rw [logb, log_rpow hn, mul_div_assoc, ← logb] at this
  linarith

/-- A block of `ℓ` variables is long, or has few assignments. -/
theorem long_or_short (hn : 0 < n) (ℓ : ℕ) : logb 2 n ≤ 2 * ℓ ∨ √(2 ^ ℓ) ≤ n ^ (1 / 4 : ℝ) := by
  refine (le_total n ((2 ^ ℓ) ^ 2)).imp (fun h => ?_) fun h => ?_
  · simpa [← pow_mul'] using logb_le_logb_of_le one_lt_two hn h
  · exact sqrt_le_iff.2 ⟨by positivity, fourthRoot_sq hn.le ▸ le_sqrt_of_sq_le h⟩

end Nechiporuk
