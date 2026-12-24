import Shared.LinearAlgebra.Estimates
import Shared.LinearAlgebra.GrowthTactic
import Shared.LinearAlgebra.Logb

/-! # Two estimates for Corollary 6.2(b) -/

namespace AnyHardCode.Sampled
open Real Filter

/-- With `2 n^(b+1) - 1` codes, it is very unlikely that none lies in a set of density `n^(-b) / 2`. -/
theorem eventually_miss_lt (b : ℕ) : ∀ᶠ n : ℕ in atTop, (1 - 1 / n ^ b / 2 : ℝ) ^ (2 * n ^ (b + 1) - 1) < 1 / (4 * 2 ^ n) := by
  have small : ∀ᶠ n : ℕ in atTop, exp (1 - n) < 1 / (4 * 2 ^ n) := by have := log_two_lt_one; growth
  filter_upwards [small, eventually_gt_atTop 0] with n small pos
  have density : (1 / n ^ b / 2 : ℝ) ≤ 1 := by grw [← one_le_pow₀ (Nat.one_le_cast.2 pos)]; norm_num
  have expected : (2 * n ^ (b + 1) - 1 : ℕ) * (1 / n ^ b / 2 : ℝ) = n - 1 / n ^ b / 2 := by
    rw [Nat.cast_pred (by positivity)]
    push_cast
    field
  exact (one_sub_pow_le_exp_neg_mul density _).trans_lt (small.trans_le' (exp_le_exp.2 (by linarith)))

/-- The size of `O(u)` trials with `O(u²)` steps each. The calls to graph isomorphism are absorbed by `m G ≤ m² + G²`. -/
theorem size_lt {u S : ℕ} (A B b G : ℕ) (hu : 1 ≤ u) (hS : 1 ≤ S) :
    (A * u + 1) * ((B * u ^ 2 + 2) * (S + b) + G) < S * ((A + 1) * (B + 2) * (b + 1) + (A + 1) ^ 2 + 1) * u ^ 3 + G ^ 2 := by
  have trials : A * u + 1 ≤ (A + 1) * u := by linarith
  have length : B * u ^ 2 + 2 ≤ (B + 2) * u ^ 2 := by nlinarith
  have step : S + b ≤ S * (b + 1) := by nlinarith
  have graphs : 2 * ((A + 1) * u) * G ≤ S * u * ((A + 1) * u) ^ 2 + G ^ 2 := by
    grw [two_mul_le_add_sq, ← Nat.le_mul_of_pos_left _ (Nat.mul_pos hS hu)]
  grw [trials, length, step]
  linarith [show 0 < S * u ^ 3 by positivity, Nat.zero_le ((A + 1) * u * G)]

end AnyHardCode.Sampled
