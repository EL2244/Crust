import Majority.Statements.Formulas
import Shared.LinearAlgebra.GrowthTactic
import Shared.LinearAlgebra.Logb

/-!
# The factor (log n)^c

The exponent c = 2 · 10⁻⁶ is chosen so that 400000 c < 1. For ε = (log n)^(-c), the number M of Theorem 3.1 is then
smaller than every power of n.
-/

namespace Majority
open Filter Real

theorem gain_nonneg (n : ℕ) : 0 ≤ gain n := rpow_nonneg (logb_two_natCast_nonneg n) _

theorem gain_eq_zero {n : ℕ} (h : n ≤ 1) : gain n = 0 := by
  rw [gain, show logb 2 n = 0 by interval_cases n <;> simp, zero_rpow (by norm_num)]

theorem gain_mono : Monotone gain := fun m _ h =>
  rpow_le_rpow (logb_two_natCast_nonneg m) (logb_natCast_le_logb_natCast one_le_two h) (by norm_num)

theorem tendsto_gain : Tendsto gain atTop atTop :=
  (tendsto_rpow_atTop (by norm_num)).comp ((tendsto_logb_atTop one_lt_two).comp tendsto_natCast_atTop_atTop)

/-- For ε = 1 / gain n, the cube of M is much smaller than n. -/
theorem eventually_range_small {A : ℝ} (hA : 0 < A) :
    ∀ᶠ n : ℕ in atTop, A * ((2 : ℝ) ^ (gain n)⁻¹ ^ (-400000 : ℝ)) ^ 3 ≤ n := by
  have exponent (n : ℕ) : (gain n)⁻¹ ^ (-400000 : ℝ) = logb 2 n ^ (4 / 5 : ℝ) := by
    rw [gain, ← rpow_neg (logb_two_natCast_nonneg n), ← rpow_mul (logb_two_natCast_nonneg n)]
    exact congrArg _ (by norm_num)
  simp only [exponent]
  growth

end Majority
