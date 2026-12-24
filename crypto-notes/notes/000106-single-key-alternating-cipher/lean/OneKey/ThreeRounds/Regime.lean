import Shared.LinearAlgebra.Numerical

/-!
# The parameters

The explicit bound is less than 1 only if there are far fewer queries than keys. This file records what that gives us.
-/

noncomputable section
namespace OneKey.ThreeRounds
open Real

theorem two_pow_le_exp (m : ℕ) : 2 ^ m ≤ exp (m * (7 / 10)) := by
  rw [exp_nat_mul]
  gcongr
  numerical

/-- `q² / √N`, the paper's `ηN`. It is the number of keys that get a chain if the halves are shared out in the best way and
join only by luck. -/
def peak (n q : ℕ) : ℝ := q ^ 2 / √(2 ^ n)

/-- What one sampled entry costs. It is a little less than the paper's `L`. -/
def entryCost (n q : ℕ) : ℝ := log (2 ^ n / q) + 1

theorem peak_nonneg (n q : ℕ) : 0 ≤ peak n q := by
  unfold peak
  positivity

theorem peak_mul_sqrt (n q : ℕ) : peak n q * √(2 ^ n) = q ^ 2 := div_mul_cancel₀ _ (by positivity)

theorem peak_mul_two_pow (n q : ℕ) : peak n q * 2 ^ n = q ^ 2 * √(2 ^ n) := by
  rw [← peak_mul_sqrt n, mul_assoc, mul_self_sqrt (by positivity)]

theorem peak_sq (n q : ℕ) : peak n q ^ 2 = q ^ 4 / 2 ^ n := by
  rw [peak, div_pow, sq_sqrt (by positivity), ← pow_mul]

/-- The range of parameters in which the explicit bound says something. -/
structure Regime (n q : ℕ) : Prop where
  large : 64 ≤ n
  pos : 1 ≤ q
  sparse : (2 : ℝ) ^ 18 * n * q ≤ 2 ^ n
  small : 180 * peak n q ≤ 2 ^ n

/-- An entry is crowded if the number of chosen chains on it exceeds the square of this number. The square is about the
paper's `D`. -/
def crowd (n q : ℕ) : ℝ := 2001 / 1000 * (q / √(2 ^ n)) + 32 * n

theorem le_crowd (n q : ℕ) : 32 * n ≤ crowd n q := le_add_of_nonneg_left (by positivity)

theorem le_crowd_sq (n q : ℕ) : 4 * (1001 / 1000 * q ^ 2 / 2 ^ n) ≤ crowd n q ^ 2 := by
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right (by positivity)) 2)
  rw [mul_pow, div_pow (q : ℝ), sq_sqrt (by positivity), mul_div_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

namespace Regime

variable {n q : ℕ} (R : Regime n q)
include R

theorem le_n : (64 : ℝ) ≤ n := by exact_mod_cast R.large

theorem le_q : (1 : ℝ) ≤ q := by exact_mod_cast R.pos

theorem ratio : (2 : ℝ) ^ 24 * q ≤ 2 ^ n := by nlinarith [R.le_n, R.le_q, R.sparse]

theorem four_mul_le : 4 * q ≤ 2 ^ n := by
  have : (4 * q : ℝ) ≤ 2 ^ n := by linarith [R.ratio, R.le_q]
  exact_mod_cast this

theorem le_entryCost : 17 ≤ entryCost n q := by
  grw [entryCost, ← (le_div_iff₀ (by linarith [R.le_q])).2 R.ratio]
  numerical

theorem crowd_le : 10 ^ 6 * (3 / 2) * crowd n q ≤ √(2 ^ n) := by
  have growth (m : ℕ) (hm : 64 ≤ m) : (2 ^ 26 * m) ^ 2 ≤ 2 ^ m := by
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ m hm ih => rw [pow_succ 2 m]; nlinarith
  have second : 2 ^ 26 * (n : ℝ) ≤ √(2 ^ n) := le_sqrt_of_sq_le (by exact_mod_cast growth n R.large)
  have first : 2 ^ 24 * (q / √(2 ^ n)) ≤ √(2 ^ n) := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity), mul_self_sqrt (by positivity)]
    exact R.ratio
  rw [crowd]
  linarith [sqrt_nonneg (2 ^ n)]

end Regime
end OneKey.ThreeRounds
