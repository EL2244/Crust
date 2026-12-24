import Mathlib
import Foundations.Math.Growth

/-! # Facts about logarithms -/

noncomputable section
namespace CircuitMinimization
open Pke Filter

/-- The logarithm to the base 2. -/
abbrev log₂ (x : ℝ) : ℝ := Real.logb 2 x

theorem log₂_le_log₂ {x y : ℝ} (pos : 0 < x) (le : x ≤ y) : log₂ x ≤ log₂ y := Real.logb_le_logb_of_le one_lt_two pos le

theorem log₂_two_pow (k : ℕ) : log₂ ((2 ^ k : ℕ) : ℝ) = k := by
  rw [Nat.cast_pow, log₂, Real.logb_pow, Nat.cast_ofNat, Real.logb_self_eq_one one_lt_two, mul_one]

theorem log₂_le_log2_succ {n : ℕ} (pos : 0 < n) : log₂ n ≤ n.log2 + 1 :=
  (log₂_le_log₂ (Nat.cast_pos.2 pos) (Nat.cast_le.2 Nat.lt_log2_self.le)).trans ((log₂_two_pow _).trans (Nat.cast_succ _)).le

theorem log₂_le_of_le_sq {x y : ℝ} (pos : 0 < x) (le : x ≤ y ^ 2) : log₂ x ≤ 2 * log₂ y :=
  (log₂_le_log₂ pos le).trans (by rw [log₂, Real.logb_pow, Nat.cast_ofNat])

theorem log₂_tendsto : Tendsto (fun n : ℕ => log₂ n) atTop atTop :=
  (Real.tendsto_logb_atTop one_lt_two).comp tendsto_natCast_atTop_atTop

theorem log₂_rpow_tendsto {η : ℝ} (pos : 0 < η) : Tendsto (fun n : ℕ => log₂ n ^ η) atTop atTop := (tendsto_rpow_atTop pos).comp log₂_tendsto

/-- A factor k ≥ 1 stays at most k under a power between 0 and 1. -/
theorem rpow_le_mul_rpow {x y k a : ℝ} (nonneg : 0 ≤ x) (one : 1 ≤ k) (le : x ≤ k * y) (a_nonneg : 0 ≤ a) (a_le : a ≤ 1) :
    x ^ a ≤ k * y ^ a := by
  have y_nonneg : 0 ≤ y := (mul_nonneg_iff_of_pos_left (by linarith)).1 (nonneg.trans le)
  refine (Real.rpow_le_rpow nonneg le a_nonneg).trans ?_
  rw [Real.mul_rpow (by linarith) y_nonneg]
  exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le one a_le).trans (Real.rpow_one k).le) (Real.rpow_nonneg y_nonneg a)

/-- The logarithm is eventually below any multiple of any positive power. -/
theorem mul_log₂_le_rpow (k : ℝ) {η : ℝ} (pos : 0 < η) : ∀ᶠ x : ℝ in atTop, k * log₂ x ≤ x ^ η := by
  filter_upwards [((isLittleO_log_rpow_atTop pos).const_mul_left (k / Real.log 2)).bound one_pos, eventually_ge_atTop 0] with x le nonneg
  rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg nonneg η), div_mul_eq_mul_div, mul_div_assoc] at le
  exact (Real.le_norm_self _).trans le

end CircuitMinimization
