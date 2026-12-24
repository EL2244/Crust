import CircuitBounds.Definitions
import Shared.LinearAlgebra.Logb
/-!
# The factor Λ(x) = log² x · log log x
-/
namespace CircuitBounds.Algebraic
open Real Filter
variable {x y c : ℝ}

theorem two_le_log (hx : 4 ≤ x) : 2 ≤ logb 2 x := by
  exact_mod_cast (le_logb_iff_pow_le (k := 2) one_lt_two (by linarith)).2 (by linarith : (2 : ℝ) ^ 2 ≤ x)

theorem one_le_loglog (hx : 4 ≤ x) : 1 ≤ logb 2 (logb 2 x) := one_le_logb one_lt_two (two_le_log hx)

theorem one_le_Λ (hx : 4 ≤ x) : 1 ≤ Λ x :=
  one_le_mul_of_one_le_of_one_le (by nlinarith [two_le_log hx]) (one_le_loglog hx)

theorem Λ_le_Λ (hx : 4 ≤ x) (le : x ≤ y) : Λ x ≤ Λ y := by
  have := two_le_log hx
  have log_le := logb_two_le_logb_two (by linarith) le
  exact mul_le_mul (by gcongr) (logb_two_le_logb_two (by linarith) log_le) (by linarith [one_le_loglog hx]) (sq_nonneg _)

/-- A constant factor in the argument costs a constant factor. -/
theorem Λ_mul_le (hc : 1 ≤ c) (hx : 4 ≤ x) : Λ (c * x) ≤ (c + 2) ^ 3 * Λ x := by
  have scale {c x : ℝ} (hc : 0 < c) (hx : 2 ≤ x) : logb 2 (c * x) ≤ (c + 1) * logb 2 x := by
    rw [logb_mul hc.ne' (by linarith)]
    nlinarith [logb_two_le_self hc.le, one_le_logb one_lt_two hx]
  have large : 4 ≤ c * x := by nlinarith
  have := two_le_log hx
  have := two_le_log large
  have := one_le_loglog large
  have log_le : logb 2 (c * x) ≤ (c + 1) * logb 2 x := scale (by linarith) (by linarith)
  have loglog_le := (logb_two_le_logb_two (by linarith) log_le).trans (scale (by linarith) (two_le_log hx))
  calc Λ (c * x) ≤ ((c + 2) * logb 2 x) ^ 2 * ((c + 1 + 1) * logb 2 (logb 2 x)) :=
        mul_le_mul (by gcongr; linarith) loglog_le (by linarith) (sq_nonneg _)
    _ = _ := by unfold Λ; ring

theorem eventually_mul_Λ_le (c : ℝ) : ∀ᶠ n : ℕ in atTop, c * Λ n ≤ logb 2 n ^ 3 := by
  have slow : ∀ᶠ t : ℝ in atTop, c * logb 2 t ≤ t := by
    filter_upwards [((isLittleO_logb_id_atTop (b := 2)).const_mul_left c).eventuallyLE, eventually_ge_atTop 0] with t le nonneg
    exact (le_abs_self _).trans (le.trans_eq (abs_of_nonneg nonneg))
  filter_upwards [((tendsto_logb_atTop one_lt_two).comp tendsto_natCast_atTop_atTop).eventually slow] with n le
  calc c * Λ n = logb 2 n ^ 2 * (c * logb 2 (logb 2 n)) := by unfold Λ; ring
    _ ≤ logb 2 n ^ 2 * logb 2 n := mul_le_mul_of_nonneg_left le (sq_nonneg _)
    _ = _ := by ring

end CircuitBounds.Algebraic
