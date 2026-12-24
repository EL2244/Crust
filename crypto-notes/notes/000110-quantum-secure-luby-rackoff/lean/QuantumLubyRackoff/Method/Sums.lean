import QuantumLubyRackoff.Method.Hybrid
import Shared.LinearAlgebra.Estimates

/-! # Adding up the errors of the queries

For the Feistel networks, the error after `t` queries is a polynomial in √t. We bound the sum of these errors by telescoping. -/

namespace QuantumLubyRackoff
open Finset

theorem totalError_le_of_step (g F : ℝ → ℝ) (zero : F 0 = 0)
    (step : ∀ a b, a ≤ b → b ^ 2 = a ^ 2 + 1 → g a + g b ≤ F b - F a) (q : ℕ) : totalError (fun t => g √t) q ≤ F √q := by
  induction q with
  | zero => simp [totalError, zero]
  | succ q ih =>
    have := step √q √(q + 1 : ℕ) (Real.sqrt_le_sqrt (by simp))
      (by rw [Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _), Nat.cast_succ])
    simp only [totalError, sum_range_succ] at ih ⊢
    linarith

/-- Inequality (10.1). -/
theorem totalError_sqrt_le (q : ℕ) : totalError (fun t => √t) q ≤ 4 / 3 * √(q ^ 3) := by
  rw [Real.sqrt_pow q.cast_nonneg]
  exact totalError_le_of_step (fun a => a) (4 / 3 * · ^ 3) (by simp)
    (fun a b le next => by linear_combination 1 / 3 * pow_nonneg (sub_nonneg.2 le) 3 - (a + b) * next) q

end QuantumLubyRackoff
