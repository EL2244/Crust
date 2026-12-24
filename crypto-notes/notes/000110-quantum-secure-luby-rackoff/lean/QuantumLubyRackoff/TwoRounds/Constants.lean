import QuantumLubyRackoff.Method.Hybrid

/-! # The constant in Theorem 1.1

The paper leaves the constant open. We take 80, and have not tried to make it small. -/

namespace QuantumLubyRackoff.EvenMansour
open Finset
variable {q N : ℕ}

theorem sqrt_cube_div (q N : ℕ) : √(q ^ 3 / N) = q * √(q / N) := by
  rw [pow_succ, mul_div_assoc, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]

theorem errors_le (pos : 0 < q) :
    2 * (2 * q * (3 * (2 / √N)) + totalError (fun t => √(124 * (t / N)) + 2 / √N) q) ≤ 80 * √(q ^ 3 / N) := by
  have one_le : (1 : ℝ) ≤ q := mod_cast pos
  have embedding : 2 / √N ≤ 2 * √(q / N) := by
    rw [div_eq_mul_inv, ← Real.sqrt_inv, ← one_div]
    gcongr
  have each {t : ℕ} (le : t ≤ q) : √(124 * (t / N)) + 2 / √N ≤ 14 * √(q / N) := by
    have : √(124 * (t / N)) ≤ √(12 ^ 2 * (q / N)) := by gcongr; norm_num
    rw [Real.sqrt_mul (sq_nonneg 12), Real.sqrt_sq (by norm_num)] at this
    linarith
  have total := sum_le_sum fun t (mem : t ∈ range q) => add_le_add (each (mem_range.1 mem).le) (each (mem_range.1 mem))
  rw [sum_const, card_range, nsmul_eq_mul] at total
  rw [totalError, sqrt_cube_div]
  linarith [mul_le_mul_of_nonneg_left embedding (Nat.cast_nonneg q)]

/-- Beyond the range of Kim's embedding, the bound says nothing. -/
theorem one_le_bound (pos : 0 < q) (nonempty : 0 < N) (many : N < 4 * (2 * q + 1)) : 1 ≤ 80 * √(q ^ 3 / N) := by
  have one_le : (1 : ℝ) ≤ q := mod_cast pos
  have many : (N : ℝ) ≤ 16 * q := mod_cast (by omega : N ≤ 16 * q)
  have root : 1 / 4 ≤ √(q / N) := Real.le_sqrt_of_sq_le ((le_div_iff₀ (mod_cast nonempty)).2 (by linarith))
  rw [sqrt_cube_div]
  nlinarith

end QuantumLubyRackoff.EvenMansour
