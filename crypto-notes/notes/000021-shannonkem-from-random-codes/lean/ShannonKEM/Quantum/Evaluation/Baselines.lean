import Mathlib
import ShannonKEM.Definitions.Assumptions
/-!
# The size of a quantum baseline
-/
namespace ShannonKEM.KEM

/-- A test in integers, since (π/8)² lies between 0.154 and 0.156. -/
theorem SD.baseline_between (p : SD) (low high : ℕ)
    (h : 0 < p.r.descFactorial p.t ∧ 1000 * 2 ^ low * p.r.descFactorial p.t ≤ 154 * p.n.descFactorial p.t ∧
      156 * p.n.descFactorial p.t ≤ 2000 * 2 ^ high * p.r.descFactorial p.t) :
    2 ^ low ≤ p.quantumBaseline ∧ p.quantumBaseline ≤ 2 * 2 ^ high := by
  have pos : (0 : ℝ) < p.r.descFactorial p.t := by exact_mod_cast h.1
  have ratio : p.prange = p.n.descFactorial p.t / p.r.descFactorial p.t := by
    simp only [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
    exact (mul_div_mul_left _ _ (by exact_mod_cast p.t.factorial_pos.ne')).symm
  have lower : 1000 * 2 ^ low ≤ 154 * p.prange := by
    rw [ratio, ← mul_div_assoc, le_div_iff₀ pos]; exact_mod_cast h.2.1
  have upper : 156 * p.prange ≤ 2000 * 2 ^ high := by
    rw [ratio, ← mul_div_assoc, div_le_iff₀ pos]; exact_mod_cast h.2.2
  have nonneg : 0 ≤ p.prange := by rw [ratio]; positivity
  have grover : 154 / 1000 ≤ (Real.pi / 8) ^ 2 ∧ (Real.pi / 8) ^ 2 ≤ 156 / 1000 := by
    constructor <;> nlinarith [Real.pi_gt_d2, Real.pi_lt_d2]
  unfold SD.quantumBaseline
  exact ⟨by linarith [mul_le_mul_of_nonneg_right grover.1 nonneg],
    by linarith [mul_le_mul_of_nonneg_right grover.2 nonneg]⟩

end ShannonKEM.KEM
