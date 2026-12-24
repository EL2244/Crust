import Shared.LinearAlgebra.Exponents
import Shared.LinearAlgebra.Growth
import Shared.LinearAlgebra.GrowthTactic
import SparseSearchToDecision.Definitions

/-!
# Rounded powers of `n`

Inequalities that hold for all large `n` are left to the shared tactic `growth`, which compares leading terms.
-/

namespace SparseSearchToDecision
open Filter

variable {σ γ : ℝ} {n n' : ℕ}

theorem power_le (n : ℕ) (σ : ℝ) : power n σ ≤ (n : ℝ) ^ σ := Nat.floor_le (Real.rpow_nonneg n.cast_nonneg σ)

theorem half_le_power (pos : 0 < n) (nonneg : 0 ≤ σ) : (n : ℝ) ^ σ / 2 ≤ power n σ :=
  (Nat.div_two_lt_floor (Real.one_le_rpow (Nat.one_le_cast.2 pos) nonneg)).le

theorem le_power (one_le : 1 ≤ σ) (n : ℕ) : n ≤ power n σ := by
  obtain rfl | pos := n.eq_zero_or_pos
  · exact Nat.zero_le _
  · exact Nat.le_floor (Real.self_le_rpow_of_one_le (Nat.one_le_cast.2 pos) one_le)

theorem power_mono (nonneg : 0 ≤ σ) (le : n ≤ n') : power n σ ≤ power n' σ :=
  Nat.floor_mono (Real.rpow_le_rpow n.cast_nonneg (Nat.cast_le.2 le) nonneg)

theorem power_mul_power_le (pos : 0 < n) : power n σ * power n γ ≤ power n (σ + γ) := by
  refine Nat.le_floor ?_
  rw [Nat.cast_mul, Real.rpow_add (Nat.cast_pos.2 pos)]
  exact mul_le_mul (power_le n σ) (power_le n γ) (Nat.cast_nonneg _) (Real.rpow_nonneg n.cast_nonneg σ)

theorem polyBounded_power (nonneg : 0 ≤ σ) : Shared.PolyBounded (power · σ) := by
  obtain ⟨c, lt⟩ := exists_nat_gt σ
  exact Shared.polyBounded_iff_eventually.2 ⟨c, by growth⟩

/-- With `m = n ^ σ`, the ratio `m² / n ^ t` is `n ^ (2σ - t)`. -/
theorem rpow_sq_div (pos : 0 < n) (σ : ℝ) (t : ℕ) : ((n : ℝ) ^ σ) ^ 2 / n ^ t = (n : ℝ) ^ (2 * σ - t) := by
  rw [Real.rpow_sub (Nat.cast_pos.2 pos), two_mul, Real.rpow_add (Nat.cast_pos.2 pos), Real.rpow_natCast, sq]

theorem power_sq_div_le (pos : 0 < n) (σ : ℝ) (t : ℕ) : (power n σ : ℝ) ^ 2 / n ^ t ≤ (n : ℝ) ^ (2 * σ - t) := by
  rw [← rpow_sq_div pos]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (power_le n σ) 2) (by positivity)

end SparseSearchToDecision
