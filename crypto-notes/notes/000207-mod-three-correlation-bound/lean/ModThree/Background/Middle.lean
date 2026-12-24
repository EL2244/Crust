import Shared.LinearAlgebra.Stirling

/-! # Smolensky's count: on `2ℓ + 1` bits, a few degrees around the middle hold few of the monomials -/

noncomputable section

namespace ModThree

open Finset Real

/-- The largest share of the monomials on `2ℓ + 1` bits that one degree holds. -/
def middle (ℓ : ℕ) : ℝ := (2 * ℓ + 1).choose ℓ / 2 ^ (2 * ℓ + 1)

/-- `D` degrees hold a share of at most `a` if `D² ≤ 3.14 a² (ℓ + 1)`, since each holds at most `1 / √(π (ℓ + 1))`. -/
theorem mul_middle_le {ℓ : ℕ} {D a : ℝ} (nonneg : 0 ≤ a) (h : D ^ 2 ≤ a ^ 2 * (3.14 * (ℓ + 1))) : D * middle ℓ ≤ a := by
  have wallis := Stirling.pi_mul_centralBinom_sq_le (ℓ + 1)
  rw [show (Nat.centralBinom (ℓ + 1) / 4 ^ (ℓ + 1) : ℝ) = middle ℓ by
    rw [Nat.centralBinom, Nat.mul_succ, Nat.choose_succ_succ, Nat.choose_symm_half, middle, pow_succ 2, pow_mul]
    push_cast; norm_num; ring, Nat.cast_succ] at wallis
  have := pi_gt_d2.le
  refine le_of_pow_le_pow_left₀ two_ne_zero nonneg ?_
  calc _ ≤ a ^ 2 * (π * (ℓ + 1)) * middle ℓ ^ 2 := by rw [mul_pow]; gcongr; exact h.trans (by gcongr)
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_of_le_one_right (sq_nonneg a) wallis

theorem sum_choose_add_le (ℓ m D : ℕ) : (∑ w ∈ range (m + D), (2 * ℓ + 1).choose w : ℕ) ≤
    (∑ w ∈ range m, (2 * ℓ + 1).choose w : ℕ) + D * middle ℓ * 2 ^ (2 * ℓ + 1) := by
  rw [middle, mul_assoc, div_mul_cancel₀ _ (by positivity), sum_range_add]
  norm_cast
  refine Nat.add_le_add_left ((sum_le_sum fun w _ => Nat.choose_le_middle _ _).trans_eq ?_) _
  simp [show (2 * ℓ + 1) / 2 = ℓ by omega]

theorem sum_choose_half (ℓ : ℕ) : ((∑ w ∈ range (ℓ + 1), (2 * ℓ + 1).choose w : ℕ) : ℝ) = 2 ^ (2 * ℓ + 1) / 2 := by
  rw [Nat.sum_range_choose_halfway, pow_succ, pow_mul]
  norm_num

/-- The monomials of degree at most `ℓ + D` are not many more than half. -/
theorem sum_choose_le (ℓ D : ℕ) :
    (∑ w ∈ range (ℓ + D + 1), (2 * ℓ + 1).choose w : ℕ) ≤ (1 / 2 + D * middle ℓ) * 2 ^ (2 * ℓ + 1) := by
  rw [add_right_comm]
  linarith [sum_choose_add_le ℓ (ℓ + 1) D, sum_choose_half ℓ]

/-- The monomials of degree at most `ℓ - D` are not many fewer than half. -/
theorem le_sum_choose {ℓ D : ℕ} (le : D ≤ ℓ) :
    (1 / 2 - D * middle ℓ) * 2 ^ (2 * ℓ + 1) ≤ (∑ w ∈ range (ℓ - D + 1), (2 * ℓ + 1).choose w : ℕ) := by
  have := sum_choose_add_le ℓ (ℓ - D + 1) D
  rw [show ℓ - D + 1 + D = ℓ + 1 by omega, sum_choose_half] at this
  linarith

end ModThree
