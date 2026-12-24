import Shared.LinearAlgebra.Frobenius

/-!
# Powers of a slightly changed matrix

If the first `J` powers of a matrix are bounded, then a change much smaller than `1 / J` keeps them bounded, and a
change of rank one also has little effect on their traces.
-/

namespace ThreeQueryLCC.FixedVectors

open Matrix Finset

variable {m : Type} [Fintype m] [DecidableEq m] {M E : Matrix m m ℝ} {J : ℕ} {Λ Λ' : ℝ}

/-- Equation (10.1). -/
theorem add_pow_eq_telescope (M E : Matrix m m ℝ) (j : ℕ) :
    (M + E) ^ j = M ^ j + ∑ h ∈ range j, (M + E) ^ h * E * M ^ (j - (h + 1)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ', pow_succ', ih, mul_add, Finset.mul_sum, add_mul M E (M ^ j)]
    simp only [Nat.add_sub_add_right, Nat.sub_zero, pow_succ', pow_zero, one_mul, mul_assoc]
    abel

theorem opNorm_add_pow_le (bounded : ∀ j ≤ J, (M ^ j).opNorm ≤ Λ) (small : 2 * J * Λ * E.opNorm ≤ 1) :
    ∀ j ≤ J, ((M + E) ^ j).opNorm ≤ 2 * Λ := by
  have hΛ := (opNorm_nonneg _).trans (bounded J le_rfl)
  intro j hj
  induction j using Nat.strong_induction_on with | _ j ih => ?_
  have term (h) (lt : h < j) : ((M + E) ^ h * E * M ^ (j - (h + 1))).opNorm ≤ 2 * Λ * E.opNorm * Λ :=
    opNorm_mul_le_of_le (opNorm_mul_le_of_le (ih h lt (by omega)) le_rfl) (bounded _ (by omega))
  rw [add_pow_eq_telescope]
  calc _ ≤ Λ + ∑ _ ∈ range j, 2 * Λ * E.opNorm * Λ := (opNorm_add_le _ _).trans <| add_le_add (bounded j hj) <|
        (opNorm_sum_le _ _).trans (sum_le_sum fun h lt => term h (mem_range.1 lt))
    _ ≤ Λ + J * (2 * Λ * E.opNorm * Λ) := by rw [sum_const, card_range, nsmul_eq_mul]; gcongr
    _ ≤ 2 * Λ := by linarith [mul_le_mul_of_nonneg_right small hΛ]

theorem abs_trace_pow_sub_le {u v : m → ℝ} (bounded : ∀ j ≤ J, (M ^ j).opNorm ≤ Λ)
    (bounded' : ∀ j ≤ J, ((M + vecMulVec u v) ^ j).opNorm ≤ Λ') {j : ℕ} (hj : j ≤ J) :
    |((M + vecMulVec u v) ^ j).trace - (M ^ j).trace| ≤ J * (Λ * Λ' * l2Norm v * l2Norm u) := by
  have hΛ := (opNorm_nonneg _).trans (bounded J le_rfl)
  have hΛ' := (opNorm_nonneg _).trans (bounded' J le_rfl)
  rw [add_pow_eq_telescope, trace_add, add_sub_cancel_left, trace_sum]
  calc _ ≤ ∑ _ ∈ range j, Λ * Λ' * l2Norm v * l2Norm u := (abs_sum_le_sum_abs _ _).trans <| sum_le_sum fun h lt => by
        have lt := mem_range.1 lt
        rw [trace_mul_cycle, mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
        refine (abs_dotProduct_mulVec_le _ _ _).trans ?_
        gcongr
        exact opNorm_mul_le_of_le (bounded _ (by omega)) (bounded' _ (by omega))
    _ ≤ _ := by rw [sum_const, card_range, nsmul_eq_mul]; gcongr

end ThreeQueryLCC.FixedVectors
