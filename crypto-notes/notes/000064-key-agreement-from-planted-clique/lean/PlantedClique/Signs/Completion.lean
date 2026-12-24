import Shared.LinearAlgebra.SingularValues
import Shared.LinearAlgebra.OperatorNormBounds
import Shared.LinearAlgebra.Frobenius

/-!
# Completing a matrix to one with orthonormal rows (Lemma 13.6)

A matrix `A` of norm at most 1 shortens noise, and fresh noise multiplied by √(1 - A Aᵀ) makes up the difference. The
paper has the parties compute this root approximately, and follows the error through the analysis. We analyze the exact
root, and leave its approximation to the machines, which approximate every probability anyway.

The root exists only if the norm is small. Where the paper replaces a matrix of large norm by 0, we scale it down.
-/

noncomputable section

namespace PlantedClique

open Matrix

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] {A : Matrix I J ℝ}

/-- The paper's A, made from its A₀. The matrix is scaled down in the rare case that its norm is large. The trace of a
high power measures the norm, and is easy to compute. -/
def shrink (A : Matrix I J ℝ) : Matrix I J ℝ := (max 1 (trace (((4 : ℝ) • (A * Aᵀ)) ^ Fintype.card I)))⁻¹ • A

/-- The paper's A′. -/
def complement (A : Matrix I J ℝ) : Matrix I I ℝ := (1 - A * Aᵀ).sqrt

/-- If the norm is large, then so is the trace. -/
private theorem two_mul_opNorm_le_trace (large : 1 ≤ 2 * A.opNorm) :
    2 * A.opNorm ≤ trace (((4 : ℝ) • (A * Aᵀ)) ^ Fintype.card I) := by
  have rows : Fintype.card I ≠ 0 := fun none => by
    have := Fintype.card_eq_zero_iff.1 none
    rw [Subsingleton.elim A 0, opNorm_zero] at large
    linarith
  have power := opNorm_pow_le_re_trace ((2 : ℝ) • Aᵀ) rows
  rw [opNorm_real_smul, opNorm_transpose, abs_two, conjTranspose_eq_transpose_of_trivial, transpose_smul,
    transpose_transpose, Matrix.smul_mul, Matrix.mul_smul, smul_smul] at power
  exact (le_self_pow₀ large (by omega)).trans (power.trans_eq (by norm_num))

/-- **Lemma 13.6,** for our completion. The matrix A always has a small norm. -/
theorem opNorm_shrink_le (A : Matrix I J ℝ) : (shrink A).opNorm ≤ 1 / 2 := by
  rw [shrink, opNorm_real_smul, abs_of_pos (by positivity), inv_mul_le_iff₀ (by positivity), ← div_eq_mul_one_div,
    le_div_iff₀' two_pos, le_max_iff]
  exact (le_total (2 * A.opNorm) 1).imp id two_mul_opNorm_le_trace

/-- **Lemma 13.6,** with 1/4 in place of 1/2. If A₀ has a small norm, then A = A₀. -/
theorem shrink_eq_self (h : A.opNorm ≤ 1 / 4) : shrink A = A := by
  have small : ((4 : ℝ) • (A * Aᵀ)).opNorm ≤ 1 / 2 := by
    rw [opNorm_real_smul, abs_of_pos four_pos]
    linarith [opNorm_mul_le_of_le h ((opNorm_transpose A).trans_le h)]
  rw [shrink, max_eq_left, inv_one, one_smul]
  calc _ ≤ Fintype.card I * (((4 : ℝ) • (A * Aᵀ)) ^ Fintype.card I).opNorm :=
        (le_abs_self _).trans (norm_trace_le_card_mul_opNorm (𝕜 := ℝ) _)
    _ ≤ Fintype.card I * (1 / 2) ^ Fintype.card I := by grw [opNorm_pow_le, small]
    _ ≤ 2 ^ Fintype.card I * (1 / 2) ^ Fintype.card I := by gcongr; exact_mod_cast Nat.lt_two_pow_self.le
    _ = 1 := by rw [← mul_pow]; norm_num

/-- Side by side, A and A′ have orthonormal rows. -/
theorem mul_transpose_add_complement (h : A.opNorm ≤ 1) : A * Aᵀ + complement A * (complement A)ᵀ = 1 := by
  have room : (1 - A * Aᵀ).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using
      Matrix.le_iff.1 ((opNorm_le_iff_conjTranspose_mul_self_le zero_le_one).1 ((opNorm_transpose A).trans_le h))
  rw [← conjTranspose_eq_transpose_of_trivial (complement A), complement, (posSemidef_sqrt _).isHermitian.eq,
    room.sqrt_mul_self, add_sub_cancel]

/-- Conversely, a part of a matrix with orthonormal rows has norm at most 1. -/
theorem opNorm_le_one_of_add_eq_one {J' : Type} [Fintype J'] {N : Matrix I J' ℝ} (h : A * Aᵀ + N * Nᵀ = 1) :
    A.opNorm ≤ 1 := by
  rw [← opNorm_transpose, opNorm_le_iff_conjTranspose_mul_self_le zero_le_one, Matrix.le_iff, ← h]
  simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose N

theorem opNorm_le_one_of_orthonormal (h : A * Aᵀ = 1) : A.opNorm ≤ 1 :=
  opNorm_transpose A ▸ opNorm_le_one_of_isometry (V := Aᵀ) h

theorem opNorm_complement_le (h : A.opNorm ≤ 1) : (complement A).opNorm ≤ 1 :=
  opNorm_le_one_of_add_eq_one ((add_comm _ _).trans (mul_transpose_add_complement h))

end PlantedClique
