import ThreeQueryLCC.Quadratic.Product
import Shared.LinearAlgebra.Frobenius

/-!
# Transposing a quadratic family (Lemma 7.3(c))

Transposing can make the noise much larger, but not if the matrices have few columns. The paper treats one column. For
`k` orthonormal columns, the noise grows by a factor of at most `k`.
-/

namespace ThreeQueryLCC

open Matrix Finset Realization

variable {X l m n : Type} [Fintype l] [Fintype m] [Fintype n] {M : X → Matrix l m ℝ} {L : ℝ}

/-- **Lemma 7.3(c).** A quadratic family can be transposed once it is restricted to the columns of `A`. -/
theorem IsQuadratic.transpose (h : IsQuadratic M L 1) (A : Matrix m n ℝ) :
    IsQuadratic (fun x => (M x * A)ᵀ) L (A.frobeniusNorm ^ 2) := by
  obtain ⟨U, _, G, size, small⟩ := isQuadratic_iff.1 h
  let G' : Realization (fun x => (M x * A)ᵀ) U :=
    { state := G.state
      block j i := ∑ h, A h j • G.block i h
      unit := G.unit
      symm j i := (transpose_sum _ _).trans (sum_congr rfl fun h _ => (G.symm i h).smul _)
      entry x j i := by
        simp only [sum_mulVec, dotProduct_sum, smul_mulVec, dotProduct_smul, G.entry, smul_eq_mul, transpose_apply,
          Matrix.mul_apply, mul_comm] }
  have defects (x k) : G'.defect x k = (G.defect x k * A)ᵀ := by
    rw [defect, defect, Matrix.sub_mul, transpose_sub, Matrix.smul_mul, transpose_smul, sub_left_inj]
    ext j i
    simp only [Realization.slice, G', of_apply, sum_mulVec, Finset.sum_apply, smul_mulVec, Pi.smul_apply, smul_eq_mul,
      transpose_apply, Matrix.mul_apply, mul_comm]
  have columns (x) : ∑ k, (G.defect x k * A).frobeniusNorm ^ 2 ≤ A.frobeniusNorm ^ 2 := by
    simp only [frobeniusNorm_sq_eq_sum_cols]
    rw [sum_comm]
    exact sum_le_sum fun j _ => (G.noise_eq x (A · j)).ge.trans ((small x _).trans_eq (one_mul _))
  refine isQuadratic_iff.2 ⟨U, _, G', size, fun x v => ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (columns x) (sq_nonneg _))
  rw [noise_eq, Finset.sum_mul]
  refine sum_le_sum fun k _ => ?_
  rw [defects, ← mul_pow, ← frobeniusNorm_transpose]
  exact pow_le_pow_left₀ (l2Norm_nonneg _) (l2Norm_mulVec_le_frobeniusNorm _ _) 2

end ThreeQueryLCC
