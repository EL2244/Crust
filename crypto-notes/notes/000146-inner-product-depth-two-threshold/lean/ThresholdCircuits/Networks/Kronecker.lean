import Shared.LinearAlgebra.OperatorNormBounds

/-! # The norm of a tensor product of many matrices -/

noncomputable section

namespace ThresholdCircuits

open Finset Matrix

variable {α R 𝕜 : Type} {N : ℕ}

/-- The tensor product of the matrices `A i`. -/
def tensor [CommMonoid R] (A : Fin N → Matrix α α R) : Matrix (Fin N → α) (Fin N → α) R :=
  .of fun r c => ∏ i, A i (r i) (c i)

/-- The operator norm of a tensor product is at most the product of the norms. -/
theorem opNorm_tensor_le [Fintype α] [RCLike 𝕜] (A : Fin N → Matrix α α 𝕜) : (tensor A).opNorm ≤ ∏ i, (A i).opNorm := by
  induction N with
  | zero =>
    refine opNorm_le_bound (by simp) fun v => le_of_eq ?_
    rw [Fin.prod_univ_zero, one_mul]
    refine congrArg _ (funext fun r => ?_)
    simpa [mulVec, dotProduct, tensor] using congrArg v (Subsingleton.elim _ r)
  | succ N ih =>
    rw [Fin.prod_univ_succ, ← opNorm_submatrix_equiv _ (Fin.consEquiv _) (Fin.consEquiv _)]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (ih _) (opNorm_nonneg _))
    rw [← opNorm_kronecker]
    congr 1
    ext r c
    simp [tensor, Fin.prod_univ_succ, Fin.consEquiv_apply]

end ThresholdCircuits
