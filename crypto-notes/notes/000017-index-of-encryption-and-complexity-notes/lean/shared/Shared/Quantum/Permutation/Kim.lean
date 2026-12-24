import Shared.Quantum.Permutation.Definitions
import Shared.Quantum.Permutation.Estimate

/-! # Kim's embedding of a random permutation

The isometries are Kim's, and are built in Construction.lean. The proof of the estimate avoids Specht modules. By symmetry
(Central.lean) it is enough to test common eigenvectors, and for these a direct count (Transpositions.lean) takes the place
of the hook length formula. -/

noncomputable section
namespace Shared.Quantum.IdealOracle
open Matrix Finset Kim

/-- Kim's embedding has the error 2/√N up to the degree N/4, and it commutes with relabeling. -/
theorem exists_permutation_embedding (X : Type) [Fintype X] [DecidableEq X] : ∃ e : (permutation X).Embedding,
    (∀ t, 4 * t ≤ Fintype.card X → e.Close t (2 / √(Fintype.card X))) ∧
    ∀ σ τ I φ, e.W (relabelEntries σ τ I) (τ * φ * σ⁻¹) = e.W I φ := by
  refine ⟨embedding answer_injective, fun t ht z ψ hψ => ?_, fun σ τ I φ => ?_⟩
  · have := norm₂_le_sqrt_mul (normSq_defect z ht ψ)
    rwa [defect, ← mulVec_mulVec, sub_mulVec (1 : Op (Equiv.Perm X)), one_mulVec, above_of_mem_degreeLE hψ t.lt_succ_self, sub_zero,
      sub_mulVec, ← mulVec_mulVec, ← mul_div_assoc, Real.sqrt_div (by norm_num), Real.sqrt_mul_self zero_le_two] at this
  · exact congrFun (congrFun ((relabeling σ τ).embed (S := fun _ => True) (S' := fun _ => True) fun _ => Iff.rfl) I) φ

end Shared.Quantum.IdealOracle
