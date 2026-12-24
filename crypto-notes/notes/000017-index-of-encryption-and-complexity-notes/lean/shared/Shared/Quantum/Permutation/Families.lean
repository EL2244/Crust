import Shared.Quantum.Permutation.Kim
import Shared.Quantum.Permutation.Products

/-! # The embedding of a family of random permutations -/

noncomputable section
namespace Shared.Quantum.IdealOracle
open Matrix Finset

/-- The same holds for a family of permutations, whose members can be relabeled separately. -/
theorem exists_family_embedding (M X : Type) [Fintype M] [DecidableEq M] [Fintype X] [DecidableEq X] :
    ∃ e : ((permutation X).family M).Embedding,
    (∀ t, 4 * t ≤ Fintype.card X → e.Close t (2 / √(Fintype.card X))) ∧
    ∀ (σ τ : M → Equiv.Perm X) I φ,
      e.W (I.image fun x => (x.1, σ x.1 x.2.1, τ x.1 x.2.2)) (fun m => τ m * φ m * (σ m)⁻¹) = e.W I φ := by
  obtain ⟨e, close, relabel⟩ := exists_permutation_embedding X
  refine ⟨e.family M, fun t ht => (close t ht).family (by positivity), fun σ τ I φ => ?_⟩
  rw [e.family_W, e.family_W]
  refine prod_congr rfl fun m _ => Eq.trans (congrArg (e.W · _) ?_) (relabel (σ m) (τ m) _ _)
  ext k
  rw [mem_slice, mem_image, relabelEntries, mem_map]
  constructor
  · rintro ⟨⟨j, k'⟩, h, ⟨⟩⟩
    exact ⟨k', mem_slice.2 h, rfl⟩
  · rintro ⟨k', h, rfl⟩
    exact ⟨(m, k'), mem_slice.1 h, rfl⟩

end Shared.Quantum.IdealOracle
