import HypercubeSlicing.Slicing.Experiment

/-!
# A warm-up: no edge is sliced twice

In this case the plain product `ℓ₁ ⋯ ℓₘ` changes sign along every sliced edge, and (2.1) finds the vertex with no loss of a
logarithm. The proof of Theorem 1.1 does not use this file.
-/

namespace HypercubeSlicing

open Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} {ℓ : Fin m → Hyperplane ι}

/-- If the hyperplanes miss the vertices and no edge is sliced twice, then some vertex has at most `2 m` sliced edges. -/
theorem exists_vertex_of_sliced_once (hℓ : MissesVertices ℓ)
    (once : ∀ x i g h, (ℓ g).Slices x i → (ℓ h).Slices x i → g = h) : ∃ x, slicedEdgesAt ℓ x ≤ 2 * m := by
  classical
  have revealed {x i} : Sliced ℓ x i → ChangesSign (P ℓ 1) x i := by
    rintro ⟨g, slices⟩
    simp only [ChangesSign, P, Pi.one_apply, pow_one]
    rw [← prod_mul_distrib, ← mul_prod_erase univ _ (mem_univ g)]
    refine mul_neg_of_neg_of_pos slices (prod_pos fun h other => ?_)
    exact (mul_ne_zero (hℓ _ _) (hℓ _ _)).lt_or_gt.resolve_left fun too => ne_of_mem_erase other (once x i h g too slices)
  obtain ⟨x, best⟩ := (weightedBy (P ℓ 1)).exists_le_ex fun x => #{i | ChangesSign (P ℓ 1) x i}
  have few := best.trans (ex_signChanges_le (d := m) (hℓ.P_ne_zero 1) (by simpa using degreeLE_P ℓ 1))
  exact ⟨x, (card_le_card (monotone_filter_right _ fun _ _ => revealed)).trans (mod_cast few)⟩

end HypercubeSlicing
