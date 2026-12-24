import MerklePuzzles.Statements
import MerklePuzzles.Graphs.Paths.Squaring
import MerklePuzzles.Models.Solvable

/-! # The problems of Theorems 12.3 and 12.4 reduce to cliques of weight zero -/

noncomputable section
namespace MerklePuzzles

variable [Scale] [Model] {good : Filter ℕ} {a : ℝ}

attribute [local instance] Grows.length

/-- The problem of Theorem 12.4 is the first question itself. -/
theorem cliques_solvable {k : ℕ} (le : 2 ≤ a) (cliques : FindsCliques k (fun N => N) good a) :
    ∀ P ∈ Set.range (zeroWeightClique k), Solvable good a P := by
  rintro _ ⟨c, rfl⟩
  exact Solvable.of_computes (cliques fun N => N ^ c) (.of_forall fun _ _ _ => decide_eq_true_iff)

/-- **Lemma 12.10.** The two questions about triangles solve all four problems of Theorem 12.3. -/
theorem triangles_solvable (le : 2 ≤ a) (triangles : FindsCliques 3 (fun N => N) good a)
    (edges : FindsTriangles (fun N => N) good a) : ∀ P ∈ triangleProblems, Solvable good a P := by
  rintro P (((triangle | ⟨c, rfl⟩) | ⟨c, rfl⟩) | ⟨c, rfl⟩)
  · exact cliques_solvable le triangles P triangle
  · exact Solvable.of_computes (edges fun N => N ^ c) (.of_forall fun _ _ _ _ _ => decide_eq_true_iff)
  · refine Solvable.of_computes ((edges.minPlus le fun N => N ^ c).step
      fun N _ Z (u v : Fin N) => Bounded.of (2 * N ^ c) (Z u v)) (.of_forall fun N Y _ u v => ?_)
    obtain ⟨z, eq⟩ := minPlus_attained (Y.1 · ·) (Y.2 · ·) u v
    rw [Bounded.val_of (by have := abs_le.1 (Y.1 u z).2; have := abs_le.1 (Y.2 z v).2; omega)]
    exact ⟨⟨z, eq⟩, Set.forall_mem_range.2 (minPlus_le (Y.1 · ·) (Y.2 · ·) u v)⟩
  · obtain ⟨f, computes, correct⟩ := edges.distances le c
    exact Solvable.of_computes computes (.of_forall correct)

end MerklePuzzles
