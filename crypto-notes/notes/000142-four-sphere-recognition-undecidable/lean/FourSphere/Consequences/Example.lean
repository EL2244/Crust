import FourSphere.Definitions.Complexes

/-!
# An example of a bistellar move

Starring one facet of the boundary of the 5-simplex gives a 4-sphere with seven vertices. One bistellar move takes the
new vertex out again.
-/
namespace FourSphere.SimplicialComplex

open Finset

/-- The boundary of the 5-simplex, with the new vertex 6 in the middle of the facet `{0, …, 4}`. -/
def starredSphere : SimplicialComplex where
  faces := (range 7).powerset.filter fun σ => ¬range 5 ⊆ σ ∧ ¬{5, 6} ⊆ σ
  down_closed σ hσ τ h := by
    simp only [mem_filter, mem_powerset] at hσ ⊢
    exact ⟨h.trans hσ.1, fun k => hσ.2.1 (k.trans h), fun k => hσ.2.2 (k.trans h)⟩

/-- This complex is exactly one move away from the boundary of the 5-simplex. -/
theorem one_move_away :
    starredSphere.WithinMoves 1 (simplexBoundary 5) ∧ ¬starredSphere.WithinMoves 0 (simplexBoundary 5) := by
  have old (σ) : σ ∈ starredSphere.faces ↔ (∀ v ∈ σ, v < 7) ∧ (∃ v < 5, v ∉ σ) ∧ (5 ∈ σ → 6 ∉ σ) := by
    simp [starredSphere, subset_iff]
  have new (σ) : σ ∈ (simplexBoundary 5).faces ↔ σ ⊂ range 6 := by
    simp only [simplexBoundary, mem_filter, mem_powerset]
    exact ⟨fun h => ⟨h.1, fun k => by simpa using (card_le_card k).trans h.2⟩,
      fun h => ⟨h.1, Nat.le_of_lt_succ (card_lt_card h)⟩⟩
  have proper (σ τ : Finset ℕ) : σ ⊂ τ ↔ (∀ v ∈ σ, v ∈ τ) ∧ ∃ v ∈ τ, v ∉ σ := and_congr .rfl not_subset
  refine ⟨.inr ⟨simplexBoundary 5, ⟨{6}, range 5, by simp, by simp, by simp, by simp [old], fun σ => ?_, fun σ => ?_⟩,
    1, by simp⟩, ?_⟩
  · simp only [old, proper, singleton_subset_iff, mem_union, mem_singleton, mem_range]
    clear * -
    grind
  · simp only [old, new, proper, subset_iff, mem_union, mem_singleton, mem_range]
    clear * -
    grind (splits := 30)
  · -- Without a move, the vertices 5 and 6 would be joined by an edge.
    rintro ⟨π, iso⟩
    have five := (iso {5}).1 ((old _).2 (by decide))
    have six := (iso {6}).1 ((old _).2 (by decide))
    refine absurd ((old _).1 ((iso {5, 6}).2 ?_)) (by decide)
    simpa [simplexBoundary, insert_subset_iff, (card_insert_le _ _).trans] using And.intro five six

end FourSphere.SimplicialComplex
