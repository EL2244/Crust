import ThreeXors.Background.Library
import ThreeXors.Pads.Splitting.SpaceOfRemainders

/-! # One index set for two splittings

The two parts of a table are split separately, one with two levels of copies and the other with one (proof of
Proposition 18.25). Here the indices of both sets of products are placed in the single index set that a node of the tree
has. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 2048
namespace Pke.LocalGenerators
open Finset Pke.Keys

/-- The products of the first splitting keep the levels 0 and 1, and those of the second move to the level 2. -/
def combineIndices {g h : ℕ} (h6 : 6 ≤ h) : Keys.Node.Index g 2 ⊕ Keys.Node.Index g 1 → Keys.Node.Index g h
  | .inl j => (⟨j.1.1, by have := j.1.2; omega⟩, j.2)
  | .inr j => (⟨2, by omega⟩, j.2)

theorem combineIndices_injective {g h : ℕ} (h6 : 6 ≤ h) : Function.Injective (combineIndices (g := g) h6) := by
  rintro (⟨⟨i, hi⟩, s⟩ | ⟨⟨i, hi⟩, s⟩) (⟨⟨i', hi'⟩, s'⟩ | ⟨⟨i', hi'⟩, s'⟩) e <;>
    simp only [combineIndices, Prod.mk.injEq, Fin.mk.injEq] at e
  · obtain ⟨rfl, rfl⟩ := e; rfl
  · omega
  · omega
  · obtain ⟨-, rfl⟩ := e
    obtain rfl : i = i' := by omega
    rfl

end Pke.LocalGenerators
