import PolynomialFactoring.Group.Quadrangle
import PolynomialFactoring.Group.Triangles
import PolynomialFactoring.Group.Separation
import PolynomialFactoring.Group.SingleValued
import PolynomialFactoring.Group.Completion
import PolynomialFactoring.Group.Abelian

/-!
# A stuck coloring hides a vector space (Sections 12 and 13)

This is Proposition 13.3. The space serves to reach a contradiction in Section 14.
-/

noncomputable section

namespace PolynomialFactoring.Coloring

open Classical Finset

variable {Ω : Type} [Fintype Ω] (M : Coloring Ω)

/-- **Proposition 12.1.** If some point is not definable, then there is an invariant group of rank one once two short
tuples are fixed. -/
theorem exists_group (deep : 2 * rounds Ω + 2 ≤ M.depth) {a : Ω} (h : M.rank a = 1) :
    ∃ N : Coloring Ω, N.Refines M ∧ N.depth + 2 = M.depth ∧
      ∃ (G : Type) (_ : Group G) (_ : Coding Ω G), N.HidesGroup G := by
  -- The correlated quadruples form a partial Latin square,
  obtain ⟨M₁, finer₁, depth₁, ⟨square⟩⟩ := exists_latinSquare (by omega) h
  -- whose curves can be multiplied.
  obtain ⟨_, _, _, ⟨curves⟩⟩ := square.exists_curves
  obtain ⟨product⟩ := curves.nonempty_genericProduct (by omega)
  -- The product is made separated, and then single-valued,
  obtain ⟨_, _, _, _, separated⟩ := product.exists_separated
  obtain ⟨M₂, finer₂, depth₂, _, _, _, _, single⟩ := separated.exists_singleValued (by omega)
  -- and its words form a group.
  obtain ⟨chunk⟩ := single.nonempty_groupChunk
  exact ⟨M₂, finer₂.trans finer₁, by omega, chunk.Completion, _, chunk.hidesGroup_completion⟩

/-- **The hidden vector space.** If some point is not definable, then once two short tuples are fixed there is a vector
space over a prime field, with about `n` elements, whose addition is invariant. -/
theorem exists_vectorSpace (deep : 2 * rounds Ω + 2 ≤ M.depth) {a : Ω} (h : M.rank a = 1) :
    ∃ N : Coloring Ω, N.Refines M ∧ N.depth + 2 = M.depth ∧
      ∃ (ℓ : ℕ) (_ : Fact ℓ.Prime) (V : Type) (_ : Fintype V) (_ : AddCommGroup V) (_ : Module (ZMod ℓ) V)
        (_ : Coding Ω V), N.Hides V := by
  obtain ⟨N, finer, depth, G, _, _, _⟩ := M.exists_group deep h
  exact ⟨N, finer, depth, N.exists_vectorSpace_in_group G (by omega)⟩

end PolynomialFactoring.Coloring
