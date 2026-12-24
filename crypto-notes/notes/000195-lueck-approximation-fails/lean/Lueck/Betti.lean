import Lueck.Betti.Homology
import Lueck.Topology.Comparison
import Lueck.Topology.FundamentalGroup
import Lueck.Topology.Polyhedron

/-!
# The complex of a matrix over `Fₚ[H]`, for Corollary 6.1

In the paper's complex the equations are 2-spheres and the unknowns are 3-cells. With simplices it is easier to exchange
these roles. We replace the matrix by a larger system whose equations have three terms (`Systems`). Each of its unknowns
becomes a 2-sphere, each of its equations a 3-sphere with three holes (`Pants`), and further edges and triangles put the
fundamental group right (`Complex`). Up to a fixed amount per sheet, the simplicial homology of a cover then counts the
solutions (`Homology`). The folder `Topology` turns this into a statement about spaces.
-/

namespace Lueck

/-- Every matrix over `Fₚ[H]`, with `H` free, belongs to a finite connected three-dimensional complex with fundamental
group `H`. On its finite normal covers, the second and third Betti numbers per sheet differ from the normalized nullity
by constants. -/
theorem exists_complex {p : ℕ} [Fact p.Prime] {S I J : Type} [Fintype S] [Fintype I] [Fintype J]
    (M : Matrix I J (MonoidAlgebra (ZMod p) (FreeGroup S))) :
    ∃ (m : ℕ) (X : Geometry.SimplicialComplex ℝ (Fin m → ℝ)) (x : X.space)
      (e : FundamentalGroup X.space x ≃* FreeGroup S)
      (E : ∀ (N : Subgroup (FreeGroup S)) [N.Normal], Cover (N.comap e.toMonoidHom)),
      X.faces.Finite ∧ PathConnectedSpace X.space ∧ IsGreatest (Finset.card '' X.faces) 4 ∧
      ∀ i ∈ [2, 3], ∃ χ : ℝ, ∀ (N : Subgroup (FreeGroup S)) [N.Normal] [N.FiniteIndex],
        (E N).normalizedBetti (ZMod p) i = normalizedNullity M N + χ := by
  obtain ⟨A, ⟨ρ⟩, solutions⟩ := exists_system M
  obtain ⟨m, X, finite, sizes, ⟨model⟩⟩ := exists_polyhedron A.complex
  obtain ⟨connected, x, e, covers⟩ := model.exists_covers A.presents
  choose E sheets models using covers
  refine ⟨m, X, x, e, E, finite, connected, sizes ▸ A.isGreatest_card ρ, fun i hi => ?_⟩
  obtain ⟨χ, count⟩ := A.exists_betti_eq (ZMod p) hi
  refine ⟨χ, fun N _ _ => ?_⟩
  have := Fintype.ofFinite (FreeGroup S ⧸ N)
  have simplicial : betti (ZMod p) i (E N).space = (A.cover (QuotientGroup.mk' N)).betti (ZMod p) i :=
    (models N).some.betti_eq (Cocycle.injOn_cover _ fun _ hs => hs.2.distinct) _ i
  have count := count _ (QuotientGroup.mk' N)
  rw [← simplicial, solutions] at count
  rw [Cover.normalizedBetti, sheets, normalizedNullity, div_add' _ _ _ (index_cast_pos N).ne']
  exact congrArg (· / _) (mod_cast count)

end Lueck
