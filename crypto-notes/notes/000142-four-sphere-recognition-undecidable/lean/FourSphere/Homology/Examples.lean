import FourSphere.Homology.Comparison

/-!
# Complexes that are not homology spheres

A complex can fail to be a homology 4-sphere by having too little homology, or too much.
-/
namespace FourSphere

open SimplicialComplex Homology

/-- The 3-sphere has no homology in dimension 4. -/
theorem threeSphere_not_homologySphere : ¬(simplexBoundary 4).HasHomologyOfSphere 4 := by
  rintro ⟨-, ⟨e⟩, -⟩
  have : Subsingleton ((simplexBoundary 4).homology 4) :=
    subsingleton_homology_iff.2 (acyclic_of_level_eq_empty (by decide +kernel))
  exact not_subsingleton ℤ e.surjective.subsingleton

/-- The boundary of a triangle is a cycle, and it does not bound if the triangle is missing. -/
theorem circle_has_homology : Nontrivial ((simplexBoundary 2).homology 1) := by
  rw [← not_subsingleton_iff_nontrivial, subsingleton_homology_iff]
  intro acyclic
  have cycle (τ) : boundary (simplexBoundary 2) 1 (incidence {0, 1, 2}) τ = 0 := by
    by_cases hτ : τ ∈ level (simplexBoundary 2) 1
    · revert τ
      simp only [boundary_apply]
      decide +kernel
    · exact boundary_eq_zero _ hτ
  obtain ⟨b, bounds⟩ := acyclic _ (funext cycle)
  have edge := bounds {0, 1} (by decide +kernel)
  rw [boundary_apply, show level (simplexBoundary 2) (0 + 1 + 1 + 1) = ∅ by decide +kernel, Finset.sum_empty] at edge
  exact absurd edge (by decide +kernel)

end FourSphere
