import FourSphere.Codes
import FourSphere.Groups.Basic
import FourSphere.Homotopy.Marking
import Shared.Complexity.Computability.NovikovBoone

/-!
# No algorithm tells the sphere from the manifolds that are not simply connected

This is the form of Theorem 1.1 that Corollaries 7.3 and 7.4 use.
-/
namespace FourSphere

open Complexity

/-- No decidable class of simply connected 4-manifolds contains all triangulations of the standard sphere. -/
theorem SphereReduction.not_isDecidable (reduction : SphereReduction) {S : Set (TriangulatedManifold 4)}
    (spheres : ∀ M, PLHomeomorphic M.1.space (standardSphere 4) → M ∈ S)
    (simple : ∀ M ∈ S, IsSimplyConnected M.1.space) : ¬IsDecidable S := by
  obtain ⟨n, relators, no⟩ := novikov_boone
  obtain ⟨M, computable, spec⟩ := reduction n relators
  refine not_isDecidable_of_reduction no M (computable_faces.1 computable) fun w =>
    ⟨fun h => spheres _ ((spec w).2.1 h), fun mem => by_contra fun h => ?_⟩
  obtain ⟨x, free⟩ := (spec w).2.2 h
  have := (simple _ mem).simplyConnectedSpace
  exact free.not_commutative ⟨⟨fun _ _ => Subsingleton.elim _ _⟩⟩

end FourSphere
