import MatchingSDP.Statements
import MatchingSDP.UpperBounds.Matchings
import MatchingSDP.UpperBounds.Tours
import Shared.LinearAlgebra.GrowthTactic

/-!
# The lower bounds are tight

Perfect matchings and tours have dynamic programs with `2^n n²` transitions. The vertices of the other three polytopes
are given by sets of vertices of the graph, so there are at most `2^n` of them.
-/

namespace MatchingSDP

open Filter

theorem linear_is_semidefinite : LinearIsSemidefinite := fun _ _ _ h => h.hasFormulation

/-- A polytope whose vertices are described by subsets of `[n]` has a linear formulation of size `2^n`. -/
theorem hasLinearFormulation_polytope_of_subsets {ι : Type} {family : Set (Set ι)} {n r : ℕ} (size : 2 ^ n ≤ r)
    (F : Finset (Fin n) → Set ι) (described : ∀ S ∈ family, ∃ U, S = F U) :
    HasLinearFormulation (polytope family) r := by
  classical
  have : incidence '' family = Set.range fun U : {U // F U ∈ family} => incidence (F U) := by
    ext x
    simp only [Set.mem_image, Set.mem_range, Subtype.exists]
    grind
  rw [polytope, this]
  exact hasLinearFormulation_convexHull_range _ ((Fintype.card_subtype_le _).trans (by simpa))

/-- **The upper bounds** that follow Corollary 6.1. -/
theorem upper_bounds : UpperBounds := by
  classical
  have large : ∀ᶠ n : ℕ in atTop, 3 ≤ n ∧ 2 ^ n * (n * n) ≤ 3 ^ n := by growth
  refine large.mono fun n ⟨hn, size⟩ => ?_
  have : NeZero n := ⟨by omega⟩
  have subsets : 2 ^ n ≤ 3 ^ n := Nat.pow_le_pow_left (by norm_num) n
  exact ⟨fun Γ => hasLinearFormulation_perfectMatchingPolytope Γ size,
    hasLinearFormulation_travelingSalesmanPolytope hn size,
    fun G => hasLinearFormulation_polytope_of_subsets subsets (fun U => U) fun S _ => ⟨S.toFinset, by simp⟩,
    hasLinearFormulation_polytope_of_subsets subsets (fun U => (U : Set (Fin n)) ×ˢ (U : Set (Fin n)))
      fun S ⟨U, eq⟩ => ⟨U.toFinset, by simpa⟩,
    hasLinearFormulation_polytope_of_subsets subsets (fun U => cut U) fun _ h => h⟩

end MatchingSDP
