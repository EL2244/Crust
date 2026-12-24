import TwoRelators.Topology.Contractible.Edges
import TwoRelators.Topology.Contractible.Triangles
import TwoRelators.Topology.Contractible.Lifting

/-!
# An acyclic 2-complex is contractible if and only if it is simply connected

The paper quotes this from the theorems of Hurewicz and Whitehead. In dimension two there is a direct proof, with no higher
homotopy groups. Simple connectivity lets us shrink the vertices and edges to a point (`Edges`). Acyclicity makes the rest of
the complex retract onto the rim of any one triangle, and with this retraction the triangles can be added to the shrinking
set one at a time (`Triangles`). These steps use the edge-path group, which the lifting property of covering spaces relates
to the fundamental group (`Lifting`).
-/

namespace TwoRelators.FiniteComplex

open Realization

variable {K : FiniteComplex}

/-- A simply connected complex has a trivial edge-path group. -/
theorem hasTrivialEdgePathGroups_of_simplyConnected (h : SimplyConnectedSpace K.realization) :
    K.HasTrivialEdgePathGroups := by
  intro G _ c hc
  let : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  obtain ⟨f, hf⟩ := exists_section hc
  exact isCoboundary_of_section hc f hf

theorem hasTrivialEdgePathGroups_of_contractible (h : ContractibleSpace K.realization) : K.HasTrivialEdgePathGroups :=
  hasTrivialEdgePathGroups_of_simplyConnected inferInstance

/-- An acyclic complex of dimension two with a trivial edge-path group is contractible. -/
theorem contractible_of_acyclic (h2 : K.HasDimension 2) (hK : K.IsAcyclic) (simply : K.HasTrivialEdgePathGroups) :
    ContractibleSpace K.realization := by
  obtain ⟨h2, s, hs, -⟩ := h2
  obtain ⟨v, hv⟩ := nonempty_of_mem_faces hs
  have all : Inessential K.realization (body (K.faces ∪ {s ∈ K.faces | s.card ≤ 2})) := by
    refine K.finite.induction_on_subset
      (motive := fun S _ => Inessential K.realization (body (S ∪ {s ∈ K.faces | s.card ≤ 2}))) _ ?_ fun ht hS _ ih => ?_
    · simpa using inessential_edges (isConnectedTo_of_acyclic h2 hK (vertex_mem_faces hs hv)) simply
    · rw [Set.insert_union]
      exact ih.insert_triangle h2 hK (Set.union_subset hS (Set.sep_subset ..)) (by simp +contextual) ht
  rw [Set.union_eq_left.2 (Set.sep_subset ..), ← realization_eq_body] at all
  exact all.contractibleSpace ⟨_, simplex_subset_realization hs (vertex_mem hv)⟩

/-- **An acyclic complex of dimension two is contractible if and only if its edge-path group is trivial.** -/
theorem contractible_iff (h2 : K.HasDimension 2) (hK : K.IsAcyclic) :
    ContractibleSpace K.realization ↔ K.HasTrivialEdgePathGroups :=
  ⟨hasTrivialEdgePathGroups_of_contractible, contractible_of_acyclic h2 hK⟩

/-- **An acyclic complex of dimension two is contractible if and only if it is simply connected.** -/
theorem contractible_iff_simplyConnected (h2 : K.HasDimension 2) (hK : K.IsAcyclic) :
    ContractibleSpace K.realization ↔ SimplyConnectedSpace K.realization :=
  ⟨fun _ => inferInstance, fun h => contractible_of_acyclic h2 hK (hasTrivialEdgePathGroups_of_simplyConnected h)⟩

end TwoRelators.FiniteComplex
