import MonotoneMatching.Graph.Bipartite
import Shared.Algebra.Graphs.Walks

/-! # A surplus, in the paper's words -/

namespace MonotoneMatching

open SimpleGraph

/-- The sets of vertices that no edge leaves, of which `HasSurplus` speaks, are the unions of connected components. -/
theorem hasSurplus_iff {V : Type} [Fintype V] {X : BipartiteGraph V} :
    HasSurplus X ↔ ∃ K : Set (toSimpleGraph X).ConnectedComponent,
      {w | connectedComponentMk _ (.inr w) ∈ K}.ncard = {u | connectedComponentMk _ (.inl u) ∈ K}.ncard + 1 := by
  classical
  constructor
  · rintro ⟨L, R, closed, surplus⟩
    have constant {a b} (h : (toSimpleGraph X).Reachable a b) : (a ∈ L.disjSum R) = (b ∈ L.disjSum R) :=
      h.apply_eq (f := (· ∈ L.disjSum R)) (by rintro (u | w) (u' | w') <;> simp <;> grind)
    exact ⟨{K | K.lift (· ∈ L.disjSum R) fun _ _ path _ => constant path.reachable}, by simpa using surplus⟩
  · rintro ⟨K, surplus⟩
    simp only [Set.ncard_eq_toFinset_card'] at surplus
    refine ⟨_, _, fun e he => ?_, surplus⟩
    simp [ConnectedComponent.connectedComponentMk_eq_of_adj (adj_inl_inr.2 he)]

end MonotoneMatching
