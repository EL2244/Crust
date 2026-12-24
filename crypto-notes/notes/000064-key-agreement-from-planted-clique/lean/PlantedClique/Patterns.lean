import PlantedClique.Definitions.Graphs

/-!
# The edges of a pattern

Each edge of a pattern carries a matrix, whose rows belong to its smaller end. So the proofs and the machines know a
pattern by its set `edges` of increasing pairs. Here we pass between that set and the graph.
-/

namespace PlantedClique.Pattern

variable {v : ℕ} (H : Pattern v) {G : Finset (Fin (v + 1) × Fin (v + 1))}

theorem mem_edges {e : Fin (v + 1) × Fin (v + 1)} : e ∈ H.edges ↔ e.1 < e.2 ∧ H.graph.Adj e.1 e.2 := by simp [edges]

theorem increasing : ∀ e ∈ H.edges, e.1 < e.2 := fun _ mem => (H.mem_edges.1 mem).1

theorem star : ∀ u ≠ 0, (0, u) ∈ H.edges := fun _ other =>
  H.mem_edges.2 ⟨Fin.pos_iff_ne_zero.2 other, H.universal other.symm⟩

/-- The pattern that has the edges at node 0, and those in `G`. -/
def ofEdges (G : Finset (Fin (v + 1) × Fin (v + 1))) : Pattern v where
  graph := .fromRel fun a b => a = 0 ∨ (a, b) ∈ G
  universal _ other := ⟨other, .inl (.inl rfl)⟩

theorem edges_ofEdges (increasing : ∀ e ∈ G, e.1 < e.2) (star : ∀ u ≠ 0, (0, u) ∈ G) : (ofEdges G).edges = G := by
  ext ⟨a, b⟩
  simp only [mem_edges, ofEdges, SimpleGraph.fromRel_adj]
  grind

theorem ofEdges_edges : ofEdges H.edges = H := by
  obtain ⟨graph, universal⟩ := H
  refine (mk.injEq ..).mpr (SimpleGraph.ext (funext₂ fun a b => ?_))
  simp only [SimpleGraph.fromRel_adj, mem_edges]
  grind [SimpleGraph.IsUniversal, SimpleGraph.Adj.symm, SimpleGraph.Adj.ne]

theorem edges_injective : Function.Injective (edges (v := v)) := Function.LeftInverse.injective ofEdges_edges

end PlantedClique.Pattern
