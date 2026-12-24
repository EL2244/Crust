import Bisection.Statements
import Shared.Algebra.Graphs.Multigraph

/-! # Simple graphs

A simple graph is a multigraph, so a bound for cubic multigraphs is a bound for cubic graphs. -/

open Finset

namespace Bisection

/-- Orient the edges of a simple graph in any way. The result is a multigraph with the same degrees and cuts. -/
theorem exists_multigraph {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ (E : Type) (_ : Fintype E) (M : Multigraph V E),
      (∀ v, M.degree v = G.degree v) ∧ ∀ S, #(M.cut S) = #(G.interedges S Sᶜ) := by
  obtain ⟨rank, injective⟩ := Countable.exists_injective_nat V
  let edges : Finset (V × V) := {p | G.Adj p.1 p.2 ∧ rank p.1 < rank p.2}
  have arcs (f : V → V → ℕ) :
      ∑ e : edges, (f e.1.1 e.1.2 + f e.1.2 e.1.1) = ∑ v, ∑ w, if G.Adj v w then f v w else 0 := by
    rw [sum_coe_sort edges fun p => f p.1 p.2 + f p.2 p.1, sum_add_distrib, sum_filter, sum_filter,
      Fintype.sum_prod_type, Fintype.sum_prod_type_right]
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun v _ => sum_congr rfl fun w _ => ?_
    have symm := G.adj_comm w v
    have different (adj : G.Adj v w) : rank v ≠ rank w := injective.ne adj.ne
    grind
  refine ⟨edges, inferInstance, ⟨(·.1.1), (·.1.2)⟩, fun v => ?_, fun S => ?_⟩
  · rw [Multigraph.degree_eq, card_filter, card_filter, ← sum_add_distrib]
    refine (arcs fun u _ => if u = v then 1 else 0).trans ?_
    rw [sum_eq_single_of_mem v (mem_univ v) fun u _ other => by simp [other]]
    rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter]
    simp
  · calc #(Multigraph.cut ⟨(·.1.1), (·.1.2)⟩ S : Finset edges)
        = ∑ v, ∑ w, if G.Adj v w then if v ∈ S ∧ w ∉ S then 1 else 0 else 0 := by
          rw [Multigraph.card_cut, ← arcs]
          exact sum_congr rfl fun e _ => by grind
      _ = #(G.interedges S Sᶜ) := by
          rw [← Fintype.sum_prod_type']
          simp only [← ite_and, ← card_filter]
          exact congrArg card (by ext; simp [SimpleGraph.interedges_def, and_comm])

/-- Theorem 1.1 passes from multigraphs to simple graphs. -/
theorem SmallBisections.simpleGraphs (multigraphs : SmallBisections) : SmallBisectionsOfSimpleGraphs := by
  intro V _ _ G _ cubic large
  obtain ⟨E, _, M, degree, cut⟩ := exists_multigraph G
  obtain ⟨S, half, small⟩ := multigraphs V E M (fun v => (degree v).trans (cubic v)) large
  exact ⟨S, half, cut S ▸ small⟩

end Bisection
