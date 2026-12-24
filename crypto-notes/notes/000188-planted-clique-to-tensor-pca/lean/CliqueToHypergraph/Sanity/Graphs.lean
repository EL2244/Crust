import CliqueToHypergraph.Clique.Adjacency

/-!
# The graph is G(N, 1/2) with a clique added

The definitions describe a graph by its bits, since these are what a circuit reads. Here `withClique` is restated with
Mathlib's simple graphs and its binomial random graph.
-/

noncomputable section

namespace CliqueToHypergraph

open Finset MeasureTheory SimpleGraph

variable {N : ℕ}

open Classical in
/-- The bits of a simple graph. -/
def Graph.of (G : SimpleGraph (Fin N)) : Graph N := fun e => G.IsClique e.1

theorem Graph.of_pair (G : SimpleGraph (Fin N)) {u v : Fin N} (ne : u ≠ v) :
    Graph.of G ⟨{u, v}, card_pair ne⟩ ↔ G.Adj u v := by
  simp [Graph.of, ne]

theorem Graph.ext {G H : Graph N} (h : ∀ u v (ne : u ≠ v), G ⟨{u, v}, card_pair ne⟩ ↔ H ⟨{u, v}, card_pair ne⟩) :
    G = H := by
  funext ⟨e, two⟩
  obtain ⟨u, v, ne, rfl⟩ := card_eq_two.1 two
  exact Bool.eq_iff_iff.2 (h u v ne)

theorem Graph.of_bijective : Function.Bijective (Graph.of (N := N)) := by
  refine ⟨fun G H same => ?_, fun G => ⟨toSimpleGraph G, Graph.ext fun u v ne => ?_⟩⟩
  · ext u v
    obtain rfl | ne := eq_or_ne u v
    · simp
    · rw [← Graph.of_pair G ne, same, Graph.of_pair H ne]
  · rw [Graph.of_pair _ ne, toSimpleGraph_adj, adjacent, dite_eq_right ne, and_iff_right ne]

/-- `G(N, 1/2)` is the uniform law on graphs. -/
theorem binomialRandom_half (E : SimpleGraph (Fin N) → Prop) :
    G(Fin N, ⟨1 / 2, by norm_num⟩).real {G | E G} = (unif _).pr E := by
  classical
  have : MeasurableSingletonClass (SimpleGraph (Fin N)) :=
    ⟨fun G => measurableEmbedding_edgeSet.measurableSet_image.1 (by simp)⟩
  have each (G : SimpleGraph (Fin N)) : G(Fin N, ⟨1 / 2, by norm_num⟩).real {G} = (1 / 2) ^ N.choose 2 := by
    have few : G.edgeSet.ncard ≤ N.choose 2 := by
      simpa [← coe_edgeFinset] using G.card_edgeFinset_le_card_choose_two
    norm_num [Measure.real, ← pow_add, few]
  have count (s : Finset (SimpleGraph (Fin N))) :
      G(Fin N, ⟨1 / 2, by norm_num⟩).real s = #s * (1 / 2) ^ N.choose 2 := by
    simp only [← sum_measureReal_singleton, each, sum_const, nsmul_eq_mul]
  have total := count univ
  rw [coe_univ, probReal_univ, card_univ] at total
  rw [← coe_filter_univ, count, pr_unif, eq_inv_of_mul_eq_one_right total.symm, div_eq_mul_inv]

/-- `withClique X` is the law of the bits of `G(N, 1/2)`, after every two vertices of `X` have been joined. -/
theorem pr_withClique (X : Finset (Fin N)) (E : Graph N → Prop) :
    (withClique X).pr E = G(Fin N, ⟨1 / 2, by norm_num⟩).real {G | E (.of (G ⊔ fromRel fun u v => u ∈ X ∧ v ∈ X))} := by
  rw [binomialRandom_half, withClique, ← law_bijective Graph.of_bijective]
  refine (unif _).pr_congr fun G => iff_of_eq (congrArg E (Graph.ext fun u v ne => ?_))
  simp [Graph.of_pair _ ne, insert_subset_iff, ne, and_comm]

end CliqueToHypergraph
