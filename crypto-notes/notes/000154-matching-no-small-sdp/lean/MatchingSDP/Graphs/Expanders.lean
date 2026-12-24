import MatchingSDP.Statements
import Shared.Algebra.Graphs.Margulis

/-!
# The expanders (Lemma 5.5)

The expander is the bipartite double of the Margulis–Gabber–Galil graph, whose eigenvalues are bounded in the shared
library. Any constant expansion will do, so we use the graph itself, of degree 8, where the paper takes its eighth
power.
-/

noncomputable section

namespace MatchingSDP

open Finset

/-- The nodes are two copies of the plane over the integers modulo `q`. -/
abbrev Node (q : ℕ) := ZMod q × ZMod q ⊕ ZMod q × ZMod q

theorem card_node (q : ℕ) [NeZero q] : Fintype.card (Node q) = 2 * (q * q) := by simp [two_mul]

/-- A point `(x, y)` of the first copy is joined to its images in the second under the maps `(x + 2y, y)`,
`(x + 2y + 1, y)`, `(x, y + 2x)`, `(x, y + 2x + 1)` and their inverses. -/
def expander (q : ℕ) : Multigraph (Node q) ((Fin 4 ⊕ Fin 4) × ZMod q × ZMod q) := .bipartiteOfPerms (Margulis.family q)

theorem expander_regular (q : ℕ) [NeZero q] : (expander q).IsRegularOfDegree 8 := Multigraph.bipartiteOfPerms_regular _

/-- **Lemma 5.5.** The second eigenvalue is at most 7.3, so the edge expansion is at least `(8 - 7.3) / 2`. -/
theorem expander_isEdgeExpander (q : ℕ) [NeZero q] : (expander q).IsEdgeExpander (7 / 20) := by
  have := ((Margulis.isExpandingFamily q).hasSpectralGap_bipartite (by norm_num)).isEdgeExpander
  norm_num at this
  exact this

/-- One constant `L` meets the hypotheses of Theorem 5.4 on all these expanders, which have `2q²` nodes. -/
theorem exists_admissible : ∃ L, ∀ (q : ℕ) [NeZero q], 2 ≤ q → Admissible (expander q) 8 (7 / 20) L :=
  ⟨_, fun q _ hq =>
    { loopless := fun _ => Sum.inl_ne_inr
      regular := expander_regular q
      three_le_degree := by norm_num
      three_le_card := by rw [card_node]; have := Nat.mul_le_mul hq hq; omega
      expansion_pos := by norm_num
      expander := expander_isEdgeExpander q
      enough_decoys := Nat.le_ceil _ }⟩

/-- A vertex is adjacent only to its own gadget and to those of at most `d` other nodes. -/
theorem gadgetGraph_degree_le {V E : Type} [Fintype V] [Fintype E] {G : Multigraph V E} {d size : ℕ}
    (regular : G.IsRegularOfDegree d) (a : V × Fin size) [DecidableRel (gadgetGraph G size).Adj] :
    (gadgetGraph G size).degree a ≤ (d + 1) * size := by
  classical
  let nodes := insert a.1 (image G.head {e | G.tail e = a.1} ∪ image G.tail {e | G.head e = a.1})
  have few : #nodes ≤ d + 1 := by
    rw [← regular a.1, G.degree_eq]
    refine (card_insert_le ..).trans (Nat.succ_le_succ ?_)
    exact (card_union_le ..).trans (add_le_add card_image_le card_image_le)
  calc (gadgetGraph G size).degree a ≤ #(nodes ×ˢ univ) := card_le_card fun b => by
        rw [SimpleGraph.mem_neighborFinset]
        simp only [gadgetGraph, SimpleGraph.fromRel_adj, nodes, mem_product, mem_insert, mem_union, mem_image,
          mem_filter, mem_univ]
        grind
    _ ≤ (d + 1) * size := by simpa using Nat.mul_le_mul_right size few

end MatchingSDP
