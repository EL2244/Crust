import List123.Definitions
import Shared.Algebra.Graphs.Basic

/-!
# The count for a graph

This is Lemma 2.1, the only graph theory in the proof of the List 1-2-3 Conjecture.
-/

open Finset

namespace List123

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

open Classical in
/-- The edges that are adjacent to `e`. No edge counts as adjacent to itself. -/
noncomputable def adjacentEdges (G : SimpleGraph V) (e : Sym2 V) : Finset (Sym2 V) :=
  {f ∈ G.edgeFinset | f ≠ e ∧ ∃ v ∈ e, v ∈ f}

theorem mem_adjacentEdges {e f : Sym2 V} : f ∈ adjacentEdges G e ↔ f ∈ G.edgeSet ∧ f ≠ e ∧ ∃ v ∈ e, v ∈ f := by
  simp [adjacentEdges]

theorem NoIsolatedEdge.adjacentEdges_nonempty [DecidableRel G.Adj] (hG : NoIsolatedEdge G) {e : Sym2 V}
    (he : e ∈ G.edgeSet) : (adjacentEdges G e).Nonempty := by
  classical
  obtain ⟨v, hv, hdeg⟩ : ∃ v ∈ e, 2 ≤ G.degree v := by
    cases e with | h u v => simpa using hG u v he
  rw [← G.card_edgeFinset_filter_mem] at hdeg
  obtain ⟨f, hf, hne⟩ := exists_mem_ne hdeg e
  rw [mem_filter, SimpleGraph.mem_edgeFinset] at hf
  exact ⟨f, mem_adjacentEdges.2 ⟨hf.1, hne, v, hv, hf.2⟩⟩

/-- **Lemma 2.1.** Let each edge of `J` demand two spare values, or just one if it is adjacent to only one edge. With two
spare values each, the edges adjacent to members of `J` have enough. -/
theorem sum_demand_le [DecidableEq V] (J : Finset (Sym2 V)) (hJ : ∀ e ∈ J, e ∈ G.edgeSet) :
    ∑ e ∈ J, min 2 #(adjacentEdges G e) ≤ 2 * #(J.biUnion (adjacentEdges G)) := by
  set N := J.biUnion (adjacentEdges G)
  -- Put a token at each end of every edge of `N`.
  let tokens := N.sigma Sym2.toFinset
  have supply : #tokens ≤ 2 * #N := by
    rw [card_sigma, mul_comm]
    exact sum_le_card_nsmul _ _ 2 fun e _ => by grind [Sym2.card_toFinset]
  -- An edge of `J` that lies in `N` takes its own two tokens. Any other takes all the tokens at its ends.
  let taken e := {t ∈ tokens | t.2 ∈ e ∧ (e ∈ N → t.1 = e)}
  have mem_taken {e f v} : ⟨f, v⟩ ∈ taken e ↔ (f ∈ N ∧ v ∈ f) ∧ v ∈ e ∧ (e ∈ N → f = e) := by simp [taken, tokens]
  have enough (e) (he : e ∈ J) : min 2 #(adjacentEdges G e) ≤ #(taken e) := by
    by_cases hN : e ∈ N
    · cases e with | h u v
      have huv : G.Adj u v := hJ _ he
      exact min_le_of_left_le (one_lt_card.2
        ⟨⟨s(u, v), u⟩, by simp [mem_taken, hN], ⟨s(u, v), v⟩, by simp [mem_taken, hN], by simp [huv.ne]⟩)
    · refine min_le_of_right_le (card_le_card_of_surjOn Sigma.fst fun f hf => ?_)
      obtain ⟨-, -, v, hve, hvf⟩ := mem_adjacentEdges.1 hf
      exact ⟨⟨f, v⟩, mem_taken.2 ⟨⟨mem_biUnion.2 ⟨e, he, hf⟩, hvf⟩, hve, fun h => (hN h).elim⟩, rfl⟩
  -- No token is taken twice, because two members of `J` with a common vertex both lie in `N`.
  have mem_N {e e' v} (he : e ∈ J) (he' : e' ∈ J) (hne : e ≠ e') (hv : v ∈ e) (hv' : v ∈ e') : e ∈ N :=
    mem_biUnion.2 ⟨e', he', mem_adjacentEdges.2 ⟨hJ e he, hne, v, hv', hv⟩⟩
  have once : (J : Set (Sym2 V)).PairwiseDisjoint taken := by
    refine fun e he e' he' hne => disjoint_left.2 ?_
    rintro ⟨f, v⟩ h h'
    obtain ⟨-, hv, hf⟩ := mem_taken.1 h
    obtain ⟨-, hv', hf'⟩ := mem_taken.1 h'
    exact hne ((hf (mem_N he he' hne hv hv')).symm.trans (hf' (mem_N he' he hne.symm hv' hv)))
  calc ∑ e ∈ J, min 2 #(adjacentEdges G e)
    _ ≤ ∑ e ∈ J, #(taken e) := sum_le_sum enough
    _ = #(J.biUnion taken) := (card_biUnion once).symm
    _ ≤ #tokens := card_le_card (biUnion_subset.2 fun _ _ => filter_subset _ _)
    _ ≤ 2 * #N := supply

end List123
