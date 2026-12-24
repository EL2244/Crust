import Bisection.Statements
import Shared.Algebra.Graphs.Multigraph

/-! # Rebalancing (Lemma 6.3)

We add vertices to the smaller side one at a time. If the cut has `k` edges, a step raises `max k 2` by at most one. -/

open Finset Classical

namespace Bisection

variable {V E : Type} [Fintype E] {G : Multigraph V E}

/-- When `v` joins `W`, its edges to `W` leave the cut, and at most its other edges enter it. -/
theorem card_cut_insert_le {W : Finset V} {v : V} (new : v ∉ W) :
    #(G.cut (insert v W)) + 2 * #{e | e ∈ G.cut W ∧ (G.tail e = v ∨ G.head e = v)} ≤ #(G.cut W) + G.degree v := by
  simp only [G.card_cut, G.degree_eq, card_filter, mul_sum, ← sum_add_distrib, G.mem_cut, mem_insert]
  exact sum_le_sum fun e _ => by grind

variable [Fintype V]

/-- If an edge leaves `W` we add its other end, and otherwise any vertex. -/
theorem exists_cheap_vertex (cubic : G.IsRegularOfDegree 3) {W : Finset V} (proper : #W < Fintype.card V) :
    ∃ v ∉ W, #(G.cut (insert v W)) ≤ max #(G.cut W) 2 + 1 := by
  obtain none | ⟨e, leaves⟩ := (G.cut W).eq_empty_or_nonempty
  · obtain ⟨v, -, new⟩ := exists_mem_notMem_of_card_lt_card (t := univ) proper
    have bound := card_cut_insert_le (G := G) new
    rw [cubic v, card_eq_zero.2 none] at bound
    exact ⟨v, new, by omega⟩
  · obtain ⟨v, new, at_v⟩ : ∃ v ∉ W, G.tail e = v ∨ G.head e = v := by
      by_cases inside : G.tail e ∈ W
      exacts [⟨_, (G.mem_cut.1 leaves).1 inside, .inr rfl⟩, ⟨_, inside, .inl rfl⟩]
    have bound := card_cut_insert_le (G := G) new
    have saved : 0 < #{e | e ∈ G.cut W ∧ (G.tail e = v ∨ G.head e = v)} :=
      card_pos.2 ⟨e, mem_filter.2 ⟨mem_univ e, leaves, at_v⟩⟩
    rw [cubic v] at bound
    exact ⟨v, new, by omega⟩

/-- Adding `n` vertices in this way costs at most `n + 2` edges. -/
theorem exists_cheap_extension (cubic : G.IsRegularOfDegree 3) (W : Finset V) {n : ℕ} (room : #W + n ≤ Fintype.card V) :
    ∃ S : Finset V, #S = #W + n ∧ #(G.cut S) ≤ #(G.cut W) + n + 2 := by
  induction n with
  | zero => exact ⟨W, rfl, by omega⟩
  | succ n ih =>
    obtain ⟨S, size, cut⟩ := ih (by omega)
    obtain ⟨v, new, cheap⟩ := exists_cheap_vertex cubic (W := S) (by omega)
    exact ⟨insert v S, by rw [card_insert_of_notMem new, size, add_assoc], by omega⟩

/-- A cubic multigraph has 3/2 edges for each vertex. In particular, the number of vertices is even. -/
theorem three_mul_card_vertices (cubic : G.IsRegularOfDegree 3) : 3 * Fintype.card V = 2 * Fintype.card E := by
  simpa [cubic _, mul_comm] using G.sum_degrees_eq_twice_card_edges

/-- **Lemma 6.3.** -/
theorem rebalancing : Rebalancing := by
  intro V E _ _ G cubic W
  wlog smaller : 2 * #W ≤ Fintype.card V generalizing W
  · have sides := W.card_add_card_compl
    have same : |(#Wᶜ : ℝ) - Fintype.card V / 2| = |(#W : ℝ) - Fintype.card V / 2| := by
      rw [← abs_neg, ← sides, Nat.cast_add]
      congr 1
      ring
    simpa only [G.cut_compl, same] using this Wᶜ (by omega)
  have even := three_mul_card_vertices cubic
  obtain ⟨n, half⟩ : ∃ n, Fintype.card V = 2 * (#W + n) := ⟨Fintype.card V / 2 - #W, by omega⟩
  obtain ⟨S, size, cut⟩ := exists_cheap_extension cubic W (n := n) (by omega)
  have moves : |(#W : ℝ) - Fintype.card V / 2| = n := by simp [half]
  exact ⟨S, by omega, by rw [moves]; exact_mod_cast cut⟩

end Bisection
