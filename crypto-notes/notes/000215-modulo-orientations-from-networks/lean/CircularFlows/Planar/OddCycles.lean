import CircularFlows.Planar.Duality
import Shared.Algebra.Graphs.Cycles

/-! # An odd cut of the dual contains an odd cycle

Otherwise the edges of the cut would form a bipartite graph. Its two colors are a potential, whose differences are a flow
of the dual with odd values on the cut. These cannot add up to zero. -/

namespace CircularFlows
open CircularFlows Finset SimpleGraph

variable {V E F : Type}

/-- If all cycles are even, then shortening a walk to a path keeps the parity of its length. -/
theorem exists_path_same_parity {G : SimpleGraph V} (even : ∀ v (c : G.Walk v v), c.IsCycle → c.length % 2 = 0) {u v : V}
    (p : G.Walk u v) : ∃ q : G.Walk u v, q.IsPath ∧ q.length % 2 = p.length % 2 := by
  induction p with
  | nil => exact ⟨.nil, .nil, rfl⟩
  | @cons u _ _ adj p ih =>
    obtain ⟨q, path, parity⟩ := ih
    by_cases again : u ∈ q.support
    · -- The path comes back to `u`, and we drop the part before that.
      obtain ⟨back, rest, rfl⟩ := Walk.mem_support_iff_exists_append.1 again
      refine ⟨rest, path.of_append_right, ?_⟩
      have cycle (h : 2 ≤ back.length) :=
        even u _ ((Walk.cons_isCycle_iff_two_le_length back adj).2 ⟨path.of_append_left, h⟩)
      have : back.length ≠ 0 := fun h => adj.ne (Walk.eq_of_length_eq_zero h).symm
      simp only [Walk.length_cons, Walk.length_append] at cycle parity ⊢
      omega
    · exact ⟨.cons adj q, by simp [path, again], by simp only [Walk.length_cons]; omega⟩

/-- A graph without odd cycles has no closed walk of odd length, so it is bipartite. -/
theorem isBipartite_of_even_cycles {G : SimpleGraph V} (even : ∀ v (c : G.Walk v v), c.IsCycle → c.length % 2 = 0) :
    G.IsBipartite := by
  refine two_colorable_iff_forall_loop_even.2 fun v p => ?_
  obtain ⟨q, path, parity⟩ := exists_path_same_parity even p
  rw [Nat.even_iff, ← parity, (Walk.isPath_iff_nil.1 path).length_eq_zero]

namespace Multigraph
variable [Fintype E] {G : Multigraph V E} {D : Multigraph F E}

/-- An integer flow cannot be odd on every edge of an odd cut. -/
theorem IsFlow.even_card_cut {f : E → ℤ} (flow : D.IsFlow f) {S : Finset F} (odd : ∀ e ∈ D.cut S, f e % 2 = 1) :
    Even #(D.cut S) := by
  classical
  have : (2 : ℤ) ∣ #(D.cut S) + ∑ v ∈ S, D.boundary f v := by
    rw [sum_boundary, D.card_cut, Nat.cast_sum, ← sum_add_distrib]
    refine dvd_sum fun e _ => ?_
    have := odd e
    by_cases ht : D.tail e ∈ S <;> by_cases hh : D.head e ∈ S <;> simp [ht, hh] at this ⊢ <;> omega
  rw [sum_eq_zero fun v _ => flow v] at this
  exact Nat.even_iff.2 (by omega)

/-- **Large odd girth makes the odd cuts of the dual large.** -/
theorem IsDualOf.isOddEdgeConnected (dual : D.IsDualOf G) (loopless : G.IsLoopless) {l : ℕ}
    (girth : OddGirthAtLeast G.toSimpleGraph l) : D.IsOddEdgeConnected l := by
  intro S odd
  by_contra! small
  -- The cut has too few edges to contain an odd cycle.
  obtain ⟨color⟩ := isBipartite_of_even_cycles (G := (G.restrict (D.cut S : Set E)).toSimpleGraph) fun v c cycle => by
    have inCut := (Multigraph.hasCycleOfLength_iff cycle.three_le_length).2 ⟨v, c, cycle, rfl⟩
    obtain ⟨u, c', cycle', same⟩ := (Multigraph.hasCycleOfLength_iff cycle.three_le_length).1 inCut.of_restrict
    obtain ⟨pos, -, edges, -⟩ := inCut
    have : NeZero c.length := ⟨pos.ne'⟩
    have short : c.length ≤ #(D.cut S) := by
      simpa using card_le_card_of_injOn (s := univ) (t := D.cut S) (fun i => (edges i).1) (fun i _ => (edges i).2)
        (Subtype.val_injective.comp edges.injective).injOn
    have := girth u c' cycle'
    rw [Nat.odd_iff] at this
    omega
  let x (v : V) : ℤ := (color v).val
  have flow : D.IsFlow fun e => x (G.tail e) - x (G.head e) := fun v => by
    have := (dual fun e => (x (G.tail e) - x (G.head e) : ℤ)).2 ⟨fun v => x v, by simp⟩ v
    rwa [boundary_intCast, Int.cast_eq_zero] at this
  refine Nat.not_even_iff_odd.2 odd (flow.even_card_cut fun e he => ?_)
  have : color (G.tail e) ≠ color (G.head e) := color.valid ⟨⟨⟨e, he⟩, rfl⟩, loopless e⟩
  simp only [x]
  omega

end Multigraph
end CircularFlows
