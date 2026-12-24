import CircularFlows.OddCuts.SplittingOff
import CircularFlows.OddCuts.Contraction

/-! # Odd cuts (Section 5), and Seymour's 6-flow theorem

A graph whose odd cuts are large may have small even cuts, and then its strength is small. So we use induction. If some degree
is neither 0 nor λ, we split off two edges. Otherwise the graph is dense enough to contain a subgraph of strength above λ/2,
which we contract. Theorem 3.1 extends a flow of the smaller graph over that subgraph.

The vertices and edges keep their names throughout, and an edge is deleted by turning it into a loop. The paper chooses the
bound anew at each step. Here it is fixed in advance, from the number of vertices. -/

namespace CircularFlows
open CircularFlows Finset

/-- The induction, for any `t` such that a λ-regular graph on any set of the vertices has at least as many edges as `t`
spanning trees. -/
theorem hasCircularFlow_of_odd_cuts {V E : Type} [Fintype V] [Fintype E] {l : ℕ} (odd : Odd l) {t : ℝ} (one : 1 < t)
    (ratio : ∀ S : Finset V, t * (#S - 1) ≤ l * #S / 2) (G : Multigraph V E) (large : G.IsOddEdgeConnected l) :
    G.HasCircularFlow (2 * t / (t - 1)) := by
  classical
  induction size : #(G.crossing id) using Nat.strongRecOn generalizing G with | _ n ih
  obtain loops | edge := (G.crossing id).eq_empty_or_nonempty
  · exact G.hasCircularFlow_of_loops (by simpa [eq_empty_iff_forall_notMem] using loops) (two_le_flowBound one)
  suffices reducible : G.IsReducible l (2 * t / (t - 1)) by
    obtain ⟨H, fewer, large', extend⟩ := reducible
    exact extend (ih _ (size ▸ card_lt_card fewer) H large' rfl)
  by_cases! regular : ∀ v, (G.cut {v}).Nonempty → #(G.cut {v}) = l
  · -- Contract a subgraph of strength at least `t`.
    obtain ⟨_, dense⟩ := G.exists_isDenseOn edge regular ratio
    obtain ⟨S, ⟨a, inner⟩, strong⟩ := dense.exists_isStrongOn (by linarith)
    exact ⟨G.contract S (G.tail a), G.crossing_contract_ssubset inner _, large.identify _,
      strong.hasCircularFlow one (G.mem_inner.1 inner).1⟩
  · -- Split off two edges.
    obtain ⟨v, nonempty, degree⟩ := regular
    exact G.isReducible_of_degree odd large nonempty degree _

/-- **Theorem 1.4.** With `n` vertices, take t = λ/2 + 1/(n + 1). -/
theorem flows_from_odd_cuts : FlowsFromOddCuts := by
  intro V E _ _ G l three odd large
  have two : (2 : ℝ) < l := by exact_mod_cast three
  obtain ⟨ε, pos, small⟩ : ∃ ε : ℝ, 0 < ε ∧ ε * (Fintype.card V + 1) = 1 :=
    ⟨_, inv_pos.2 (Nat.cast_add_one_pos _), inv_mul_cancel₀ (Nat.cast_add_one_pos _).ne'⟩
  refine ⟨_, flowBound_lt two (lt_add_of_pos_right _ pos), hasCircularFlow_of_odd_cuts odd (by linarith) (fun S => ?_) G large⟩
  have : (#S : ℝ) ≤ Fintype.card V := by exact_mod_cast card_le_univ S
  linarith [mul_le_mul_of_nonneg_left this pos.le]

/-- **Seymour's theorem.** A bridgeless graph is odd-3-edge-connected. -/
theorem six_flow_theorem : SixFlowTheorem := by
  intro V E _ _ G bridgeless
  have below := flows_from_odd_cuts V E G 3 le_rfl (by decide) fun S ⟨j, odd⟩ => by have := bridgeless S; omega
  exact (nowhere_zero_iff_circular V E G 6 (by decide)).2 (below.hasCircularFlow (by norm_num))

/-- An even edge-connectivity is rounded up to the next odd number. -/
theorem flows_at_even_connectivity {V E : Type} [Fintype V] [Fintype E] {G : Multigraph V E} {l : ℕ} (two : 2 ≤ l)
    (even : Even l) (connected : G.IsEdgeConnected l) : G.FlowNumberBelow (2 + 4 / (l - 1)) := by
  convert flows_from_odd_cuts V E G (l + 1) (by omega) even.add_one (connected.isOddEdgeConnected_succ even) using 3
  push_cast
  ring

/-- **Table 1.** -/
theorem flows_at_small_connectivity : FlowsAtSmallConnectivity := by
  intro V E _ _ G
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    convert flows_at_even_connectivity (by decide) (by decide) h using 1 <;> norm_num

end CircularFlows
