import CircularFlows.Sharpness.EdgeTransitive
import CircularFlows.Sharpness.Valuations

/-! # The Petersen graph

The facts about its symmetries and its sets of vertices are checked by evaluation in the kernel. -/

namespace CircularFlows.Petersen
open CircularFlows Finset

theorem isConnected : petersenGraph.IsConnected := by
  have parent : ∀ v, v = 0 ∨ ∃ e, petersenGraph.head e = v ∧ petersenGraph.tail e < v := by decide +kernel
  refine (SimpleGraph.connected_iff_exists_forall_reachable _).2 ⟨0, fun v => ?_⟩
  induction v using WellFoundedLT.induction with | _ v ih
  obtain rfl | ⟨e, rfl, lt⟩ := parent v
  exacts [.rfl, (ih _ lt).trans (petersenGraph.reachable_tail_head e)]

/-- A symmetry of order three takes an edge of the pentagon to a spoke, and on to the pentagram. The rotations do the rest. -/
theorem isEdgeTransitive : petersenGraph.IsEdgeTransitive := by
  let symmetry (p : Fin 5 × Fin 3) : Equiv.Perm (Fin 10) :=
    ([0, 1, 2, 3, 4].formPerm * [5, 6, 7, 8, 9].formPerm) ^ p.1.val *
      ([1, 4, 5].formPerm * [2, 9, 8].formPerm * [3, 7, 6].formPerm) ^ p.2.val
  have moves : ∀ a, ∃ p, petersenGraph.ends a = (petersenGraph.ends 1).map (symmetry p) ∧
      ∀ e, ∃ e', petersenGraph.ends e' = (petersenGraph.ends e).map (symmetry p) := by decide +kernel
  exact Multigraph.isEdgeTransitive_of_injective (by decide +kernel) 1 fun a => ⟨_, (moves a).choose_spec⟩

theorem strength_eq : petersenGraph.strength = 5 / 3 := by
  rw [strength_of_edge_transitive _ _ _ isConnected isEdgeTransitive]
  norm_num

theorem cubic : ∀ v, #(petersenGraph.cut {v}) = 3 := by
  simp only [Multigraph.card_cut]
  decide +kernel

/-- However the vertices are halved, one half contains a path on three vertices. -/
theorem exists_path_in_half : ∀ A : Finset (Fin 10), #A = 5 →
    ∃ B ∈ [A, Aᶜ], ∃ S ∈ B.powersetCard 3, #(petersenGraph.cut S) = 5 := by
  simp only [Multigraph.card_cut]
  decide +kernel

theorem five_le_of_hasCircularFlow {r : ℝ} (flow : petersenGraph.HasCircularFlow r) : 5 ≤ r := by
  have pos : 0 < r := by linarith [flow.1]
  obtain ⟨β, odd, bound⟩ := flow.exists_valuation fun v => by rw [cubic]; decide
  -- There is no source or sink, so β is 1 on some set `A` and -1 on its complement.
  obtain ⟨A, plus, minus⟩ : ∃ A : Finset (Fin 10), (∀ v ∈ A, (β v : ℝ) = 1) ∧ ∀ v ∈ Aᶜ, (β v : ℝ) = -1 := by
    refine ⟨univ.filter (β · = 1), fun v hv => by simp [(mem_filter.1 hv).2], fun v hv => ?_⟩
    have single := bound {v}
    rw [cubic, sum_singleton] at single
    have small : |(β v : ℝ)| < 3 := lt_of_mul_lt_mul_left (by push_cast at single; linarith) pos.le
    have small : -3 < β v ∧ β v < 3 := by exact_mod_cast abs_lt.1 small
    have ne : β v ≠ 1 := by simpa using hv
    have := Int.odd_iff.1 (odd v)
    simp [show β v = -1 by omega]
  -- The sum of β is zero.
  have half : #A = 5 := by
    have total := bound univ
    rw [Multigraph.cut_univ, card_empty, Nat.cast_zero, zero_mul, ← mul_zero r] at total
    have zero := abs_nonpos_iff.1 (le_of_mul_le_mul_left total pos)
    rw [← sum_add_sum_compl A, sum_congr rfl plus, sum_congr rfl minus] at zero
    have same : #A = #Aᶜ := by simpa [add_neg_eq_zero] using zero
    rw [card_compl, Fintype.card_fin] at same
    omega
  -- On a path in one half, 3 r ≤ 5 (r - 2).
  obtain ⟨B, side, S, mem, five⟩ := exists_path_in_half A half
  obtain ⟨sub, three⟩ := mem_powersetCard.1 mem
  have sum : |∑ v ∈ S, (β v : ℝ)| = 3 := by
    obtain rfl | rfl : B = A ∨ B = Aᶜ := by simpa using side
    · simp [sum_congr rfl fun v hv => plus v (sub hv), three]
    · simp [sum_congr rfl fun v hv => minus v (sub hv), three]
  have path := bound S
  rw [sum, five] at path
  push_cast at path
  linarith

end CircularFlows.Petersen
