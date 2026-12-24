import Shared.Algebra.Fields.Existence
import Tanner.Distance
import Tanner.Line.Graphs
import Tanner.Rate

/-!
# The codes on the projective line and on `SL₂ (K)` (Theorem 1.1)

Both graphs come from two matrices of square zero, so Theorem 3.2 gives the rate. Both are connected, by the case of
Dickson's theorem that the folder `Line` proves, so Corollary 4.2 gives the distance.
-/

noncomputable section

namespace Tanner
open Fintype Hypergraph MulOpposite
open scoped MatrixGroups

theorem RelDistanceAtLeast.of_le {F Ω : Type} [Field F] [Fintype Ω] {C D : LinearCode F Ω} {δ δ' : ℝ}
    (h : RelDistanceAtLeast C δ) (hD : D ≤ C) (hδ : δ' ≤ δ) : RelDistanceAtLeast D δ' := fun f hf ne =>
  (mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg _)).trans (h f (hD hf) ne)

/-- The rate and the distance on a connected graph, in terms of the local rate `ρ`. -/
theorem IsSquareZero.rate_and_distance {F G Ω : Type} [Field F] [Fintype F] [Group G] [MulAction Gᵐᵒᵖ Ω] [Fintype Ω]
    [Nonempty Ω] {U : Fin 2 → F → G} (hU : IsSquareZero U) {h : ℕ} (hq : card F = h ^ 2)
    (connected : (ofAction (twisted (fun _ => h) U) Ω).Connected) (ρ : ℝ) (d : ℕ) (above : 2 / h < ρ) (below : ρ ≤ 1)
    (hd : ρ * card F = d + 1) :
    (ρ - 2 / h) ^ 2 ≤ ((ofAction (twisted (fun _ => h) U) Ω).code fun _ => d).rate ∧
      RelDistanceAtLeast ((ofAction (twisted (fun _ => h) U) Ω).code fun _ => d) ((1 - ρ) * (1 - ρ - 2 / h)) := by
  refine ⟨rate_bound_two_parts (Ω := Ω) hU hq above below hd, ?_⟩
  have pos : (0 : ℝ) < card F := Nat.cast_pos.2 card_pos
  have local_rate : (d / card F : ℝ) < ρ := by rw [div_lt_iff₀ pos, hd]; linarith
  have small : d < card F := Nat.cast_lt.1 ((div_lt_one pos).1 (local_rate.trans_le below))
  rcases le_total (1 - ρ - 2 / h) 0 with empty | useful
  · exact fun f _ _ => (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 below) empty) (Nat.cast_nonneg _)).trans (Nat.cast_nonneg _)
  · exact RelDistanceAtLeast.of_le (distance_bound F G Ω U h hU hq connected d small) le_rfl
      (mul_le_mul (by linarith) (by linarith) useful (by linarith))

/-- **Theorem 1.1.** -/
theorem code_on_projective_line : CodeOnProjectiveLine := by
  classical
  intro F K _ _ _ _ _ h z hq hz generates ρ k above below hk
  have pos : (0 : ℝ) < k := hk ▸ mul_pos (lt_of_le_of_lt (by positivity) above) (Nat.cast_pos.2 card_pos)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.cast_pos.1 pos).ne'
  rw [projectiveLineCode_eq hz]
  exact (SL₂.isSquareZero_steps F z).rate_and_distance hq
    (SL₂.connected hq hz generates ProjectiveLine.exists_smul_eq) ρ d above below (hk.trans (Nat.cast_succ d))

/-- **The graphs of the abstract.** -/
theorem code_on_regular_graph : CodeOnRegularGraph := by
  intro F K _ _ _ _ _ _ h z hq hz generates H
  have hU := SL₂.isSquareZero_steps F z
  have regular : H.IsRegular := SL₂.graph_isRegular hq hz
  have connected : H.Connected := SL₂.connected hq hz generates fun g g' => ⟨g⁻¹ * g', mul_inv_cancel_left g g'⟩
  exact ⟨regular, SL₂.graph_vertices_injective (hU.isAdditive (by simp [hq]) _), connected,
    (graphs_expand F _ _ _ h hU hq).2 connected regular, hU.rate_and_distance hq connected⟩

/-- **The graphs are arbitrarily large.** Take an extension of large degree, and let `z` generate its multiplicative
group. -/
theorem arbitrarily_large : ArbitrarilyLarge := by
  intro F _ _ n
  obtain ⟨K, _, _, _, degree⟩ := FiniteField.exists_extension F n.succ_ne_zero
  obtain ⟨z, primitive, powers⟩ := FiniteField.exists_generator K
  have hz : z ≠ 0 := primitive.ne_zero (Nat.sub_ne_zero_of_lt one_lt_card)
  have large : n ≤ card K := by
    rw [Module.card_eq_pow_finrank (K := F), degree]
    exact n.le_succ.trans (Nat.lt_pow_self one_lt_card).le
  have larger : card K ≤ Nat.card SL(2, K) := Nat.card_eq_fintype_card.ge.trans <|
    Nat.card_le_card_of_injective SL₂.lower fun c c' same => by simpa using congrArg (·.val 1 0) same
  refine ⟨K, inferInstance, inferInstance, inferInstance, z, hz, top_unique fun x _ => ?_, large, large.trans larger⟩
  by_cases zero : x = 0
  · exact zero ▸ zero_mem _
  · obtain ⟨k, -, rfl⟩ := powers x zero
    exact pow_mem (Algebra.subset_adjoin (Set.mem_singleton z)) k

end Tanner
