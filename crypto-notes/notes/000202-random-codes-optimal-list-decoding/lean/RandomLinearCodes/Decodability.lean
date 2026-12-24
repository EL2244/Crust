import RandomLinearCodes.Statements

/-!
# Basic facts about average-radius list decoding

It survives a smaller radius or a larger list, and it implies list decoding in the usual sense.
-/

open Finset

namespace RandomLinearCodes

namespace AvgRadiusDecodable

variable {n L L' : ℕ} {A : Type} [DecidableEq A] {C : Set (Fin n → A)} {δ δ' : ℝ}

theorem smaller_radius (h : AvgRadiusDecodable C δ L) (hδ : δ' ≤ δ) : AvgRadiusDecodable C δ' L :=
  fun y S hS size => hδ.trans_lt (h y S hS size)

/-- Dropping the farthest codeword does not increase the average distance. -/
theorem succ (h : AvgRadiusDecodable C δ L) : AvgRadiusDecodable C δ (L + 1) := by
  intro y S hS size
  obtain ⟨c, hc, farthest⟩ := exists_max_image S (relDist · y) (card_pos.1 (by omega))
  have size' : #(S.erase c) = L + 1 := by rw [card_erase_of_mem hc]; omega
  have rest := h y (S.erase c) (fun d hd => hS d (mem_of_mem_erase hd)) size'
  have le := sum_le_card_nsmul (S.erase c) (relDist · y) _ fun d hd => farthest d (mem_of_mem_erase hd)
  rw [size', nsmul_eq_mul, Nat.cast_succ] at le
  have far : δ < relDist c y := rest.trans_le ((div_le_iff₀' (by positivity)).2 le)
  rw [lt_div_iff₀ (by positivity)] at rest ⊢
  rw [← add_sum_erase _ _ hc, Nat.cast_succ]
  linarith

theorem larger_list (h : AvgRadiusDecodable C δ L) (hL : L ≤ L') : AvgRadiusDecodable C δ L' := by
  induction hL with
  | refl => exact h
  | step _ ih => exact ih.succ

/-- If `L + 1` codewords were within the radius, their average distance would be too. -/
theorem listDecodable (h : AvgRadiusDecodable C δ L) (hn : 0 < n) : Code.ListDecodable C δ L := by
  intro y S hS
  by_contra! many
  obtain ⟨T, hT, size⟩ := exists_subset_card_eq (Nat.succ_le_of_lt many)
  have le := sum_le_card_nsmul T (relDist · y) δ fun c hc => by
    simpa only [relDist, div_le_iff₀ ((Nat.cast_pos (α := ℝ)).2 hn), hammingDist_comm, Fintype.card_fin] using (hS c (hT hc)).2
  rw [size, nsmul_eq_mul, Nat.cast_succ] at le
  exact (h y T (fun c hc => (hS c (hT hc)).1) size).not_ge ((div_le_iff₀' (by positivity)).2 le)

end AvgRadiusDecodable

theorem average_radius_is_stronger : AverageRadiusIsStronger := fun _ _ _ _ _ _ hn h => h.listDecodable hn

end RandomLinearCodes
