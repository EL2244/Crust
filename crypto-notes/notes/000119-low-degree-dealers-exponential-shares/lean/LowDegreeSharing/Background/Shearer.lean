import Shared.Probability.Entropy.Shearer

/-!
# Random bits that fill many sets have little entropy

This is a consequence of Shearer's inequality, in the manner of Kahn's count of antichains.
-/

namespace LowDegreeSharing

open Finset Real

variable {Ω α κ : Type} [Fintype α] [DecidableEq α] (μ : Law Ω) (X : α → Ω → Bool)

/-- To describe some bits, say whether all of them are 1, and list them only if not. -/
theorem entropy_le_of_all_true :
    (μ.map fun ω a => X a ω).entropy ≤ 1 + Fintype.card α * (1 - μ.pr fun ω => ∀ a, X a ω) := by
  let all (ω : Ω) : Bool := ∀ a, X a ω
  have rest := μ.condEntropy_le_ex_logb_card (fun ω a => X a ω) all (fun c => if c then {fun _ => true} else univ)
    fun ω _ => by by_cases h : ∀ a, X a ω <;> simp [all, h]
  have length (ω : Ω) : logb 2 #(if all ω then {fun _ => true} else univ : Finset (α → Bool)) =
      if ∀ a, X a ω then (0 : ℝ) else Fintype.card α := by
    by_cases h : ∀ a, X a ω <;> simp [all, h, logb_two_two_pow]
  rw [μ.ex_congr length, Law.ex_ite] at rest
  have one := (μ.map all).entropy_le_of_card_le (k := 1) le_rfl
  rw [Nat.cast_one] at one
  linarith [μ.entropy_sub_entropy_le_condEntropy (fun ω a => X a ω) all]

/-- Suppose that only the bits in `F` can be 1. Let the sets `N c` have `u` elements each, and let every bit lie in at most
`j` of them. Then the entropy is at most `|F|`, less `u / j` times the expected number of sets that are filled with 1s,
up to an error of `|F| / u`. -/
theorem entropy_le_of_filled (F : Finset α) (inside : ∀ ω ∈ μ.support, ∀ a, X a ω → a ∈ F) (C : Finset κ)
    (N : κ → Finset α) {u j : ℕ} (hu : 0 < u) (hj : 0 < j) (size : ∀ c ∈ C, #(N c) = u)
    (overlap : ∀ a ∈ F, #{c ∈ C | a ∈ N c} ≤ j) :
    (μ.map fun ω a => X a ω).entropy ≤ (1 + 1 / u) * #F - u / j * μ.ex fun ω => #{c ∈ C | ∀ a ∈ N c, X a ω} := by
  have hu' : (0 : ℝ) < u := mod_cast hu
  have hj' : (0 : ℝ) < j := mod_cast hj
  -- Only the sets inside `F` can be filled, and there are at most `j |F| / u` of those.
  set D := {c ∈ C | N c ⊆ F} with hD
  have filled : (μ.ex fun ω => #{c ∈ C | ∀ a ∈ N c, X a ω}) = ∑ c ∈ D, μ.pr fun ω => ∀ a ∈ N c, X a ω := by
    rw [Law.ex_card_filter, hD, sum_filter_of_ne]
    exact fun c _ => not_imp_comm.1 fun out => Law.pr_eq_zero_iff.2 fun ω hω h => out fun a ha => inside ω hω a (h a ha)
  have overlap (a : α) : #{c ∈ D | a ∈ N c} ≤ j := by
    by_cases ha : a ∈ F
    · exact (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans (overlap a ha)
    · rw [filter_false_of_mem fun c (hc : c ∈ D) (h : a ∈ N c) => ha ((mem_filter.1 hc).2 h)]
      exact j.zero_le
  have few : (#D * u : ℝ) ≤ #F * j := by
    norm_cast
    refine card_mul_le_card_mul (fun c a => a ∈ N c) (fun c hc => ?_) fun a _ => overlap a
    rw [bipartiteAbove, filter_mem_eq_inter, inter_eq_right.2 (mem_filter.1 hc).2, size c (mem_filter.1 hc).1]
  -- By Shearer's inequality, the entropy that these sets lack is at most `j` times what all the bits lack.
  let room (a : α) : ℝ := if a ∈ F then 1 else 0
  have each (a : α) : (μ.map (X a)).entropy ≤ room a := by
    by_cases ha : a ∈ F
    · simpa [room, ha] using (μ.map (X a)).entropy_le_of_card_le (k := 1) le_rfl
    · rw [μ.map_congr_support fun ω hω => Bool.eq_false_iff.2 (mt (inside ω hω a) ha), Law.map_const, Law.entropy_pure]
      exact (ite_eq_right ha).ge
  have total : ∑ a, room a = #F := by simp [room]
  set lack := #F - (μ.map fun ω a => X a ω).entropy with hlack
  have shearer : ∑ c ∈ D, (∑ a ∈ N c, room a - (μ.map fun ω (a : N c) => X a ω).entropy) ≤ j * lack := by
    rcases D.eq_empty_or_nonempty with empty | nonempty
    · rw [empty, sum_empty]
      exact mul_nonneg hj'.le (sub_nonneg.2 ((μ.entropy_family_le_sum X).trans (total ▸ sum_le_sum fun a _ => each a)))
    · have := μ.shearer_deficiency (p := j / #D) X (unifOn D nonempty) N (fun a => by
        rw [pr_unifOn]; exact div_le_div_of_nonneg_right (mod_cast overlap a) (Nat.cast_nonneg _)) room each
      rwa [ex_unifOn, total, div_mul_eq_mul_div, div_le_div_iff_of_pos_right (mod_cast nonempty.card_pos)] at this
  have lacking (c) (hc : c ∈ D) : u * (μ.pr fun ω => ∀ a ∈ N c, X a ω) - 1 ≤
      ∑ a ∈ N c, room a - (μ.map fun ω (a : N c) => X a ω).entropy := by
    have := entropy_le_of_all_true μ fun a : N c => X a
    simp only [Subtype.forall, Fintype.card_coe, size c (mem_filter.1 hc).1] at this
    rw [sum_congr rfl fun a ha => ite_eq_left ((mem_filter.1 hc).2 ha), sum_const, size c (mem_filter.1 hc).1, nsmul_one]
    linarith
  have sum := (sum_le_sum lacking).trans shearer
  rw [sum_sub_distrib, ← mul_sum, ← filled, sum_const, nsmul_one] at sum
  rw [← le_div_iff₀ hu'] at few
  rw [le_sub_comm, div_mul_eq_mul_div, div_le_iff₀ hj']
  simp only [hlack, div_eq_mul_inv] at sum few ⊢
  linarith

end LowDegreeSharing
