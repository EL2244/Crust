import BrokenDesigns.Statements

/-!
# The comparison within families

The ratios of Section 6 and Appendix A are found by evaluation. The rest of this file tests that the Mantel–Haenszel formula
measures what the paper uses it for.
-/

open Finset

namespace BrokenDesigns

open Design

theorem within_families : WithinFamilies := by unfold WithinFamilies; decide +kernel

theorem rate_mul_card {α : Type} (P : α → Bool) (S : Finset α) : rate P S * #S = #{x ∈ S | P x} :=
  div_mul_cancel_of_imp (by simp +contextual)

/-- Suppose that special designs were broken `ρ` times as often as generic ones in every stratum that has both kinds, and that
some such stratum has a generic break. Then the ratio is `ρ`, however the strata differ in risk and in their share of special
designs. So it would be 1 if the families explained the whole gap. -/
theorem mantelHaenszel_eq {ι : Type} {I : Finset ι} {S : ι → Finset Design} {ρ : ℚ}
    (ratio : ∀ i ∈ I, {d ∈ S i | d.special}.Nonempty → {d ∈ S i | d.generic}.Nonempty →
      rate broken {d ∈ S i | d.special} = ρ * rate broken {d ∈ S i | d.generic})
    (informative : ∃ i ∈ I, {d ∈ S i | d.special}.Nonempty ∧ {d ∈ S i | d.generic ∧ d.broken}.Nonempty) :
    mantelHaenszel I S = ρ := by
  have pos : 0 < ∑ i ∈ I, (#{d ∈ S i | d.generic ∧ d.broken} * #{d ∈ S i | d.special} / #(S i) : ℚ) := by
    obtain ⟨i, hi, someSpecial, someBreak⟩ := informative
    have someDesign : (S i).Nonempty := someSpecial.mono (filter_subset _ _)
    exact sum_pos' (fun _ _ => by positivity) ⟨i, hi, by positivity⟩
  rw [mantelHaenszel, div_eq_iff pos.ne', mul_sum]
  refine sum_congr rfl fun i hi => ?_
  -- A stratum contributes its two rates with the same weight: the product of the sizes of its two sides, over its own size.
  have breaks (P : Design → Bool) : #{d ∈ S i | P d ∧ d.broken} = rate broken {d ∈ S i | P d} * #{d ∈ S i | P d} := by
    rw [rate_mul_card, filter_filter]
  rw [breaks special, breaks generic]
  rcases {d ∈ S i | d.special}.eq_empty_or_nonempty with empty | someSpecial
  · simp only [empty, card_empty, Nat.cast_zero, mul_zero, zero_mul, zero_div]
  rcases {d ∈ S i | d.generic}.eq_empty_or_nonempty with empty | someGeneric
  · simp only [empty, card_empty, Nat.cast_zero, mul_zero, zero_mul, zero_div]
  rw [ratio i hi someSpecial someGeneric]
  ring

/-- An example from the records. Among the braid proposals, 3 of 7 special ones are broken and 4 of 4 generic ones. Among the
knapsack proposals, none is. The formula gives the common ratio 3/7, and the two families thrown together give 21/76. -/
theorem mantelHaenszel_example :
    mantelHaenszel {.«braid/conjugacy groups», .«knapsack/subset sum»}
      (fun f : Family => {d ∈ proposals | d.family = some f}) = 3 / 7 ∧
    riskRatio {d ∈ proposals | d.family ∈ [some .«braid/conjugacy groups», some .«knapsack/subset sum»]} = 21 / 76 :=
  ⟨mantelHaenszel_eq (by decide +kernel) (by decide +kernel), by decide +kernel⟩

end BrokenDesigns
