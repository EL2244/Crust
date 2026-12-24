import Mathlib

/-!
# The staircase (Figure 2)

This is the count at the end of Section 2. It is about any finite set `C` whose elements `e` have sets of variables `N e`. Here `k`
elements are crowded if they have at most `ck - c` variables. For hyperplanes `c = 2`, and Section 3 has two uses for `c = 1`.
-/

open Finset

namespace EssentialCovers

/-- **A crowded set grows until it is all of `C`,** provided that outside every proper subset `D` there is a set `J` that is crowded
when only the variables that are new to `D` are counted. -/
theorem staircase {ι σ : Type*} [DecidableEq ι] [DecidableEq σ] {N : ι → Finset σ} {C : Finset ι} {c : ℕ} (hc : 0 < c)
    (nonempty : C.Nonempty) (step : ∀ D ⊂ C, ∃ J ⊆ C \ D, #(J.biUnion N \ D.biUnion N) + c ≤ c * #J) :
    #(C.biUnion N) + c ≤ c * #C := by
  -- The first step is a crowded subset. Let `D` be a largest one.
  obtain ⟨D, hD, largest⟩ := exists_max_image {D ∈ C.powerset | #(D.biUnion N) + c ≤ c * #D} card
    ((step ∅ nonempty.empty_ssubset).imp (by simp))
  simp only [mem_filter, mem_powerset] at hD largest
  obtain ⟨subset, crowded⟩ := hD
  obtain rfl | proper := subset.eq_or_ssubset
  · exact crowded
  -- If `D` is not everything, then one more step gives a larger crowded set.
  obtain ⟨J, outside, few⟩ := step D proper
  obtain ⟨inside, disjoint⟩ := subset_sdiff.1 outside
  have height : #(J ∪ D) = #J + #D := card_union_of_disjoint disjoint
  have width : #((J ∪ D).biUnion N) = #(J.biUnion N \ D.biUnion N) + #(D.biUnion N) := by
    rw [union_biUnion, card_sdiff_add_card]
  have no_larger : #(J ∪ D) ≤ #D := largest _ ⟨union_subset inside subset, by rw [height, width, mul_add]; omega⟩
  rw [show #J = 0 by omega] at few
  omega

end EssentialCovers
