import DegreeFalls.Definitions

/-!
# Counting monomials
-/

namespace DegreeFalls
open Finset

variable {α β : Type}

theorem card_powerset_filter_le (X : Finset α) (d : ℕ) : #{s ∈ X.powerset | #s ≤ d} = monomialsUpTo #X d := by
  rw [card_eq_sum_card_fiberwise (f := card) (t := range (d + 1)) fun s hs => by
    simpa [Nat.lt_succ_iff] using (mem_filter.1 hs).2]
  refine sum_congr rfl fun i hi => ?_
  rw [← card_powersetCard]
  congr 1
  ext s
  have := mem_range.1 hi
  simp only [mem_filter, mem_powerset, mem_powersetCard]
  grind

theorem card_filter_card_le [Fintype α] (d : ℕ) : #{s : Finset α | #s ≤ d} = monomialsUpTo (Fintype.card α) d := by
  rw [← card_univ, ← card_powerset_filter_le, powerset_univ]

/-- The number of monomials up to a bidegree. -/
theorem card_powerset_filter_bidegree (X : Finset α) (Y : Finset β) (a b : ℕ) :
    #{s ∈ (X.disjSum Y).powerset | #s.toLeft ≤ a ∧ #s.toRight ≤ b} = monomialsUpTo #X a * monomialsUpTo #Y b := by
  rw [← card_powerset_filter_le, ← card_powerset_filter_le, ← card_product]
  exact card_equiv sumEquiv.toEquiv fun s => by simp [subset_disjSum, and_and_and_comm]

theorem card_filter_bidegree [Fintype α] [Fintype β] (a b : ℕ) :
    #{s : Finset (α ⊕ β) | #s.toLeft ≤ a ∧ #s.toRight ≤ b} =
      monomialsUpTo (Fintype.card α) a * monomialsUpTo (Fintype.card β) b := by
  rw [← card_univ, ← card_univ, ← card_powerset_filter_bidegree, univ_disjSum_univ, powerset_univ]

/-- A form that is quick to evaluate. -/
theorem monomialsUpTo_eq_sum_div (n d : ℕ) :
    monomialsUpTo n d = ∑ i ∈ range (d + 1), n.descFactorial i / i.factorial :=
  sum_congr rfl fun _ _ => Nat.choose_eq_descFactorial_div_factorial _ _

theorem monomialsUpTo_pos (n d : ℕ) : 0 < monomialsUpTo n d := by simp [monomialsUpTo, sum_range_succ']

theorem monomialsUpTo_mono {n n' d d' : ℕ} (hn : n ≤ n') (hd : d ≤ d') : monomialsUpTo n d ≤ monomialsUpTo n' d' :=
  (sum_le_sum fun i _ => Nat.choose_le_choose i hn).trans (sum_le_sum_of_subset (range_subset_range.2 (by omega)))

theorem monomialsUpTo_le_two_pow (n d : ℕ) : monomialsUpTo n d ≤ 2 ^ n := by
  simpa [card_powerset_filter_le] using card_filter_le (range n).powerset fun s => #s ≤ d

end DegreeFalls
