import Shared.Complexity.Math.Counting
import Shared.LinearAlgebra.Estimates

/-! # Sums over subsets, with a weight that is exponential in the size -/

namespace SparseSearchToDecision
open Finset

variable {ι : Type} [DecidableEq ι] {u β : ℝ}

/-- Inequality (5.3). -/
theorem sum_pow_card_le (S : Finset ι) (nonneg : 0 ≤ u) (small : #S * u ≤ 1) :
    ∑ I ∈ S.powerset.erase ∅, u ^ #I ≤ 2 * #S * u := by
  have all : ∑ I ∈ S.powerset, u ^ #I = (1 + u) ^ #S := by
    simpa [add_comm] using sum_pow_mul_eq_add_pow u 1 S
  rw [sum_erase_eq_sub (empty_mem_powerset S), all, card_empty, pow_zero]
  linarith [Real.one_add_pow_le_one_add_two_mul nonneg small]

variable [Fintype ι]

/-- Charging each set `S` to its proper subsets `S \ I`, at a rate `u` for each element removed, costs little in
total. -/
theorem sum_sum_sdiff_le {w : Finset ι → ℝ} (w_nonneg : ∀ S, 0 ≤ w S) (β_nonneg : 0 ≤ β) (β_le : β ≤ 1)
    (nonneg : 0 ≤ u) (small : Fintype.card ι * u ≤ 1) :
    ∑ S : Finset ι, β ^ #S * ∑ I ∈ S.powerset.erase ∅, u ^ #I * w (S \ I) ≤
      2 * Fintype.card ι * u * ∑ S : Finset ι, β ^ #S * w S := by
  have term_nonneg (S : Finset ι) : 0 ≤ β ^ #S * w S := mul_nonneg (pow_nonneg β_nonneg _) (w_nonneg S)
  have remove (I : Finset ι) : ∑ S : Finset ι with I ⊆ S, β ^ #S * w (S \ I) ≤ ∑ S : Finset ι, β ^ #S * w S :=
    calc _ ≤ ∑ S : Finset ι with I ⊆ S, β ^ #(S \ I) * w (S \ I) :=
          sum_le_sum fun S _ => mul_le_mul_of_nonneg_right
            (pow_le_pow_of_le_one β_nonneg β_le (card_le_card sdiff_subset)) (w_nonneg _)
      _ = ∑ U ∈ ({S | I ⊆ S} : Finset (Finset ι)).image (· \ I), β ^ #U * w U := by
          refine (sum_image (f := fun U : Finset ι => β ^ #U * w U) fun S hS S' hS' same => ?_).symm
          rw [← sdiff_union_of_subset (mem_filter.1 hS).2, ← sdiff_union_of_subset (mem_filter.1 hS').2]
          exact congrArg (· ∪ I) same
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun S _ _ => term_nonneg S
  calc _ = ∑ I ∈ (univ : Finset ι).powerset.erase ∅, u ^ #I * ∑ S : Finset ι with I ⊆ S, β ^ #S * w (S \ I) := by
        simp only [mul_sum, mul_left_comm (β ^ _)]
        exact sum_comm' fun S I => by simp [and_comm]
    _ ≤ ∑ I ∈ (univ : Finset ι).powerset.erase ∅, u ^ #I * ∑ S : Finset ι, β ^ #S * w S :=
        sum_le_sum fun I _ => mul_le_mul_of_nonneg_left (remove I) (pow_nonneg nonneg _)
    _ ≤ _ := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (sum_pow_card_le univ nonneg small) (sum_nonneg fun S _ => term_nonneg S)

/-- The number of sets of at most `L` elements. -/
theorem card_small_sets_le (L : ℕ) : #{S : Finset ι | #S ≤ L} ≤ (Fintype.card ι + 1) ^ L :=
  Complexity.card_filter_powerset_card_le univ L

/-- A large sum over the small sets has a large term. -/
theorem exists_large_term {L : ℕ} {c : ℝ} {f : Finset ι → ℝ} (β_nonneg : 0 ≤ β) (β_le : β ≤ 1) (pos : 0 < c)
    (large : c ≤ ∑ S : Finset ι with #S ≤ L, β ^ #S * f S) :
    ∃ S : Finset ι, #S ≤ L ∧ c / (Fintype.card ι + 1) ^ L ≤ f S := by
  have count : (#{S : Finset ι | #S ≤ L} : ℝ) ≤ (Fintype.card ι + 1) ^ L := mod_cast card_small_sets_le L
  have many : (0 : ℝ) < (Fintype.card ι + 1) ^ L := pow_pos (Nat.cast_add_one_pos _) L
  have share_pos := div_pos pos many
  obtain ⟨S, hS, le⟩ : ∃ S ∈ ({S | #S ≤ L} : Finset (Finset ι)), c / (Fintype.card ι + 1) ^ L ≤ β ^ #S * f S := by
    refine exists_le_of_sum_le ⟨∅, by simp⟩ (le_trans ?_ large)
    rw [sum_const, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right count share_pos.le).trans_eq (mul_div_cancel₀ c many.ne')
  have term_pos : 0 < f S := pos_of_mul_pos_right (share_pos.trans_le le) (pow_nonneg β_nonneg _)
  exact ⟨S, (mem_filter.1 hS).2, le.trans (mul_le_of_le_one_left term_pos.le (pow_le_one₀ β_nonneg β_le))⟩

end SparseSearchToDecision
