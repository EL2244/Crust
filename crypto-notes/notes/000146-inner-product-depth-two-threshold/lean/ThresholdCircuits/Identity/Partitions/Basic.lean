import Mathlib

/-!
# Integer partitions

Counting all parts of all partitions of `n` in two ways gives the recurrence `n p(n) = ∑ v p(n - v k)`, over all
`v, k ≥ 1`.
-/

namespace ThresholdCircuits.Identity

open Finset

variable {m k v : ℕ}

/-- Removing `k` parts of size `v`. -/
theorem remove_parts (μ : m.Partition) (h : k ≤ μ.parts.count v) :
    v * k ≤ m ∧ ∃ ν : (m - v * k).Partition, μ.parts = Multiset.replicate k v + ν.parts := by
  obtain ⟨s, e⟩ := Multiset.le_iff_exists_add.1 (Multiset.le_count_iff_replicate_le.1 h)
  have := μ.parts_sum
  rw [e, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_comm] at this
  exact ⟨by omega, ⟨s, fun hx => μ.parts_pos (e ▸ Multiset.mem_add.2 (.inr hx)), by omega⟩, e⟩

theorem count_parts_le (μ : m.Partition) (hv : 0 < v) : μ.parts.count v ≤ m :=
  (Nat.le_mul_of_pos_left _ hv).trans (remove_parts μ le_rfl).1

/-- The number of partitions of size `m`. -/
def p (m : ℕ) : ℕ := Fintype.card m.Partition

theorem p_pos (m : ℕ) : 0 < p m := Fintype.card_pos

theorem p_zero : p 0 = 1 := Fintype.card_unique

/-- The number `p(n - x)`, or `0` if `x > n`. -/
def pShift (n x : ℕ) : ℕ := if x ≤ n then p (n - x) else 0

/-- There are `p(n - v k)` partitions of `n` with at least `k` parts of size `v`. -/
theorem card_repeated_part (n k : ℕ) (hv : 0 < v) : #{μ : n.Partition | k ≤ μ.parts.count v} = pShift n (v * k) := by
  unfold pShift
  split_ifs with h
  · let add (ν : (n - v * k).Partition) : n.Partition :=
      ⟨Multiset.replicate k v + ν.parts,
        fun hx => (Multiset.mem_add.1 hx).elim (fun h => Multiset.eq_of_mem_replicate h ▸ hv) ν.parts_pos,
        by rw [Multiset.sum_add, Multiset.sum_replicate, ν.parts_sum, smul_eq_mul, mul_comm]; omega⟩
    refine (card_bij (s := univ) (fun ν _ => add ν) (fun ν _ => by simp [add])
      (fun ν _ ν' _ e => Nat.Partition.ext (add_left_cancel (congrArg Nat.Partition.parts e))) fun μ hμ => ?_).symm
    obtain ⟨ν, e⟩ := (remove_parts μ (mem_filter.1 hμ).2).2
    exact ⟨ν, mem_univ _, Nat.Partition.ext e.symm⟩
  · exact card_eq_zero.2 (filter_eq_empty_iff.2 fun μ _ hμ => h (remove_parts μ hμ).1)

theorem p_mono {i j : ℕ} (h : i ≤ j) : p i ≤ p j := by
  have e := card_repeated_part j (j - i) Nat.one_pos
  rw [pShift, ite_eq_left (by omega), show j - 1 * (j - i) = i by omega] at e
  exact e ▸ card_le_univ _

theorem sum_mul_count (μ : m.Partition) : ∑ v ∈ range (m + 1), v * μ.parts.count v = m := by
  have := sum_multiset_count_of_subset μ.parts (range (m + 1)) fun v hv =>
    mem_range_succ_iff.2 (Nat.Partition.le_of_mem_parts (Multiset.mem_toFinset.1 hv))
  simpa [μ.parts_sum, mul_comm] using this.symm

/-- **The recurrence.** -/
theorem p_recurrence (n : ℕ) : (n : ℝ) * p n = ∑ k ∈ Icc 1 n, ∑ v ∈ range (n + 1), (v : ℝ) * pShift n (v * k) := by
  have parts (v : ℕ) : ∑ μ : n.Partition, v * μ.parts.count v = ∑ k ∈ Icc 1 n, v * pShift n (v * k) := by
    rcases v.eq_zero_or_pos with rfl | hv
    · simp
    simp only [← mul_sum, ← card_repeated_part n _ hv, card_filter]
    rw [sum_comm]
    refine congrArg _ (sum_congr rfl fun μ _ => ?_)
    have := count_parts_le μ hv
    rw [← card_filter, show {k ∈ Icc 1 n | k ≤ μ.parts.count v} = Icc 1 (μ.parts.count v) by
      ext; simp only [mem_filter, mem_Icc]; omega, Nat.card_Icc, Nat.add_sub_cancel]
  suffices n * p n = ∑ k ∈ Icc 1 n, ∑ v ∈ range (n + 1), v * pShift n (v * k) by exact_mod_cast this
  rw [sum_comm, ← sum_congr rfl fun v _ => parts v, sum_comm]
  simp [sum_mul_count, p, mul_comm n]

end ThresholdCircuits.Identity
