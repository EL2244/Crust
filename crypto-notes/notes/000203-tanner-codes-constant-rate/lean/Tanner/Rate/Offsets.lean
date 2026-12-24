import Tanner.Statements

/-!
# The size of the offsets

Going round the parts from `i`, each slope is the one before times the next factor `hⱼ`. So the offset is a geometric
sum if the factors are equal, and it is less than twice its last term in any case.
-/

namespace Tanner
open Finset

variable {s : ℕ}

/-- The `n` parts that follow `i` in cyclic order. -/
private def nextParts (i : Fin s) (n : ℕ) : Finset (Fin s) := {k | i < k ∧ k ≤ i + n ∨ k + s ≤ i + n}

private theorem nextParts_zero (i : Fin s) : nextParts i 0 = ∅ := by
  ext k; simp only [nextParts, mem_filter, mem_univ, true_and, notMem_empty, iff_false]; omega

private theorem nextParts_last (i : Fin s) : nextParts i (s - 1) = univ.erase i := by
  ext k; simp only [nextParts, mem_filter, mem_univ, true_and, mem_erase, and_true]; omega

private theorem nextParts_succ (h : Fin s → ℕ) (i : Fin s) {n : ℕ} (hn : n + 1 < s) :
    ∃ j ∉ nextParts i n, nextParts i (n + 1) = insert j (nextParts i n) ∧
      slope h i j = 2 * ∏ k ∈ nextParts i (n + 1), h k := by
  obtain ⟨j, hj⟩ : ∃ j : Fin s, j = i + n + 1 ∨ j + s = i + n + 1 := by
    by_cases wrap : i + n + 1 < s
    · exact ⟨⟨_, wrap⟩, .inl rfl⟩
    · exact ⟨⟨i + n + 1 - s, by omega⟩, .inr (Nat.sub_add_cancel (by omega))⟩
  refine ⟨j, ?_, Finset.ext fun k => ?_, ?_⟩
  · simp only [nextParts, mem_filter, mem_univ, true_and]; omega
  · simp only [nextParts, mem_filter, mem_univ, true_and, mem_insert]; omega
  · unfold slope nextParts
    split_ifs <;> exact congrArg _ (prod_congr (filter_congr fun k _ => by omega) fun _ _ => rfl)

theorem offset_add_four_le {h : Fin s → ℕ} (large : ∀ k, 1 < h k) (i : Fin s) :
    offset h i + 4 ≤ 4 * ∏ k ∈ univ.erase i, h k := by
  have partialSum (n : ℕ) (hn : n < s) : ∑ j ∈ nextParts i n, slope h i j + 4 ≤ 4 * ∏ k ∈ nextParts i n, h k := by
    induction n with
    | zero => simp [nextParts_zero]
    | succ n ih =>
      obtain ⟨j, new, next, last⟩ := nextParts_succ h i hn
      rw [next, sum_insert new, last, next, prod_insert new]
      have := Nat.mul_le_mul_right (∏ k ∈ nextParts i n, h k) (large j)
      have := ih (by omega)
      omega
  have := partialSum (s - 1) (by have := i.pos; omega)
  rwa [nextParts_last] at this

theorem offset_const (h : ℕ) (i : Fin s) : offset (fun _ => h) i = 2 * ∑ k ∈ Ico 1 s, h ^ k := by
  have partialSum (n : ℕ) (hn : n < s) :
      #(nextParts i n) = n ∧ ∑ j ∈ nextParts i n, slope (fun _ => h) i j = 2 * ∑ k ∈ Ico 1 (n + 1), h ^ k := by
    induction n with
    | zero => simp [nextParts_zero]
    | succ n ih =>
      obtain ⟨j, new, next, last⟩ := nextParts_succ (fun _ => h) i hn
      obtain ⟨size, sum⟩ := ih (by omega)
      rw [next, sum_insert new, last, next, prod_const, card_insert_of_notMem new, size, sum,
        sum_Ico_succ_top (Nat.le_add_left 1 n)]
      exact ⟨rfl, by ring⟩
  have := (partialSum (s - 1) (by have := i.pos; omega)).2
  rwa [nextParts_last, Nat.sub_add_cancel i.pos] at this

theorem offset_bounds : OffsetBounds := fun s i => by
  refine ⟨fun h large => ?_, fun h => offset_const h i⟩
  have pos : (h i : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by have := large i; omega)
  have bound : (offset h i + 4 : ℝ) ≤ 4 * (∏ k ∈ univ.erase i, h k : ℕ) := by exact_mod_cast offset_add_four_le large i
  rw [← prod_erase_mul univ h (mem_univ i), Nat.cast_mul, mul_div_cancel_right₀ _ pos]
  linarith

/-- For equal factors, the offset is at most `2 q / (h - 1)`. -/
theorem offset_const_le {h : ℕ} (hh : 1 < h) (i : Fin s) : (offset (fun _ => h) i : ℝ) ≤ 2 / (h - 1 : ℝ) * h ^ s := by
  have one_lt : (1 : ℝ) < h := by exact_mod_cast hh
  rw [offset_const, div_mul_eq_mul_div, le_div_iff₀ (sub_pos.2 one_lt)]
  push_cast
  rw [mul_assoc, geom_sum_Ico_mul _ i.pos]
  linarith

end Tanner
