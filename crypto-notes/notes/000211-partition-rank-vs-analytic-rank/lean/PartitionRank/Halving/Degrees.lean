import Mathlib

/-! # The tolerance and the degrees (6.1)

Each argument is allowed a much higher degree than all the later ones together, and no degree depends on the rank. -/

namespace PartitionRank

open Finset

/-- The tolerance `η`. -/
noncomputable def tolerance (d : ℕ) : ℝ := 1 / (d * 2 ^ (d + 2))

/-- The ratio `8d / η` between consecutive degree bounds. -/
def degreeRatio (d : ℕ) : ℕ := d ^ 2 * 2 ^ (d + 5)

/-- The degree bound `B_i`, with the arguments numbered from `0`. -/
def degreeBound (d i : ℕ) : ℕ := 2 * degreeRatio d ^ (d - 1 - i)

variable {d : ℕ}

theorem tolerance_nonneg : 0 ≤ tolerance d := by unfold tolerance; positivity

variable [NeZero d]

theorem tolerance_mul : 4 * 2 ^ d * (d * tolerance d) = 1 := by
  have : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  unfold tolerance
  field_simp
  ring

theorem tolerance_small : 2 * d * tolerance d ≤ 1 := by
  have nonneg : 0 ≤ d * tolerance d := mul_nonneg d.cast_nonneg tolerance_nonneg
  linarith [tolerance_mul (d := d), mul_le_mul_of_nonneg_right (one_le_pow₀ (n := d) one_le_two) nonneg]

theorem tolerance_le_one : tolerance d ≤ 1 := by
  have : (1 : ℝ) ≤ d := mod_cast Nat.pos_of_neZero d
  linarith [tolerance_small (d := d), mul_le_mul_of_nonneg_right this (tolerance_nonneg (d := d))]

theorem two_le_degreeRatio : 2 ≤ degreeRatio d :=
  (Nat.le_self_pow (by omega) 2).trans (Nat.le_mul_of_pos_left _ (pow_pos (Nat.pos_of_neZero d) 2))

theorem degreeBound_pos (i : ℕ) : 0 < degreeBound d i :=
  Nat.mul_pos two_pos (pow_pos (two_pos.trans_le two_le_degreeRatio) _)

/-- A field with `4^(k²)` elements has room for all the degrees. -/
theorem degreeBound_le (i : ℕ) : 2 * degreeBound d i ≤ 4 ^ (d + 1) ^ 2 := by
  have square (n : ℕ) : n ^ 2 ≤ 2 ^ (n + 1) := by
    induction n with
    | zero => simp
    | succ n ih => have := n.lt_two_pow_self; grind
  have ratio : degreeRatio d ≤ 4 ^ (d + 3) :=
    (Nat.mul_le_mul_right _ (square d)).trans_eq (by rw [← pow_add, show 4 = 2 ^ 2 from rfl, ← pow_mul]; congr 1; omega)
  calc 2 * degreeBound d i = 4 * degreeRatio d ^ (d - 1 - i) := by rw [degreeBound]; omega
    _ ≤ 4 * (4 ^ (d + 3)) ^ (d - 1 - i) := by gcongr
    _ = 4 ^ ((d + 3) * (d - 1 - i) + 1) := by rw [← pow_mul, pow_succ' 4 (_ * _)]
    _ ≤ 4 ^ (d + 1) ^ 2 := Nat.pow_le_pow_right four_pos <| by
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one.2 (Nat.pos_of_neZero d)
      have := Nat.mul_le_mul_left (n + 1 + 3) (show n + 1 - 1 - i ≤ n by omega)
      linarith

/-- Each degree bound is much higher than the sum of the later ones. -/
theorem sum_degreeBound_le (i : Fin d) :
    4 * d * (∑ j : Fin d, if i < j then degreeBound d j else 0 : ℕ) ≤ tolerance d * degreeBound d i := by
  have geometric (m i : ℕ) (h : i + m + 1 = d) :
      degreeRatio d * ∑ j ∈ Ico (i + 1) d, degreeBound d j ≤ 2 * degreeBound d i := by
    induction m generalizing i with
    | zero => simp [← h]
    | succ m ih =>
      have next : degreeBound d i = degreeRatio d * degreeBound d (i + 1) := by
        rw [degreeBound, degreeBound, show d - 1 - i = d - 1 - (i + 1) + 1 by omega]; ring
      rw [sum_eq_sum_Ico_succ_bot (by omega), mul_add]
      linarith [ih (i + 1) (by omega), Nat.mul_le_mul_right (degreeBound d (i + 1)) (two_le_degreeRatio (d := d))]
  have reindex : (∑ j : Fin d, if i < j then degreeBound d j else 0) = ∑ j ∈ Ico (i.1 + 1) d, degreeBound d j := by
    refine (Fin.sum_univ_eq_sum_range (fun j => if i.1 < j then degreeBound d j else 0) d).trans ?_
    rw [← sum_filter]
    congr 1; ext j; simp; omega
  have bound := geometric (d - 1 - i) i (by omega)
  rw [reindex]
  generalize ∑ j ∈ Ico (i.1 + 1) d, degreeBound d j = s at *
  have scaled := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ).2 bound) (tolerance_nonneg (d := d))
  have ratio : tolerance d * degreeRatio d = 8 * d := by
    push_cast [degreeRatio]
    linear_combination 8 * d * tolerance_mul (d := d)
  rw [Nat.cast_mul, ← mul_assoc, ratio] at scaled
  push_cast at scaled
  linarith

end PartitionRank
