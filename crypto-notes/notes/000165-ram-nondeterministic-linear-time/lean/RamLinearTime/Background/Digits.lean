import Mathlib

/-! # Numbers and their digits -/

namespace RamLinearTime

open Finset

theorem two_digits_mod {a H : ℕ} (ha : a < H) (b : ℕ) : (a + H * b) % H = a := by
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]

theorem two_digits_div {a H : ℕ} (ha : a < H) (b : ℕ) : (a + H * b) / H = b := by
  rw [Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt ha), Nat.div_eq_of_lt ha, Nat.zero_add]

theorem sum_digits (v N c : ℕ) : ∑ e ∈ range c, v / N ^ e % N * N ^ e = v % N ^ c := by
  induction c with
  | zero => exact (Nat.mod_one v).symm
  | succ c ih => rw [sum_range_succ, ih, Nat.mod_pow_succ, Nat.mul_comm]

/-- The number with the `R` digits `f 0 % B, f 1 % B, …` in base `B`. -/
def packDigits (B R : ℕ) (f : ℕ → ℕ) : ℕ := Nat.ofDigits B ((List.range R).map (f · % B))

variable {B : ℕ}

theorem packDigits_lt (pos : 0 < B) (R : ℕ) (f : ℕ → ℕ) : packDigits B R f < B ^ R := by
  rw [← Nat.mod_eq_iff_lt (by positivity), packDigits, Nat.ofDigits_mod_pow_eq_ofDigits_take R pos _ (by simp [Nat.mod_lt, pos]),
    List.take_of_length_le (by simp)]

theorem packDigits_digit (pos : 0 < B) (R j : ℕ) (f : ℕ → ℕ) : packDigits B R f / B ^ j % B = if j < R then f j % B else 0 := by
  rw [packDigits, Nat.ofDigits_div_pow_eq_ofDigits_drop j pos _ (by simp [Nat.mod_lt, pos]), Nat.ofDigits_mod_eq_head!,
    List.head!_eq_head?_getD, List.head?_drop]
  split_ifs with lt <;> simp [lt]

end RamLinearTime
