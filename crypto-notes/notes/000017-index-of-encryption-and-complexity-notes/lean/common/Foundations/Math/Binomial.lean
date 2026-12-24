import Mathlib

/-! Proves the binomial coefficient bound C(l, a) · a^a ≤ (4l)^a for natural numbers l and a, that is, C(l, a) ≤
(4l/a)^a with the denominator cleared. -/

noncomputable section

namespace Pke

open Finset

/-- The inequality `C(l, a) ≤ (4 l / a) ^ a`, with the denominator cleared. -/
theorem choose_mul_pow_self_le (l a : ℕ) : l.choose a * a ^ a ≤ (4 * l) ^ a := by
  have h1 : a ^ a ≤ a.factorial * 4 ^ a := by
    calc a ^ a ≤ (2 * a + 1 - a) ^ a := Nat.pow_le_pow_left (by omega) _
      _ ≤ (2 * a).descFactorial a := Nat.pow_sub_le_descFactorial _ _
      _ ≤ a.factorial * 2 ^ (2 * a) := by
        rw [Nat.descFactorial_eq_factorial_mul_choose]
        exact Nat.mul_le_mul_left _ (Nat.choose_le_two_pow _ _)
      _ = _ := by rw [pow_mul]; norm_num
  calc _ ≤ l.choose a * (a.factorial * 4 ^ a) := Nat.mul_le_mul_left _ h1
    _ = 4 ^ a * l.descFactorial a := by rw [Nat.descFactorial_eq_factorial_mul_choose]; ring
    _ ≤ _ := by
      rw [mul_pow]
      exact Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow _ _)

end Pke
