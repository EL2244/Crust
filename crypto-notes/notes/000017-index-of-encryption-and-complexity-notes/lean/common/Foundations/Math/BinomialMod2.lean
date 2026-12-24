import Foundations.Math.F2

/-! # Parity of binomial coefficients -/

noncomputable section

namespace Pke

/-- Comparison of coefficients in `(X + 1) ^ (2 ^ m + s) = (X ^ 2 ^ m + 1) (X + 1) ^ s`. -/
theorem choose_two_pow_add_eq (m s k : ℕ) : ((2 ^ m + s).choose k : F2) =
    s.choose k + if 2 ^ m ≤ k then (s.choose (k - 2 ^ m) : F2) else 0 := by
  simp only [← Polynomial.coeff_X_add_one_pow F2]
  rw [pow_add, add_pow_char_pow, one_pow, add_mul, one_mul, Polynomial.coeff_add, Polynomial.coeff_X_pow_mul',
    add_comm]

theorem choose_two_pow_add_of_lt {m s k : ℕ} (hk : k < 2 ^ m) : ((2 ^ m + s).choose k : F2) = s.choose k := by
  rw [choose_two_pow_add_eq, ite_eq_right hk.not_ge, add_zero]

/-- If two numbers add in binary with no carry, the sum has no more digits than the summands. -/
theorem add_lt_two_pow_of_choose_ne_zero {m a b : ℕ} (ha : a < 2 ^ m) (hb : b < 2 ^ m)
    (h : ((a + b).choose a : F2) ≠ 0) : a + b < 2 ^ m := by
  by_contra hab
  obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le (not_lt.1 hab)
  rw [hs, choose_two_pow_add_of_lt ha, Nat.choose_eq_zero_of_lt (by omega)] at h
  simp at h

theorem choose_two_pow_add {m a : ℕ} (ha : a < 2 ^ m) : ((2 ^ m + a).choose (2 ^ m) : F2) = 1 := by
  rw [choose_two_pow_add_eq, Nat.choose_eq_zero_of_lt ha]
  simp

end Pke
