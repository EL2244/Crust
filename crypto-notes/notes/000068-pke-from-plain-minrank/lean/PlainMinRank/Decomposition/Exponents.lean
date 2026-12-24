import PlainMinRank.Definitions

/-! # Comparing sizes by their logarithms -/

namespace PlainMinRank.Exponents

variable {x y a b c n : ℕ}

theorem le (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right two_pos h

theorem mul_le (hx : x ≤ 2 ^ a) (hy : y ≤ 2 ^ b) (h : a + b ≤ c) : x * y ≤ 2 ^ c :=
  (Nat.mul_le_mul hx hy).trans ((pow_add 2 a b).ge.trans (le h))

theorem pow_le (hx : x ≤ 2 ^ a) (h : a * n ≤ c) : x ^ n ≤ 2 ^ c :=
  (Nat.pow_le_pow_left hx n).trans ((pow_mul 2 a n).ge.trans (le h))

/-- Comparing two multiples of an advantage. -/
theorem loss_le {δ ε : ℝ} (hε : 0 ≤ ε) (h : a ≤ b) (eq : δ = a * ε) : δ ≤ b * ε :=
  eq.trans_le (mul_le_mul_of_nonneg_right (Nat.cast_le.2 h) hε)

theorem rpow_le {u : ℝ} (h : u ≤ a) : (2 : ℝ) ^ u ≤ (2 ^ a : ℕ) := by
  rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le one_le_two h

theorem le_rpow {u : ℝ} (h : a ≤ u) : ((2 ^ a : ℕ) : ℝ) ≤ 2 ^ u := by
  rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le one_le_two h

theorem power_eq (l : ℕ) (μ : ℝ) : power (2 ^ l) μ = ⌈(2 : ℝ) ^ (l * μ)⌉₊ := by
  rw [power, Real.rpow_mul zero_le_two, Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat]

end PlainMinRank.Exponents
