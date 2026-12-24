import Mathlib

/-! # Powers of two with one decimal

They are compared with other numbers through their tenth powers. -/

namespace ConstantNoise
variable {x y : ℝ}

theorem two_rpow_pow_ten (tenths : ℕ) (h : x * 10 = tenths) : ((2 : ℝ) ^ x) ^ 10 = 2 ^ tenths := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), Nat.cast_ofNat, h, Real.rpow_natCast]

theorem le_two_rpow (tenths : ℕ) (h : x * 10 = tenths := by norm_num) (le : y ^ 10 ≤ 2 ^ tenths := by norm_num) : y ≤ 2 ^ x :=
  le_of_pow_le_pow_left₀ (n := 10) (by omega) (by positivity) (by rwa [two_rpow_pow_ten tenths h])

theorem two_rpow_le (tenths : ℕ) (h : x * 10 = tenths := by norm_num) (le : 0 ≤ y ∧ 2 ^ tenths ≤ y ^ 10 := by norm_num) :
    2 ^ x ≤ y :=
  le_of_pow_le_pow_left₀ (n := 10) (by omega) le.1 (by rw [two_rpow_pow_ten tenths h]; exact le.2)

end ConstantNoise
