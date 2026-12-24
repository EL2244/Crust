import ShannonKEM.Background.CloseRates
/-! This file proves `pow_up`: if `v` is a nonnegative rational and `n` is a natural number with
`n * v ≤ 1`, then `(1 + v) ^ n ≤ 1 + n * v + (n * v) ^ 2`. -/
noncomputable section
namespace ShannonKEM
open Classical
/-- A bound of second order on a power, for `n v ≤ 1`. -/
theorem pow_up {v : ℚ} (h0 : 0 ≤ v) (n : ℕ) : n * v ≤ 1 → (1 + v) ^ n ≤ 1 + n * v + n * v * (n * v) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    intro h
    have h' : n * v ≤ 1 := by lin
    have := mul_le_mul_of_nonneg_left (ih h') (show 0 ≤ 1 + v by lin)
    have a := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (mul_self_nonneg v)
    have := mul_le_mul_of_nonneg_left h' a
    have := mul_self_nonneg v
    lin
end ShannonKEM
