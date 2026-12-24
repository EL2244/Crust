import Mathlib
/-! Three calculations with exponents. -/
namespace Choiceless
open Filter

/-- The choice `ε = 1 / (4 d k)` in the proof of Theorem 5.6. A step from a state with `N` active objects uses at most
`N ^ d` objects, and one of these has `n` obstacles. -/
theorem exponent_bound {n N d k m : ℕ} (hd : 0 < d) (hk : 0 < k) (orbit : 2 ^ n ≤ (N ^ d) ^ 2)
    (bound : (N : ℝ) ≤ 2 ^ (1 / (4 * d * k : ℝ) * m)) : 2 * k * n ≤ m := by
  have powers : (2 : ℝ) ^ (n : ℝ) ≤ 2 ^ (m / (2 * k) : ℝ) := calc
    _ ≤ ((N : ℝ) ^ d) ^ 2 := mod_cast orbit
    _ ≤ ((2 ^ (1 / (4 * d * k : ℝ) * m)) ^ d) ^ 2 := by gcongr
    _ = _ := by simp only [← Real.rpow_mul_natCast two_pos.le]; congr 1; field
  rw [Real.rpow_le_rpow_left_iff one_lt_two, le_div_iff₀' (by positivity)] at powers
  exact_mod_cast powers

/-- A polynomial in a number of order `m³` is eventually below `2 ^ (ε m)`. -/
theorem polynomial_le_exponential (B : ℕ) (q : Polynomial ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ n ≤ B * m ^ 3, ((q.eval n : ℕ) : ℝ) ≤ 2 ^ (ε * m) := by
  have small := Asymptotics.IsLittleO.fun_sum (s := .range (q.natDegree + 1)) fun i _ =>
    (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) (3 * i) (Real.one_lt_rpow one_lt_two hε)).const_mul_left
      (q.coeff i * B ^ i)
  filter_upwards [small.eventuallyLE] with m h n hn
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at h
  grw [Real.rpow_mul_natCast two_pos.le, ← h, q.eval_eq_sum_range, hn]
  simp [mul_pow, pow_mul, mul_assoc]

/-- The largest grid that fits into size `N` has a side proportional to the cube root of `N`. -/
theorem exists_side {C N : ℕ} (hC : 0 < C) (hN : C ≤ N) :
    ∃ m : ℕ, 1 ≤ m ∧ C * m ^ 3 ≤ N ∧ (N : ℝ) ^ (1 / 3 : ℝ) ≤ 2 * C * m := by
  obtain ⟨m, fits⟩ : ∃ m, ∀ k, k ≤ m ↔ C * k ^ 3 ≤ N :=
    ⟨Nat.nthRoot 3 (N / C), fun k => by rw [Nat.le_nthRoot_iff three_ne_zero, Nat.le_div_iff_mul_le hC, mul_comm]⟩
  have pos : 1 ≤ m := (fits 1).2 (by simpa)
  have le : N ≤ (2 * C * m) ^ 3 := calc
    N ≤ C * (2 * m) ^ 3 := by have := fits (2 * m); omega
    _ ≤ C ^ 3 * (2 * m) ^ 3 := Nat.mul_le_mul_right _ (Nat.le_self_pow three_ne_zero C)
    _ = _ := by ring
  refine ⟨m, pos, (fits m).1 le_rfl, ?_⟩
  rw [one_div, Real.rpow_inv_le_iff_of_pos N.cast_nonneg (by positivity) three_pos]
  exact_mod_cast le

end Choiceless
