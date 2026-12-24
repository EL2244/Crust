import ShannonKEM.Statements.Classical
/-!
# The margins

Prange's count is a ratio of two falling factorials, which the kernel evaluates, and ln 2 is at
least 1024/1479.
-/
namespace ShannonKEM.KEM.Margins

theorem log_two_ge : (1024 / 1479 : ℝ) ≤ Real.log 2 := le_trans (by norm_num) Real.log_two_gt_d9.le

theorem hasMargin {L : ClassicalLevel} {cost : ℝ} {bits : ℕ} (W : ℕ) (le : cost ≤ W)
    (numbers : 0 < L.problem.r.descFactorial L.problem.t ∧
      2 ^ bits * W * (1479 * L.problem.r.descFactorial L.problem.t) ≤
        1024 * L.problem.n.descFactorial L.problem.t) : L.HasMargin cost bits := by
  have ratio : L.problem.prange =
      L.problem.n.descFactorial L.problem.t / L.problem.r.descFactorial L.problem.t := by
    rw [Nat.descFactorial_eq_factorial_mul_choose,
      Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, Nat.cast_mul,
      mul_div_mul_left _ _ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)), SD.prange]
  calc _ ≤ (2 ^ bits * W : ℝ) := by gcongr
    _ ≤ 1024 / 1479 * L.problem.prange := by
      rw [ratio, div_mul_div_comm, le_div_iff₀ (mul_pos (by norm_num) (Nat.cast_pos.2 numbers.1))]
      exact_mod_cast numbers.2
    _ ≤ _ := mul_le_mul_of_nonneg_right log_two_ge (by rw [ratio]; positivity)

theorem tenth_power {x : ℝ} {n : ℕ} (h : x * 10 = n) : ((2 : ℝ) ^ x) ^ 10 = (2 ^ n : ℕ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, Nat.cast_ofNat, h, Real.rpow_natCast,
    Nat.cast_pow, Nat.cast_ofNat]

theorem le_two_rpow {x : ℝ} {W : ℕ} (n : ℕ) (h : x * 10 = n) (le : W ^ 10 ≤ 2 ^ n) :
    (W : ℝ) ≤ 2 ^ x :=
  le_of_pow_le_pow_left₀ (n := 10) (by decide) (by positivity) (by
    rw [tenth_power h, ← Nat.cast_pow]; exact Nat.cast_le.2 le)

theorem two_rpow_le {x : ℝ} {W : ℕ} (n : ℕ) (h : x * 10 = n) (le : 2 ^ n ≤ W ^ 10) :
    2 ^ x ≤ (W : ℝ) :=
  le_of_pow_le_pow_left₀ (n := 10) (by decide) W.cast_nonneg (by
    rw [tenth_power h, ← Nat.cast_pow]; exact Nat.cast_le.2 le)

end ShannonKEM.KEM.Margins
