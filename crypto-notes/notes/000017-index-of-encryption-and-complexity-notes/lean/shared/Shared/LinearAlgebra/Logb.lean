import Shared.LinearAlgebra.Definitions.Growth
import Shared.LinearAlgebra.Positivity

/-! # Logarithms to a base

Additions to Mathlib's rules for `Real.logb`: natural exponents and arguments, the base two, and the relation with the
logarithms of natural numbers that are rounded down and up. -/

namespace Real

variable {b x y : ℝ}

/-! ## Algebra -/

theorem logb_one_div (b x : ℝ) : logb b (1 / x) = -logb b x := by rw [one_div, logb_inv]

theorem logb_zpow (b x : ℝ) (k : ℤ) : logb b (x ^ k) = k * logb b x := by simp only [logb, log_zpow, mul_div_assoc]

theorem logb_sqrt (hx : 0 ≤ x) : logb b √x = logb b x / 2 := by
  simp only [logb, log_sqrt hx]; ring

theorem logb_pow_base (b x : ℝ) (k : ℕ) : logb (b ^ k) x = logb b x / k := by
  rw [logb, logb, log_pow, div_div, mul_comm]

theorem logb_mul_log (hb : 1 < b) : logb b x * log b = log x := div_mul_cancel₀ _ (log_pos hb).ne'

theorem rpow_logb_comm (hx : 0 < x) (hy : 0 < y) : x ^ logb b y = y ^ logb b x := by
  rw [rpow_def_of_pos hx, rpow_def_of_pos hy, logb, logb]; congr 1; ring

/-! ## Order -/

theorem one_le_logb (hb : 1 < b) (hx : b ≤ x) : 1 ≤ logb b x :=
  logb_self_eq_one hb ▸ logb_le_logb_of_le hb (one_pos.trans hb) hx

theorem logb_le_iff_le_pow {k : ℕ} (hb : 1 < b) (hx : 0 < x) : logb b x ≤ k ↔ x ≤ b ^ k := by
  rw [logb_le_iff_le_rpow hb hx, rpow_natCast]

theorem le_logb_iff_pow_le {k : ℕ} (hb : 1 < b) (hx : 0 < x) : k ≤ logb b x ↔ b ^ k ≤ x := by
  rw [le_logb_iff_rpow_le hb hx, rpow_natCast]

theorem logb_lt_iff_lt_pow {k : ℕ} (hb : 1 < b) (hx : 0 < x) : logb b x < k ↔ x < b ^ k := by
  rw [logb_lt_iff_lt_rpow hb hx, rpow_natCast]

theorem lt_logb_iff_pow_lt {k : ℕ} (hb : 1 < b) (hx : 0 < x) : k < logb b x ↔ b ^ k < x := by
  rw [lt_logb_iff_rpow_lt hb hx, rpow_natCast]

theorem le_rpow_logb (hb : 1 < b) (x : ℝ) : x ≤ b ^ logb b x := by
  rw [rpow_def_of_pos (one_pos.trans hb), mul_comm, logb_mul_log hb]; exact le_exp_log x

theorem le_rpow_of_logb_le (hb : 1 < b) (h : logb b x ≤ y) : x ≤ b ^ y :=
  (le_rpow_logb hb x).trans (rpow_le_rpow_of_exponent_le hb.le h)

/-! ## Natural arguments, where zero needs no exception -/

theorem logb_natCast_nonneg (hb : 1 ≤ b) (n : ℕ) : 0 ≤ logb b n := div_nonneg (log_natCast_nonneg n) (log_nonneg hb)

theorem log_natCast_le_log_natCast {m n : ℕ} (h : m ≤ n) : log m ≤ log n := by
  rcases m.eq_zero_or_pos with rfl | hm
  · simpa using log_natCast_nonneg n
  · exact log_le_log (Nat.cast_pos.2 hm) (Nat.cast_le.2 h)

theorem logb_natCast_le_logb_natCast (hb : 1 ≤ b) {m n : ℕ} (h : m ≤ n) : logb b m ≤ logb b n :=
  div_le_div_of_nonneg_right (log_natCast_le_log_natCast h) (log_nonneg hb)

theorem logb_lt_natLog_add_one (n b : ℕ) : logb b n < Nat.log b n + 1 :=
  natFloor_logb_natCast b n ▸ Nat.lt_floor_add_one _

theorem logb_le_clog (n b : ℕ) : logb b n ≤ Nat.clog b n := natCeil_logb_natCast b n ▸ Nat.le_ceil _

theorem clog_lt_logb_add_one (n b : ℕ) : Nat.clog b n < logb b n + 1 :=
  natCeil_logb_natCast b n ▸ Nat.ceil_lt_add_one ((Nat.cast_nonneg _).trans (natLog_le_logb n b))

/-! ## The base two, without side conditions on the base -/

@[simp] theorem logb_two_two : logb 2 2 = 1 := logb_self_eq_one one_lt_two

@[simp] theorem logb_two_two_pow (k : ℕ) : logb 2 (2 ^ k) = k := by rw [logb_pow, logb_two_two, mul_one]

@[simp] theorem logb_two_two_zpow (k : ℤ) : logb 2 (2 ^ k) = k := by rw [logb_zpow, logb_two_two, mul_one]

@[simp] theorem logb_two_two_rpow (x : ℝ) : logb 2 (2 ^ x) = x := logb_rpow two_pos one_lt_two.ne'

theorem two_rpow_logb (hx : 0 < x) : 2 ^ logb 2 x = x := rpow_logb two_pos one_lt_two.ne' hx

theorem two_rpow_mul_logb (hx : 0 < x) (y : ℝ) : 2 ^ (y * logb 2 x) = x ^ y := by
  rw [mul_comm, rpow_mul zero_le_two, two_rpow_logb hx]

theorem exp_eq_two_rpow (x : ℝ) : exp x = 2 ^ (x / log 2) := by
  rw [rpow_def_of_pos two_pos, mul_div_cancel₀ _ (log_pos one_lt_two).ne']

theorem log_two_pos : 0 < log 2 := log_pos one_lt_two

theorem logb_two_natCast_nonneg (n : ℕ) : 0 ≤ logb 2 n := logb_natCast_nonneg one_le_two n

positivity_lemma logb_two_natCast_nonneg

theorem logb_two_le_logb_two (hx : 0 < x) (h : x ≤ y) : logb 2 x ≤ logb 2 y := logb_le_logb_of_le one_lt_two hx h

theorem log_two_lt_one : log 2 < 1 := by
  have := log_lt_sub_one_of_pos (x := 2) two_pos one_lt_two.ne'
  linarith

theorem half_lt_log_two : 1 / 2 < log 2 := by
  have := log_lt_sub_one_of_pos (x := 2⁻¹) (by norm_num) (by norm_num)
  rw [log_inv] at this
  linarith

theorem log_le_logb_two (hx : 1 ≤ x) : log x ≤ logb 2 x :=
  (le_div_iff₀ log_two_pos).2 (mul_le_of_le_one_right (log_nonneg hx) log_two_lt_one.le)

theorem logb_two_le_two_mul_log (hx : 1 ≤ x) : logb 2 x ≤ 2 * log x :=
  (div_le_iff₀ log_two_pos).2 (by nlinarith [log_nonneg hx, half_lt_log_two])

theorem logb_two_le_self (hx : 0 ≤ x) : logb 2 x ≤ x := by
  rcases le_total x 1 with h | h
  · exact (logb_nonpos one_lt_two hx h).trans hx
  · exact (logb_two_le_two_mul_log h).trans (two_mul_le_exp.trans (exp_log (by linarith)).le)

theorem natLog_two_le_logb (n : ℕ) : Nat.log 2 n ≤ logb 2 n := by exact_mod_cast natLog_le_logb n 2

theorem logb_lt_natLog_two_add_one (n : ℕ) : logb 2 n < Nat.log 2 n + 1 := by
  exact_mod_cast logb_lt_natLog_add_one n 2

theorem logb_lt_log2_add_one (n : ℕ) : logb 2 n < Nat.log2 n + 1 := Nat.log2_eq_log_two ▸ logb_lt_natLog_two_add_one n

theorem logb_le_clog_two (n : ℕ) : logb 2 n ≤ Nat.clog 2 n := by exact_mod_cast logb_le_clog n 2

theorem clog_two_lt_logb_add_one (n : ℕ) : Nat.clog 2 n < logb 2 n + 1 := by
  exact_mod_cast clog_lt_logb_add_one n 2

/-! ## Rounding a real number to a power of the base -/

theorem le_pow_natCeil_logb (hb : 1 < b) (x : ℝ) : x ≤ b ^ ⌈logb b x⌉₊ := by
  rw [← rpow_natCast]; exact le_rpow_of_logb_le hb (Nat.le_ceil _)

theorem pow_natCeil_logb_lt (hb : 1 < b) (hx : 1 ≤ x) : b ^ ⌈logb b x⌉₊ < b * x := by
  have hb0 : 0 < b := by linarith
  have hx0 : 0 < x := by linarith
  rw [← lt_logb_iff_pow_lt hb (mul_pos hb0 hx0), logb_mul hb0.ne' hx0.ne', logb_self_eq_one hb, add_comm]
  exact Nat.ceil_lt_add_one (logb_nonneg hb hx)

theorem pow_natFloor_logb_le (hb : 1 < b) (hx : 1 ≤ x) : b ^ ⌊logb b x⌋₊ ≤ x :=
  (le_logb_iff_pow_le hb (by linarith)).1 (Nat.floor_le (logb_nonneg hb hx))

theorem lt_pow_natFloor_logb_add_one (hb : 1 < b) (x : ℝ) : x < b ^ (⌊logb b x⌋₊ + 1) := by
  rw [← rpow_natCast, Nat.cast_add_one]
  exact (le_rpow_logb hb x).trans_lt (rpow_lt_rpow_of_exponent_lt hb (Nat.lt_floor_add_one _))

end Real

/-! ## Rounded logarithms of products and powers -/

namespace Nat

variable {b : ℕ}

theorem clog_le_log_add_one (b n : ℕ) : clog b n ≤ log b n + 1 := by
  rcases le_or_gt b 1 with hb | hb
  · simp [clog_of_left_le_one hb]
  · exact (clog_le_iff_le_pow hb).2 (lt_pow_succ_log_self hb n).le

theorem pow_clog_lt_mul (hb : 1 < b) {n : ℕ} (hn : 0 < n) : b ^ clog b n < b * n := by
  have := Real.pow_natCeil_logb_lt (b := b) (x := n) (by exact_mod_cast hb) (by exact_mod_cast hn)
  rw [Real.natCeil_logb_natCast] at this
  exact_mod_cast this

theorem clog_mul_le (hb : 1 < b) (m n : ℕ) : clog b (m * n) ≤ clog b m + clog b n := by
  rw [clog_le_iff_le_pow hb, Nat.pow_add]; exact Nat.mul_le_mul (le_pow_clog hb m) (le_pow_clog hb n)

theorem clog_pow_le (hb : 1 < b) (n k : ℕ) : clog b (n ^ k) ≤ k * clog b n := by
  rw [clog_le_iff_le_pow hb, Nat.mul_comm, Nat.pow_mul]; exact Nat.pow_le_pow_left (le_pow_clog hb n) k

theorem log_add_log_le_log_mul (hb : 1 < b) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) : log b m + log b n ≤ log b (m * n) :=
  le_log_of_pow_le hb (Nat.pow_add .. ▸ Nat.mul_le_mul (pow_log_le_self b hm) (pow_log_le_self b hn))

theorem log_mul_le (hb : 1 < b) (m n : ℕ) : log b (m * n) ≤ log b m + log b n + 1 := by
  have h := Nat.mul_lt_mul'' (lt_pow_succ_log_self hb m) (lt_pow_succ_log_self hb n)
  rw [← Nat.pow_add] at h
  have := log_lt_of_lt_pow' (by omega) h
  omega

theorem log_pow_le (hb : 1 < b) (n k : ℕ) : log b (n ^ k) ≤ k * (log b n + 1) :=
  (log_le_clog _ _).trans ((clog_pow_le hb n k).trans (Nat.mul_le_mul_left k (clog_le_log_add_one b n)))

end Nat
