import AffineExtractors.Formula
import AffineExtractors.Recursion.Construction
import AffineExtractors.Statements
import Shared.LinearAlgebra.Logb

/-!
# The sizes in the recursion

The inequalities (A.1). Each level multiplies the degree by `2χ`, and the degree has to stay polynomial in `m`. This is
what the lower bound on `m` in Theorem A.1 is for.
-/

namespace AffineExtractors.Recursion

open Real

/-- The parameters leave room for `H` levels. -/
structure Fits (C : Recursion) (H : ℕ) : Prop where
  six_le : 6 ≤ C.χ
  shallow : (2 * C.χ) ^ (H + 7) ≤ C.m
  /-- The number of bad seeds is at most the square root of the number of all seeds. -/
  few_bad : (C.e * (C.width H * C.χ)) ^ 2 ≤ 2 ^ C.χ

variable {C : Recursion} {H j R : ℕ}

theorem R_succ (C : Recursion) (j : ℕ) : C.R (j + 1) = 2 * C.χ * C.R j := by unfold R; ring

namespace Fits

variable (h : C.Fits H)
include h

theorem χ_le : 1000 * C.χ ≤ C.m :=
  calc 1000 * C.χ ≤ 12 ^ 3 * (2 * C.χ) := by omega
    _ ≤ (2 * C.χ) ^ 4 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 h.six_le) 3)
    _ ≤ C.m := (Nat.pow_le_pow_right (by have := h.six_le; omega) (by omega)).trans h.shallow

theorem le_m : 6000 ≤ C.m := (Nat.mul_le_mul_left 1000 h.six_le).trans h.χ_le

theorem m_pos : 0 < C.m := by have := h.le_m; omega

theorem χ_pos : 0 < C.χ := by have := h.six_le; omega

theorem m_le_e : C.m ≤ C.e := Nat.le_self_pow (by norm_num) _

theorem K_pos : 0 < C.K := Nat.mul_pos (Nat.mul_pos four_pos h.m_pos) h.χ_pos

theorem mono (le : j ≤ H) : C.Fits j where
  six_le := h.six_le
  shallow := (Nat.pow_le_pow_right (Nat.mul_pos two_pos h.χ_pos) (by omega)).trans h.shallow
  few_bad := le_trans (by unfold width; gcongr; exact h.m_pos) h.few_bad

theorem le_T : 24 * (C.K * C.r) ≤ C.T := by
  rw [T, mul_assoc]
  gcongr
  exact Nat.le_mul_of_pos_right _ h.χ_pos

theorem seven_le_T : 7 ≤ C.T := le_mul_of_le_of_one_le (by have := h.K_pos; omega) h.m_pos

theorem le_R : 7 * C.T * (C.T + 1) ≤ C.R H :=
  le_mul_of_le_of_one_le (by linarith [Nat.mul_le_mul_left C.T h.seven_le_T])
    (Nat.one_le_pow _ _ (Nat.mul_pos two_pos h.χ_pos))

/-- There are fewer seeds than the least degree. -/
theorem seeds_lt_R : C.K * C.r + 2 ≤ C.R H := by linarith [h.le_T, h.le_R, h.seven_le_T, Nat.zero_le (C.T * C.T)]

theorem R_le : 2 * C.R H ≤ C.m ^ 5 :=
  calc 2 * C.R H = 36864 * (2 * C.χ) ^ (H + 2) * C.m ^ 4 := by unfold R T K; ring
    _ ≤ (2 * C.χ) ^ 5 * (2 * C.χ) ^ (H + 2) * C.m ^ 4 := by
        gcongr
        exact le_trans (by norm_num) (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 h.six_le) 5)
    _ = C.m ^ 4 * (2 * C.χ) ^ (H + 7) := by ring
    _ ≤ C.m ^ 5 := Nat.mul_le_mul_left _ h.shallow

/-- Even the highest rung has room for enough copies. -/
theorem room (pos : 0 < R) (hR : R ≤ C.m ^ 5) : 7 * ((C.K + 2) * C.m) * (3 * C.T * (R + 12) * leaves R) ≤ C.e := by
  have : C.m ^ 5 * 6000 ≤ C.m ^ 6 := Nat.mul_le_mul_left _ h.le_m
  have hK : 250 * C.K ≤ C.m ^ 2 := by unfold K; linarith [Nat.mul_le_mul_left C.m h.χ_le]
  have := h.K_pos
  have hl : leaves R ≤ C.m ^ 20 := (Nat.pow_le_pow_iff_left three_ne_zero).1 <|
    (leaves_cube_le pos).trans ((Nat.pow_le_pow_left (show 2 * R ≤ C.m ^ 6 by omega) 10).trans_eq (by ring))
  calc _ = 7 * (C.K + 2) * (72 * C.K) * C.m ^ 2 * (R + 12) * leaves R := by unfold T; ring
    _ ≤ C.m ^ 2 * C.m ^ 2 * C.m ^ 2 * C.m ^ 6 * C.m ^ 20 := by gcongr ?_ * ?_ * _ * ?_ * ?_ <;> omega
    _ = C.m ^ 32 := by ring
    _ ≤ C.e := Nat.pow_le_pow_right h.m_pos (by norm_num)

/-- The field is large enough for the strings. -/
theorem length_lt : 4 * (C.width H * C.χ) < 2 ^ C.χ := by
  have e_pos := h.m_pos.trans_le h.m_le_e
  have pos : 0 < C.width H * C.χ := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos four_pos e_pos) (Nat.pow_pos h.m_pos)) h.χ_pos
  exact (Nat.mul_lt_mul_of_pos_right (by have := h.le_m.trans h.m_le_e; omega) pos).trans_le
    ((Nat.le_self_pow two_ne_zero _).trans h.few_bad)

end Fits

/-! ## The range of Theorem A.1 -/

/-- The range is empty unless `n ≥ 2¹⁰⁰⁰⁰⁰`. -/
theorem large_of_range {n m : ℕ} (multiple : chi n ∣ m)
    (large : (2 : ℝ) ^ (2 * √(logb 2 n * logb 2 (logb 2 n))) ≤ m) (short : m ^ 40 ≤ n) : 2 ^ 100000 ≤ n := by
  have m_pos : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) large
  have pos : 0 < chi n := Nat.pos_of_dvd_of_pos multiple (Nat.cast_pos.1 m_pos)
  have four_le : 2 ^ 2 ≤ m := le_trans (by unfold chi at *; omega) (Nat.le_of_dvd (Nat.cast_pos.1 m_pos) multiple)
  have n_pos : (0 : ℝ) < n := Nat.cast_pos.2 ((Nat.pow_pos (Nat.cast_pos.1 m_pos)).trans_le short)
  have le_log {j : ℕ} {x : ℝ} (h : 2 ^ j ≤ x) : j ≤ logb 2 x :=
    (le_logb_iff_rpow_le one_lt_two (lt_of_lt_of_le (by positivity) h)).2 (by rwa [rpow_natCast])
  have root : 40 * logb 2 m ≤ logb 2 n := by
    have := logb_le_logb_of_le one_lt_two (pow_pos m_pos 40) (show _ ≤ (n : ℝ) by exact_mod_cast short)
    rwa [logb_pow] at this
  have start := le_log (j := 2) (x := m) (by exact_mod_cast four_le)
  rw [← le_logb_iff_rpow_le one_lt_two m_pos] at large
  rw [← Nat.cast_le (α := ℝ), Nat.cast_pow, Nat.cast_two, ← rpow_natCast, ← le_logb_iff_rpow_le one_lt_two n_pos]
  generalize logb 2 n = a at *
  push_cast at start ⊢
  -- So `a = log n` is at least `80` and at least `6400 log a`.
  have grows : 6400 * logb 2 a ≤ a := by
    have := sqrt_le_iff.1 (show √(a * logb 2 a) ≤ a / 80 by linarith)
    nlinarith
  have := le_log (j := 6) (x := a) (by linarith)
  have := le_log (j := 15) (x := a) (by push_cast at this; linarith)
  have := le_log (j := 16) (x := a) (by push_cast at this; linarith)
  push_cast at this
  linarith

theorem shallow_of_large {n m : ℕ} (hn : 2 ^ 100000 ≤ n)
    (large : (2 : ℝ) ^ (2 * √(logb 2 n * logb 2 (logb 2 n))) ≤ m) : (2 * chi n) ^ (Nat.clog m n + 7) ≤ m := by
  have long : (100000 : ℕ) ≤ logb 2 n := by
    rw [le_logb_iff_rpow_le one_lt_two (Nat.cast_pos.2 ((Nat.two_pow_pos _).trans_le hn)), rpow_natCast,
      ← Nat.cast_two, ← Nat.cast_pow, Nat.cast_le]
    exact hn
  push_cast at long
  have a_pos : 0 < logb 2 n := by linarith
  have b_pos : 0 < logb 2 (logb 2 n) := logb_pos one_lt_two (by linarith)
  have hχ : (2 * chi n : ℕ) ≤ logb 2 n ^ 2 := by
    have := Nat.ceil_lt_add_one a_pos.le
    rw [← Nat.cast_two, natCeil_logb_natCast, Nat.cast_two] at this
    unfold chi
    push_cast
    nlinarith
  have small : 16 * logb 2 (logb 2 n) ≤ √(logb 2 n * logb 2 (logb 2 n)) := by
    generalize logb 2 n = a at long a_pos b_pos
    have : log a ≤ 17 * log 2 + a / 2 ^ 17 := by
      have := log_le_sub_one_of_pos (show 0 < a / 2 ^ 17 by positivity)
      rw [log_div a_pos.ne' (by positivity), log_pow] at this
      push_cast at this
      linarith
    have : 256 * logb 2 a ≤ a := by
      rw [logb, ← mul_div_assoc, div_le_iff₀ (log_pos one_lt_two)]
      nlinarith [log_two_gt_d9, log_two_lt_d9]
    exact le_sqrt_of_sq_le (by nlinarith)
  have m_pos : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) large
  rw [← le_logb_iff_rpow_le one_lt_two m_pos] at large
  have μ_pos : 0 < logb 2 m := by linarith
  have depth : Nat.clog m n < logb 2 n / logb 2 m + 1 := by
    rw [← natCeil_logb_natCast, logb, ← div_div_div_cancel_right₀ (log_pos one_lt_two).ne']
    exact Nat.ceil_lt_add_one (div_pos a_pos μ_pos).le
  have square := pow_le_pow_left₀ (by positivity) large 2
  rw [mul_pow, sq_sqrt (by positivity)] at square
  have half : 2 * logb 2 (logb 2 n) * (logb 2 n / logb 2 m) ≤ logb 2 m / 2 := by
    rw [← mul_div_assoc, div_le_iff₀ μ_pos]
    linarith
  have : (logb 2 n ^ 2) ^ (Nat.clog m n + 7) ≤ m := by
    rw [← logb_le_logb one_lt_two (by positivity) m_pos, logb_pow, logb_pow]
    push_cast
    linarith [mul_le_mul_of_nonneg_left depth.le b_pos.le]
  exact_mod_cast (pow_le_pow_left₀ (Nat.cast_nonneg _) hχ _).trans this

/-- With `H = ⌈log n / log m⌉` levels the parameters fit, the top level holds the input, and the tree of recursive calls
has at most `n²` leaves. -/
theorem fits_of_shallow {n : ℕ} (hn : 1 < n) (hχ : C.χ = chi n) (hH : H = Nat.clog C.m n)
    (shallow : (2 * C.χ) ^ (H + 7) ≤ C.m) (short : C.m ^ 40 ≤ n) :
    C.Fits H ∧ n ≤ C.width H * C.χ ∧ C.K ^ H ≤ n ^ 2 := by
  have six_le : 6 ≤ C.χ := hχ ▸ Nat.le_mul_of_pos_right 6 (Nat.clog_pos one_lt_two hn)
  have power {k} (le : k ≤ H + 7) : (2 * C.χ) ^ k ≤ C.m := (Nat.pow_le_pow_right (by omega) le).trans shallow
  have square : 4 * C.χ ≤ (2 * C.χ) ^ 2 := by linarith [Nat.le_mul_self C.χ]
  have four_le := square.trans (power (by omega))
  have one_lt : 1 < C.m := by omega
  have le_n {k} (le : k ≤ 40) : C.m ^ k ≤ n := (Nat.pow_le_pow_right one_lt.le le).trans short
  have top : C.m ^ H ≤ C.m * n := hH ▸ (Nat.pow_clog_lt_mul one_lt (by omega)).le
  refine ⟨⟨six_le, shallow, ?_⟩, ?_, ?_⟩
  · calc _ = (C.m ^ 38 * (C.m ^ 38 * (4 * C.χ) * C.m ^ H)) ^ 2 := by unfold width e; ring
      _ ≤ (n * (C.m ^ 38 * C.m * (C.m * n))) ^ 2 := by gcongr (?_ * (_ * ?_ * ?_)) ^ 2; exact le_n (by norm_num)
      _ = (C.m ^ 40) ^ 2 * n ^ 4 := by ring
      _ ≤ n ^ 2 * n ^ 4 := by gcongr
      _ ≤ 2 ^ C.χ := by
          rw [← pow_add, hχ, chi, pow_mul']
          exact Nat.pow_le_pow_left (Nat.le_pow_clog one_lt_two n) 6
  · exact le_mul_of_le_of_one_le (le_mul_of_one_le_of_le (Nat.mul_pos four_pos (Nat.pow_pos one_lt.le))
      (hH ▸ Nat.le_pow_clog one_lt n)) (by omega)
  · calc C.K ^ H = (4 * C.χ) ^ H * C.m ^ H := by rw [K, mul_right_comm, mul_pow]
      _ ≤ ((2 * C.χ) ^ H) ^ 2 * (C.m * n) := by rw [pow_right_comm]; gcongr
      _ ≤ C.m ^ 2 * (C.m * n) := by gcongr; exact power (by omega)
      _ ≤ n ^ 2 := by rw [← mul_assoc, ← pow_succ, sq n]; gcongr; exact le_n (by norm_num)

end AffineExtractors.Recursion
