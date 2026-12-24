import Shared.LinearAlgebra.Binomial

/-! # Stirling's formula, with explicit bounds

Mathlib has the lower bound `√(2πn) (n/e)^n ≤ n!`. Here are Robbins's upper bound, which is larger by the factor
`e^(1/12n)`, and the sharp bounds on binomial coefficients that follow from the two. -/

noncomputable section

open Real
open Nat (centralBinom)

namespace Stirling

variable {a b m n : ℕ}

/-! ## Wallis's bounds -/

private theorem wallis_mul (n : ℕ) : Wallis.W n * ((2 * n + 1) * (centralBinom n / 4 ^ n : ℝ) ^ 2) = 1 := by
  have h : (2 : ℝ) ^ (4 * n) = (4 ^ n) ^ 2 := by rw [pow_mul, pow_right_comm (4 : ℝ)]; norm_num
  rw [Wallis.W_eq_factorial_ratio, Nat.centralBinom_eq_two_mul_choose, two_mul n, Nat.cast_add_choose, h]
  field_simp

theorem pi_mul_centralBinom_sq_le (n : ℕ) : π * n * (centralBinom n / 4 ^ n : ℝ) ^ 2 ≤ 1 := by
  have h : π * n ≤ (2 * n + 1) / (2 * n + 2) * (π / 2) * (2 * n + 1) := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith [pi_pos]
  refine le_trans ?_ (wallis_mul n).le
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h.trans (mul_le_mul_of_nonneg_right (Wallis.le_W n) (by positivity))) (sq_nonneg _)

theorem one_le_pi_mul_centralBinom_sq (n : ℕ) : 1 ≤ π * (n + 1 / 2) * (centralBinom n / 4 ^ n : ℝ) ^ 2 :=
  (wallis_mul n).ge.trans ((mul_le_mul_of_nonneg_right (Wallis.W_le n) (by positivity)).trans_eq (by ring))

theorem centralBinom_le (hn : 0 < n) : (centralBinom n : ℝ) ≤ 4 ^ n / √(π * n) := by
  have hπ := pi_pos
  rw [div_eq_mul_inv, ← div_le_iff₀' (by positivity), ← sqrt_inv, inv_eq_one_div]
  exact le_sqrt_of_sq_le ((le_div_iff₀' (by positivity)).2 (pi_mul_centralBinom_sq_le n))

theorem le_centralBinom (n : ℕ) : 4 ^ n / √(π * (n + 1 / 2)) ≤ centralBinom n := by
  have hπ := pi_pos
  rw [div_eq_mul_inv, ← le_div_iff₀' (by positivity), ← sqrt_inv, inv_eq_one_div]
  exact sqrt_le_iff.2 ⟨by positivity, (div_le_iff₀' (by positivity)).2 (one_le_pi_mul_centralBinom_sq n)⟩

/-! ## The error term -/

/-- The amount by which `log n!` exceeds Stirling's approximation. -/
def error (n : ℕ) : ℝ := log n.factorial - ((n + 1 / 2) * log n - n + log (2 * π) / 2)

theorem error_eq (hn : 0 < n) : error n = log (stirlingSeq n) - log √π := by
  have h0 : (n : ℝ) ≠ 0 := by positivity
  rw [error, log_stirlingSeq_formula, log_mul two_ne_zero pi_ne_zero, log_mul two_ne_zero h0, log_div h0 (exp_ne_zero 1),
    log_exp, log_sqrt pi_pos.le]
  ring

theorem error_anti (hn : 0 < n) (h : n ≤ m) : error m ≤ error n := by
  rw [error_eq hn, error_eq (hn.trans_le h), ← Nat.succ_pred_eq_of_pos hn, ← Nat.succ_pred_eq_of_pos (hn.trans_le h)]
  exact sub_le_sub_right (log_stirlingSeq'_antitone (Nat.pred_le_pred h)) _

theorem error_nonneg (hn : 0 < n) : 0 ≤ error n := by
  rw [error_eq hn, sub_nonneg]; exact log_le_log (sqrt_pos.2 pi_pos) (sqrt_pi_le_stirlingSeq hn.ne')

theorem error_le (hn : 0 < n) : error n ≤ 1 / (12 * n) := by
  have key (m : ℕ) (h : n ≤ m) : log (stirlingSeq n) - log (stirlingSeq m) ≤ 1 / (12 * n) - 1 / (12 * m) := by
    induction m, h using Nat.le_induction with
    | base => simp
    | succ m h ih =>
      have hm := hn.trans_le h
      have : (1 / (12 * m * (m + 1)) : ℝ) = 1 / (12 * m) - 1 / (12 * (m + 1)) := by field_simp; ring
      rw [Nat.cast_add_one]
      linarith [log_stirlingSeq_sdiff_le m]
  rw [error_eq hn]
  exact le_of_tendsto ((tendsto_stirlingSeq_sqrt_pi.log (by positivity)).const_sub _)
    (Filter.eventually_atTop.2 ⟨n, fun m h => (key m h).trans (sub_le_self _ (by positivity))⟩)

/-- A binomial coefficient in terms of the three errors. -/
theorem log_choose_eq (a b : ℕ) : log ((a + b).choose a) =
    (a + b + 1 / 2) * log (a + b) - (a + 1 / 2) * log a - (b + 1 / 2) * log b - log (2 * π) / 2 +
      (error (a + b) - error a - error b) := by
  rw [Nat.cast_add_choose, log_div (by positivity) (by positivity), log_mul (by positivity) (by positivity)]
  simp only [error, Nat.cast_add]; ring

/-! ## The formula -/

theorem factorial_eq (hn : 0 < n) : (n.factorial : ℝ) = √(2 * π * n) * (n / exp 1) ^ n * exp (error n) := by
  have hπ := pi_pos
  have h0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  refine log_injOn_pos (Set.mem_Ioi.2 (by positivity)) (Set.mem_Ioi.2 (by positivity)) ?_
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity), log_sqrt (by positivity),
    log_mul (by positivity) h0.ne', log_pow, log_div h0.ne' (by positivity), log_exp, log_exp, error]
  ring

/-- Stirling's upper bound, in Robbins's form. -/
theorem factorial_le_stirling (hn : 0 < n) : n.factorial ≤ √(2 * π * n) * (n / exp 1) ^ n * exp (1 / (12 * n)) := by
  rw [factorial_eq hn]; exact mul_le_mul_of_nonneg_left (exp_le_exp.2 (error_le hn)) (by positivity)

/-- `n! ≤ e √n (n/e)^n`, in logarithms. -/
theorem log_factorial_le (n : ℕ) : log n.factorial ≤ (n + 1 / 2) * log n - n + 1 := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  have := error_anti one_pos hn
  simp only [error, Nat.factorial_one, Nat.cast_one, log_one] at this
  linarith

private theorem log_choose_sub (ha : 0 < a) (hb : 0 < b) : log ((a + b).choose a) -
    ((a + b) * log (a + b) - a * log a - b * log b + log ((a + b) / (2 * π * a * b)) / 2) =
      error (a + b) - error a - error b := by
  have hπ := pi_pos
  rw [log_choose_eq, log_div (by positivity) (by positivity), log_mul (y := b) (by positivity) (by positivity),
    log_mul (y := a) (by positivity) (by positivity)]
  ring

/-- `C(n, k) ≤ e ^ (n H(k/n)) √(n / 2πk(n - k))`, in logarithms and with `k = a`, `n = a + b`. -/
theorem log_choose_le (ha : 0 < a) (hb : 0 < b) :
    log ((a + b).choose a) ≤ (a + b) * log (a + b) - a * log a - b * log b + log ((a + b) / (2 * π * a * b)) / 2 := by
  linarith [log_choose_sub ha hb, error_anti ha (Nat.le_add_right a b), error_nonneg hb]

/-- The matching lower bound. -/
theorem le_log_choose (ha : 0 < a) (hb : 0 < b) :
    (a + b) * log (a + b) - a * log a - b * log b + log ((a + b) / (2 * π * a * b)) / 2 - 1 / (12 * a) - 1 / (12 * b) ≤
      log ((a + b).choose a) := by
  linarith [log_choose_sub ha hb, error_nonneg (Nat.add_pos_left ha b), error_le ha, error_le hb]

end Stirling
