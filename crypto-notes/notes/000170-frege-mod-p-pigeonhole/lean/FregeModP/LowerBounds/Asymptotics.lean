import FregeModP.Statements
import Shared.LinearAlgebra.GrowthTactic
/-!
# The exponent

The gap of a typical good matching holds a design on about n^(1/6) vertices. Each doubling of the degree of a design
takes p + 2 times as many vertices. So the degree 2^s is of order n^ε. This file is arithmetic alone.
-/
noncomputable section
namespace FregeModP
open Filter Real
variable {p K : ℕ}

theorem logb_add_two_pos (p : ℕ) : 0 < logb 2 (p + 2) := logb_pos one_lt_two (by linarith [p.cast_nonneg (α := ℝ)])

theorem ε_pos (p : ℕ) : 0 < ε p := by
  have := logb_add_two_pos p
  unfold ε
  positivity

/-- The defining property of ε. -/
theorem rpow_ε (p s : ℕ) : (((p + 2 : ℝ) ^ s) ^ 6) ^ ε p = 2 ^ s := by
  have := logb_add_two_pos p
  nth_rw 1 [← rpow_logb two_pos (by norm_num) (show (0 : ℝ) < p + 2 by positivity)]
  simp only [← rpow_natCast, ← rpow_mul zero_le_two, ε]
  congr 1
  push_cast
  field_simp

/-- For large `n`, the supremum that defines s_K(n) is a maximum. -/
theorem isGreatest_doublings (p : ℕ) (hK : 1 ≤ K) :
    ∀ᶠ n in atTop, 1 ≤ doublings p K n ∧ IsGreatest {s | (7 * K * (p + 2) ^ s) ^ 6 ≤ n} (doublings p K n) := by
  filter_upwards [eventually_ge_atTop ((7 * K * (p + 2) ^ 1) ^ 6)] with n large
  have bounded : BddAbove {s | (7 * K * (p + 2) ^ s) ^ 6 ≤ n} := ⟨n, fun s hs => calc
    s ≤ (p + 2) ^ s := (Nat.lt_pow_self (by omega)).le
    _ ≤ 7 * K * (p + 2) ^ s := Nat.le_mul_of_pos_left _ (by omega)
    _ ≤ n := (Nat.le_self_pow (by omega) _).trans hs⟩
  exact ⟨le_csSup bounded large, Nat.sSup_mem ⟨1, large⟩ bounded, fun s => le_csSup bounded⟩

/-- The degree 2^s is at least of order n^ε. -/
theorem rpow_le_two_pow_doublings (p : ℕ) (hK : 1 ≤ K) :
    ∃ κ ≥ (1 : ℝ), ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ ε p < κ * 2 ^ doublings p K n := by
  refine ⟨(((7 * K * (p + 2)) ^ 6 : ℕ) : ℝ) ^ ε p,
    one_le_rpow (Nat.one_le_cast.2 (Nat.pow_pos (Nat.mul_pos (by omega) (by omega)))) (ε_pos p).le, ?_⟩
  filter_upwards [isGreatest_doublings p hK] with n ⟨_, greatest⟩
  generalize doublings p K n = s at greatest ⊢
  have next : n < (7 * K * (p + 2)) ^ 6 * ((p + 2) ^ s) ^ 6 := not_le.1 fun h =>
    Nat.not_succ_le_self s (greatest.2 (le_trans (le_of_eq (by rw [Nat.succ_eq_add_one]; ring)) h))
  rw [← rpow_ε p s, ← mul_rpow (by positivity) (by positivity)]
  exact rpow_lt_rpow n.cast_nonneg (by exact_mod_cast next) (ε_pos p)

/-- A polylogarithm raised to the depth γ log n / log log n is smaller than any power of `n` above γ. -/
theorem log_pow_depth_le {γ e : ℝ} (he : 0 < e) (hγ : γ < e) {κ a : ℝ} (hκ : 0 ≤ κ) (ha : 0 ≤ a) :
    ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, d ≤ γ * logb 2 n / logb 2 (logb 2 n) → κ * (a * logb 2 n) ^ (d + 1) ≤ (n : ℝ) ^ e := by
  obtain ⟨β, hβ, small⟩ : ∃ β > 1, β * γ < e := by
    obtain ⟨δ, hδ, hδe⟩ := exists_between (max_lt hγ he)
    obtain ⟨hγδ, pos⟩ := max_lt_iff.1 hδ
    exact ⟨e / δ, (one_lt_div pos).2 hδe, by rw [div_mul_eq_mul_div, div_lt_iff₀ pos]; gcongr⟩
  generalize hδ : β * γ = δ at small
  have large : ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) ∧ 1 < logb 2 n ∧ a * logb 2 n ≤ logb 2 n ^ β ∧
      κ * ((n : ℝ) ^ δ * (a * logb 2 n)) ≤ (n : ℝ) ^ e := by growth
  filter_upwards [large] with n ⟨hn, hlog, polylog, bound⟩ d hd
  rw [le_div_iff₀ (logb_pos one_lt_two hlog)] at hd
  refine le_trans ?_ bound
  rw [pow_succ]
  gcongr
  calc (a * logb 2 n) ^ d ≤ (logb 2 n ^ β) ^ d := by gcongr
    _ = ((2 ^ logb 2 (logb 2 n)) ^ β) ^ (d : ℝ) := by rw [rpow_logb two_pos (by norm_num) (by linarith), rpow_natCast]
    _ ≤ (2 ^ logb 2 n) ^ δ := by
      simp only [← rpow_mul zero_le_two, ← hδ]
      exact rpow_le_rpow_of_exponent_le one_le_two (by nlinarith only [hd, hβ])
    _ = (n : ℝ) ^ δ := by rw [rpow_logb two_pos (by norm_num) hn]

/-- Changing `x` by a constant factor changes only the constant in 2^Ω(x^e). -/
theorem two_rpow_le_of_le_mul {c γ e r x y : ℝ} (hγ : 0 ≤ γ) (he : 0 ≤ e) (hr : 0 < r) (hc : c ≤ γ / r ^ e)
    (hx : 0 ≤ x) (h : x ≤ r * y) : (2 : ℝ) ^ (c * x ^ e) ≤ 2 ^ (γ * y ^ e) := by
  refine rpow_le_rpow_of_exponent_le one_le_two ((mul_le_mul_of_nonneg_right hc (by positivity)).trans ?_)
  rw [div_mul_eq_mul_div, mul_div_assoc, ← div_rpow hx hr.le]
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity) ((div_le_iff₀' hr).2 h) he) hγ

end FregeModP
