import Mathlib
import Shared.LinearAlgebra.Logb

/-!
# The arithmetic in the proof of Theorem 1.2

We write `t = (n/S) ^ (1/200)`, which is at least 32, so that all powers are whole. Then `p = 1/(4t)`, there are about
`t¹⁰⁰` segments, and each list has about `t¹⁰⁰ S` flips. Both terms of Proposition 3.3 are then of order `exp (-t⁹⁵)` at most.
-/

namespace BranchingTimeSpace

open Real

variable {t : ℝ}

theorem exists_root {ρ : ℝ} (large : 2 ^ 1000 ≤ ρ) : ∃ t : ℝ, 32 ≤ t ∧ ρ = t ^ 200 := by
  have nonneg : 0 ≤ ρ := (pow_nonneg zero_le_two _).trans large
  have root := (rpow_inv_natCast_pow nonneg (n := 200) (by norm_num)).symm
  refine ⟨_, le_of_pow_le_pow_left₀ (n := 200) (by norm_num) (rpow_nonneg nonneg _) ?_, root⟩
  rwa [← root, show (32 : ℝ) = 2 ^ 5 by norm_num, ← pow_mul]

/-- The number of segments is `r = ⌈√(n/S)⌉`, and the number of flips in a list is `m = ⌈rS⌉`. -/
theorem exists_segments_flips (ht : 32 ≤ t) {N S : ℝ} (hS : 1 ≤ S) (N_pos : 0 < N) (ratio : 5 * N / S = t ^ 200) :
    ∃ r m : ℕ, 1 ≤ r ∧ 1 ≤ m ∧ t ^ 100 ≤ r ∧ r ≤ N ∧ t ^ 100 ≤ m ∧ r * S ≤ m ∧ m / N ≤ 20 / t ^ 100 := by
  have large : 32 ≤ t ^ 100 := ht.trans (le_self_pow₀ (by linarith) (by norm_num))
  rw [div_eq_iff (by positivity), pow_add t 100 100] at ratio
  generalize t ^ 100 = a at *
  have round (y : ℝ) (h : 1 ≤ y) : ∃ n : ℕ, 1 ≤ n ∧ y ≤ n ∧ n ≤ 2 * y :=
    ⟨⌈y⌉₊, Nat.ceil_pos.2 (by linarith), Nat.le_ceil y, Nat.ceil_le_two_mul (by linarith)⟩
  obtain ⟨r, one_le_r, r_ge, r_le⟩ := round a (by linarith)
  have : (r : ℝ) ≤ r * S := le_mul_of_one_le_right r.cast_nonneg hS
  obtain ⟨m, one_le_m, m_ge, m_le⟩ := round (r * S) (by linarith)
  have few : m ≤ 4 * a * S := by linarith [mul_le_mul_of_nonneg_right r_le (zero_le_one.trans hS)]
  have sparse : m * a ≤ 20 * N := by linarith [mul_le_mul_of_nonneg_right few (show 0 ≤ a by linarith)]
  exact ⟨r, m, one_le_r, one_le_m, r_ge, by linarith [mul_le_mul_of_nonneg_left large m.cast_nonneg], by linarith, m_ge,
    (div_le_div_iff₀ N_pos (by linarith)).2 sparse⟩

/-- The bound on the number of reads per bit is `k = log(n/S) / 1000 + 1/5`. -/
theorem exists_reads (ht : 32 ≤ t) :
    ∃ k : ℝ, k = logb 2 (t ^ 200) / 1000 + 1 / 5 ∧ 0 < 5 * k ∧ 5 * k ≤ 2 * t ∧ 2 ^ (-(5 * k) - 1) = (4 * t)⁻¹ := by
  have t_pos : 0 < t := by linarith
  refine ⟨(logb 2 t + 1) / 5, by rw [logb_pow]; push_cast; ring, by linarith [logb_nonneg one_lt_two (show 1 ≤ t by linarith)],
    by linarith [logb_two_le_self t_pos.le], ?_⟩
  rw [show -(5 * ((logb 2 t + 1) / 5)) - 1 = -((2 : ℕ) + logb 2 t) by push_cast; ring, rpow_neg zero_le_two, rpow_add two_pos,
    two_rpow_logb t_pos, rpow_natCast]
  norm_num

/-- The inputs that are set aside. Here `κ` is `5k`. -/
theorem first_term_le (ht : 32 ≤ t) {r κ : ℝ} (hr : t ^ 100 ≤ r) (pos : 0 < κ) (hκ : κ ≤ 2 * t) :
    exp (-(2 * r * (4 * t)⁻¹ ^ 2 / κ ^ 2)) ≤ exp (-t ^ 95) := by
  have t_pos : 0 < t := by linarith
  have r_pos : 0 < r := (pow_pos t_pos _).trans_le hr
  rw [exp_le_exp, neg_le_neg_iff]
  calc t ^ 95 ≤ t ^ 95 * (t / 32) := le_mul_of_one_le_right (by positivity) (by linarith)
    _ = 2 * t ^ 100 * (4 * t)⁻¹ ^ 2 / (2 * t) ^ 2 := by field_simp; norm_num
    _ ≤ _ := by gcongr

/-- Traces, times luck, times the discrepancy of four checks. Here `bits` is `rS` and `δ` is `Δ`. -/
theorem second_term_le (ht : 32 ≤ t) {m : ℕ} {bits δ : ℝ} (hm : t ^ 100 ≤ m) (few : bits ≤ m) (nonneg : 0 ≤ δ)
    (hδ : δ ≤ 4 * (20 / t ^ 100) ^ m) : 2 ^ bits / (4 * t)⁻¹ ^ (4 * m) * δ ^ (1 / 16 : ℝ) ≤ 2 * exp (-t ^ 95) := by
  have t_pos : 0 < t := by linarith
  -- What a flip gains outweighs what it costs.
  have gain : 20 / t ^ 100 ≤ (4 * (4 * t) ^ 4)⁻¹ ^ 16 :=
    calc 20 / t ^ 100 = 20 / t ^ 36 / t ^ 64 := by rw [div_div, ← pow_add]
      _ ≤ 20 / 32 ^ 36 / t ^ 64 := by gcongr
      _ ≤ 1 / 2 ^ 160 / t ^ 64 := div_le_div_of_nonneg_right (by norm_num) (by positivity)
      _ = _ := by ring
  have root : δ ^ (1 / 16 : ℝ) ≤ 2 * (4 * (4 * t) ^ 4)⁻¹ ^ m := by
    rw [one_div, rpow_inv_le_iff_of_pos nonneg (by positivity) (by norm_num), rpow_ofNat, mul_pow 2, pow_right_comm]
    exact hδ.trans (mul_le_mul (by norm_num) (pow_le_pow_left₀ (by positivity) gain m) (by positivity) (by norm_num))
  have many : t ^ 95 * 2 ≤ t ^ 95 * t ^ 5 :=
    mul_le_mul_of_nonneg_left (le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) ht 5)) (by positivity)
  calc 2 ^ bits / (4 * t)⁻¹ ^ (4 * m) * δ ^ (1 / 16 : ℝ)
      ≤ 2 ^ m / (4 * t)⁻¹ ^ (4 * m) * (2 * (4 * (4 * t) ^ 4)⁻¹ ^ m) := by
        have : (2 : ℝ) ^ bits ≤ 2 ^ m := (rpow_le_rpow_of_exponent_le one_le_two few).trans_eq (rpow_natCast ..)
        gcongr
    _ = 2 * (2 / (4 * t)⁻¹ ^ 4 * (4 * (4 * t) ^ 4)⁻¹) ^ m := by rw [mul_pow _ _ m, div_pow, pow_mul, mul_left_comm]
    _ = 2 * (1 / 2) ^ m := by congr 2; field_simp; norm_num
    _ ≤ 2 * exp (-(1 / 2)) ^ m := by gcongr; linarith [add_one_le_exp (-(1 / 2))]
    _ ≤ 2 * exp (-t ^ 95) := by rw [← exp_nat_mul]; gcongr; linarith

/-- The slack in the exponent absorbs the constants. -/
theorem three_mul_exp_le (ht : 32 ≤ t) : 3 * exp (-t ^ 95) ≤ exp (-(t ^ 200) ^ (1 / 3 : ℝ)) := by
  have one : 1 ≤ t := by linarith
  have root : (t ^ 200) ^ (1 / 3 : ℝ) ≤ t ^ 94 := by
    rw [← rpow_natCast, ← rpow_natCast, ← rpow_mul (by linarith)]
    exact rpow_le_rpow_of_exponent_le one (by norm_num)
  have large : 1 ≤ t ^ 94 := one_le_pow₀ one
  have slack : t ^ 94 * 32 ≤ t ^ 95 := mul_le_mul_of_nonneg_left ht (by linarith)
  calc 3 * exp (-t ^ 95) ≤ exp 2 * exp (-t ^ 95) := by gcongr; linarith [add_one_le_exp 2]
    _ ≤ _ := by rw [← exp_add, exp_le_exp]; linarith

end BranchingTimeSpace
