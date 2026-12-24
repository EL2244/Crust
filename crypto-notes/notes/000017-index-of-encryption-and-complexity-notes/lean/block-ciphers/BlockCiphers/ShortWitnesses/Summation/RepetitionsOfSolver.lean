import Mathlib
import Foundations.Extra

/-! These inequalities bound how often a solver of the hint problem is run and how large the runs are. Some number
of runs R = 2^b - 1, at most 64 N Z^2, makes the error N (1 - 1/Z^2)^R at most 1/32 (`exists_runs`). -/

open scoped Classical

noncomputable section

namespace Pke.Kdm

/-- A number of runs 2 ^ b - 1 that makes the error at most 1 / (32 N). -/
theorem exists_runs {N Z : ℕ} (hN : 1 ≤ N) (hZ : 1 ≤ Z) : ∃ b, 2 ^ b ≤ 64 * N * Z ^ 2 ∧ (b + 2) ^ 2 ≤ 200 * N * Z ∧
    (N : ℝ) * (1 - (1 / Z) ^ 2) ^ (2 ^ b - 1) ≤ 1 / 32 := by
  have pos : 0 < 32 * N * Z ^ 2 := by positivity
  let b := Nat.clog 2 (32 * N * Z ^ 2 + 1)
  have low : 32 * N * Z ^ 2 ≤ 2 ^ b - 1 := Nat.le_sub_one_of_lt (Nat.le_pow_clog one_lt_two _)
  have high : 2 ^ b ≤ 64 * N * Z ^ 2 := by
    have := Nat.pow_pred_clog_lt_self one_lt_two (Nat.succ_lt_succ pos)
    have e : b = b.pred + 1 := (Nat.succ_pred_eq_of_pos (Nat.clog_pos one_lt_two (Nat.succ_lt_succ pos))).symm
    rw [e, pow_succ]
    linarith [Nat.le_of_lt_succ this]
  refine ⟨b, high, (Nat.pow_le_pow_iff_left two_ne_zero).1 ?_, ?_⟩
  · have : b / 4 < 2 ^ (b / 4) := Nat.lt_two_pow_self
    calc ((b + 2) ^ 2) ^ 2 ≤ ((5 * 2 ^ (b / 4)) ^ 2) ^ 2 := by gcongr; omega
      _ = 625 * 2 ^ (b / 4 * 4) := by ring
      _ ≤ 625 * 2 ^ b := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos (Nat.div_mul_le_self b 4))
      _ ≤ 625 * (64 * (N * N) * Z ^ 2) := by
        refine Nat.mul_le_mul_left _ (high.trans ?_)
        gcongr
        exact Nat.le_mul_self N
      _ = _ := by ring
  · generalize 2 ^ b - 1 = R at low
    have one : (1 : ℝ) ≤ Z := by exact_mod_cast hZ
    have many : 32 * N ≤ R * (1 / Z : ℝ) ^ 2 := by
      rw [div_pow, one_pow, mul_one_div, le_div_iff₀ (by positivity)]
      exact_mod_cast low
    have y0 : 0 ≤ (1 / Z : ℝ) ^ 2 := by positivity
    have y1 : (1 / Z : ℝ) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one (by positivity)).2 one)
    generalize (1 / Z : ℝ) ^ 2 = y at *
    have up : 1 + R * y ≤ (1 + y) ^ R := one_add_mul_le_pow (by linarith) R
    have both : (1 - y) ^ R * (1 + y) ^ R ≤ 1 := by
      rw [← mul_pow]
      exact pow_le_one₀ (by nlinarith) (by nlinarith)
    nlinarith [pow_nonneg (sub_nonneg.2 y1) R]

/-- The slices of the pads are small compared with n. -/
theorem slices_small {N lam t n : ℕ} (hN : 1 ≤ N) (hl : 2 ≤ lam) (ht : 1 ≤ t) (hn : (N + lam + t) ^ 8 ≤ n) :
    64 * (N + lam + t) ^ 5 ≤ n ∧ N * n * t + n ≤ n ^ 2 ∧ N + lam + t ≤ n ∧ 2 ^ 16 ≤ n := by
  have ⟨W, hW⟩ : ∃ W, N + lam + t = W := ⟨_, rfl⟩
  rw [hW] at hn ⊢
  have W4 : 4 ≤ W := by omega
  have small : 64 * W ^ 5 ≤ n :=
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left W4 3)).trans ((pow_add W 3 5).ge.trans hn)
  have pw (i) (hi : i ≤ 5 := by decide) : W ^ i ≤ W ^ 5 := Nat.pow_le_pow_right (by omega) hi
  refine ⟨small, ?_, by linarith [pw 1], (Nat.pow_le_pow_left W4 8).trans hn⟩
  calc N * n * t + n = (N * t + 1) * n := by ring
    _ ≤ (W * W + 1) * n := by gcongr <;> omega
    _ ≤ n * n := by gcongr; linarith [pw 0, pw 2]
    _ = _ := (sq n).symm

/-- Size bounds for the runs. -/
theorem runs_small {N t n s Z b : ℕ} (hN : N + 1 ≤ s) (ht : t ≤ s) (hn : n ≤ s) (hZ : s ≤ Z) (big : 2 ^ 16 ≤ s)
    (runs : 2 ^ b ≤ 64 * N * Z ^ 2) (depth : (b + 2) ^ 2 ≤ 200 * N * Z) :
    2 ^ b * (Z + (b + 2) ^ 2) + 2 * N * (2 ^ b * n) * t ≤ Z ^ 3 * s ^ 5 ∧
      (N + 1) * (N * (Z ^ 3 * s ^ 5) + s) + 3 * s ≤ Z ^ 3 * s ^ 8 ∧ 2 ^ b * n + s ≤ Z ^ 2 * s ^ 8 ∧
      2 * N * N + 2 * N ≤ s ^ 8 := by
  have Ns : N ≤ s := by omega
  have s0 : 0 < s := by omega
  have Z0 : 0 < Z := by omega
  have ps (i j) (hij : i ≤ j := by decide) : s ^ i ≤ s ^ j := Nat.pow_le_pow_right s0 hij
  have unit (k i j) (hi : i ≤ j := by decide) : s ^ i ≤ Z ^ k * s ^ j :=
    (ps i j hi).trans (Nat.le_mul_of_pos_left _ (by positivity))
  have runs' : 2 ^ b ≤ 64 * s * Z ^ 2 := runs.trans (by gcongr)
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc _ ≤ 64 * s * Z ^ 2 * (s * Z + 200 * s * Z) + 2 * s * (64 * s * Z ^ 2 * s) * (s * Z) := by
          gcongr
          exacts [Nat.le_mul_of_pos_left _ s0, depth.trans (by gcongr), ht.trans (Nat.le_mul_of_pos_right _ Z0)]
      _ = Z ^ 3 * (12864 * s ^ 2 + 128 * s ^ 4) := by ring
      _ ≤ Z ^ 3 * (2 ^ 16 * s ^ 4) := Nat.mul_le_mul_left _ (by have := ps 2 4; omega)
      _ ≤ Z ^ 3 * (s * s ^ 4) := by gcongr
      _ = _ := by ring
  · calc _ ≤ s * (s * (Z ^ 3 * s ^ 5) + s) + 3 * s := by gcongr
      _ ≤ 5 * (Z ^ 3 * s ^ 7) := by linarith [unit 3 1 7, unit 3 2 7]
      _ ≤ s * (Z ^ 3 * s ^ 7) := by gcongr; omega
      _ = _ := by ring
  · calc _ ≤ 64 * s * Z ^ 2 * s + s := by gcongr
      _ ≤ 65 * (Z ^ 2 * s ^ 2) := by linarith [unit 2 1 2]
      _ ≤ s * (Z ^ 2 * s ^ 7) := by gcongr <;> omega
      _ = _ := by ring
  · calc _ ≤ 2 * s * s + 2 * s := by gcongr
      _ ≤ 4 * s ^ 7 := by linarith [ps 1 7, ps 2 7]
      _ ≤ s * s ^ 7 := by gcongr; omega
      _ = _ := by ring

end Pke.Kdm
