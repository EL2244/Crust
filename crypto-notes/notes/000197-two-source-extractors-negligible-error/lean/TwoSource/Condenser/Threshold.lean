import TwoSource.Basic
import Shared.LinearAlgebra.Logb

/-!
# Where the threshold comes from (Section 4)

A tree has `h = log n / log s` levels, and at each layer the names grow by a factor `g = O(log n)`. The total growth is
`2 ^ O(log n · log log n / log s)`. It is below `s` as soon as `log s` is a large multiple of `√(log n · log log n)`.
-/

noncomputable section

namespace TwoSource

open Real

theorem growth_le_of_threshold {c g s n : ℕ} (four : 4 ≤ s) (below : s ≤ n)
    (hg : g ≤ c * (Nat.clog 2 s * Nat.clog s n)) (above : threshold (24 * c + 6 : ℕ) n ≤ s) :
    g ^ (2 * Nat.clog s n + 1) ≤ s := by
  rcases g.eq_zero_or_pos with rfl | g_pos
  · simp
  have s_ge : (4 : ℝ) ≤ s := by exact_mod_cast four
  have g_ge : (1 : ℝ) ≤ g := by exact_mod_cast g_pos
  have c_ge : (0 : ℝ) ≤ c := c.cast_nonneg
  have a_ge : 2 ≤ logb 2 s := by
    simpa using (le_logb_iff_pow_le (k := 2) one_lt_two (by linarith : (0 : ℝ) < s)).2 (by linarith)
  have a_le : logb 2 s ≤ logb 2 n := logb_natCast_le_logb_natCast one_le_two below
  have ratio : logb 2 s * logb s n = logb 2 n := mul_logb (by linarith) (by linarith) (by linarith)
  have h_le := clog_lt_logb_add_one n s
  have bits := clog_two_lt_logb_add_one s
  have above := (le_logb_iff_rpow_le one_lt_two (by linarith : (0 : ℝ) < s)).2 above
  have hg : (g : ℝ) ≤ c * (Nat.clog 2 s * Nat.clog s n) := by exact_mod_cast hg
  suffices ((2 * Nat.clog s n + 1 : ℕ) : ℝ) * logb 2 g ≤ logb 2 s by
    rw [← logb_pow, logb_le_logb one_lt_two (by positivity) (by linarith)] at this
    exact_mod_cast this
  push_cast at above ⊢
  have h_ge : (0 : ℝ) ≤ Nat.clog s n := Nat.cast_nonneg _
  generalize (Nat.clog s n : ℝ) = h, logb 2 s = a, logb 2 n = ℓ at *
  have levels : h * a ≤ 2 * ℓ := by nlinarith
  have loglog : 1 ≤ logb 2 ℓ := one_le_logb one_lt_two (by linarith)
  -- One layer costs `O(log log n)` bits.
  have layer : logb 2 g ≤ (4 * c + 1) * logb 2 ℓ := by
    have : (g : ℝ) ≤ 4 * c * ℓ :=
      (hg.trans (mul_le_mul_of_nonneg_left (by nlinarith : _ ≤ 4 * ℓ) c_ge)).trans_eq (by ring)
    have ne : 4 * (c : ℝ) ≠ 0 := fun zero => by rw [zero] at this; linarith
    have le := logb_two_le_logb_two (by linarith) this
    rw [logb_mul ne (by linarith)] at le
    nlinarith [logb_two_le_self (by positivity : (0 : ℝ) ≤ 4 * c)]
  have nonneg : 0 ≤ ℓ * logb 2 ℓ := mul_nonneg (by linarith) (by linarith)
  refine le_of_mul_le_mul_right ?_ (by linarith : 0 < a)
  calc (2 * h + 1) * logb 2 g * a = (2 * h + 1) * a * logb 2 g := by ring
    _ ≤ 6 * ℓ * ((4 * c + 1) * logb 2 ℓ) :=
        mul_le_mul (by linarith) layer (logb_nonneg one_lt_two g_ge) (by linarith)
    _ = (24 * c + 6) * (ℓ * logb 2 ℓ) := by ring
    _ ≤ (24 * c + 6) ^ 2 * (ℓ * logb 2 ℓ) := mul_le_mul_of_nonneg_right (by nlinarith) nonneg
    _ = ((24 * c + 6) * √(ℓ * logb 2 ℓ)) ^ 2 := by rw [mul_pow, sq_sqrt nonneg]
    _ ≤ a ^ 2 := pow_le_pow_left₀ (by positivity) above 2
    _ = a * a := sq a

end TwoSource
