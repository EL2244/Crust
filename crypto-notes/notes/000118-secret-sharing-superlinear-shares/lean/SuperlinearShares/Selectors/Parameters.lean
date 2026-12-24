import Shared.LinearAlgebra.GrowthTactic
import SuperlinearShares.Dependence.RandomTable

/-!
# Where the logarithms come from

There must be more sets in the design than corrections to the model. The corrections number about `log N`, and the
sets are exponentially many in the number of blocks. So `Θ(log log m)` blocks are enough. These are (10.2) and (10.9).
-/

namespace SuperlinearShares

open Filter Real

/-- `⌈log log m⌉`. -/
def loglog (m : ℕ) : ℕ := Nat.clog 2 (Nat.clog 2 m)

/-- The design has at least `(log m)²` sets. -/
theorem sq_log_le_sets (m : ℕ) : log m ^ 2 ≤ 4 ^ loglog m := by
  have : (Nat.clog 2 m : ℝ) ≤ 2 ^ loglog m := by exact_mod_cast Nat.le_pow_clog one_lt_two _
  have log_le : log m ≤ Nat.clog 2 m := by
    rcases m.eq_zero_or_pos with rfl | pos
    · simp
    · exact (log_le_logb_two (Nat.one_le_cast.2 pos)).trans (logb_le_clog_two m)
  calc _ ≤ ((2 : ℝ) ^ loglog m) ^ 2 := pow_le_pow_left₀ (log_natCast_nonneg m) (log_le.trans this) 2
    _ = _ := by rw [← pow_mul, pow_mul']; norm_num

/-- It has fewer sets than any root of `m`. -/
theorem eventually_few_sets {C : ℝ} (hC : 0 ≤ C) (k : ℕ) : ∀ᶠ m : ℕ in atTop, (C * 4 ^ loglog m) ^ k ≤ m := by
  filter_upwards [show ∀ᶠ m : ℕ in atTop, (4 * C) ^ k * (Nat.clog 2 m : ℝ) ^ (2 * k) ≤ m by growth,
    show ∀ᶠ m : ℕ in atTop, 1 < Nat.clog 2 m by growth] with m small large
  have : (2 : ℝ) ^ loglog m ≤ 2 * Nat.clog 2 m := by exact_mod_cast (Nat.pow_clog_lt_mul one_lt_two (by omega)).le
  calc _ = (C * ((2 : ℝ) ^ loglog m) ^ 2) ^ k := by rw [← pow_mul, pow_mul']; norm_num
    _ ≤ (C * (2 * Nat.clog 2 m) ^ 2) ^ k := by gcongr
    _ = (4 * C) ^ k * (Nat.clog 2 m : ℝ) ^ (2 * k) := by rw [pow_mul, ← mul_pow]; congr 1; ring
    _ ≤ m := small

/-- For large `m`, any block size `u` with `N ≥ m^{1/4}` has the right proportions. -/
theorem eventually_proportions {η : ℝ} (pos : 0 < η) (le_one : η ≤ 1) :
    ∀ᶠ m : ℕ in atTop, ∀ u : ℕ, 0 < u → u ≤ m → m ≤ (u ^ (12 * loglog m)) ^ 4 →
      Proportions η (4 ^ loglog m) (u ^ (12 * loglog m)) := by
  have sq_pos : 0 < 64 * η ^ 2 := by positivity
  filter_upwards [show ∀ᶠ m : ℕ in atTop, 256 ≤ η * log m by growth,
    show ∀ᶠ m : ℕ in atTop, 12 * loglog m ≤ 64 * η ^ 2 * log m by growth,
    eventually_few_sets (C := 32 / η ^ 6) (by positivity) 32, eventually_gt_atTop 0]
    with m large few_blocks few_sets hm u hu small entries
  have entries' : (m : ℝ) ≤ ((u : ℝ) ^ (12 * loglog m)) ^ 4 := by exact_mod_cast entries
  refine ⟨pos, le_one, ?_, ?_, ?_⟩
  · have := log_le_log (Nat.cast_pos.2 hm) entries'
    rw [log_pow, Nat.cast_ofNat] at this
    linarith [mul_le_mul_of_nonneg_left this pos.le]
  · calc _ = 12 * loglog m * log u := by rw [log_pow]; push_cast; rfl
      _ ≤ 64 * η ^ 2 * log m * log m := mul_le_mul few_blocks (log_le_log (Nat.cast_pos.2 hu) (Nat.cast_le.2 small))
          (log_natCast_nonneg u) (mul_nonneg sq_pos.le (log_natCast_nonneg m))
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left (sq_log_le_sets m) sq_pos.le]
  · refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity) (le_trans ?_ (few_sets.trans entries'))
    rw [← pow_mul, div_mul_eq_mul_div]

end SuperlinearShares
