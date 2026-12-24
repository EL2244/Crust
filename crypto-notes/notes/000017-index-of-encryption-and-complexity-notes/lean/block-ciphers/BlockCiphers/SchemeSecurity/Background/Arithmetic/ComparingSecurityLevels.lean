import ThreeXors.Background.Arithmetic.SubexponentialSize
import Foundations.Math.Growth

/-! The security levels `2 ^ n ^ β` (`level`) are compared at different exponents. If `β` is positive and exceeds
`β'`, then for large `t` the size `2 ^ (log t) ^ β'` is at most the level with exponent `β` at the integer logarithm
of `t` (`eventually_two_pow_logb_le_level`). -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors

open Filter

variable {β β' : ℝ} {n : ℕ}

theorem level_pos (β : ℝ) (n : ℕ) : 0 < level β n := Nat.two_pow_pos _

theorem level_mono (pos : 0 < n) (le : β' ≤ β) : level β' n ≤ level β n :=
  Nat.pow_le_pow_right two_pos (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 pos) le))

theorem one_div_level_le (pos : 0 < n) (le : β' ≤ β) : (1 : ℝ) / level β n ≤ 1 / level β' n :=
  one_div_le_one_div_of_le (Nat.cast_pos.2 (level_pos ..)) (Nat.cast_le.2 (level_mono pos le))

/-- The level at a real exponent `β` is at most the level at an integer exponent `j ≥ β`. -/
theorem level_le_two_pow {j : ℕ} (le : β ≤ j) (pos : 0 < n) :
    level β n ≤ 2 ^ n ^ j ∧ (1 : ℝ) / 2 ^ n ^ j ≤ 1 / level β n := by
  have eq : level j n = 2 ^ n ^ j := by rw [level, Real.rpow_natCast, ← Nat.cast_pow, Nat.floor_natCast]
  exact ⟨eq ▸ level_mono pos le, by simpa only [eq, Nat.cast_pow, Nat.cast_two] using one_div_level_le pos le⟩

/-- For large `n`, a power of a lower level times a factor `2 ^ O(n)` is at most the level. -/
theorem eventually_pow_mul_le_level (one : 1 < β) (lt : β' < β) (k c : ℕ) :
    ∀ᶠ n in atTop, (level β' n + 1) ^ k * 2 ^ (c * n) ≤ level β n := by
  have up := upExp_floor_rpow (le_max_right β' 0)
  have low := lowExp_floor_rpow (zero_le_one.trans one.le)
  have gap : max β' 0 < β := max_lt lt (one_pos.trans one)
  have room : ∀ᶠ n : ℕ in atTop, (⌊(n : ℝ) ^ max β' 0⌋₊ + 1) * k + c * n ≤ ⌊(n : ℝ) ^ β⌋₊ := by growth
  filter_upwards [room, eventually_gt_atTop 0] with n room pos
  have double : level β' n + 1 ≤ 2 ^ (⌊(n : ℝ) ^ max β' 0⌋₊ + 1) :=
    (level_mono pos (le_max_left β' 0)).trans_lt (Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self _))
  calc _ ≤ (2 ^ (⌊(n : ℝ) ^ max β' 0⌋₊ + 1)) ^ k * 2 ^ (c * n) := by gcongr
    _ ≤ _ := by
      rw [← pow_mul, ← pow_add]
      exact Nat.pow_le_pow_right two_pos room

/-- For large `t`, the size `2 ^ (log t) ^ β'` that occurs in the final statements is at most a level with
larger exponent, taken at the integer logarithm of `t`. -/
theorem eventually_two_pow_logb_le_level (pos : 0 < β) (lt : β' < β) :
    ∀ᶠ t : ℕ in atTop, 2 ^ ⌈Real.logb 2 t ^ β'⌉₊ ≤ level β t.log2 := by
  have nonneg := le_max_right β' 0
  have up := (upExp_ceil_rpow nonneg).comp (UpExp.id.add_const zero_le_one 1) nonneg zero_le_one
  have room := up.eventually_le (lowExp_floor_rpow pos.le) (by simpa using ⟨lt, pos⟩)
  filter_upwards [tendsto_log2.eventually room, eventually_ge_atTop 2] with t room two
  refine Nat.pow_le_pow_right two_pos ((Nat.ceil_mono ?_).trans room)
  have one : 1 ≤ Real.logb 2 t :=
    (Real.le_logb_iff_rpow_le one_lt_two (by positivity)).2 (by exact_mod_cast two)
  have above : Real.logb 2 t ≤ (t.log2 + 1 : ℕ) :=
    (Real.logb_le_iff_le_rpow one_lt_two (by positivity)).2 (by exact_mod_cast Nat.lt_log2_self.le)
  exact (Real.rpow_le_rpow_of_exponent_le one (le_max_left ..)).trans (by gcongr)

end Pke.IndependentFactors
