import PlantedXor.Definitions

/-! # How the number of strings grows -/

noncomputable section
namespace PlantedXor.Variants
open Filter

variable {δ α : ℝ} {w : ℕ}

theorem two_mul_le_tableSize (pos : 0 < δ) (lt : δ < 1) (long : 0 < w) : 2 * 2 ^ w ≤ tableSize δ w := by
  have more : w < ⌈w / δ⌉₊ := Nat.lt_ceil.2 ((lt_div_iff₀ pos).2 (mul_lt_of_lt_one_right (by positivity) lt))
  rw [← pow_succ']
  exact Nat.pow_le_pow_right two_pos more

theorem tendsto_tableSize (pos : 0 < δ) : Tendsto (tableSize δ) atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp
    (tendsto_nat_ceil_atTop.comp (tendsto_natCast_atTop_atTop.atTop_div_const pos))

theorem two_pow_le_rpow (pos : 0 < δ) (w : ℕ) : ((2 ^ w : ℕ) : ℝ) ≤ (tableSize δ w : ℝ) ^ δ := by
  push_cast [tableSize]
  rw [← Real.rpow_natCast_mul zero_le_two, ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le one_le_two ((div_le_iff₀ pos).1 (Nat.le_ceil _))

theorem le_of_le_rpow {t M : ℕ} (small : α ≤ 1) (pos : 1 ≤ M) (few : t ≤ (M : ℝ) ^ α) : t ≤ M :=
  mod_cast few.trans (Real.rpow_le_self_of_one_le (mod_cast pos) small)

theorem floor_rpow_le {δ' : ℝ} {M : ℕ} (le : δ ≤ δ') (pos : 1 ≤ M) : ⌊(M : ℝ) ^ δ⌋₊ ≤ ⌊2 * (M : ℝ) ^ δ'⌋₊ :=
  Nat.floor_mono ((Real.rpow_le_rpow_of_exponent_le (mod_cast pos) le).trans
    (le_mul_of_one_le_left (by positivity) one_le_two))

end PlantedXor.Variants
