import QuantumMerkle.Definitions.Construction
import Shared.LinearAlgebra.Logb
import Shared.LinearAlgebra.Numerical

/-! # The sizes of the parameters

The inequalities (3.2) and their relatives. They all come from one description of the depth: it is the least `d` with
`ℓ / 2 ≤ (3 / 2) ^ d`. -/

namespace QuantumMerkle
variable {ℓ d : ℕ}

theorem depth_le_iff_real : depth ℓ ≤ d ↔ (ℓ / 2 : ℝ) ≤ (3 / 2) ^ d := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | pos
  · have : (0 : ℝ) ≤ (3 / 2) ^ d := by positivity
    simpa [depth] using this
  rw [depth, Nat.ceil_le, Real.logb_le_iff_le_rpow (by norm_num) (by positivity), Real.rpow_natCast]

theorem depth_le_iff : depth ℓ ≤ d ↔ ℓ * 2 ^ d ≤ 2 * 3 ^ d := by
  rw [depth_le_iff_real, div_pow, div_le_div_iff₀ (by norm_num) (by positivity), mul_comm _ (2 : ℝ)]
  norm_cast

theorem half_le_pow_depth (ℓ : ℕ) : (ℓ / 2 : ℝ) ≤ (3 / 2) ^ depth ℓ := depth_le_iff_real.1 le_rfl

theorem five_le_depth (large : 12 ≤ ℓ) : 5 ≤ depth ℓ := by
  have := depth_le_iff (ℓ := ℓ) (d := 4)
  omega

theorem two_mul_depth_le (large : 12 ≤ ℓ) : 2 * depth ℓ ≤ ℓ := by
  have grows (j : ℕ) (le : 6 ≤ j) : (2 * j + 1) * 2 ^ j ≤ 2 * 3 ^ j := by
    induction j, le using Nat.le_induction with
    | base => norm_num
    | succ j le ih =>
      calc (2 * (j + 1) + 1) * 2 ^ (j + 1) = (4 * j + 6) * 2 ^ j := by ring
        _ ≤ (3 * (2 * j + 1)) * 2 ^ j := Nat.mul_le_mul_right _ (by omega)
        _ ≤ 2 * 3 ^ (j + 1) := by rw [mul_assoc]; omega
  have : depth ℓ ≤ ℓ / 2 := depth_le_iff.2 ((Nat.mul_le_mul_right _ (by omega)).trans (grows _ (by omega)))
  omega

theorem le_leaves (large : 12 ≤ ℓ) : 32 ≤ leaves ℓ := Nat.pow_le_pow_right two_pos (five_le_depth large)

theorem leaves_sq_le (large : 12 ≤ ℓ) : leaves ℓ ^ 2 ≤ 2 ^ ℓ := by
  rw [leaves, ← pow_mul']
  exact Nat.pow_le_pow_right two_pos (two_mul_depth_le large)

/-- Increasing `ℓ` by one at most doubles the number of leaves. -/
theorem leaves_succ_le (large : 12 ≤ ℓ) : leaves (ℓ + 1) ≤ 2 * leaves ℓ := by
  have : depth (ℓ + 1) ≤ depth ℓ + 1 := by
    have := half_le_pow_depth ℓ
    have : (12 : ℝ) ≤ ℓ := by exact_mod_cast large
    rw [depth_le_iff_real, pow_succ]
    push_cast
    linarith
  exact (Nat.pow_le_pow_right two_pos this).trans_eq (pow_succ' ..)

/-- The tree has few leaves, because `(3 / 2) ^ d ≤ ℓ` and `2 ≤ (3 / 2) ^ 1.71`. -/
theorem leaves_le_rpow (large : 12 ≤ ℓ) : (leaves ℓ : ℝ) ≤ (ℓ : ℝ) ^ (1.71 : ℝ) := by
  have least : (3 / 2 : ℝ) ^ depth ℓ ≤ ℓ := by
    obtain ⟨e, eq⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.ne_zero_of_lt (five_le_depth large))
    have := not_le.1 (mt (depth_le_iff_real (ℓ := ℓ) (d := e)).2 (by omega))
    rw [eq, pow_succ]
    linarith [ℓ.cast_nonneg (α := ℝ)]
  calc (leaves ℓ : ℝ) = 2 ^ depth ℓ := by norm_cast
    _ ≤ ((3 / 2 : ℝ) ^ (1.71 : ℝ)) ^ depth ℓ := by gcongr; numerical
    _ = ((3 / 2 : ℝ) ^ depth ℓ) ^ (1.71 : ℝ) := Real.rpow_pow_comm (by norm_num) ..
    _ ≤ _ := by gcongr

theorem leaves_pow_four_le (large : 12 ≤ ℓ) : leaves ℓ ^ 4 ≤ ℓ ^ 7 := by
  have one : (1 : ℝ) ≤ ℓ := Nat.one_le_cast.2 (by omega)
  suffices (leaves ℓ : ℝ) ^ 4 ≤ (ℓ : ℝ) ^ 7 from mod_cast this
  calc (leaves ℓ : ℝ) ^ 4 ≤ ((ℓ : ℝ) ^ (1.71 : ℝ)) ^ 4 := by gcongr; exact leaves_le_rpow large
    _ ≤ (ℓ : ℝ) ^ 7 := by
      rw [← Real.rpow_mul_natCast ℓ.cast_nonneg, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le one (by norm_num)

theorem two_mul_leaves_le (large : 12 ≤ ℓ) : 2 * leaves ℓ ≤ ℓ ^ 2 := by
  have : (12 : ℝ) ≤ ℓ := by exact_mod_cast large
  suffices 2 * (leaves ℓ : ℝ) ≤ (ℓ : ℝ) ^ 2 from mod_cast this
  calc 2 * (leaves ℓ : ℝ) ≤ (12 : ℝ) ^ (0.29 : ℝ) * leaves ℓ := by gcongr; numerical
    _ ≤ (ℓ : ℝ) ^ (0.29 : ℝ) * (ℓ : ℝ) ^ (1.71 : ℝ) := by gcongr; exact leaves_le_rpow large
    _ = (ℓ : ℝ) ^ 2 := by rw [← Real.rpow_add (by linarith)]; norm_num

theorem entryBits_le (large : 12 ≤ ℓ) : entryBits ℓ ≤ ℓ ^ 3 := by
  have := two_mul_leaves_le large
  have : depth ℓ < leaves ℓ := Nat.lt_two_pow_self
  rw [pow_succ]
  exact Nat.mul_le_mul_right ℓ (by omega)

theorem le_entryBits (large : 12 ≤ ℓ) : leaves ℓ * ℓ ≤ entryBits ℓ := by
  have := five_le_depth large
  exact Nat.mul_le_mul_right ℓ (by omega)

theorem card_entry (ℓ : ℕ) : Fintype.card (Entry ℓ) = 2 ^ entryBits ℓ := by simp

/-- There are far more entries than any power of `m` that occurs in the proof. -/
theorem pow_le_card_entry (large : 12 ≤ ℓ) {e : ℕ} (le : e ≤ 32) : (2 ^ ℓ) ^ e ≤ Fintype.card (Entry ℓ) := by
  rw [card_entry, ← pow_mul']
  exact Nat.pow_le_pow_right two_pos ((Nat.mul_le_mul_right ℓ (le.trans (le_leaves large))).trans (le_entryBits large))

end QuantumMerkle
