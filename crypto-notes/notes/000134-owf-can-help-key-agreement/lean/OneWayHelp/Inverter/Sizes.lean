import OneWayHelp.World.Implementation

/-! # The sizes of the sets, as powers of two -/

noncomputable section
namespace OneWayHelp
open Cryptography

/-- The parameter as a real number. -/
def Param.real (κ : Param) : ℝ := κ.val

variable (κ : Param)

theorem Param.real_large : 1024 ≤ κ.real := by unfold real; exact_mod_cast κ.large

theorem Param.real_pos : 0 < κ.real := by linarith [κ.real_large]

/-- A higher power of the parameter is at least 1024 times a lower one. -/
theorem Param.real_pow_lt (i j : ℕ) (h : i < j := by omega) : 1024 * κ.real ^ i ≤ κ.real ^ j := by
  unfold real
  exact_mod_cast (κ.pow_succ_ge i).trans (Nat.pow_le_pow_right (NeZero.pos _) h)

theorem size_str (n : ℕ) : (Fintype.card (Str n) : ℝ) = 2 ^ (n : ℝ) := by
  rw [card_str, Real.rpow_natCast]; push_cast; rfl

theorem size_str_pow (i : ℕ) : (Fintype.card (Str (κ.val ^ i)) : ℝ) = 2 ^ κ.real ^ i := by
  rw [size_str, Nat.cast_pow, Param.real]

theorem size_addressA : (Fintype.card (AddressA κ) : ℝ) = 2 ^ (κ.real ^ 10 - κ.real) := by
  rw [size_str, Nat.cast_sub (Nat.le_self_pow (by omega) _), Nat.cast_pow, Param.real]

theorem size_addressB : (Fintype.card (AddressB κ) : ℝ) = 2 ^ (κ.real ^ 5 - κ.real) := by
  rw [card_addressB, ← card_str, size_str, Nat.cast_sub (Nat.le_self_pow (by omega) _), Nat.cast_pow, Param.real]

theorem size_masks : (Fintype.card (Masks κ) : ℝ) = 2 ^ κ.real ^ 9 := by
  rw [← size_str_pow, Fintype.card_fun, card_str, card_str, Fintype.card_prod, Fintype.card_fin, ← pow_mul]
  congr 2; ring

theorem size_action : (Fintype.card (Action κ) : ℝ) = 2 ^ (κ.real ^ 10 + κ.real ^ 5) := by
  rw [Fintype.card_prod, Nat.cast_mul, size_str_pow, size_str_pow, Real.rpow_add two_pos]

theorem size_pair : ((κ.val ^ 8 / 2 : ℕ) : ℝ) = κ.real ^ 8 / 2 := by
  rw [eq_div_iff two_ne_zero, Param.real]
  exact_mod_cast Nat.div_mul_cancel (dvd_pow κ.two_dvd (by omega : 8 ≠ 0))

theorem size_position : (Fintype.card (Position κ) : ℝ) = κ.real ^ 11 / 2 := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul, size_pair, Nat.cast_pow, ← Param.real]
  ring

theorem two_rpow_le {x y : ℝ} (h : x ≤ y) : (2 : ℝ) ^ x ≤ 2 ^ y := Real.rpow_le_rpow_of_exponent_le one_le_two h

end OneWayHelp
