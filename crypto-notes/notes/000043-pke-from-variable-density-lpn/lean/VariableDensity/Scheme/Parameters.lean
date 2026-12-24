import Shared.LinearAlgebra.Logb
import VariableDensity.Definitions

/-! # The weight and the noise rate of the scheme

The weight `h₀` is the least number whose fifth power is at least `N`. The noise rate `η₀` is the power of two between
`1 / (32 h₀)` and `1 / (16 h₀)`. -/

noncomputable section
namespace VariableDensity

variable {N h : ℕ}

theorem h₀_le_iff : h₀ N ≤ h ↔ N ≤ h ^ 5 := by
  rw [h₀, Nat.ceil_le, show (1 / 5 : ℝ) = ((5 : ℕ) : ℝ)⁻¹ by norm_num,
    Real.rpow_inv_le_iff_of_pos N.cast_nonneg h.cast_nonneg (by norm_num), Real.rpow_natCast, ← Nat.cast_pow, Nat.cast_le]

theorem h₀_le (N : ℕ) : h₀ N ≤ N := h₀_le_iff.2 (Nat.le_self_pow (by decide) N)

theorem one_le_h₀ (pos : 1 ≤ N) : 1 ≤ h₀ N := Nat.ceil_pos.2 (Real.rpow_pos_of_pos (Nat.cast_pos.2 pos) _)

theorem η₀_eq (N : ℕ) : η₀ N = 1 / 2 ^ Nat.clog 2 (16 * h₀ N) := by
  rw [η₀, ← Real.natCeil_logb_natCast, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat]

theorem η₀_pos (N : ℕ) : 0 < η₀ N := one_div_pos.2 (pow_pos two_pos _)

theorem η₀_le_one (N : ℕ) : η₀ N ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ one_le_two) (pow_pos two_pos _).le

theorem η₀_between (pos : 1 ≤ N) : 1 / (32 * h₀ N) ≤ η₀ N ∧ η₀ N ≤ 1 / (16 * h₀ N) := by
  have one : (1 : ℝ) ≤ h₀ N := Nat.one_le_cast.2 (one_le_h₀ pos)
  have above := Real.pow_natCeil_logb_lt (x := 16 * h₀ N) one_lt_two (by linarith)
  exact ⟨one_div_le_one_div_of_le (pow_pos two_pos _) (by linarith),
    one_div_le_one_div_of_le (by linarith) (Real.le_pow_natCeil_logb one_lt_two _)⟩

end VariableDensity
