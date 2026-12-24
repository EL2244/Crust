import RandomWiring.Definitions.Basic
import Shared.Cryptography.Monotonic
import Shared.LinearAlgebra.Limits
import Shared.LinearAlgebra.Logb

/-! # Polynomial gaps, and quasi-polynomial security for smaller exponents -/

namespace RandomWiring
open Cryptography Filter

namespace HasPolynomialGaps
variable {N N' : Set ℕ}

/-- Polynomial gaps survive scaling, and discarding finitely many elements. -/
theorem mul_const (gaps : HasPolynomialGaps N) {c : ℕ} (c_pos : 0 < c) (maps : ∀ᶠ h in atTop, h ∈ N → h * c ∈ N') :
    HasPolynomialGaps N' := by
  obtain ⟨C, gaps⟩ := gaps
  obtain ⟨h₀, maps⟩ := eventually_atTop.1 maps
  refine ⟨C + 1, ?_⟩
  filter_upwards [gaps, eventually_ge_atTop h₀, eventually_ge_atTop c] with y ⟨h, mem, low, high⟩ h₀_le c_le
  exact ⟨h * c, maps h (h₀_le.trans low) mem, low.trans (Nat.le_mul_of_pos_right _ c_pos), Nat.mul_le_mul high c_le⟩

/-- In a set with polynomial gaps, the logarithm can be prescribed up to a constant factor. -/
theorem exists_log (gaps : HasPolynomialGaps N) :
    ∃ B x₀ : ℕ, ∀ x ≥ x₀, ∃ n ∈ N, x ≤ Nat.log 2 n ∧ Nat.log 2 n ≤ B * x := by
  obtain ⟨C, gaps⟩ := gaps
  obtain ⟨y₀, gaps⟩ := eventually_atTop.1 gaps
  refine ⟨C, y₀, fun x large => ?_⟩
  obtain ⟨n, mem, low, high⟩ := gaps (2 ^ x) (le_trans large Nat.lt_two_pow_self.le)
  refine ⟨n, mem, Nat.le_log_of_pow_le one_lt_two low, (Nat.log_mono_right high).trans ?_⟩
  rw [← pow_mul, Nat.log_pow one_lt_two, mul_comm]

end HasPolynomialGaps

/-- Correctness and security pass to smaller sizes. -/
theorem BitEncryption.eventually_of_le (E : BitEncryption) {Z Z' : ℕ → ℕ} (le : ∀ᶠ t in atTop, 0 < Z t ∧ Z t ≤ Z' t) :
    ∀ᶠ t in atTop, (E.Correct t (Z' t) → E.Correct t (Z t)) ∧ (E.Secure t (Z' t) → E.Secure t (Z t)) :=
  le.mono fun _ ⟨pos, le⟩ => ⟨fun correct => Encryption.CorrectForMostKeys.mono correct (one_div_natCast_le pos le),
    fun secure => Encryption.CCA.mono secure le (one_div_natCast_le pos le)⟩

theorem quasiPoly_pos (β : ℝ) (t : ℕ) : 0 < quasiPoly β t :=
  Nat.floor_pos.2 (Real.one_le_rpow one_le_two (Real.rpow_nonneg (Real.logb_natCast_nonneg one_le_two t) β))

theorem eventually_quasiPoly_le {β β' : ℝ} (le : β ≤ β') :
    ∀ᶠ t in atTop, 0 < quasiPoly β t ∧ quasiPoly β t ≤ quasiPoly β' t := by
  filter_upwards [eventually_ge_atTop 2] with t two_le
  have one_le : 1 ≤ Real.logb 2 t := Real.one_le_logb one_lt_two (by exact_mod_cast two_le)
  exact ⟨quasiPoly_pos β t,
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le one_le_two (Real.rpow_le_rpow_of_exponent_le one_le le))⟩

end RandomWiring
