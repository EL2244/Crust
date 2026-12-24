import ThreeXors.Background.Translation.ObfuscatorsAndDescriptions
import ThreeXors.PublicKeys.CircuitFamilies.FamiliesOfObfuscators

/-! # From scales to the security parameter

Path-hiding encodings at all large scales give the obfuscators of Theorems 11.1(b) and 11.2(b), as in Proposition 29.12.
The scale is a constant times the logarithm of the security parameter. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 4096
namespace CircuitObfuscation
open ThreeXors ThreeXors.Bridge Pke Pke.Obf Filter

/-- Encodings at the level 2^(m/s) for all large scales `m` give the conclusion of Theorem 11.2(b). -/
theorem obfuscation_of_subexponential_encodings {c s N : ℕ} (hs : 0 < s)
    (h : ∀ m ≥ N, Enc c m (2 ^ (m / s))) : Obfuscation := by
  refine working_obfuscation_of_library (SubexponentialEncodings.obfuscation fun j => ⟨c * (s * (4 * (j + 1))), ?_⟩)
  filter_upwards [tendsto_log_two.eventually_ge_atTop (N + 1), eventually_gt_atTop 0] with t large pos
  -- The scale 4 s (j + 1) log t covers programs of size t^j, and its level is at least t².
  have big : 4 * (j + 1) ≤ s * (4 * (j + 1)) := Nat.le_mul_of_pos_left _ hs
  have lx : Nat.log 2 t ≤ s * (4 * (j + 1)) * Nat.log 2 t := Nat.le_mul_of_pos_left _ (by omega)
  have := hasEncodings_of_atLevel (j := j) (S := 2 ^ t ^ 2) (h (s * (4 * (j + 1)) * Nat.log 2 t) (by omega)) (by omega)
    (by omega) pos (Nat.two_pow_pos _) (Nat.pow_le_pow_right two_pos (by
      rw [mul_assoc, Nat.mul_div_cancel_left _ hs]
      exact pow_le_two_pow_mul_log (by omega) (by omega)))
  exact this.mono le_rfl le_rfl le_rfl (by push_cast; rfl)

-- Another paper uses this short name.
alias of_sub := obfuscation_of_subexponential_encodings

/-- Encodings at the level j m, for every `j` and all large scales `m`, give the conclusion of Theorem 11.1(b). -/
theorem shortObfuscation_of_polynomial_encodings {c : ℕ} (h : ∀ j, ∃ N, ∀ m ≥ N, Enc c m (j * m)) :
    ShortObfuscation := by
  refine working_shortObfuscation_of_library
    (PolynomialEncodings.shortInputObfuscation fun j => ⟨c * (2 * (j + 1)), fun C => ?_⟩)
  obtain ⟨N, h⟩ := h C
  filter_upwards [tendsto_log_two.eventually_ge_atTop (N + 1), eventually_gt_atTop 0] with t large pos
  -- The scale 2 (j + 1) log t covers programs of size t^j, and `C` times this scale gives security t^C.
  have lx : Nat.log 2 t ≤ 2 * (j + 1) * Nat.log 2 t := Nat.le_mul_of_pos_left _ (by omega)
  have := hasEncodings_of_atLevel (j := j) (S := t ^ C) (h (2 * (j + 1) * Nat.log 2 t) (by omega)) (by omega)
      (by omega) pos (Nat.pow_pos pos) (by
    rw [← mul_assoc]
    refine pow_le_two_pow_mul_log ?_ (by omega)
    rw [mul_comm 2 C]
    exact Nat.mul_le_mul_left _ (by omega))
  exact this.mono le_rfl le_rfl le_rfl (by push_cast; rfl)

-- Another paper uses this short name.
alias of_pol := shortObfuscation_of_polynomial_encodings

end CircuitObfuscation
