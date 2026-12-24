import AnyHardCode.LargeField.EveryCode
import AnyHardCode.LargeField.Sampled
import AnyHardCode.Protocol.Textbook

/-! # Key agreement from a weakly hard distribution of codes -/

namespace AnyHardCode
open Complexity Cryptography Filter Real Shared

/-- **Corollary 6.2(b).** -/
theorem sampled_codes : Statements.SampledCodes :=
  let ⟨_, uniform, error, reduction, _⟩ := every_code
  Sampled.sampledCodes_of_reduction uniform reduction error

/-- Against a polynomial attack, the bound of Corollary 6.2(b) is quasi-polynomial. -/
private theorem eventually_affordable (K C : ℕ) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ K + 2 ^ logb 2 n ^ C ≤ (2 ^ Nat.log 2 n ^ (C + 2) : ℕ) := by
  have first : ∀ᶠ n : ℕ in atTop, 2 * (n : ℝ) ^ K ≤ (2 ^ Nat.log 2 n ^ (C + 2) : ℕ) := by growth
  have second : ∀ᶠ n : ℕ in atTop, 2 * (2 : ℝ) ^ logb 2 n ^ C ≤ (2 ^ Nat.log 2 n ^ (C + 2) : ℕ) := by growth
  filter_upwards [first, second] with n first second using by linarith

/-- The protocol of Corollary 6.2(b) meets the usual definition. -/
theorem key_agreement_from_codes : Statements.KeyAgreementFromCodes := by
  intro babai D b samplable length hard
  obtain ⟨P, uniform, error, secure⟩ := sampled_codes D b samplable length
  obtain ⟨C, secure⟩ := secure babai
  refine uniform.keyAgreementExists ?_ fun c => ?_
  · exact Level.error_mul Negligible.inv_two_pow.polynomially ((PolyBounded.const 2).mul (PolyBounded.id.pow (b + 1)))
      (error.mono fun n small => small.trans_eq (by simp [div_eq_mul_inv]))
  · filter_upwards [secure, hard (C + 2), Negligible.inv_two_pow.polynomially c, eventually_affordable (4 * c + C) C]
      with n secure hard noticeable affordable broken
    exact (secure _ hard _ _ broken noticeable).not_ge (le_trans (le_of_eq (by simp [div_eq_mul_inv]; ring)) affordable)

end AnyHardCode
