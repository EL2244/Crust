import UnconditionalEncryption.Estimates
import UnconditionalEncryption.Statements.Attacks

/-!
# The starting size

A word length `w` has to satisfy `w⁴⁰⁰ ≤ n / ℓ ≤ 2 ^ w`. The first power of two above 1 that can do so is `2¹³`.
-/

noncomputable section
namespace UnconditionalEncryption
set_option exponentiation.threshold 5200

theorem starting_size : StartingSize := by
  rintro n ℓ _ ratio_le one_lt ⟨⟨i, rfl⟩, long, short⟩
  rw [le_maxWordLength_iff, Nat.cast_pow, ← pow_mul, Nat.cast_ofNat] at short
  have fits : i * 400 ≤ 2 ^ i := (pow_le_pow_iff_right₀ one_lt_two).1 <|
    short.trans (div_le_of_le_mul₀ ℓ.cast_nonneg (by positivity) (by exact_mod_cast long))
  have large : 13 ≤ i := by
    have search : ∀ j < 13, 1 < 2 ^ j → ¬j * 400 ≤ 2 ^ j := by decide
    exact not_lt.1 fun small => search i small one_lt fits
  exact (pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_right 400 large)).trans (short.trans ratio_le)

end UnconditionalEncryption
