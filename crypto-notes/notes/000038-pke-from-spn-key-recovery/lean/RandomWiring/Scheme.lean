import RandomWiring.Asymptotics
import RandomWiring.Scheme.Assembly
import Shared.LinearAlgebra.GrowthTactic

/-!
# The scheme at one value of the security parameter

This is all that we need to know about the scheme, and the only place where the two companion papers are used. Section
18 of the paper derives it from their general construction, and `Scheme/Assembly` does the same with their Lean, which
is in the folders `pke-from-three-xors` and `block-ciphers`. It remains to pass from integer exponents to real ones.
-/

namespace RandomWiring
open Filter

namespace Scheme

/-- A larger integer exponent makes up for rounding the logarithm, and for a factor 3. -/
theorem exists_integer_exponent {β : ℝ} (one_le : 1 ≤ β) :
    ∃ b : ℕ, ∀ᶠ t : ℕ in atTop, 3 * quasiPoly β t ≤ 2 ^ t.log2 ^ b := by
  obtain ⟨b, β_lt⟩ := exists_nat_gt β
  exact ⟨b, by growth⟩

theorem rpow_two_thirds_le {t y : ℕ} (large : (t.log2 + 1) ^ 2 ≤ y ^ 3) : Real.logb 2 t ^ (2 / 3 : ℝ) ≤ y := by
  have nonneg := Real.logb_natCast_nonneg one_le_two t
  refine le_of_pow_le_pow_left₀ three_ne_zero (Nat.cast_nonneg y) ?_
  calc (Real.logb 2 t ^ (2 / 3 : ℝ)) ^ 3 = Real.logb 2 t ^ 2 := by rw [← Real.rpow_mul_natCast nonneg]; norm_num
    _ ≤ ((t.log2 : ℝ) + 1) ^ 2 := pow_le_pow_left₀ nonneg (Real.logb_lt_log2_add_one t).le 2
    _ ≤ (y : ℝ) ^ 3 := by exact_mod_cast large

end Scheme

/-- **Proposition 8.13.** If there are no natural properties, then the scheme is secure wherever the hint problem is
hard. We state this for some `γ`, where the paper has every `γ ≥ 2 β`. -/
theorem scheme_secure_unless_easy (noProperty : ¬NaturalPropertiesExist) {β : ℝ} (one_le : 1 ≤ β) :
    ∃ (γ : ℕ) (E : BitEncryption), ∀ᶠ t : ℕ in atTop, E.Correct t (quasiPoly β t) ∧
      (¬E.Secure t (quasiPoly β t) → ∃ y : ℕ, Real.logb 2 t ^ (2 / 3 : ℝ) ≤ y ∧ y ≤ Real.logb 2 t ∧ Easy γ y) := by
  obtain ⟨b, rounded⟩ := Scheme.exists_integer_exponent one_le
  obtain ⟨γ, E, scheme⟩ := Scheme.secure_unless_easy noProperty b
  refine ⟨γ, E, ?_⟩
  filter_upwards [rounded, scheme] with t rounded scheme
  obtain ⟨correct, secure⟩ := scheme _ (quasiPoly_pos β t) rounded
  refine ⟨correct, fun insecure => ?_⟩
  obtain ⟨y, large, small, easy⟩ := secure insecure
  exact ⟨y, Scheme.rpow_two_thirds_le large, (Nat.cast_le.2 small).trans (Real.log2_le_logb t), easy⟩

end RandomWiring
