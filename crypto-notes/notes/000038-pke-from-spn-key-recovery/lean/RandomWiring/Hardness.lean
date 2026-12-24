import RandomWiring.Asymptotics
import RandomWiring.Hardness.Parameters
import Shared.LinearAlgebra.GrowthTactic

/-!
# There are no natural properties, and the hint problem is often hard

Sections 15.2 and 15.3. A natural property or a solver would give the recovery procedures that a hard cipher rules out.
Each proof only has to pick a block length that suits the algorithm. Our choices differ a little from the paper's, and
give a wider range of lengths in Proposition 15.4.
-/

namespace RandomWiring
open Complexity Filter

variable {F : Type} [Words F] {δ : ℝ} {c : ℕ}

/-- **Proposition 15.3.** A natural property would serve both the lower gadget and a tall upper one. -/
theorem no_natural_properties (δ_pos : 0 < δ) (gaps : HasPolynomialGaps {n | NoTallPair F δ c n}) :
    ¬NaturalPropertiesExist := fun natural => by
  obtain ⟨B, x₀, gaps⟩ := gaps.exists_log
  obtain ⟨n₀, recovery⟩ := eventually_atTop.1 (recovery_of_natural_property F δ_pos)
  have polylog (K : ℕ) : ∀ᶠ μ : ℕ in atTop, (K * Nat.log 2 μ) ^ 2 ≤ μ := by growth
  obtain ⟨μ, ⟨test, size, accepts, rejects⟩, polylog, large⟩ := ((natural ((c + 3) * (B * (c * 3 + 2)))).and_eventually
    ((polylog (B * (c * 3 + 2))).and ((Nat.tendsto_log_atTop one_lt_two).eventually_ge_atTop (x₀ + n₀ + 1)))).exists
  -- Take a block length that is a large power of `μ`.
  have split : (c * 3 + 2) * Nat.log 2 μ = c * (3 * Nat.log 2 μ) + 2 * Nat.log 2 μ := by ring
  obtain ⟨n, ruledOut, low, high⟩ := gaps ((c * 3 + 2) * Nat.log 2 μ) (by omega)
  rw [← mul_assoc] at high
  obtain ⟨d, Z, d_le, ruledOut⟩ := ruledOut (3 * Nat.log 2 μ) (by omega)
  have := Nat.log_le_self 2 μ
  have := Nat.log_le_self 2 n
  have μ_le : μ ≤ n := ((Nat.log_monotone (b := 2)).reflect_lt (by omega)).le
  refine ruledOut ⟨2 * μ, by omega, by omega, ?_,
    recovery n (by omega) μ d Z ((Nat.pow_le_pow_left high 2).trans polylog) μ_le
    ⟨test, size, accepts, fun f shallow => rejects f (shallow.mono ?_)⟩⟩
  · calc 2 * μ ≤ 2 * 2 ^ (Nat.log 2 μ + 1) := Nat.mul_le_mul_left 2 (Nat.lt_pow_succ_log_self one_lt_two μ).le
      _ ≤ 2 ^ (3 * Nat.log 2 μ) := by rw [← pow_succ']; exact Nat.pow_le_pow_right two_pos (by omega)
  · calc d + 3 * Nat.log 2 n ≤ (c + 3) * Nat.log 2 n := by rw [add_mul]; omega
      _ ≤ _ := by rw [mul_assoc (c + 3)]; exact (Nat.mul_le_mul_left _ high).trans (Nat.le_add_right _ _)

/-- **Proposition 15.4.** Solvers at two widely separated lengths would serve a short upper gadget and the lower
gadget. -/
theorem not_both_easy (δ_pos : 0 < δ) (gaps : HasPolynomialGaps {n | NoShortPair F δ c n})
    (noProperty : ¬NaturalPropertiesExist) (γ : ℕ) :
    ∃ C, ∀ᶠ y in atTop, ∀ y', C * Nat.log 2 y ≤ Nat.log 2 y' → C * Nat.log 2 y' ≤ y → ¬(Easy γ y ∧ Easy γ y') := by
  obtain ⟨B, x₀, gaps⟩ := gaps.exists_log
  obtain ⟨c', notices⟩ := notices_of_easy F δ_pos noProperty γ
  obtain ⟨y₀, notices⟩ := eventually_atTop.1 notices
  obtain ⟨K, K_eq⟩ : ∃ K, K = c * c' ^ 3 + c * c' + 2 * c + c' := ⟨_, rfl⟩
  obtain ⟨C, two_le, scale⟩ := exists_scale K B
  have polylog : ∀ᶠ y : ℕ in atTop, C * Nat.log 2 y ^ 2 ≤ y := by growth
  refine ⟨C, ?_⟩
  filter_upwards [polylog, eventually_ge_atTop y₀, (Nat.tendsto_log_atTop one_lt_two).eventually_ge_atTop (x₀ + 1)]
    with y polylog y_large log_large y' far near ⟨easy, easy'⟩
  have apart := (Nat.mul_le_mul_right (Nat.log 2 y) two_le).trans far
  have y_le : y ≤ y' := ((Nat.log_monotone (b := 2)).reflect_lt (by omega)).le
  obtain ⟨x, le_x, suits⟩ := scale _ _ y (by omega) far near polylog
  obtain ⟨n, ruledOut, low, high⟩ := gaps x (by omega)
  obtain ⟨lower_fits, upper_fits, decoder_fits, cipher_fits⟩ := suits _ low high
  have weaken {k p q : ℕ} (le : K * p ≤ q) (k_le : k ≤ K) : k * p ≤ q := (Nat.mul_le_mul_right p k_le).trans le
  obtain ⟨d, ruledOut⟩ := ruledOut (c' * Nat.log 2 y') (c' * Nat.log 2 y) (Nat.log 2 y')
    (by rw [← mul_assoc]; exact weaken lower_fits (by omega))
    (by rw [mul_pow, ← mul_assoc]; exact weaken upper_fits (by omega)) (weaken decoder_fits (by omega))
  have lower := notices y' (by omega) easy' n (weaken lower_fits (by omega))
    ((weaken cipher_fits (by omega)).trans y_le) d
  have upper := notices y y_large easy n ((Nat.mul_le_mul_left c' (by omega)).trans (weaken lower_fits (by omega)))
    (weaken cipher_fits (by omega)) d
  have := Nat.log_le_self 2 y'
  exact ruledOut ⟨lower.mono (Nat.pow_le_pow_right two_pos (Nat.pow_log_le_self 2 (by omega))),
    upper.mono (pow_le_two_pow_of_log (by omega) (weaken cipher_fits (by omega)))⟩

/-- **Proposition 15.5.** If one gadget suffices, then there is no solver at any large length. -/
theorem not_easy (δ_pos : 0 < δ) (gaps : HasPolynomialGaps {n | NoShortOne F δ c n})
    (noProperty : ¬NaturalPropertiesExist) (γ : ℕ) : ∀ᶠ y in atTop, ¬Easy γ y := by
  obtain ⟨B, x₀, gaps⟩ := gaps.exists_log
  obtain ⟨c', notices⟩ := notices_of_easy F δ_pos noProperty γ
  have polylog (K : ℕ) : ∀ᶠ y : ℕ in atTop, K * Nat.log 2 y ^ 2 ≤ y := by growth
  filter_upwards [notices, polylog ((2 * c + c') * B),
    (Nat.tendsto_log_atTop one_lt_two).eventually_ge_atTop (x₀ + c' + c * c' ^ 3 + 1)] with y notices polylog large easy
  -- Take `log n` to be about the square of `log y`.
  have := Nat.le_self_pow two_ne_zero (Nat.log 2 y)
  obtain ⟨n, ruledOut, low, high⟩ := gaps (Nat.log 2 y ^ 2) (by omega)
  have small : 2 * c * Nat.log 2 n + c' * Nat.log 2 n ≤ y := by
    rw [← add_mul]
    exact (Nat.mul_le_mul_left _ high).trans (by rwa [← mul_assoc])
  obtain ⟨d, ruledOut⟩ := ruledOut (c' * Nat.log 2 y) <|
    calc c * (c' * Nat.log 2 y) ^ 3 = c * c' ^ 3 * Nat.log 2 y ^ 3 := by ring
      _ ≤ Nat.log 2 y * Nat.log 2 y ^ 3 := Nat.mul_le_mul_right _ (by omega)
      _ = (Nat.log 2 y ^ 2) ^ 2 := by ring
      _ ≤ Nat.log 2 n ^ 2 := Nat.pow_le_pow_left low 2
  have fits : c' * Nat.log 2 y ≤ Nat.log 2 y ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
  exact ruledOut ((notices easy n (fits.trans low) (by omega) d).mono (pow_le_two_pow_of_log (by omega) (by omega)))

end RandomWiring
