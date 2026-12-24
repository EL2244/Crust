import ParamCounts.SeedDefinitions
/-! The interpolation count and the seed error at the stated parameter sets, by kernel evaluation. -/
open Finset
namespace SeedParamCount

/-- An integer test: the interpolation count with binomials as quotients, and the error with `Γ` rounded up. -/
def Check (Q n N A w ρ ω d₁ d₂ b : ℕ) : Prop :=
  let ch := fun m => m.descFactorial (2 * ρ) / (2 * ρ).factorial
  let G := max (2 * N * d₂ * n / (A - N + 1) + 1) (n * w)
  N ≤ A ∧ d₁ * w ≤ d₂ ∧ n * ((ω + 1) * ω / 2) * ch (d₂ + 2 * ρ) <
    ∑ j ∈ range (d₁ + 1), (ω * A - (N - 1) * j) * ch (d₂ - w * j + 2 * ρ) ∧
    (d₂ + 1) * d₁ * d₂ * (G ^ (ρ - 1) * max G (w ^ ρ)) * 2 ^ b ≤ Q ^ ρ

instance (Q n N A w ρ ω d₁ d₂ b : ℕ) : Decidable (Check Q n N A w ρ ω d₁ d₂ b) := by
  unfold Check; infer_instance

theorem cert {Q n N A w ρ ω d₁ d₂ b : ℕ} (h : Check Q n N A w ρ ω d₁ d₂ b) :
    Star n N A (2 * ρ) w ω d₁ d₂ ∧ epsSeeds Q n N A w ρ d₁ d₂ ≤ 1 / 2 ^ b := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨⟨h2, ?_⟩, ?_⟩
  · rw [Nat.choose_two_right]
    simpa only [Nat.choose_eq_descFactorial_div_factorial, Nat.add_sub_cancel] using h3
  · generalize hG : max (2 * N * d₂ * n / (A - N + 1) + 1) (n * w) = G at h4
    have g0 : 0 ≤ gam n N A w d₂ := le_max_of_le_right (by positivity)
    have g : gam n N A w d₂ ≤ G := by
      rw [← hG, Nat.cast_max]
      refine max_le_max ?_ (by norm_cast)
      rw [← Nat.cast_sub h1, div_le_iff₀ (by positivity)]
      exact_mod_cast (mul_comm (A - N + 1) _ ▸ Nat.lt_mul_div_succ _ (Nat.succ_pos _)).le
    unfold epsSeeds
    refine div_le_of_le_mul₀ (by positivity) (by positivity) ?_
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    refine le_trans ?_ (show (((d₂ + 1) * d₁ * d₂ * (G ^ (ρ - 1) * max G (w ^ ρ)) * 2 ^ b : ℕ) : ℝ) ≤ _ by
      exact_mod_cast h4)
    push_cast
    gcongr

theorem built0 : Star 2818048 55296 407254 (2 * 12) 32 26 191 1625792 ∧
    epsSeeds (2 ^ 64) 2818048 55296 407254 32 12 191 1625792 ≤ 1 / 2 ^ 214 := cert (by decide +kernel)

theorem built0_least : Star 2818048 55296 407254 (2 * 8) 32 26 191 1081824 ∧
    epsSeeds (2 ^ 64) 2818048 55296 407254 32 8 191 1081824 ≤ 1 / 2 ^ 140 := cert (by decide +kernel)

theorem built1 : Star 475136 1079 25729 (2 * 8) 54 6 143 365829 ∧
    epsSeeds (2 ^ 64) 475136 1079 25729 54 8 143 365829 ≤ 1 / 2 ^ 185 := cert (by decide +kernel)

theorem built1_least : Star 475136 1079 25729 (2 * 7) 54 6 143 320463 ∧
    epsSeeds (2 ^ 64) 475136 1079 25729 54 7 143 320463 ≤ 1 / 2 ^ 140 := cert (by decide +kernel)

theorem example_six_seeds : Star 1474560 33541 250588 (2 * 6) 50 6 44 80300 ∧
    epsSeeds (2 ^ 64) 1474560 33541 250588 50 6 44 80300 ≤ 1 / 2 ^ 132 := cert (by decide +kernel)

theorem example_seven_seeds : Star 1474560 33542 235201 (2 * 7) 50 14 98 422625 ∧
    epsSeeds (2 ^ 64) 1474560 33542 235201 50 7 98 422625 ≤ 1 / 2 ^ 132 := cert (by decide +kernel)

theorem example_eight_seeds : Star 1474560 33543 228607 (2 * 8) 50 29 197 1989700 ∧
    epsSeeds (2 ^ 64) 1474560 33543 228607 50 8 197 1989700 ≤ 1 / 2 ^ 132 := cert (by decide +kernel)

/-- The two parameter rows of the seed theorem, with their `ρ, ω, d₁, d₂`. -/
theorem priced0 : Star 3424256 417798 1232939 (2 * 7) 32 21 61 306362 ∧
    epsSeeds (2 ^ 64) 3424256 417798 1232939 32 7 61 306362 ≤ 1 / 2 ^ 125 := cert (by decide +kernel)

theorem priced1 : Star 946176 20485 149013 (2 * 6) 22 11 80 116758 ∧
    epsSeeds (2 ^ 64) 946176 20485 149013 22 6 80 116758 ≤ 1 / 2 ^ 133 := cert (by decide +kernel)

end SeedParamCount
