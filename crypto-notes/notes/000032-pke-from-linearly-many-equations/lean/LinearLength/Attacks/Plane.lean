import LinearLength.Attacks.LowNoise
import LinearLength.Cited.Plane
import LinearLength.Statements

/-!
# Some expanders have more multipliers than ours (Section 5.1)

The test at low noise needs a local rate `ρ < 1 / 3`, and more multipliers than errors. The unrolled plane has about
`(3 / 4) ρ ^ 2 M` multipliers, so there the test works at every noise rate below `(3 / 4) (1 / 3) ^ 2 = 1 / 12`.
-/

namespace LinearLength
open Filter

/-- Below the noise rate `1 / 12`, there is a family of expanders on which 3LIN is easy over all large fields. -/
theorem exists_easy_expanders {η : ℝ} (nonneg : 0 ≤ η) (low : η < 1 / 12) :
    ∃ H D, ∃ δ > (0 : ℝ), AreExpanders H D (· ^ δ) ∧ ∀ᶠ n in atTop, Easy H (nonzero (GF n)) η := by
  obtain ⟨ρ₀, pos, third, more_than_errors⟩ : ∃ ρ₀ > (0 : ℝ), ρ₀ < 1 / 3 ∧ η < 3 / 4 * ρ₀ ^ 2 :=
    ⟨η + 1 / 4, by linarith, by linarith, by linarith [sq_nonneg (η - 1 / 12)]⟩
  obtain ⟨F, _, _, _, H, D, δ, δ_pos, ρ, rate, expanders, few_unknowns, multipliers⟩ :=
    Plane.exists_expanders_with_localCodes pos.le third (by norm_num)
  obtain ⟨a, a_pos, tests⟩ := eventually_hasTest_of_localCodes F rate nonneg more_than_errors
  refine ⟨H, D, δ, δ_pos, expanders, tests.mono fun n ⟨c, test⟩ => ?_⟩
  refine .of_tests (C := 1) (c := c) expanders.grow (by simp) a_pos fun m => ?_
  obtain ⟨T, L, codes⟩ := multipliers m
  exact test (H m) T L (few_unknowns m) codes

/-- **The hypothesis of Corollary 1.4 fails at every `η < 1 / 12`.** -/
theorem easy_expanders_at_low_noise : EasyExpandersAtLowNoise := fun η nonneg low => by
  obtain ⟨H, D, δ, pos, expanders, easy⟩ := exists_easy_expanders nonneg low
  refine ⟨⟨H, D, δ, pos, expanders, easy⟩, fun hypothesis => ?_⟩
  obtain ⟨n, easy, hard⟩ := (easy.and (hypothesis D δ pos)).exists
  exact easy.not_hard expanders.grow (hard H expanders)

end LinearLength
