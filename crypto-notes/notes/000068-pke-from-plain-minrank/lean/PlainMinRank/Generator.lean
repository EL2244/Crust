import PlainMinRank.Generator.Hypothesis
import PlainMinRank.Generator.Standing
import PlainMinRank.Uniform

/-!
# MinRank without planted low-rank systems (Theorem 24.1)

The generator gives a planted relation (`Generator/Program`), and that gives a planted system (`Generator/Planted`). With these
the standing assumptions hold (`Generator/Standing`), and the proof of Theorem 7.3 goes through.
-/

namespace PlainMinRank
open Filter

/-- Theorem 24.1, ignoring polynomial losses. -/
theorem allShapesAreHard_of_generator {c : ℕ} (hc : 2 ≤ c) (C : ℕ) {e : ℝ} (he : 0 < e) :
    ∃ B, 0 < B ∧ ∀ (𝒞 : Circuits) (f : Filter Budget) [Lossy f],
      (∀ᶠ x in f, 1 / 2 ^ unit B x.t ≤ x.ε ∧ 𝒞.HasPadsHintsAndGenerator c B x.t x.S x.ε) →
      ∀ᶠ x in f, 𝒞.AllShapesAreHard C e x.t x.S x.ε := by
  obtain ⟨F, B₀, hF, hB₀, uniform⟩ :=
    allShapesAreHard_of_standing (μ := 8 / 5) (γ := 1 / 4) c C (by norm_num) (by norm_num) (by norm_num) he
  obtain ⟨B₁, C₁, hB₁, derive⟩ := Tests.PadsAndHints.exists_standing c F hF
  have le : B₀ ≤ B₀ * B₁ := Nat.le_mul_of_pos_right _ hB₁
  refine ⟨B₀ * B₁, hB₀.trans_le le, fun 𝒞 f _ h => ?_⟩
  obtain ⟨small, given⟩ := eventually_and.1 h
  have standing (g) (low : 0 < g) (high : g ≤ B₀) : ∀ᶠ x in f,
      (∃ ρ lam c M z, (𝒞.tests x.S).CanDecompose x.ε ρ lam c M F (Nat.log 2 x.t / B₀ * g) z) ∧
      (𝒞.tests x.S).PlantedSystem x.ε (8 / 5) (1 / 4) (Nat.log 2 x.t / B₀ * g) := by
    refine Lossy.absorb C₁ ?_
    filter_upwards [Lossy.enlarge (4 * c + 1) given, Lossy.pos (f := f), Lossy.large (f := f) 400] with x given pos large
    obtain ⟨ξ, ρ, lam, q₀, M, L, d, hL, short, pads, generator⟩ :=
      Circuits.HasPadsHintsAndGenerator.for_tests (t := x.t) given hc (hB₀.trans_le le) pos large
    exact (derive (n := Nat.log 2 x.t / B₀ * g) pads generator hL
      (((Nat.le_div_iff_mul_le hB₀).2 (by linarith only [short])).trans (Nat.le_mul_of_pos_right _ low))
      ((Nat.mul_le_mul_left _ high).trans (Nat.div_mul_le_self _ _))
      (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((pow_mul' 2 C₁ _).trans_le
        (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega)) C₁))) pos.2.le)).imp_left fun can => ⟨_, _, _, _, can⟩
  refine uniform 1 B₀ one_pos (mul_one _).symm 𝒞 f (small.mono fun x => le_trans ?_)
    (fun g low high => (standing g low high).mono fun _ h => h.1) (fun g low high => (standing g low high).mono fun _ h => h.2)
    (given.mono fun _ h => h.hints hB₀ le)
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ one_le_two (Nat.pow_le_pow_right two_pos (Nat.div_le_div_left le hB₀)))

/-- **Theorem 24.1.** -/
theorem generator_replaces_planted_systems : GeneratorReplacesPlantedSystems := by
  intro 𝒞 c C e hc he
  obtain ⟨B, hB, reduction⟩ := allShapesAreHard_of_generator hc C he
  obtain ⟨C₀, loss⟩ := exists_polynomial_loss (P := 𝒞.AllShapesAreHard C e)
    (H := fun t S ε => 1 / 2 ^ unit B t ≤ ε ∧ 𝒞.HasPadsHintsAndGenerator c B t S ε)
    (fun _ _ _ _ _ h hS hε => ⟨h.1.trans hε, h.2.mono hS hε⟩) (reduction 𝒞)
  exact ⟨B, C₀, hB, loss.mono fun t h S ε ξ dmin M L d hS small hξ hL short pads generator =>
    h S ε hS (lt_of_lt_of_le (by positivity) small) ⟨small, ξ, dmin, M, L, d, hξ, hL, short, pads, generator⟩⟩

end PlainMinRank
