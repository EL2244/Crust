import TwoSource.Approximation

/-!
# A biased vote can choose a seed (Section 2)

This file holds the idea of the paper, in the form in which both extractors use it. The result `σ` of the elections
picks a seed from a menu, and the seed is used on the very source from which `σ` was computed. That is safe, for three
reasons.

* `rare_stays_rare`: the result may be biased, but it seldom lands in a tiny set.
* `most_menus_work`: the seeds that fail for some event of the family `𝓕` are a tiny part of almost every menu.
* `uniformGiven_chosen`: a seed that works for all of `𝓕` works for the event that it is chosen.
-/

noncomputable section

namespace TwoSource

variable {Ω β γ ζ S Seed : Type} [Finite γ] [Nonempty γ] {μ : Law Ω} {m L N k : ℕ} {ε δ θ : ℝ}

/-- The output `A` *works for* the event `F`: no test of `A`, even one chosen with knowledge of `Z`, has correlation
above `θ` with `F`. -/
def WorksFor (μ : Law Ω) (A : Ω → γ) (Z : Ω → ζ) (F : Ω → Prop) (θ : ℝ) : Prop :=
  ∀ T : ζ → γ → Prop, |μ.ex fun ω => indicator F ω * testFunction (T (Z ω)) (A ω)| ≤ θ

theorem ex_indicator_mul (μ : Law Ω) (F : Ω → Prop) (φ : Ω → ℝ) :
    (μ.ex fun ω => indicator F ω * φ ω) = μ.pr F * (μ.cond F).ex φ := by
  classical
  rw [Law.pr_mul_ex_cond]
  exact μ.ex_congr fun ω => by by_cases h : F ω <;> simp [indicator, h]

/-- An output works for an event that is very unlikely, and for one on which it is almost uniform. -/
theorem worksFor_of_cond {A : Ω → γ} {Z : Ω → ζ} {F : Ω → Prop}
    (h : θ ≤ μ.pr F → (μ.cond F).UniformGiven A Z θ) : WorksFor μ A Z F θ := fun T => by
  rw [ex_indicator_mul, abs_mul, abs_of_nonneg (μ.pr_nonneg F)]
  rcases le_total θ (μ.pr F) with likely | unlikely
  · exact (mul_le_of_le_one_left (abs_nonneg _) (μ.pr_le_one F)).trans ((h likely).abs_test_le T)
  · exact (mul_le_of_le_one_right (μ.pr_nonneg F)
      (Law.abs_ex_le_const _ fun _ => abs_testFunction_le _ _)).trans unlikely

/-- A string that takes no value more than twice as often as it should lands in any set at most twice as often as it
should. -/
theorem rare_stays_rare {result : Ω → BitString m} (fair : ∀ σ, μ.pr (result · = σ) ≤ 2 * 2⁻¹ ^ m)
    (P : BitString m → Prop) : (μ.pr fun ω => P (result ω)) ≤ 2 * (unif (BitString m)).pr P := by
  classical
  rw [← μ.pr_map result P, Law.pr_eq_sum, Law.pr_eq_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun σ _ => (fair σ).trans_eq ?_
  rw [mass_unif, card_bitString]
  simp

/-- If few seeds fail for each event of a small family, then for almost all `y`, few entries of the menu `Samp y` fail
for any of them. It matters that the family is fixed before `y` is chosen. -/
theorem most_menus_work [Finite β] [Finite S] [Nonempty S] [Finite Seed] [Nonempty Seed] {Samp : β → S → Seed}
    (sampler : IsStrongExtractor Samp k ε) {𝓕 : Finset (Ω → Prop)} (small : 𝓕.card ≤ 2 ^ L)
    (Fails : (Ω → Prop) → Seed → Prop) (few : ∀ F ∈ 𝓕, (unif Seed).pr (Fails F) ≤ 2⁻¹ ^ (2 * L)) :
    ∃ B : Finset β, B.card ≤ 2 ^ k ∧ ∀ y ∉ B, ((unif S).pr fun σ => ∃ F ∈ 𝓕, Fails F (Samp y σ)) ≤ 2⁻¹ ^ L + ε := by
  have tiny : ((unif Seed).pr fun seed => ∃ F ∈ 𝓕, Fails F seed) ≤ 2⁻¹ ^ L :=
    (Law.pr_exists_mem_le_card_mul _ 𝓕 few).trans (mul_half_pow_le small (by omega))
  obtain ⟨B, card, menus⟩ := sampler.sampler fun seed => ∃ F ∈ 𝓕, Fails F seed
  exact ⟨B, card.le, fun y hy => (menus y hy).trans (by linarith)⟩

/-- **The choice may depend on the source, if it is simple.** Let the event of each choice be close to a signed sum of
members of `𝓕`, and let the output `A σ` work for every member of `𝓕` unless `σ` fails. Then the error of the chosen
output is hardly more than the probability of a failing choice. -/
theorem uniformGiven_chosen [Fintype S] {𝓕 : Set (Ω → Prop)} (choice : Ω → S) (A : S → Ω → γ) (Z : S → Ω → ζ)
    (Fails : S → Prop) (hδ : 0 ≤ δ) (hθ : 0 ≤ θ)
    (simple : ∀ σ, Approximated μ 𝓕 (indicator (choice · = σ)) N δ)
    (works : ∀ σ, ¬Fails σ → ∀ F ∈ 𝓕, WorksFor μ (A σ) (Z σ) F θ) :
    μ.UniformGiven (fun ω => A (choice ω) ω) (fun ω => Z (choice ω) ω)
      ((μ.pr fun ω => Fails (choice ω)) + Fintype.card S * (δ + N * θ)) := by
  classical
  refine Law.uniformGiven_iff.2 fun T => ?_
  -- the part of the test's mean that comes from the choice `σ`, if that does not fail
  let part (σ : S) (ω : Ω) : ℝ :=
    if Fails σ then 0 else indicator (choice · = σ) ω * testFunction (T (Z σ ω)) (A σ ω)
  have small (σ : S) : μ.ex (part σ) ≤ δ + N * θ := by
    by_cases h : Fails σ
    · simp only [part, ite_eq_left h, Law.ex_const]
      positivity
    · simp only [part, ite_eq_right h]
      exact (le_abs_self _).trans
        ((simple σ).correlation_le hθ (fun _ => abs_testFunction_le _ _) fun F hF => works σ h F hF T)
  have split (ω : Ω) : testFunction (T (Z (choice ω) ω)) (A (choice ω) ω) ≤
      (if Fails (choice ω) then 1 else 0) + ∑ σ, part σ ω := by
    rw [Finset.sum_eq_single (choice ω) (fun σ _ ne => by simp [part, indicator, ne.symm]) (by simp)]
    by_cases h : Fails (choice ω) <;> simp [part, indicator, h, testFunction_le_one]
  refine (μ.ex_mono split).trans ?_
  rw [Law.ex_add, Law.ex_sum, ← Law.pr_eq]
  exact add_le_add le_rfl ((Finset.sum_le_sum fun σ _ => small σ).trans_eq
    (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]))

end TwoSource
