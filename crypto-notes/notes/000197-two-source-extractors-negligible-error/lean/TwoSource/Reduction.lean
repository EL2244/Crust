import TwoSource.BiasedChoice
import TwoSource.Condenser.Definition

/-!
# From the condenser to the extractor (Section 7.2)

Any condenser can choose a seed for its own source, provided that none of its results is much too likely and all of them
are built from one small family of events. The proof is the three lemmas of `BiasedChoice`.
-/

noncomputable section

namespace TwoSource

variable {Ω α β γ Seed : Type} [Finite β] [Finite γ] [Nonempty γ] [Finite Seed] [Nonempty Seed]
  {μ : Law Ω} {X : Ω → α} {m u L k k' : ℕ} {ε δ : ℝ}
  {Cond : α → β → BitString m} {Samp : β → BitString m → Seed} {Ext : α → Seed → γ}

/-- For any one event, almost every seed works. -/
theorem few_seeds_fail (extractor : IsStrongExtractor Ext k (2⁻¹ ^ (4 * L))) (source : μ.IsSource X (k + 2 * L))
    (F : Ω → Prop) :
    ((unif Seed).pr fun seed => ¬WorksFor μ (fun ω => Ext (X ω) seed) (fun _ => ()) F (2⁻¹ ^ (2 * L))) ≤
      2⁻¹ ^ (2 * L) := by
  by_cases likely : 2⁻¹ ^ (2 * L) ≤ μ.pr F
  · refine (Law.pr_mono _ fun seed fails uniform => fails (worksFor_of_cond fun _ => uniform)).trans
      ((extractor.pr_seed_fails_le (source.cond likely) (by positivity)).trans_eq ?_)
    rw [div_eq_iff (by positivity), ← pow_add, ← add_mul]
  · rw [Law.pr_eq_zero _ fun seed fails => fails (worksFor_of_cond fun h => absurd h likely)]
    positivity

/-- **Lemma 7.4.** The elections pick a seed from the menu `Samp y`, and the seed extracts from `x`. For almost all `y`
the output is almost uniform. The bias of the elections shows up only as the first factor 2. -/
theorem reduction {B : Finset β} {𝓕 : Finset (Ω → Prop)} (small : 𝓕.card ≤ 2 ^ L) (hδ : 0 ≤ δ)
    (fair : ∀ y ∉ B, ∀ σ, (μ.pr fun ω => Cond (X ω) y = σ) ≤ 2 * 2⁻¹ ^ m)
    (simple : ∀ y ∉ B, ∀ σ, Approximated μ 𝓕 (indicator fun ω => Cond (X ω) y = σ) (2 ^ L) δ)
    (sampler : IsStrongExtractor Samp k' ε) (extractor : IsStrongExtractor Ext k (2⁻¹ ^ (4 * L)))
    (source : μ.IsSource X (k + 2 * L)) :
    ∃ B' : Finset β, B'.card ≤ B.card + 2 ^ k' ∧ ∀ y ∉ B',
      μ.UniformGiven (fun ω => Ext (X ω) (Samp y (Cond (X ω) y))) (fun _ => ())
        (2 * (2⁻¹ ^ L + ε) + 2 ^ m * (δ + 2⁻¹ ^ L)) := by
  classical
  obtain ⟨B', card, menus⟩ := most_menus_work sampler small _ fun F _ => few_seeds_fail extractor source F
  refine ⟨B ∪ B', (Finset.card_union_le _ _).trans (Nat.add_le_add_left card _), fun y hy => ?_⟩
  rw [Finset.mem_union, not_or] at hy
  let output (σ : BitString m) (ω : Ω) : γ := Ext (X ω) (Samp y σ)
  let Fails (σ : BitString m) : Prop := ∃ F ∈ 𝓕, ¬WorksFor μ (output σ) (fun _ => ()) F (2⁻¹ ^ (2 * L))
  have seldom : (μ.pr fun ω => Fails (Cond (X ω) y)) ≤ 2 * (2⁻¹ ^ L + ε) :=
    (rare_stays_rare (fair y hy.1) Fails).trans (mul_le_mul_of_nonneg_left (menus y hy.2) zero_le_two)
  refine (uniformGiven_chosen (fun ω => Cond (X ω) y) output (fun _ _ => ()) Fails hδ (half_pow_pos (2 * L)).le
    (simple y hy.1) fun σ works F hF => not_not.1 fun fails => works ⟨F, hF, fails⟩).mono (add_le_add seldom ?_)
  rw [card_bitString, Nat.cast_pow, Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_half_pow_le le_rfl (by omega))) (by positivity)

/-- The lemma for a condenser with the property of Proposition 7.5. -/
theorem IsSimpleCondenser.extracts (condenser : IsSimpleCondenser Cond u L) (hu : 1 ≤ u) (hL : 2 * (u * m) ≤ L)
    (sampler : IsStrongExtractor Samp k' ε) (extractor : IsStrongExtractor Ext k (2⁻¹ ^ (4 * L)))
    (source : μ.IsSource X (k + 2 * L)) :
    ∃ B : Finset β, B.card ≤ 2 ^ L + 2 ^ k' ∧ ∀ y ∉ B,
      μ.UniformGiven (fun ω => Ext (X ω) (Samp y (Cond (X ω) y))) (fun _ => ()) (2 * (2⁻¹ ^ L + ε) + 2 * 2⁻¹ ^ m) := by
  obtain ⟨B, 𝓕, elections⟩ := condenser Ω Unit μ (fun _ => X) hu (fun _ => source.mono (by omega))
    fun _ _ _ _ _ => rfl
  obtain ⟨B', card, uniform⟩ := reduction elections.card_family (half_pow_pos (2 * (u * m))).le (elections.fair ())
    (fun y _ σ => by simpa only [forall_const] using elections.simple Unit id (fun _ => y) (fun _ => σ) hu)
    sampler extractor source
  refine ⟨B', card.trans (Nat.add_le_add_right elections.card_bad _), fun y hy => (uniform y hy).mono ?_⟩
  have tiny {a : ℕ} (ha : 2 * (u * m) ≤ a) : (2 : ℝ) ^ m * 2⁻¹ ^ a ≤ 2⁻¹ ^ m := by
    have := Nat.le_mul_of_pos_left m hu
    exact_mod_cast mul_half_pow_le (b := a) (c := m) (le_refl (2 ^ m)) (by omega)
  linarith [tiny le_rfl, tiny hL]

end TwoSource
