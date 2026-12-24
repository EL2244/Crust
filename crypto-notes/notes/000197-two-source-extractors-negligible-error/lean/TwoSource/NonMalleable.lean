import TwoSource.NonMalleable.Copies
import TwoSource.NonMalleable.JointResults
import TwoSource.GoodSeeds.Definition

/-!
# From the condenser to the non-malleable extractor (Section 12)

The last step is now a function `f` with advice, most of whose seeds are good. The advice consists of the result `σ` of
the elections and a hash of `y` under the key `σ`. A result fails if it picks a failing seed, or if it makes the hash of
`y` collide with that of a tampered copy. Both are rare events, so the biased elections avoid them.
-/

noncomputable section

namespace TwoSource

variable {α β γ Seed : Type} [Finite β] [Finite γ] [Nonempty γ] [Finite Seed] [Nonempty Seed]
  {m u L k k' τ : ℕ} {ε ρ : ℝ}

/-- The paper's `Out`: the output of the non-malleable extractor when the elections have the result `σ`. -/
def outputFor (f : α → Seed → BitString (m + m) → γ) (Samp : β → BitString m → Seed)
    (hash : BitString m → β → BitString m) (x : α) (y : β) (σ : BitString m) : γ :=
  f x (Samp y σ) (Fin.append σ (hash σ y))

/-- Steps 2 and 4 in the proof of **Theorem 12.2**, the counterpart of `reduction`. -/
theorem nonMalleable_reduction {Cond : α → β → BitString m} {Samp : β → BitString m → Seed}
    {f : α → Seed → BitString (m + m) → γ} {hash : BitString m → β → BitString m}
    (condenser : IsSimpleCondenser Cond u L) (hu : τ + 1 ≤ u) (hL : 2 * (u * m) ≤ L)
    (sampler : IsStrongExtractor Samp k' ε) (breaker : MostSeedsGood f k τ (2⁻¹ ^ (2 * L))) (nonneg : 0 ≤ ρ)
    (universal : ∀ y y', y ≠ y' → ((unif (BitString m)).pr fun σ => hash σ y = hash σ y') ≤ ρ) :
    WithstandsDistinctSources (fun x y => outputFor f Samp hash x y (Cond x y)) τ L (k + 2 * L) (2 ^ L + 2 ^ k')
      (2 * (2⁻¹ ^ L + ε + τ * ρ) + 2 * 2⁻¹ ^ m) := by
  classical
  intro Ω ι _ μ X i₀ hι source sources distinct
  obtain ⟨B, 𝓕, elections⟩ := condenser Ω ι μ X (hι.trans hu) sources distinct
  -- A seed fails for an event that is not very unlikely, if it is not good conditioned on that event.
  obtain ⟨B', card, menus⟩ := most_menus_work sampler elections.card_family
    (fun F seed => 2⁻¹ ^ (2 * L) ≤ μ.pr F ∧ ¬GoodSeed f (μ.cond F) X i₀ τ (2⁻¹ ^ (2 * L)) seed) fun F _ => by
      by_cases likely : 2⁻¹ ^ (2 * L) ≤ μ.pr F
      · exact (Law.pr_mono _ fun _ h => h.2).trans (breaker Ω ι (μ.cond F) X i₀ hι (source.cond likely)
          fun ω hω j e => distinct ω (μ.support_cond_subset F hω) e)
      · exact (Law.pr_eq_zero _ fun _ h => likely h.1).trans_le (by positivity)
  refine ⟨B ∪ B', (Finset.card_union_le _ _).trans (Nat.add_le_add elections.card_bad card), ?_⟩
  intro y₀ hy₀ J _ i y hJ changed
  rw [Finset.mem_union, not_or] at hy₀
  have collisions : ((unif (BitString m)).pr fun σ => ∃ j, y j ≠ y₀ ∧ hash σ (y j) = hash σ y₀) ≤ τ * ρ := by
    refine (Law.pr_exists_le_card_mul_const _ fun j => ?_).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hJ) nonneg)
    by_cases e : y j = y₀
    · exact (Law.pr_eq_zero _ fun _ h => h.1 e).trans_le nonneg
    · exact (Law.pr_mono _ fun _ h => h.2).trans (universal _ _ e)
  -- The true election, which has the index `none`, is analyzed jointly with the tampered ones.
  refine elections.uniformGiven hL (J := Option J) (by rw [Fintype.card_option]; omega) (·.elim i₀ i) (·.elim y₀ y)
    none hy₀.1 ((Law.pr_or_le _ _ _).trans (add_le_add (menus y₀ hy₀.2) collisions))
    (fun σ ω => outputFor f Samp hash (X i₀ ω) y₀ (σ none))
    (fun σ ω j => outputFor f Samp hash (X (i j) ω) (y j) (σ (some j)))
    fun σ works F hF => worksFor_of_cond fun likely => ?_
  have good : GoodSeed f (μ.cond F) X i₀ τ (2⁻¹ ^ (2 * L)) (Samp y₀ (σ none)) :=
    not_not.1 fun bad => works (.inl ⟨F, hF, likely, bad⟩)
  -- Each tampered evaluation has another source or other advice.
  refine good _ J i _ _ hJ fun j e => ?_
  obtain ⟨same_source, same_advice⟩ := Prod.mk.inj e
  obtain ⟨same_result, same_hash⟩ :=
    Prod.mk.inj ((Fin.appendEquiv m m).injective (a₁ := (_, _)) (a₂ := (_, _)) same_advice)
  exact works (.inr ⟨j, fun same_y => changed j (by rw [same_source, same_y]), same_result ▸ same_hash⟩)

end TwoSource
