import KRW.Statements
import KRW.Logarithmic.EveryInner
import KRW.Logarithmic.SelfComposition
import KRW.Certificates.Classes
import Shared.Complexity.Classes.Advice

/-!
# Any logarithmic loss (Theorems 1.3 and 11.1 to 11.3, Proposition 14.2)

Every reading implies (Self-composition) or (Every-inner). For partial functions these are false. For total functions they turn
a certificate for a statement into a certificate for its negation, so that `coNP ⊆ NP/poly`.
-/

namespace KRW

open Complexity

variable {H H' : Version → Prop}

/-- The hierarchy collapses by Yap's theorem. -/
theorem FalseUnlessCollapse.of_complementable (false_for_partial : ¬ H .mayBePartial)
    (certificates : H .total → ∃ K : ℝ, ∀ᶠ k : ℕ in .atTop, Complementable k (K * k)) : FalseUnlessCollapse H :=
  ⟨false_for_partial, fun h =>
    have inclusion := (certificates h).elim fun _ => coNP_subset_of_complementable
    ⟨inclusion, PH_eq_of_coNP_subset_withAdvice inclusion⟩⟩

theorem FalseUnlessCollapse.of_imp (h : FalseUnlessCollapse H') (imp : ∀ {V}, H V → H' V) : FalseUnlessCollapse H :=
  ⟨mt imp h.1, h.2 ∘ imp⟩

/-- **Theorem 11.3.** -/
theorem composed_with_itself : ComposedWithItself :=
  fun _ => .of_complementable not_selfComposition SelfComposition.complementable

theorem minimum_falseUnlessCollapse (M : Measure) : FalseUnlessCollapse (Minimum M) :=
  .of_complementable not_minimum fun h => h.selfComposition.complementable

theorem everyInner_falseUnlessCollapse (M : Measure) : FalseUnlessCollapse (EveryInner M) := by
  refine .of_complementable (fun h => h.secure.not_everyShortInner (by norm_num) (by norm_num) le_rfl h.short) fun h => ?_
  obtain ⟨δ, hδ, K, certificates⟩ := h.short.complementable h.secure (by norm_num) (by norm_num) le_rfl
  have := complementable_rpow (K := K) one_pos hδ (by rwa [inv_one])
  simp only [Real.rpow_one] at this
  exact ⟨_, this⟩

/-- **Theorems 11.1 and 11.2, with Proposition 11.4.** -/
theorem weaker_hypotheses : WeakerHypotheses := fun M =>
  ⟨minimum_falseUnlessCollapse M, everyInner_falseUnlessCollapse M, (minimum_falseUnlessCollapse M).of_imp Fractions.minimum,
    (everyInner_falseUnlessCollapse M).of_imp RandomOuter.everyInner⟩

/-- **Theorem 1.3.** -/
theorem any_logarithmic_loss : AnyLogarithmicLoss :=
  fun M _ => (minimum_falseUnlessCollapse M).of_imp fun h => h.fractions.minimum

/-- **Proposition 14.2.** The puzzles have `2^O(m^θ)` bits, for a `θ` between `1/2` and `1/a`. -/
theorem larger_losses : LargerLosses := by
  intro M a c h1 h2
  have a0 : 0 < a := one_pos.trans_le h1
  obtain ⟨θ, half, θa⟩ := exists_between (one_div a ▸ one_div_lt_one_div_of_lt a0 h2 : 1 / 2 < a⁻¹)
  have θ0 : 0 < θ := one_half_pos.trans half
  have a1 : a⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
  refine ⟨fun h => (h.secure h1 h2 half).not_everyShortInner θ0 θa a1 (h.short h1), fun h => ?_⟩
  obtain ⟨δ, hδ, K, certificates⟩ := (h.short h1).complementable (h.secure h1 h2 half) θ0 θa a1
  exact circuits_of_complementable h1 (complementable_rpow a0 hδ certificates)

end KRW
