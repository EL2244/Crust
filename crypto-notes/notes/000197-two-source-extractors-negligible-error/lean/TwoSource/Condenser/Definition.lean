import TwoSource.Approximation

/-!
# What the extractors need from the elections (Section 7.3)
-/

noncomputable section

namespace TwoSource

variable {Ω ι α β : Type} {m : ℕ}

/-- On the sources `X i`, the elections `Cond` are fair enough unless the second input is in `B`, and their results
are built from the family `𝓕`, which does not depend on the second input. -/
structure FairAndSimple (Cond : α → β → BitString m) (u L : ℕ) (μ : Law Ω) (X : ι → Ω → α)
    (B : Finset β) (𝓕 : Finset (Ω → Prop)) : Prop where
  card_bad : B.card ≤ 2 ^ L
  card_family : 𝓕.card ≤ 2 ^ L
  /-- No result is more than twice as likely as it should be. -/
  fair : ∀ i, ∀ y ∉ B, ∀ σ, (μ.pr fun ω => Cond (X i ω) y = σ) ≤ 2 * 2⁻¹ ^ m
  /-- Each joint result on up to `u` inputs is extremely close to a short signed sum of members of `𝓕`. -/
  simple : ∀ (J : Type) [Fintype J] (i : J → ι) (y : J → β) (σ : J → BitString m), Fintype.card J ≤ u →
    Approximated μ 𝓕 (indicator fun ω => ∀ j, Cond (X (i j) ω) (y j) = σ j) (2 ^ L) (2⁻¹ ^ (2 * (u * m)))

/-- The property in **Proposition 7.5**: the elections are fair and simple on any `u` jointly distributed sources of
min-entropy `L`, no two of which are ever equal. -/
def IsSimpleCondenser (Cond : α → β → BitString m) (u L : ℕ) : Prop :=
  ∀ (Ω ι : Type) [Fintype ι] (μ : Law Ω) (X : ι → Ω → α),
    Fintype.card ι ≤ u → (∀ i, μ.IsSource (X i) L) → (∀ ω ∈ μ.support, Function.Injective (X · ω)) →
      ∃ B 𝓕, FairAndSimple Cond u L μ X B 𝓕

end TwoSource
