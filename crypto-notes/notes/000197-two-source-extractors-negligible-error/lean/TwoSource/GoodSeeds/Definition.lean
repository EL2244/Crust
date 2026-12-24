import TwoSource.Basic

/-!
# Good seeds

A voter computes `f x seed advice`. Its seed is good if the result looks uniform given the results of a few other
voters, whatever their seeds are.
-/

noncomputable section

namespace TwoSource

variable {Ω ι α Seed Advice β : Type} [Finite β] [Nonempty β]

/-- **Definition 9.4.** The seed is `(u, ε)`-good for `X i`: with any advice, the output on `X i` is `ε`-close to
uniform given `u` other outputs, each of which has another variable or other advice, and any seed. -/
def GoodSeed (f : α → Seed → Advice → β) (μ : Law Ω) (X : ι → Ω → α) (i : ι) (u : ℕ) (ε : ℝ) (seed : Seed) : Prop :=
  ∀ (a : Advice) (J : Type) [Fintype J] (i' : J → ι) (seed' : J → Seed) (a' : J → Advice),
    Fintype.card J ≤ u → (∀ j, (i' j, a' j) ≠ (i, a)) →
      μ.UniformGiven (fun ω => f (X i ω) seed a) (fun ω j => f (X (i' j) ω) (seed' j) (a' j)) ε

/-- The property in **Lemma 9.5**. Among at most `u + 1` variables, let `X i` have min-entropy `k` and never equal
another. Then all but an `ε` fraction of the seeds are `(u, ε)`-good for it. -/
def MostSeedsGood [Finite Seed] [Nonempty Seed] (f : α → Seed → Advice → β) (k u : ℕ) (ε : ℝ) : Prop :=
  ∀ (Ω ι : Type) [Fintype ι] (μ : Law Ω) (X : ι → Ω → α) (i : ι),
    Fintype.card ι ≤ u + 1 → μ.IsSource (X i) k → (∀ ω ∈ μ.support, ∀ j, X j ω = X i ω → j = i) →
      ((unif Seed).pr fun seed => ¬GoodSeed f μ X i u ε seed) ≤ ε

theorem GoodSeed.mono {f : α → Seed → Advice → β} {μ : Law Ω} {X : ι → Ω → α} {i : ι} {u : ℕ} {ε δ : ℝ} {seed : Seed}
    (h : GoodSeed f μ X i u ε seed) (le : ε ≤ δ) : GoodSeed f μ X i u δ seed := by
  intro a J _ i' seed' a' few other
  exact (h a J i' seed' a' few other).mono le

theorem MostSeedsGood.mono [Finite Seed] [Nonempty Seed] {f : α → Seed → Advice → β} {k u : ℕ} {ε δ : ℝ}
    (h : MostSeedsGood f k u ε) (le : ε ≤ δ) : MostSeedsGood f k u δ := by
  intro Ω ι _ μ X i card source distinct
  refine le_trans (Law.pr_mono _ ?_) ((h Ω ι μ X i card source distinct).trans le)
  exact fun _ bad good => bad (GoodSeed.mono good le)

end TwoSource
