import MinRankToLPN.Definitions
import PlainMinRank.Rules.Regime

/-!
# Conventions of the proof

We use the language of *Encryption from plain MinRank*. `𝒟.Near ε μ ν` says that the attackers `𝒟` cannot tell `μ` from `ν`, even
after an affine map. All sizes are constant powers of one large number `s.q`, and `∀ᶠ s in l, s.tests.Near s.ε μ ν` is the paper's
`μ ≈ ν`. Real circuits appear only at the very end.
-/

noncomputable section
namespace MinRankToLPN
open PlainMinRank Filter

/-- The standing assumption (Support-learning) of Section 8.2: the problem is hard in every shape that has enough public
matrices, with a margin `q`. -/
def SupportLearningIsHard (l : Filter Scale) : Prop :=
  ∀ F : ℕ, ∀ᶠ s in l, ∀ m b K r v : ℕ, m ≤ s.q ^ F → b ≤ s.q ^ F → K ≤ s.q ^ F → v ≤ s.q ^ F → s.q ≤ r → 2 * r ≤ m →
    s.q * m * v ≤ K * r → s.q * m * b ≤ K * r ^ 2 → s.tests.Near s.ε (supportLearning m b K r v) (unif _)

/-- The unit of size is replaced by any large enough power of itself. This lets a step work with tiny powers of the new unit. -/
def coarser (l : Filter Scale) : Filter Scale := atTop.bind fun c : ℕ => l.map fun s => ⟨s.tests, s.q ^ c, s.ε⟩

theorem eventually_coarser {l : Filter Scale} {P : Scale → Prop} :
    (∀ᶠ s in coarser l, P s) ↔ ∀ᶠ c : ℕ in atTop, ∀ᶠ s in l, P ⟨s.tests, s.q ^ c, s.ε⟩ := Iff.rfl

/-- The first factor of each of our products is arbitrary. The others are bits, which switch it on or off. -/
def IsBit {R : Type} [Zero R] [One R] (x : R) : Prop := x = 0 ∨ x = 1

end MinRankToLPN
