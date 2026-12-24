import PlainMinRank.Rules.Regime
import PlainMinRank.Definitions.Primitives

/-!
# The parts of a garbling (Section 8.2)

Garbling takes a hinting circuit, a distribution for its inputs, and a distribution for its gates. All samples may share a
*common public part*: a random variable `σ` with a list `P` of public elements. With that addition, one lemma covers both
Lemma 8.5 and its second proof in Lemma 15.4.
-/

noncomputable section
namespace PlainMinRank
open Complexity Cryptography

/-- What an attacker sees of a hinting circuit, as an element of a vector space. -/
def XorAndCircuit.view {M g k : ℕ} (C : XorAndCircuit M g k) (u : Str M) :=
  (C.withLabels u).map fun x => ((x.1.gate, x.1.hidden, x.1.label), x.2)

/-- There is a hinting circuit with `M` inputs, `g` gates and labels of `k` bits (Definition 6.5(c)). -/
def Tests.Hint (𝒟 : Tests) (ε : ℝ) (M g k : ℕ) : Prop :=
  ∃ P : F2 → Law (Str M × XorAndCircuit M g k), (∀ τ, ∀ x ∈ (P τ).support, x.2.hidden.eval x.1 (x.2.value x.1) = τ) ∧
    𝒟.Near ε ((P 0).bind fun x => x.2.view x.1) ((P 1).bind fun x => x.2.view x.1)

/-- There are hinting circuits with at most `q` inputs and `q ^ g` gates, for labels of `q ^ k` bits. -/
def HasHints (l : Filter Scale) (g k : ℕ) : Prop :=
  ∀ᶠ s in l, ∃ M ≤ s.q, ∃ gates ≤ s.q ^ g, s.tests.Hint s.ε M gates (s.q ^ k)

variable {Ω₀ A K K' V V₁ V₂ : Type} [AddCommGroup A] [Fintype K] [Fintype K'] [AddCommGroup V] [Module F2 V] [Finite V]
  [AddCommGroup V₁] [AddCommGroup V₂] [Finite V₁] [Finite V₂]

/-- There is an **input distribution** with `k` public elements `Z` of its own, whose noise `E` has the given law. -/
def Tests.HasInput (𝒟 : Tests) (ε : ℝ) (μ₀ : Law Ω₀) (σ : Ω₀ → A) (P : Ω₀ → K → V) (k : ℕ) (noise : Ω₀ → Law V) : Prop :=
  ∃ (Ω : Type) (μ : Law Ω) (Z : Ω₀ → Ω → Fin k → V) (Z₀ E : Ω₀ → Ω → V) (ψ : Ω → Str k),
    (∀ ω, AffineIn σ fun x => (Z x ω, Z₀ x ω, E x ω)) ∧
    (∀ x ω, Z₀ x ω + codeword (Z x ω) (ψ ω) + E x ω ∈ code (P x)) ∧
    (∀ x, μ.map (E x) = noise x) ∧
    𝒟.Pseudorandom ε (μ₀.prod μ) (fun p => (σ p.1, Z p.1 p.2)) fun p => Z₀ p.1 p.2

/-- There is a **gate distribution** for the bilinear map `B`, whose own public elements `Ξ` have the law `ρ`. -/
def Tests.HasGate (𝒟 : Tests) (ε : ℝ) (μ₀ : Law Ω₀) (σ : Ω₀ → A) (P : Ω₀ → K → V) (B : V₁ →+ V₂ →+ V)
    (ρ : Law (K' → V)) : Prop :=
  ∃ (Ω : Type) (μ : Law Ω) (Ξ : Ω → K' → V) (Y : Ω₀ → Ω → V) (α : Ω₀ → Ω → V₁) (β : Ω₀ → Ω → V₂),
    (∀ ω, AffineIn σ fun x => (Y x ω, α x ω, β x ω, B (α x ω) (β x ω))) ∧
    (∀ x ω, ∃ s, Y x ω + codeword (Ξ ω) s + B (α x ω) (β x ω) ∈ code (P x)) ∧
    μ.map Ξ = ρ ∧
    𝒟.Pseudorandom ε (μ₀.prod μ) (fun p => (σ p.1, Ξ p.2)) fun p => Y p.1 p.2

/-- The noise of a garbled instance: that of `M` input samples, and a product of uniform factors for each of `G` gates. -/
def garbledNoise (M G : ℕ) (ν : Law V) (B : V₁ →+ V₂ →+ V) : Law V :=
  plus (sumOf M ν) (sumOf G (law fun f : V₁ × V₂ => B f.1 f.2))

end PlainMinRank
