import LayoutProtocol.ProtocolDefs
/-! Definitions for the six-round variant and for the claim layer. -/
open Polynomial Finset Module
open scoped Classical
namespace ClaimLayer
section Know
variable {F B K W L G V J I V' St Pt Ω : Type} [Field F] [Field B] [Field K] [Algebra F B] [Algebra F K]
  [Algebra B K] [Fintype B] [Fintype K] [Fintype W] [Fintype V] [Fintype J] [Fintype I] [Fintype V']
  [Fintype St] [Fintype Pt] [Fintype Ω] {s dd dl μ k₀ t : ℕ}
  (x : First B K W L G V s dd) (y : Layout F B J μ k₀) (n : Inner F K W J I V' dl)
  (τ : K →ₗ[B] B) (𝓘 : Finset W) (iM : W) (pt : St × Pt ↪ B) (draw : Ω → Coin7 St Pt t)

/-- As Knows, but λ is drawn in round 1 and η is sent with P_1. ε 2 is not used; ε 3, …, ε 7 are as in Knows. -/
def KnowsClaimLayer (As p e : ℕ) (ε : ℕ → ℝ) : Prop :=
  ∀ U : B → W → B, Off (ε 1) fun ((o, l) : Coin1 K V s × (V' → K)) =>
  ∀ η : Rg o.1, ∃ w : W → B[X],
  ∀ P₁ : K[X], Off (ε 3) fun r₁ : {r // r ∉ n.D 0} =>
  ∀ P₂ : K[X], Off (ε 4) fun r₂ : {r // r ∉ n.D 1} =>
  ∀ P₃ : K[X], Off (ε 5) fun r₃ : {r // r ∉ n.D 2} =>
  ∀ v v₀ : K[X], ∃ Y₀ : Theta F K × K × (Fin s → K) → B[X], Off (ε 6) fun c : Coin6 F B K 𝓘 s =>
  ∀ (z : B[X]) (𝒜 : Finset B),
    ε 7 < Pr (fun ω => Checks y n l P₁ P₂ P₃ (r₁, r₂, r₃) v v₀ c.1.1.1 c.1.2.1 z ∧
      Opens pt (draw ω) fun a => a ∈ 𝒜 ∧ Agr x y n τ 𝓘 iM o η (r₁, r₂, r₃) c z a (U a)) →
    n.Wit (y.pp w) ∧
    As ≤ #{a ∈ univ.map pt | a ∈ 𝒜 ∧ Agr x y n τ 𝓘 iM o η (r₁, r₂, r₃) c z a (U a)} ∧
    (∀ T ⊆ univ.map pt, ∀ u : B → W → B, (∀ a ∈ T, Agr x y n τ 𝓘 iM o η (r₁, r₂, r₃) c z a (u a)) →
      #{a ∈ T | u a ≠ U a} + Delta (μ * k₀) p e ≤ #{a ∈ T | u a = U a} → Decodes (μ * k₀) p e T u w) ∧
    z /ₘ y.m c.1.1.1 = Y₀ c.1 + ∑ i : 𝓘, c.2 i • w i

/-- The claim layer, free of rounds 2 to 5: η names at most one φ; for any weights and claims v, v₀ fixed before
the coin of round 6, off a bad set, a z that meets the test and agrees on As columns makes v, v₀ true for pp φ. -/
def Claims (Dom : Finset B) (As p e : ℕ) (ε₁ ε₆ : ℝ) : Prop :=
  ∀ U : B → W → B, Off ε₁ fun o : Coin1 K V s =>
  ∀ η : Rg o.1, ∃ φs : Option (Vec B W), (∀ φ ∈ φs, Named (AdjoinRoot.root _) (x.ψ o) η (μ * k₀) p φ) ∧
  ∀ (γ γ0 : W → J → K) (v v₀ : K[X]), Off ε₆ fun c : Coin6 F B K 𝓘 s =>
  let m := y.m c.1.1.1
  let R' := y.R' 𝓘 iM (γ + c.1.2.1 • γ0) c.1.1.1 c.2
  let π := piOf τ o.1 c.1.2.2
  ∀ z : B[X], z.degree < (μ * k₀ + finrank F K * μ : ℕ) →
    As ≤ #{a ∈ Dom | Agrees (AdjoinRoot.root _) (x.ψ o) η m R' π z a (U a)} →
    ∃ φ ∈ φs, φ.1 * z = zOf (AdjoinRoot.root _) (x.ψ o) η m R' π φ ∧
      #{a ∈ Dom | Agrees (AdjoinRoot.root _) (x.ψ o) η m R' π z a (U a) ∧ ¬ Fitted φ a (U a)} < e ∧
      (v.degree < k₀ → v₀.degree < k₀ → aeval c.1.1.1 (y.rd z) = (v + C c.1.2.1 * v₀).eval c.1.1.1 →
        v = comb γ (y.pp fun i => φ.2 i / φ.1) ∧ v₀ = comb γ0 (y.pp fun i => φ.2 i / φ.1))
end Know

/-- L = ⌊ℓ(a - k')/(a² - ℓk')⌋. -/
def listL (ℓ a k' : ℕ) : ℕ := ℓ * (a - k') / (a ^ 2 - ℓ * k')
end ClaimLayer
