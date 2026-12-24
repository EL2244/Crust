import LayoutProtocol.ArithmetisationDefs
/-! Knows for the verifier. -/
open Polynomial Finset Module
open scoped Classical
namespace ClaimLayer
variable {F B K W L G V J I V' St Pt Ω : Type} [Field F] [Field B] [Field K] [Algebra F B] [Algebra F K]
  [Algebra B K] [IsScalarTower F B K] [Fintype F] [Fintype B] [Fintype K] [Fintype W] [Fintype L] [Fintype V]
  [Fintype J] [Fintype I] [Fintype V'] [Fintype St] [Fintype Pt] [Fintype Ω] {s dd dl μ k₀ t : ℕ}
  (x : First B K W L G V s dd) (y : Layout F B J μ k₀) (n : Inner F K W J I V' dl)
  (τ : K →ₗ[B] B) (𝓘 : Finset W) (iM : W) (pt : St × Pt ↪ B) (draw : Ω → Coin7 St Pt t)
  (Xt N : K[X]) (Ys : Fin s → B[X])
/-- The test on raw coins: c.1.2.2 is (S_j). -/
def ST (o : Coin1 K V s) (η : K[X]) (r : K × K × K) (c : Coin6 F B K 𝓘 s) (z : B[X]) (a : B) (u : W → B) : Prop :=
  SpecTest x o τ N (grad Ys c.1.2.2) η (y.m c.1.1.1) (y.R' 𝓘 iM (n.γ r + c.1.2.1 • n.γ0 r) c.1.1.1 c.2) z a u
/-- Knows for the verifier on raw messages: raw M_j, raw S_j, η as s words, unshifted test. -/
def KnowsS (As p e : ℕ) (ε : ℕ → ℝ) : Prop :=
  ∀ U : B → W → B, Off (ε 1) fun o' : Coin1 K V s => ∃ o : Coin1 K V s, Mod o.1 = Xt + grad x.Xb o'.1 ∧ o.2 = o'.2 ∧
  ∀ η : K[X], η.degree < s → ∃ w : W → B[X], Off (ε 2) fun l : V' → K =>
  ∀ P₁ : K[X], Off (ε 3) fun r₁ : {r // r ∉ n.D 0} =>
  ∀ P₂ : K[X], Off (ε 4) fun r₂ : {r // r ∉ n.D 1} =>
  ∀ P₃ : K[X], Off (ε 5) fun r₃ : {r // r ∉ n.D 2} =>
  ∀ v v₀ : K[X], ∃ Y₀ : Theta F K × K × (Fin s → K) → B[X], Off (ε 6) fun c : Coin6 F B K 𝓘 s =>
  ∀ (z : B[X]) (𝒜 : Finset B),
    ε 7 < Pr (fun ω => Checks y n l P₁ P₂ P₃ (r₁, r₂, r₃) v v₀ c.1.1.1 c.1.2.1 z ∧
      Opens pt (draw ω) fun a => a ∈ 𝒜 ∧ ST x y n τ 𝓘 iM N Ys o η (r₁, r₂, r₃) c z a (U a)) →
    n.Wit (y.pp w) ∧
    As ≤ #{a ∈ univ.map pt | a ∈ 𝒜 ∧ ST x y n τ 𝓘 iM N Ys o η (r₁, r₂, r₃) c z a (U a)} ∧
    (∀ T ⊆ univ.map pt, ∀ u : B → W → B, (∀ a ∈ T, ST x y n τ 𝓘 iM N Ys o η (r₁, r₂, r₃) c z a (u a)) →
      #{a ∈ T | u a ≠ U a} + Delta (μ * k₀) p e ≤ #{a ∈ T | u a = U a} → Decodes (μ * k₀) p e T u w) ∧
    z /ₘ y.m c.1.1.1 = Y₀ c.1 + ∑ i : 𝓘, c.2 i • w i

end ClaimLayer
