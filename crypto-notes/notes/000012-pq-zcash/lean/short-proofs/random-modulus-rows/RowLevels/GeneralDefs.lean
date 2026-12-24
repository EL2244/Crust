import PolyMultipliers.ProtocolDefinitions
import LayoutProtocol.ClaimLayerDefs
/-! Definitions for the general statements. The page's y, M, r, j_0, a and K° are η, Mod, mm, e, R' and Theta in the
imported definitions. As on the page, c = [K:B] and β = [B:B₀]. -/
open Polynomial Finset Module
open scoped Classical
namespace RandModGeneral
open ClaimLayer
open PolyMultLevels (Split Table)

/-- The law of m, as the image of a uniform θ: monic of degree δ, factors of degree divisible by c, distinct
values coprime, each value of probability at most γ. -/
structure Family {B Θ : Type} [Field B] [Fintype Θ] (m : Θ → B[X]) (δ c : ℕ) (γ : ℝ) : Prop where
  monic : ∀ θ, (m θ).Monic
  deg : ∀ θ, (m θ).natDegree = δ
  fac : ∀ θ p, Irreducible p → p ∣ m θ → c ∣ p.natDegree
  cop : ∀ θ θ', m θ ≠ m θ' → IsCoprime (m θ) (m θ')
  mass : ∀ θ, Pr (fun θ' => m θ' = m θ) ≤ γ

/-- ε_2, ε_-, ε_+. -/
noncomputable def eps2 (Q n d As r : ℕ) (ε' : ℝ) : ℝ := bb n d As (r + 1) / (Q : ℝ) ^ (r + 1) + ε'
noncomputable def epsM (Q n j₀ : ℕ) : ℝ := n.choose j₀ / (Q : ℝ) ^ j₀
noncomputable def epsP (q d δ As r c : ℕ) (γ : ℝ) : ℝ := 1 / q + γ * badCls d δ As r c

variable {B₀ B I W Ω : Type} [Field B₀] [Field B] [Algebra B₀ B] [Fintype I] [Fintype Ω] {μ : ℕ}
/-- The array of the rows w: components modulo Y^H. -/
noncomputable def arr (σ : Split B₀ B I μ) (H : ℕ) (w : W → B[X]) : Table B₀ (W × I) H := fun j =>
  ⟨σ.cmp (w j.1) j.2 %ₘ X ^ H, mem_degreeLT.2 ((degree_modByMonic_lt _ (monic_X_pow H)).trans_eq (degree_X_pow H))⟩

/-- The last coin names points of the domain, which all fall in a fixed set of fewer than As with chance ≤ cov. -/
def Cov (Dom : Finset B) (pos : Ω → Finset B) (As : ℕ) (cov : ℝ) : Prop :=
  (∀ ω, pos ω ⊆ Dom) ∧ ∀ S : Finset B, #S < As → Pr (fun ω => pos ω ⊆ S) ≤ cov

/-- The end of a transcript; ok are the clear checks, agr is the test at a column, wit says that the array
of w is a witness. For EVERY set 𝒜, density above cov gives ok and As agreeing columns of 𝒜; and ok with As true
agreeing columns gives wit, and w from any agreeing columns among which true ones lead by Δ = k + 2(p + j_0 - 1) + 1. -/
def Ends (Dom : Finset B) (pos : Ω → Finset B) (U : B → W → B) (k p j₀ As : ℕ) (cov : ℝ) (ok : Prop)
    (agr : B → (W → B) → Prop) (w : W → B[X]) (wit : Prop) : Prop :=
  (∀ 𝒜 : Finset B, cov < Pr (fun ω => ok ∧ ∀ a ∈ pos ω, a ∈ 𝒜 ∧ agr a (U a)) →
    ok ∧ As ≤ #{a ∈ Dom | a ∈ 𝒜 ∧ agr a (U a)}) ∧
  (ok → As ≤ #{a ∈ Dom | agr a (U a)} → wit ∧ ∀ T ⊆ Dom, ∀ u : B → W → B, (∀ a ∈ T, agr a (u a)) →
    #{a ∈ T | u a ≠ U a} + Delta k p j₀ ≤ #{a ∈ T | u a = U a} → Decodes k p j₀ T u w)

/-- A view (y, z, columns on T) that has the degree, the residue of z modulo m and the columns of the rows
outside group 0 that f gives, and meets the tests on T. -/
def Tests {K L G V : Type} [Field K] [Algebra B K] [Fintype W] {s dd : ℕ} (x : First B K W L G V s dd)
    (o : Coin1 K V s) (m : B[X]) (a : W → B[X]) (π : Rg o.1 →ₗ[B] B) (k : ℕ) (T : Finset B) (f : W → B[X])
    (v : Rg o.1 × B[X] × (T → W → B)) : Prop :=
  v.2.1.degree < (k + m.natDegree : ℕ) ∧ m ∣ v.2.1 - ∑ i, a i * f i ∧
    (∀ b i, (x.num i).1 ≠ none → v.2.2 b i = (f i).eval b.1) ∧
    ∀ b : T, Agrees (AdjoinRoot.root _) (x.ψ o) v.1 m a π v.2.1 b (v.2.2 b)
end RandModGeneral
