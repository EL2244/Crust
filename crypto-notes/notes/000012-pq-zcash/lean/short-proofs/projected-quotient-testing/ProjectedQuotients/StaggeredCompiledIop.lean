import ProjectedQuotients.CompilerDefinitions
import ProjectedQuotients.StaggeredTestDefinitions
/-! # The compiled IOP with the staggered test -/
open Polynomial Finset Module
open scoped Classical NNReal
namespace ProjQuotientTest
open PolyMultLevels (Proto)
variable {B K W ι Out St Or : Type} [Field B] [Fintype B] [Field K] [Algebra B K] [Fintype K] [Fintype W]
  [Fintype ι] {R' : Out → Type} [∀ o, AddCommGroup (R' o)] [∀ o, Module B (R' o)] [∀ o, Module B[X] (R' o)]
  [∀ o, IsScalarTower B B[X] (R' o)] [∀ o, Finite (R' o)]

/-- After `g₁` and the statement: `Π`; `γ₂`; `g₂`. A column agrees if both responses agree. -/
noncomputable def openingStaggered (d : ℕ) (x : ι → B) (U : ι → W → B) (E : Ends W R') (π : Proto Out) (εγ₂ : ℝ≥0)
    (ξ : K) (ψ : W → K) (v γ₀ : K) (g₁ : degreeLT B d) (st : St) : Proto (State B W ι St) :=
  π.bind fun o' =>
  .coin εγ₂ ((AEval B K ξ × R' o') × ((∅ : Finset W) → B) →ₗ[B] Fin 1 → B) fun γ₂ =>
  .send (Fin 1 → degreeLT B d) fun g₂ =>
  .done ⟨st, E.ok o', x,
    {p | Agrees1 x U ξ ψ v γ₀ g₁ p ∧
      Agrees d x U ∅ (fun i => (AEval.of B K ξ (ψ i), E.ψ o' i)) (AEval.of B K ξ v, E.v o') γ₂ g₂ p},
    NS d x U ∅ (fun i => (AEval.of B K ξ (ψ i), E.ψ o' i)) (AEval.of B K ξ v, E.v o')⟩

/-- Oracle; sample `(ξ, ψ)`; `v`; `γ₀`; `g₁` and the statement; then `openingStaggered`. -/
noncomputable def commitStaggered (d : ℕ) (x : Or → ι → B) (U : Or → ι → W → B) (𝒜 : Finset K) (E : Ends W R')
    (π : 𝒜 × (W → K) → K → K → degreeLT B d → St → Proto Out) (ε₁ εγ₁ εγ₂ : ℝ≥0) : Proto (State B W ι St) :=
  .send Or fun a =>
  .coin ε₁ (𝒜 × (W → K)) fun o =>
  .send K fun v =>
  .coin εγ₁ K fun γ₀ =>
  .send (degreeLT B d × St) fun m =>
  openingStaggered d (x a) (U a) E (π o v γ₀ m.1 m.2) εγ₂ o.1.1 o.2 v γ₀ m.1 m.2
end ProjQuotientTest
