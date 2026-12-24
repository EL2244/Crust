import ProjectedQuotients.StaggeredCompiledIop
import ProjectedQuotients.MaskDefinitions
/-! # The masked and the staggered IOP without their oracle
A run ends in the query coin and in the verifier's state as a function of the rows `U` (one column a point). -/
open Polynomial Finset Module
open scoped Classical NNReal
namespace ProjQuotientTest
open PolyMultLevels (Proto)
variable {B K W Ω Out St : Type} [Field B] [Fintype B] [Field K] [Algebra B K] [Fintype K] [Fintype W] [Fintype Ω]
  {R : Ω → Type} [∀ o, AddCommGroup (R o)] [∀ o, Module B (R o)] [∀ o, Module B[X] (R o)]
  [∀ o, IsScalarTower B B[X] (R o)] [∀ o, Finite (R o)]
  {R' : Out → Type} [∀ o, AddCommGroup (R' o)] [∀ o, Module B (R' o)] [∀ o, Module B[X] (R' o)]
  [∀ o, IsScalarTower B B[X] (R' o)] [∀ o, Finite (R' o)] (Dom : Finset B) (Qs : Type) [Fintype Qs]

/-- `commitM` and the last round. -/
noncomputable def clearM (d s : ℕ) (O : Finset W) (ψ : ∀ o, W → R o) (E : Ends W R')
    (γO : Out → (O → B) →ₗ[B] Fin s → B) (π : ∀ o, R o → St → Proto Out) (ε₁ εγ εq : ℝ≥0) :
    Proto (((Dom → W → B) → State B W Dom St) × Qs) :=
  .coin ε₁ Ω fun o =>
  .send (R o × St) fun m =>
  (π o m.1 m.2).bind fun o' =>
  .coin εγ (R o × R' o' →ₗ[B] Fin s → B) fun γ =>
  .send (Fin s → degreeLT B d) fun g =>
  .coin εq Qs fun q => .done (fun U => ⟨m.2, E.ok o', Subtype.val,
    {p | Agrees d Subtype.val U O (fun i => (ψ o i, E.ψ o' i)) (m.1, E.v o') (γ.coprod (γO o')) g p},
    NS d Subtype.val U ∅ (fun i => (ψ o i, E.ψ o' i)) (m.1, E.v o')⟩, q)

/-- `commitStaggered` and the last round. -/
noncomputable def clearStaggered (d : ℕ) (𝒜 : Finset K) (E : Ends W R')
    (π : 𝒜 × (W → K) → K → K → degreeLT B d → St → Proto Out) (ε₁ εγ₁ εγ₂ εq : ℝ≥0) :
    Proto (((Dom → W → B) → State B W Dom St) × Qs) :=
  .coin ε₁ (𝒜 × (W → K)) fun o =>
  .send K fun v =>
  .coin εγ₁ K fun γ₀ =>
  .send (degreeLT B d × St) fun m =>
  (π o v γ₀ m.1 m.2).bind fun o' =>
  .coin εγ₂ ((AEval B K o.1.1 × R' o') × ((∅ : Finset W) → B) →ₗ[B] Fin 1 → B) fun γ₂ =>
  .send (Fin 1 → degreeLT B d) fun g₂ =>
  .coin εq Qs fun q => .done (fun U => ⟨m.2, E.ok o', Subtype.val,
    {p | Agrees1 Subtype.val U o.1.1 o.2 v γ₀ m.1 p ∧ Agrees d Subtype.val U ∅
      (fun i => (AEval.of B K o.1.1 (o.2 i), E.ψ o' i)) (AEval.of B K o.1.1 v, E.v o') γ₂ g₂ p},
    NS d Subtype.val U ∅ (fun i => (AEval.of B K o.1.1 (o.2 i), E.ψ o' i)) (AEval.of B K o.1.1 v, E.v o')⟩, q)
end ProjQuotientTest
