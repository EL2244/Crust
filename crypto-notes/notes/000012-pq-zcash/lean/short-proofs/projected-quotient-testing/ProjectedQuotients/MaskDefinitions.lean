import ProjectedQuotients.CompilerDefinitions
/-! # Definitions for other mask coefficients -/
open Polynomial Finset Module
open scoped Classical NNReal
namespace ProjQuotientTest
open PolyMultLevels (Pr Proto)
variable {B W ι Ω Out St Or : Type} [Field B] [Fintype B] [Fintype W] [Fintype ι] [Fintype Ω]
  {R : Ω → Type} [∀ o, AddCommGroup (R o)] [∀ o, Module B (R o)] [∀ o, Module B[X] (R o)]
  [∀ o, IsScalarTower B B[X] (R o)] [∀ o, Finite (R o)]
  {R' : Out → Type} [∀ o, AddCommGroup (R' o)] [∀ o, Module B (R' o)] [∀ o, Module B[X] (R' o)]
  [∀ o, IsScalarTower B B[X] (R' o)] [∀ o, Finite (R' o)]

/-- `Names`, but `γ` is uniform on `ℛ ⊕ ℛ'` only, the mask values go through ANY linear map `γO` fixed before
`γ`, and the kernel is taken without masks. -/
def NamesM (d : ℕ) (x : ι → B) (U : ι → W → B) (ψ : ∀ o, W → R o) (s As r r₀ c' : ℕ) (O : Finset W)
    (ε₁ εγ : ℝ) : Prop :=
  Pr (fun o => ¬ ∀ v : R o, ∃ φs : Option (Vec B W), (∀ φ ∈ φs, Cand d x U As r φ) ∧
    ∀ (R' : Type) [AddCommGroup R'] [Module B R'] [Module B[X] R'] [IsScalarTower B B[X] R'] [Finite R'],
      Gap B R' c' → ∀ (ψ' : W → R') (v' : R') (γO : (O → B) →ₗ[B] Fin s → B),
      Pr (fun γ : R o × R' →ₗ[B] Fin s → B => ¬ ∀ (g : Fin s → degreeLT B d) (S : Finset ι), Tr x S → #S = As →
        (∀ p ∈ S, Agrees d x U O (fun i => (ψ o i, ψ' i)) (v, v') (γ.coprod γO) g p) →
        ∃ φ ∈ φs, (nrm d φ ≤ r₀ ∧ nrm d φ + #{p ∈ S | ¬ Fits x U φ p} ≤ r) ∧ defect ψ' v' φ = 0 ∧
          NS d x U ∅ (fun i => (ψ o i, ψ' i)) (v, v') S ≠ ⊥ ∧
          ∀ χ ∈ NS d x U ∅ (fun i => (ψ o i, ψ' i)) (v, v') S, ∃ f : B[X], χ = f • φ) ≤ εγ) ≤ ε₁

/-- `commit`, where the run `o'` of `Π` also fixes the map `γO o'` on the mask values. -/
noncomputable def commitM (d s : ℕ) (O : Finset W) (x : Or → ι → B) (U : Or → ι → W → B) (ψ : ∀ o, W → R o)
    (E : Ends W R') (γO : Out → (O → B) →ₗ[B] Fin s → B) (π : ∀ o, R o → St → Proto Out) (ε₁ εγ : ℝ≥0) :
    Proto (State B W ι St) :=
  .send Or fun a =>
  .coin ε₁ Ω fun o =>
  .send (R o × St) fun m =>
  (π o m.1 m.2).bind fun o' =>
  .coin εγ (R o × R' o' →ₗ[B] Fin s → B) fun γ =>
  .send (Fin s → degreeLT B d) fun g =>
  .done ⟨m.2, E.ok o', x a,
    {p | Agrees d (x a) (U a) O (fun i => (ψ o i, E.ψ o' i)) (m.1, E.v o') (γ.coprod (γO o')) g p},
    NS d (x a) (U a) ∅ (fun i => (ψ o i, E.ψ o' i)) (m.1, E.v o')⟩
end ProjQuotientTest
