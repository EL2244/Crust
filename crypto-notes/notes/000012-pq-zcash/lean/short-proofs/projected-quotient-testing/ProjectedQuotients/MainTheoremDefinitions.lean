import ProjectedQuotients.SampleLawDefinitions
/-! # Definitions for the main theorem, written out without modules -/
open Polynomial Finset
open scoped Classical
namespace ProjQuotientTest

/-- `K° = {ξ : B(ξ) = K}`. -/
noncomputable def gens (B K : Type) [Field B] [Field K] [Algebra B K] [Fintype K] : Finset K :=
  {ξ | IntermediateField.adjoin B {ξ} = ⊤}

variable {B K W : Type} [Field B] [Field K] [Algebra B K] [Fintype W] {Dom : Finset B} (k : ℕ)
  (U : Dom → W → B) (ξ : K) (ψ : W → K) (v : K) {M : B[X]} (ψ' : W → AdjoinRoot M) (v' : AdjoinRoot M)

/-- The linear system at the points `S`, in the unknowns `(D, P)`: degrees, `D U = P` on `S`, both claims. -/
def Solves (S : Finset Dom) (D : B[X]) (P : W → B[X]) : Prop :=
  D.degree < (#S - (k - 1) : ℕ) ∧ (∀ i, (P i).degree < #S) ∧ (∀ x ∈ S, ∀ i, D.eval x.1 * U x i = (P i).eval x.1) ∧
    ∑ i, ψ i * aeval ξ (P i) = aeval ξ D * v ∧ ∑ i, ψ' i * .mk M (P i) = .mk M D * v'

/-- If polynomials of degree below `k - 1` equal `γ` of the two quotients at `A` points, then the linear
system there has a nonzero solution and every solution is a multiple of the named `(D, P)`, which has no
common factor; `P/D` equals `U` on at least `A - r` of the points, `deg D < c'`, `deg P < k - 1 + c'`, and
`∑ ψ'_i P_i = D v'`. -/
def Finds (As r c' : ℕ) (φs : Option (B[X] × (W → B[X]))) (γ : K × AdjoinRoot M →ₗ[B] Fin 2 → B) : Prop :=
  ∀ (g : Fin 2 → B[X]) (S : Finset Dom), (∀ a, (g a).degree < (k - 1 : ℕ)) → #S = As →
    (∀ x ∈ S, ∀ a, (g a).eval x.1 = γ ((∑ i, U x i • ψ i - v) / (algebraMap B K x - ξ),
      (∑ i, U x i • ψ' i - v') * Ring.inverse (.of M x - .root M)) a) →
    ∃ D P, φs = some (D, P) ∧ IsFrac (D, P) ∧
      (∃ D₁ P₁, D₁ ≠ 0 ∧ Solves k U ξ ψ v ψ' v' S D₁ P₁) ∧
      (∀ D₁ P₁, Solves k U ξ ψ v ψ' v' S D₁ P₁ → ∃ f, D₁ = f * D ∧ ∀ i, P₁ i = f * P i) ∧
      As - r ≤ #{x ∈ S | D.eval x.1 ≠ 0 ∧ ∀ i, U x i = (P i).eval x.1 / D.eval x.1} ∧
      D.degree < c' ∧ (∀ i, (P i).degree < (k - 1 + c' : ℕ)) ∧ ∑ i, ψ' i * .mk M (P i) = .mk M D * v'
end ProjQuotientTest
