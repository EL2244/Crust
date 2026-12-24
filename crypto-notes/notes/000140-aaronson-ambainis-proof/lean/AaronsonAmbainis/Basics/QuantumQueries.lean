import AaronsonAmbainis.Basics.Degree
import Shared.Quantum.Queries.PolynomialMethod

/-! # Acceptance probabilities are bounded polynomials

A query has degree one, so the polynomial method of Beals, Buhrman, Cleve, Mosca and de Wolf applies. -/

noncomputable section
namespace AaronsonAmbainis
open Matrix Shared.Quantum
open scoped Kronecker

variable {Ω : ProductSpace} (O : QuantumAccess Ω)

theorem QuantumAccess.oracle_isUnitary (x : Ω) : IsUnitary (O.oracle x) :=
  isIsometry_controlled fun i => O.gate_isUnitary i (x i)

theorem QuantumAccess.oracle_mulVec {W : Type} [Fintype W] [DecidableEq W] (x : Ω) (ψ : Ket (O.Query × W))
    (r : O.Query × W) :
    (O.oracle x ⊗ₖ (1 : Op W) *ᵥ ψ) r = ∑ y, O.gate r.1.1 (x r.1.1) r.1.2 y * ψ ((r.1.1, y), r.2) := by
  rw [kronecker_one_mulVec, oracle, controlled_mulVec]
  rfl

theorem QuantumAccess.degree_oracle : DegreeAtMost 1 O.oracle := degreeIn_controlled _ O.gate

variable (A : QueryAlgorithm O.Query Bool)

/-- The acceptance probability of an algorithm with `T` queries has degree at most `2 T`. -/
theorem degree_acceptance : DegreeAtMost (2 * A.queries) fun x => A.acceptance (O.oracle x) :=
  A.degreeIn_prob O.degree_oracle _

theorem acceptance_mem (x : Ω) : A.acceptance (O.oracle x) ∈ Set.Icc 0 1 :=
  ⟨A.prob_nonneg _ _, A.prob_le_one (O.oracle_isUnitary x) _⟩

end AaronsonAmbainis
