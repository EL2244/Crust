import DeterminantPCP.Definitions

/-!
# The identity that the verifier checks

The verifier knows nothing about circuits or matrices. It checks that some functions `A` and `G` satisfy `Φ_A = ⟨Z, G⟩` at
every triple `M = (M₁, M₂, M₃)` of points of a vector space, where

  `Φ_A(M) = P₀(M) A(M₁) A(M₂) + P₁(M) A(M₁) + P₂(M) A(M₂) + P₃(M) A(M₃) + P₄(M)`.

The paper has only NAND gates, and so only three of these five terms.
-/

noncomputable section

namespace DeterminantPCP

/-- The blocks at which each of the five terms reads `A`. -/
def term : Fin 5 → Finset (Fin 3) := ![{0, 1}, {0}, {1}, {2}, ∅]

/-- The functions in the identity (3.1) that the verifier computes for itself. -/
structure Identity (F V ρ : Type) : Type where
  P : (Fin 3 → V) → Fin 5 → F
  Z : (Fin 3 → V) → ρ → F

namespace Identity

variable {F V ρ : Type} [Field F] [AddCommGroup V] [Module F V] [Fintype ρ] (I : Identity F V ρ)

/-- The left side of the identity. -/
def Φ (A : V → F) (M : Fin 3 → V) : F := ∑ T, I.P M T * ∏ b ∈ term T, A (M b)

/-- The identity holds at every point. -/
def SolvedBy (A : V → F) (G : (Fin 3 → V) → ρ → F) : Prop := ∀ M, I.Φ A M = I.Z M ⬝ᵥ G M

/-- The verifier's own functions have low degree when each block moves in a direction of `H`. -/
def LowDegree (H : Law V) : Prop :=
  ∀ h : Fin 3 → V, (∀ b, h b ∈ H.support) → DegreeAlong F I.P 3 h ∧ DegreeAlong F I.Z 2 h

/-- There is a solution of the kind that an honest prover has. -/
def HasLowDegreeSolution (H : Law V) : Prop :=
  ∃ A G, I.SolvedBy A G ∧ (∀ h ∈ H.support, DegreeAlong F A 1 h) ∧
    ∀ h : Fin 3 → V, (∀ b, h b ∈ H.support) → DegreeAlong F G 9 h

end Identity

end DeterminantPCP
