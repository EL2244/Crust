import Shared.Quantum.Definitions.Mixed

/-! # Distances between states, and entropies

Entropies are in bits. The operator log ρ is written `cfc (Real.logb 2) ρ`: the logarithm is applied to the eigenvalues of `ρ`.
Lean's logarithm of 0 is 0, which gives the usual convention 0 log 0 = 0. -/

noncomputable section
namespace Shared.Quantum
open Matrix
variable {ι κ γ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype γ] [DecidableEq γ]

/-- The trace distance ½‖ρ − σ‖₁. -/
def traceDist (ρ σ : Op ι) : ℝ := (ρ - σ).traceNorm / 2

/-- The fidelity ‖√ρ √σ‖₁. It is not squared: for pure states it is |⟨φ|ψ⟩|. -/
def fidelity (ρ σ : Op ι) : ℝ := (ρ.sqrt * σ.sqrt).traceNorm

/-- The von Neumann entropy −tr(ρ log ρ). -/
def vonNeumannEntropy (ρ : Op ι) : ℝ := -(ρ * cfc (Real.logb 2) ρ).trace.re

/-- The conditional entropy S(A|B) of a state of A × B. -/
def conditionalEntropy (ρ : Op (ι × κ)) : ℝ := vonNeumannEntropy ρ - vonNeumannEntropy (traceLeft ρ)

/-- The mutual information I(A;B) of a state of A × B. -/
def mutualInformation (ρ : Op (ι × κ)) : ℝ :=
  vonNeumannEntropy (traceRight ρ) + vonNeumannEntropy (traceLeft ρ) - vonNeumannEntropy ρ

/-- The conditional mutual information I(A;B|C) = S(A|C) − S(A|BC) of a state of A × (B × C). -/
def conditionalMutualInformation (ρ : Op (ι × κ × γ)) : ℝ :=
  conditionalEntropy (onRight traceLeft ρ) - conditionalEntropy ρ

/-- The support of `ρ` lies in that of `σ`. -/
def SupportedOn (ρ σ : Op ι) : Prop := ∀ v, σ *ᵥ v = 0 → ρ *ᵥ v = 0

/-- The relative entropy tr ρ(log ρ − log σ). This is its value only if `SupportedOn ρ σ`; otherwise the true value is
infinite. -/
def relativeEntropy (ρ σ : Op ι) : ℝ := (ρ * (cfc (Real.logb 2) ρ - cfc (Real.logb 2) σ)).trace.re

end Shared.Quantum
