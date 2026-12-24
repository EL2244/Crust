import Shared.Quantum.Definitions.Mixed
import Shared.Probability.Definitions

/-! # Random states -/

noncomputable section
namespace Shared.Quantum
variable {ι α : Type}

/-- The state `ρ a` for a random `a`, as seen by someone who does not know `a`. -/
def averageState (μ : Law α) (ρ : α → Op ι) : Op ι := ∑ a ∈ μ.support, μ.mass a • ρ a

/-- A probability distribution, as a diagonal state. -/
def classicalState [DecidableEq ι] (μ : Law ι) : Op ι := Matrix.diagonal fun i => (μ.mass i : ℂ)

end Shared.Quantum
