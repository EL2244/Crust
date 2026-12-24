import Shared.Complexity.Definitions.Encoding
import Shared.ProofSystems.CNF

/-! # Quantified Boolean formulas -/

noncomputable section

namespace Complexity

/-- `Q₀ x₀ Q₁ x₁ …, p [x₀, x₁, …]`, for a list of quantifiers in which `true` stands for `∀` and `false` for `∃`. -/
def Quantified : List Bool → (List Bool → Prop) → Prop
  | [], p => p []
  | true :: q, p => ∀ b, Quantified q fun x => p (b :: x)
  | false :: q, p => ∃ b, Quantified q fun x => p (b :: x)

/-- The true quantified Boolean formulas. A formula is a list of quantifiers, which bind the variables `0, 1, …` in this
order, followed by a CNF. A variable without a quantifier is false. -/
def TQBF : Set (List Bool × ProofSystems.CNF ℕ) := {F | Quantified F.1 fun x => F.2.Holds fun i => x.getD i false}

end Complexity
