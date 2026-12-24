import Shared.ProofSystems.Frege
/-!
# The language of a Frege system, and implicational completeness
-/
namespace ProofSystems.Frege
variable {V : Type}

inductive Connective
  | const (b : Bool) | not | and | or | imp
  deriving DecidableEq

/-- The formula uses only connectives from `basis`. -/
def Formula.Over (basis : List Connective) : Formula V → Prop
  | .var _ => True
  | .const b => .const b ∈ basis
  | .not A => .not ∈ basis ∧ A.Over basis
  | .and A B => .and ∈ basis ∧ A.Over basis ∧ B.Over basis
  | .or A B => .or ∈ basis ∧ A.Over basis ∧ B.Over basis
  | .imp A B => .imp ∈ basis ∧ A.Over basis ∧ B.Over basis

/-- `F` is a Frege system for these connectives in the sense of Cook and Reckhow: its rules are written with them, and
within that language it derives every formula from any formulas that entail it. The connectives include ¬ and ∨, so that
the language can express clauses. -/
structure System.Complete (F : System) (basis : List Connective) : Prop where
  not_mem : .not ∈ basis
  or_mem : .or ∈ basis
  rules_over : ∀ r ∈ F, ∀ A ∈ r.conclusion :: r.premises, A.Over basis
  derives : ∀ (Γ : List (Formula Nat)) (A : Formula Nat), (∀ B ∈ A :: Γ, B.Over basis) → Entails Γ A →
    ∃ lines, Derivation (F.Infers (· ∈ Γ)) lines ∧ A ∈ lines ∧ ∀ B ∈ lines, B.Over basis

end ProofSystems.Frege
