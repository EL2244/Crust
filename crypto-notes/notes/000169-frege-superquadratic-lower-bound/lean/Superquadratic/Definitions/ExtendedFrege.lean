import Superquadratic.Definitions.Tseitin
/-!
# Extended Frege proofs

These are needed only for the upper bounds of Section 5.
-/
namespace Superquadratic
open ProofSystems.Frege

/-- The lines, newest first, of a derivation on the way to `goal` that may use Cook and Reckhow's extension rule. -/
inductive ExtendedDerivation (F : System) (goal : Formula ℕ) : List (Formula ℕ) → Prop
  | nil : ExtendedDerivation F goal []
  /-- A line follows from earlier lines by a rule of F. -/
  | infer {earlier premises line} : ExtendedDerivation F goal earlier →
      F.Infers (fun _ => False) premises line → premises ⊆ earlier → ExtendedDerivation F goal (line :: earlier)
  /-- A variable that occurs neither in the goal, nor in A, nor in an earlier line becomes a name for A. -/
  | name {earlier} (v : ℕ) (A : Formula ℕ) : ExtendedDerivation F goal earlier →
      (∀ B ∈ goal :: A :: earlier, v ∉ B.vars) → ExtendedDerivation F goal (iff (.var v) A :: earlier)

def ExtendedProof (F : System) (A : Formula ℕ) (lines : List (Formula ℕ)) : Prop :=
  ExtendedDerivation F A lines ∧ A ∈ lines

end Superquadratic
