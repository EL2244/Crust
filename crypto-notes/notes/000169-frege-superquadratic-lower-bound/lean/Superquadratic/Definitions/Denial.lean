import Mathlib
import Shared.ProofSystems.Frege.Basic
/-!
# What the lower bound uses of Tseitin's encoding

The paper leaves open how exactly a constraint is written as a formula. Write each with at most r symbols and only its own
variables, and encode it with clauses of at most three literals. The resulting 3-DNF has the property defined here, where
`meaning` sends each variable to the subformula that it names.
-/
namespace Superquadratic
open ProofSystems.Frege

/-- No disjunct of A is larger than a conjunction of three literals. Once each variable is replaced by a formula of size
at most r, every disjunct contradicts one constraint and has only variables of that constraint. -/
def Denies {V : Type} (A : Formula ℕ) (constraints : List (Formula V)) (r : ℕ) : Prop :=
  ∃ meaning : ℕ → Formula V, (∀ v, (meaning v).size ≤ r) ∧ ∀ D ∈ A.disjuncts, D.size ≤ 8 ∧
    ∃ C ∈ constraints, (D.subst meaning).vars ⊆ C.vars ∧ ∀ x, C.eval x = true → (D.subst meaning).eval x = false

end Superquadratic
