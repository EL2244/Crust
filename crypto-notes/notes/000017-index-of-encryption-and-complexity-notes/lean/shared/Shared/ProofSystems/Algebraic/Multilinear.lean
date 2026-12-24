import Shared.Algebra.MvPolynomial.Defs
import Shared.ProofSystems.CNF
/-!
# Multilinear polynomial calculus

Modulo the Boolean axioms, a polynomial is a function on the cube, and its degree is that of its multilinear form. This is
polynomial calculus for those functions.
-/
noncomputable section
namespace ProofSystems
variable {V : Type} (K : Type) [Field K]

open Classical in
/-- The function that is 1 where the clause is false and 0 where it is true. -/
def Clause.falsity (A : Clause V) : (V → Bool) → K := fun x => if A.Holds x then 0 else 1

namespace PolynomialCalculus

/-- The variable `v`, as a function with the values 0 and 1. -/
def coordinate (v : V) : (V → Bool) → K := fun x => if x v then 1 else 0

/-- The equation `f = 0` has a derivation from the clauses of `Φ` in which every line has degree at most `d`. A refutation
of degree `d` is `Derives K Φ d 1`. -/
inductive Derives (Φ : CNF V) (d : ℕ) : ((V → Bool) → K) → Prop
  | zero : Derives Φ d 0
  | clause {A : Clause V} : A ∈ Φ → HasCubeDegreeLE (A.falsity K) d → Derives Φ d (A.falsity K)
  | combine {f g} (a b : K) : Derives Φ d f → Derives Φ d g → Derives Φ d (a • f + b • g)
  | multiply {f} (v : V) : Derives Φ d f → HasCubeDegreeLE (coordinate K v * f) d → Derives Φ d (coordinate K v * f)

end PolynomialCalculus
end ProofSystems
