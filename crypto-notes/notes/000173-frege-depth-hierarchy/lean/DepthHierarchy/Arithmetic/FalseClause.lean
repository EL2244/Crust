import DepthHierarchy.Definitions.BoundedArithmetic
import DepthHierarchy.Formulas.Lift
/-!
# The search for a false clause (Section 17.4)
-/
namespace DepthHierarchy
open Complexity

/-- The assignment `ξ` makes all three literals of the clause `c` false. -/
def ThreeCNF.Falsifies (τ : ThreeCNF) (ξ : τ.Var → Bool) (c : τ.Clause) : Prop := ∀ j, ξ (τ.lit c j).1 ≠ (τ.lit c j).2

/-- A decision tree reduction of complexity `k` from the search for a false clause of `τ` to `Q`. Definition 17.4 is the case of a
constant input. -/
structure Arithmetic.SearchReduction (τ : ThreeCNF) (Q : Arithmetic.Formula 2) (k : ℕ) where
  input : DecisionTree τ.Var ℕ
  oracle : ℕ → DecisionTree τ.Var Bool
  solution : ℕ → DecisionTree τ.Var τ.Clause
  input_short : ∀ ξ, (input.eval ξ).size ≤ k
  input_shallow : input.depth ≤ k
  oracle_shallow : ∀ v, (oracle v).depth ≤ k
  solution_shallow : ∀ y, (solution y).depth ≤ k
  correct : ∀ (ξ : τ.Var → Bool) (y : ℕ), Arithmetic.Holds (fun v => (oracle v).eval ξ = true) Q ![input.eval ξ, y] →
    τ.Falsifies ξ ((solution y).eval ξ)

end DepthHierarchy
