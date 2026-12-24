import WordEquations.Definitions
import Shared.Complexity.Definitions.Partrec

/-!
# Word equations with length constraints are undecidable

`Nontrivial α` says that the alphabet has at least two letters, and `Primcodable α` numbers them. For exactly two
letters, take `α = Bool`. The alphabet need not be finite.

`Computable₂`, `ComputablePred` (decidable) and `REPred` (recursively enumerable) are Mathlib's. The one notion from
elsewhere is `ComputablePredOn S p`: some partial recursive function decides `p` on all the members of `S`.

As a test of the numbering, `WordEquations.Enumerable` shows that the solvable equations with length constraints are
recursively enumerable.
-/

namespace WordEquations

open Complexity (ComputablePredOn)

/-- **Theorem 1.1.** It is undecidable whether a given regular word equation has a solution that satisfies a given
finite set of length constraints. (The algorithm would have to answer only when the equation is regular.) -/
def RegularEquationsAreUndecidable : Prop :=
  ∀ (α : Type) [Nontrivial α] [Primcodable α],
    ¬ComputablePredOn {I : ConstrainedEquation α | I.equation.IsRegular} fun I => ∃ σ, I.IsSolution σ

/-- The problem stays undecidable when every variable, of the equation or of the constraints, occurs exactly once on
each side of the equation. -/
def StrictlyRegularEquationsAreUndecidable : Prop :=
  ∀ (α : Type) [Nontrivial α] [Primcodable α],
    ¬ComputablePredOn {I : ConstrainedEquation α | I.IsStrictlyRegular} fun I => ∃ σ, I.IsSolution σ

/-- **Theorem 1.2.** From a polynomial `f` in `d` unknowns one can compute a regular word equation with length
constraints, in which X₀, …, X_{d-1} occur, such that the lengths of these variables range over exactly the zeros of
`f` in natural numbers. -/
def LengthsCanBeTheZerosOfAnyPolynomial : Prop :=
  ∀ (α : Type) [Nontrivial α] [Primcodable α],
    ∃ reduce : ℕ → Finset (ℤ × List ℕ) → ConstrainedEquation α, Computable₂ reduce ∧
      ∀ (d : ℕ) (f : MvPolynomial (Fin d) ℤ),
        let I := reduce d (termsOf f)
        I.equation.IsRegular ∧ (∀ i < d, i ∈ I.equation.variables) ∧
          ∀ x : Fin d → ℕ, (∃ σ, I.IsSolution σ ∧ ∀ i : Fin d, (σ i).length = x i) ↔ f.eval (fun i => (x i : ℤ)) = 0

/-- Every recursively enumerable set is the set of possible lengths of the first variable of some regular equation
with length constraints. -/
def LengthsCanBeAnyEnumerableSet : Prop :=
  ∀ (α : Type) [Nontrivial α] (A : Set ℕ), REPred (· ∈ A) →
    ∃ I : ConstrainedEquation α, I.equation.IsRegular ∧ 0 ∈ I.equation.variables ∧ I.firstLengths = A

/-- There is one fixed regular equation, with fixed constraints, for which no algorithm can determine from `n` whether
the first variable can have length `n`. -/
def OneFixedEquationIsUndecidable : Prop :=
  ∀ (α : Type) [Nontrivial α],
    ∃ I : ConstrainedEquation α, I.equation.IsRegular ∧ 0 ∈ I.equation.variables ∧ ¬ComputablePred (· ∈ I.firstLengths)

/-- The problem is also undecidable for systems of word equations whose constraints all have the form |X| = |Y|. -/
def EqualLengthSystemsAreUndecidable : Prop :=
  ∀ (α : Type) [Nontrivial α] [Primcodable α], ¬ComputablePred fun I : EqualLengthSystem α => ∃ σ, I.IsSolution σ

/-- Two letters are needed: over a single letter the problem is decidable, whether or not the equation is regular. -/
def OneLetterIsDecidable : Prop :=
  ComputablePred fun I : ConstrainedEquation Unit => ∃ σ, I.IsSolution σ

end WordEquations
