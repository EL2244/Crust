import RigidMatrices.Checking.Rules.Numbers
import RigidMatrices.Checking.Rules.SparseChecks

/-!
# Verifiers as formulas

The paper counts the gates of circuits that sort lists and compute with short numbers. Here a verifier is a formula, and
its cost is read off from the formula: a guess is free, and a loop or a sum multiplies the cost by its length.

* `Checking/Data.lean` and `Checking/Basic.lean` have the definitions.
* `Checking/Closure.lean` and `Checking/Substitution.lean` build verifiers from smaller ones.
* `Checking/Rules/` has one rule for each connective, quantifier and operation. The tactic `checkable` applies them.
* `Checking/NormalForm.lean` turns any verifier into a list of constraints on words, for the universal system.
-/

namespace RigidMatrices

variable {K : Type} [Field K] [Finite K]

/-- A product of two matrices with `N ^ (1/8)` entries in a row is checked at cost `N ^ (3/2)`. -/
example : Checkable (fun x => x.1 + x.1 / 2)
    fun x : Σ ν : ℕ, Fin 3 → SparseMatrix (2 ^ (ν / 8)) (2 ^ ν) (2 ^ ν) (Fin ν → K) =>
      (x.2 0).toMatrix * (x.2 1).toMatrix = (x.2 2).toMatrix := by checkable

/-- Whether a matrix has a decomposition is an NP question. -/
example : InNP fun x : Σ ν : ℕ, Square (2 ^ ν) K => Decomposable (2 ^ x.1 / 10) (2 ^ (x.1 / 33)) x.2 := by checkable

end RigidMatrices
