import WorstCaseCodes.Cost.Basis
import WorstCaseCodes.Cost.States

/-!
# The decoder runs in polynomial time

This is the last sentence of Theorem 3.1. The distribution `decoder`, which the rest of the proof analyzes, is exactly the
output of one algorithm that has no advice, tosses fair coins, and calls the solver as an oracle.

* `Cost/Calls` has the rules for sampling with a randomized oracle.
* `Cost/Basis` computes a generator matrix with `n / 2` rows.
* `Cost/Sums`, `Cost/Detectors` and `Cost/States` apply the rules to the definitions of `Decoder`, one after another.
-/

noncomputable section
namespace WorstCaseCodes
open Complexity Cryptography

/-- For each top level `h`, one algorithm runs the decoder in polynomial time, with whatever solver it is given. -/
theorem exists_algorithm (h : ℕ) : ∃ M : DecoderWithSolver, M.IsPolyTime ∧
    ∀ I solver, M.run I solver = decoder h I.T (basis I.G) (padding I.G) solver I.x := by
  have cost {α : Type} {e : α → Tree} {I : α → Input} (hI : PTime e I) (solver : ∀ a, Solver ((I a).n / 2) (I a).m) :
      PCalls e (fun a => decoder h (I a).T (basis (I a).G) (padding (I a).G) (solver a) (I a).x) solver := by polytime
  exact PCalls.exists_algorithm (cost (I := fun p : Σ I : Input, Solver (I.n / 2) I.m => p.1) PTree.self fun p => p.2)

end WorstCaseCodes
