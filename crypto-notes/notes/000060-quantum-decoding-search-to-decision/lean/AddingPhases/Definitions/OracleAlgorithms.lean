import Shared.Complexity.Definitions.Bits
import Shared.Probability.Definitions
import Shared.Quantum.Definitions.Queries

/-!
# Algorithms with classical and superposition evaluations

This is the model of Section 5. The black box is a function `f : X → F2`, and only its evaluations are counted. The quantum
memory consists of an argument of `f`, a qubit for the answer, and a workspace `W` of any finite size.
-/

noncomputable section
namespace AddingPhases
open Complexity Matrix Shared.Quantum
open scoped Kronecker

/-- A tree of operations, with at most `c` classical and `q` superposition evaluations on every branch. -/
inductive Program (X W Out : Type) [Fintype X] [DecidableEq X] [Fintype W] [DecidableEq W] : (c q : ℕ) → Type
  /-- Stop with the output `y`. -/
  | output {c q} (y : Out) : Program X W Out c q
  /-- Make the measurement with the Kraus operators `K`, and go on according to its outcome. A unitary is a measurement with
  one outcome. -/
  | measure {c q k} (K : Fin k → Op ((X × F2) × W)) (complete : ∑ i, (K i)ᴴ * K i = 1) (next : Fin k → Program X W Out c q) :
    Program X W Out c q
  /-- Go on according to the value `f x`. -/
  | classical {c q} (x : X) (next : F2 → Program X W Out c q) : Program X W Out (c + 1) q
  /-- Apply `|x, b, w⟩ ↦ |x, b + f x, w⟩`. -/
  | superposition {c q} (next : Program X W Out c q) : Program X W Out c (q + 1)

variable {X W Out : Type} [Fintype X] [DecidableEq X] [Fintype W] [DecidableEq W] {c q : ℕ}

open Classical in
/-- The probability of an output in `E`. States are not normalized: the squared length of a state is the probability of its
branch. -/
def Program.prob (f : X → F2) (E : Out → Prop) : ∀ {c q}, Program X W Out c q → Ket ((X × F2) × W) → ℝ
  | _, _, .output y, ψ => if E y then normSq ψ else 0
  | _, _, .measure K _ next, ψ => ∑ i, (next i).prob f E (K i *ᵥ ψ)
  | _, _, .classical x next, ψ => (next (f x)).prob f E ψ
  | _, _, .superposition next, ψ => next.prob f E (standardOracle f ⊗ₖ (1 : Op W) *ᵥ ψ)

/-- A program together with its workspace and its initial state. An algorithm with an input, coins or other oracles is a
family of these. -/
structure OracleAlgorithm (X Out : Type) [Fintype X] [DecidableEq X] (c q : ℕ) : Type 1 where
  Work : Type
  [fintype : Fintype Work]
  [decidableEq : DecidableEq Work]
  start : Ket ((X × F2) × Work)
  start_isState : IsState start
  program : Program X Work Out c q

attribute [instance] OracleAlgorithm.fintype OracleAlgorithm.decidableEq

/-- The probability that the output lies in `E` when the black box is `f`. -/
def OracleAlgorithm.prob (A : OracleAlgorithm X Out c q) (f : X → F2) (E : Out → Prop) : ℝ := A.program.prob f E A.start

/-- The random function `f_θ`. Its values are independent. They are 1 with probability `(1 + sin 2θ) / 2` on `Ω`, and with
probability 1/2 elsewhere. -/
def biasedFunction (Ω : Finset X) (θ : ℝ) : Law (X → F2) :=
  Law.pi fun x => bernoulliBit (if x ∈ Ω then (1 + Real.sin (2 * θ)) / 2 else 1 / 2)

end AddingPhases
