import Shared.Quantum.Definitions.Circuits
import Shared.Probability.Definitions

/-! # Randomized functions that have small quantum circuits

An adversary with a classical input and output is a randomized function. A game need not say how it is computed, so the same
game serves for classical and for quantum adversaries. -/

noncomputable section
namespace Shared.Quantum

/-- The two kinds of non-uniform adversary, as in BQP/poly and BQP/qpoly. -/
inductive Advice
  | classical
  | quantum

/-- The states in which the ancillas may start. Classical advice is part of the circuit, and quantum advice is a pure state. -/
def Advice.Allows {a : ℕ} : Advice → Ket (Fin a → Bool) → Prop
  | .classical, σ => σ = zeros
  | .quantum, σ => IsState σ

/-- One circuit over `G` with at most `s` gates and ancillas together, and one advice state, give the output distribution `f x` on
every input `x`. The outputs are distinct qubits, so there is no such circuit if the output is longer than the input by more
than `s` bits. -/
def HasQCircuit (G : Set QGate) (advice : Advice) {In Out : Type} [Fintype In] [DecidableEq In]
    (f : (In → Bool) → Law (Out → Bool)) (s : ℕ) : Prop :=
  ∃ (A : CircuitAlgorithm G In Out) (σ : Ket (Fin A.ancillas → Bool)),
    A.size ≤ s ∧ advice.Allows σ ∧ ∀ x E, (f x).pr E = A.probWithAdvice σ x E

end Shared.Quantum
