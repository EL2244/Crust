import Shared.Quantum.Definitions.Efficient

/-! # The class QMA -/

noncomputable section

namespace MALowerBound

open Complexity Matrix Shared.Quantum

/-- Quantum Merlin–Arthur. The verifier is an algorithm as in the shared definition of BQP: a classical machine writes
a quantum circuit, all qubits are measured at its end, and a classical machine gives the verdict. The first `m x` qubits
start in a state of Merlin's choice, and the others in |0⟩. -/
def QMA : Set Lang :=
  {L | ∃ (V : QProgram Empty (List Bool) fun _ => Bool) (m : List Bool → ℕ), V.IsPolyTime ∧ PolyTime m ∧ ∀ x,
    let IsWitness (ψ : Ket (Fin (V.qubits x) → Bool)) :=
      IsState ψ ∧ ∀ z, ψ z ≠ 0 → ∀ i : Fin (V.qubits x), m x ≤ i → z i = false
    let accept (ψ : Ket (Fin (V.qubits x) → Bool)) :=
      outcomeProb (codeOp (Sum.elim numberedGate Empty.elim) (V.qubits x) (V.code x) *ᵥ ψ)
        fun z => V.output x (List.ofFn z) = true
    (x ∈ L → ∃ ψ, IsWitness ψ ∧ 2 / 3 ≤ accept ψ) ∧ (x ∉ L → ∀ ψ, IsWitness ψ → accept ψ ≤ 1 / 3)}

end MALowerBound
