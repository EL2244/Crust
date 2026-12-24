import WorstCaseEquivalence.Definitions
import Shared.Quantum.Definitions.PublicKey

/-!
# Hardness and security against quantum circuits

The circuits use gates from the set `gates`. Apart from the input, their qubits start in `|0⟩` if `advice` is `.classical`, and
in any state if it is `.quantum`.
-/

noncomputable section
namespace WorstCaseEquivalence
open Complexity Cryptography Equiv Matrix Shared.Quantum

/-- A quantum chosen-plaintext attacker. It keeps its quantum state from the first stage to the second. The fields are listed in
the order in which the attack uses them. -/
structure QuantumAttacker (gates : Set QGate) (n : ℕ) where
  qubits : ℕ
  start : Ket (Fin qubits → Bool)
  /-- The qubits that receive the public key. -/
  key : Idx (PublicKey n) ↪ Fin qubits
  choose : QCircuit gates (Fin qubits)
  /-- The qubits that are measured to get the two messages. -/
  messages : F2 × Fin n → Fin qubits
  /-- The qubits that receive the ciphertext. -/
  challenge : Idx (Ciphertext n) ↪ Fin qubits
  guess : QCircuit gates (Fin qubits)
  output : Fin qubits

namespace QuantumAttacker
variable {gates : Set QGate} {n : ℕ} (A : QuantumAttacker gates n)

/-- The number of gates and qubits. It includes the polynomially many qubits for the key and the ciphertext. -/
def size : ℕ := A.qubits + A.choose.length + A.guess.length

/-- The probability that the guess is correct. The state `ψ` after the measurement is not normalized, so it carries the
probability of its branch. -/
def success (E : Algorithms n) : ℝ :=
  E.gen.ex fun (pk, _) => (unif F2).ex fun b =>
    measureBits A.messages (A.choose.op *ᵥ (writeBits A.key pk *ᵥ A.start)) fun messages ψ =>
      (E.enc pk fun i => messages (b, i)).ex fun c =>
        outcomeProb (A.guess.op *ᵥ (writeBits A.challenge c *ᵥ ψ)) fun z => z A.output = decide (b = 1)

def advantage : ℝ := |A.success (scheme n) - 1 / 2|

end QuantumAttacker

variable (gates : Set QGate) (advice : Advice)

/-- No quantum circuit of size `2 ^ s` solves every instance of length `n` over `K`. -/
def QuantumHard (K : GivenField) (n : ℕ) (s : ℝ) : Prop :=
  ¬∃ solver : TwoCodes K n → Law (Option (Perm (Fin n))),
    HasQCirc gates advice solver ⌊(2 : ℝ) ^ s⌋₊ ∧ SolvesEveryInstance solver

/-- Every quantum attacker of size `2 ^ s` has advantage less than `2 ^ (-s)`. -/
def QuantumSecure (n : ℕ) (s : ℝ) : Prop :=
  ∀ A : QuantumAttacker gates n, A.size ≤ (2 : ℝ) ^ s → advice.Allows A.start → A.advantage < (2 : ℝ) ^ (-s)

end WorstCaseEquivalence
