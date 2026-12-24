import AnyHardCode.Definitions
import Shared.Quantum.Definitions.Efficient

/-! # Quantum attacks

Only the statement `QuantumEavesdroppers` needs this file. `HasQCirc standardGates advice f S` says that one circuit of NOT,
CNOT, Toffoli, Hadamard and powers of T, with at most `S` gates and ancillas, reads the bits of any `x` and outputs those of a
sample of `f x`. The ancillas start at zero if the `advice` is classical, and in any one fixed state if it is quantum. -/

namespace AnyHardCode
open Complexity Cryptography
open Shared.Quantum (HasQCirc standardGates)

variable (advice : Shared.Quantum.Advice)

/-- No quantum circuit of size `T` solves `x`, even one that depends on `x`. -/
def QuantumHard {F : Type} [Field F] [Bits F] {n : ℕ} (x : Mat F n) (T : ℝ) : Prop :=
  ∀ f S, HasQCirc standardGates advice f S → Solves x f → T < S

/-- Some quantum circuit of size `S ≥ 1`, with at most `S` qubits for the transcript, has advantage at least `η > 0` on `P`. -/
def QuantumBroken (P : BitAgreement) (S : ℕ) (η : ℝ) : Prop :=
  1 ≤ S ∧ 0 < η ∧ ∃ m ≤ S, ∃ C : Str m → Law F2,
    HasQCirc standardGates advice C S ∧ η ≤ Eve.advantage (fun t => C (firstBits m (encode t))) P

end AnyHardCode
