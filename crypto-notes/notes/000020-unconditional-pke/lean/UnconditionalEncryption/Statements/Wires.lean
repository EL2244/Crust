import UnconditionalEncryption.Definitions
import Superlinear.Definitions.Wires

/-!
# The paper's own quantum adversaries

A `WiredCircuit`, from the companion note 000139, is a quantum circuit in the sense of Definition 10.3. Its gates are channels on two
qubits, its classical wires can be read any number of times and its quantum wires once, and it has a mixed state as advice.
Here we define the adversaries of Definition 10.2 that are made of such a circuit, and state that the theorems cover them.
-/

noncomputable section
namespace UnconditionalEncryption
open Complexity
open Superlinear (QWire WiredCircuit)

/-- The wires that are there before the ciphertext arrives, if `t` gates have run by then. -/
def IsEarly {Key Ciphertext : Type} {a s : ℕ} (t : ℕ) : QWire (Key ⊕ Ciphertext) a s → Prop
  | .input (.inl _) | .constant _ | .advice _ => True
  | .input (.inr _) => False
  | .gate g _ => g.val < t

variable {ℓ : ℕ} {S : Scheme ℓ}

/-- One circuit reads the public key and the ciphertext, and outputs two messages and a guess. Its first phase produces the
messages without reading the ciphertext. The second phase can go on from all the wires of the first, classical or quantum. -/
structure WiredAdversary (S : Scheme ℓ) : Type where
  circuit : WiredCircuit (Fin S.pkLength ⊕ Fin S.ctLength) (F2 × Fin ℓ ⊕ Unit)
  /-- The number of gates in the first phase. -/
  firstPhase : ℕ
  firstPhase_le : firstPhase ≤ circuit.size
  reads_early : ∀ g i, g.val < firstPhase → IsEarly firstPhase (circuit.reads g i)
  messages_early : ∀ β i, IsEarly firstPhase (circuit.output (.inl (β, i)))

namespace WiredAdversary
variable (A : WiredAdversary S)

def size : ℕ := A.circuit.size

/-- The probability of choosing the messages `m` on `pk` and, when then given the ciphertext `c`, of guessing `β`. The
circuit can be handed `c` from the start, because the messages do not depend on it. `WiredAdversary.exists_channels` shows that
the same probabilities arise when the messages are measured first and `c` arrives afterwards. -/
def prob (pk : Str S.pkLength) (m : F2 → Str ℓ) (c : Str S.ctLength) (β : F2) : ℝ :=
  A.circuit.prob (Sum.elim (F2.toBool ∘ pk) (F2.toBool ∘ c)) fun output =>
    (∀ b i, output (.inl (b, i)) = F2.toBool (m b i)) ∧ output (.inr ()) = F2.toBool β

/-- The probability of guessing which message was encrypted, minus 1/2. -/
def advantage : ℝ :=
  (S.game.ex fun (β, x, y) =>
    let pk := S.publicKey x
    ∑ m, A.prob pk m (S.encrypt pk (m β) y) β) - 1 / 2

end WiredAdversary

/-- No such adversary of at most `T` gates has advantage above `ε`. -/
def Scheme.WiredSecure (S : Scheme ℓ) (T ε : ℝ) : Prop := ∀ A : WiredAdversary S, A.size ≤ T → A.advantage ≤ ε

/-- **The circuits of Definition 10.3 add no power.** Security against unitaries on twelve qubits gives security against as many
gates of the paper's kind, with the same advantage. -/
def WiresAddNoPower : Prop := ∀ (ℓ : ℕ) (S : Scheme ℓ) (T ε : ℝ), S.QuantumSecure 12 T ε → S.WiredSecure T ε

end UnconditionalEncryption
