import Shared.Cryptography.Definitions.Encryption
import Shared.Quantum.Definitions.Efficient

/-! # Quantum attackers (Section 13.1)

Their gates, and the quantum counterpart of `Encryption.CPA`. Keys, messages and ciphertexts remain bit strings, and the attacker
keeps its quantum state between its two stages. A reader who cares only for the classical theorems can skip this file. -/

noncomputable section
namespace DecodingToLWE.Quantum
open Classical Complexity Cryptography Matrix Shared.Quantum

variable (G : Set QGate) (advice : Advice)

/-- A finite set of unitary gates that contains the Hadamard gate, the π/8 gate and the controlled NOT. -/
structure IsUniversalGateSet : Prop where
  finite : G.Finite
  isUnitary : ∀ g ∈ G, IsUnitary g.matrix
  hadamard : QGate.hadamard ∈ G
  piOverEight : QGate.phase (Real.pi / 4) ∈ G
  cnot : QGate.cnot ∈ G

scoped instance {X : Type} [Bits X] : Fintype (Idx X) := Fintype.ofFinite _

/-- A chosen-plaintext attacker, for messages of `l` bits. Its first circuit acts on the public key and the ancillas. Then
the qubits that hold its two messages are measured. Its second circuit acts on the ciphertext and on all that is left. -/
structure ChosenPlaintextAttacker (PK C : Type) [Bits PK] [Bits C] (l : ℕ) where
  ancillas : ℕ
  start : Ket (Fin ancillas → Bool)
  choose : QCircuit G (Idx PK ⊕ Fin ancillas)
  messages : F2 × Fin l ↪ Idx PK ⊕ Fin ancillas
  guess : QCircuit G (Idx C ⊕ Idx PK ⊕ Fin ancillas)
  output : Idx C ⊕ Idx PK ⊕ Fin ancillas

variable {PK SK C : Type} [Bits PK] [Bits C] {l : ℕ}

variable {G} in
/-- The probability that `A` outputs 1 when it is given an encryption of its message number `b`. The vector `measured` is
not normalized: its squared length is the probability that `A` chooses the messages `μ`. -/
def ChosenPlaintextAttacker.accepts (A : ChosenPlaintextAttacker G PK C l) (E : Encryption PK SK (Str l) C) (b : F2) : ℝ :=
  E.gen.ex fun keys => ∑ μ : F2 → Str l,
    let chosen := A.choose.op *ᵥ inputState (toBools keys.1) A.start
    let measured := proj (fun z => ∀ a i, z (A.messages (a, i)) ↔ μ a i = 1) *ᵥ chosen
    (E.enc keys.1 (μ b)).ex fun c => outcomeProb (A.guess.op *ᵥ inputState (toBools c) measured) (· A.output)

/-- No chosen-plaintext attacker with `S` gates and ancillas has advantage above `δ`. -/
def CPA (E : Encryption PK SK (Str l) C) (S : ℕ) (δ : ℝ) : Prop :=
  ∀ A : ChosenPlaintextAttacker G PK C l, advice.Allows A.start → A.choose.length + A.guess.length + A.ancillas ≤ S →
    |A.accepts E 0 - A.accepts E 1| ≤ δ

end DecodingToLWE.Quantum
