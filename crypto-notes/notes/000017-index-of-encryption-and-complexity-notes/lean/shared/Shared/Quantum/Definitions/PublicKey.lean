import Shared.Quantum.Definitions.Efficient
import Shared.Cryptography.Definitions.Encryption
import Shared.Cryptography.Definitions.Obfuscation

/-! # Classical schemes against quantum attackers

The schemes and all messages are classical. The attackers are circuits over the gate set `G`, with the given kind of advice.
The numbers below need not be probabilities unless the gates of `G` are unitary, which a statement has to assume.
In a chosen-ciphertext attack, the attacker keeps its quantum state from one decryption query to the next. -/

noncomputable section
namespace Shared.Quantum
open Matrix Complexity Cryptography

/-! ## Circuits with a classical oracle

A measurement splits a run into branches. The state of a branch is left unnormalized, so its squared length is the probability
of the branch. The argument `rest` gives the probability that a branch occurs and that the remainder of the experiment then
accepts. -/

section Oracle
variable {G : Set QGate} {n q : ℕ} {X : Type} [Bits X]

open Classical in
/-- Adds the bits of `x` to the qubits `w`. -/
def writeBits (w : Idx X ↪ Fin n) (x : X) : Op (Fin n → Bool) :=
  basisMap fun z i => if ∃ j, w j = i ∧ bit j x = 1 then !z i else z i

/-- Measures the qubits `w` of `ψ`, and goes on with the outcome and the collapsed state. -/
def measureBits {κ : Type} [Fintype κ] [DecidableEq κ] (w : κ → Fin n) (ψ : Ket (Fin n → Bool))
    (rest : (κ → F2) → Ket (Fin n → Bool) → ℝ) : ℝ :=
  ∑ x, rest x (proj (fun z => ∀ j, z (w j) = decide (x j = 1)) *ᵥ ψ)

/-- A step of a circuit on `n` qubits that has a classical oracle from `q` bits to `X`. -/
inductive OracleStep (G : Set QGate) (q : ℕ) (X : Type) [Bits X] (n : ℕ) : Type
  | gate (g : PlacedGate G (Fin n))
  /-- Measures the qubits `question`, and adds the oracle's answer to the qubits `answer`. -/
  | query (question : Fin q → Fin n) (answer : Idx X ↪ Fin n)

/-- Runs the steps on the state `ψ` with the oracle `O`, and then `rest`. -/
def runSteps (O : Str q → X) : List (OracleStep G q X n) → Ket (Fin n → Bool) → (Ket (Fin n → Bool) → ℝ) → ℝ
  | [], ψ, rest => rest ψ
  | .gate g :: steps, ψ, rest => runSteps O steps (g.op *ᵥ ψ) rest
  | .query question answer :: steps, ψ, rest =>
    measureBits question ψ fun x φ => runSteps O steps (writeBits answer (O x) *ᵥ φ) rest

end Oracle

/-! ## Chosen ciphertexts -/

/-- An attacker on a scheme for one bit, with public keys of `p` bits and ciphertexts of `c` bits. Its fields are listed in the
order in which the game uses them. -/
structure CCAAttacker (G : Set QGate) (p c : ℕ) : Type where
  qubits : ℕ
  start : Ket (Fin qubits → Bool)
  /-- The qubits that receive the public key. -/
  key : Idx (Str p) ↪ Fin qubits
  choose : List (OracleStep G c (Option F2) qubits)
  /-- The qubits that hold the two messages. -/
  messages : F2 → Fin qubits
  /-- The qubits that receive the challenge. -/
  challenge : Idx (Str c) ↪ Fin qubits
  guess : List (OracleStep G c (Option F2) qubits)
  output : Fin qubits
  disjoint : ∀ i j, key i ≠ challenge j
  /-- The qubits for the key and the challenge start in |0⟩, so they hold no advice. -/
  blank : ∀ z, start z ≠ 0 → (∀ i, z (key i) = false) ∧ ∀ j, z (challenge j) = false

namespace CCAAttacker
variable {G : Set QGate} {p c : ℕ} {SK : Type} (A : CCAAttacker G p c)

/-- The number of gates, queries and ancillas. The qubits for the key and the challenge are not counted. -/
def size : ℕ := (A.qubits - (p + c)) + A.choose.length + A.guess.length

/-- The probability of the output 1, for a fixed key, when the challenge encrypts message number `b`. Both stages may ask for
decryptions, but the oracle of the second rejects the challenge. -/
def play (b : F2) (pk : Str p) (enc : F2 → Law (Str c)) (dec : Str c → Option F2) : ℝ :=
  runSteps dec A.choose (writeBits A.key pk *ᵥ A.start) fun ψ =>
  measureBits A.messages ψ fun m ψ =>
  (enc (m b)).ex fun y =>
  runSteps (fun y' => if y' = y then none else dec y') A.guess (writeBits A.challenge y *ᵥ ψ) fun ψ =>
  outcomeProb ψ fun z => z A.output = true

/-- The same probability for a random key of the scheme `E`. -/
def accepts (E : Encryption (Str p) SK F2 (Str c)) (b : F2) : ℝ := E.gen.ex fun k => A.play b k.1 (E.enc k.1) (E.dec k.2)

end CCAAttacker

/-! ## The notions of security -/

variable (G : Set QGate) (advice : Advice)

/-- No quantum circuit of size `S`, given the index `k` and `f k x` for a uniform `x`, finds a preimage with probability above
`ε`. There is no such circuit, and the condition is empty, if `n` exceeds the length of the input by more than `S`. -/
def QOneWayFamily {K Y : Type} [Bits K] [Bits Y] {n : ℕ} (keys : Law K) (f : K → Str n → Y) (S : ℕ) (ε : ℝ) : Prop :=
  ∀ A : K × Y → Law (Str n), HasQCirc G advice A S →
    (keys.ex fun k => (unif (Str n)).ex fun x => (A (k, f k x)).pr (f k · = f k x)) ≤ ε

/-- Security against quantum attackers of size `S` that ask adaptive decryption queries, not in superposition. -/
def PostQuantumCCA {p c : ℕ} {SK : Type} (E : Encryption (Str p) SK F2 (Str c)) (S : ℕ) (ε : ℝ) : Prop :=
  ∀ A : CCAAttacker G p c, A.size ≤ S → advice.Allows A.start → |A.accepts E 0 - A.accepts E 1| ≤ ε

/-- **Post-quantum encryption exists:** `CCAEncryptionExists`, against quantum attackers. -/
def PostQuantumCCAEncryptionExists (L : Level) : Prop :=
  ∃ (p s c : ℕ → ℕ) (E : ∀ n, Encryption (Str (p n)) (Str (s n)) F2 (Str (c n))),
    Encryption.IsEfficient E ∧ L fun n S ε => (E n).CorrectForMostKeys ε ∧ PostQuantumCCA G advice (E n) S ε

/-- Quantum circuits of size `S` cannot tell apart the obfuscations of two circuits with the same function. -/
def QHides {l s m : ℕ} {P : Type} [Bits P] (O : Obfuscator l s m P) (S : ℕ) (ε : ℝ) : Prop :=
  ∀ C C' : Gates (Fin l) (Fin m) s, C.run = C'.run → QIndist G advice S ε (O.obf C) (O.obf C')

/-- **Post-quantum obfuscation exists:** `ObfuscationExists`, against quantum attackers. -/
def QObfuscationExists (L : Level) : Prop :=
  ∃ (p : ℕ → ℕ) (O : ∀ n, Obfuscator n n n (Str (p n))),
    Obfuscator.IsEfficient O ∧ L fun n S ε => (O n).Correct ε ∧ QHides G advice (O n) S ε

end Shared.Quantum
