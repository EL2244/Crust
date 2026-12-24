import LossyFunctions.Definitions
import Shared.Quantum.Definitions.Efficient

/-!
# One-shot signatures, and the assumptions against quantum attackers
-/

noncomputable section
namespace LossyFunctions
open Complexity Cryptography Filter Matrix Shared.Quantum

/-! ## Quantum attackers -/

/-- A kind of non-uniform quantum circuit: its gates, which include NOT, CNOT, Toffoli and Hadamard, and whether its
advice is classical or quantum. -/
structure QuantumModel where
  gates : Set QGate
  unitary : ∀ g ∈ gates, IsUnitary g.matrix
  universal : toffoliHadamard ⊆ gates
  advice : Advice

namespace QuantumModel
variable (M : QuantumModel) {X Y : Type} [Bits X] [Bits Y]

/-- `A x` is the distribution of the output of a quantum circuit of size `S` on the input `x`. -/
abbrev Runs (A : X → Law Y) (S : ℕ) : Prop := HasQCirc M.gates M.advice A S

/-- No quantum circuit of size `S` tells `μ` from `ν` with advantage above `ε`. -/
abbrev Indist (μ ν : Law X) (S : ℕ) (ε : ℝ) : Prop := QIndist M.gates M.advice S ε μ ν

/-- At every large `s`, each quantum circuit of polynomial size is right with probability below 2/3 on some instance of
size at most `s`. -/
def HardInWorstCase {α : Type} [Coded α] (A : PromiseProblem α) : Prop :=
  ∀ c : ℕ, ∀ᶠ s in atTop, ∀ D : Str s → Law Bool, M.Runs D (s ^ c) → ∃ a : α, codeLength a ≤ s ∧
    ((D (input s a)).pr fun answer => (a ∈ A.yes → answer = true) ∧ (a ∈ A.no → answer = false)) < 2 / 3

/-- No quantum circuit of size `S` finds a preimage of `f x`, for uniform `x`, with probability above `ε`. -/
def OneWay {n m : ℕ} (f : Str n → Str m) (S : ℕ) (ε : ℝ) : Prop :=
  ∀ A : Str m → Law (Str n), M.Runs A S → ((unif (Str n)).ex fun x => (A (f x)).pr (f · = f x)) ≤ ε

/-- Some one-way function is subexponentially secure. -/
def OneWayFunctionExists : Prop :=
  ∃ (m : ℕ → ℕ) (f : ∀ n, Str n → Str (m n)), Efficient f ∧ Subexponentially fun n => M.OneWay (f n)

end QuantumModel

/-- The obfuscator is subexponentially secure against quantum attackers. -/
def PerfectObfuscator.SecureAgainst (O : PerfectObfuscator) (M : QuantumModel) : Prop :=
  Subexponentially fun s S ε => ∀ C C' : Gates (Fin s) (Fin s) s, C.run = C'.run →
    M.Indist ((O.scheme s).obf C) ((O.scheme s).obf C') S ε

/-! ## One-shot signatures -/

/-- The description of a quantum circuit: a list of standard gates, each with the numbers of its qubits. -/
abbrev QuantumCode : Type := List (ℕ × List ℕ)

/-- The first `m` bits of the outcome of a measurement. -/
def firstBits {q : ℕ} (m : ℕ) (z : Fin q → Bool) : Str m := fit m fun j => if z j then 1 else 0

/-- The syntax of a one-shot signature for messages of `l` bits, at one security parameter. -/
structure OneShotScheme (l : ℕ) where
  (referenceLength keyLength signatureLength : ℕ)
  /-- A trusted party draws the common reference string, with secret coins. -/
  setup : Law (Str referenceLength)
  qubits : Str referenceLength → ℕ
  /-- This circuit is run on |0…0⟩, and its first qubits are measured. The outcome is the public key, and the state that
  is left is the signing key. -/
  generate : Str referenceLength → QuantumCode
  /-- The circuit for a message is run on the signing key, and its first qubits are measured. The outcome is the
  signature. -/
  sign : Str referenceLength × Str l → QuantumCode
  verify : Str referenceLength × Str keyLength × Str l × Str signatureLength → Bool

namespace OneShotScheme
variable {l : ℕ} (E : OneShotScheme l)

/-- The probability that an honest signature of `message`, with a fresh key, is accepted. -/
def acceptance (reference : Str E.referenceLength) (message : Str l) : ℝ := ∑ key : Str E.keyLength,
  let run := codeOp numberedGate (E.qubits reference)
  let secret := proj (firstBits E.keyLength · = key) *ᵥ run (E.generate reference) *ᵥ zeros
  outcomeProb (run (E.sign (reference, message)) *ᵥ secret) fun z =>
    E.verify (reference, key, message, firstBits E.signatureLength z)

/-- A message with a signature. -/
abbrev Signed : Type := Str l × Str E.signatureLength

/-- No quantum circuit of size `S` produces a public key of its choice, with valid signatures of two different messages,
with probability above `ε`. -/
def SignsOnlyOnce (M : QuantumModel) (S : ℕ) (ε : ℝ) : Prop :=
  ∀ A : Str E.referenceLength → Law (Str E.keyLength × E.Signed × E.Signed), M.Runs A S →
    (E.setup.ex fun reference => (A reference).pr fun (key, first, second) =>
      first.1 ≠ second.1 ∧ E.verify (reference, key, first) ∧ E.verify (reference, key, second)) ≤ ε

end OneShotScheme

/-- **A one-shot signature with a common reference string** (Shmueli and Zhandry, Definition 9), which moreover never
rejects an honest signature. The security parameter is a positive number `n`, and classical machines write the two
quantum circuits in polynomial time. -/
structure IsOneShotSignature {l : ℕ → ℕ} (E : ∀ n, OneShotScheme (l n)) (M : QuantumModel) : Prop where
  lengths : PolyTime fun n => ((E n).keyLength, (E n).signatureLength)
  setup : Samplable fun n => (E n).setup
  qubits : Efficient fun n => (E n).qubits
  generate : Efficient fun n => (E n).generate
  sign : Efficient fun n => (E n).sign
  verify : Efficient fun n => (E n).verify
  correct : ∀ n > 0, ∀ reference ∈ (E n).setup.support, ∀ message, (E n).acceptance reference message = 1
  secure : Polynomially fun n => (E n).SignsOnlyOnce M

end LossyFunctions
