import PermutablePRP.Definitions
import Shared.Quantum.Definitions.PublicKey

/-!
# The same notions against quantum attackers

The schemes stay classical. An attacker is a quantum circuit over a set of `gates`, with classical or quantum `advice`. Its
queries are classical: a query is measured before it is answered, and the attacker keeps the rest of its state.

As for circuits, `N` and `Γ` are fixed before the attacker starts. An attacker that chooses them by a quantum computation, and
keeps its state, is covered by the case of quantum advice.
-/

noncomputable section
namespace PermutablePRP
open Complexity Cryptography Equiv Finset Matrix Shared.Quantum

variable (gates : Set QGate) (advice : Advice)

/-- The gates are unitary, and NOT, CNOT, Toffoli and Hadamard are among them. -/
structure Universal : Prop where
  unitary : ∀ g ∈ gates, IsUnitary g.matrix
  contains : toffoliHadamard ⊆ gates

/-! ## The assumptions -/

/-- `OneWayFunctionExists`, against quantum attackers. -/
def PostQuantumOneWayFunctionExists (L : Level) : Prop :=
  ∃ (m : ℕ → ℕ) (f : ∀ n, Str n → Str (m n)), Efficient f ∧ L fun n => QOneWayFamily gates advice (.pure ()) fun _ => f n

/-- `PerfectObfuscationExists`, against quantum attackers. -/
def PostQuantumPerfectObfuscationExists (L : Level) : Prop :=
  ∃ (p : ℕ → ℕ) (O : ∀ n, Obfuscator n n n (Str (p n))),
    Obfuscator.IsEfficient O ∧ (∀ n, (O n).Correct 0) ∧ L fun n => QHides gates advice (O n)

/-- `ProgramObfuscator.Hides`, against quantum attackers. -/
def PostQuantumHidesCircuit {n : ℕ} {P : Type} [Bits P] (O : ProgramObfuscator (Str n) (Str n) P) (s S : ℕ) (ε : ℝ) : Prop :=
  ∀ C C' (f : Str n → Str n), C.1 ≤ s → C'.1 ≤ s → Cryptography.Implements C f → Cryptography.Implements C' f →
    QIndist gates advice S ε (O.obf C) (O.obf C')

/-! ## Attackers with an oracle -/

/-- A quantum circuit with a classical oracle from `q` bits to `R`, an input in `X` and an output of `m` bits. -/
structure QuantumAttacker (q : ℕ) (R X : Type) [Bits R] [Bits X] (m : ℕ) where
  qubits : ℕ
  start : Ket (Fin qubits → Bool)
  allowed : advice.Allows start
  /-- The qubits that receive the input. -/
  input : Idx X ↪ Fin qubits
  steps : List (OracleStep gates q R qubits)
  /-- The qubits that are measured at the end. -/
  output : Fin m → Fin qubits

namespace QuantumAttacker
variable {gates advice} {q m : ℕ} {R X : Type} [Bits R] [Bits X] (A : QuantumAttacker gates advice q R X m)

/-- The number of qubits, gates and queries. -/
def size : ℕ := A.qubits + A.steps.length

/-- The probability of the output `y`, on the input `x` and with the oracle `O`. -/
def prob (O : Str q → R) (x : X) (y : Str m) : ℝ :=
  runSteps O A.steps (writeBits A.input x *ᵥ A.start) fun ψ => outcomeProb ψ fun z => ∀ j, z (A.output j) = decide (y j = 1)

end QuantumAttacker

/-! ## The conclusions -/

/-- The oracle for `π` and its inverse, on strings. A query is a direction followed by a number in binary, and a number
outside the domain is answered with zeros. -/
def cipherOracle {N : ℕ} (π : Perm (Fin N)) (query : Str (Nat.clog 2 N + 1)) : Str (Nat.clog 2 N) :=
  if h : num (Fin.tail query) < N then bin _ (bothWays π (query 0 = 1, ⟨_, h⟩)).val else 0

/-- `StrongPRP`, against quantum attackers. These have no input, and output one bit. -/
def PostQuantumStrongPRP {lam N : ℕ} (E : Str lam → Perm (Fin N)) (S : ℕ) (ε : ℝ) : Prop :=
  ∀ A : QuantumAttacker gates advice _ _ Unit 1, A.size ≤ S →
    let accepts (π : Perm (Fin N)) := A.prob (cipherOracle π) () 1
    |(law E).ex accepts - (unif _).ex accepts| ≤ ε

/-- `HidesSwaps`, against quantum attackers. -/
def PostQuantumHidesSwaps {lam N : ℕ} (P : Cipher lam N) (S : ℕ) (ε : ℝ) : Prop := ∀ y y',
  QIndist gates advice S ε (P.permutedKey .outputs (Equiv.swap y y') false) (P.permutedKey .outputs (Equiv.swap y y') true)

/-- `PermutablePRPExists`, against quantum attackers. -/
def PostQuantumPermutablePRPExists (L : Level) : Prop :=
  ∃ P : ∀ lam N, Cipher lam N, Cipher.IsEfficient P ∧ (∀ lam N, (P lam N).Correct) ∧
    L fun lam S ε => ∀ N ≤ 2 ^ S, PostQuantumStrongPRP gates advice (P lam N).perm S ε ∧ ∀ side Γ, #Γ.support ≤ S →
      QIndist gates advice S ε ((P lam N).permutedKey side Γ false) ((P lam N).permutedKey side Γ true)

/-- `AdaptivelyOneWay`, against quantum attackers. -/
def PostQuantumAdaptivelyOneWay {n : ℕ} {PK SK : Type} [Bits PK] (T : TrapdoorPermutation n PK SK) (S : ℕ) (ε : ℝ) : Prop :=
  ∀ A : QuantumAttacker gates advice n (Option (Str n)) (PK × Str n) n, A.size ≤ S →
    (T.gen.ex fun k => (unif (Str n)).ex fun y => A.prob (T.oracle k.2 y) (k.1, y) (T.invert k.2 y)) ≤ ε

/-- `TrapdoorPermutationExists`, against quantum attackers. -/
def PostQuantumTrapdoorPermutationExists (L : Level) : Prop :=
  ∃ (p s : ℕ → ℕ) (T : ∀ n, TrapdoorPermutation n (Str (p n)) (Str (s n))),
    TrapdoorPermutation.IsEfficient T ∧ (∀ n, (T n).Correct) ∧ L fun n => PostQuantumAdaptivelyOneWay gates advice (T n)

end PermutablePRP
