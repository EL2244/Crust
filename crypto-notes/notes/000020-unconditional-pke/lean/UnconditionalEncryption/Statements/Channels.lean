import UnconditionalEncryption.Definitions
import Superlinear.Definitions.Channels

/-!
# Adversaries whose gates are channels

The theorems are stated for circuits of unitaries, whereas a gate of Definition 10.3 is a quantum channel, which can also measure,
toss coins and discard. Here we define adversaries with such gates and with mixed advice, and state that the theorems cover them.

The paper's adversaries (`Statements/Wires`) are of this kind, with `arity = 4` and one qubit for each wire. A gate touches only the
two wires that it reads and the two that it writes, and its copying and measuring of classical wires are part of the channel.
-/

noncomputable section
namespace UnconditionalEncryption
open Complexity Shared.Quantum
open Superlinear (IsChannelOn inputDensity)

/-- A list of channels, each on at most `arity` of the qubits `ι`. -/
abbrev ChannelCircuit (arity : ℕ) (ι : Type) : Type := List {gate : Op (ι → Bool) → Op (ι → Bool) // IsChannelOn arity gate}

/-- What the circuit makes of the mixed state `ρ`. -/
def ChannelCircuit.run {arity : ℕ} {ι : Type} (C : ChannelCircuit arity ι) (ρ : Op (ι → Bool)) : Op (ι → Bool) :=
  C.foldl (fun ρ gate => gate.1 ρ) ρ

variable {ℓ : ℕ} {S : Scheme ℓ}

/-- This is a `QuantumAdversary` with channels in place of unitaries, and with a mixed state as advice. -/
structure ChannelAdversary (S : Scheme ℓ) (arity : ℕ) : Type where
  ancillas : ℕ
  advice : Op (Fin ancillas → Bool)
  advice_isDensity : IsDensity advice
  choose : ChannelCircuit arity (Fin S.pkLength ⊕ Fin ancillas)
  messages : F2 → Fin ℓ → Fin S.pkLength ⊕ Fin ancillas
  guess : ChannelCircuit arity (Fin S.ctLength ⊕ Fin S.pkLength ⊕ Fin ancillas)
  output : Fin S.ctLength ⊕ Fin S.pkLength ⊕ Fin ancillas

namespace ChannelAdversary
variable {arity : ℕ} (A : ChannelAdversary S arity)

def size : ℕ := A.choose.length + A.guess.length

/-- What is left when the first circuit has read `pk` and the measurement has given the messages `m`. Its trace is the
probability of these messages. -/
def memory (pk : Str S.pkLength) (m : F2 → Str ℓ) : Op (Fin S.pkLength ⊕ Fin A.ancillas → Bool) :=
  let measured : Op (_ → Bool) := proj fun z => ∀ β i, z (A.messages β i) = F2.toBool (m β i)
  measured * A.choose.run (inputDensity (F2.toBool ∘ pk) A.advice) * measured

/-- The probability of choosing the messages `m` on `pk` and, when then given the ciphertext `c`, of guessing `β`. -/
def prob (pk : Str S.pkLength) (m : F2 → Str ℓ) (c : Str S.ctLength) (β : F2) : ℝ :=
  expectation (proj fun z => z A.output = F2.toBool β) (A.guess.run (inputDensity (F2.toBool ∘ c) (A.memory pk m)))

/-- The probability of guessing which message was encrypted, minus 1/2. -/
def advantage : ℝ :=
  (S.game.ex fun (β, x, y) =>
    let pk := S.publicKey x
    ∑ m, A.prob pk m (S.encrypt pk (m β) y) β) - 1 / 2

end ChannelAdversary

/-- **Channels add no power.** Security against unitaries gives security against as many channels, with the same advantage. -/
def ChannelsAddNoPower : Prop :=
  ∀ (ℓ arity : ℕ) (S : Scheme ℓ) (T ε : ℝ), S.QuantumSecure (3 * arity) T ε →
    ∀ A : ChannelAdversary S arity, A.size ≤ T → A.advantage ≤ ε

end UnconditionalEncryption
