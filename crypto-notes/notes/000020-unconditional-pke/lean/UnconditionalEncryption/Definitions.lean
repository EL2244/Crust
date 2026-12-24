import Shared.Complexity.Circuit.Bool
import Shared.Complexity.Definitions.Netlist
import Shared.Probability.Definitions
import Shared.Quantum.Definitions.Circuits

/-!
# Encryption schemes and their adversaries

This is Section 10 of the paper. Bits are elements of `F2`, which is `ZMod 2`. A `Netlist ι κ` is a Boolean circuit with inputs `ι`
and outputs `κ`. Each gate applies any function to two wires, depth and fan-out are unrestricted, and any input, constant or gate
can be an output.
-/

noncomputable section
namespace UnconditionalEncryption
open Complexity Matrix Shared.Quantum

/-- Strings of `n` bits. -/
abbrev Str (n : ℕ) : Type := Fin n → F2

/-- The number of gates of a Boolean circuit. -/
def gates {ι κ : Type} (C : Netlist ι κ) : ℕ := C.1

/-! ## Schemes -/

/-- A public-key encryption scheme for messages of `ℓ` bits: five lengths and three Boolean circuits. -/
structure Scheme (ℓ : ℕ) : Type where
  (genCoins encCoins pkLength skLength ctLength : ℕ)
  gen : Netlist (Fin genCoins) (Fin pkLength ⊕ Fin skLength)
  enc : Netlist (Fin pkLength ⊕ Fin ℓ ⊕ Fin encCoins) (Fin ctLength)
  dec : Netlist (Fin skLength ⊕ Fin ctLength) (Fin ℓ)

namespace Scheme
variable {ℓ : ℕ} (S : Scheme ℓ)

set_option synthInstance.maxSize 512 in
/-- A scheme is written down as its five lengths followed by its three circuits. -/
instance : Coded (Scheme ℓ) :=
  .comap (β := Σ a b p s c : ℕ, Netlist (Fin a) (Fin p ⊕ Fin s) × Netlist (Fin p ⊕ Fin ℓ ⊕ Fin b) (Fin c) ×
      Netlist (Fin s ⊕ Fin c) (Fin ℓ))
    (fun S => ⟨S.genCoins, S.encCoins, S.pkLength, S.skLength, S.ctLength, S.gen, S.enc, S.dec⟩)
    (by rintro ⟨⟩ ⟨⟩ ⟨⟩; rfl)

/-- The size counts every gate, every coin, and every bit of the keys, the message and the ciphertext. -/
def size : ℕ :=
  gates S.gen + gates S.enc + gates S.dec + S.genCoins + S.encCoins + S.pkLength + S.skLength + ℓ + S.ctLength

/-- The public key generated from the coins `x`. -/
def publicKey (x : Str S.genCoins) : Str S.pkLength := fun i => S.gen.run x (.inl i)

/-- The secret key generated from the coins `x`. -/
def secretKey (x : Str S.genCoins) : Str S.skLength := fun i => S.gen.run x (.inr i)

/-- The encryption of `m` under `pk` with the coins `y`. -/
def encrypt (pk : Str S.pkLength) (m : Str ℓ) (y : Str S.encCoins) : Str S.ctLength :=
  S.enc.run (Sum.elim pk (Sum.elim m y))

/-- The decryption of `c` with `sk`. -/
def decrypt (sk : Str S.skLength) (c : Str S.ctLength) : Str ℓ := S.dec.run (Sum.elim sk c)

/-- Every message is decrypted correctly, whatever the coins. -/
def PerfectlyCorrect : Prop := ∀ x m y, S.decrypt (S.secretKey x) (S.encrypt (S.publicKey x) m y) = m

/-- The coins of the IND-CPA game: the bit that selects the message, and the coins of key generation and of encryption. -/
def game : Law (F2 × Str S.genCoins × Str S.encCoins) := unif _

end Scheme

variable {ℓ : ℕ} {S : Scheme ℓ}

/-! ## Boolean adversaries -/

/-- The first circuit reads the public key, and outputs two messages and a state. The second reads the state and the
ciphertext, and outputs a guess. The length of the state is not counted, so it can hold every wire of the first circuit.
Coins would not help, since the best ones can be wired in. -/
structure BooleanAdversary (S : Scheme ℓ) : Type where
  stateLength : ℕ
  choose : Netlist (Fin S.pkLength) (F2 × Fin ℓ ⊕ Fin stateLength)
  guess : Netlist (Fin stateLength ⊕ Fin S.ctLength) Unit

namespace BooleanAdversary
variable (A : BooleanAdversary S)

def size : ℕ := gates A.choose + gates A.guess

/-- Message number `β`, as chosen after seeing `pk`. -/
def message (pk : Str S.pkLength) (β : F2) : Str ℓ := fun i => A.choose.run pk (.inl (β, i))

/-- The guess after seeing `pk` and then the ciphertext `c`. -/
def output (pk : Str S.pkLength) (c : Str S.ctLength) : F2 :=
  A.guess.run (Sum.elim (fun i => A.choose.run pk (.inr i)) c) ()

/-- The probability of guessing which message was encrypted, minus 1/2. -/
def advantage : ℝ :=
  (S.game.pr fun (β, x, y) =>
    let pk := S.publicKey x
    A.output pk (S.encrypt pk (A.message pk β) y) = β) - 1 / 2

end BooleanAdversary

/-- No Boolean adversary of at most `T` gates has advantage above `ε`. -/
def Scheme.Secure (S : Scheme ℓ) (T ε : ℝ) : Prop := ∀ A : BooleanAdversary S, A.size ≤ T → A.advantage ≤ ε

/-! ## Quantum adversaries

A gate is an arbitrary unitary on at most `arity` qubits, and the theorems hold for every constant arity. The paper's gates are
channels on two qubits. `Statements/Wires` states that these add no power. Basis states are labeled by truth values, and
`F2.toBool` takes 0 to `false` and 1 to `true`. -/

/-- The first circuit acts on the public key and on any number of ancillas, which start in an arbitrary state, the advice.
Then the qubits `messages` are measured. The second circuit acts on the ciphertext and all the earlier qubits, and the
qubit `output` is measured. -/
structure QuantumAdversary (S : Scheme ℓ) (arity : ℕ) : Type where
  ancillas : ℕ
  advice : Ket (Fin ancillas → Bool)
  advice_isState : IsState advice
  choose : QCircuit (gatesOn arity) (Fin S.pkLength ⊕ Fin ancillas)
  messages : F2 → Fin ℓ → Fin S.pkLength ⊕ Fin ancillas
  guess : QCircuit (gatesOn arity) (Fin S.ctLength ⊕ Fin S.pkLength ⊕ Fin ancillas)
  output : Fin S.ctLength ⊕ Fin S.pkLength ⊕ Fin ancillas

namespace QuantumAdversary
variable {arity : ℕ} (A : QuantumAdversary S arity)

/-- Only gates are counted. Ancillas, advice and measurements are free. -/
def size : ℕ := A.choose.length + A.guess.length

/-- What is left when the first circuit has read `pk` and the measurement has given the messages `m`. Its squared length is
the probability of these messages. -/
def memory (pk : Str S.pkLength) (m : F2 → Str ℓ) : Ket (Fin S.pkLength ⊕ Fin A.ancillas → Bool) :=
  proj (fun z => ∀ β i, z (A.messages β i) = F2.toBool (m β i)) *ᵥ (A.choose.op *ᵥ inputState (F2.toBool ∘ pk) A.advice)

/-- The probability of choosing the messages `m` on `pk` and, when then given the ciphertext `c`, of guessing `β`. -/
def prob (pk : Str S.pkLength) (m : F2 → Str ℓ) (c : Str S.ctLength) (β : F2) : ℝ :=
  outcomeProb (A.guess.op *ᵥ inputState (F2.toBool ∘ c) (A.memory pk m)) fun z => z A.output = F2.toBool β

/-- The probability of guessing which message was encrypted, minus 1/2. -/
def advantage : ℝ :=
  (S.game.ex fun (β, x, y) =>
    let pk := S.publicKey x
    ∑ m, A.prob pk m (S.encrypt pk (m β) y) β) - 1 / 2

end QuantumAdversary

/-- No quantum adversary of at most `T` gates has advantage above `ε`. -/
def Scheme.QuantumSecure (S : Scheme ℓ) (arity : ℕ) (T ε : ℝ) : Prop :=
  ∀ A : QuantumAdversary S arity, A.size ≤ T → A.advantage ≤ ε

end UnconditionalEncryption
