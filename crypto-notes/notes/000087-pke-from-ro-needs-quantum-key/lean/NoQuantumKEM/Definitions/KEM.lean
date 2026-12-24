import Shared.Probability.Definitions
import Shared.Quantum.Definitions.Queries

/-!
# Key encapsulation in the quantum random oracle model

This is Section 6.1 of the paper. The oracle is a uniform function `H : X → Y`, and a query is |x, y⟩ ↦ |x, y + H x⟩.
The paper takes `Y` to be the strings of λ bits. Here it is any finite abelian group.

An algorithm is a `QueryChannel` of the shared library. It receives a quantum register, alternates between queries and
unitaries of its own, and returns a quantum register. Only its queries are counted. A classical input picks one of a
family of algorithms, and a classical output is a register that is measured in the computational basis.
-/

noncomputable section
namespace NoQuantumKEM
open Shared.Quantum
open Fintype (card)
open scoped Kronecker

/-- A nonempty finite set. For a quantum register it labels the basis, so `S` qubits are a set of size `2 ^ S`. -/
structure Register : Type 1 where
  Basis : Type
  [fintype : Fintype Basis]
  [decidableEq : DecidableEq Basis]
  [nonempty : Nonempty Basis]

attribute [instance] Register.fintype Register.decidableEq Register.nonempty

instance : CoeSort Register Type := ⟨Register.Basis⟩

/-! ## Algorithms that output a string and a state

Such an algorithm has no input. Its input register is `Unit`, whose only state is the matrix `1`. -/

section
variable {Q Text State : Type} [Fintype Q] [DecidableEq Q] [Fintype Text] [DecidableEq Text] [Fintype State]
  [DecidableEq State]

/-- The probability that `A`, with the oracle `O`, outputs the string `s`. -/
def probOf (A : QueryChannel Q Unit (Text × State)) (O : Op Q) (s : Text) : ℝ := A.prob O 1 (·.1 = s)

/-- The state that comes with the string `s`, multiplied by the probability of `s`. -/
def stateWith (A : QueryChannel Q Unit (Text × State)) (O : Op Q) (s : Text) : Op State := branch (A.run O 1) s

/-- The probability that `B`, when it is given the state, outputs the string. -/
def recovery (A : QueryChannel Q Unit (Text × State)) (B : QueryChannel Q State Text) (O : Op Q) : ℝ :=
  ∑ s, B.prob O (stateWith A O s) (· = s)

end

/-! ## Key encapsulation -/

/-- **Definition 6.1.** A key encapsulation mechanism. The public key and the encapsulated key are measured. The secret
key and the ciphertext are quantum states. -/
structure KEM (X Y : Register) : Type 1 where
  (PublicKey SecretKey Key Ciphertext : Register)
  gen : QueryChannel (X × Y) Unit (PublicKey × SecretKey)
  enc : PublicKey → QueryChannel (X × Y) Unit (Key × Ciphertext)
  dec : PublicKey → QueryChannel (X × Y) (SecretKey × Ciphertext) Key

namespace KEM
variable {X Y : Register} [AddCommGroup Y] (M : KEM X Y)

/-- The probability, over the oracle and all measurements, that `enc` and `dec` output the same key. -/
def completeness : ℝ :=
  (unif (X → Y)).ex fun H =>
    let O := standardOracle H
    ∑ pk, ∑ K, (M.dec pk).prob O (stateWith M.gen O pk ⊗ₖ stateWith (M.enc pk) O K) (· = K)

/-- An eavesdropper is given the public key and the ciphertext, and outputs a key. -/
abbrev Eavesdropper : Type 1 := M.PublicKey → QueryChannel (X × Y) M.Ciphertext M.Key

/-- The probability, over the oracle and all measurements, that `enc` and `eve` output the same key. -/
def success (eve : M.Eavesdropper) : ℝ :=
  (unif (X → Y)).ex fun H =>
    let O := standardOracle H
    ∑ pk, probOf M.gen O pk * recovery (M.enc pk) (eve pk) O

/-- The hypotheses of Theorem 1.1. -/
structure HasSize (S n : ℕ) : Prop where
  /-- `enc` and `dec` make at most `n` queries in total. -/
  queries : ∀ pk, (M.enc pk).queries + (M.dec pk).queries ≤ n
  /-- The public key has at most `S` bits and the secret key at most `S` qubits, or else `gen` makes at most
  `S / (λ + log |X|)` queries, where `λ = log |Y|`. -/
  keys : (card M.PublicKey ≤ 2 ^ S ∧ card M.SecretKey ≤ 2 ^ S) ∨ M.gen.queries * Real.logb 2 (card Y * card X) ≤ S

end KEM

end NoQuantumKEM
