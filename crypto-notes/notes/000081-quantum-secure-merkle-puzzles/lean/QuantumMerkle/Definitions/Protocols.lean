import Mathlib
import Shared.Cryptography.Definitions.KEM
import Shared.Cryptography.Definitions.Queries
import Shared.Quantum.Definitions.Queries

/-!
# Key agreement with a random oracle, against a quantum eavesdropper (Section 3.1)

`Str b` is the type of strings of `b` bits, where `+` is XOR. The oracle is a uniformly random function `H : X → Str b`,
and keys have `b` bits too.
-/

noncomputable section
namespace QuantumMerkle
open Cryptography Shared.Quantum

/-- A protocol with two messages is a key encapsulation mechanism for each value of the oracle. In `gen`, Alice draws her
message in `M₁` together with what she keeps in her memory `Mem`. In `encaps`, Bob draws his reply in `M₂` and his key. In
`decaps`, Alice computes her key. The parties' queries and running time are the subject of `Definitions.Programs`. -/
abbrev Protocol (X : Type) (b : ℕ) (M₁ Mem M₂ : Type) : Type := (X → Str b) → KEM M₁ Mem M₂ (Str b)

/-- A way to write the elements of `α` as elements of `β`, so that they can be read back. -/
structure Format (α β : Type) where
  write : α → β
  read : β → α
  read_write : ∀ a, read (write a) = a

namespace Protocol
variable {X M₁ Mem M₂ X' M₁' Mem' M₂' : Type} {b : ℕ} (P : Protocol X b M₁ Mem M₂)

section
variable [Fintype X]

/-- The probability that Alice does not output Bob's key. -/
def error : ℝ := (randomOracle X (Str b)).ex fun H => (P H).error

variable [DecidableEq X]

/-- Eve sees the two messages and a challenge, runs a quantum algorithm with queries `|x, y⟩ ↦ |x, y + H x⟩`, and outputs
a bit. Her advantage compares a challenge that is Bob's key with one that is uniform and independent. -/
def advantage (Eve : M₁ × M₂ → Str b → QueryAlgorithm (X × Str b) Bool) : ℝ :=
  |(randomOracle X (Str b)).ex fun H => (P H).session.ex fun (messages, key) =>
    (Eve messages key).acceptance (standardOracle H) -
      (unif (Str b)).ex fun random => (Eve messages random).acceptance (standardOracle H)|

/-- Every eavesdropper that makes at most `T` quantum queries has advantage at most `ε`. Her computation is unlimited. -/
def Secure (T : ℕ) (ε : ℝ) : Prop :=
  ∀ Eve, (∀ messages challenge, QueryAlgorithm.queries (Eve messages challenge) ≤ T) → P.advantage Eve ≤ ε

end

/-- The protocol with `t` copies (Section 6). They run in parallel with independent coins, copy `j` uses the oracle
`H (j, ·)`, and each party outputs the XOR of its keys. -/
def copies (t : ℕ) : Protocol (Fin t × X) b (Fin t → M₁) (Fin t → Mem) (Fin t → M₂) := fun H =>
  let copy (j : Fin t) := P fun x => H (j, x)
  { gen := (Law.pi fun j => (copy j).gen).map fun r => (fun j => (r j).1, fun j => (r j).2)
    encaps := fun first => (Law.pi fun j => (copy j).encaps (first j)).map fun r => (fun j => (r j).1, ∑ j, (r j).2)
    decaps := fun memory second => some (∑ j, ((copy j).decaps (memory j) (second j)).getD 0) }

/-- The same protocol, with its queries, its messages and Alice's memory written in the given formats. -/
def written (query : Format X X') (first : Format M₁ M₁') (memory : Format Mem Mem') (second : Format M₂ M₂') :
    Protocol X' b M₁' Mem' M₂' := fun H =>
  let original := P fun x => H (query.write x)
  { gen := original.gen.map fun r => (first.write r.1, memory.write r.2)
    encaps := fun m => (original.encaps (first.read m)).map fun r => (second.write r.1, r.2)
    decaps := fun s m => original.decaps (memory.read s) (second.read m) }

end Protocol
end QuantumMerkle
