import OneQuantumParty.Definitions.QuantumProtocols
import Shared.Cryptography.Definitions.Attackers
import Shared.LinearAlgebra.Definitions.Growth

/-!
# Fully black-box constructions from one-way functions (Definition 11.1)

In the paper the protocol and the reduction are families of quantum circuits of polynomial size. Here only the number of
their queries and messages, and the lengths of these, have to be polynomial. That allows more constructions, and so it
makes the separation stronger.
-/

noncomputable section
namespace OneQuantumParty
open Filter Shared Shared.Quantum Cryptography

/-- A length-preserving function on bit strings. -/
abbrev LengthPreserving := ∀ ℓ, Str ℓ → Str ℓ

/-- The strings of at most `s` bits. -/
abbrev ShortStr (s : ℕ) := Σ ℓ : Fin (s + 1), Str ℓ

/-- A string, cut off or padded with zeros to the length `s`. -/
def resize {ℓ : ℕ} (s : ℕ) (x : Str ℓ) : Str s := fun i => if h : i < ℓ then x ⟨i, h⟩ else 0

/-- The function `f` as an oracle for strings of at most `s` bits. A query may be a superposition of different
lengths. -/
def upTo (f : LengthPreserving) (s : ℕ) : ShortStr s → Str s := fun x => resize s (f x.1 x.2)

/-- A protocol for each security parameter. One polynomial bounds all the lengths, the queries and the messages. -/
structure ProtocolFamily : Type 1 where
  size : ℕ → ℕ
  size_poly : PolyBounded size
  protocol : ∀ κ, QuantumProtocol (ShortStr (size κ)) (Str (size κ)) (Str (size κ)) (Str (size κ))
  queries_le : ∀ κ, (protocol κ).AtMost (size κ)
  messages_le : ∀ κ, (protocol κ).messages ≤ size κ

namespace ProtocolFamily
variable (P : ProtocolFamily)

/-- The probability of an event when the protocol for `κ` is run with the function `f`. -/
def prob (f : LengthPreserving) (κ : ℕ) : Event (Str (P.size κ)) (Str (P.size κ)) → ℝ :=
  (P.protocol κ).prob (upTo f (P.size κ))

/-- An adversary is any function from security parameters and transcripts to keys. -/
abbrev Adversary := ∀ κ, List (Str (P.size κ)) → Str (P.size κ)

/-- A reduction of size `s` can query the function on a string of at most `s` bits, or the adversary on a security
parameter `κ ≤ s`, which it writes in unary, and a transcript. -/
abbrev Question (s : ℕ) := ShortStr s ⊕ Σ κ : Fin (s + 1), Fin (P.protocol κ).messages → Str (P.size κ)

instance (s : ℕ) : DecidableEq (P.Question s) := Classical.decEq _

/-- The function and the adversary as one oracle. Answers are cut off at `s` bits. Keys have polynomial length, so a
reduction that wants all of a key has only to choose a larger polynomial as its size. -/
def answer (f : LengthPreserving) (A : P.Adversary) (s : ℕ) : P.Question s → Str s
  | .inl x => upTo f s x
  | .inr ⟨κ, t⟩ => resize s (A κ (List.ofFn t))

/-- A reduction receives a string of `ℓ` bits, makes polynomially many quantum queries and returns a string of `ℓ`
bits. -/
structure Reduction : Type 1 where
  size : ℕ → ℕ
  size_poly : PolyBounded size
  algorithm : ∀ ℓ, Str ℓ → QueryAlgorithm (P.Question (size ℓ) × Str (size ℓ)) (Str ℓ)
  queries_le : ∀ ℓ y, (algorithm ℓ y).queries ≤ size ℓ

/-- The probability that the reduction finds a preimage of `f x`, for a uniform `x` of `ℓ` bits. -/
def Reduction.inverts {P : ProtocolFamily} (R : P.Reduction) (f : LengthPreserving) (A : P.Adversary) (ℓ : ℕ) : ℝ :=
  (unif (Str ℓ)).ex fun x => (R.algorithm ℓ (f ℓ x)).prob (standardOracle (P.answer f A (R.size ℓ))) (f ℓ · = f ℓ x)

end ProtocolFamily

/-- The protocol `P` and the reduction `R` are a fully black-box construction of `(c, c')`-key agreement. -/
structure IsBlackBox (c c' : ℕ → ℝ) (P : ProtocolFamily) (R : P.Reduction) : Prop where
  /-- With every function, the keys agree with probability at least `c`. -/
  correct : ∀ f κ, c κ ≤ P.prob f κ fun _ a b => a = b
  /-- Any adversary that infinitely often guesses the first party's key with probability `c'` lets `R` invert `f`. -/
  secure : ∀ f (A : P.Adversary),
    (∃ᶠ κ in atTop, c' κ ≤ P.prob f κ fun t a _ => A κ t = a) → ¬Negligible (R.inverts f A)

end OneQuantumParty
