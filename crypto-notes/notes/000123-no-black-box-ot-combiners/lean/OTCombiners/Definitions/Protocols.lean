import Shared.Cryptography.Definitions.Levels
import Shared.Probability.Definitions
/-!
# OT protocols, and what it means to break one

This is the first half of Section 4. Nothing in this file has to be computable.
-/
noncomputable section
namespace OTCombiners

abbrev Bitstring := List Bool

/-- Strings of exactly `n` bits. -/
abbrev Tape (n : ℕ) := Fin n → Bool

/-- Alice is the sender and Bob is the receiver. -/
inductive Party
  | alice
  | bob
deriving DecidableEq

/-- The length of the random tapes, the number of messages and the length of each message, as functions of the
security parameter. -/
structure Shape where
  tape : ℕ → ℕ
  messages : ℕ → ℕ
  length : ℕ → ℕ

/-- What a party has seen so far. -/
structure View where
  κ : ℕ
  input : Bitstring
  tape : Bitstring
  messages : List Bitstring

/-- An OT protocol, secure or not. -/
structure OT (s : Shape) where
  /-- The next message, as a function of the view of the party whose turn it is. -/
  next : (v : View) → Tape (s.length v.κ)
  /-- Bob's output, as a function of his view at the end. -/
  output : View → Bool

/-- The parties take turns, and Bob starts. -/
def speaker (i : ℕ) : Party := if i % 2 = 0 then .bob else .alice

/-- Alice's two bits and her tape, and Bob's choice and his tape. -/
abbrev Inputs (n : ℕ) := ((Bool → Bool) × Tape n) × (Bool × Tape n)

namespace Inputs
variable {n : ℕ} (e : Inputs n)

abbrev bit : Bool → Bool := e.1.1
abbrev choice : Bool := e.2.1

def view (κ : ℕ) : Party → List Bitstring → View
  | .alice, messages => ⟨κ, [e.bit false, e.bit true], List.ofFn e.1.2, messages⟩
  | .bob, messages => ⟨κ, [e.choice], List.ofFn e.2.2, messages⟩

/-- The bit that a party must not learn. -/
def hiddenFrom : Party → Bool
  | .alice => e.choice
  | .bob => e.bit (!e.choice)

end Inputs

namespace OT
variable {s : Shape} (P : OT s)

/-- The first `i` messages of an honest execution. -/
def transcript (κ : ℕ) (e : Inputs (s.tape κ)) : ℕ → List Bitstring
  | 0 => []
  | i + 1 => transcript κ e i ++ [List.ofFn (P.next (e.view κ (speaker i) (transcript κ e i)))]

/-- The view of a party at the end of an honest execution. -/
def view (κ : ℕ) (p : Party) (e : Inputs (s.tape κ)) : View := e.view κ p (P.transcript κ e (s.messages κ))

/-- The probability, over uniform inputs and tapes, that Bob does not output the bit that he chose. -/
def error (κ : ℕ) : ℝ := (unif (Inputs (s.tape κ))).pr fun e => P.output (P.view κ .bob e) ≠ e.bit e.choice

/-- The advantage of the function `Z` as a semi-honest party `p`: it is given the view and guesses the hidden bit. -/
def advantage (p : Party) (Z : View → Bool) (κ : ℕ) : ℝ :=
  (unif (Inputs (s.tape κ))).pr (fun e => Z (P.view κ p e) = e.hiddenFrom p) - 1 / 2

/-- The protocol never makes an error. -/
def IsCorrect : Prop := ∀ κ, P.error κ = 0

end OT

/-- The positive part of `f` is not negligible. In other words, `f` is at least an inverse polynomial infinitely often
(`nonNegligible_iff`). -/
def NonNegligible (f : ℕ → ℝ) : Prop := ¬ Cryptography.Negligible fun κ => max (f κ) 0

/-- `Z` breaks the protocol as a semi-honest party `p`. A constant guess breaks a protocol that often errs. -/
def OT.BrokenBy {s : Shape} (P : OT s) (p : Party) (Z : View → Bool) : Prop :=
  NonNegligible fun κ => P.advantage p Z κ + P.error κ

end OTCombiners
