import OneWayActions.Definitions.Oracles
import Shared.Cryptography.Definitions.Protocols
import Shared.Cryptography.Definitions.Encryption

/-!
# Key agreement relative to an oracle

The paper's eavesdropper is handed the description of a protocol, as a list of gates (Section 4). The second half of this
file has the usual notions of key agreement and encryption, whose parties are machines.
-/

noncomputable section
namespace OneWayActions
open Complexity Cryptography Filter

/-! ## Protocols as lists of gates -/

/-- There are two parties, and `!p` is the one that is not `p`. -/
abbrev Party : Type := Bool
abbrev alice : Party := false
abbrev bob : Party := true

/-- One step of a party. Each party has its own wires, which are numbered backwards from the newest. Every step makes one new
wire: for the other party if it is a `send`, and otherwise for the party itself. -/
inductive Step
  /-- Toss a fair coin. -/
  | coin
  /-- Apply any function to two wires. -/
  | gate (f : Bool → Bool → Bool) (i j : ℕ)
  /-- Ask the oracle about the string on these wires. -/
  | ask (wires : List ℕ)
  /-- Send a wire over the public channel. -/
  | send (i : ℕ)

instance : Coded Step :=
  .comap (β := Unit ⊕ ((Bool → Bool → Bool) × ℕ × ℕ) ⊕ List ℕ ⊕ ℕ)
    (fun | .coin => .inl () | .gate f i j => .inr (.inl (f, i, j)) | .ask l => .inr (.inr (.inl l))
         | .send i => .inr (.inr (.inr i)))
    (by rintro (_ | _ | _ | _) (_ | _ | _ | _) <;> simp)

/-- A protocol is a list of steps, each with the party that takes it. It may have any number of messages. -/
abbrev CircuitProtocol : Type := List (Party × Step)

/-- The state of a run: the values on each party's wires, newest first, and the bits that have been sent. -/
structure Run where
  wires : Party → List Bool
  transcript : List Bool

namespace Run
variable (r : Run) (p : Party)

/-- A wire that does not exist reads 0. -/
def wire (i : ℕ) : Bool := (r.wires p).getD i false

/-- A party's key is its newest wire. -/
def key : Bool := (r.wires p).headD false

/-- The party `p` gets a new wire with the value `b`. -/
def push (b : Bool) : Run := { r with wires := Function.update r.wires p (b :: r.wires p) }

/-- The party `p` takes a step. A bit that is sent becomes a wire of the other party. -/
def step (O : Oracle) : Step → Law Run
  | .coin => (unif Bool).map (r.push p)
  | .gate f i j => pure (r.push p (f (r.wire p i) (r.wire p j)))
  | .ask wires => pure (r.push p (O (wires.map (r.wire p))))
  | .send i => pure { r.push (!p) (r.wire p i) with transcript := r.transcript ++ [r.wire p i] }

end Run

/-- The law of the state at the end of the protocol. -/
def CircuitProtocol.run (P : CircuitProtocol) (O : Oracle) : Law Run :=
  P.foldlM (fun r (p, s) => r.step p O s) ⟨fun _ => [], []⟩

namespace Oracle
variable (O : Oracle)

/-- **There is no key agreement.** One probabilistic polynomial-time eavesdropper, given the description of any protocol in
which the parties agree with probability at least 0.98, guesses Bob's bit from the transcript with probability above 0.6. -/
def BreaksEveryProtocol : Prop :=
  ∃ eve : CircuitProtocol × List Bool → Law Bool, O.Draws eve ∧
    ∀ P : CircuitProtocol, 0.98 ≤ (P.run O).pr (fun r => r.key alice = r.key bob) →
      0.6 < (P.run O).ex fun r => (eve (P, r.transcript)).pr (· = r.key bob)

end Oracle

/-! ## Key agreement and encryption by machines

We are going to rule these out, so we ask little of them. They may err with probability 0.02, Eve may guess the bit with
probability 0.58, and both are asked only for infinitely many `n`, which may depend on Eve. (The bit is Alice's, whereas 0.6
above is for Bob's. That accounts for the difference of 0.02.) -/

/-- A class of eavesdroppers. An eavesdropper turns what she sees into a random guess of a bit. -/
abbrev Eavesdroppers : Type 1 := ∀ {View : Type} [Coded View], (View → Law F2) → Prop

namespace Oracle
variable (O : Oracle)

/-- The parties of the protocol are polynomial-time machines with the oracle. -/
structure Runs {A B : ℕ → Type} [∀ n, Coded (A n)] [∀ n, Coded (B n)] {m : ℕ → ℕ}
    (P : ∀ n, Protocol (A n) (B n) (Str (m n)) F2) : Prop where
  messages : PolyTime fun n => (P n).messages
  secretA : O.Draws fun n => (P n).secretA
  secretB : O.Draws fun n => (P n).secretB
  sayA : O.Efficient fun n => (P n).sayA.uncurry
  sayB : O.Efficient fun n => (P n).sayB.uncurry
  keyA : O.Efficient fun n => (P n).keyA.uncurry
  keyB : O.Efficient fun n => (P n).keyB.uncurry

/-- Some efficient protocol agrees on a bit that none of the `eves` can guess well. -/
def HasKeyAgreementAgainst (eves : Eavesdroppers) : Prop :=
  ∃ (a b m : ℕ → ℕ) (P : ∀ n, Protocol (Str (a n)) (Str (b n)) (Str (m n)) F2), O.Runs P ∧
    ∀ eve : (Σ n, Fin (P n).messages → Str (m n)) → Law F2, eves eve → ∃ᶠ n in atTop,
      (P n).error ≤ 0.02 ∧ ((P n).session.ex fun (transcript, key) => (eve ⟨n, transcript⟩).pr (· = key)) ≤ 0.58

/-- Some efficient public-key scheme encrypts a bit that none of the `eves` can guess well. -/
def HasEncryptionAgainst (eves : Eavesdroppers) : Prop :=
  ∃ (p s c : ℕ → ℕ) (E : ∀ n, Encryption (Str (p n)) (Str (s n)) F2 (Str (c n))),
    (O.Draws fun n => (E n).gen) ∧ (O.Draws fun x : Σ n, Str (p n) × F2 => (E x.1).enc x.2.1 x.2.2) ∧
    (O.Efficient fun n => (E n).dec.uncurry) ∧
    ∀ eve : (Σ n, Str (p n) × Str (c n)) → Law F2, eves eve → ∃ᶠ n in atTop,
      (E n).Correct 0.02 ∧ ((unif F2).ex fun m => ((E n).view fun _ => m).ex fun v => (eve ⟨n, v⟩).pr (· = m)) ≤ 0.58

/-- **Key agreement relative to the oracle:** the eavesdroppers are polynomial-time machines with the oracle. -/
def HasKeyAgreement : Prop := O.HasKeyAgreementAgainst O.Draws

/-- **Public-key encryption relative to the oracle.** -/
def HasEncryption : Prop := O.HasEncryptionAgainst O.Draws

end Oracle
end OneWayActions
