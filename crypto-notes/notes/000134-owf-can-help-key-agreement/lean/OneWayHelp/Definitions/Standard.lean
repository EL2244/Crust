import OneWayHelp.Definitions.Reductions

/-! # One-way functions and key agreement, as primitives -/

noncomputable section
namespace OneWayHelp
open Complexity Cryptography Filter

/-- Security is required either at all large lengths, or only at infinitely many. -/
inductive Security
  | ordinary
  | infinitelyOften

/-- To violate ordinary security, an adversary has to succeed with probability `n⁻ᵈ` for infinitely many `n`. To violate
infinitely-often security it has to do so for all large `n`. -/
def Security.Violated (success : ℕ → ℝ) (d : ℕ) : Security → Prop
  | ordinary => ∃ᶠ n : ℕ in atTop, 1 / (n : ℝ) ^ d ≤ success n
  | infinitelyOften => ∀ᶠ n : ℕ in atTop, 1 / (n : ℝ) ^ d ≤ success n

instance : Oracle Bool := ⟨fun b (_ : Unit) => b⟩

/-- To break a falsifiable primitive is to make an efficient challenger accept with non-negligible probability. The
challenger queries the implementation and the adversary. So it could rewind the adversary, unlike the challenger of
Definition 7.5. The helper's challenger, in `Helper.wins`, does not: it asks for each of two moves once, in order, and
each of its own messages takes polynomial time (`challenger_is_interactive` in `Sanity`). -/
def Primitive.Falsifiable (P : Primitive) : Prop :=
  ∃ challenger : P.Candidate → ∀ n, P.Adversary n → Law Bool,
    BlackBoxPPT (fun (O : P.Candidate × ∀ n, P.Adversary n) n => challenger O.1 n (O.2 n)) ∧
    ∀ x A d, P.Breaks x A d ↔ Security.ordinary.Violated (fun n => ((A n).bind (challenger x n)).pr (· = true)) d

/-! ## One-way functions -/

instance {ℓ : ℕ} : Oracle (Str ℓ → Str ℓ) := ⟨id⟩

/-- The probability that `A` finds a preimage of `f v`, for a uniform `v`. -/
def inverts {ℓ : ℕ} {Y : Type} (f : Str ℓ → Y) (A : Y → Str ℓ) : ℝ := (unif (Str ℓ)).pr fun v => f (A (f v)) = f v

/-- Length-preserving one-way functions. -/
abbrev OWF (s : Security) : Primitive where
  Candidate := ∀ ℓ, Str ℓ → Str ℓ
  Implements _ := True
  Adversary ℓ := Str ℓ → Str ℓ
  Breaks f A d := s.Violated (fun ℓ => (A ℓ).ex (inverts (f ℓ))) d

/-! ## Key agreement

A protocol is given by functions on bit strings, with the coins as an argument, so that it can be the output of a
black-box construction. As in Couteau, Farshim and Mahmoody, the key has to be unpredictable. -/

/-- The messages that have been sent. -/
abbrev Transcript : Type := List (List Bool)

/-- A party's next message and its final key, as functions of its coins and the transcript. -/
structure Party where
  say : List Bool × Transcript → List Bool
  key : List Bool × Transcript → List Bool

/-- A two-party protocol at one security parameter. The parties speak in turn, starting with Bob. -/
structure Exchange where
  /-- Each party has this many coins, and longer messages are cut to this length. -/
  size : ℕ
  /-- The number of messages. -/
  messages : ℕ
  alice : Party
  bob : Party

/-- The two numbers are written in unary, so they are polynomial in an efficient protocol. -/
instance : Oracle Exchange :=
  ⟨fun P => Sum.map (fun _ : Unit => (P.size, P.messages)) <|
    Sum.map (Sum.map P.alice.say P.alice.key) (Sum.map P.bob.say P.bob.key)⟩

/-- What an execution produces. -/
structure Exchange.Result where
  transcript : Transcript
  keyA : List Bool
  keyB : List Bool

/-- An eavesdropper guesses the key from the transcript. -/
abbrev Eavesdropper : Type := Transcript → List Bool

instance : Oracle Eavesdropper := ⟨id⟩

namespace Exchange
variable (P : Exchange)

/-- The first `i` messages, when Alice has the coins `a` and Bob has the coins `b`. -/
def history (a b : List Bool) : ℕ → Transcript
  | 0 => []
  | i + 1 =>
    let t := history a b i
    t ++ [(if i % 2 = 0 then P.bob.say (b, t) else P.alice.say (a, t)).take P.size]

/-- An execution with independent uniform coins. -/
def execution : Law Result :=
  law fun coins : (Fin P.size → Bool) × (Fin P.size → Bool) =>
    let a := List.ofFn coins.1
    let b := List.ofFn coins.2
    let t := P.history a b P.messages
    ⟨t, P.alice.key (a, t), P.bob.key (b, t)⟩

/-- The probability that the parties output the same key. -/
def agreement : ℝ := P.execution.pr fun r => r.keyA = r.keyB

/-- The probability that the eavesdropper outputs Bob's key. -/
def guessed (E : Eavesdropper) : ℝ := P.execution.pr fun r => E r.transcript = r.keyB

end Exchange

/-- Key agreement in which the parties agree with probability at least `ε ℓ`. -/
abbrev KA (ε : ℕ → ℝ) (s : Security) : Primitive where
  Candidate := ℕ → Exchange
  Implements P := ∀ ℓ, ε ℓ ≤ (P ℓ).agreement
  Adversary _ := Eavesdropper
  Breaks P A d := s.Violated (fun ℓ => (A ℓ).ex (P ℓ).guessed) d

/-- The results hold for every agreement probability between `1 / poly(ℓ)` and `1 - 2⁻ˡ⁻¹⁰`. -/
structure AgreementInRange (ε : ℕ → ℝ) : Prop where
  noticeable : ∃ c : ℕ, ∀ᶠ ℓ : ℕ in atTop, 1 / (ℓ : ℝ) ^ c ≤ ε ℓ
  imperfect : ∀ ℓ, ε ℓ ≤ 1 - 1 / 2 ^ (ℓ + 10)

end OneWayHelp
