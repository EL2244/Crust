import TriangleKeys.Definitions.Problems

/-! # Protocols and their security (Section 7) -/

noncomputable section
namespace TriangleKeys

/-- A protocol consists of a message from Alice and an answer from Bob, after which each of them outputs a bit. -/
structure Protocol (Message Secret Answer : Type) where
  /-- Alice's message, and what she keeps. -/
  alice : Law (Message × Secret)
  /-- Bob's answer, and his bit, which is the *key*. -/
  bob : Message → Law (Answer × F2)
  aliceBit : Secret × Answer → F2

namespace Protocol
variable {Message Secret Answer : Type} (P : Protocol Message Secret Answer)

/-- The probability that the two bits differ. -/
def error : ℝ :=
  P.alice.ex fun (message, secret) => (P.bob message).pr fun (answer, key) => P.aliceBit (secret, answer) ≠ key

/-- The transcript, together with the key. -/
def session : Law ((Message × Answer) × F2) :=
  P.alice.bind fun (message, _) => (P.bob message).map fun (answer, key) => ((message, answer), key)

/-- The probability that Eve, who reads the transcript, outputs the key, minus 1/2. -/
def advantage (eve : Message × Answer → Law F2) : ℝ :=
  (P.session.ex fun (transcript, key) => (eve transcript).pr (· = key)) - 1 / 2

/-- Alice sends one message and Bob answers it `t` times. This is the probability that they differ in some bit. -/
def errorOfMany (t : ℕ) : ℝ :=
  P.alice.ex fun (message, secret) =>
    ((P.bob message).iid (Fin t)).pr fun runs => ∃ j, P.aliceBit (secret, (runs j).1) ≠ (runs j).2

/-- Alice's message and Bob's `t` answers, together with his `t` bits. -/
def sessions (t : ℕ) : Law ((Message × (Fin t → Answer)) × Str t) :=
  P.alice.bind fun (message, _) =>
    ((P.bob message).iid (Fin t)).map fun runs => ((message, fun j => (runs j).1), fun j => (runs j).2)

/-- The advantage of a test that reads all the messages in telling Bob's `t` bits from uniform ones. -/
def advantageOfMany (t : ℕ) (test : (Message × (Fin t → Answer)) × Str t → Law F2) : ℝ :=
  Cryptography.advantage test (P.sessions t) (((P.sessions t).map Prod.fst).prod (unif (Str t)))

end Protocol

variable {Message Secret Answer : ℕ → Type} [∀ n, Written (Message n)] [∀ n, Written (Secret n)] [∀ n, Written (Answer n)]
  (m : Model) (sizes : Sizes) (P : ∀ n, Protocol (Message n) (Secret n) (Answer n))

/-- The parties have cost `Õ(n ^ ν)`, and they agree except with negligible probability. -/
structure Works (ν : ℝ) : Prop where
  alice : Implemented m ν fun n (_ : Unit) => (P n).alice
  bob : Implemented m ν fun n => (P n).bob
  aliceBit : HasExponent m ν fun n view => .pure ((P n).aliceBit view)
  error : Negligible fun n => (P n).error

/-- Eavesdroppers of cost `n ^ σ` have a polynomially small advantage, at the given sizes. -/
def Withstands (σ : ℝ) : Prop :=
  ∃ ξ > (0 : ℝ), ∀ eve : ∀ n, Message n × Answer n → Law F2, HasCost m (· ^ σ) eve →
    sizes.Satisfy fun n => |(P n).advantage (eve n)| < (n : ℝ) ^ (-ξ)

/-- `E` is a *security exponent*: for some `M = n ^ ν`, the protocol costs `Õ(M)` to run and `M ^ E` to break. -/
def HasSecurityExponent (E : ℝ) : Prop := ∃ ν > 0, Works m P ν ∧ Withstands m sizes P (ν * E)

/-- Alice's message is a public key for `n ^ ζ` bits, against tests of cost `n ^ σ`, whenever `ζ` is small enough. This exponent
is rational, so that an algorithm without advice can compute the number of bits from `n`. -/
def EncryptsManyBits (σ : ℝ) : Prop :=
  ∃ small > (0 : ℝ), ∀ ζ > (0 : ℚ), ζ < small →
    let t (n : ℕ) := ⌊(n : ℝ) ^ (ζ : ℝ)⌋₊
    (Negligible fun n => (P n).errorOfMany (t n)) ∧
    ∀ test : ∀ n, (Message n × (Fin (t n) → Answer n)) × Str (t n) → Law F2, HasCost m (· ^ σ) test →
      sizes.Satisfy fun n => (P n).advantageOfMany (t n) (test n) < (n : ℝ) ^ (-(ζ : ℝ))

end TriangleKeys
