import MerklePuzzles.Definitions.Problems

/-! # Protocols, and security under a worst-case assumption -/

noncomputable section
namespace MerklePuzzles
open Filter

/-- A protocol with two messages for agreeing on a bit. -/
structure Protocol (First Secret Second : Type) where
  /-- Alice's message, and what she keeps. -/
  alice : Law (First × Secret)
  /-- Bob's answer, and his bit. -/
  bob : First → Law (Second × Bool)
  aliceBit : Secret × Second → Bool

namespace Protocol
variable {First Secret Second : Type} (P : Protocol First Secret Second)

/-- The probability that the two bits differ. -/
def error : ℝ :=
  P.alice.ex fun (message, secret) => (P.bob message).pr fun (answer, bit) => P.aliceBit (secret, answer) ≠ bit

/-- The probability that Eve, who reads both messages, outputs Bob's bit, minus 1/2. -/
def advantage (eve : First × Second → Law Bool) : ℝ :=
  (P.alice.ex fun (message, _) => (P.bob message).ex fun (answer, bit) => (eve (message, answer)).pr (· = bit)) - 1 / 2

end Protocol

/-- The probability that `inverter` finds a preimage of `f x`, for uniform `x`. -/
def inversion {a b : ℕ} (f : BitString a → BitString b) (inverter : BitString b → Law (BitString a)) : ℝ :=
  (unif (BitString a)).ex fun x => (inverter (f x)).pr (f · = f x)

variable (n : ℕ → ℕ)

/-- Under the `T`-hardness of the problem `P`, attackers of cost `S` have success below `ε`. The assumption and the
conclusion are in the same model and at the same length. -/
structure SecureUnder (P : ℕ → Problem) (T : ℕ → ℝ) {X Y : ℕ → Type} [∀ N, Written (X N)] [∀ N, Written (Y N)]
    (success : ∀ N, (X N → Law (Y N)) → ℝ) (S ε : ℕ → ℝ) : Prop where
  /-- At every large length at which no circuit of size `T` solves the problem, no circuit of size `S` succeeds. -/
  circuits : ∀ᶠ N in atTop, (¬ ∃ A, InSize A (T N) ∧ (P N).SolvedBy A) →
    ∀ attacker, InSize attacker (S N) → success N attacker < ε N
  /-- For every program of time `S`, some program of time `T` solves the problem at every large length at which the
  first one succeeds. -/
  programs : ∀ attacker, InTime n attacker S → ∃ A, InTime n A T ∧
    ∀ᶠ N in atTop, ε N ≤ success N (attacker N) → (P N).SolvedBy (A N)

section
variable {First Secret Second : ℕ → Type} [∀ N, Written (First N)] [∀ N, Written (Secret N)] [∀ N, Written (Second N)]
  (protocol : ∀ N, Protocol (First N) (Secret N) (Second N))

/-- Each step of the protocol is explicit and has the cost `M`, and the error is negligible. -/
structure Works (M : ℕ → ℝ) : Prop where
  alice : Explicit n (fun N (_ : Unit) => (protocol N).alice) M
  bob : Explicit n (fun N => (protocol N).bob) M
  aliceBit : Explicit n (fun N view => .pure ((protocol N).aliceBit view)) M
  error : ∀ C : ℝ, ∀ᶠ N in atTop, (protocol N).error ≤ M N ^ (-C)

/-- **The protocol has the security exponent `E`** (Definition 8.3). It works at the cost `M = n ^ μ`, and under the
`n ^ τ`-hardness of any of the `problems`, eavesdroppers of cost `M ^ E` have advantage below `M ^ (-x)`. -/
def HasGap (problems : Set (ℕ → Problem)) (τ μ E : ℝ) : Prop :=
  let M (N : ℕ) : ℝ := n N ^ μ
  Works n protocol M ∧ ∃ x > (0 : ℝ),
    ∀ P ∈ problems, SecureUnder n P (n · ^ τ) (fun N => (protocol N).advantage) (M · ^ E) (M · ^ (-x))

/-- An eavesdropper of cost `S`, in both models, guesses Bob's bit except with negligible probability. -/
def BrokenAt (S : ℕ → ℝ) : Prop :=
  ∃ eve, Explicit n eve S ∧ ∀ C : ℝ, ∀ᶠ N in atTop, 1 / 2 - (n N : ℝ) ^ (-C) ≤ (protocol N).advantage (eve N)

end

/-- **Key exchange with the security exponent `E`.** Some protocol on strings of bits has this gap. Both messages and
Alice's secret have the same length, so that Eve knows every length that the parties know. -/
def GivesKeyExchange (problems : Set (ℕ → Problem)) (τ E : ℝ) : Prop :=
  ∃ (l : ℕ → ℕ) (protocol : ∀ N, Protocol (BitString (l N)) (BitString (l N)) (BitString (l N))),
    ∃ μ > 0, HasGap n protocol problems τ μ E

/-- **A one-way function with the security exponent `E`.** Drawing an input and evaluating the function have a cost
`M = n ^ μ`. Under the same assumption, inverters of cost `M ^ E` succeed with probability below `M ^ (-x)`. -/
def GivesOneWayFunction (problems : Set (ℕ → Problem)) (τ E : ℝ) : Prop :=
  ∃ μ > (0 : ℝ), ∃ x > (0 : ℝ), ∃ (a b : ℕ → ℕ) (f : ∀ N, BitString (a N) → BitString (b N)),
    let M (N : ℕ) : ℝ := n N ^ μ
    Explicit n (fun N (_ : Unit) => unif (BitString (a N))) M ∧
    Explicit n (fun N input => .pure (f N input)) M ∧
    ∀ P ∈ problems, SecureUnder n P (n · ^ τ) (fun N => inversion (f N)) (M · ^ E) (M · ^ (-x))

end MerklePuzzles
