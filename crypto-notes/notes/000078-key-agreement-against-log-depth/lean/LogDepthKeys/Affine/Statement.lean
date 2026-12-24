import LogDepthKeys.Definitions

/-!
# Many affine messages in the depth of one (Section 4, Theorem 7.8)

This is a step of the proof, and need not be read to trust Theorem 1.1.
-/

noncomputable section

namespace LogDepthKeys

open Complexity Filter Real Matrix Function

/-- The secret matrix and vector of the sender of an affine message. -/
abbrev AffineInput (ι : Type) : Type := Matrix ι ι F2 × (ι → F2)

variable {ι : Type} [Fintype ι] {M : ℕ}

/-- The plain messages: `plain x (j + 1) = A * plain x j + b`, where `x j = (A, b)`. The first is `plain x 1`. -/
def plain (x : ℕ → AffineInput ι) : ℕ → ι → F2
  | 0 => 0
  | j + 1 => (x j).1 *ᵥ plain x j + (x j).2

/-- A way to hold a conversation of `M` affine messages in which nobody adds up a sum, and which reveals nothing but the
plain messages. The encoded message `j`, counted from 0, stands for `plain x (j + 1)`. -/
structure AffineEncoding (ι : Type) [Fintype ι] (M : ℕ) where
  /-- The number of coins for one message. -/
  coins : ℕ
  /-- The number of bits in one message. -/
  length : ℕ
  /-- The encoded messages, given the input and the coins of the sender of each. -/
  send : (ℕ → AffineInput ι) → (Fin M → Str coins) → Fin M × Fin length → F2
  /-- (a) Each bit is `α y + β` for a single bit `y` of an earlier message, or just `β`. The coefficients are fixed
  linear forms in the sender's input and coins. Once they are prepared, a message takes depth 2. -/
  is_label : ∀ b : Fin M × Fin length, ∃ (α β : AffineInput ι × Str coins →ₗ[F2] F2) (b' : Fin M × Fin length),
    (b'.1 < b.1 ∨ α = 0) ∧ ∀ x r, send x r b = α (x b.1, r b.1) * send x r b' + β (x b.1, r b.1)
  /-- (b) Fix all inputs and all coins, except the coins `s` of one message. Then the distribution of that message
  depends only on the plain message for which it stands, and on the encoded messages before it. -/
  hides_input : ∀ (j : Fin M) x x' r r', plain x (j + 1) = plain x' (j + 1) →
    (∀ b, b.1 < j → send x r b = send x' r' b) →
    (law fun s l => send x (update r j s) (j, l)) = law fun s l => send x' (update r' j s) (j, l)

/-- The matrices, vectors and coins of all the senders, as one string of bits. -/
def inputBits {c : ℕ} (x : ℕ → AffineInput ι) (r : Fin M → Str c) : Fin M × (ι × ι ⊕ ι ⊕ Fin c) → F2
  | (j, .inl (i, i')) => (x j).1 i i'
  | (j, .inr (.inl i)) => (x j).2 i
  | (j, .inr (.inr k)) => r j k

/-- Whoever sends each message, the encoded messages are those of a protocol of the given size and depth. The inputs of
its joint circuit carry the matrices, the vectors and the coins, and each of these belongs to its sender. -/
def AffineEncoding.Sendable (E : AffineEncoding ι M) (size : ℕ) (depth : ℝ) : Prop :=
  ∀ sender : ℕ → Party, ∃ P : Protocol, P.size ≤ size ∧ P.DepthAtMost depth ∧
    ∃ (input : Fin P.coins ≃ Fin M × (ι × ι ⊕ ι ⊕ Fin E.coins)) (bit : Fin P.length ≃ Fin M × Fin E.length),
      (∀ j < M, P.party j = sender j) ∧ (∀ c, P.owner (.input c) = sender (input c).1) ∧
      (∀ i, P.turn (P.sent i) = (bit i).1) ∧ ∀ x r, P.transcript (inputBits x r ∘ input) = E.send x r ∘ bit

/-- (c) Circuits of the given size and depth compute the plain messages from the encoded ones. -/
def AffineEncoding.Decodable (E : AffineEncoding ι M) (size : ℕ) (depth : ℝ) : Prop :=
  ∀ j ≤ M, ∀ i, ∃ decode, HasCircuit decode size depth ∧ ∀ x r, decode (E.send x r) = plain x j i

/-- **Theorem 7.8 and Corollary 7.9 (a).** Up to `(log N) ^ (1/50)` affine messages of `N` bits can be encoded by
messages of at most `N ^ 5` bits, and all of them are sent in depth `O(log N)`. The paper lets the encoded messages be
over a larger field. Here `F₂` is enough. -/
def AffineMessages : Prop :=
  ∃ C : ℕ, ∀ᶠ N : ℕ in atTop, ∀ M : ℕ, M ≤ (logb 2 N) ^ (1 / 50 : ℝ) →
    ∃ E : AffineEncoding (Fin N) M, E.length ≤ N ^ 5 ∧ E.coins ≤ N ^ C ∧
      E.Sendable (N ^ C) (C * logb 2 N) ∧ E.Decodable (N ^ C) (C * M * logb 2 N)

end LogDepthKeys
