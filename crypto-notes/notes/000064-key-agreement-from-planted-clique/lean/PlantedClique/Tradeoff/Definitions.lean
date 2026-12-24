import PlantedClique.Definitions.Time

/-!
# A protocol that can be given any number of messages

Our proofs of Parts II and III both end in such a protocol. It stands for Construction 12.3 or 14.18 without its first
step, which chooses the number of messages. The theorems on key agreement are then different choices of that number.
-/

noncomputable section

namespace PlantedClique

open Complexity Cryptography Filter

/-- A protocol for each pair `p = (r, n)` of a number of messages and a security parameter. The same machines serve for
all pairs, in time polynomial in `r` and `n`. -/
structure Family : Type where
  /-- The number of coins of each party. -/
  coins : ℕ × ℕ → ℕ
  /-- The length of each message. -/
  length : ℕ × ℕ → ℕ
  /-- The protocol, whose key is one bit. -/
  protocol : ∀ p, Protocol (Str (coins p)) (Str (coins p)) (Str (length p)) F2
  fair : ∀ p, (protocol p).secretA = unif _ ∧ (protocol p).secretB = unif _
  messages_eq : ∀ r n, (protocol (r, n)).messages = r
  polyTime_coins : PolyTime coins
  polyTime_length : PolyTime length
  sayA : Efficient fun p => Function.uncurry (protocol p).sayA
  sayB : Efficient fun p => Function.uncurry (protocol p).sayB
  keyA : Efficient fun p => Function.uncurry (protocol p).keyA
  keyB : Efficient fun p => Function.uncurry (protocol p).keyB

/-- For every C there is a number `r₀` such that, for all large `n` and any number of messages between `r₀` and `n`, the
error is at most 1 / n^C, and so is the advantage of every eavesdropper of size n^C. -/
def Family.Outruns (F : Family) : Prop := ∀ C : ℕ, ∃ r₀, ∀ᶠ n in atTop, ∀ r, r₀ ≤ r → r ≤ n →
  (F.protocol (r, n)).error ≤ 1 / (n : ℝ) ^ C ∧ (F.protocol (r, n)).Secure (n ^ C) (1 / (n : ℝ) ^ C)

/-- **More messages defeat larger circuits.** -/
def Tradeoff : Prop := ∃ F : Family, F.Outruns

end PlantedClique
