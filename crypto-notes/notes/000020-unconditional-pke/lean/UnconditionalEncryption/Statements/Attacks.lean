import UnconditionalEncryption.Statements.Construction

/-!
# The limits of the scheme (Sections 7 and 15)

The attack by a computer with random-access memory is in `Statements/RandomAccess`.
-/

noncomputable section
namespace UnconditionalEncryption
open Complexity

/-- **Proposition 15.1, for circuits.** A circuit of `O(n (n / ℓ)^(1/400))` gates decrypts from the public key and the
ciphertext. -/
def BrokenByCircuits : Prop :=
  ∀ S, IsTheConstruction S → ∃ C : ℝ, ForLargeRatios fun n ℓ =>
    let S := S n ℓ
    ∃ eve : Netlist (Fin S.pkLength ⊕ Fin S.ctLength) (Fin ℓ), gates eve ≤ C * (n / ℓ) ^ (1 / 400 : ℝ) * n ∧
      ∀ x m y, eve.run (Sum.elim (S.publicKey x) (S.encrypt (S.publicKey x) m y)) = m

/-- **The true exponent of the gap is at most 1/400**, at every length of the message. -/
def ExponentAtMost : Prop :=
  ∀ S, IsTheConstruction S → ∀ c > (1 / 400 : ℝ), ForLargeRatios fun n ℓ => ¬(S n ℓ).Secure ((n / ℓ) ^ c * n) (1 / 4)

/-- **The gap disappears if many messages are encrypted separately under one key.** Let `E` be any circuit that encrypts as
`S.enc` does, under every key that `S.gen` can output. Eve's work on the public key costs as much as `O((n / ℓ)^(1/400))` runs of `E`.
After that she decrypts each ciphertext under this key with far fewer gates than it took to make. -/
def ReuseClosesTheGap : Prop :=
  ∀ S, IsTheConstruction S → ∃ C : ℝ, ForLargeRatios fun n ℓ =>
    let S := S n ℓ
    ∃ (t : ℕ) (prepare : Netlist (Fin S.pkLength) (Fin t)) (decrypt : Netlist (Fin t ⊕ Fin S.ctLength) (Fin ℓ)),
      (∀ x m y, decrypt.run (Sum.elim (prepare.run (S.publicKey x)) (S.encrypt (S.publicKey x) m y)) = m) ∧
      ∀ E : Netlist (Fin S.pkLength ⊕ Fin ℓ ⊕ Fin S.encCoins) (Fin S.ctLength),
        (∀ x m y, E.run (Sum.elim (S.publicKey x) (Sum.elim m y)) = S.encrypt (S.publicKey x) m y) →
        gates prepare ≤ C * (n / ℓ) ^ (1 / 400 : ℝ) * gates E ∧ (n / ℓ : ℝ) ^ (1 / 20 : ℝ) * gates decrypt ≤ gates E

/-- **The starting size is enormous.** Table 1 allows no word length above 1 unless `log n ≥ 2⁵²⁰⁰`. -/
def StartingSize : Prop :=
  ∀ n ℓ w : ℕ, n / ℓ ≤ Real.logb 2 n → 1 < w → IsWordLength n ℓ (maxWordLength n ℓ) w → 2 ^ 5200 ≤ Real.logb 2 n

end UnconditionalEncryption
