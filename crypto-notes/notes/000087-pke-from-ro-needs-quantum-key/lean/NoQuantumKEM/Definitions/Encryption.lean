import NoQuantumKEM.Definitions.KEM
import Shared.LinearAlgebra.Definitions.Growth

/-!
# Public-key encryption of one bit

Section 11 of the paper asks for quantum circuits of polynomial size. We bound only numbers of queries and lengths. That
admits more schemes, so it makes an impossibility result stronger.
-/

noncomputable section
namespace NoQuantumKEM
open Shared Shared.Quantum
open Fintype (card)
open scoped Kronecker

/-- A scheme with a classical public key, whose algorithms query an oracle on the register `Q`. -/
structure Encryption (Q : Type) [Fintype Q] [DecidableEq Q] : Type 1 where
  (PublicKey SecretKey Ciphertext : Register)
  gen : QueryChannel Q Unit (PublicKey × SecretKey)
  enc : PublicKey → Bool → QueryChannel Q Unit Ciphertext
  dec : PublicKey → QueryChannel Q (SecretKey × Ciphertext) Bool

namespace Encryption
variable {Q : Type} [Fintype Q] [DecidableEq Q] (E : Encryption Q)

/-- Each algorithm makes at most `s` queries. As in Theorem 1.1, either the keys have at most `s` qubits each, or the
query register has at most `s` qubits and the keys can have any length. The ciphertext can always have any length. -/
structure SizeAtMost (s : ℕ) : Prop where
  gen : E.gen.queries ≤ s
  enc : ∀ pk m, (E.enc pk m).queries ≤ s
  dec : ∀ pk, (E.dec pk).queries ≤ s
  lengths : (card E.PublicKey ≤ 2 ^ s ∧ card E.SecretKey ≤ 2 ^ s) ∨ card Q ≤ 2 ^ s

/-- The probability that a uniform bit is decrypted correctly when the oracle is `O`. -/
def correctness (O : Op Q) : ℝ :=
  (unif Bool).ex fun m => ∑ pk, (E.dec pk).prob O (stateWith E.gen O pk ⊗ₖ (E.enc pk m).run O 1) (· = m)

/-- What an adversary is given. -/
abbrev Challenge : Register := ⟨E.PublicKey × E.Ciphertext⟩

/-- The joint state of a random public key and an encryption of `m` under it. It has one block for each public key. -/
def challenge (O : Op Q) (m : Bool) : Op E.Challenge :=
  controlled fun pk => probOf E.gen O pk • (E.enc pk m).run O 1

/-- The IND-CPA game: the probability that the channel `A` guesses a uniform bit from its encryption. -/
def guessProb (O : Op Q) (A : Op E.Challenge → Op Bool) : ℝ :=
  (unif Bool).ex fun m => expectation (proj (· = m)) (A (E.challenge O m))

/-- The same for an adversary that measures the challenge and outputs the function `A` of the outcome. -/
def classicalGuessProb (O : Op Q) (A : E.Challenge → Bool) : ℝ :=
  (unif Bool).ex fun m => expectation (proj (A · = m)) (E.challenge O m)

/-- With the oracle `O`, every ciphertext is a random basis state. -/
def HasClassicalCiphertexts (O : Op Q) : Prop := ∀ pk m, ((E.enc pk m).run O 1).IsDiag

end Encryption

/-- There is a scheme for each security parameter `κ`, and its size is polynomial in `κ`. -/
def Efficient {Q : ℕ → Type} [∀ κ, Fintype (Q κ)] [∀ κ, DecidableEq (Q κ)] (scheme : ∀ κ, Encryption (Q κ)) : Prop :=
  ∃ s, PolyBounded s ∧ ∀ κ, (scheme κ).SizeAtMost (s κ)

end NoQuantumKEM
