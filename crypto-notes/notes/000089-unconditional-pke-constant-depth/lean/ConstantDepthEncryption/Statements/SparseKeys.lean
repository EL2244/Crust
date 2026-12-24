import ConstantDepthEncryption.Definitions
import ConstantDepthEncryption.Definitions.SparseKeys
import Shared.Complexity.Definitions.PolyTime
import Shared.Cryptography.Definitions.Encodings

/-! # The statements of Part III: sparse keys are secure against AC⁰ -/

noncomputable section

namespace ConstantDepthEncryption.Statements

open Complexity Cryptography Filter

/-! ## One secret column in each block -/

/-- **Theorem 12.2, the users.** The scheme is perfectly correct, and has depth 3 and size polynomial in `M = 2 ^ (8 t)`.
Its public key has fewer than `M³` bits. -/
def BlockSchemeWorks : Prop :=
  ∃ c : ℕ, ∀ t ≥ 1, (blockFamily t).Correct 0 ∧ SchemeInAC0 (blockFamily t) ((2 ^ (8 * t)) ^ c) 3 ∧
    len (Matrix (Coordinate t) (Coordinate t) F2) < (2 ^ (8 * t)) ^ 3

/-- **Theorem 12.2, security.** Circuits of AC⁰ of size `M ^ c` have an advantage of at most `1 / M ^ c`. So they guess a
uniform plaintext with a probability of at most `1/2 + 1 / (2 M ^ c)`. -/
def BlockSchemeSecure : Prop :=
  ∀ d c : ℕ, ∀ᶠ t in atTop, Secure (blockFamily t) .andOr ((2 ^ (8 * t)) ^ c) d (1 / (2 ^ (8 * t)) ^ c)

/-- **Where it stops** (Section 11). A circuit of constant depth and size `M ^ O(t)` can try every key, and always finds the
plaintext. -/
def BlockSchemeBrokenBySearch : Prop :=
  ∃ c d : ℕ, ∀ t ≥ 1, ∃ eve, HasCircuit .andOr eve ((2 ^ (8 * t)) ^ (c * t)) d ∧ ∀ b, guessingError (blockFamily t) eve b = 0

/-- **Where it stops** (Section 11). One Turing machine, given `t`, the public key and the ciphertext, finds the plaintext in
polynomial time. -/
def BlockSchemeBrokenInPolynomialTime : Prop :=
  ∃ eve : (Σ t, Matrix (Coordinate t) (Coordinate t) F2 × (Coordinate t → F2)) → Bool,
    PolyTime eve ∧ ∀ t ≥ 1, ∀ b, guessingError (blockFamily t) (fun view => eve ⟨t, view⟩) b = 0

/-! ## The candidate of Degwekar, Vaikuntanathan and Vasudevan -/

/-- **Corollary 13.2**, their sparse-key assumption. To circuits of AC⁰ of polynomial size, `(A, A k)` looks uniform. -/
def SparseKeyAssumption : Prop :=
  ∀ d c : ℕ, ∀ᶠ n : ℕ in atTop, ∀ κ, IsLogSquared κ n →
    LookAlike .andOr (n ^ c) d (1 / n ^ c) (sparseProduct n n κ) (unif _)

/-- **Proposition 13.5 (i).** With polynomially many repetitions, the candidate is in AC⁰. The circuit for decryption works for
the secret keys with at most `κ + 1` ones, and no other keys are ever generated. -/
def CandidateInAC0 : Prop :=
  ∃ d : ℕ, ∀ c₀ : ℕ, ∃ c : ℕ, ∀ ℓ κ R, IsLogSquared κ (ℓ + 1) → R ≤ (ℓ + 1) ^ c₀ →
    let E := candidate ℓ κ R
    RandomInAC0 (fun _ : Unit => E.gen) ((ℓ + 2) ^ c) d ∧
    RandomInAC0 (Function.uncurry E.enc) ((ℓ + 2) ^ c) d ∧
    InAC0 (Function.uncurry fun sk : {sk : Str (ℓ + 1) // hammingNorm sk ≤ κ + 1} => E.dec sk) ((ℓ + 2) ^ c) d ∧
    ∀ keys ∈ E.gen.support, hammingNorm keys.2 ≤ κ + 1

/-- **Proposition 13.5 (ii).** Under every key, a 0 is always decrypted correctly, and a 1 except with probability `1 / 2 ^ R`. -/
def CandidateCorrect : Prop :=
  ∀ ℓ κ R, ∀ keys ∈ (candidate ℓ κ R).gen.support,
    (candidate ℓ κ R).error keys false = 0 ∧ (candidate ℓ κ R).error keys true = 1 / 2 ^ R

/-- **Proposition 13.5 (iii).** With polynomially many repetitions, the candidate is secure against AC⁰ of polynomial size. -/
def CandidateSecure : Prop :=
  ∀ c₀ d c : ℕ, ∀ᶠ ℓ : ℕ in atTop, ∀ κ R, IsLogSquared κ (ℓ + 1) → R ≤ (ℓ + 1) ^ c₀ →
    Secure (candidate ℓ κ R) .andOr ((ℓ + 1) ^ c) d (1 / (ℓ + 1) ^ c)

/-- **Where it stops** (Section 11). One Turing machine decrypts in polynomial time, and errs no more often than Alice does. -/
def CandidateBrokenInPolynomialTime : Prop :=
  ∃ eve : (Σ ℓ R, Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) F2 × (Fin R → Str (ℓ + 1))) → Bool,
    PolyTime eve ∧ ∀ ℓ κ R, guessingError (candidate ℓ κ R) (fun view => eve ⟨ℓ, R, view⟩) false = 0 ∧
      guessingError (candidate ℓ κ R) (fun view => eve ⟨ℓ, R, view⟩) true ≤ 1 / 2 ^ R

end ConstantDepthEncryption.Statements
