import Shared.Cryptography.Definitions.Encryption

/-!
# Encryption over a finite field

The shared library's `Encryption PK SK M C` is a scheme at one value of the security parameter: a distribution `gen` of
key pairs, a randomized map `enc` and a map `dec`. Its `view` is what an eavesdropper sees, a public key and a
ciphertext. Messages are single bits here.
-/

noncomputable section
namespace OilAndVinegar
open Complexity Cryptography

/-- The ensemble is pseudorandom: for every `C` and all large `n`, no circuit of size `n ^ C` tells `μ n` from the
uniform distribution with advantage above `1 / n ^ C`. -/
def LooksRandom {X : ℕ → Type} [∀ n, Bits (X n)] [∀ n, Finite (X n)] [∀ n, Nonempty (X n)] (μ : ∀ n, Law (X n)) : Prop :=
  Indistinguishable μ fun n => unif (X n)

/-- Decryption is right for all values of the coins. -/
def PerfectlyCorrect {PK SK C : Type} (E : Encryption PK SK F2 C) : Prop :=
  ∀ keys ∈ E.gen.support, ∀ b, ∀ c ∈ (E.enc keys.1 b).support, E.dec keys.2 c = some b

variable (F : Type) [Field F] [Fintype F] [Coded F]

/-- Given `a`, one Turing machine draws exactly from `μ a` in polynomial time, with uniform field elements as its coins.
This is the library's `Samplable` with `F` in place of the bits. Natural numbers are written in unary. -/
def SamplableOver {α : Type} [Coded α] {Y : α → Type} [∀ a, Coded (Y a)] (μ : ∀ a, Law (Y a)) : Prop :=
  ∃ (coins : α → ℕ) (draw : ∀ a, (Fin (coins a) → F) → Y a), PolyTime coins ∧ Efficient draw ∧ ∀ a, μ a = law (draw a)

/-- The three algorithms run in polynomial time with no advice, using random field elements as coins. -/
structure IsUniform {PK SK C : ℕ → Type} [∀ n, Coded (PK n)] [∀ n, Coded (SK n)] [∀ n, Coded (C n)]
    (E : ∀ n, Encryption (PK n) (SK n) F2 (C n)) : Prop where
  gen : SamplableOver F fun n => (E n).gen
  enc : SamplableOver F fun input : Σ n, PK n × F2 => (E input.1).enc input.2.1 input.2.2
  dec : Efficient fun n (input : SK n × C n) => (E n).dec input.1 input.2

/-- **The conclusion of Theorem 1.1.** Some one-bit encryption scheme, whose keys and ciphertexts are strings over `F`,
is uniform and perfectly correct, and for either bit its public key and ciphertext together are pseudorandom. -/
def PseudorandomEncryptionExists [Bits F] : Prop :=
  ∃ (p s c : ℕ → ℕ) (E : ∀ n, Encryption (Fin (p n) → F) (Fin (s n) → F) F2 (Fin (c n) → F)),
    IsUniform F E ∧ (∀ n, PerfectlyCorrect (E n)) ∧ ∀ b, LooksRandom fun n => (E n).view fun _ => b

end OilAndVinegar
