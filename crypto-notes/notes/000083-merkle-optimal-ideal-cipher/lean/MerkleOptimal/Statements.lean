import MerkleOptimal.Definitions

/-!
# The results of *Merkle's Puzzles Are Optimal for Ideal Ciphers Too*

Alice and Bob ask at most `QA` and `QB` queries, and `γ` is Eve's loss. As in the paper, `1 ≤ QA`, `1 ≤ QB` and
`0 < γ ≤ 1`. The four theorems are proved in `MerkleOptimal.Main`, and the rest in `Corollaries` and `Sanity`.
-/

namespace MerkleOptimal.Statements
open Cryptography

/-! ## The gap is at most quadratic for an ideal cipher -/

/-- **Theorem 1.1.** Relative to an ideal cipher with any number of keys and any block sizes, together with an
independent random oracle, every protocol is broken with loss `γ` by at most `420 QA QB / γ` queries. -/
def IdealCiphers : Prop :=
  ∀ (X Y : Type) [Finite X] [Finite Y] (answer : X → Law Y)
    (Key : Type) [Finite Key] (Block : Key → Type) [∀ κ, Finite (Block κ)]
    (QA QB : ℕ) (γ : ℝ), 1 ≤ QA → 1 ≤ QB → 0 < γ → γ ≤ 1 →
    AllBroken (together (Law.pi answer) (cipher Block)) QA QB γ (queries := 420 * QA * QB / γ)

/-- The same for the usual ideal cipher by itself, as the shared library defines it. -/
def UsualIdealCipher : Prop :=
  ∀ (Key Block : Type) [Finite Key] [Finite Block] (QA QB : ℕ) (γ : ℝ), 1 ≤ QA → 1 ≤ QB → 0 < γ → γ ≤ 1 →
    AllBroken (idealCipher Key Block) QA QB γ (queries := 420 * QA * QB / γ)

/-! ## The tight bound -/

/-- **Theorem 4.1(a).** Relative to a random oracle, `42 QA QB / γ` queries are enough. -/
def RandomOracles : Prop :=
  ∀ (X Y : Type) [Finite X] [Finite Y] (answer : X → Law Y)
    (QA QB : ℕ) (γ : ℝ), 1 ≤ QA → 1 ≤ QB → 0 < γ → γ ≤ 1 →
    AllBroken (Law.pi answer) QA QB γ (queries := 42 * QA * QB / γ)

/-- The same for a uniformly random function, as the shared library defines it. -/
def UsualRandomOracle : Prop :=
  ∀ (X Y : Type) [Finite X] [Finite Y] [Nonempty Y] (QA QB : ℕ) (γ : ℝ), 1 ≤ QA → 1 ≤ QB → 0 < γ → γ ≤ 1 →
    AllBroken (randomOracle X Y) QA QB γ (queries := 42 * QA * QB / γ)

/-- **The theorem of Barak and Mahmoody** (Theorem 3.1 of their paper). With `400 QA QB / δ²` queries, Eve's loss is at
most `δ`. -/
def BarakMahmoody : Prop :=
  ∀ (X Y : Type) [Finite X] [Finite Y] (answer : X → Law Y)
    (QA QB : ℕ) (δ : ℝ), 1 ≤ QA → 1 ≤ QB → 0 < δ → δ ≤ 1 →
    AllBroken (Law.pi answer) QA QB δ (queries := 400 * QA * QB / δ ^ 2)

/-- **Theorem 4.1(b).** Let `γ = 1 / (5 j)` with `j ≥ 4`. Relative to a suitable uniformly random function, there is a
two-message protocol with agreement 0.99 for which `QA QB / (20 γ)` queries are not enough. -/
def LowerBound : Prop :=
  ∀ (QA QB j : ℕ) (γ : ℝ), 1 ≤ QA → 1 ≤ QB → 4 ≤ j → γ = 1 / (5 * j) →
    ∃ (X Y : Type) (_ : Finite X) (_ : Finite Y) (_ : Nonempty Y),
      SomeUnbroken (randomOracle X Y) QA QB γ (queries := QA * QB / (20 * γ))

/-- **The end of Section 10.** The same lower bound holds relative to a suitable ideal cipher. -/
def LowerBoundForCiphers : Prop :=
  ∀ (QA QB j : ℕ) (γ : ℝ), 1 ≤ QA → 1 ≤ QB → 4 ≤ j → γ = 1 / (5 * j) →
    ∃ (Key Block : Type) (_ : Finite Key) (_ : Finite Block),
      SomeUnbroken (idealCipher Key Block) QA QB γ (queries := QA * QB / (20 * γ))

/-- So the order `QA QB / γ` is right for every small loss, for both kinds of oracle. Rounding `1 / (5 γ)` down to an
integer turns 20 into 25. -/
def TightForSmallLoss : Prop :=
  ∀ (QA QB : ℕ) (γ : ℝ), 1 ≤ QA → 1 ≤ QB → 0 < γ → γ ≤ 1 / 20 →
    (∃ (X Y : Type) (_ : Finite X) (_ : Finite Y) (_ : Nonempty Y),
      SomeUnbroken (randomOracle X Y) QA QB γ (queries := QA * QB / (25 * γ))) ∧
    ∃ (Key Block : Type) (_ : Finite Key) (_ : Finite Block),
      SomeUnbroken (idealCipher Key Block) QA QB γ (queries := QA * QB / (25 * γ))

/-! ## Asking in parallel -/

/-- **Theorem 5.1(a).** Few batches, relative to a random oracle. -/
def FewBatches : Prop :=
  ∀ (X Y : Type) [Finite X] [Finite Y] (answer : X → Law Y)
    (QA QB L k : ℕ), 1 ≤ QA → 1 ≤ QB → 1 ≤ L → (QA + QB) * L ≤ 2 ^ k →
    AllBrokenInBatches (Law.pi answer) QA QB (γ := 11 / L)
      (batches := 16 * (QA + QB) * L) (queries := 32 * k * L ^ 2 * QA * QB)

/-- **Theorem 5.1(b).** Few batches, relative to the oracles of Theorem 1.1. -/
def FewBatchesForCiphers : Prop :=
  ∀ (X Y : Type) [Finite X] [Finite Y] (answer : X → Law Y)
    (Key : Type) [Finite Key] (Block : Key → Type) [∀ κ, Finite (Block κ)]
    (QA QB L k : ℕ), 1 ≤ QA → 1 ≤ QB → 1 ≤ L → 4 * (QA + QB) * L ≤ 2 ^ k →
    AllBrokenInBatches (together (Law.pi answer) (cipher Block)) QA QB (γ := 11 / L)
      (batches := 56 * (QA + QB) * L) (queries := 672 * k * L ^ 2 * QA * QB)

/-- **Theorem 5.1, last sentence.** Loss `γ` takes `O((QA + QB) / γ)` batches and `O(QA QB log ((QA + QB) / γ) / γ²)`
queries. The constant depends on nothing. -/
def FewBatchesForAnyLoss : Prop :=
  ∃ C : ℝ, ∀ (X Y : Type) [Finite X] [Finite Y] (answer : X → Law Y)
    (Key : Type) [Finite Key] (Block : Key → Type) [∀ κ, Finite (Block κ)]
    (QA QB : ℕ) (γ : ℝ), 1 ≤ QA → 1 ≤ QB → 0 < γ → γ ≤ 1 →
    let batches := C * (QA + QB) / γ
    let queries := C * QA * QB * Real.log ((QA + QB) / γ) / γ ^ 2
    AllBrokenInBatches (Law.pi answer) QA QB γ batches queries ∧
    AllBrokenInBatches (together (Law.pi answer) (cipher Block)) QA QB γ batches queries

/-- **The hash chain of Section 5.** Against parties who ask `n` queries each, Eve may need `n` batches. She needs
them, even for loss 0.99, if the domain of a random function is large compared with the number of her queries. -/
def BatchesAreNeeded : Prop :=
  ∀ (X : Type) [Finite X] [Nonempty X] (n batches queries : ℕ), batches < n → 100 * n * (n + queries) < Nat.card X →
    ¬AllBrokenInBatches (randomOracle X X) n n (γ := 99 / 100) batches queries

/-! ## When nobody can decrypt -/

/-- **Theorem 6.1, first case.** Relative to permutations with forward queries only, together with an independent random
oracle, `112 QA QB / γ` queries are enough if every permutation has at least `32 QA QB / γ` points. -/
def LargePermutations : Prop :=
  ∀ (X Y : Type) [Finite X] [Finite Y] (answer : X → Law Y)
    (Key : Type) [Finite Key] (Block : Key → Type) [∀ κ, Finite (Block κ)]
    (QA QB : ℕ) (γ : ℝ), 1 ≤ QA → 1 ≤ QB → 0 < γ → γ ≤ 1 → (∀ κ, 32 * QA * QB / γ ≤ Nat.card (Block κ)) →
    AllBroken (together (Law.pi answer) (forwardOnly Block)) QA QB γ (queries := 112 * QA * QB / γ)

/-- **Theorem 6.1, second case.** If there is one permutation of `{0, 1}^ℓ` for each length `ℓ` below any bound, then
`176 QA QB / γ` queries are enough. -/
def OnePermutationPerLength : Prop :=
  ∀ (X Y : Type) [Finite X] [Finite Y] (answer : X → Law Y) (bound : ℕ)
    (QA QB : ℕ) (γ : ℝ), 1 ≤ QA → 1 ≤ QB → 0 < γ → γ ≤ 1 →
    AllBroken (together (Law.pi answer) (forwardOnly fun ℓ : Fin bound => Fin ℓ → Bool)) QA QB γ
      (queries := 176 * QA * QB / γ)

/-- **The one-way permutation of the abstract.** For a single uniform permutation with forward queries only,
`112 QA QB / γ` queries are enough whatever its size. If it is too small for Theorem 6.1, Eve reads all of it. -/
def OneWayPermutation : Prop :=
  ∀ (Block : Type) [Finite Block] (QA QB : ℕ) (γ : ℝ), 1 ≤ QA → 1 ≤ QB → 0 < γ → γ ≤ 1 →
    AllBroken (law fun (π : Equiv.Perm Block) x => π x) QA QB γ (queries := 112 * QA * QB / γ)

/-- **The end of Section 12.** With a random oracle beside the permutation, `144 QA QB / γ` queries are enough. -/
def OnePermutationOfAnySize : Prop :=
  ∀ (X Y : Type) [Finite X] [Finite Y] (answer : X → Law Y) (Block : Type) [Finite Block]
    (QA QB : ℕ) (γ : ℝ), 1 ≤ QA → 1 ≤ QB → 0 < γ → γ ≤ 1 →
    AllBroken (together (Law.pi answer) (law fun (π : Equiv.Perm Block) x => π x)) QA QB γ
      (queries := 144 * QA * QB / γ)

/-! ## Tests of the model

`LowerBound` and `BatchesAreNeeded` already show that protocols can do what they should, and that Eve cannot cheat, with
or without batches. Here are two more tests, and `Sanity` has others. -/

/-- The parties can change places, and then so do their budgets, which is why the hypothesis has `QB QA`. The bounds of
Theorems 1.1, 4.1(a) and 6.1 are symmetric, so they hold for Alice's secret too. `P.success` is the probability that Eve
finds it. -/
def AlicesSecretToo : Prop :=
  ∀ (Q R : Type) (world : Law (Q → R)) (QA QB : ℕ) (γ queries : ℝ), AllBroken world QB QA γ queries →
    ∀ (A B M K : Type) (P : OracleProtocol Q R A B M K), P.Budget world QA QB →
      ∃ eve : List M → QueryAlg Q R K, (∀ t, (eve t).AtMost ⌊queries⌋₊) ∧ 1 - P.error world - γ ≤ P.success world eve

/-- An attack in batches is an attack, with the same number of queries. -/
def BatchesAreQueries : Prop :=
  ∀ (Q R : Type) (world : Law (Q → R)) (QA QB : ℕ) (γ batches queries : ℝ),
    AllBrokenInBatches world QA QB γ batches queries → AllBroken world QA QB γ queries

end MerkleOptimal.Statements
