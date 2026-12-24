import EquivalenceEncryption.Definitions.Problem
import Shared.Cryptography.Definitions.Encryption

/-! # The encryption scheme (Construction 8.3)

Key generation is `randomInstance`: the public key is the instance `(C, D)`, and the secret key is its solution `M`. -/

noncomputable section
namespace EquivalenceEncryption
open Matrix Complexity Cryptography Filter
open scoped Real
variable {p : OddPrime} {n t B : ℕ}

/-! ## The noise -/

/-- Equation (8.1): the Fejér–Korovkin kernel. It is concentrated on residues of size about `p / B`.
Mathlib's `ZMod.stdAddChar y` is `exp (2π i y / p)`, which the paper writes as `ωʸ`. -/
def χ (B : ℕ) (y : 𝔽 p) : ℝ :=
  2 / (p.val * (B + 1)) * ‖∑ b ∈ Finset.Icc 1 B, (Real.sin (π * b / (B + 1)) : ℂ) * ZMod.stdAddChar (b * y : 𝔽 p)‖ ^ 2

/-- The distribution with the weights `χ`. By Lemma 8.1 they add up to 1 whenever `4 ≤ B < p / 2`. -/
def noise (p : OddPrime) (B : ℕ) : Law (𝔽 p) :=
  if h : ∑ y : 𝔽 p, χ B y = 1 then .ofFinset .univ (χ B) (fun _ _ => by unfold χ; positivity) h else unif (𝔽 p)

/-! ## Encryption -/

/-- The clean tables are the sums of multiplication tables `uᵀ v` with `u ∈ C` and `v ∈ D`. They form the code `C ⊗ D`. -/
def cleanTables (I : Instance p n) : Submodule (𝔽 p) (Table p n) :=
  .span (𝔽 p) {W | ∃ u ∈ I.1, ∃ v ∈ I.2, W = vecMulVec u v}

/-- Definition 8.2. A uniform clean table, with independent noise added to every cell. -/
def noisyTable (B : ℕ) (I : Instance p n) : Law (Table p n) :=
  (unif (cleanTables I)).bind fun W => (((noise p B).iid (Fin n)).iid (Fin n)).map fun E => W.val + of E

/-- A table for the bit 1 is noisy, and a table for the bit 0 is uniform. -/
def tableFor (B : ℕ) (I : Instance p n) (bit : Bool) : Law (Table p n) :=
  if bit then noisyTable B I else unif (Table p n)

/-- A ciphertext has `t` tables for each bit of the message. -/
abbrev Ciphertext (p : OddPrime) (n t : ℕ) : Type := List (Fin t → Table p n)

/-- For each bit `b` of the message, `t` tables are drawn from `table b`, all independently. -/
def bitByBit (t : ℕ) (table : Bool → Law (Table p n)) (m : List Bool) : Law (Ciphertext p n t) :=
  (Law.pi fun i : Fin m.length => (table m[i]).iid (Fin t)).map List.ofFn

/-- **Encryption** under the public key `I`. -/
def encrypt (B t : ℕ) (I : Instance p n) : List Bool → Law (Ciphertext p n t) := bitByBit t (tableFor B I)

/-- The number `h`. One noisy table shows the receiver a bias of at least `2⁻ʰ`. -/
def biasExponent (n B : ℕ) : ℕ := ⌈(10 * n / B ^ 2 : ℝ)⌉₊

/-- The number `t` of tables for each bit. -/
def tableCount (n B : ℕ) : ℕ := 32 * n * 4 ^ biasExponent n B

/-! ## Decryption -/

/-- `⟨X, U⟩`. If `X` is the secret key, this is the secret sum of the table `U`. -/
def weightedSum (X U : Table p n) : 𝔽 p := ∑ i, ∑ j, X i j * U i j

/-- The mean of `cos (2π y / p)` over the secret sums `y` of the tables. -/
def meanCosine (M : Table p n) (U : Fin t → Table p n) : ℝ :=
  (∑ i, Real.cos (2 * π * (weightedSum M (U i)).val / p.val)) / t

/-- **Decryption** computes the mean cosine to within `2⁻ʰ / 4`, and outputs 1 if the result is at least `2⁻ʰ / 2`. -/
def MayDecryptTo (B : ℕ) (M : Table p n) (U : Fin t → Table p n) (bit : Bool) : Prop :=
  ∃ x : ℝ, |x - meanCosine M U| ≤ 1 / 2 ^ biasExponent n B / 4 ∧ (bit ↔ 1 / 2 ^ biasExponent n B / 2 ≤ x)

/-! ## Implementations

A machine that tosses fair coins for a bounded time cannot draw exactly from these distributions, so it stops its sampling loops
early (Section 8.3). -/

/-- The parameters of the construction, as the input of a machine: `p` in binary and the others in unary. -/
structure Parameters : Type where
  p : OddPrime
  (n B t : ℕ)
  four_le : 4 ≤ B
  below_half : 2 * B < p.val

instance : Coded Parameters :=
  .comap (fun s => (s.p, s.n, s.B, s.t)) fun ⟨_, _, _, _, _, _⟩ ⟨_, _, _, _, _, _⟩ h => by cases h; rfl

/-- Three algorithms `gen`, `enc` and `dec`, with the keys and ciphertexts of the construction and messages of any length. -/
abbrev Scheme (p : OddPrime) (n B : ℕ) : Type :=
  Encryption (Instance p n) (Table p n) (List Bool) (Ciphertext p n (tableCount n B))

/-- The algorithms follow the construction, up to a statistical error of `4⁻ⁿ` in the key and in each bit of the message. -/
structure Follows (G : Symmetry) (B : ℕ) (E : Scheme p n B) : Prop where
  gen : Close (1 / 4 ^ n) E.gen (randomInstance G p n)
  enc : ∀ I m, Close (m.length / 4 ^ n) (E.enc I m) (encrypt B (tableCount n B) I m)
  dec : ∀ M c, ∃ m, E.dec M c = some m ∧ List.Forall₂ (MayDecryptTo B M) c m

/-- The largest `B ≤ n` with `(16 B + 4)⁴ ≤ p`. -/
def entryBound (p : OddPrime) (n : ℕ) : ℕ := Nat.findGreatest (fun B => (16 * B + 4) ^ 4 ≤ p.val) n

/-! The lengths are the multiples `n = 4 k` of four, and `p k` is the prime for the length `4 k`. -/

/-- The primes are `Ω((n / log n)²)`, and their binary digits can be computed in time polynomial in `n`. -/
structure LargePrimes (p : ℕ → OddPrime) : Prop where
  computable : PolyTime p
  large : ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop, c * (4 * k / Real.log (4 * k)) ^ 2 ≤ (p k).val

/-- A scheme for each length. -/
abbrev Schemes (p : ℕ → OddPrime) : Type := ∀ k, Scheme (p k) (4 * k) (entryBound (p k) (4 * k))

/-- Three classical polynomial-time Turing machines without advice, which follow the construction at all large lengths. -/
structure IsImplementation (G : Symmetry) {p : ℕ → OddPrime} (E : Schemes p) : Prop where
  efficient : Encryption.IsEfficient E
  follows : ∀ᶠ k in atTop, Follows G (entryBound (p k) (4 * k)) (E k)

end EquivalenceEncryption
