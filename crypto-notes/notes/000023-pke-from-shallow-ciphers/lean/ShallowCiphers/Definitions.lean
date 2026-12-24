import Mathlib
import Shared.Cryptography.Definitions.Encryption
import Shared.Cryptography.Definitions.Pseudorandomness

/-! # Definitions

The notions of the paper, in its order. Besides Mathlib they use these words of the library `Shared`.

* `F2` is the field of bits, so + is XOR, and `Str n` is the set of strings of n bits.
* `HasCirc f Z` says that a circuit with at most Z gates of fan-in two computes f. A function that is given to a circuit is
  given as its whole table.
* `Law α` is a probability distribution with finite support, `unif α` is the uniform one, and `law X` is the distribution
  of X at a uniform argument. `D.pr` and `D.ex` are probability and expectation under D.
* `D ≈[Z, ε] D'` says that circuits of size Z tell D from D' with advantage at most ε, and `Pseudorandom D Z ε` says this
  of D and the uniform distribution.
* `CCAEncryptionExists` is the conclusion. Its three algorithms are Turing machines that run in polynomial time. Its argument
  is the level of security: `AtSize Z` for size Z(t) and advantage 1/Z(t), or `Polynomially` for every polynomial Z.

`∀ᶠ n in atTop` means "for all large n", `∃ᶠ n in atTop` means "for infinitely many n", and `n.log2` is the logarithm
rounded down. -/

noncomputable section
namespace ShallowCiphers
open Complexity Cryptography Filter Function

/-! ## Size and depth -/

/-- The size 2^(n^s). A task is hard at the exponent s if circuits of this size cannot perform it. -/
def expSize (s : ℝ) (n : ℕ) : ℕ := 2 ^ ⌊(n : ℝ) ^ s⌋₊

/-- A formula of depth at most d computes f. Its leaves are input bits or constants, and its gates are arbitrary
functions of two bits. -/
inductive HasDepth {α : Type} [Bits α] : (α → F2) → ℕ → Prop
  | leaf {f : α → F2} {d : ℕ} : f ∈ inputs α → HasDepth f d
  | gate (op : F2 → F2 → F2) {f g : α → F2} {d : ℕ} :
      HasDepth f d → HasDepth g d → HasDepth (fun x => op (f x) (g x)) (d + 1)

/-- A circuit of size Z decides P on all inputs. -/
def DecidedInSize {α : Type} [Bits α] (P : α → Prop) (Z : ℕ) : Prop :=
  ∃ A : α → F2, HasCirc A Z ∧ ∀ y, A y = 1 ↔ P y

/-! ## Public-key encryption -/

/-- **PKE(β)** (Definition 1.1). Some polynomial-time scheme for one-bit messages has the following properties for all
large t, where Z = 2^((log t)^β). All keys but a fraction 1/Z always decrypt correctly, and circuits of size Z
have advantage at most 1/Z in an adaptive chosen-ciphertext attack. -/
def PKE (β : ℝ) : Prop := CCAEncryptionExists (AtSize fun t => ⌈(2 : ℝ) ^ Real.logb 2 t ^ β⌉₊)

/-- Public-key encryption exists in the usual sense: one polynomial-time scheme has these properties for every
polynomial Z. -/
abbrev PublicKeyEncryptionExists : Prop := CCAEncryptionExists Polynomially

/-! ## Ciphers -/

/-- A family of ciphers (Section 8.1). The key is the list of all round keys. The family need not be uniform, its
maps need not be invertible, and only those with a block length in `lengths` matter. -/
structure CipherFamily where
  lengths : Set ℕ
  enough_lengths : ∀ᶠ y in atTop, ∃ n ∈ lengths, y ≤ n ∧ n ≤ 2 * y
  keyLength : ℕ → ℕ
  encrypt : (n : ℕ) → Str (keyLength n) → Str n → Str n

/-- A circuit of size Z predicts the cipher E (Definition 8.1): under *every* key k, it encrypts 99% of all plaintexts
when it is given the codebook `E k`. It can read at most 2Z + n bits of the codebook, at fixed positions. These are its
chosen plaintexts. -/
def PredictedInSize {l n : ℕ} (E : Str l → Str n → Str n) (Z : ℕ) : Prop :=
  ∃ A : (Str n → Str n) × Str n → Str n, HasCirc A Z ∧ ∀ k, 99 / 100 ≤ (unif (Str n)).pr fun x => A (E k, x) = E k x

/-- The codebook of a uniformly random permutation. -/
def randomPermutation (n : ℕ) : Law (Str n → Str n) := law fun π : Equiv.Perm (Str n) => ⇑π

namespace CipherFamily
variable (E : CipherFamily)

/-- Every bit of the ciphertext has depth O(log n) in the round keys and the plaintext together. -/
def Shallow : Prop := ∃ c, ∀ᶠ n in atTop, n ∈ E.lengths →
  ∀ j, HasDepth (fun p : Str (E.keyLength n) × Str n => E.encrypt n p.1 p.2 j) (c * n.log2)

/-- A weaker condition: the depth is O(log n) once the key is fixed. -/
def ShallowForFixedKeys : Prop := ∃ c, ∀ᶠ n in atTop, n ∈ E.lengths →
  ∀ k j, HasDepth (fun x => E.encrypt n k x j) (c * n.log2)

/-- The round keys have at most n^(α + o(1)) bits in all. -/
def KeyExponent (α : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ n : ℕ in atTop, n ∈ E.lengths → (E.keyLength n : ℝ) ≤ (n : ℝ) ^ (α + ε)

/-- **The assumption.** For all large n, no circuit of size 2^(n^s) predicts the cipher. -/
def HardToPredict (s : ℝ) : Prop := ∀ᶠ n in atTop, n ∈ E.lengths → ¬PredictedInSize (E.encrypt n) (expSize s n)

/-- Security in the usual sense, against plaintexts that are chosen in advance (Definition 8.5): circuits of
size 2^(n^s) tell the cipher from a random permutation with advantage at most 1/3. The round keys may have any
distribution, so every key schedule is allowed. -/
protected def Pseudorandom (s : ℝ) : Prop := ∀ᶠ n in atTop, n ∈ E.lengths →
  ∃ keys : Law (Str (E.keyLength n)), keys.map (E.encrypt n) ≈[expSize s n, 1 / 3] randomPermutation n

end CipherFamily

/-! ## Tables and their rank -/

/-- A Boolean function of μ variables, or its truth table of 2^μ bits. -/
abbrev Table (μ : ℕ) : Type := Str μ → F2

/-- f is a **(T, Λ)-sum of products** (Definition 2.1). For every choice of T disjoint groups of variables it is a sum of
2^Λ products of T factors, where the i-th factor depends only on the variables outside the i-th group. A product may be 0,
so this says that the rank of f is at most 2^Λ. -/
def IsSumOfProducts {μ : ℕ} (T Λ : ℕ) (f : Table μ) : Prop :=
  ∀ group : Fin T → Finset (Fin μ), Pairwise (Disjoint on group) →
    ∃ h : Fin (2 ^ Λ) → Fin T → Table μ, (∀ j i, DependsOn (h j i) {v | v ∉ group i}) ∧ ∀ x, f x = ∑ j, ∏ i, h j i x

/-- The number of groups in Theorem 2.2. It is μ^o(1), and larger than every power of log μ. -/
def groups (μ : ℕ) : ℕ := ⌈(2 : ℝ) ^ (μ.log2 : ℝ) ^ (1 / 4 : ℝ)⌉₊

/-- Tables with the property P can look random: circuits of size Z tell some distribution on them from a uniform table
with advantage at most ε. -/
def CanLookRandom (μ : ℕ) (P : Table μ → Prop) (Z : ℕ) (ε : ℝ) : Prop :=
  ∃ D : Law (Table μ), (∀ f ∈ D.support, P f) ∧ Pseudorandom D Z ε

/-- **The first requirement** (Definition 2.3). For every c, tables of depth O(log μ) can be 2^(μ^c)-indistinguishable
from uniform. -/
def PseudorandomFormulasExist : Prop := ∀ c : ℕ, ∃ d, ∀ᶠ μ in atTop,
  CanLookRandom μ (HasDepth · (d * μ.log2)) (2 ^ μ ^ c) (1 / 2 ^ μ ^ c)

/-- The same for tables of rank 2^(μ^α) with α < 1. There are (log μ)^p groups here, which is a stronger form of low rank
than the paper's. -/
def LowRankCanLookRandom : Prop := ∀ c : ℕ, ∃ p : ℕ, ∃ α < (1 : ℝ), ∀ᶠ μ : ℕ in atTop,
  CanLookRandom μ (IsSumOfProducts (μ.log2 ^ p) ⌊(μ : ℝ) ^ α⌋₊) (2 ^ μ ^ c) (1 / 2 ^ μ ^ c)

/-- Natural properties against NC¹ exist (Definition 8.3). For every c and infinitely many μ, some circuit of size 2^μ
accepts half of all tables and rejects all those of depth c log μ. -/
def NaturalPropertiesExist : Prop := ∀ c, ∃ᶠ μ in atTop, ∃ A : Table μ → F2,
  HasCirc A (2 ^ μ) ∧ 1 / 2 ≤ (unif (Table μ)).pr (A · = 1) ∧ ∀ f, HasDepth f (c * μ.log2) → A f = 0

/-! ## Circular security -/

/-- A random table with two entries for each hidden bit. The one that the bit selects is its label, and the other one is
uniform. -/
def planted {I P : Type} [Finite I] [Finite P] [Nonempty P] (labels : I → P) (hidden : I → F2) : Law (I → F2 → P) :=
  law fun (noise : I → F2 → P) q b => if b = hidden q then labels q else noise q b

/-- One random circuit of size Z finds the bit `answer w` from a sample of `problem w` with probability at least 1/2 + η,
for *every* w. -/
def Solved {W X : Type} [Bits X] (problem : W → Law X) (answer : W → F2) (Z : ℕ) (η : ℝ) : Prop :=
  ∃ solver : Law (X → F2), (∀ A ∈ solver.support, HasCirc A Z) ∧
    ∀ w, 1 / 2 + η ≤ solver.ex fun A => (problem w).pr (A · = answer w)

/-- The hint problem of φ has a solver of size Z (Definition 3.1). The labels are computed by φ from all the hidden bits,
and each hidden bit is found with advantage 1/Z. -/
def HasSolver {m L : ℕ} (φ : Str m → Fin m → Str L) (Z : ℕ) : Prop :=
  ∀ q, Solved (fun hidden => planted (φ hidden) hidden) (fun hidden => hidden q) Z (1 / Z)

/-- **The second requirement** (Definition 3.1, for one γ). For all large L, some map of size L³ with at most L hidden
bits has no solver of size 2^((log L)^γ). -/
def HintProblemIsHard (γ : ℝ) : Prop := ∀ᶠ L in atTop,
  ∃ m ≤ L, ∃ φ : Str m → Fin m → Str L, HasCirc φ (L ^ 3) ∧ ¬HasSolver φ (expSize γ L.log2)

/-- A secret-key encryption scheme of size T for one-bit messages (Definition 9.5). Only decryption has to be
efficient. -/
structure SecretKeyScheme (T : ℕ) where
  (keyLength coins ciphertextLength : ℕ)
  enc : Str keyLength → F2 → Str coins → Str ciphertextLength
  dec : Str keyLength × Str ciphertextLength → F2
  correct : ∀ k b r, dec (k, enc k b r) = b
  small : keyLength ≤ T ∧ ciphertextLength ≤ T ∧ HasCirc dec T

/-- Fresh encryptions of the q bits `g i k` under one uniform key k. -/
def SecretKeyScheme.encryptions {T q : ℕ} (S : SecretKeyScheme T) (g : Fin q → Str S.keyLength → F2) :
    Law (Fin q → Str S.ciphertextLength) :=
  law fun ((k, r) : Str S.keyLength × (Fin q → Str S.coins)) i => S.enc k (g i k) (r i)

/-- Affine-KDM security against size Z (Definition 9.5), here only against queries that are chosen in advance. With q
queries and Z - q further gates, one cannot tell encryptions of affine functions of the key from encryptions of 0. -/
def SecretKeyScheme.AffineKDM {T : ℕ} (S : SecretKeyScheme T) (Z : ℕ) : Prop :=
  ∀ q ≤ Z, ∀ (a : Fin q → Str S.keyLength) (b : Fin q → F2),
    S.encryptions (fun i k => a i ⬝ᵥ k + b i) ≈[Z - q, 1 / Z] S.encryptions fun _ _ => 0

/-! ## Hard search problems -/

/-- Short witnesses are hard at the exponent σ (Definition 4.1). Some shallow verifier has witnesses of v bits, and no
circuit of size 2^(v^σ) decides whether an instance has a witness. -/
def ShortWitnessesAreHard (σ : ℝ) : Prop := ∃ c, ∀ᶠ v in atTop, ∃ p ≤ v ^ c, ∃ Ver : Str p × Str v → F2,
  HasDepth Ver (c * v.log2) ∧ ¬DecidedInSize (fun y => ∃ k, Ver (y, k) = 1) (expSize σ v)

/-- The literal (i, b) holds if the i-th variable is b. -/
abbrev Literal (v : ℕ) : Type := Fin v × F2

/-- A 3-CNF formula on v variables, given by one bit for each triple of literals, is satisfiable. -/
def Satisfiable (v : ℕ) (clauses : Literal v × Literal v × Literal v → F2) : Prop :=
  ∃ x : Str v, ∀ p q r, clauses (p, q, r) = 1 → x p.1 = p.2 ∨ x q.1 = q.2 ∨ x r.1 = r.2

/-- For all large v, no circuit of size 2^(v^σ) decides 3-SAT on v variables. -/
def ThreeSatIsHard (σ : ℝ) : Prop := ∀ᶠ v in atTop, ¬DecidedInSize (Satisfiable v) (expSize σ v)

/-- The keyed function F has a learner of size Z with error δ. The learner is given the table of F(k, ·) and an input x,
and under every key it errs on at most a fraction δ of all x. -/
def LearnedInSize {v p : ℕ} (F : Str v × Str p → F2) (Z : ℕ) (δ : ℝ) : Prop :=
  ∃ A : Table p × Str p → F2, HasCirc A Z ∧ ∀ k, (unif (Str p)).pr (fun x => A (fun y => F (k, y), x) ≠ F (k, x)) ≤ δ

/-- Learning is hard at the exponent σ (Theorem 8.7). Some shallow function with v key bits has no learner of size
2^(v^σ) with error v^-c. -/
def LearningIsHard (σ : ℝ) : Prop := ∃ c, ∀ᶠ v : ℕ in atTop, ∃ p ≤ v ^ c, ∃ F : Str v × Str p → F2,
  HasDepth F (c * v.log2) ∧ ¬LearnedInSize F (expSize σ v) (1 / (v : ℝ) ^ c)

end ShallowCiphers
