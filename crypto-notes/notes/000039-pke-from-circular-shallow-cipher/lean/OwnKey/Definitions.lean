import Mathlib
import Shared.Complexity.Bits.Binary
import Shared.Cryptography.Definitions.Encryption
import Shared.Cryptography.Definitions.Pseudorandomness
import Shared.LinearAlgebra.Definitions.Growth

/-! # Definitions

The notions of the paper, in the vocabulary of Mathlib and the shared library:

* `F2` is `ZMod 2`, the field of bits, and `Str n` is `Fin n → F2`, the blocks of n bits. So `+` on bits and on blocks
  is XOR, `b • k` is the block k if b = 1 and zero otherwise, and `a ⬝ᵥ x` is the inner product.
* `num x` is the block x as an integer, in which bit j has weight 2^j. `bin n a` is the block of the integer a mod 2^n.
* `HasCirc f T` says that a circuit with at most T gates of fan-in two computes f. A function that is given to a circuit
  is given as its whole table.
* `μ : Law α` is a probability distribution, with the probabilities `μ.pr` and the means `μ.ex`. `unif α` is the uniform
  one, and `law f` is the distribution of f at a uniform argument. `Law.pi` makes independent draws, and `examples q f`
  draws q pairs (x, f x) with uniform x.
* `μ ≈[Z, ε] ν` says that circuits of size Z tell μ from ν with advantage at most ε. `Pseudorandom μ Z ε` is the case in
  which ν is uniform. `OracleIndist Z ε μ ν` says the same of circuits that query a function drawn from μ or ν. -/

noncomputable section
namespace OwnKey
open Complexity Cryptography Filter

variable {m n T : ℕ}

/-! ## Size, depth and block lengths -/

/-- The size 2^(n^s), rounded down. Security against this size is security *at the exponent* s. -/
def subexponential (s : ℝ) (n : ℕ) : ℕ := ⌊(2 : ℝ) ^ (n : ℝ) ^ s⌋₊

/-- The size 2^((log n)^γ), rounded down. -/
def quasiPolynomial (γ : ℝ) (n : ℕ) : ℕ := ⌊(2 : ℝ) ^ Real.logb 2 n ^ γ⌋₊

/-- A formula of depth at most d computes f. Its leaves are input bits or constants, and its gates are arbitrary
functions of two bits. A function of n bits is *shallow* if it has depth O(log n). -/
inductive HasDepth : (Str n → F2) → ℕ → Prop
  | input (j : Fin n) {d : ℕ} : HasDepth (fun x => x j) d
  | const (b : F2) {d : ℕ} : HasDepth (fun _ => b) d
  | gate (op : F2 → F2 → F2) {f g : Str n → F2} {d : ℕ} :
      HasDepth f d → HasDepth g d → HasDepth (fun x => op (f x) (g x)) (d + 1)

/-- The block lengths of a family meet the interval [y, 2y] for every large y. They may be all numbers, the multiples of
a word length, or the powers of two. -/
structure BlockLengths where
  set : Set ℕ
  dense : ∀ᶠ y in atTop, ∃ n ∈ set, y ≤ n ∧ n ≤ 2 * y

/-- `∀ᶠ n in N.large` means "for all large block lengths n". -/
def BlockLengths.large (N : BlockLengths) : Filter ℕ := atTop ⊓ 𝓟 N.set

/-! ## Public-key encryption -/

/-- **PKE(β)** (Definition 7.2). Some polynomial-time public-key scheme for one-bit messages has the following
properties for all large t, where Z = 2^((log t)^β). All but a fraction 1/Z of the keys always decrypt correctly, and
circuits of size Z have advantage at most 1/Z in an adaptive chosen-ciphertext attack. The scheme's algorithms are
Turing machines without advice, although the ciphers below need only have circuits. The details are in
`Shared.Cryptography.Definitions.Encryption`. -/
def PKE (β : ℝ) : Prop := CCAEncryptionExists (AtSize (quasiPolynomial β))

/-! ## Circular security -/

/-- Addition modulo 2^n, the paper's ⊞. In Lean it has a subscript, since Mathlib uses the plain symbol. -/
def addMod (x y : Str n) : Str n := bin n (num x + num y)

@[inherit_doc] scoped infixl:65 " ⊞ₙ " => addMod

/-- Counter mode for the block function F. With the counter r, it encrypts w₁, …, wₗ as
(r, F(r ⊞ 1) ⊕ w₁, …, F(r ⊞ l) ⊕ wₗ). -/
def counterMode {l : ℕ} (F : Str n → Str n) (w : Fin l → Str n) (r : Str n) : Str n × (Fin l → Str n) :=
  (r, fun i => F (r ⊞ₙ bin n (i + 1)) + w i)

/-- A key is a list of m blocks. -/
abbrev Key (m n : ℕ) : Type := Fin m → Str n

/-- A query is a message of any number of blocks, or a symbol that stands for the key. -/
inductive Query (m n : ℕ) : Type
  | message (l : ℕ) (w : Fin l → Str n)
  | key

/-- The number of blocks to be encrypted. -/
def Query.length : Query m n → ℕ
  | .message l _ => l
  | .key => m

/-- The blocks to be encrypted, if the key is k. -/
def Query.plaintext (k : Key m n) : (q : Query m n) → Fin q.length → Str n
  | .message _ w => w
  | .key => k

/-- The query itself and the bits of a chosen message count as one gate each. -/
def Query.size : Query m n → ℕ
  | .message l _ => 1 + l * n
  | .key => 1

/-- One ciphertext for each query in the list Q. -/
abbrev Answers {ι : Type} (Q : ι → Query m n) : Type := (i : ι) → Str n × (Fin (Q i).length → Str n)

/-- The real oracle draws a uniform key, and encrypts each message with a fresh uniform counter. -/
def realAnswers {ι : Type} [Finite ι] (E : Key m n → Str n → Str n) (Q : ι → Query m n) : Law (Answers Q) := do
  let k ← unif (Key m n)
  let r ← unif (ι → Str n)
  return fun i => counterMode (E k) ((Q i).plaintext k) (r i)

/-- The ideal oracle encrypts the same number of zero blocks. -/
def idealAnswers {ι : Type} [Finite ι] (E : Key m n → Str n → Str n) (Q : ι → Query m n) : Law (Answers Q) := do
  let k ← unif (Key m n)
  let r ← unif (ι → Str n)
  return fun i => counterMode (E k) 0 (r i)

/-- **Circular security of counter mode** (Definition 8.1). An adversary is a list of queries, fixed in advance, and a
circuit that reads the answers. No adversary of total size Z has an advantage above ε. This asks for less than the usual
notion, in which the queries are adaptive. -/
def CircularSecure (E : Key m n → Str n → Str n) (Z : ℕ) (ε : ℝ) : Prop :=
  ∀ (q : ℕ) (Q : Fin q → Query m n) (S : ℕ), ∑ i, (Q i).size + S ≤ Z → realAnswers E Q ≈[S, ε] idealAnswers E Q

/-- The assumption on the hash function of free-XOR garbling. For any distinct blocks xᵢ and any bits bᵢ, at most Z of
each, the blocks H(xᵢ ⊕ k) ⊕ bᵢk look uniform when k is uniform. -/
def CircularCorrelationRobust (H : Str n → Str n) (Z : ℕ) : Prop :=
  ∀ q ≤ Z, ∀ (x : Fin q → Str n) (b : Fin q → F2), Function.Injective x →
    Pseudorandom (law fun (k : Str n) i => H (x i + k) + b i • k) Z (1 / Z)

/-! ## The mixed cipher -/

/-- The Even–Mansour cipher with its second XOR changed to an addition. Under the key (k, k') it maps x to
P(x ⊕ k) ⊞ k'. -/
def mixedCipher (P : Str n → Str n) (key : Str n × Str n) (x : Str n) : Str n := P (x + key.1) ⊞ₙ key.2

/-- The table of a uniformly random permutation. -/
def randomPermutation (n : ℕ) : Law (Str n → Str n) := law fun π : Equiv.Perm (Str n) => ⇑π

/-- No circuit of size Z tells the mixed cipher, under a uniform key, from a random permutation with advantage above 1/3
(Definition 7.1). The circuit reads the table of all ciphertexts at fixed positions, so its plaintexts are chosen in
advance. This too asks for less than the usual notion. -/
def MixedCipherIsPseudorandom (P : Str n → Str n) (Z : ℕ) : Prop := law (mixedCipher P) ≈[Z, 1 / 3] randomPermutation n

/-- Key recovery is Z-hard. Given Z uniform plaintexts and their ciphertexts, no circuit of size Z finds a uniform key
of the mixed cipher with probability above 1/Z. -/
def KeyRecoveryIsHard (P : Str n → Str n) (Z : ℕ) : Prop :=
  ∀ A : (Fin Z → Str n × Str n) → Str n × Str n, HasCirc A Z →
    ((unif _).ex fun key => (examples Z (mixedCipher P key)).pr fun pairs => A pairs = key) ≤ 1 / Z

/-- Some shallow keyed Boolean function is pseudorandom at some exponent s > 0 (Definition 7.1). Here F is the
distribution of its truth table under a random key. -/
def ShallowPseudorandomFunctionExists : Prop := ∃ (N : BlockLengths) (c : ℕ), ∃ s > 0, ∀ᶠ n in N.large,
  ∃ F : Law (Str n → F2), (∀ f ∈ F.support, HasDepth f (c * n.log2)) ∧ Pseudorandom F (subexponential s n) (1 / 3)

/-! ## The AND gate

A wire of a garbled circuit has a *mask* K. If it carries the bit b, then its *label* is K ⊕ bk, where k is the first
half of the cipher's key. -/

/-- Subtraction modulo 2^n, the paper's ⊟. -/
def subMod (x y : Str n) : Str n := bin n (num x + (2 ^ n - num y))

@[inherit_doc] scoped infixl:65 " ⊟ₙ " => subMod

/-- Half of a block, rounded down. -/
def halve (x : Str n) : Str n := bin n (num x / 2)

/-- The mask of the output of an AND gate, if its inputs have the masks K₁ and K₂ and its public string is ρ
(equation 9.1). -/
def andMask (P : Equiv.Perm (Str n)) (K₁ K₂ : Str n) (ρ : Fin 4 → Str n) : Str n :=
  P.symm (ρ 3 ⊞ₙ halve (P (ρ 0 + K₁) ⊞ₙ P (ρ 1 + K₂) ⊟ₙ P (ρ 2 + (K₁ + K₂))))

/-! ## Encrypting the bits of one's own key -/

/-- A secret-key encryption scheme of size T for one-bit messages (Definition 7.3). Encryption reads the key, the
message and its coins. -/
structure SecretKeyScheme (T : ℕ) where
  (keyLength coins ciphertextLength : ℕ)
  enc : Str keyLength × F2 × Str coins → Str ciphertextLength
  dec : Str keyLength × Str ciphertextLength → F2
  correct : ∀ X b r, dec (X, enc (X, b, r)) = b
  short : keyLength ≤ T ∧ coins ≤ T ∧ ciphertextLength ≤ T
  small : HasCirc enc T ∧ HasCirc dec T

/-- An affine Boolean function of κ bits, given by its coefficients and its constant term. -/
abbrev Affine (κ : ℕ) : Type := Str κ × F2

/-- Its value at X. -/
def Affine.eval {κ : ℕ} (g : Affine κ) (X : Str κ) : F2 := g.1 ⬝ᵥ X + g.2

/-- The oracle that draws a uniform key X and answers the query g with a fresh encryption of `message g X`. An oracle of
the shared library gives the same answer when a query is repeated. So a query also carries a tag of t bits, and by
changing the tag one gets a new, independent encryption for the same g. -/
def SecretKeyScheme.oracle (S : SecretKeyScheme T) (t : ℕ) (message : Affine S.keyLength → Str S.keyLength → F2) :
    Law (Affine S.keyLength × Str t → Str S.ciphertextLength) := do
  let X ← unif (Str S.keyLength)
  Law.pi fun query => law fun r => S.enc (X, message query.1 X, r)

/-- **Affine-KDM security against size Z** (Definition 7.3). No circuit that makes adaptive queries tells encryptions of
g(X) from encryptions of 0 with advantage above 1/Z. An oracle gate of the shared library returns only one bit of a
ciphertext, so we allow Z·T gates where the paper allows Z. -/
def SecretKeyScheme.AffineKDMSecure (S : SecretKeyScheme T) (Z : ℕ) : Prop :=
  OracleIndist (Z * T) (1 / Z) (S.oracle Z fun g X => g.eval X) (S.oracle Z fun _ _ => 0)

end OwnKey
