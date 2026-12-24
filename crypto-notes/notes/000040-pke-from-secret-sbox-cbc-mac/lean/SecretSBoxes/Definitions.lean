import Mathlib
import Shared.Cryptography.Definitions.Encryption
import ThreeXors.Paper.Definitions

/-!
# Two puzzles about secret S-boxes

The key of a MAC or a cipher is a list of complete tables on words of `w` bits. An attacker sees random inputs with
their outputs, and has to find tables that explain them. Everything is measured against the number `N = 2 ^ w` of
entries in a table.

From the shared library: `unif X` is the uniform distribution, `law f` is the distribution of `f` at a uniform argument,
and `μ.pr`, `μ.ex` and `μ.variance` are probability, mean and variance. `HasCirc A Z` says that a Boolean circuit with at
most `Z` gates computes `A`. A circuit reads and writes a function as the table of its values. It has no coins, which
only makes the assumptions weaker. From *Three XORs and an AND Gate* we take one definition, that of an obfuscator.
-/

set_option synthInstance.maxSize 4096 -- the types of keys are deeply nested
noncomputable section
namespace SecretSBoxes
open Complexity Cryptography Filter
open ThreeXors.Paper (AlmostPerfectObfuscationExists)

/-- Words of `w` bits. Addition is XOR. -/
abbrev Word (w : ℕ) : Type := Fin w → F2

/-- The number of words. -/
abbrev N (w : ℕ) : ℕ := 2 ^ w

/-- An S-box is a permutation of the words. -/
abbrev SBox (w : ℕ) : Type := Equiv.Perm (Word w)

/-- A table of `N` words, as an attacker writes it down. It need not be a permutation. -/
abbrev Table (w : ℕ) : Type := Word w → Word w

/-- `M` independent uniform inputs, each with its value under `f`. -/
def samples {X Y : Type} [Finite X] [Nonempty X] (f : X → Y) (M : ℕ) : Law (Fin M → X × Y) :=
  law fun (x : Fin M → X) i => (x i, f (x i))

/-! ## What hardness gives

Each assumption below has the form `hard w M Z`: at word length `w`, circuits of size `Z` fail to solve some puzzle from
`M` samples. -/

/-- With `N ^ ρ` samples, the puzzle is hard for every size `N ^ c`, once `N` is large. -/
def PolynomiallyHard (hard : (w M Z : ℕ) → Prop) (ρ : ℝ) : Prop :=
  ∀ c : ℕ, ∀ᶠ w in atTop, hard w ⌊(N w : ℝ) ^ ρ⌋₊ (N w ^ c)

/-- With `N ^ ρ` samples, the puzzle is hard for some size `2 ^ N ^ δ`, once `N` is large. -/
def SubexponentiallyHard (hard : (w M Z : ℕ) → Prop) (ρ : ℝ) : Prop :=
  ∃ δ > (0 : ℝ), ∀ᶠ w in atTop, hard w ⌊(N w : ℝ) ^ ρ⌋₊ (2 ^ ⌊(N w : ℝ) ^ δ⌋₊)

/-- The two parts of each encryption theorem (Definition 6.5). All the algorithms are Turing machines that run in time
polynomial in a security parameter `t`. Security against size `Z` means advantage at most `1 / Z`. The scheme encrypts one bit.
The obfuscator takes circuits that are padded to `t` inputs, gates and outputs, and all but a fraction `1 / 2 ^ t` of its coins
make it correct on every circuit and input. -/
structure GivesPublicKeys (hard : (w M Z : ℕ) → Prop) (ρ : ℝ) : Prop where
  /-- Polynomial hardness gives public-key encryption that resists chosen-ciphertext attacks of every polynomial size. -/
  polynomial : PolynomiallyHard hard ρ → CCAEncryptionExists Polynomially
  /-- Subexponential hardness gives such encryption and indistinguishability obfuscation, secure against size `2 ^ t`. -/
  subexponential : SubexponentiallyHard hard ρ →
    CCAEncryptionExists (AtSize fun t => 2 ^ t) ∧ AlmostPerfectObfuscationExists (AtSize fun t => 2 ^ t)

/-! ## CBC-MAC -/

namespace Mac
variable {r w M : ℕ}

/-- Messages of `r` words. -/
abbrev Message (r w : ℕ) : Type := Fin r → Word w

/-- The tag `S (xᵣ + S (⋯ + S (x₂ + S x₁) ⋯))` of a message. -/
def tag (S : Table w) (x : Message r w) : Word w := Fin.foldl r (fun state i => S (state + x i)) 0

/-- The segment number `a` of a message that is cut after every `l` words. Beyond the end of the message it has zeros. -/
def segment (l a : ℕ) (x : Message r w) : Message l w := fun i => if h : a * l + i < r then x ⟨a * l + i, h⟩ else 0

/-- A list of `M` messages with tags. -/
abbrev Data (r w M : ℕ) : Type := Fin M → Message r w × Word w

/-- `T` is a permutation that gives each message in the list its tag. -/
def Consistent (T : Table w) (data : Data r w M) : Prop :=
  Function.Bijective T ∧ ∀ i, tag T (data i).1 = (data i).2

/-- The probability that `A` finds a consistent table from `M` samples under the key `S`. -/
def success (A : Data r w M → Table w) (S : SBox w) : ℝ :=
  (samples (tag S) M).pr fun data => Consistent (A data) data

/-- Under a uniform S-box, no circuit of size `Z` succeeds half the time. -/
def HardOnAverage (r w M Z : ℕ) : Prop :=
  ∀ A : Data r w M → Table w, HasCirc A Z → (unif (SBox w)).ex (success A) < 1 / 2

/-- A weaker assumption (Definition 8.1): for each circuit of size `Z` there is some S-box on which it succeeds less
than half the time. -/
def HardForSomeKey (r w M Z : ℕ) : Prop :=
  ∀ A : Data r w M → Table w, HasCirc A Z → ∃ S : SBox w, success A S < 1 / 2

end Mac

/-! ## Tests of low degree -/

/-- A test of degree `D` is a sum of real terms. Each may depend on all the messages, but on at most `D` of the tags. -/
inductive HasDegree {X Y : Type} {M : ℕ} (D : ℕ) : ((Fin M → X × Y) → ℝ) → Prop
  | term (I : Finset (Fin M)) (f : (Fin M → X) → (I → Y) → ℝ) :
      I.card ≤ D → HasDegree D fun data => f (fun i => (data i).1) fun i => (data i).2
  | add {φ ψ} : HasDegree D φ → HasDegree D ψ → HasDegree D fun data => φ data + ψ data

/-! ## The cipher with three layers -/

namespace Cipher
variable {K w M : ℕ}

/-- A column of `K` words. -/
abbrev Column (K w : ℕ) : Type := Fin K → Word w

/-- A block has `K` columns. `x k i` is the word in column `k` and row `i`. -/
abbrev Block (K w : ℕ) : Type := Fin K → Column K w

/-- A key has an S-box for each of three layers and each position in the block. -/
abbrev Key (K w : ℕ) : Type := Fin 3 → Fin K → Fin K → SBox w

/-- The tables of a key, as an attacker writes them down. -/
abbrev Tables (K w : ℕ) : Type := Fin 3 → Fin K → Fin K → Table w

/-- A key, written out. -/
def tables (S : Key K w) : Tables K w := fun layer k i => S layer k i

/-- An invertible linear map for each of the two rounds and each column. -/
abbrev Mixing (K w : ℕ) : Type := Fin 2 → Fin K → (Column K w ≃+ Column K w)

/-- Apply its own S-box to each word. -/
def subWords (S : Fin K → Fin K → SBox w) (x : Block K w) : Block K w := fun k i => S k i (x k i)

/-- Rotate row `i` by `i` places. Addition in `Fin K` is modulo `K`. -/
def shiftRows (x : Block K w) : Block K w := fun k i => x (k + i) i

/-- Apply its own linear map to each column. -/
def mixColumns (Λ : Fin K → (Column K w ≃+ Column K w)) (x : Block K w) : Block K w := fun k => Λ k (x k)

/-- The cipher: two rounds in the manner of AES, and a third layer of S-boxes. -/
def encrypt (Λ : Mixing K w) (S : Key K w) : Block K w → Block K w :=
  subWords (S 2) ∘ (mixColumns (Λ 1) ∘ shiftRows ∘ subWords (S 1)) ∘ (mixColumns (Λ 0) ∘ shiftRows ∘ subWords (S 0))

/-- When words are read as elements of a field, `L` multiplies by a matrix whose square submatrices are all invertible. -/
def IsMDS (L : Column K w → Column K w) : Prop :=
  ∃ (F : Type) (_ : Field F) (read : Word w ≃+ F) (A : Matrix (Fin K) (Fin K) F),
    (∀ (n : ℕ) (rows cols : Fin n ↪ Fin K), (A.submatrix rows cols).det ≠ 0) ∧
    ∀ x i, read (L x i) = ∑ j, A i j * read (x j)

/-- Each input word of `L`, with the others set to zero, acts on each output word by a bijection. Over a field, this
says that the matrix has no zero entry. -/
def EntriesInvertible (L : Column K w → Column K w) : Prop :=
  ∀ i j, Function.Bijective fun v : Word w => L (Pi.single j v) i

/-- All that the proof needs of the mixing. It is weaker than being MDS. -/
def Admissible (Λ : Mixing K w) : Prop := ∀ round k, EntriesInvertible (Λ round k) ∧ EntriesInvertible (Λ round k).symm

/-- A list of `M` plaintexts with ciphertexts. -/
abbrev Data (K w M : ℕ) : Type := Fin M → Block K w × Block K w

/-- `T` lists the S-boxes of a key that gives the same cipher as `S`. -/
def Equivalent (Λ : Mixing K w) (T : Tables K w) (S : Key K w) : Prop :=
  ∃ S' : Key K w, tables S' = T ∧ encrypt Λ S' = encrypt Λ S

/-- The probability that `A` finds a key equivalent to `S` from `M` samples. -/
def success (Λ : Mixing K w) (A : Data K w M → Tables K w) (S : Key K w) : ℝ :=
  (samples (encrypt Λ S) M).pr fun data => Equivalent Λ (A data) S

/-- With the public mixing `Λ` and independent uniform S-boxes, no circuit of size `Z` succeeds half the time. -/
def HardOnAverage (Λ : Mixing K w) (M Z : ℕ) : Prop :=
  ∀ A : Data K w M → Tables K w, HasCirc A Z → (unif (Key K w)).ex (success Λ A) < 1 / 2

/-- A weaker assumption (Definition 9.1(a)): with some public mixing, for each circuit of size `Z` there is some key on
which it succeeds less than half the time. -/
def HardForSomeKey (K w M Z : ℕ) : Prop :=
  ∃ Λ : Mixing K w, Admissible Λ ∧ ∀ A : Data K w M → Tables K w, HasCirc A Z → ∃ S : Key K w, success Λ A S < 1 / 2

/-- Definition 9.1(b): the mixing is secret too, and the circuit has to encrypt every block. Up to a power of `N` in the size,
this assumption is weaker still. -/
def CodebookIsHard (K w M Z : ℕ) : Prop :=
  ∀ A : Data K w M × Block K w → Block K w, HasCirc A Z → ∃ (Λ : Mixing K w) (S : Key K w), Admissible Λ ∧
    ((samples (encrypt Λ S) M).pr fun data => ∀ x, A (data, x) = encrypt Λ S x) < 1 / 2

end Cipher

end SecretSBoxes
