import ManyRounds.Definitions.Cipher
import ThreeXors.Paper.StatementsInFull

/-! # The assumption, the conclusions and the two ingredients

Distributions, circuits and encryption are those of the shared library.

* The elements of a type X with `Bits X` are strings: `bit i x`, in the field `F2`, is the bit of x at the position
  `i : Idx X`. Pairs and tables are written out entry by entry.
* `unif X` is the uniform distribution, `μ.pr E` is a probability, and `law f` is the distribution of f at a uniform
  argument.
* `μ ≈[Z, ε] ν` says that circuits with Z gates of fan-in two tell μ from ν with advantage at most ε.

Obfuscation and the hint problem are those of *Three XORs and an AND Gate* (`ThreeXors.Paper`). -/

noncomputable section
namespace ManyRounds
open Filter Complexity Cryptography

/-! ## The assumption -/

/-- An attacker sees an element of the field as it is written. -/
instance {u : ℕ} (K : BinaryField u) : Bits K := ⟨Fin u, fun i x => K.write x i⟩

section
variable {Key X : Type} [Finite Key] [Nonempty Key] [Finite X] [Nonempty X] [Bits X]

/-- q independent uniform plaintexts, with their ciphertexts under one uniform key. -/
def knownPairs (E : Key → X → X) (q : ℕ) : Law (Fin q → X × X) := (law E).bind (examples q)

/-- **Security under known-plaintext attack** (Definition 8.1). Given q pairs, no circuit of size Z tells the cipher E from
a uniform permutation with advantage more than 1/3. -/
def KPA (E : Key → X → X) (q Z : ℕ) : Prop :=
  knownPairs E q ≈[Z, 1 / 3] knownPairs (fun (π : Equiv.Perm X) x => π x) q

end

/-- The power θ of the number N^(D²) of all blocks, rounded down. -/
def plaintexts (θ : ℝ) (D u : ℕ) : ℕ := ⌊((4 : ℝ) ^ u) ^ (θ * (D : ℝ) ^ 2)⌋₊

/-! ## The conclusions -/

/-- The two parts of the main theorem, for an assumption `Secure u Z` about N = 4^u words and circuits of size Z. -/
structure ImpliesPublicKeys (Secure : ℕ → ℕ → Prop) : Prop where
  /-- (a) Suppose security against size N^J, for every J and all large N. Then some polynomial-time public-key scheme for
  encrypting a bit resists adaptive chosen-ciphertext attacks of every polynomial size. -/
  polynomial : (∀ J : ℕ, ∀ᶠ u in atTop, Secure u ((4 ^ u) ^ J)) → CCAEncryptionExists Polynomially
  /-- (b) Suppose security against size 2^(N^ε), for some ε > 0 and all large N. Then there are such a scheme and an
  indistinguishability obfuscator for all circuits that run in time polynomial in the security parameter t and are secure
  against size 2^t. The obfuscator may err on a fraction 2^(-t) of its coins. -/
  subexponential : ∀ ε : ℝ, 0 < ε → (∀ᶠ u in atTop, Secure u (2 ^ ⌊((4 : ℝ) ^ u) ^ ε⌋₊)) →
    CCAEncryptionExists (AtSize (2 ^ ·)) ∧ ThreeXors.Paper.AlmostPerfectObfuscationExists (AtSize (2 ^ ·))

/-! ## The two ingredients -/

/-- For every key, `f key` is a sum of m products of k factors, and each factor reads at most z bits of the input. The
bits that a factor reads do not depend on the key. -/
def IsSumOfProducts {Key X : Type} [Bits X] (f : Key → X → F2) (m k z : ℕ) : Prop :=
  ∃ reads : Fin m → Fin k → Fin z → Idx X, ∀ key, ∃ table : Fin m → Fin k → Str z → F2,
    ∀ x, f key x = ∑ i, ∏ a, table i a fun b => bit (reads i a b) x

open ThreeXors.Paper in
/-- The hint problem is (y, L)-hard (Definition 6.5). A string x of 2^y bits is hidden. The attacker sees a circuit g and two
labels for each bit of x. The label for the bit's true value comes from g(x), and the other is uniform. Every probabilistic
circuit of size 2^L has some g and x for which it finds the first bit of x with probability below 1/2 + 2^(-L). -/
def HintIsHard (y L : ℕ) : Prop :=
  ∀ A, circuits.Computes A (2 ^ L) → ∃ (g : Description (2 ^ y) ((2 ^ y) ^ 3) (2 ^ y * 2 ^ y)) (x : Str (2 ^ y)),
    ((law (hintInstance g x)).bind A).pr (· = x 0) < 1 / 2 + 1 / 2 ^ L

end ManyRounds
