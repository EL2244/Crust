import WorstCaseLpn.Definitions
import Shared.Cryptography.Definitions.Encryption
import Shared.Cryptography.Definitions.NoisyEquations
import Shared.Cryptography.Definitions.Obfuscation
import ThreeXors.Paper.Definitions

/-! # Public-key encryption from sparse LPN with a worst-case matrix

Circuits, encryption and obfuscation are those of the shared library, and the almost perfect obfuscator is that of Three XORs. The
algorithms of a scheme are Turing machines without advice, although the assumption gives no way to find a hard matrix. Attackers
are circuits. -/

noncomputable section
namespace WorstCaseLpn
open Complexity Cryptography Filter
open ThreeXors.Paper (AlmostPerfectObfuscationExists)

/-- **The headline.** Public-key encryption exists unless, for infinitely many `N`, a single probabilistic circuit of polynomial
size solves the problem for every matrix with `N ^ 1.62` rows of four terms, at the noise rate 1/10. -/
def Headline : Prop :=
  CCAEncryptionExists Polynomially ∨
    ∃ q : ℕ, ∃ᶠ N : ℕ in atTop, ∃ D : Test N ⌊(N : ℝ) ^ (1.62 : ℝ)⌋₊ 4,
      HasRandomCirc D (N ^ q) ∧ IsWorstCaseDistinguisher (1 / 10) D

/-- **Theorem 1.1.** Suppose that for all large `N`, every probabilistic circuit of polynomial size fails on some matrix and
secret. Then there is public-key encryption that is secure against chosen ciphertexts. If circuits of size `2 ^ N ^ δ` fail as
well, then there is an indistinguishability obfuscator. -/
def MainTheorem : Prop := ∀ P : SparseLPN, P.ConstantNoise ∨ P.LowNoise →
  ((∀ q : ℕ, ∀ᶠ N : ℕ in atTop, P.Hard N (N ^ q)) → CCAEncryptionExists Polynomially) ∧
  ∀ δ : ℝ, 0 < δ → (∀ᶠ N : ℕ in atTop, P.Hard N ⌊(2 : ℝ) ^ (N : ℝ) ^ δ⌋₊) → ObfuscationExists Subexponentially

/-- The same as the introduction words it, for matrices with `k` ones in each row. -/
def MainTheoremOnMatrices : Prop := ∀ P : SparseLPN, P.ConstantNoise ∨ P.LowNoise →
  ((∀ q : ℕ, ∀ᶠ N : ℕ in atTop, P.HardOnMatrices N (N ^ q)) → CCAEncryptionExists Polynomially) ∧
  ∀ δ : ℝ, 0 < δ → (∀ᶠ N : ℕ in atTop, P.HardOnMatrices N ⌊(2 : ℝ) ^ (N : ℝ) ^ δ⌋₊) → ObfuscationExists Subexponentially

/-- **Theorem 5.2.** It is enough that the problem is hard when `N` is a power of two. In part (b), the scheme and the obfuscator
run in time polynomial in `n`, while their errors, and the advantage of attackers of size `2 ^ n`, are at most `2 ^ -n`. Almost
all coins of the obfuscator serve for all circuits at once. -/
def ExactTheorem : Prop := ∀ P : SparseLPN, P.ConstantNoise ∨ P.LowNoise →
  (P.PolynomiallyHard → CCAEncryptionExists Polynomially) ∧
  (P.SubexponentiallyHard → CCAEncryptionExists (AtSize (2 ^ ·)) ∧ AlmostPerfectObfuscationExists (AtSize (2 ^ ·)))

/-- **Corollary 5.3.** Any way of choosing the matrix will do, if it keeps the advantage of small circuits below 1/2. The matrix
may have more rows and the noise may be lower, and nobody has to be able to sample from `𝒜 u`. -/
def AnyDistribution : Prop := ∀ P : SparseLPN, P.ConstantNoise ∨ P.LowNoise →
  ∀ (m : ℕ → ℕ) (μ : ℕ → ℝ) (𝒜 : ∀ u, Law (Tuples (2 ^ u) (m u) P.k)),
    (∀ᶠ u : ℕ in atTop, ⌊((2 ^ u : ℕ) : ℝ) ^ P.σ⌋₊ ≤ m u ∧ μ u ≤ P.rate (2 ^ u)) →
    (∀ q : ℕ, ∀ᶠ u : ℕ in atTop, ∃ ε < 1 / 2, samples (μ u) (𝒜 u) ≈[2 ^ (q * u), ε] (𝒜 u).prod (unif (Str (m u)))) →
    CCAEncryptionExists Polynomially

/-- The same for sparse LPN as it is usually written, for all large `N` and with a matrix over `F2` that has `k` ones in each row.
For the assumption of Ragavan, Vafa and Vaikuntanathan (Section 4), let `𝒜` be the hard part of their distribution. -/
def OrdinaryMatrices : Prop := ∀ P : SparseLPN, P.ConstantNoise ∨ P.LowNoise →
  ∀ (m : ℕ → ℕ) (𝒜 : ∀ N, Law (Matrix (Fin (m N)) (Fin N) F2)),
    (∀ᶠ N : ℕ in atTop, ⌊(N : ℝ) ^ P.σ⌋₊ ≤ m N ∧ ∀ A ∈ (𝒜 N).support, ∀ i, hammingNorm (A i) = P.k) →
    (∀ q : ℕ, ∀ᶠ N : ℕ in atTop, ∃ ε < 1 / 2, NoisyEquations.DecisionHard ⟨𝒜 N, unif _, bernoulliBits _ (P.rate N)⟩ (N ^ q) ε) →
    CCAEncryptionExists Polynomially

end WorstCaseLpn
