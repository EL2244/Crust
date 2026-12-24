import Shared.Cryptography.Definitions.Algorithms
import Shared.Cryptography.Definitions.LocalFunctions

/-! # Sparse LPN with a worst-case matrix (Section 5.2)

A matrix `A : Tuples N m k` has `m` rows. A row is a tuple of `k` positions below `N`, written in binary, and stands for
the sum of the unknowns at these positions. Positions may repeat. Up to a polynomial factor in the size, this assumes less
than the introduction's "`k` ones in each row", which is `HardOnMatrices` (see `HardMatrix/Ordinary`). -/

noncomputable section
namespace WorstCaseLpn
open Complexity Cryptography Filter

section
variable {N m k : ℕ}

/-- The noisy right sides `A x + e`. The bits of `e` are independent, and each is 1 with probability `μ`. -/
def rightSides (μ : ℝ) (A : Tuples N m k) (x : Str N) : Law (Str m) :=
  (bernoulliBits (Fin m) μ).map fun e i => ∑ j, x (A i j) + e i

/-- A matrix drawn from `𝒜`, together with its noisy right sides under a uniform secret. -/
def samples (μ : ℝ) (𝒜 : Law (Tuples N m k)) : Law (Tuples N m k × Str m) :=
  𝒜.bind fun A => (unif (Str N)).bind fun x => (rightSides μ A x).map fun y => (A, y)

/-- A probabilistic test reads a matrix and one bit for each row, and accepts by answering 1. -/
abbrev Test (N m k : ℕ) : Type := Tuples N m k × Str m → Law F2

/-- The probability that `D` accepts the matrix `A` with right sides drawn from `Y`. -/
def acceptance (D : Test N m k) (A : Tuples N m k) (Y : Law (Str m)) : ℝ := (Y.bind fun y => D (A, y)).pr (· = 1)

/-- **Definition 5.1.** For every matrix and every secret, `D` tells noisy right sides from uniform bits, and is wrong at most a
quarter of the time. -/
def IsWorstCaseDistinguisher (μ : ℝ) (D : Test N m k) : Prop :=
  ∀ A, acceptance D A (unif (Str m)) ≤ 1 / 4 ∧ ∀ x, 3 / 4 ≤ acceptance D A (rightSides μ A x)

end

/-- The parameters of the problem. In `N` unknowns there are `⌊N ^ σ⌋` equations of `k` terms, with the noise rate `rate N`. -/
structure SparseLPN where
  k : ℕ
  σ : ℝ
  rate : ℕ → ℝ

namespace SparseLPN
variable (P : SparseLPN)

/-- **The assumption.** In `N` unknowns, no circuit with `S` gates and `S` fair coins is a worst-case distinguisher. The
paper rules out more, namely a random member of any finite family of such circuits. -/
def Hard (N S : ℕ) : Prop :=
  ¬∃ D : Test N ⌊(N : ℝ) ^ P.σ⌋₊ P.k, HasRandomCirc D S ∧ IsWorstCaseDistinguisher (P.rate N) D

open Matrix in
/-- The same if the circuit reads a matrix over `F2`, and has to be right only on those with exactly `k` ones in each row. -/
def HardOnMatrices (N S : ℕ) : Prop :=
  ¬∃ D : Matrix (Fin ⌊(N : ℝ) ^ P.σ⌋₊) (Fin N) F2 × Str ⌊(N : ℝ) ^ P.σ⌋₊ → Law F2, HasRandomCirc D S ∧
    ∀ A : Matrix _ _ F2, (∀ i, hammingNorm (A i) = P.k) → ((unif _).bind fun y => D (A, y)).pr (· = 1) ≤ 1 / 4 ∧
      ∀ x, 3 / 4 ≤ ((bernoulliBits _ (P.rate N)).bind fun e => D (A, A *ᵥ x + e)).pr (· = 1)

/-- The problem is hard against every polynomial size, at least when `N` is a large power of two. -/
def PolynomiallyHard : Prop := ∀ q : ℕ, ∀ᶠ u : ℕ in atTop, P.Hard (2 ^ u) (2 ^ (q * u))

/-- The same against the size `2 ^ N ^ δ`, for some `δ > 0`. -/
def SubexponentiallyHard : Prop := ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ u : ℕ in atTop, P.Hard (2 ^ u) ⌊(2 : ℝ) ^ (2 : ℝ) ^ (δ * u)⌋₊

/-- The theorems have two cases. In the first, `σ` exceeds the golden ratio, and the rate is at most a constant below 1/2. -/
def ConstantNoise : Prop := Real.goldenRatio < P.σ ∧ ∃ μ : ℝ, μ < 1 / 2 ∧ ∀ᶠ N : ℕ in atTop, P.rate N ≤ μ

/-- In the second, `σ` exceeds 1, and the rate is at most `N ^ -ε` for some `ε > 0`. -/
def LowNoise : Prop := 1 < P.σ ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ N : ℕ in atTop, P.rate N ≤ (N : ℝ) ^ (-ε)

end SparseLPN

end WorstCaseLpn
