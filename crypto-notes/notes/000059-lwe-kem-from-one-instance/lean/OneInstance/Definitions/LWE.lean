import OneInstance.Definitions.Cost
import Shared.Cryptography.Definitions.NoisyEquations

/-!
# The parameters, the assumption, and tests (Section 3)
-/

noncomputable section
namespace OneInstance
open Complexity Cryptography Matrix

/-- The residues modulo the prime `q = 8191`. -/
abbrev Zq := ZMod 8191

/-! ## The three parameter sets (Table 1) -/

structure Parameters where
  /-- A secret vector has `2n` entries. -/
  n : ℕ
  /-- Small entries lie between `-η` and `η`. -/
  η : ℕ
  /-- A secret vector has `t b` entries of absolute value `b`. -/
  t : Fin (η + 1) → ℕ
  /-- The number of the recipient's secret vectors. -/
  ℓA : ℕ
  /-- The LWE instance has `n₀` unknowns and `r₀` samples. -/
  (n₀ r₀ : ℕ)
  /-- The loss of the reduction. -/
  Λ : ℝ
  /-- The reduction's own work for each run, and the largest cost at which it applies. -/
  (G Wmax : ℕ)

def set₁ : Parameters where
  n := 3072; η := 3; t := ![1916, 2856, 1162, 210]; ℓA := 16; n₀ := 2896; r₀ := 3112
  Λ := 2 ^ (24.04 : ℝ); G := 2 ^ 47; Wmax := 2 ^ 326

def set₂ : Parameters where
  n := 4096; η := 2; t := ![3069, 4078, 1045]; ℓA := 20; n₀ := 3922; r₀ := 4150
  Λ := 2 ^ (20.30 : ℝ); G := 2 ^ 48; Wmax := 2 ^ 459

def set₃ : Parameters where
  n := 5120; η := 2; t := ![3836, 5100, 1304]; ℓA := 25; n₀ := 4916; r₀ := 5188
  Λ := 2 ^ (20.65 : ℝ); G := 2 ^ 49; Wmax := 2 ^ 558

def sets : List Parameters := [set₁, set₂, set₃]

/-! ## Systems, shuffles and syndromes -/

/-- A system of linear equations: a matrix and a right-hand side. -/
abbrev System (F rows columns : Type) := Matrix rows columns F × (rows → F)

/-- A signed permutation: a permutation of the positions, and a choice of entries to negate. -/
abbrev Shuffle (ι : Type) := Equiv.Perm ι × (ι → Bool)

/-- Applies a signed permutation to a vector. -/
def shuffle {ι F : Type} [Neg F] (σ : Shuffle ι) (e : ι → F) : ι → F := fun i => if σ.2 i then -e (σ.1 i) else e (σ.1 i)

/-- The syndrome `(x, 0) + C w` of the vector `e = (x, w)`. The rows `l` are free of noise. -/
def syndrome {n l F : Type} [Fintype n] [Semiring F] (C : Matrix (n ⊕ l) n F) (e : n ⊕ n → F) : n ⊕ l → F :=
  Sum.elim (e ∘ .inl) 0 + C *ᵥ (e ∘ .inr)

/-- The centred binomial distribution: the number of heads in `2η` fair tosses, minus `η`. -/
def centredBinomial (η : ℕ) : Law Zq := (binomial (2 * η) (1 / 2)).map fun heads : ℕ => (heads : Zq) - η

namespace Parameters
variable (P : Parameters)

/-! ## The assumption (Assumption 3.1) -/

/-- LWE with a uniform matrix, and with independent centred binomial entries in the secret and in the noise. -/
def lwe : NoisyEquations Zq (Fin P.r₀) (Fin P.n₀) where
  matrix := unif _
  secret := (centredBinomial P.η).iid _
  error := (centredBinomial P.η).iid _

/-- A solver receives one instance `(A₀, A₀ s + e)` and outputs a guess for `s`. -/
abbrev Solver := System Zq (Fin P.r₀) (Fin P.n₀) → Law (Fin P.n₀ → Zq)

/-- The probability that the solver finds the secret. -/
def solves (S : P.Solver) : ℝ := P.lwe.planted.ex fun (x, s) => (S x).mass s

/-- No algorithm of cost at most `W` finds the secret with probability at least 1/2. -/
def Hard (𝒜 : Algorithms) (W : ℕ) : Prop := ∀ S : P.Solver, 𝒜.Computes S W → P.solves S < 1 / 2

/-! ## Secret vectors (Definition 3.2) -/

/-- A pair of vectors of length `n`. -/
abbrev Pair := Fin P.n ⊕ Fin P.n → Zq

/-- A list of `2n` numbers, read as a pair of vectors. -/
def pairOfList (l : List ℕ) : P.Pair := fun i => l.getD (finSumFinEquiv i) 0

/-- The list of `t 0` zeros, `t 1` ones, and so on. -/
def L : List ℕ := (List.finRange (P.η + 1)).flatMap fun b => List.replicate (P.t b) b.val

/-- The secret vectors are the signed permutations of `L`. -/
def Ω : Set P.Pair := Set.range fun σ => shuffle σ (P.pairOfList P.L)

/-- The uniform distribution on the secret vectors. -/
def uniformSecret : Law P.Pair := (unif P.Pair).cond (· ∈ P.Ω)

/-! ## Tests -/

/-- The matrix `C` that a test reads, with `n + ℓA` rows and `n` columns. -/
abbrev TestMatrix := Matrix (Fin P.n ⊕ Fin P.ℓA) (Fin P.n) Zq

/-- The vector that a test reads. -/
abbrev TestVector := Fin P.n ⊕ Fin P.ℓA → Zq

/-- A test reads a matrix and a vector, and accepts or rejects. -/
abbrev Test := P.TestMatrix × P.TestVector → Law Bool

/-- The probability that the test accepts a uniform matrix with the syndrome of a uniform secret vector. -/
def p₁ (D : P.Test) : ℝ := (unif P.TestMatrix).ex fun C => P.uniformSecret.ex fun e => (D (C, syndrome C e)).mass true

/-- The probability that the test accepts a uniform matrix with a uniform vector. -/
def p₀ (D : P.Test) : ℝ := (unif P.TestMatrix).ex fun C => (unif P.TestVector).ex fun y => (D (C, y)).mass true

end Parameters
end OneInstance
