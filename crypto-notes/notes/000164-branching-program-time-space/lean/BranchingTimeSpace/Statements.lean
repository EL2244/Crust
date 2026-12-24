import BranchingTimeSpace.Definitions
import Shared.Complexity.Definitions.BranchingProgram
import Shared.Complexity.Definitions.CircuitClasses

/-!
# What is proved

Every statement here is proved without hypotheses. `PolyTime` and `P` are the shared library's polynomial time on Turing
machines, where a natural number in the input is written in unary.
-/

namespace BranchingTimeSpace

open Real Complexity

/-! ## The lower bound (Section 1) -/

/-- **Theorem 1.2.** If `n / S ≥ 2¹⁰⁰⁰`, a program with space `S` and time `n log(n/S) / 1000` can hardly do better than
guess the first bit of the product, in whatever basis the field is written. A deterministic program `P` is the case
`R = Law.pure P`. -/
def MainTheorem : Prop :=
  ∀ (N : ℕ) [NeZero N] (β : FieldBasis N) (S : ℝ) (R : Randomized (Position N)),
    let n : ℝ := 5 * N
    1 ≤ S → 2 ^ 1000 ≤ n / S → R.RunsIn (n * logb 2 (n / S) / 1000) S →
      R.success (prodBit β) ≤ 1 / 2 + exp (-(n / S) ^ (1 / 3 : ℝ))

/-- **The abstract.** With space up to a small constant times `n`, any constant advantage on a random input takes time
`Ω(n log(n/S))`. -/
def Tradeoff : Prop :=
  ∀ ε > (0 : ℝ), ∃ c > (0 : ℝ), ∀ (N : ℕ) [NeZero N] (β : FieldBasis N) (T S : ℝ) (R : Randomized (Position N)),
    let n : ℝ := 5 * N
    1 ≤ S → S ≤ c * n → R.RunsIn T S → 1 / 2 + ε ≤ R.success (prodBit β) → n * logb 2 (n / S) / 1000 ≤ T

/-- Error 1/3 in space `n ^ 0.99` takes time `Ω(n log n)`. -/
def NLogN : Prop :=
  ∃ c > (0 : ℝ), ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N] (β : FieldBasis N) (T : ℝ) (R : Randomized (Position N)),
    let n : ℝ := 5 * N
    N₀ ≤ N → R.RunsIn T (n ^ (99 / 100 : ℝ)) → R.Computes (prodBit β) → c * (n * logb 2 n) ≤ T

/-! ## The function is in P (Section 1) -/

open Polynomial in
/-- **Shoup's theorem over `𝔽₂`,** which the paper cites: an irreducible polynomial of any degree `N ≥ 1` is found in
deterministic time polynomial in `N`. -/
def FindIrreducible : Prop :=
  ∃ c : ∀ N : ℕ, Fin N → Bit, PolyTime c ∧ ∀ N ≥ 1, Irreducible (X ^ N + ∑ i, C (c N i) * X ^ i.val)

/-- In a suitable polynomial basis for each size, the first bit of the product is computed in polynomial time. -/
def ProdInP : Prop :=
  ∃ β : ∀ N : ℕ, FieldBasis (N + 1), (∀ N, IsPolynomialBasis (β N)) ∧
    PolyTime fun x : Σ N, Input (N + 1) => prodBit (β x.1) x.2

/-- **Some problem in P needs time `Ω(n log(n/S))`,** at every large length `n`, for space up to a small constant times `n`
and error 1/3. This statement uses no definition of this project. Its programs are the shared library's, which have no
layers and may have cycles, and whose space is the logarithm of the number of nodes. `atLength L n x` is the bit that says
whether `x ∈ L`, and `B.Outputs x b T` means that `B` answers `b` after at most `T` reads. -/
def HardLanguage : Prop :=
  ∃ L ∈ P, ∃ c > (0 : ℝ), ∀ (n T : ℕ) (S : ℝ) (R : Law (BranchingProgram (Fin n) Bool)),
    1 ≤ S → S ≤ c * n → (∀ B ∈ R.support, B.size ≤ (2 : ℝ) ^ S) →
      (∀ x, 2 / 3 ≤ R.pr fun B => B.Outputs x (atLength L n x) T) → c * (n * logb 2 (n / S)) ≤ T

/-! ## The steps of the proof (Section 3) -/

/-- **Lemma 3.1.** The fourth derivative of the product is nearly unbiased. -/
def ProductBias : Prop := ∀ (N : ℕ) [NeZero N] (β : FieldBasis N) (m : ℕ), Δ m (prodBit β) ≤ 4 * (m / N : ℝ) ^ m

/-- **Lemma 3.2,** the inequality of Babai, Nisan and Szegedy. The variables `u j` are independent with laws `μ j`, and
`φ j` does not depend on `u j`. On the right there are two independent copies `u j 0` and `u j 1` of each. -/
def BoxInequality : Prop :=
  ∀ (Ω : Type) (μ : Fin 4 → Law Ω) (F : (Fin 4 → Ω) → ℝ) (φ : Fin 4 → (Fin 4 → Ω) → ℝ),
    (∀ j u, |φ j u| ≤ 1) → (∀ j, DependsOn (φ j) {j}ᶜ) →
      |(Law.pi μ).ex fun u => F u * ∏ j, φ j u| ^ 16 ≤
        (Law.pi fun j => (μ j).iid Bit).ex fun u => ∏ ω : Fin 4 → Bit, F fun j => u j (ω j)

/-- **Proposition 3.3.** The correlation of any function with a program, for `r` segments and lists of `m` flips. -/
def CorrelationBound : Prop :=
  ∀ (N : ℕ) [NeZero N] (P : Program (Position N)) (T S k : ℝ) (r m : ℕ) (f : Input N → Bit),
    let p : ℝ := 2 ^ (-(5 * k) - 1)
    P.RunsIn T S → 1 ≤ r → 1 ≤ m → (T + r) / (5 * N) ≤ k →
      |(unif (Input N)).ex fun x => bitSign (f x + P.eval x)| ≤
        4 * exp (-(2 * r * p ^ 2 / (5 * k) ^ 2)) + 2 ^ (r * S) / p ^ (4 * m) * Δ m f ^ (1 / 16 : ℝ)

/-! ## The limits (Section 4) -/

/-- **The argument ends at `n log n`.** From `(log N) / 320` reads per bit on, the second term in Proposition 3.3 is at
least 1 for every function, so that the proposition says nothing. -/
def ArgumentEnds : Prop :=
  ∀ (N : ℕ) [NeZero N] (S k : ℝ) (r m : ℕ) (f : Input N → Bit),
    let p : ℝ := 2 ^ (-(5 * k) - 1)
    0 ≤ S → logb 2 N / 320 ≤ k → 1 ≤ 2 ^ (r * S) / p ^ (4 * m) * Δ m f ^ (1 / 16 : ℝ)

/-- The product can be computed exactly in constant space and time `O(n⁵)`. -/
def ConstantSpaceProgram : Prop :=
  ∀ (N : ℕ) [NeZero N] (β : FieldBasis N), ∃ P : Program (Position N), P.RunsIn (5 * N ^ 5) 2 ∧ P.eval = prodBit β

end BranchingTimeSpace
