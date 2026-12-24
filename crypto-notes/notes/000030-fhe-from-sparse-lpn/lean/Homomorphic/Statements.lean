import Homomorphic.Definitions

/-! # The statements -/

noncomputable section
namespace Homomorphic
open Complexity Cryptography Filter Real

/-- The exponent `b` of equation (3.1): with `n ^ b` samples, paths reduce the weight to about `n ^ μ`. -/
def sampleExponent (k : ℕ) (μ : ℚ) : ℝ := 1 + (k / 2 - 1) * (1 - μ)

/-- A ciphertext has `Õ(n ^ μ)` bits, the secret key `Õ(n)` bits, and the public key for a depth `d ≥ 1` has `Õ(d n ^ β)` bits. -/
def LeveledScheme.HasSizes (E : LeveledScheme) (μ β : ℝ) : Prop :=
  ∃ c : ℕ, ∀ᶠ n : ℕ in atTop,
    E.cipherLength n ≤ (n : ℝ) ^ μ * logb 2 n ^ c ∧
    E.secretLength n ≤ n * logb 2 n ^ c ∧
    ∀ d : ℕ, 1 ≤ d → E.publicLength n d ≤ d * (n : ℝ) ^ β * logb 2 n ^ c

/-- **Theorem 3.1.** If `k`-sparse LPN with `2⌊n ^ b⌋` samples and the noise rate `n ^ (-μ) / log¹⁶ n` is hard, then there is a
leveled fully homomorphic public-key encryption scheme. -/
def MainTheorem : Prop :=
  ∀ (k : ℕ) (μ : ℚ), 3 ≤ k → 0 < μ → μ < 1 →
    let b := sampleExponent k μ
    SparseLPN k (fun n => 2 * ⌊(n : ℝ) ^ b⌋₊) (fun n => (n : ℝ) ^ (-μ : ℝ) / logb 2 n ^ 16) →
      ∃ E : LeveledScheme, Polynomially E.CorrectAndSecure ∧ E.HasSizes μ (2 * b)

/-- **The reduction behind Theorem 3.1,** which assumes nothing. The scheme is correct, and its security at the parameter `n`
follows, with a polynomial loss, from hardness in the dimensions between `n` and `n³`. This relates the sizes of the scheme to the
dimension of the problem, which the theorem alone does not, since a security parameter can be rescaled. -/
def Reduction : Prop :=
  ∀ (k : ℕ) (μ : ℚ), 3 ≤ k → 0 < μ → μ < 1 →
    let b := sampleExponent k μ
    let Hard (N : ℕ) := HardToRecover k N (2 * ⌊(N : ℝ) ^ b⌋₊) ((N : ℝ) ^ (-μ : ℝ) / logb 2 N ^ 16)
    ∃ E : LeveledScheme, E.HasSizes μ (2 * b) ∧ Polynomially E.Correct ∧ ∀ σ < 1, ∃ c : ℕ, ∀ a : ℕ, ∀ᶠ n : ℕ in atTop,
      (∀ r : ℕ, n ≤ 2 ^ r → 2 ^ r ≤ n ^ 3 → Hard (2 ^ r) (n ^ ((a + 1) * c)) σ) → E.Secure n (n ^ a) (1 / n ^ a)

/-- **The running example:** three variables in a sample, `2 n ^ 1.4` samples and the noise rate `n ^ (-0.2) / log¹⁶ n`. -/
def RunningExample : Prop :=
  SparseLPN 3 (fun n => 2 * ⌊(n : ℝ) ^ (1.4 : ℝ)⌋₊) (fun n => (n : ℝ) ^ (-0.2 : ℝ) / logb 2 n ^ 16) →
    ∃ E : LeveledScheme, Polynomially E.CorrectAndSecure ∧ E.HasSizes 0.2 2.8

/-- **Theorem 10.1.** With a slightly larger noise exponent `ν`, subexponential hardness gives subexponential security and a
subexponentially small error. -/
def SubexponentialTheorem : Prop :=
  ∀ (k : ℕ) (μ ν : ℚ), 3 ≤ k → 0 < μ → μ < ν → ν < 1 →
    SubexponentialSparseLPN k (fun n => 2 * ⌊(n : ℝ) ^ sampleExponent k μ⌋₊) (fun n => (n : ℝ) ^ (-ν : ℝ)) →
      ∃ E : LeveledScheme, Subexponentially E.CorrectAndSecure

/-- **Anyone can make a vector sparser** (Lemma 6.2 and Corollary 6.4). Given rows and a vector `v`, an algorithm selects rows
to add to `v`. For all but a fraction `t / 2 ^ ℓ` of the choices of `⌊n ^ b⌋` rows of weight `k`, it brings *every* `v` below the
weight `ℓ = Õ(n ^ μ)`, and the number of selected rows is at most `t = 2 log n + 1` times the weight of `v`. -/
def WeightReduction : Prop :=
  ∀ (k : ℕ) (μ : ℚ), 3 ≤ k → 0 < μ → μ < 1 →
    let m (n : ℕ) := ⌊(n : ℝ) ^ sampleExponent k μ⌋₊
    ∃ select : ∀ n, (Fin (m n) → Str n) × Str n → Finset (Fin (m n)), Efficient select ∧ ∀ᶠ n : ℕ in powersOfTwo,
      let ℓ := ⌈2 ^ 21 * (n : ℝ) ^ (μ : ℝ) * logb 2 n ^ 7⌉₊
      let t := 2 * logb 2 n + 1
      1 - t / 2 ^ ℓ ≤ ((fixedWeight n k).iid (Fin (m n))).pr fun rows => ∀ v : Str n,
        hammingNorm (v + ∑ i ∈ select n (rows, v), rows i) < ℓ ∧ (select n (rows, v)).card ≤ t * hammingNorm v

/-- **Remark 5.2.** The hardness of the decision problem implies the assumption of Theorem 3.1, at the same parameters. -/
def DecisionSuffices : Prop :=
  ∀ (k : ℕ) (q : ℕ → ℕ) (η : ℕ → ℝ), 3 ≤ k →
    (∀ C, ∀ᶠ n in powersOfTwo, C * n ≤ q n) → (∃ c : ℕ, ∀ᶠ n in powersOfTwo, q n ≤ n ^ c) → (∀ᶠ n in powersOfTwo, η n ≤ 1 / 16) →
      DecisionSparseLPN k q η → SparseLPN k q η

end Homomorphic
