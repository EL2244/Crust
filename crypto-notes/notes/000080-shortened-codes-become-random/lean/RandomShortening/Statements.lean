import Shared.LinearAlgebra.Definitions.Growth
import Shared.Probability.Fourier.Characters
import RandomShortening.Definitions

/-!
# Shorten any balanced code and it becomes random

These are the results of the paper. `logb 2` is the binary logarithm, and `Large n` says that `logb 2 n ≥ 2.5 · 10⁷`.
Where no bound is given, `∀ᶠ n in atTop` reads "for all large `n`".
-/

namespace RandomShortening

open Complexity Cryptography Filter Finset Matrix Real Shared Topology

/-! ## The theorem -/

/-- **Theorem 1.1.** Take any balanced binary code of quasi-polynomial dimension `k₀` or more, fix `n` positions with
linearly independent rows, and forbid at most `1/64` of all positions. Shorten at `k₀ - k` random positions. On the fixed
positions, what is left is statistically close to a random code. -/
def BalancedCodesBecomeRandom : Prop :=
  ∀ n, Large n → ∀ k ≤ n, ∀ k₀ : ℕ, (2 : ℝ) ^ (120 * logb 2 n) ^ 16 ≤ k₀ →
    ∀ (ι : Type) [Fintype ι] [Nonempty ι] (A : Matrix ι (Fin k₀) F2), Balanced A →
    ∀ J : Fin n → ι, LinearIndependent F2 (fun j => A (J j)) →
    ∀ forbidden : Finset ι, 64 * #forbidden ≤ Fintype.card ι →
      statDist (randomMinor (code A) J forbidden (k₀ - k)) (randomCode F2 n k) ≤ 3 / (n : ℝ) ^ 2 + 1 / 2 ^ k

/-- The proof gives a little more (Section 4.1): it is enough that `log k₀ ≥ ℓ¹⁴`, where `ℓ = 400 ⌈log n⌉`. -/
def SmallerDimensionSuffices : Prop :=
  ∀ n, Large n → ∀ k ≤ n, ∀ k₀ : ℕ, (400 * ⌈logb 2 n⌉₊ : ℝ) ^ 14 ≤ logb 2 k₀ →
    ∀ (ι : Type) [Fintype ι] [Nonempty ι] (A : Matrix ι (Fin k₀) F2), Balanced A →
    ∀ J : Fin n → ι, LinearIndependent F2 (fun j => A (J j)) →
    ∀ forbidden : Finset ι, 64 * #forbidden ≤ Fintype.card ι →
      statDist (randomMinor (code A) J forbidden (k₀ - k)) (randomCode F2 n k) ≤ 3 / (n : ℝ) ^ 2 + 1 / 2 ^ k

/-- The term `2⁻ᵏ` only pays for pools that fail to lower the dimension all the way. If we draw positions until exactly
dimension `k` is left, then the minor is close to a random code, however small `k` is. -/
def DownToAnyDimension : Prop :=
  ∀ n, Large n → ∀ k ≤ n, ∀ k₀ : ℕ, (2 : ℝ) ^ (120 * logb 2 n) ^ 16 ≤ k₀ →
    ∀ (ι : Type) [Fintype ι] [Nonempty ι] (A : Matrix ι (Fin k₀) F2), Balanced A →
    ∀ J : Fin n → ι, LinearIndependent F2 (fun j => A (J j)) →
    ∀ forbidden : Finset ι, 64 * #forbidden ≤ Fintype.card ι →
      let shortened := shortenBy (code A) forbidden (k₀ - k)
      (∀ C ∈ shortened.support, C.dim = k) ∧
      statDist (shortened.map (·.restrict J)) (randomCode F2 n k) ≤ 1 / (n : ℝ) ^ 2

/-! ## Larger fields -/

/-- **Theorem 4.1.** The theorem over a field of any size `q ≤ 2ⁿ`, for a distribution of rows. Every nontrivial character
has mean at most `2⁻ᵍ` under `P`, and the pool is drawn from `P₀ ≤ P / (1 - 1/64)`. -/
def AnyField : Prop :=
  ∀ n, Large n → ∀ (F : Type) [Field F] [Finite F] (q : ℕ), Nat.card F = q → q ≤ 2 ^ n →
    ∀ (k₀ : ℕ) (g : ℝ), (120 * logb 2 n) ^ 9 ≤ logb 2 k₀ → (logb 2 k₀ + logb 2 q) * (120 * logb 2 n) ^ 7 ≤ g →
    ∀ P P₀ : Law (Fin k₀ → F), (∀ χ : AddChar (Fin k₀ → F) ℂ, χ ≠ 1 → ‖P.charFun χ‖ ≤ 2 ^ (-g)) →
      (∀ v, P₀.mass v ≤ P.mass v / (1 - 1 / 64)) →
    ∀ k ≤ n, ∀ n' ≤ n, ∀ J : Fin n' → Fin k₀ → F, LinearIndependent F J →
      statDist ((P₀.iid (Fin (k₀ - k))).map (minorOfRows J)) (randomCode F n' k) ≤
        2 / (n : ℝ) ^ 2 + 2 / (q : ℝ) ^ (k + 1)

/-- Theorem 4.1 for a code, as the introduction puts it: every nonzero codeword vanishes on a fraction `1/q` of the
positions, to within `(k₀ q) ^ (-polylog n)`. -/
def CodesOverAnyField : Prop :=
  ∀ n, Large n → ∀ (F : Type) [Field F] [Finite F] (q : ℕ), Nat.card F = q → q ≤ 2 ^ n →
    ∀ k₀ : ℕ, (120 * logb 2 n) ^ 9 ≤ logb 2 k₀ →
    ∀ (ι : Type) [Fintype ι] [Nonempty ι] (A : Matrix ι (Fin k₀) F),
      (∀ x ≠ 0, |(unif ι).pr (fun i => (A *ᵥ x) i = 0) - 1 / q| ≤ (k₀ * q : ℝ) ^ (-(120 * logb 2 n) ^ 7)) →
    ∀ k ≤ n, ∀ n' ≤ n, ∀ J : Fin n' → ι, LinearIndependent F (fun j => A (J j)) →
    ∀ forbidden : Finset ι, 64 * #forbidden ≤ Fintype.card ι →
      statDist (randomMinor (code A) J forbidden (k₀ - k)) (randomCode F n' k) ≤
        2 / (n : ℝ) ^ 2 + 2 / (q : ℝ) ^ (k + 1)

/-- **Corollary 4.2.** The kept vectors may themselves be drawn from `P₀`. -/
def RandomKeptRows : Prop :=
  ∀ n, Large n → ∀ (F : Type) [Field F] [Finite F] (q : ℕ), Nat.card F = q → q ≤ 2 ^ n →
    ∀ (k₀ : ℕ) (g : ℝ), (120 * logb 2 n) ^ 9 ≤ logb 2 k₀ → (logb 2 k₀ + logb 2 q) * (120 * logb 2 n) ^ 7 ≤ g →
    ∀ P P₀ : Law (Fin k₀ → F), (∀ χ : AddChar (Fin k₀ → F) ℂ, χ ≠ 1 → ‖P.charFun χ‖ ≤ 2 ^ (-g)) →
      (∀ v, P₀.mass v ≤ P.mass v / (1 - 1 / 64)) →
    ∀ k ≤ n, ∀ n' ≤ n,
      statDist ((P₀.iid (Fin n')).bind fun J => (P₀.iid (Fin (k₀ - k))).map (minorOfRows J)) (randomCode F n' k) ≤
        2 / (n : ℝ) ^ 2 + 2 / (q : ℝ) ^ (k + 1)

/-! ## LPN is decoding with hints -/

/-- **Randomness without noise.** In any balanced code, the revealed rows are nearly always linearly independent. And for any
placement `e` of the errors, the reduced equations are close to those of LPN: a uniform matrix, and independent noise of the
same rate as `e`. -/
def RandomnessWithoutNoise : Prop :=
  ∀ n, Large n → ∀ k ≤ n, ∀ k₀ : ℕ, (2 : ℝ) ^ (120 * logb 2 n) ^ 16 ≤ k₀ →
    ∀ (ι : Type) [Fintype ι] [Nonempty ι] (A : Matrix ι (Fin k₀) F2), Balanced A → ∀ e : ι → F2,
      (unif (Fin (k₀ - k) → ι)).pr (fun revealed => ¬LinearIndependent F2 fun j => A (revealed j)) ≤
        2 / (n : ℝ) ^ 2 + 2 / 2 ^ k ∧
      statDist (reducedSample A e k n) ((unif _).prod (bernoulliBits (Fin n) (hammingNorm e / Fintype.card ι))) ≤
        8 / (n : ℝ) ^ 2 + 4 / 2 ^ k

/-- **Proposition 3.1(a).** A circuit for LPN gives a circuit, with uniform random bits, that decodes every balanced
code from every pattern of errors, given the hints. -/
def HintsFromLPN : Prop :=
  ∃ c : ℕ, ∀ᶠ k : ℕ in atTop, ∀ μ ∈ Set.Icc (1 / k : ℝ) (1 / 64), ∀ M ≥ 2 * k, ∀ T ≥ 1, ∀ ε > 0,
    SolvesLPN k M μ T ε →
    ∀ k₀ : ℕ, (2 : ℝ) ^ (120 * logb 2 (M * ⌈7 / ε⌉₊)) ^ 16 ≤ k₀ → ∀ (L : ℕ) [NeZero L],
      ∃ r, DecodesWithHints (unif (Str r)) k k₀ L μ ((L + k₀) ^ c * T)

/-- **Proposition 3.1(b).** A circuit that decodes with hints, with random bits from any distribution, gives a circuit
for LPN. -/
def LPNFromHints : Prop :=
  ∃ c : ℕ, ∀ᶠ k : ℕ in atTop, ∀ μ ∈ Set.Icc (1 / k : ℝ) (1 / 64), ∀ k₀ ≥ k, ∀ (L : ℕ) [NeZero L], 2 * k₀ ^ 5 ≤ L →
    ∀ (T r : ℕ) (coins : Law (Str r)), DecodesWithHints coins k k₀ L μ T → SolvesLPN k L μ (T + L ^ c) (1 / 10)

/-- LPN has circuits whose size, number of samples and inverse success probability are quasi-polynomial if and only if,
at some quasi-polynomial `k₀` and `L ≥ 2 k₀⁵`, decoding with hints has circuits of quasi-polynomial size. -/
def QuasiPolynomialEquivalence : Prop :=
  ∀ μ : ℕ → ℝ, (∀ᶠ k : ℕ in atTop, μ k ∈ Set.Icc (1 / k : ℝ) (1 / 64)) →
    ((∃ Q, QuasiPolyBounded Q ∧ ∀ᶠ k in atTop, 0 < Q k ∧ ∃ M ≤ Q k, SolvesLPN k M (μ k) (Q k) (1 / Q k)) ↔
      ∃ Q, QuasiPolyBounded Q ∧ ∀ᶠ k in atTop, ∃ (k₀ L r : ℕ) (_ : NeZero L),
        k ≤ k₀ ∧ 2 * k₀ ^ 5 ≤ L ∧ L ≤ Q k ∧ DecodesWithHints (unif (Str r)) k k₀ L (μ k) (Q k))

/-- At rates up to `polylog(k) / k`, LPN has such circuits. So both sides of the equivalence hold there. -/
def LowNoiseIsEasy : Prop :=
  ∀ (μ : ℕ → ℝ) (c : ℕ), (∀ᶠ k : ℕ in atTop, μ k ∈ Set.Icc 0 (logb 2 k ^ c / k)) →
    ∃ Q, QuasiPolyBounded Q ∧ ∀ᶠ k in atTop, 0 < Q k ∧ ∃ M ≤ Q k, SolvesLPN k M (μ k) (Q k) (1 / Q k)

/-! ## The hypotheses can be met, and cannot be dropped -/

/-- Almost all codes of length `2 k₀⁵` are balanced. -/
def MostCodesAreBalanced : Prop :=
  Tendsto (fun k₀ => (unif (Matrix (Fin (2 * k₀ ^ 5)) (Fin k₀) F2)).pr Balanced) atTop (𝓝 1)

/-- So is the dual of a primitive, narrow-sense BCH code, if its length is `k₀⁶` or more. The positions are the nonzero
elements of the field `K`, and `δ` is the designed distance. -/
def DualBCHIsBalanced : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] [Algebra F2 K] (δ k₀ : ℕ) (A : Matrix Kˣ (Fin k₀) F2),
    (code A).dim = k₀ → (∀ c, c ∈ (code A).dual ↔ ∀ j ∈ Ico 1 δ, ∑ α : Kˣ, c α • (α : K) ^ j = 0) →
    k₀ ^ 6 ≤ Fintype.card Kˣ → Balanced A

/-- Without balance, structure can last: if no row has more than two ones, the same goes for every minor. -/
def TwoOnesForever : Prop :=
  ∀ (ι : Type) (k₀ n b : ℕ) (A : Matrix ι (Fin k₀) F2), (∀ i, hammingNorm (A i) ≤ 2) →
    ∀ (J : Fin n → ι) (pool : Fin b → ι),
      ∃ B : Matrix (Fin n) (Fin k₀) F2, (∀ j, hammingNorm (B j) ≤ 2) ∧ minor (code A) J pool = code B

/-- So if `k` and `n - k` are well above `log n`, the minor of such a code is far from random, however long we shorten. -/
def TwoOnesNeverRandom : Prop :=
  ∀ (ι : Type) [Fintype ι] [Nonempty ι] (k₀ n k b : ℕ) (A : Matrix ι (Fin k₀) F2), (∀ i, hammingNorm (A i) ≤ 2) →
    ∀ (J : Fin n → ι) (forbidden : Finset ι), 1 - (2 * n + 1 : ℝ) ^ (2 * n) / 2 ^ (k * (n - k)) ≤
      statDist (randomMinor (code A) J forbidden b) (randomCode F2 n k)

/-- The positions drawn must supply all the randomness. -/
def CountingBound : Prop :=
  ∀ (ι : Type) [Fintype ι] [Nonempty ι] (C : LinearCode F2 ι) (n k b : ℕ) (J : Fin n → ι) (forbidden : Finset ι),
    1 - (Fintype.card ι : ℝ) ^ b / 2 ^ (k * (n - k)) ≤ statDist (randomMinor C J forbidden b) (randomCode F2 n k)

/-- So Theorem 1.1 is false for every starting dimension from `n` up to a constant times `n² / log n`. -/
def NearlyQuadraticIsNeeded : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ k₀ ≥ n, k₀ ≤ (n : ℝ) ^ 2 / (50 * logb 2 n) →
    ∃ (L : ℕ) (_ : NeZero L) (A : Matrix (Fin L) (Fin k₀) F2) (J : Fin n → Fin L),
      Balanced A ∧ LinearIndependent F2 (fun j => A (J j)) ∧
      1 / 2 ≤ statDist (randomMinor (code A) J ∅ (k₀ - n / 2)) (randomCode F2 n (n / 2))

/-- The nonzero words of a Reed–Solomon code of length `q` vanish on a fraction `1/q ± k₀/q` of the positions, yet its minors
are all generalized Reed–Solomon codes. -/
def ReedSolomonForever : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (k₀ : ℕ),
    (∀ c ∈ LinearCode.reedSolomon (id : F → F) k₀, c ≠ 0 →
      |(unif F).pr (c · = 0) - 1 / Fintype.card F| ≤ k₀ / Fintype.card F) ∧
    ∀ (n b : ℕ) (J : Fin n → F) (pool : Fin b → F), ∃ v : Fin n → F, (∀ j, v j = 0 ↔ J j ∈ Set.range pool) ∧
      minor (LinearCode.reedSolomon id k₀) J pool =
        code (Matrix.of fun j (r : Fin (k₀ - #(univ.image pool))) => v j * J j ^ (r : ℕ))

/-- So if `k (n - k)` is well above `n`, the minor of a Reed–Solomon code is far from random, however small `k₀/q` is. -/
def ReedSolomonNeverRandom : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (k₀ n k b : ℕ) (J : Fin n → F) (forbidden : Finset F),
    let q : ℝ := Fintype.card F
    1 - (n + 1) * q ^ n / q ^ (k * (n - k)) ≤
      statDist (randomMinor (LinearCode.reedSolomon id k₀) J forbidden b) (randomCode F n k)

/-- Theorem 4.1 needs a term of order `q⁻ᵏ⁻¹` if `k` is below the number of kept vectors, even when the pool is uniform. -/
def LastTermIsNeeded : Prop :=
  ∀ (F : Type) [Field F] [Finite F] (k₀ n k : ℕ) (J : Fin n → Fin k₀ → F), LinearIndependent F J → k < n →
    1 / (4 * (Nat.card F : ℝ) ^ (k + 1)) ≤
      statDist (((unif (Fin k₀ → F)).iid (Fin (k₀ - k))).map (minorOfRows J)) (randomCode F n k)

/-! ## The idea of the proof -/

/-- **Lemma 2.1.** If `Sᴷ` linear maps, any two of which differ by a map of large rank, send all the rows of a code of
small bias into one list, then the list is much longer than `S = 2ˢ`. -/
def CrowdedMaps : Prop :=
  ∀ (ι : Type) [Fintype ι] [Nonempty ι] (K d s : ℕ) (A : Matrix ι (Fin K) F2) (β : ℝ),
    1 ≤ K → 1 ≤ s → 0 < β → β ≤ 1 / 8 → BiasAtMost A β →
    ∀ (maps : Finset (Str K →ₗ[F2] Str d)) (list : Finset (Str d)),
      #maps = (2 ^ s) ^ K → (∀ φ ∈ maps, ∀ i, φ (A i) ∈ list) →
      (∀ φ ∈ maps, ∀ φ' ∈ maps, φ ≠ φ' → logb 2 (1 / β) ≤ Module.finrank F2 (LinearMap.range (φ - φ'))) →
      2 ^ s / (16 * β) < #list

end RandomShortening
