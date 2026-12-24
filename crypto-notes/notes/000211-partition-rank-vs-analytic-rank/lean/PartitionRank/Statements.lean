import PartitionRank.Definitions

/-!
# What is proved

Throughout, `K` is any finite field, `card K` is the paper's `q`, and `T` is a `k`-linear form on finite-dimensional
spaces `V 0, …, V (k - 1)`. An `AddChar K ℂ` is an additive character of `K`, and `1` is the trivial one.
-/

namespace PartitionRank

open Function Fintype
open Finset (dens)
open MvPolynomial (eval homogeneousComponent)
open scoped BigOperators ComplexConjugate Matrix

/-- The constant `C_k` of the main theorem. It depends on neither the field nor the dimensions. -/
def constant (k : ℕ) : ℝ := (2 * k) ^ (2 * k)

/-! ## The theorem -/

/-- **Theorem 1.1.** Partition rank is linear in analytic rank, over every finite field. -/
def Main : Prop :=
  ∀ k ≥ 2, ∀ (K : Type) [Field K] [Fintype K]
    (V : Fin k → Type) [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] [∀ i, Fintype (V i)]
    (T : MultilinearMap K V K),
    prank T ≤ constant k * arank T

/-- **Theorem 1.1, second sentence.** The constant is `k 2^(k+1)` once the field has `4^(k²)` elements. -/
def MainLargeField : Prop :=
  ∀ k ≥ 2, ∀ (K : Type) [Field K] [Fintype K]
    (V : Fin k → Type) [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] [∀ i, Fintype (V i)]
    (T : MultilinearMap K V K),
    4 ^ (k ^ 2) ≤ card K → prank T ≤ (k * 2 ^ (k + 1) : ℝ) * arank T

/-- **Theorem 1.1 with neither rank in it.** A form with bias `q^(-r)` or more is a sum of at most `C_k r` products. -/
def BiasedFormsAreShortSums : Prop :=
  ∀ k ≥ 2, ∀ (K : Type) [Field K] [Fintype K]
    (V : Fin k → Type) [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] [∀ i, Fintype (V i)]
    (T : MultilinearMap K V K), ∀ χ : AddChar K ℂ, χ ≠ 1 → ∀ r : ℝ,
    (card K : ℝ) ^ (-r) ≤ ‖𝔼 x, χ (T x)‖ →
    ∃ m : ℕ, m ≤ constant k * r ∧ IsSumOfProducts T m

/-- **Proposition 7.3.** A constant `2^(A k)` suffices, with the same `A` for every `k` and every finite field. -/
def ExponentialConstantSuffices : Prop :=
  ∃ A : ℕ, ∀ k ≥ 2, ∀ (K : Type) [Field K] [Fintype K]
    (V : Fin k → Type) [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] [∀ i, Fintype (V i)]
    (T : MultilinearMap K V K),
    prank T ≤ (2 ^ (A * k) : ℝ) * arank T

/-- **The converse,** due to Kazhdan and Ziegler and to Lovett: a short sum of products is always biased. -/
def AnalyticRankLePartitionRank : Prop :=
  ∀ k ≥ 2, ∀ (K : Type) [Field K] [Fintype K]
    (V : Fin k → Type) [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] [∀ i, Fintype (V i)]
    (T : MultilinearMap K V K),
    arank T ≤ prank T

/-! ## The two ranks are the usual ones -/

/-- Every multilinear form is a sum of products, so its partition rank is a true minimum. -/
def PartitionRankIsAttained : Prop :=
  ∀ k ≥ 2, ∀ (K : Type) [Field K] [Fintype K]
    (V : Fin k → Type) [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] [∀ i, Fintype (V i)]
    (T : MultilinearMap K V K),
    IsLeast {m | IsSumOfProducts T m} (prank T)

open scoped Classical in
/-- **Equation (1.1).** The bias is `q^(-arank T)`. It is the mean of `χ(T)` for any nontrivial character `χ`. It is
also the probability that `T` vanishes identically in any one argument when the others are chosen at random. -/
def BiasFormulas : Prop :=
  ∀ k ≥ 2, ∀ (K : Type) [Field K] [Fintype K]
    (V : Fin k → Type) [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] [∀ i, Fintype (V i)]
    (T : MultilinearMap K V K),
    bias T = (card K : ℝ) ^ (-arank T) ∧
    (∀ χ : AddChar K ℂ, χ ≠ 1 → bias T = 𝔼 x, χ (T x)) ∧
    ∀ i, bias T = dens {x | ∀ v, T (update x i v) = 0}

/-- For a bilinear form, both ranks are the rank of its matrix. -/
def BilinearRanks : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (n : Fin 2 → ℕ) (M : Matrix (Fin (n 0)) (Fin (n 1)) K)
    (T : MultilinearMap K (fun i => Fin (n i) → K) K), (∀ x, T x = x 0 ⬝ᵥ M *ᵥ x 1) →
    prank T = M.rank ∧ arank T = M.rank

/-! ## Consequences -/

/-- **Corollary 8.1.** Partition rank is additive under direct sums, up to the factor `C_k`. -/
def DirectSums : Prop :=
  ∀ k ≥ 2, ∀ (K : Type) [Field K] [Fintype K] (m : ℕ)
    (V : Fin m → Fin k → Type) [∀ j i, AddCommGroup (V j i)] [∀ j i, Module K (V j i)] [∀ j i, Fintype (V j i)]
    (T : ∀ j, MultilinearMap K (V j) K),
    (∑ j, (prank (T j) : ℝ)) / constant k ≤ prank (directSum T)

/-- **The Gowers norm is the usual one.** Its `2^k`-th power is a mean over the cubes `x + ω · y`, of the product of the
values at the vertices, conjugated at the odd ones. For a phase it is given by the formula of Section 8.2, where
`fwdDiff y` is `Δ_y`. -/
def GowersFormulas : Prop :=
  ∀ k ≥ 1, ∀ (G : Type) [AddCommGroup G] [Fintype G],
    (∀ f : G → ℂ, (gowersNorm k f ^ 2 ^ k : ℝ) =
      𝔼 x, 𝔼 y : Fin k → G, ∏ ω : Fin k → Fin 2, conj^[∑ i, ω i] (f (x + ∑ i, (ω i : ℕ) • y i))) ∧
    ∀ (K : Type) [Field K] [Fintype K] (χ : AddChar K ℂ) (P : G → K),
      (gowersNorm k (fun x => χ (P x)) ^ 2 ^ k : ℝ) = 𝔼 x, 𝔼 y : Fin k → G, χ ((List.ofFn y).foldr fwdDiff P x)

/-- **Corollary 8.2,** an inverse theorem with polynomial bounds for the `U^k` norm of a phase of degree `k`, in
characteristic greater than `k`. The top-degree part of `P` is a short sum of products, and `P` correlates with a
polynomial of lower degree. -/
def InverseTheoremForPhases : Prop :=
  ∀ k ≥ 2, ∀ (K : Type) [Field K] [Fintype K], k < ringChar K → ∀ χ : AddChar K ℂ, χ ≠ 1 →
    ∀ (n : ℕ) (P : MvPolynomial (Fin n) K), P.totalDegree ≤ k →
    let δ := gowersNorm k (fun x => χ (eval x P)) ^ 2 ^ k
    0 < δ ∧
    (∃ m : ℕ, m ≤ constant k * Real.logb (card K) (1 / δ) ∧ IsSumOfLowerProducts k (homogeneousComponent k P) m) ∧
    ∃ P' : MvPolynomial (Fin n) K, P'.totalDegree < k ∧
      δ ^ constant k ≤ ‖𝔼 x, χ (eval x P - eval x P')‖

/-- **Biased polynomials** (the remark after Corollary 8.2). In characteristic greater than `k`, let `P` have degree at
most `k` and `|E χ(P)| ≥ q^(-r)`. Then its part of degree `k` is a sum of at most `2^k C_k r` products of polynomials of
lower degree. -/
def BiasedPolynomials : Prop :=
  ∀ k ≥ 2, ∀ (K : Type) [Field K] [Fintype K], k < ringChar K → ∀ χ : AddChar K ℂ, χ ≠ 1 →
    ∀ (n : ℕ) (P : MvPolynomial (Fin n) K), P.totalDegree ≤ k → ∀ r : ℝ,
    (card K : ℝ) ^ (-r) ≤ ‖𝔼 x, χ (eval x P)‖ →
    ∃ m : ℕ, m ≤ 2 ^ k * constant k * r ∧ IsSumOfLowerProducts k (homogeneousComponent k P) m

/-! ## Examples from Section 2 -/

/-- **Peeling a matrix** (Section 2.1). Let the entries of a matrix `L y` be linear in `y`, and let its rank never
exceed `r`. Then, in suitable bases, `2r` rows and `2r` columns cover all its nonzero entries: the other rows span `Z`,
the other columns span `X`, and the corner `Z × X` is zero. So the trilinear form `zᵀ L(y) x` is a sum of at most `4r`
products. Here the field need not be finite. -/
def PeelingAMatrix : Prop :=
  ∀ (K : Type) [Field K] (n : Fin 3 → ℕ) (r : ℕ) (L : (Fin (n 1) → K) →ₗ[K] Matrix (Fin (n 0)) (Fin (n 2)) K),
    (∀ y, (L y).rank ≤ r) →
    (∃ (Z : Submodule K (Fin (n 0) → K)) (X : Submodule K (Fin (n 2) → K)),
      n 0 ≤ Module.finrank K Z + 2 * r ∧ n 2 ≤ Module.finrank K X + 2 * r ∧
      ∀ z ∈ Z, ∀ y, ∀ x ∈ X, z ⬝ᵥ L y *ᵥ x = 0) ∧
    ∃ m ≤ 4 * r, IsSumOfProducts (fun x : ∀ i, Fin (n i) → K => x 0 ⬝ᵥ L (x 1) *ᵥ x 2) m

/-- **The constant must be at least exponential in `k`** (Section 2.6). The product of `k` bits has partition rank `1`,
bias `1 - 2^(1-k)` and analytic rank at most `2^(2-k)`. So no constant below `2^(k-2)` works modulo `2`. -/
def ConstantIsExponential : Prop :=
  ∀ k ≥ 2, ∃ T : MultilinearMap (ZMod 2) (fun _ : Fin k => ZMod 2) (ZMod 2), (∀ x, T x = ∏ i, x i) ∧
    prank T = 1 ∧ bias T = 1 - 2 / 2 ^ k ∧ arank T ≤ 4 / 2 ^ k ∧
    ∀ C : ℝ, prank T ≤ C * arank T → 2 ^ k / 4 ≤ C

/-- **The same ratio at every rank** (Section 2.6). The sum of `m` such products, on disjoint sets of variables, has
partition rank `m` and analytic rank at most `2^(2-k) m`. -/
def ExponentialAtEveryRank : Prop :=
  ∀ k ≥ 2, ∀ m : ℕ, ∃ T : MultilinearMap (ZMod 2) (fun _ : Fin k => Fin m → ZMod 2) (ZMod 2),
    (∀ x, T x = ∑ j, ∏ i, x i j) ∧ prank T = m ∧ arank T ≤ m * (4 / 2 ^ k)

end PartitionRank
