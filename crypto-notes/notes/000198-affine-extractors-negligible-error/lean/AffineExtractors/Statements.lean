import AffineExtractors.Definitions

/-!
# Statements

The numbers are those of the paper. Nothing is assumed.
-/

namespace AffineExtractors

open Filter Finset Module MvPolynomial Real

/-! ## Affine extractors with negligible error -/

/-- **Theorem 1.2.** For all `n ≥ 2¹⁰⁰⁰` and all `k` from `log¹⁰⁰ n` to `n`, there is an explicit affine extractor for
dimension `k` with at least `k ^ (1/40) / 2` output bits and error `2 ^ (-k ^ (1/60))`. -/
def MainTheorem : Prop :=
  ∃ (m : ℕ → ℕ → ℕ) (AExt : ∀ n k, BitString n → BitString (m n k)), Explicit AExt ∧
    ∀ n k : ℕ, 2 ^ 1000 ≤ n → logb 2 n ^ 100 ≤ k → k ≤ n →
      (k : ℝ) ^ (1 / 40 : ℝ) / 2 ≤ m n k ∧ IsAffineExtractor k (2 ^ (-(k : ℝ) ^ (1 / 60 : ℝ))) (AExt n k)

/-- **Corollary 9.9.** The output can have `⌊0.9 k⌋` bits. The exponent `1/90` is the paper's `Ω(1)`. -/
def LongOutput : Prop :=
  ∃ AExt : ∀ n k, BitString n → BitString (9 * k / 10), Explicit AExt ∧
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, logb 2 n ^ 100 ≤ k → k ≤ n →
      IsAffineExtractor k (2 ^ (-(k : ℝ) ^ (1 / 90 : ℝ))) (AExt n k)

/-- **The title.** One explicit family extracts `⌊0.9 k⌋` bits at every dimension from `log¹⁰⁰ n` up, with an error that
falls below every inverse polynomial in `n`. -/
def NegligibleError : Prop :=
  ∃ AExt : ∀ n k, BitString n → BitString (9 * k / 10), Explicit AExt ∧
    ∀ c : ℕ, ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, logb 2 n ^ 100 ≤ k → k ≤ n → IsAffineExtractor k (1 / n ^ c) (AExt n k)

/-- `χ = 6⌈log n⌉`. -/
def chi (n : ℕ) : ℕ := 6 * Nat.clog 2 n

/-- **Theorem 9.1,** from which the three statements above follow. For `n ≥ 2¹⁰⁰⁰`, a power of two `L ≥ 8χ` and
`m = 8Lχ`, there is an explicit extractor with `m` output bits for dimension `m²⁸` with error `2 ^ (-L/2)`. -/
def PolylogarithmicDimension : Prop :=
  ∃ AExt : ∀ n L, BitString n → BitString (8 * L * chi n), Explicit AExt ∧
    ∀ n L : ℕ, 2 ^ 1000 ≤ n → (∃ l, L = 2 ^ l) → 8 * chi n ≤ L → (8 * L * chi n) ^ 28 ≤ n →
      IsAffineExtractor ((8 * L * chi n) ^ 28) (2 ^ (-(L / 2 : ℝ))) (AExt n L)

/-- **Theorem 8.5.** There is an explicit directional extractor with error `2⁻ᵐ` for any `m ≤ c n (k/n) ^ 9.65` output
bits. For `k ≥ n ^ 0.9` this allows `m = c n ^ 0.035`. -/
def DirectionalExtractor : Prop :=
  ∃ (c : ℝ) (AExt : ∀ n (km : ℕ × ℕ), BitString n → BitString km.2), 0 < c ∧ Explicit AExt ∧
    ∀ n k m : ℕ, 0 < m → k ≤ n → m ≤ c * n * (k / n : ℝ) ^ (9.65 : ℝ) →
      IsDirectionalExtractor k (2 ^ (-m : ℝ)) (AExt n (k, m))

/-- **Theorem A.1.** For a multiple `m` of `χ` from `2 ^ (2 √(log n log log n))` to `n ^ (1/40)`, there is an explicit
extractor with `m` output bits for dimension `m³⁹` with error `2 ^ (-m/3)`. -/
def RecursiveExtractor : Prop :=
  ∃ AExt : ∀ n m, BitString n → BitString m, Explicit AExt ∧
    ∀ n m : ℕ, chi n ∣ m → (2 : ℝ) ^ (2 * √(logb 2 n * logb 2 (logb 2 n))) ≤ m → m ^ 40 ≤ n →
      IsAffineExtractor (m ^ 39) (2 ^ (-(m / 3 : ℝ))) (AExt n m)

/-! ## One slice is enough: three facts about `ρ` -/

/-- **Corollary 7.3: `ρ` bounds the bias.** If a Boolean function is given by a polynomial of degree at most `D`, with
coefficients in any field that contains `𝔽₂`, then the terms of degree `D` alone bound its bias. -/
def RankBoundsBias : Prop :=
  ∀ (𝕃 : Type) [Field 𝕃] [Algebra 𝔽₂ 𝕃] (N D : ℕ) (g : BitString N → 𝔽₂) (Q : MvPolynomial (Fin N) 𝕃),
    0 < D → Q.totalDegree ≤ D → (∀ x, algebraMap 𝔽₂ 𝕃 (g x) = eval (fun i => algebraMap 𝔽₂ 𝕃 (x i)) Q) →
      bias (unif (BitString N)) g ≤ 1 - 2 * ρ (homogeneousComponent D Q)

/-- **Lemma 7.4: slicing cannot raise `ρ`.** The slice is given by its parametrization, a linear form for each
variable. -/
def SlicingLowersRank : Prop :=
  ∀ (𝕃 σ τ : Type) [Field 𝕃] [CharP 𝕃 2] [Fintype σ] [Fintype τ] (Q : MvPolynomial σ 𝕃)
    (slice : σ → MvPolynomial τ 𝕃), (∀ i, (slice i).IsHomogeneous 1) → ρ (bind₁ slice Q) ≤ ρ Q

/-- **Lemma 7.5: for forms in disjoint variables, `ρ` behaves like the probability** that a product or a sum of
independent bits is 1. -/
def RankOfDisjointForms : Prop :=
  ∀ (𝕃 σ : Type) [Field 𝕃] [CharP 𝕃 2] [Fintype σ] (Q Q' : MvPolynomial σ 𝕃) (D D' : ℕ),
    0 < D → 0 < D' → Q.IsHomogeneous D → Q'.IsHomogeneous D' → Disjoint Q.vars Q'.vars →
      ρ (Q * Q') = ρ Q * ρ Q' ∧ 1 - 2 * ρ (Q + Q') = (1 - 2 * ρ Q) * (1 - 2 * ρ Q')

/-- A variable is a fair bit. With the two rules above, `ρ` of a read-once form is the probability that it is 1. -/
def RankOfVariable : Prop :=
  ∀ (𝕃 σ : Type) [Field 𝕃] [CharP 𝕃 2] [Fintype σ] (i : σ), ρ (X i : MvPolynomial σ 𝕃) = 1 / 2

/-- **Corollary 7.8.** The sum of `s` copies of `Ψ R` on consecutive blocks of bits has correlation at most `5⁻ˢ` with
every polynomial of degree less than `R`. -/
def CorrelationOfCopies : Prop :=
  ∀ n R s : ℕ, 0 < R → leaves R * s ≤ n →
    Uncorrelated (unif (BitString n)) (R - 1) ((1 / 5) ^ s) fun x =>
      ∑ j ∈ range s, Ψ R fun e => if h : leaves R * j + e < n then x ⟨_, h⟩ else 0

/-! ## A good slice in every subspace: the polynomial `P` -/

/-- `P` has degree at most `2R + 3` as a map on bits. So the next theorem covers every degree that it possibly can. -/
def DegreeOfPolynomial : Prop :=
  ∀ (n T R : ℕ) (𝕃 : BinaryField n) (i : Fin n), 0 < R → HasDegreeLE (fun x => 𝕃.bitsP T R x i) (2 * R + 3)

/-- **Theorem 8.2.** On every affine subspace of dimension at least `3n/T`, the function `f = Tr(α P)` stays balanced
whatever polynomial of lower degree is added to it, and so does each of its derivatives. -/
def BalancedOnSubspaces : Prop :=
  ∀ (n T R : ℕ) (𝕃 : BinaryField n) (α : 𝕃) (x₀ : BitString n) (U : Submodule 𝔽₂ (BitString n)),
    Admissible n T R → α ≠ 0 → 3 * n ≤ T * finrank 𝔽₂ U →
      let f := 𝕃.traceP T R α
      Uncorrelated (affineSource x₀ U) (2 * R + 2) (0.9 ^ copies n T R) f ∧
        ∀ d ≠ 0, Uncorrelated (affineSource x₀ U) (2 * R + 1) (0.8 ^ copies n T R) fun x => f x + f (x + d)

/-- **Inequality (8.3):** the number of copies for the least admissible degree. -/
def ManyCopies : Prop :=
  ∀ n T : ℕ, 3 ≤ T → n / (2 ^ 21 * (T : ℝ) ^ (9.65 : ℝ)) - 1 < copies n T (7 * T * (T + 1))

/-- **Corollary 8.3.** Any `m ≤ s/8` coordinates of `P` are close to uniform, and so is their derivative. For `m ≤ s/16`
their values at `x` and `x + d` are jointly close to uniform. -/
def ManyOutputBits : Prop :=
  ∀ (n T R m : ℕ) (𝕃 : BinaryField n) (position : Fin m ↪ Fin n) (x₀ d : BitString n)
    (U : Submodule 𝔽₂ (BitString n)), Admissible n T R → 3 * n ≤ T * finrank 𝔽₂ U → d ≠ 0 →
      let AExt (x : BitString n) : BitString m := fun i => 𝕃.bitsP T R x (position i)
      let X := affineSource x₀ U
      let s := copies n T R
      (8 * m ≤ s → Close (2 ^ (-(s / 12 : ℝ))) (X.map AExt) (unif _) ∧
        Close (2 ^ (-(s / 12 : ℝ))) (X.map fun x => AExt x + AExt (x + d)) (unif _)) ∧
      (16 * m ≤ s → Close (2 ^ (-(m + 1 : ℝ))) (X.map fun x => (AExt x, AExt (x + d))) (unif _))

/-- **The polynomial alone works down to dimension `n ^ 0.9`** (Section 3.2). For prime `n`, any `m ≤ c n ^ 0.035`
coordinates of `P` are an affine extractor with error `2⁻ᵐ`. -/
def PolynomialAlone : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (n k m : ℕ) (𝕃 : BinaryField n) (position : Fin m ↪ Fin n),
    n.Prime → (n : ℝ) ^ (0.9 : ℝ) ≤ k → k ≤ n → m ≤ c * (n : ℝ) ^ (0.035 : ℝ) →
      let T : ℕ := 6 * n / k + 1
      IsAffineExtractor k (2 ^ (-m : ℝ)) fun x i => 𝕃.bitsP T (7 * T * (T + 1)) x (position i)

end AffineExtractors
