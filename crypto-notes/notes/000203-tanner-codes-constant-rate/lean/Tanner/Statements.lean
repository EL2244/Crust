import Tanner.Definitions

/-!
# Statements

The results of the paper, in its order. `Main.lean` lists the proofs. Throughout, `card F` is the paper's `q`.
-/

noncomputable section

namespace Tanner
open Fintype Hypergraph
open scoped MatrixGroups

/-! ## Introduction -/

/-- **Theorem 1.1.** Let `q = h²` and `K = F (z)`. On the projective line over `K`, the twisted code with local rate `ρ`
has rate at least `(ρ - 2 / h)²` and relative distance at least `(1 - ρ) (1 - ρ - 2 / h)`. -/
def CodeOnProjectiveLine : Prop :=
  ∀ (F K : Type) [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K] (h : ℕ) (z : K),
    card F = h ^ 2 → z ≠ 0 → Algebra.adjoin F {z} = ⊤ →
    ∀ (ρ : ℝ) (k : ℕ), 2 / h < ρ → ρ ≤ 1 → ρ * card F = k →
      (ρ - 2 / h) ^ 2 ≤ (projectiveLineCode F z h k).rate ∧
      RelDistanceAtLeast (projectiveLineCode F z h k) ((1 - ρ) * (1 - ρ - 2 / h))

/-- **The graphs of the abstract** (the footnote to Theorem 1.1). The elements of `SL₂ (K)` are the edges of a
`q`-regular expander without parallel edges, on which the code has the same bounds. -/
def CodeOnRegularGraph : Prop :=
  ∀ (F K : Type) [Field F] [Fintype F] [Field K] [Fintype K] [DecidableEq K] [Algebra F K] (h : ℕ) (z : K),
    card F = h ^ 2 → z ≠ 0 → Algebra.adjoin F {z} = ⊤ →
    let H := SL₂.graph F z h
    H.IsRegular ∧ (fun g i => H.vertex i g).Injective ∧ H.Connected ∧ H.Expands (2 * h) ∧
    ∀ (ρ : ℝ) (d : ℕ), 2 / h < ρ → ρ ≤ 1 → ρ * card F = d + 1 →
      (ρ - 2 / h) ^ 2 ≤ (H.code fun _ => d).rate ∧
      RelDistanceAtLeast (H.code fun _ => d) ((1 - ρ) * (1 - ρ - 2 / h))

/-- **The graphs are arbitrarily large**, for every `q`. -/
def ArbitrarilyLarge : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (n : ℕ), ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : Algebra F K) (z : K),
    z ≠ 0 ∧ Algebra.adjoin F {z} = ⊤ ∧ n ≤ card K ∧ n ≤ Nat.card SL(2, K)

/-- **Codewords can be multiplied.** On any hypergraph, the degrees of the factors add. -/
def CodewordsMultiply : Prop :=
  ∀ (F Ω : Type) [Field F] (s r : ℕ) (H : Hypergraph F s Ω) (d : Fin r → Fin s → ℕ),
    ∏ p, H.code (d p) ≤ H.code (∑ p, d p)

/-- **The parity checks are short.** Their weight is bounded in terms of `q` and `s`, whatever the length. -/
def ShortParityChecks : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (s : ℕ), ∃ w : ℕ,
    ∀ (G Ω : Type) [Group G] [MulAction Gᵐᵒᵖ Ω] [Fintype Ω] (u : Fin s → F → G) (d : Fin s → ℕ),
      IsLowDensity ((ofAction u Ω).code d) w

/-- **Products stay in the family** (after Theorem 1.1). If `r ρ ≤ 1`, products of `r` words lie in the code with local
rate `r ρ`, and have its distance. -/
def ProductsOnProjectiveLine : Prop :=
  ∀ (F K : Type) [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K] (h : ℕ) (z : K),
    card F = h ^ 2 → z ≠ 0 → Algebra.adjoin F {z} = ⊤ →
    ∀ (ρ : ℝ) (k r : ℕ), 2 / h < ρ → ρ * card F = k → 1 ≤ r → r * ρ ≤ 1 →
      projectiveLineCode F z h k ^ r ≤ projectiveLineCode F z h (r * k) ∧
      RelDistanceAtLeast (projectiveLineCode F z h k ^ r) ((1 - r * ρ) * (1 - r * ρ - 2 / h))

/-- **Good low-density codes with good products** (after Theorem 1.1). Over every large field of square order, the codes
of Theorem 1.1 with a suitable local dimension `k` have constant rate and parity checks of bounded weight, whatever the
extension `K`, and their products of up to `r` words span codes of relative distance at least `1 - ε`. By
`ArbitrarilyLarge`, the length is unbounded. -/
def GoodProducts : Prop :=
  ∀ (r : ℕ) (ε : ℝ), 0 < ε → ∃ h₀ : ℕ, ∀ h ≥ h₀, ∀ (F : Type) [Field F] [Fintype F], card F = h ^ 2 →
    ∃ (k : ℕ) (R : ℝ) (w : ℕ), 0 < R ∧
      ∀ (K : Type) [Field K] [Fintype K] [Algebra F K] (z : K), z ≠ 0 → Algebra.adjoin F {z} = ⊤ →
        let C := projectiveLineCode F z h k
        R ≤ C.rate ∧ IsLowDensity C w ∧ ∀ j ≤ r, RelDistanceAtLeast (C ^ j) (1 - ε)

/-! ## The rate (Section 3)

`G` is any group of matrices that contains the steps, and `Ω` is any finite set on which it acts from the right. -/

/-- **The size of the offsets** (Section 3.1), in general and for equal factors. -/
def OffsetBounds : Prop :=
  ∀ (s : ℕ) (i : Fin s),
    (∀ h : Fin s → ℕ, (∀ k, 1 < h k) → (offset h i : ℝ) ≤ 4 * ((∏ k, h k : ℕ) / h i - 1)) ∧
    ∀ h : ℕ, offset (fun _ => h) i = 2 * ∑ k ∈ Finset.Ico 1 s, h ^ k

/-- **Theorem 3.2.** Apart from the offsets, the twisted code has the rate of a product of Reed–Solomon codes. -/
def RateBound : Prop :=
  ∀ (F G Ω : Type) [Field F] [Fintype F] [Group G] [MulAction Gᵐᵒᵖ Ω] [Fintype Ω] [Nonempty Ω]
    (s : ℕ) (U : Fin s → F → G) (h : Fin s → ℕ), IsSquareZero U → ∏ i, h i = card F →
    ∀ l : Fin s → ℕ, (∀ i, 1 ≤ l i ∧ l i ≤ card F) →
      ∏ i, (l i / card F : ℝ) ≤ ((ofAction (twisted h U) Ω).code fun i => l i + offset h i - 1).rate

/-- **Theorem 3.2 for `q = h ^ s`**, as the introduction states it: local rate `ρ` gives rate
`(ρ - 2 / (h - 1)) ^ s`. -/
def RateBoundEqualFactors : Prop :=
  ∀ (F G Ω : Type) [Field F] [Fintype F] [Group G] [MulAction Gᵐᵒᵖ Ω] [Fintype Ω] [Nonempty Ω]
    (s : ℕ) (U : Fin s → F → G) (h : ℕ), IsSquareZero U → card F = h ^ s →
    ∀ (ρ : ℝ) (d : ℕ), 2 / (h - 1 : ℝ) < ρ → ρ ≤ 1 → ρ * card F = d + 1 →
      (ρ - 2 / (h - 1 : ℝ)) ^ s ≤ ((ofAction (twisted (fun _ => h) U) Ω).code fun _ => d).rate

/-- **Proposition 3.4.** The codewords on the cover take all possible values over a box. -/
def CodewordsOnCover : Prop :=
  ∀ (F G Ω : Type) [Field F] [Fintype F] [Group G] [MulAction Gᵐᵒᵖ Ω] [Finite Ω]
    (s : ℕ) (U : Fin s → F → G) (h : Fin s → ℕ), IsSquareZero U → ∏ i, h i = card F →
    ∀ A : Fin s → Finset F, (∀ i, (A i).Nonempty) →
      TakesAllValues ((ofAction (twisted h U) Ω).cover.code fun i => (A i).card + offset h i - 1)
        {e | ∀ i, e.2 i ∈ A i}

/-! ## The distance (Section 4)

Here there are two parts, and `q = h²`. -/

/-- **Theorem 4.1.** In a connected component of the cover, a set with a fraction `γ` of the vertices induces a subgraph
of average degree at most `γ q + 2 √q`. So it does in the graph itself, if that is connected and regular. -/
def GraphsExpand : Prop :=
  ∀ (F G Ω : Type) [Field F] [Fintype F] [Group G] [MulAction Gᵐᵒᵖ Ω] [Finite Ω]
    (U : Fin 2 → F → G) (h : ℕ), IsSquareZero U → card F = h ^ 2 →
    let H := ofAction (twisted (fun _ => h) U) Ω
    (∀ e, (H.cover.component e).Expands (2 * h)) ∧ (H.Connected → H.IsRegular → H.Expands (2 * h))

/-- **Corollary 4.2.** On a connected graph, local distance `δ = 1 - d / q` gives distance `δ (δ - 2 / √q)`. -/
def DistanceBound : Prop :=
  ∀ (F G Ω : Type) [Field F] [Fintype F] [Group G] [MulAction Gᵐᵒᵖ Ω] [Fintype Ω]
    (U : Fin 2 → F → G) (h : ℕ), IsSquareZero U → card F = h ^ 2 →
    let H := ofAction (twisted (fun _ => h) U) Ω
    H.Connected → ∀ d < card F,
      let δ : ℝ := 1 - d / card F
      RelDistanceAtLeast (H.code fun _ => d) (δ * (δ - 2 / h))

/-! ## Hypergraphs of large girth (Section 5) -/

/-- **Theorem 5.3 (a).** The code on `H (q, s, m)` has the rate of Theorem 3.2 on every set of edges. -/
def HereditaryRate : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (s m : ℕ) (θ : Fin s → F) (h : Fin s → ℕ), ∏ i, h i = card F →
    ∀ o l : Fin s → ℕ, (∀ i, offset h i ≤ o i) → (∀ i, 1 ≤ l i ∧ l i ≤ card F) →
      HasHereditaryRate (LargeGirth.code m θ h fun i => l i + o i - 1) (∏ i, (l i / card F : ℝ))

/-- **Theorem 5.3 (b).** For distinct directions, `H (q, s, m)` is `q`-regular and has no cycle through `m` or fewer
edges, and `m` is proportional to the logarithm of the number of edges. -/
def LogarithmicGirth : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (s m : ℕ) (θ : Fin s → F), 2 ≤ s → θ.Injective →
    let H := LargeGirth.hypergraph m θ
    let M := card (LargeGirth.group m θ)
    H.IsRegular ∧ (2 * m : ℕ) < H.incidenceGraph.egirth ∧ (card F - 1) ^ (m / 2) ≤ M ∧ M ≤ card F ^ (3 * m + s)

/-- **Remark 5.4.** Apart from the offsets, the rate is exact. -/
def RateUpperBound : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (s m : ℕ) (θ : Fin s → F) (h d : Fin s → ℕ), ∏ i, h i = card F →
    (∀ i, d i < card F) → (LargeGirth.code m θ h d).rate ≤ ∏ i, ((d i + 1) / card F : ℝ)

/-! ## Coset complexes (Section 6) -/

/-- **The codes of Dinur, Liu and Zhang** have constant rate when `q = h³` is large and the evaluation points are
twisted. Their length grows with the field `K = F (z)`, where `z` is the product of the three entries of the steps. -/
def RateOnCosetComplex : Prop :=
  ∀ (F K : Type) [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K] (h : ℕ) (z : K) (c : Fin 3 → K),
    card F = h ^ 3 → z ≠ 0 → Algebra.adjoin F {z} = ⊤ → c 0 * c 1 * c 2 = z →
    card K ≤ card (CosetComplex.group F c) ∧
    ∀ (ρ : ℝ) (d : ℕ), 2 / (h - 1 : ℝ) < ρ → ρ ≤ 1 → ρ * card F = d + 1 →
      (ρ - 2 / (h - 1 : ℝ)) ^ 3 ≤ ((CosetComplex.hypergraph F c h).code fun _ => d).rate

/-! ## Products of Frobenius twists (the appendices) -/

/-- **Theorem A.1.** Over every large field of characteristic two there are low-density codes of length `q ^ (8 ν)` and
rate at least `q⁻¹²` in which a product of `r` words keeps its distance, even if each factor is raised to its own power
of `2`. -/
def ProductsOfTwists : Prop :=
  ∀ (r : ℕ) (ε : ℝ), 0 < ε → ∃ e₀ : ℕ, ∀ e ≥ e₀, ∀ (F : Type) [Field F] [Fintype F], card F = 2 ^ e →
    ∃ w : ℕ, ∀ ν ≥ 2, ∃ (Ω : Type) (_ : Fintype Ω) (A : LinearCode F Ω),
      card Ω = card F ^ (8 * ν) ∧ 1 / (card F : ℝ) ^ 12 ≤ A.rate ∧ IsLowDensity A w ∧
      ∀ n : Fin r → ℕ, RelDistanceAtLeast (∏ p, frobeniusTwist A (n p)) (1 - ε)

end Tanner
