import AaronsonAmbainis.Definitions.ProductSpaces

/-!
# The results of Part II

Sections 4 to 7 of the paper, on any finite product space and with the paper's constants.
-/

noncomputable section
namespace AaronsonAmbainis
open Shared.Quantum
open scoped Real

/-! ## Section 4: fractional certificates -/

/-- **Lemma 4.2.** A function of degree `d` with values in `[0, 1]` has a fractional certificate of size `π² d² / 2`. -/
def CertificateFromDegree : Prop :=
  ∀ (Ω : ProductSpace) (f : Ω → ℝ) (d : ℕ), DegreeAtMost d f → (∀ x, f x ∈ Set.Icc 0 1) →
    ∃ W, IsCertificate f W (π ^ 2 * d ^ 2 / 2)

/-! ## Section 5: the determinant lemma -/

/-- The point `s` with the bits in `S` flipped. -/
def flipBits {ι : Type} [DecidableEq ι] (S : Finset ι) (s : ι → Bool) : ι → Bool := fun j => if j ∈ S then !s j else s j

/-- **Lemma 5.1.** A flip in direction `j` costs `a j`. Each point `s` of `A` has a set `Q s` of shortcuts. Suppose that, at a
cost below `κ s`, flips inside `Q s` cannot take `s` out of `A`, and flips outside `Q s` cannot bring its antipode `sᶜ`, which
differs from it in every bit, into `A`. Then the `κ s` add up to at most the total cost of the edges that leave `A`. -/
def DeterminantLemma : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (A : Finset (ι → Bool)) (a : ι → ℝ)
    (Q : (ι → Bool) → Finset ι) (κ : (ι → Bool) → ℝ),
    (∀ j, 0 ≤ a j) →
    (∀ s ∈ A, ∀ S, ∑ j ∈ S, a j < κ s → S ⊆ Q s → flipBits S s ∈ A) →
    (∀ s ∈ A, ∀ S, ∑ j ∈ S, a j < κ s → Disjoint S (Q s) → flipBits S sᶜ ∉ A) →
    ∑ s ∈ A, κ s ≤ ∑ j, a j * (A.filter fun s => flipBits {j} s ∉ A).card

/-! ## Section 6: small expected weights make a function nearly constant -/

/-- **Theorem 6.1(a).** The variance is bounded by the changes that single coordinates cause, each counted in proportion
to its expected weight. -/
def VarianceInequality : Prop :=
  ∀ (Ω : ProductSpace) (f : Ω → ℝ) (W : Ω → Ω.Coord → ℝ) (L : ℝ), 0 < L → IsCertificate f W L →
    Ω.law.variance f ^ (3 / 2 : ℝ) ≤ 108 * L * ∑ i, expectedWeight W i * meanChange f i

/-- **Theorem 6.1(a), its conclusion.** If all expected weights are small, so is the variance. -/
def SmallVariance : Prop :=
  ∀ (Ω : ProductSpace) (f : Ω → ℝ) (W : Ω → Ω.Coord → ℝ) (L ξ : ℝ), 0 < L → IsCertificate f W L →
    0 < ξ → (∀ i, expectedWeight W i ≤ ξ) →
    Ω.law.variance f ^ (3 / 2 : ℝ) ≤ 108 * L ^ 2 * ξ

/-- **Remark 6.3:** Theorem 1.2 on every product space, with a coordinate drawn again in place of a flipped bit.
The two bounds lose the factors `1 / 4` and `1 / 2`. -/
def InfluentialCoordinate : Prop :=
  ∀ (Ω : ProductSpace) (f : Ω → ℝ) (d : ℕ) (V : ℝ),
    1 ≤ d → DegreeAtMost d f → (∀ x, f x ∈ Set.Icc 0 1) → Ω.law.variance f = V → 0 < V →
    ∃ i, V ^ 3 / (2 ^ 23 * d ^ 8) ≤ meanSquareChange f i ∧ V ^ (3 / 2 : ℝ) / (2700 * d ^ 4) ≤ meanChange f i

/-- **Theorem 6.1(b)**, which is **Proposition 7.3 for `b = 1`**: exponential tails around a median. -/
def ThinTails : Prop :=
  ∀ (Ω : ProductSpace) (f : Ω → ℝ) (W : Ω → Ω.Coord → ℝ) (L ε m : ℝ) (k : ℕ), 0 < L → IsCertificate f W L →
    0 < ε → 1 ≤ k → (∀ i, expectedWeight W i ≤ ε ^ 3 / (2 ^ 10 * k ^ 2 * L ^ 2)) → IsMedian f m →
    Ω.law.pr (fun x => ε < |f x - m|) ≤ 2 / 2 ^ k

/-- **Proposition 7.3 for `b = 2`**: the same for weights that bound only the square of a change. -/
def ThinTailsFromSquares : Prop :=
  ∀ (Ω : ProductSpace) (f : Ω → ℝ) (W : Ω → Ω.Coord → ℝ) (L ε m : ℝ) (k : ℕ), 0 < L → AreWeights W L →
    (∀ x z, (f z - f x) ^ 2 ≤ changedWeight (W x) x z) →
    0 < ε → 1 ≤ k → (∀ i, expectedWeight W i ≤ ε ^ 6 / (2 ^ 13 * k ^ 2 * L ^ 2)) → IsMedian f m →
    Ω.law.pr (fun x => ε < |f x - m|) ≤ 2 / 2 ^ k

/-! ## Section 7: classical simulation -/

/-- Some decision tree with at most `D` queries on average approximates `f` with mean squared error at most `ε`. -/
def ApproximableInMeanSquare {Ω : ProductSpace} (f : Ω → ℝ) (ε D : ℝ) : Prop :=
  ∃ g : QueryTree Ω ℝ, Ω.law.ex (fun x => g.queries x) ≤ D ∧ Ω.law.ex (fun x => (f x - g.eval x) ^ 2) ≤ ε

/-- Some decision tree of depth at most `D`, with values in `[0, 1]`, is within `ε` of `f` except with probability `δ`. -/
def ApproximableOnMostInputs {Ω : ProductSpace} (f : Ω → ℝ) (ε δ D : ℝ) : Prop :=
  ∃ g : QueryTree Ω ℝ, g.DepthAtMost D ∧ (∀ x, g.eval x ∈ Set.Icc 0 1) ∧ Ω.law.pr (fun x => ε < |f x - g.eval x|) ≤ δ

/-- **Theorem 7.1(a) and (b):** bounded polynomials, with the exponent 6. -/
def PolynomialSimulation : Prop :=
  ∀ (Ω : ProductSpace) (f : Ω → ℝ) (d : ℕ) (ε : ℝ),
    1 ≤ d → DegreeAtMost d f → (∀ x, f x ∈ Set.Icc 0 1) → 0 < ε → ε ≤ 1 →
    ApproximableInMeanSquare f ε (2 ^ 14 * d ^ 6 / ε ^ (3 / 2 : ℝ)) ∧
    ∀ k : ℕ, 1 ≤ k → ApproximableOnMostInputs f ε (3 / 2 ^ k) (2 ^ 18 * d ^ 6 * k ^ 3 / ε ^ 3)

/-- **Theorem 7.1(c):** acceptance probabilities, with the exponent 5. -/
def QuantumSimulation : Prop :=
  ∀ (Ω : ProductSpace) (O : QuantumAccess Ω) (A : QueryAlgorithm O.Query Bool) (T : ℕ) (ε : ℝ),
    1 ≤ T → A.queries ≤ T → 0 < ε → ε ≤ 1 →
    ApproximableInMeanSquare (fun x => A.acceptance (O.oracle x)) ε (2 ^ 17 * T ^ 5 / ε ^ (3 / 2 : ℝ)) ∧
    ∀ k : ℕ, 1 ≤ k →
      ApproximableOnMostInputs (fun x => A.acceptance (O.oracle x)) ε (3 / 2 ^ k) (2 ^ 26 * T ^ 5 * k ^ 3 / ε ^ 3)

/-- **Corollary 7.2:** Theorem 1.1 on every product space, with an explicit constant. -/
def SimulationOnProductSpaces : Prop :=
  ∀ (Ω : ProductSpace) (O : QuantumAccess Ω) (A : QueryAlgorithm O.Query Bool) (T : ℕ) (ε δ : ℝ),
    1 ≤ T → A.queries ≤ T → 0 < ε → ε ≤ 1 → 0 < δ → δ ≤ 1 →
    ApproximableOnMostInputs (fun x => A.acceptance (O.oracle x)) ε δ
      (2 ^ 26 * T ^ 5 * ⌈Real.logb 2 (3 / δ)⌉₊ ^ 3 / ε ^ 3)

end AaronsonAmbainis
