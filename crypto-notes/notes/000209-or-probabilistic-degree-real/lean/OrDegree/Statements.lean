import OrDegree.Definitions

/-!
# What is proved

Every statement here is proved without assumptions in `OrDegree.Main`. The paper's `log` is `logb 2`.
-/

namespace OrDegree

open Real Filter Topology MvPolynomial

/-! ## The probabilistic degree of OR -/

/-- **The definition is sound.** The minimum that defines `pdeg` is attained, so each upper bound below asserts that a
probabilistic polynomial exists. -/
def MinimumIsAttained : Prop :=
  ∀ (F : Type) [Field F] (n : ℕ) (ε : ℝ), 0 ≤ ε → ∀ f : (Fin n → Bool) → Bool,
    ∃ p : Law (MvPolynomial (Fin n) F), IsProbabilisticPolynomial p ε f (pdeg F ε f)

/-- **Theorem 1.2.** In characteristic zero, OR needs degree `ℓ log(2n/ℓ) / 3300` at error `ε = 2^(-ℓ)`. -/
def LowerBound : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (n : ℕ) (ε : ℝ), 1 / 2 ^ n ≤ ε → ε ≤ 1 / 3 →
    let ℓ := logb 2 (1 / ε)
    ℓ * logb 2 (2 * n / ℓ) / 3300 ≤ pdeg F ε (OR (Fin n))

open MeasureTheory in
/-- **Theorem 1.2 in Mathlib's terms alone**, for a polynomial drawn from any probability space. It is wrong with probability
at most `ε` at the origin, where OR is `0`, and at each other point of the cube, where OR is `1`. -/
def LowerBoundForAnyDistribution : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (n d : ℕ) (ε : ℝ), 1 / 2 ^ n ≤ ε → ε ≤ 1 / 3 →
    ∀ (Ω : Type) [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν] (P : Ω → MvPolynomial (Fin n) F),
      (∀ᵐ ω ∂ν, totalDegree (P ω) ≤ d) → ν.real {ω | eval 0 (P ω) ≠ 0} ≤ ε →
      (∀ x : Fin n → F, (∀ i, x i = 0 ∨ x i = 1) → x ≠ 0 → ν.real {ω | eval x (P ω) ≠ 1} ≤ ε) →
      let ℓ := logb 2 (1 / ε)
      ℓ * logb 2 (2 * n / ℓ) / 3300 ≤ d

/-- **The matching construction**, of Bhandari, Harsha, Molli and Srinivasan. -/
def UpperBound : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (n : ℕ) (ε : ℝ), 1 / 2 ^ n ≤ ε → ε ≤ 1 / 3 →
    let ℓ := logb 2 (1 / ε)
    pdeg F ε (OR (Fin n)) ≤ 10 * (ℓ * logb 2 (2 * n / ℓ))

/-- **The title.** At constant error, the probabilistic degree of OR over the reals is `Θ(log n)`. -/
def Logarithmic : Prop :=
  ∀ n : ℕ, 2 ≤ n → logb 2 n / 3300 ≤ pdeg ℝ (1 / 3) (OR (Fin n)) ∧ pdeg ℝ (1 / 3) (OR (Fin n)) ≤ 16 * logb 2 n

/-- **The abstract.** For `2 ≤ ℓ ≤ n`, the least degree at error `2^(-ℓ)` is `Θ(ℓ log(2n/ℓ))`, with the same constants
for every field of characteristic zero. -/
def TightAtEveryError : Prop :=
  ∃ c > (0 : ℝ), ∃ C : ℝ, ∀ (F : Type) [Field F] [CharZero F] (n : ℕ) (ℓ : ℝ), 2 ≤ ℓ → ℓ ≤ n →
    let d := pdeg F (2 ^ (-ℓ)) (OR (Fin n))
    c * (ℓ * logb 2 (2 * n / ℓ)) ≤ d ∧ d ≤ C * (ℓ * logb 2 (2 * n / ℓ))

/-- **Corollary 1.3.** The least constant-error probabilistic degree over the reals of a function that depends on all of
its `n` variables is `(log n)^(1/2 ± o(1))`. -/
def LeastDegreeOfAnyFunction : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
    (∀ f : (Fin n → Bool) → Bool, DependsOnAll f → logb 2 n ^ (1 / 2 - δ) ≤ pdeg ℝ (1 / 3) f) ∧
    (∃ f : (Fin n → Bool) → Bool, DependsOnAll f ∧ pdeg ℝ (1 / 3) f ≤ logb 2 n ^ (1 / 2 + δ))

/-! ## Polynomials of low degree

The paper states these three for `F = ℝ`. -/

/-- **Lemma 2.1 (growth of supports).** Freeing each coordinate independently, with probability at most `η`, enlarges
the support of a polynomial of degree `k` by an expected factor of at most `exp(3 k η^(1/3))`. -/
def GrowthOfSupports : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (n k : ℕ) (Q : MvPolynomial (Fin n) F), totalDegree Q ≤ k →
    ∀ η ∈ Set.Icc (0 : ℝ) 1, ∀ p : Fin n → ℝ, (∀ i, p i ∈ Set.Icc 0 η) →
      ((independentSubset p).ex fun R => μ (cylinder (supp Q) R)) ≤ exp (3 * k * η ^ (1 / 3 : ℝ)) * μ (supp Q)

/-- **Real zeros are either rare or hard to escape.** The bound does not depend on the number of variables. -/
def EscapeIsUnlikely : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (n k : ℕ) (Q : MvPolynomial (Fin n) F), totalDegree Q ≤ k →
    ∀ η ∈ Set.Icc (0 : ℝ) 1, escapeProb Q η ≤ 3 * k * η ^ (1 / 3 : ℝ)

/-- **Theorem 5.1.** A polynomial of degree at most `κ m / 20` that is not zero at the origin is nonzero on a
fraction `1.8 / 3^κ` of the inputs at least, on average over `m` scales. -/
def OnePolynomialAtManyScales : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (n κ m : ℕ) [NeZero m] (P : MvPolynomial (Fin n) F),
    1 ≤ κ → 20 * totalDegree P ≤ κ * m → eval 0 P ≠ 0 → 1.8 / 3 ^ κ ≤ (scaleMixture (Fin n) m).pr (· ∈ supp P)

/-! ## The contrasts: no error, and positive characteristic -/

/-- With no error allowed, OR has degree exactly `n` over every field. -/
def ExactDegree : Prop := ∀ (F : Type) [Field F] (n : ℕ), pdeg F 0 (OR (Fin n)) = n

/-- The classical construction, of Beigel, Reingold and Spielman and of Tarui, works over every field. -/
def ClassicalConstruction : Prop :=
  ∀ (F : Type) [Field F] (n : ℕ), 2 ≤ n → pdeg F (1 / 3) (OR (Fin n)) ≤ 16 * logb 2 n

/-- **Theorem 1.2 fails modulo a prime**, where the degree is bounded. At constant error modulo `2` it is at most `2`. -/
def BoundedModuloPrime : Prop :=
  ∀ (p : ℕ) (F : Type) [Field F] [CharP F p], p.Prime → ∀ n : ℕ,
    pdeg F (1 / p) (OR (Fin n)) ≤ p - 1 ∧ pdeg F (1 / 3) (OR (Fin n)) ≤ 2 * (p - 1)

/-- **Lemma 2.1 fails modulo a prime** (Section 2.6). However small `η` is, the chance of an escape from a zero of
`x₁ + ⋯ + xₙ` tends to `1/p`. Lemma 2.1 would bound that chance by `3 η^(1/3)`, which is less for small `η`. -/
def EscapeModuloPrime : Prop :=
  ∀ (p : ℕ) (F : Type) [Field F] [CharP F p], p.Prime → ∀ η ∈ Set.Ioc (0 : ℝ) 1,
    Tendsto (fun n => escapeProb (∑ i, X i : MvPolynomial (Fin n) F) η) atTop (𝓝 (1 / p))

end OrDegree
