import Froberg.Definitions
/-!
# Statements

The results of the paper, with its numbers, and then its examples.
-/
namespace Froberg
open PowerSeries (coeff)
open MvPolynomial (X IsHomogeneous totalDegree restrictTotalDegree)
universe u

/-! ## The theorems -/

/-- **Theorem 1.1, the weak Fröberg conjecture.** Over any field, the Hilbert series of the quotient by any
forms of degrees d₁, …, dₘ ≥ 1 is at least Fröberg's series in every degree. -/
def FrobergBound : Prop :=
  ∀ (F : Type u) [Field F] (n m : ℕ) (d : Fin m → ℕ) (f : Fin m → Poly F n),
    (∀ i, 1 ≤ d i) → (∀ i, IsHomogeneous (f i) (d i)) →
    truncation (regularSeries n d) ≼ hilbertSeries (Poly.forms F n) f

/-- **Theorem 1.2.** Each coefficient of Fröberg's series is the infimum of what the powers Yᵢ^dᵢ of commuting
matrices of linear forms leave in that degree, divided by the size of the matrices. The paper has F = ℂ. -/
def MatricesApproachSeries : Prop :=
  ∀ (F : Type u) [Field F] [Infinite F] (n m : ℕ) (d : Fin m → ℕ), (∀ i, 1 ≤ d i) → ∀ e : ℕ,
    IsGLB
      (Set.range fun Y : CommutingTuple (Poly.forms F n) (fun _ : Fin m => 1) =>
        coeff e (normalizedSeries (Poly.forms F n) fun i => Y.matrix i ^ d i))
      (coeff e (truncation (regularSeries n d)))

/-- **Theorem 1.3.** In characteristic two, the Boolean series is a lower bound for any m forms of degree d in
Rₙ, provided that dm ≥ n. -/
def BooleanBound : Prop :=
  ∀ (F : Type u) [Field F] [CharP F 2] (n m d : ℕ) (f : Fin m → ModSquares F n),
    1 ≤ d → n ≤ d * m → (∀ i, f i ∈ ModSquares.forms F n d) →
    truncation (booleanSeries n m d) ≼ hilbertSeries (ModSquares.forms F n) f

/-- **Corollary 4.1.** No system of equations has a lower degree of regularity than predicted. -/
def RegularityBound : Prop :=
  ∀ (F : Type u) [Field F] (n m : ℕ) (g : Fin m → Poly F n), (∀ i, 1 ≤ totalDegree (g i)) →
    firstNonpositive (regularSeries n fun i => totalDegree (g i)) ≤ degreeOfRegularity g

/-- **Corollary 4.1, second part.** Nor do m ≥ n/2 quadratic equations over 𝔽₂ together with the field equations
xⱼ² = xⱼ. -/
def BooleanRegularityBound : Prop :=
  ∀ (n m : ℕ) (g : Fin m → Poly (ZMod 2) n), n ≤ 2 * m → (∀ i, totalDegree (g i) = 2) →
    firstNonpositive (booleanSeries n m 2) ≤ degreeOfRegularity (Fin.append g fun j => X j ^ 2 - X j)

/-- **Corollary 4.3.** In the polynomials of degree at most D, the row space of the XL matrix has a codimension
of at least the coefficient of z^D in Fröberg's series for n + 1 variables. -/
def XLBound : Prop :=
  ∀ (F : Type u) [Field F] (n m : ℕ) (g : Fin m → Poly F n) (D : ℕ), (∀ i, 1 ≤ totalDegree (g i)) →
    coeff D (truncation (regularSeries (n + 1) fun i => totalDegree (g i))) ≤
      dimModulo (restrictTotalDegree (Fin n) F D) (xlRows g D)

/-- **Theorem 6.2.** Every commuting tuple over Rₙ has a normalized Hilbert series of at least
[(1 + z)^n ∏ᵢ (1 - z^dᵢ)]₊. -/
def CommutingTupleBound : Prop :=
  ∀ (F : Type u) [Field F] (n m : ℕ) (d : Fin m → ℕ), (∀ i, 1 ≤ d i) →
    ∀ A : CommutingTuple (ModSquares.forms F n) d, truncation ((1 + z) ^ n * ∏ i, (1 - z ^ d i)) ≼ A.series

/-- **Proposition 6.8.** A commuting tuple A can be differentiated. The result B obeys, as an inequality, the
product rule for the derivative of the series of Theorem 6.2. -/
def DerivativeOfTuple : Prop :=
  ∀ (F : Type u) [Field F] [Infinite F] (n m : ℕ) (d : Fin m → ℕ), (∀ i, 1 ≤ d i) →
    let G := ∑ i, (d i : ℝ) • (z ^ (d i - 1) * (1 - z ^ d i)⁻¹)
    ∀ A : CommutingTuple (ModSquares.forms F n) d, ∃ B : CommutingTuple (ModSquares.forms F n) d,
      (n : ℝ) • B.series ≼ (1 + z) * (d⁄dz A.series + G * A.series)

/-! ## The examples -/

/-- The prediction for 20 quadrics in 14 variables is 28 dimensions in degree 5, and no quadrics leave fewer. -/
def TwentyQuadrics : Prop :=
  coeff 5 (truncation (regularSeries 14 fun _ : Fin 20 => 2)) = 28 ∧
    ∀ (F : Type u) [Field F] (f : Fin 20 → Poly F 14), (∀ i, IsHomogeneous (f i) 2) →
      28 ≤ coeff 5 (hilbertSeries (Poly.forms F 14) f)

/-- The predicted degree of regularity of 200 quadratic equations in 100 variables is 14, and no such system has
a lower one. -/
def TwoHundredEquations : Prop :=
  firstNonpositive (regularSeries 100 fun _ : Fin 200 => 2) = 14 ∧
    ∀ (F : Type u) [Field F] (g : Fin 200 → Poly F 100), (∀ i, totalDegree (g i) = 2) → 14 ≤ degreeOfRegularity g

/-- Theorem 1.2 needs matrices. Fröberg's series predicts that five cubics in three variables leave nothing in
degree 4, but five cubes of linear forms always leave something. -/
def FiveCubes : Prop :=
  coeff 4 (truncation (regularSeries 3 fun _ : Fin 5 => 3)) = 0 ∧
    ∀ ℓ : Fin 5 → Poly ℂ 3, (∀ i, IsHomogeneous (ℓ i) 1) →
      1 ≤ coeff 4 (hilbertSeries (Poly.forms ℂ 3) fun i => ℓ i ^ 3)

/-- **Example 7.4.** Theorem 1.3 needs enough forms. For one quadric in R₁₂ the Boolean series predicts 65
dimensions in degree 10, but x₁x₂ + x₃x₄ + ⋯ + x₁₁x₁₂ leaves only one. -/
def OneQuadric : Prop :=
  coeff 10 (truncation (booleanSeries 12 1 2)) = 65 ∧
    ∀ (F : Type u) [Field F] [CharP F 2],
      let f := ModSquares.mk F 12 (X 0 * X 1 + X 2 * X 3 + X 4 * X 5 + X 6 * X 7 + X 8 * X 9 + X 10 * X 11)
      f ∈ ModSquares.forms F 12 2 ∧ coeff 10 (hilbertSeries (ModSquares.forms F 12) ![f]) = 1

/-- The system x₁² = 1, …, xₙ² = 1, whose solutions can be read off, has the degree of regularity n + 1. -/
def EasySystem : Prop :=
  ∀ (F : Type u) [Field F] (n : ℕ), degreeOfRegularity (fun j => (X j ^ 2 - 1 : Poly F n)) = n + 1

end Froberg
