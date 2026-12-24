import Mathlib
/-!
# Definitions

Everything that the statements need: the predicted series, the two graded rings, the Hilbert series of a
quotient, commuting matrices, and the degree of regularity.
-/
noncomputable section
namespace Froberg
open PowerSeries (coeff)

/-! ## Series -/

/-- The variable of all power series. -/
scoped notation "z" => (PowerSeries.X : PowerSeries ℝ)

/-- The formal derivative with respect to z. -/
scoped notation "d⁄dz" => PowerSeries.derivative (R := ℝ)

/-- Inequalities between series are meant coefficient by coefficient. -/
def CoeffLE (H K : PowerSeries ℝ) : Prop := ∀ e, coeff e H ≤ coeff e K

@[inherit_doc] scoped infix:50 " ≼ " => CoeffLE

open Classical in
/-- The series [K]₊: delete from `K` its first nonpositive term, if there is one, and all later terms. -/
def truncation (K : PowerSeries ℝ) : PowerSeries ℝ :=
  .mk fun e => if ∀ i ≤ e, 0 < coeff i K then coeff e K else 0

/-- The index of the first nonpositive coefficient of `K`, or ∞ if there is none. -/
def firstNonpositive (K : PowerSeries ℝ) : ℕ∞ := ⨅ (e : ℕ) (_ : coeff e K ≤ 0), e

/-- The series ∏ᵢ (1 - z^dᵢ) / (1 - z)^n. Its truncation is Fröberg's series. -/
def regularSeries (n : ℕ) {m : ℕ} (d : Fin m → ℕ) : PowerSeries ℝ := (∏ i, (1 - z ^ d i)) * (1 - z)⁻¹ ^ n

/-- The series (1 + z)^n / (1 + z^d)^m of Bardet, Faugère, Salvy and Yang. -/
def booleanSeries (n m d : ℕ) : PowerSeries ℝ := (1 + z) ^ n * (1 + z ^ d)⁻¹ ^ m

/-! ## The rings S and Rₙ -/

section
variable (F : Type*) [Field F] (n : ℕ)

/-- The polynomial ring S = F[x₁, …, xₙ]. -/
abbrev Poly := MvPolynomial (Fin n) F

/-- The forms of a given degree in S: the homogeneous polynomials of that degree, zero included. -/
abbrev Poly.forms : ℕ → Submodule F (Poly F n) := MvPolynomial.homogeneousSubmodule (Fin n) F

/-- The ring Rₙ = S / (x₁², …, xₙ²). -/
def ModSquares := Poly F n ⧸ Ideal.span (Set.range fun j => (MvPolynomial.X j : Poly F n) ^ 2)
deriving CommRing, Algebra F

/-- Reduction modulo the squares of the variables. -/
def ModSquares.mk : Poly F n →ₐ[F] ModSquares F n := Ideal.Quotient.mkₐ F _

/-- The forms of degree `d` in Rₙ. -/
def ModSquares.forms (d : ℕ) : Submodule F (ModSquares F n) :=
  (Poly.forms F n d).map (ModSquares.mk F n).toLinearMap
end

/-! ## Hilbert series

Here `R` is one of the two rings, and `forms e` is its component of degree `e`. -/

section
variable {F R M α ι : Type*} [Field F] [CommRing R] [Algebra F R] [AddCommGroup M] [Module F M]

/-- The dimension of the image of `V` in the quotient by `N`. -/
def dimModulo (V N : Submodule F M) : ℕ := Module.finrank F (V.map N.mkQ)

/-- The Hilbert series of R / (f₁, …, fₘ). -/
def hilbertSeries (forms : ℕ → Submodule F R) (f : α → R) : PowerSeries ℝ :=
  .mk fun e => dimModulo (forms e) ((Ideal.span (Set.range f)).restrictScalars F)

/-- The normalized Hilbert series of r × r matrices A₁, …, Aₘ: the Hilbert series of their cokernel
Rʳ / ∑ᵢ Aᵢ Rʳ, divided by r. -/
def normalizedSeries [Fintype ι] (forms : ℕ → Submodule F R) (A : α → Matrix ι ι R) : PowerSeries ℝ :=
  .mk fun e =>
    dimModulo (.pi Set.univ fun _ : ι => forms e) (.span F {w | ∃ i v, (A i).mulVec v = w}) / Fintype.card ι

/-- **Definition 6.1.** A commuting tuple consists of pairwise commuting square matrices of one size, such that
the entries of the i-th are forms of degree `d i`. -/
structure CommutingTuple (forms : ℕ → Submodule F R) (d : α → ℕ) where
  size : ℕ
  size_pos : 0 < size
  matrix : α → Matrix (Fin size) (Fin size) R
  degree : ∀ i a b, matrix i a b ∈ forms (d i)
  commute : ∀ i l, Commute (matrix i) (matrix l)

/-- The normalized Hilbert series H_A of a commuting tuple. -/
def CommutingTuple.series {forms : ℕ → Submodule F R} {d : α → ℕ} (A : CommutingTuple forms d) : PowerSeries ℝ :=
  normalizedSeries forms A.matrix
end

/-! ## Systems of equations, not necessarily homogeneous -/

section
open MvPolynomial (monomial totalDegree homogeneousComponent)
variable {F : Type*} [Field F] {n m : ℕ}

/-- The homogeneous part of highest degree. -/
def topPart (g : Poly F n) : Poly F n := homogeneousComponent (totalDegree g) g

/-- The degree of regularity of the system g₁ = ⋯ = gₘ = 0, in the sense of Bardet, Faugère and Salvy: the least
degree in which the parts of highest degree generate all forms, or ∞ if there is none. -/
def degreeOfRegularity (g : Fin m → Poly F n) : ℕ∞ :=
  ⨅ (e : ℕ) (_ : ∀ p ∈ Poly.forms F n e, p ∈ Ideal.span (Set.range fun i => topPart (g i))), e

/-- The row space of the XL matrix in degree `D`. It is spanned by the products of each gᵢ with all
monomials of degree at most D - deg gᵢ. -/
def xlRows (g : Fin m → Poly F n) (D : ℕ) : Submodule F (Poly F n) :=
  .span F {p | ∃ (i : Fin m) (μ : Fin n →₀ ℕ), μ.degree + totalDegree (g i) ≤ D ∧ monomial μ 1 * g i = p}
end

end Froberg
