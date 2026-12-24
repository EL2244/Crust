import AaronsonAmbainis.Statements.ProductSpaces
import Shared.Algebra.MvPolynomial.Determinant

/-!
# The matrix of agreements

There is a variable `X j`, the paper's `tⱼ`, for each bit. The rows and columns of the matrix `K` are the points of `A`, and an
entry is the product of the variables of the bits in which two points agree.
-/

noncomputable section
namespace AaronsonAmbainis.Determinant
open Finset MvPolynomial

variable {ι : Type} [Fintype ι]

/-- The product of the variables of the bits in which `u` and `z` agree. -/
def agreement (u z : ι → Bool) : MvPolynomial ι ℝ := ∏ j, if u j = z j then X j else 1

/-- The matrix `K`. -/
def agreementMatrix (A : Finset (ι → Bool)) : Matrix A A (MvPolynomial ι ℝ) := .of fun u z => agreement u.1 z.1

/-- The exponents of the monomial `agreement u z`. -/
def exponents (u z : ι → Bool) : ι →₀ ℕ := ∑ j, Finsupp.single j (if u j = z j then 1 else 0)

theorem exponents_apply (u z : ι → Bool) (j : ι) : exponents u z j = if u j = z j then 1 else 0 := by
  classical
  simp [exponents, Finsupp.single_apply]

theorem agreement_eq_monomial (u z : ι → Bool) : agreement u z = monomial (exponents u z) 1 := by
  rw [exponents, monomial_sum_one]
  exact prod_congr rfl fun j _ => by rw [← X_pow_eq_monomial]; simp

variable (A : Finset (ι → Bool))

/-- The determinant is not zero, because only the diagonal has the full degree in every variable. -/
theorem det_ne_zero : (agreementMatrix A).det ≠ 0 := by
  classical
  have only_diagonal (σ : Equiv.Perm A) : ∑ s : A, exponents (σ s).1 s.1 = ∑ s : A, exponents s.1 s.1 ↔ σ = 1 := by
    refine ⟨fun h => Equiv.ext fun s => Subtype.ext <| funext fun j => ?_, by rintro rfl; rfl⟩
    by_contra differ
    have lt : ∑ s : A, exponents (σ s).1 s.1 j < ∑ s : A, exponents s.1 s.1 j :=
      sum_lt_sum (fun s _ => by simp only [exponents_apply]; split_ifs <;> simp_all)
        ⟨s, mem_univ s, by simp_all [exponents_apply]⟩
    exact lt.ne (by simpa using congrArg (· j) h)
  refine ne_zero_iff.2 ⟨∑ s : A, exponents s.1 s.1, ?_⟩
  simp only [Matrix.det_apply', agreementMatrix, Matrix.of_apply, agreement_eq_monomial, ← monomial_sum_one,
    ← map_intCast (C : ℝ →+* MvPolynomial ι ℝ), coeff_sum, coeff_C_mul, coeff_monomial, only_diagonal]
  simp

/-- The determinant has degree at most `|A|` in each variable. -/
theorem degreeOf_det_le_card (j : ι) : degreeOf j (agreementMatrix A).det ≤ #A := by
  refine (degreeOf_det_le (d := fun _ => 1) fun u s => ?_).trans (by simp)
  rw [agreementMatrix, Matrix.of_apply, agreement_eq_monomial, degreeOf_monomial_eq _ _ one_ne_zero, exponents_apply]
  split_ifs <;> simp

end AaronsonAmbainis.Determinant
