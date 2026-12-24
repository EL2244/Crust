import Shared.LinearAlgebra.Permanent
import Shared.Algebra.MvPolynomial.Multilinear

/-!
# Computing permanents with elements of square zero

Give each column of a matrix an element `x j` with `x j * x j = 0`, and read each row as a linear form in these. In the
product of the rows, only the terms that use every column once survive, so the product is the permanent times `∏ j, x j`.
This turns arguments about cycle covers into calculations in a commutative ring.
-/

noncomputable section

namespace Nechiporuk.Permanent

open Finset Function

variable {V W R Z : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] [CommRing R] [CommRing Z] [Algebra R Z]
  {x : V → Z}

theorem prod_comp_eq_zero (square : ∀ j, x j * x j = 0) {g : V → V} (h : ¬ Injective g) : ∏ i, x (g i) = 0 := by
  obtain ⟨i, j, same, ne⟩ := not_injective_iff.1 h
  rw [← prod_mul_prod_compl {i, j}, prod_pair ne, same, square, zero_mul]

/-- The product of the rows gives the permanent. -/
theorem prod_rows (square : ∀ j, x j * x j = 0) (A : Matrix V V R) : ∏ i, ∑ j, A i j • x j = A.permanent • ∏ j, x j := by
  simp only [Fintype.prod_sum, Matrix.permanent_apply', sum_smul]
  simp only [Algebra.smul_def, prod_mul_distrib, map_prod]
  refine (Fintype.sum_of_injective (fun σ : Equiv.Perm V => ⇑σ) DFunLike.coe_injective _ _ (fun g hg => ?_) fun σ => ?_).symm
  · rw [prod_comp_eq_zero square fun h => hg ⟨.ofBijective g (Finite.injective_iff_bijective.1 h), rfl⟩, mul_zero]
  · rw [Equiv.prod_comp σ x]

open MvPolynomial in
/-- Conversely, a calculation that is valid for all elements of square zero determines the permanent. -/
theorem permanent_eq_of_prod_rows {A : Matrix V V R} {p : R}
    (h : ∀ (Z : Type) [CommRing Z] [Algebra R Z] (x : V → Z), (∀ j, x j * x j = 0) → ∏ i, ∑ j, A i j • x j = p • ∏ j, x j) :
    A.permanent = p := by
  -- Calculate with polynomials modulo the squares of the variables. No multiple of a square has the monomial `∏ j, X j`.
  let squares : Ideal (MvPolynomial V R) := Ideal.span (Set.range fun j => X j * X j)
  let reduce := Ideal.Quotient.mkₐ R squares
  have square (j : V) : reduce (X j) * reduce (X j) = 0 :=
    (map_mul reduce _ _).symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨j, rfl⟩))
  have zero : reduce ((A.permanent - p) • ∏ j, X j) = 0 := by
    rw [map_smul, map_prod, sub_smul, ← prod_rows square, h _ _ square, sub_self]
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (Ideal.Quotient.eq_zero_iff_mem.1 zero)
  have absent (j : V) : (c j • (X j * X j : MvPolynomial V R)).coeff (setExponents univ) = 0 := by
    rw [smul_eq_mul, ← sq, X_pow_eq_monomial, coeff_mul_monomial', ite_eq_right]
    exact fun le => by simpa [setExponents_apply] using le j
  have top := congrArg (·.coeff (setExponents univ)) hc
  simp only [coeff_sum, absent, prod_X_eq_monomial] at top
  exact sub_eq_zero.1 (by simpa using top.symm)

/-- The permanent of a direct sum. -/
theorem permanent_fromBlocks (A : Matrix V V R) (B : Matrix W W R) :
    (Matrix.fromBlocks A 0 0 B).permanent = A.permanent * B.permanent :=
  permanent_eq_of_prod_rows fun Z _ _ x square => by
    simp [Fintype.prod_sum_type, Fintype.sum_sum_type, prod_rows fun j => square (.inl j),
      prod_rows fun j => square (.inr j), smul_smul, mul_comm]

end Nechiporuk.Permanent
