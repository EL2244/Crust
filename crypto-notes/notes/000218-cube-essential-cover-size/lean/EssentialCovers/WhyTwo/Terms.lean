import EssentialCovers.CrowdedSet
import List123.Nullstellensatz
import List123.PermanentAsCoefficient
import Shared.LinearAlgebra.Permanent

/-!
# The algebra behind the lemma (Sections 3.1 and 3.2)

The product of `m` equations vanishes exactly at the covered vertices. A term with `m` different variables has the top degree, so if
it survives, then the product cannot vanish on the whole cube. Its coefficient is a permanent.
-/

open Finset
open MvPolynomial hiding C

namespace EssentialCovers

variable {K : Type} [Field K] {n : ℕ} {C : Finset (Equation K n)} {v : C ↪ Fin n}

theorem eval_product_eq_zero {y : Fin n → K} : eval y (product C) = 0 ↔ ∃ e ∈ C, e.Holds y := by
  simp [EssentialCovers.product, Equation.polynomial, Equation.Holds, prod_eq_zero_iff, sub_eq_zero]

theorem totalDegree_product_le : (product C).totalDegree ≤ #C := by
  rw [card_eq_sum_ones]
  refine (totalDegree_finsetProd _ _).trans (sum_le_sum fun e _ => (totalDegree_sub_C_le _ _).trans ?_)
  exact totalDegree_finsetSum_le fun i _ => (isHomogeneous_C_mul_X _ i).totalDegree_le

theorem degree_term (v : C ↪ Fin n) : (∑ e, Finsupp.single (v e) 1).degree = #C := by simp

/-- If a term survives, then some vertex is uncovered, by the Combinatorial Nullstellensatz. -/
theorem Survives.not_isCover (survives : Survives C v) : ¬ IsCover C := by
  classical
  have top : (product C).totalDegree = (∑ e, Finsupp.single (v e) 1).degree :=
    (totalDegree_product_le.trans (degree_term v).ge).antisymm (le_totalDegree (mem_support_iff.2 survives))
  have squarefree (i : Fin n) : (∑ e, Finsupp.single (v e) 1) i ≤ 1 := by
    rw [← sum_map univ v (Finsupp.single · 1)]
    simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, sum_ite_eq']
    split_ifs <;> simp
  obtain ⟨y, bits, nonzero⟩ := combinatorial_nullstellensatz_exists_eval_nonzero _ _ survives top (fun _ => {0, 1})
    fun i => (squarefree i).trans_lt (by simp)
  exact fun cover => nonzero (eval_product_eq_zero.2 (cover y (by simpa [cube] using bits)))

open List123 in
/-- The coefficient of a product of `m` different variables is the permanent of their columns. -/
theorem coeff_product (v : C ↪ Fin n) :
    (product C).coeff (∑ e, Finsupp.single (v e) 1) = ((matrix C).submatrix id v).permanent := by
  have rows : product C = ∏ e : C, (rowForm (matrix C) e - .C e.val.rhs) := by
    rw [EssentialCovers.product, ← prod_coe_sort]
    simp [Equation.polynomial, rowForm_eq_sum, matrix, smul_eq_C_mul]
  rw [rows, coeff_prod_rowForm_sub _ _ ((degree_term v).trans (Fintype.card_coe C).symm)]
  exact coeff_prod_rowForm_eq_permanent _ v

theorem survives_iff_permanent : Survives C v ↔ ((matrix C).submatrix id v).permanent ≠ 0 := by
  rw [Survives, coeff_product]

/-- A term can survive only if some matching contributes it. -/
theorem Survives.exists_matching (survives : Survives C v) : ∃ w, IsMatching C w ∧ Survives C w := by
  rw [survives_iff_permanent] at survives
  obtain ⟨σ, nonzero⟩ := Matrix.exists_perm_ne_zero_of_permanent_ne_zero survives
  refine ⟨σ.symm.toEmbedding.trans v, fun e => ?_, survives_iff_permanent.2 ?_⟩
  · simpa [matrix] using nonzero (σ.symm e)
  · exact (Matrix.permanent_permute_rows σ.symm ((matrix C).submatrix id v)).trans_ne survives

end EssentialCovers
