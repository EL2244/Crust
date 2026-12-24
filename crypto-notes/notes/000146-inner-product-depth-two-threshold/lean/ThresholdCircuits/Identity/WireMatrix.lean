import ThresholdCircuits.Identity.Diagrams
import Shared.LinearAlgebra.Determinant

/-!
# The factor for a diagonal is a wire

Up to sign, a coefficient of `∏ (1 - uᵢ vₖ)` counts the sets of cells with given row and column lengths. Among the sets
with given columns, the Young diagram is the only one whose cells are as high as possible. So the matrix of these
coefficients, indexed by partitions, is triangular, and it can be inverted over the integers.
-/

noncomputable section

namespace ThresholdCircuits.Identity

open Finset
open MvPolynomial (monomial)

variable {n d : ℕ} {r s : Point}

theorem wireBetween_eq (r s : Point) : wireBetween n r s = ∑ S ∈ (univ : Finset (Fin n × Fin n)).powerset,
    monomial (monomialOf r Prod.fst S + monomialOf s Prod.snd S) ((-1) ^ #S) := by
  rw [wireBetween, wire, ← Fintype.prod_prod_type
    fun x : Fin n × Fin n => (1 - MvPolynomial.X (r, x.1) * MvPolynomial.X (s, x.2) : MvPolynomial (Var n) ℤ)]
  simp only [sub_eq_add_neg]
  rw [prod_one_add]
  refine sum_congr rfl fun S _ => ?_
  rw [monomialOf, monomialOf, ← sum_add_distrib, ← prod_const, MvPolynomial.monomial_sum_prod]
  simp only [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, map_neg]

/-- Twice the sum of the depths of the centres of the cells. -/
def depth (n : ℕ) (μ : d.Partition) : ℤ := ∑ x ∈ diagram n μ, (2 * (x.1.1 : ℤ) + 1)

/-- If a set of cells other than the diagram of `μ` has the columns of `μ` and the rows of `ν`, then `ν` is deeper. -/
theorem depth_lt (hrs : s ≠ r) {μ ν : d.Partition} {S} (hS : S ≠ diagram n μ)
    (e : monomialOf r Prod.fst S + monomialOf s Prod.snd S = rows n r ν + columns n s μ) : depth n μ < depth n ν := by
  -- The function `g` is negative exactly on the diagram of `μ`.
  let g (x : Fin n × Fin n) : ℤ := (2 * (x.1.1 : ℤ) + 1) + -(2 * (height μ.parts x.2 : ℤ))
  have least : ∑ x ∈ diagram n μ, g x < ∑ x ∈ S, g x := by
    obtain ⟨x, hx⟩ := not_forall.1 fun h => hS (Finset.ext h)
    rw [diagram, sum_filter, show ∑ x ∈ S, g x = ∑ x, if x ∈ S then g x else 0 by simp]
    refine sum_lt_sum (fun x _ => ?_) ⟨x, mem_univ _, ?_⟩ <;> dsimp only [g]
    · split_ifs <;> omega
    · rw [mem_diagram] at hx
      split_ifs <;> first | omega | tauto
  have := congrArg
    (Finsupp.weight fun v : Var n => if v.1 = r then 2 * (v.2.1 : ℤ) + 1 else -(2 * (height μ.parts v.2 : ℤ))) e
  simp only [map_add, weight_monomialOf, ite_true, ite_eq_right hrs, sum_add_distrib] at this
  simp only [g, depth, sum_add_distrib] at least ⊢
  linarith

/-- The coefficient, in the wire, of the rows of `ν` at one end and the columns of `μ` at the other. -/
def wireMatrix (n d : ℕ) (r s : Point) : Matrix d.Partition d.Partition ℤ :=
  .of fun ν μ => (wireBetween n r s).coeff (rows n r ν + columns n s μ)

/-- The matrix is triangular, with signs on its diagonal. -/
theorem isUnit_wireMatrix (hd : d ≤ n) (hrs : s ≠ r) : IsUnit (wireMatrix n d r s).det := by
  have diagonal (μ : d.Partition) : wireMatrix n d r s μ μ = (-1) ^ d := by
    rw [wireMatrix, Matrix.of_apply, wireBetween_eq, MvPolynomial.coeff_sum, sum_eq_single (diagram n μ),
      MvPolynomial.coeff_monomial, ite_eq_left rfl, card_diagram hd]
    · intro S _ hS; rw [MvPolynomial.coeff_monomial, ite_eq_right fun e => (depth_lt hrs hS e).false]
    · exact fun h => (h (mem_powerset.2 (subset_univ _))).elim
  rw [Matrix.det_eq_prod_diag fun μ => -depth n μ]
  · simp only [diagonal, prod_const]
    exact (isUnit_one.neg.pow _).pow _
  intro ν μ ne le
  rw [wireMatrix, Matrix.of_apply, wireBetween_eq, MvPolynomial.coeff_sum]
  refine sum_eq_zero fun S _ => (MvPolynomial.coeff_monomial ..).trans (ite_eq_right fun e => ?_)
  by_cases hS : S = diagram n μ
  · subst hS
    exact ne (rows_injective hd (add_right_cancel e).symm)
  · have := depth_lt hrs hS e
    omega

end ThresholdCircuits.Identity
