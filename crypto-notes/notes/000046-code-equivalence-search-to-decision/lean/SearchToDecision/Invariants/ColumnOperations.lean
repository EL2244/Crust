import SearchToDecision.Invariants.Basic

/-!
# Random column operations

An elementary column operation subtracts a multiple of one column from another. There are only `qN²` of them, yet they mix.
This file has their algebra (Section 7): the average over them takes invariants to invariants with the same marked columns,
since conjugation by a monomial map permutes the operations.
-/

noncomputable section
namespace SearchToDecision
open Complexity Matrix
open Fintype (card)

variable {F ρ ι : Type} [Field F] [Fintype F] [Fintype ι] [DecidableEq ι]

/-- The operation `(i, j, c)` subtracts `c` times column `i` from column `j`, and does nothing if `i = j`. -/
def columnOp (v : ι × ι × F) : Matrix ι ι F := if v.1 = v.2.1 then 1 else transvection v.1 v.2.1 (-v.2.2)

/-- The mean of `f` after a random column operation. The paper writes `M f`. -/
def columnMean [Nonempty ι] (f : Matrix ρ ι F → ℝ) (Y : Matrix ρ ι F) : ℝ := 𝔼 v : ι × ι × F, f (Y * columnOp v)

section Algebra
omit [Fintype F]
variable (Y : Matrix ρ ι F) (i j : ι) (c : F)

theorem mul_columnOp_apply (r : ρ) (l : ι) :
    (Y * columnOp (i, j, c)) r l = if l = j ∧ i ≠ j then Y r l - Y r i * c else Y r l := by
  by_cases hl : l = j <;> by_cases hi : i = j <;> simp [columnOp, hl, hi, sub_eq_add_neg, mul_comm]

theorem mul_columnOp_add (c' : F) : Y * columnOp (i, j, c) * columnOp (i, j, c') = Y * columnOp (i, j, c + c') := by
  ext r l
  simp only [mul_columnOp_apply]
  by_cases hl : l = j <;> by_cases hi : i = j <;> simp [hl, hi, mul_add, sub_sub]

theorem mul_columnOp_neg : Y * columnOp (i, j, c) * columnOp (i, j, -c) = Y := by
  ext r l
  rw [mul_columnOp_add, mul_columnOp_apply, add_neg_cancel, mul_zero, sub_zero, ite_self]

/-- A column operation after a monomial map is another column operation before it. -/
theorem mul_matrix_mul_columnOp (g : MonomialMap F ι) :
    Y * g.matrix * columnOp (i, j, c) = Y * columnOp (g.perm i, g.perm j, g.scalar i * c / g.scalar j) * g.matrix := by
  ext r l
  have := (g.scalar j).ne_zero
  simp only [mul_columnOp_apply, MonomialMap.mul_matrix_apply]
  by_cases h : l = j ∧ i ≠ j
  · rw [ite_eq_left h, ite_eq_left ⟨congrArg _ h.1, g.perm.injective.ne h.2⟩, h.1]
    field_simp
  · rw [ite_eq_right h, ite_eq_right (by simpa using h)]

theorem isUnit_columnOp (v : ι × ι × F) : IsUnit (columnOp v) := by
  by_cases same : v.1 = v.2.1 <;> simp [columnOp, same, isUnit_iff_isUnit_det]

end Algebra

variable [Bits F] [Fintype ρ] [DecidableEq ρ] {M : Machine F} [M.Fits ρ] [M.Fits ι] {y : Matrix ρ ι F → ℝ} {B : Finset ι}
  {s : ℝ}

protected theorem Machine.Invariant.columnOp (hy : M.Invariant y B s) (v : ι × ι × F) :
    M.Invariant (fun Y => y (Y * columnOp v)) (insert v.1 (insert v.2.1 B)) (s + 1) := by
  refine ⟨hy.estimates.mul_right _, fun S Y hS => by simp only [Matrix.mul_assoc, hy.rows S _ hS], fun g hg Y => ?_⟩
  obtain ⟨i, j, c⟩ := v
  have fixes : g ∈ MonomialMap.fixing F B := fun l hl => hg l (by simp [hl])
  simp only [mul_matrix_mul_columnOp, hy.marked g fixes]
  simp [hg i (by simp), hg j (by simp)]

protected theorem Machine.Invariant.columnMean [Nonempty ι] (hy : M.Invariant y B s) :
    M.Invariant (columnMean y) B (s + 1) := by
  refine ⟨.ex _ fun v => (hy.columnOp v).estimates, fun S Y hS => Law.ex_congr _ fun v => (hy.columnOp v).rows S Y hS,
    fun g hg Y => ?_⟩
  let conjugate (v : ι × ι × F) : ι × ι × F := (g.perm v.1, g.perm v.2.1, g.scalar v.1 * v.2.2 / g.scalar v.2.1)
  have injective : conjugate.Injective := by
    rintro ⟨i, j, c⟩ ⟨i', j', c'⟩ same
    simp only [conjugate, Prod.mk.injEq, g.perm.injective.eq_iff] at same
    obtain ⟨rfl, rfl, same⟩ := same
    rw [mul_left_cancel₀ (g.scalar i).ne_zero ((div_left_inj' (g.scalar j).ne_zero).1 same)]
  refine .trans (Law.ex_congr _ fun v => ?_) (mean_bijective (Finite.injective_iff_bijective.1 injective) _)
  exact (congrArg y (mul_matrix_mul_columnOp Y v.1 v.2.1 v.2.2 g)).trans (hy.marked g hg _)

end SearchToDecision
