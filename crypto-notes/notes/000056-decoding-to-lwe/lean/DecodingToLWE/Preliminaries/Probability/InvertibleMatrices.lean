import DecodingToLWE.Preliminaries.Probability.Experiments
import Shared.Algebra.Counting.RandomMatrix

/-! # A uniform square matrix is often invertible

Two reductions invert a random matrix: the passage to systematic form in Lemma 8.1, and the recovery of the errors from a short
key in Lemma 9.2. -/

noncomputable section
namespace DecodingToLWE
open Classical Matrix
variable {R m n : Type} [Field R] [Fintype R] [Fintype m] [Fintype n] [DecidableEq n] {M : Matrix n n R}

variable (R n) in
/-- The probability that a uniform square matrix is invertible. -/
def prInvertible : ℝ := (unif (Matrix n n R)).pr fun M => IsUnit M.det

theorem quarter_le_prInvertible : 1 / 4 ≤ prInvertible R n :=
  Matrix.quarter_lt_pr_isUnit.le.trans_eq (pr_congr isUnit_iff_isUnit_det)

theorem prInvertible_pos : 0 < prInvertible R n := lt_of_lt_of_le (by norm_num) quarter_le_prInvertible

/-- A uniform matrix stays uniform if it is multiplied by an invertible one. -/
theorem ex_unif_mul_unit (h : IsUnit M.det) (F : Matrix m n R → ℝ) :
    ((unif (Matrix m n R)).ex fun A => F (A * M)) = (unif _).ex F :=
  ex_unif_onto (· * M) (fun _ _ => Matrix.add_mul ..) (fun A => ⟨A * M⁻¹, nonsing_inv_mul_cancel_right M A h⟩) F

end DecodingToLWE
