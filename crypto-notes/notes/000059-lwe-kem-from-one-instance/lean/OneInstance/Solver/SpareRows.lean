import OneInstance.Statements
import Shared.Probability.Fourier.Abelian
import Shared.Probability.RandomLinear

/-!
# Spare rows are as good as many independent matrices (Lemma 6.1)

A character looks at just one linear function of the entries of a matrix. As `B` varies, this function of `B H₂` is uniform
unless its coefficients in every row are orthogonal to all the spare rows `H₂`, and that is a rare coincidence. Fourier
analysis writes every function of the matrix as a combination of characters.
-/

noncomputable section
namespace OneInstance
open Matrix AddChar

/-- Averaging a function over random shifts multiplies each Fourier coefficient by the mean of its character. -/
theorem mean_square_of_shifts {G : Type} [AddCommGroup G] [Fintype G] (shifts : Law G) (f : G → ℝ) :
    ((unif G).ex fun x => (shifts.ex fun a => f (x + a)) ^ 2)
      = ∑ χ, ‖shifts.charFun χ‖ ^ 2 * ‖coeff (fun x => (f x : ℂ)) χ‖ ^ 2 := by
  have each (χ) : coeff (fun x => shifts.cex fun a => (f (x + a) : ℂ)) χ
      = shifts.charFun χ * coeff (fun x => (f x : ℂ)) χ := by
    rw [coeff_cex shifts fun a x => (f (x + a) : ℂ), Law.charFun, ← Law.cex_mul_const]
    exact shifts.cex_congr fun a => coeff_comp_add (fun x => (f x : ℂ)) a χ
  have total := parseval fun x => shifts.cex fun a => (f (x + a) : ℂ)
  simp only [each, norm_mul, mul_pow] at total
  simp only [total, Law.cex_ofReal, Complex.norm_real, Real.norm_eq_abs, sq_abs]

variable {F rows spare columns : Type} [Field F] [Fintype F] [Fintype rows] [Fintype spare] [Fintype columns]

/-- A nontrivial character has a nonzero row `y` of coefficients. It can be constant on the matrices `B H₂` only if `y` is
orthogonal to all the rows of `H₂`. -/
theorem exists_orthogonal_row {χ : AddChar (Matrix rows columns F) ℂ} (nontrivial : χ ≠ 1) :
    ∃ y : columns → F, y ≠ 0 ∧
      ∀ H₂ : Matrix spare columns F, (∀ B : Matrix rows spare F, χ (B * H₂) = 1) → H₂ *ᵥ y = 0 := by
  classical
  obtain ⟨ψ, primitive⟩ := exists_isPrimitive F
  let inRow (i : rows) : (columns → F) →+ Matrix rows columns F :=
    .mk' (fun v => of fun k j => if k = i then v j else 0) fun v w => by ext k j; by_cases h : k = i <;> simp [h]
  have inRow_apply (i v k j) : inRow i v k j = if k = i then v j else 0 := rfl
  obtain ⟨i, nontrivialRow⟩ : ∃ i, χ.compAddMonoidHom (inRow i) ≠ 1 := by
    by_contra! trivialRows
    refine nontrivial (eq_one_iff.2 fun M => ?_)
    rw [show M = ∑ i, inRow i (M i) by ext k j; simp [Matrix.sum_apply, inRow_apply], map_sum_eq_prod]
    exact Finset.prod_eq_one fun i _ => eq_one_iff.1 (trivialRows i) (M i)
  obtain ⟨y, (coefficients : ψ.dot y = _)⟩ := primitive.dot_bijective.2 (χ.compAddMonoidHom (inRow i))
  refine ⟨y, fun zero => nontrivialRow (by rw [← coefficients, zero, dot_zero]), fun H₂ constant => ?_⟩
  refine primitive.dot_eq_one_iff.1 (eq_one_iff.2 fun b => ?_)
  calc ψ.dot (H₂ *ᵥ y) b
    _ = ψ.dot y (b ᵥ* H₂) := by rw [dot_apply, dot_apply, dotProduct_comm, dotProduct_mulVec, dotProduct_comm]
    _ = χ ((of fun k r => if k = i then b r else 0) * H₂) := by
      rw [coefficients, compAddMonoidHom_apply]
      refine congrArg χ (Matrix.ext fun k j => ?_)
      by_cases h : k = i <;> simp [inRow_apply, Matrix.mul_apply, vecMul, dotProduct, h]
    _ = 1 := constant _

/-- So the mean of a nontrivial character on the matrices `B H₂` is zero, except for a fraction `q ^ (-r₊)` of the `H₂`. -/
theorem character_is_fooled {χ : AddChar (Matrix rows columns F) ℂ} (nontrivial : χ ≠ 1) :
    ((unif (Matrix spare columns F)).ex fun H₂ => ‖(law fun B : Matrix rows spare F => B * H₂).charFun χ‖ ^ 2)
      ≤ 1 / Fintype.card F ^ Fintype.card spare := by
  classical
  obtain ⟨y, nonzero, orthogonal⟩ := exists_orthogonal_row (spare := spare) nontrivial
  have rare : ((unif (Matrix spare columns F)).pr fun H₂ => H₂ *ᵥ y = 0) = 1 / Fintype.card F ^ Fintype.card spare := by
    rw [pr_eq_of_unif (law_mulVec nonzero)]
    simp
  rw [← rare, Law.pr_eq]
  refine Law.ex_mono _ fun H₂ => ?_
  let onB : AddChar (Matrix rows spare F) ℂ := χ.compAddMonoidHom (.mk' (· * H₂) fun _ _ => Matrix.add_mul ..)
  rw [show (law fun B : Matrix rows spare F => B * H₂).charFun χ = (unif _).charFun onB from rfl, charFun_unif]
  by_cases constant : onB = 1
  · simp [constant, orthogonal H₂ (eq_one_iff.1 constant)]
  · rw [ite_eq_right constant]
    split_ifs <;> simp

/-- **Lemma 6.1 (spare rows).** -/
theorem spare_rows : SpareRows := by
  intro F rows spare columns _ _ _ _ _ ψ
  classical
  let centred (M : Matrix rows columns F) : ℝ := ψ M - (unif _).ex ψ
  let shifts (H₂ : Matrix spare columns F) := law fun B : Matrix rows spare F => B * H₂
  let weight (χ : AddChar (Matrix rows columns F) ℂ) : ℝ := ‖coeff (fun M => (centred M : ℂ)) χ‖ ^ 2
  calc _
    _ = (unif _).ex fun H₂ => (unif _).ex fun H₁ => ((shifts H₂).ex fun a => centred (H₁ + a)) ^ 2 := by
      rw [Law.ex_comm]
      simp only [centred, shifts, ex_law, Law.ex_sub, Law.ex_const]
    _ = ∑ χ, ((unif _).ex fun H₂ => ‖(shifts H₂).charFun χ‖ ^ 2) * weight χ := by
      simp only [mean_square_of_shifts, Law.ex_sum, Law.ex_mul_const, weight]
    _ ≤ ∑ χ, 1 / Fintype.card F ^ Fintype.card spare * weight χ := Finset.sum_le_sum fun χ _ => by
      obtain rfl | nontrivial := eq_or_ne χ 1
      · have : weight 1 = 0 := by
          simp only [weight, coeff_one, Law.cex_ofReal]
          simp [centred, Law.ex_sub]
        rw [this, mul_zero, mul_zero]
      · exact mul_le_mul_of_nonneg_right (character_is_fooled nontrivial) (sq_nonneg _)
    _ = _ := by
      rw [← Finset.mul_sum, parseval, one_div, inv_mul_eq_div]
      simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      rfl

end OneInstance
