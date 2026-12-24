import MatrixMortality.Definitions

/-! # Affine maps among the Möbius transformations -/

namespace MatrixMortality

variable {W : GL (Fin 2) ℚ} {a b c d : ℚ} {ha : a ≠ 0} {hc : c ≠ 0}

/-- The matrix of the affine map `x ↦ a x + b`. -/
def affine (a b : ℚ) (ha : a ≠ 0) : GL (Fin 2) ℚ := .mkOfDetNeZero !![a, b; 0, 1] (by simpa)

@[simp] theorem val_affine : (affine a b ha).val = !![a, b; 0, 1] := rfl

theorem affine_one : affine 1 0 one_ne_zero = 1 := Units.ext Matrix.one_fin_two.symm

theorem affine_mul : affine a b ha * affine c d hc = affine (a * c) (a * d + b) (mul_ne_zero ha hc) :=
  Units.ext (by simp)

theorem affine_smul (x : ℚ) : affine a b ha • (x : OnePoint ℚ) = (a * x + b : ℚ) := by
  simp [OnePoint.smul_some_eq_ite]

/-- The point 0 of the projective line. -/
abbrev origin : OnePoint ℚ := (0 : ℚ)

/-- A Möbius transformation fixes 0 if and only if its upper right entry is zero. -/
theorem fixes_origin_iff : W • origin = origin ↔ W 0 1 = 0 := by
  rw [← W.fixpointPolynomial_aeval_eq_zero_iff]
  simp [Matrix.GeneralLinearGroup.fixpointPolynomial]

end MatrixMortality
