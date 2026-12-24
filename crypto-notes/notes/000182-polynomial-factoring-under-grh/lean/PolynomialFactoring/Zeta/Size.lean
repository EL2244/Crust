import Mathlib

/-! # The size of a number field -/

namespace PolynomialFactoring

open Module NumberField

variable (K : Type) [Field K] [NumberField K]

/-- All estimates are polynomial in the degree and the logarithm of the discriminant. The extra `1` lets a power of this
size absorb any constant. -/
noncomputable def fieldSize : ℝ := finrank ℚ K + Real.log |(discr K : ℝ)| + 1

theorem log_discr_nonneg : 0 ≤ Real.log |(discr K : ℝ)| := by
  rw [Real.log_abs]
  exact Real.log_intCast_nonneg _

theorem finrank_le_fieldSize : finrank ℚ K ≤ fieldSize K := by
  unfold fieldSize
  linarith [log_discr_nonneg K]

theorem two_le_fieldSize : 2 ≤ fieldSize K := by
  have : (1 : ℝ) ≤ finrank ℚ K := Nat.one_le_cast.2 finrank_pos
  unfold fieldSize
  linarith [log_discr_nonneg K]

end PolynomialFactoring
