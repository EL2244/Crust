import Mathlib

/-! # Squared lengths and orthogonal projections in a real inner product space -/

open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace AESIndependence

theorem sq_norm_smul (c : ℝ) (f : E) : ‖c • f‖ ^ 2 = c ^ 2 * ‖f‖ ^ 2 := by
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

theorem sq_inner_le (f g : E) : ⟪f, g⟫ ^ 2 ≤ ‖f‖ ^ 2 * ‖g‖ ^ 2 := by
  simpa only [real_inner_self_eq_norm_sq, sq] using real_inner_mul_inner_self_le f g

end AESIndependence

namespace LinearMap.IsSymmetricProjection

variable {P : E →ₗ[ℝ] E} (hP : P.IsSymmetricProjection)
include hP

theorem idem (f : E) : P (P f) = P f := LinearMap.congr_fun hP.isIdempotentElem f

theorem inner_self (f : E) : ⟪f, P f⟫ = ‖P f‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, hP.isSymmetric, hP.idem]

theorem inner_sub (f g : E) : ⟪P f, g - P g⟫ = 0 := by
  rw [hP.isSymmetric, map_sub, hP.idem, sub_self, inner_zero_right]

/-- Pythagoras. -/
theorem sq_norm_sub (f : E) : ‖f - P f‖ ^ 2 = ‖f‖ ^ 2 - ‖P f‖ ^ 2 := by
  rw [norm_sub_sq_real, hP.inner_self]; ring

theorem sq_norm_le (f : E) : ‖P f‖ ^ 2 ≤ ‖f‖ ^ 2 := by
  linarith [hP.sq_norm_sub f, sq_nonneg ‖f - P f‖]

theorem norm_le (f : E) : ‖P f‖ ≤ ‖f‖ := le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg f) (hP.sq_norm_le f)

theorem compl : (1 - P).IsSymmetricProjection := ⟨hP.isIdempotentElem.one_sub, IsSymmetric.id.sub hP.isSymmetric⟩

end LinearMap.IsSymmetricProjection
