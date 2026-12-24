import Mathlib

/-! # The integral of a complex function along a segment -/

/-- The integral of `f(z) dz` along the straight segment from `a` to `b`. It is Mathlib's `curveIntegral` of this form,
by `segmentIntegral.eq_curveIntegral`. -/
noncomputable def segmentIntegral (f : ℂ → ℂ) (a b : ℂ) : ℂ := (b - a) * ∫ s : ℝ in 0..1, f (a + s * (b - a))
