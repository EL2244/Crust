import Shared.ComplexAnalysis.Definitions
import Shared.LinearAlgebra.Derivative

/-! # Complex derivatives along the real axis

The real part is Mathlib's `HasDerivAt.real_of_complex`. Here are the imaginary part and the logarithm of the modulus. -/

open Filter Topology

variable {f : ℂ → ℂ} {f' : ℂ} {x : ℝ}

theorem Complex.tendsto_ofReal_nhdsNE (x : ℝ) : Tendsto (fun y : ℝ => (y : ℂ)) (𝓝[≠] x) (𝓝[≠] (x : ℂ)) :=
  tendsto_nhdsWithin_iff.2 ⟨tendsto_nhdsWithin_of_tendsto_nhds (Complex.continuous_ofReal.tendsto x),
    eventually_nhdsWithin_of_forall fun _ hy h => hy (Complex.ofReal_injective h)⟩

theorem HasDerivAt.im_of_complex (h : HasDerivAt f f' x) : HasDerivAt (fun y : ℝ => (f y).im) f'.im x := by
  simpa using (h.const_mul (-Complex.I)).real_of_complex

/-- The derivative of `log |f|` along the real axis. -/
theorem HasDerivAt.log_norm (hf : HasDerivAt f f' x) (ne : f x ≠ 0) :
    HasDerivAt (fun y : ℝ => Real.log ‖f y‖) (f' / f x).re x := by
  have h := ((hf.div_const (f x)).clog (by rw [div_self ne]; exact Complex.one_mem_slitPlane)).real_of_complex.add_const
    (Real.log ‖f x‖)
  refine (h.congr_of_eventuallyEq ?_).congr_deriv (by rw [div_self ne, div_one])
  filter_upwards [(hf.continuousAt.tendsto.comp (Complex.continuous_ofReal.tendsto x)).eventually_ne ne] with y hy
  rw [Complex.log_re, norm_div, Real.log_div (x := ‖f y‖) (norm_ne_zero_iff.2 hy) (norm_ne_zero_iff.2 ne), sub_add_cancel]
