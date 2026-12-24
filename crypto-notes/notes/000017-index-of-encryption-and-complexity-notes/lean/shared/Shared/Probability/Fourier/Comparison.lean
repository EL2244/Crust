import Shared.Probability.Fourier.Abelian
import Shared.Probability.PMF

/-! # Complex means and Fourier coefficients in Mathlib's terms -/

noncomputable section

open MeasureTheory

/-- The complex mean is the Bochner integral. -/
theorem Law.integral_toPMF_complex {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] (μ : Law α)
    (φ : α → ℂ) : ∫ a, φ a ∂μ.toPMF.toMeasure = μ.cex φ := by
  have integrable : Integrable φ μ.toPMF.toMeasure := by
    rw [← PMF.restrict_toMeasure_support, support_toPMF]
    exact IntegrableOn.finset
  exact Complex.ext ((integral_re integrable).symm.trans (μ.integral_toPMF _))
    ((integral_im integrable).symm.trans (μ.integral_toPMF _))

/-- The Fourier coefficients are the coordinates in the basis of characters. -/
theorem AddChar.coeff_eq_repr {G : Type*} [AddCommGroup G] [Fintype G] (f : G → ℂ) (ψ : AddChar G ℂ) :
    coeff f ψ = (complexBasis G).repr f ψ := by
  have expansion : f = ∑ χ, coeff f χ • complexBasis G χ := funext fun x => by
    simpa only [Finset.sum_apply, Pi.smul_apply, complexBasis_apply, smul_eq_mul] using (sum_coeff_mul f x).symm
  conv_rhs => rw [expansion, Module.Basis.repr_sum_self]

/-- On `ℤ/N`, the discrete Fourier transform is the sum of which the Fourier coefficient is the mean. -/
theorem ZMod.dft_eq_mul_coeff {N : ℕ} [NeZero N] (f : ZMod N → ℂ) (k : ZMod N) :
    dft f k = N * AddChar.coeff f (stdAddChar.mulShift k) := by
  rw [dft_apply, AddChar.coeff, ZMod.card, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (NeZero.ne N))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [AddChar.map_neg_eq_conj, AddChar.mulShift_apply, smul_eq_mul, mul_comm j k, mul_comm]
