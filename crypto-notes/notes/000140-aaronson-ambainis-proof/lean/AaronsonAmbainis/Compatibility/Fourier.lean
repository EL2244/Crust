import AaronsonAmbainis.Basics.Uniform
import AaronsonAmbainis.Compatibility.Influences
import Shared.Probability.Fourier.Noise

/-!
# Norms, degrees and influences in Fourier terms

On the Boolean cube, the notions in which Austrin et al. state their conjecture are those of Proposition 9.3.
-/

noncomputable section
namespace AaronsonAmbainis.Compatibility
open Finset Function MeasureTheory
open ProductSpace (uniform)

variable {n d : ℕ} (f : (Fin n → Bool) → ℂ)

theorem fourierWeight_eq (S : Finset (Fin n)) :
    fourierWeight f S = Cube.coeff (fun x => (f x).re) S ^ 2 + Cube.coeff (fun x => (f x).im) S ^ 2 := by
  have sign (x : Fin n → Bool) : (∏ i ∈ S, if x i then -1 else 1 : ℂ) = (Cube.chi S x : ℝ) := by
    rw [Cube.chi, Complex.ofReal_prod]
    exact prod_congr rfl fun i _ => by cases x i <;> simp
  have size : (2 ^ n : ℂ) = (Fintype.card (Fin n → Bool) : ℝ) := by simp
  simp only [fourierWeight, norm_sq_eq, sign, size, Complex.div_ofReal_re, Complex.div_ofReal_im, Cube.coeff, ex_unif]
  simp

/-- Parseval's identity. -/
theorem sum_fourierWeight : ∑ S, fourierWeight f S = (uniform (Fin n) Bool).law.ex fun x => ‖f x‖ ^ 2 := by
  simp only [fourierWeight_eq, sum_add_distrib, Cube.parseval, norm_sq_eq, Law.ex_add, law_uniform]

/-- The influence of a bit is the Fourier weight of the sets that contain it. -/
theorem influence_eq_sum_fourierWeight (i : Fin n) :
    influence (Ω := uniform (Fin n) Bool) f i = ∑ S with i ∈ S, fourierWeight f S := by
  have real (a : (Fin n → Bool) → ℝ) : EfronStein.influence (fun _ => unif Bool) a i = Cube.influence a i := by
    rw [EfronStein.influence_eq_half, ← Law.ex_div_const, Cube.influence, unif_pi]
    refine Law.ex_congr _ fun x => ?_
    rw [BitType.ex_unif _ (x i), update_eq_self, Cube.flipAt_eq_update]
    ring
  rw [influence_eq_re_add_im]
  simp only [fourierWeight_eq, sum_add_distrib, ← Cube.influence_eq_sum, ← real]

/-- A function with no Fourier weight above level `d` has degree at most `d`. -/
theorem degree_of_fourierWeight (zero : ∀ S, d < S.card → fourierWeight f S = 0) :
    DegreeAtMost (Ω := uniform (Fin n) Bool) d f := by
  let term (S : Finset (Fin n)) (x : Fin n → Bool) : ℂ :=
    ⟨Cube.coeff (fun x => (f x).re) S * Cube.chi S x, Cube.coeff (fun x => (f x).im) S * Cube.chi S x⟩
  have inversion (x) : ∑ S, term S x = f x :=
    Complex.ext (by simp [term, Cube.sum_coeff_mul_chi]) (by simp [term, Cube.sum_coeff_mul_chi])
  refine .congr (.sum fun S _ => ?_) inversion
  rcases le_or_gt S.card d with small | large
  · exact .reads S small fun x z agree => by simp only [term, Cube.chi_congr agree]
  · have both := zero S large
    rw [fourierWeight_eq, sq, sq, mul_self_add_mul_self_eq_zero] at both
    simpa only [term, both.1, both.2, zero_mul] using .const _

variable {F : Measure ((Fin n → Bool) → ℂ)} {δ : ℝ}

theorem _root_.AaronsonAmbainis.HasSmallInfluences.isUnitPolynomial (h : HasSmallInfluences F d δ) (f)
    (hf : f ∈ F.support) : IsUnitPolynomial (Ω := uniform (Fin n) Bool) d f :=
  ⟨degree_of_fourierWeight f (h.degree f hf), (sum_fourierWeight f).symm.trans (h.norm f hf)⟩

/-- The influences are continuous and, on the support, at most one. So their integrals are true expectations. -/
theorem _root_.AaronsonAmbainis.HasSmallInfluences.integrable [IsProbabilityMeasure F] (h : HasSmallInfluences F d δ)
    (i : Fin n) : Integrable (fun f => ∑ S with i ∈ S, fourierWeight f S) F := by
  have continuous : Continuous fun f : (Fin n → Bool) → ℂ => ∑ S with i ∈ S, fourierWeight f S := by
    unfold fourierWeight
    fun_prop
  have nonneg (f : (Fin n → Bool) → ℂ) (S) : 0 ≤ fourierWeight f S := sq_nonneg _
  refine .of_bound continuous.aestronglyMeasurable 1 ?_
  filter_upwards [F.support_mem_ae] with f hf
  rw [Real.norm_of_nonneg (sum_nonneg fun S _ => nonneg f S), ← h.norm f hf]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun S _ _ => nonneg f S

theorem _root_.AaronsonAmbainis.HasSmallInfluences.influence_le [IsProbabilityMeasure F] (h : HasSmallInfluences F d δ)
    (i : Fin n) : Integrable (AaronsonAmbainis.influence (Ω := uniform (Fin n) Bool) · i) F ∧
      ∫ f, AaronsonAmbainis.influence (Ω := uniform (Fin n) Bool) f i ∂F ≤ δ := by
  simp only [influence_eq_sum_fourierWeight]
  exact ⟨h.integrable i, h.influence i⟩

end AaronsonAmbainis.Compatibility
