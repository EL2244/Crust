import Mathlib

/-!
# Poisson summation over a lattice

The sum of the translates of a function by a lattice is a function on a torus. Its Fourier coefficients are the values
of the Fourier transform on the dual lattice, and the formula is its Fourier series at the origin.
-/

noncomputable section

namespace PolynomialFactoring

open Module MeasureTheory UnitAddTorus ZLattice ZSpan
open scoped Real FourierTransform RealInnerProductSpace

variable {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The vectors whose inner products with the lattice are integers. -/
def dualLattice (L : Submodule ℤ E) : Submodule ℤ E := LinearMap.BilinForm.dualSubmodule (innerₗ E) L

theorem nondegenerate_inner : LinearMap.BilinForm.Nondegenerate (innerₗ E) :=
  ⟨fun x h => inner_self_eq_zero.1 (h x), fun x h => inner_self_eq_zero.1 (h x)⟩

/-- The coordinates of a vector, modulo one. -/
def toTorus (b : Basis ι ℝ E) (x : E) : UnitAddTorus ι := fun i => b.repr x i

/-- A continuous periodic function is a continuous function on the torus. -/
theorem exists_on_torus [Fintype ι] (b : Basis ι ℝ E) {g : E → ℂ} (cont : Continuous g)
    (periodic : ∀ v ∈ Submodule.span ℤ (Set.range b), ∀ x, g (v + x) = g x) :
    ∃ G : C(UnitAddTorus ι, ℂ), ∀ x, G (toTorus b x) = g x := by
  have quotient : IsOpenQuotientMap (toTorus b) :=
    (IsOpenQuotientMap.piMap fun _ => QuotientAddGroup.isOpenQuotientMap_mk).comp
      b.equivFunL.toHomeomorph.isOpenQuotientMap
  obtain ⟨G, rfl⟩ := (Function.factorsThrough_iff (f := toTorus b) g).1 fun x y eq => by
    rw [← periodic (x - y) ((b.mem_span_iff_repr_mem ℤ _).2 fun i => ?_) y, sub_add_cancel]
    obtain ⟨k, hk⟩ := QuotientAddGroup.eq_iff_sub_mem.1 (congrFun eq i)
    exact ⟨k, by simpa using hk⟩
  exact ⟨⟨G, quotient.continuous_comp_iff.1 cont⟩, fun _ => rfl⟩

variable [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]

theorem dualLattice_eq_span [Fintype ι] [DecidableEq ι] (b : Basis ι ℤ L) : dualLattice L =
    .span ℤ (Set.range (LinearMap.BilinForm.dualBasis _ nondegenerate_inner (b.ofZLatticeBasis ℝ))) := by
  rw [← LinearMap.BilinForm.dualSubmodule_span_of_basis, b.ofZLatticeBasis_span ℝ, dualLattice]

instance : DiscreteTopology (dualLattice L) := by
  rw [dualLattice_eq_span L (finBasis ℤ L)]
  infer_instance

/-- The characters of the torus are the waves whose frequencies lie in the dual lattice. -/
theorem exists_frequencies [Fintype ι] (b : Basis ι ℤ L) : ∃ m : dualLattice L ≃ (ι → ℤ), ∀ w x,
    mFourier (-m w) (toTorus (b.ofZLatticeBasis ℝ) x) = 𝐞 (-⟪x, (w : E)⟫) := by
  classical
  rw [dualLattice_eq_span L b]
  generalize b.ofZLatticeBasis ℝ = c
  let dual := (LinearMap.BilinForm.dualBasis _ nondegenerate_inner c).restrictScalars ℤ
  refine ⟨dual.equivFun.toEquiv, fun w x => ?_⟩
  have coordinate (i : ι) : ⟪c i, (w : E)⟫ = dual.equivFun.toEquiv w i := by
    rw [real_inner_comm]
    exact ((Basis.restrictScalars_repr_apply ℤ _ w i).trans (LinearMap.BilinForm.dualBasis_repr_apply ..)).symm
  conv_rhs => rw [← c.sum_repr x, sum_inner, ← Finset.sum_neg_distrib, Real.fourierChar_apply, Finset.mul_sum,
    Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  refine Finset.prod_congr rfl fun i _ => fourier_coe_apply.trans (congrArg _ ?_)
  rw [real_inner_smul_left, coordinate, Pi.neg_apply]
  push_cast
  ring

variable [MeasurableSpace E] [BorelSpace E]

/-- In coordinates, the fundamental domain of a lattice is the unit cube. -/
theorem integral_fundamentalDomain [Fintype ι] (b : Basis ι ℤ L) (g : (ι → ℝ) → ℂ) :
    ∫ x in fundamentalDomain (b.ofZLatticeBasis ℝ), g ((b.ofZLatticeBasis ℝ).repr x) =
      covolume L * ∫ y in {y : ι → ℝ | ∀ i, y i ∈ Set.Ioc 0 1}, g y := by
  let e := (b.ofZLatticeBasis ℝ).equivFunL.toHomeomorph.toMeasurableEquiv
  have pos := covolume_pos L volume
  have scale : volume.map e = ENNReal.ofReal (covolume L) • volume := Measure.ext fun s hs => by
    have : volume (e '' (e ⁻¹' s)) = _ := volume_image_eq_volume_div_covolume' L b (e.measurable hs).nullMeasurableSet
    rw [e.image_preimage] at this
    rw [e.map_apply, Measure.smul_apply, this, smul_eq_mul, ENNReal.mul_div_cancel (by positivity) (by finiteness)]
  have cube : {y : ι → ℝ | ∀ i, y i ∈ Set.Ioc 0 1} =ᵐ[volume] {y : ι → ℝ | ∀ i, y i ∈ Set.Ico 0 1} := by
    simp only [← Set.mem_univ_pi]
    exact Measure.univ_pi_Ioc_ae_eq_Icc.trans Measure.univ_pi_Ico_ae_eq_Icc.symm
  have := setIntegral_map_equiv (μ := volume) e g {y | ∀ i, y i ∈ Set.Ico 0 1}
  rw [scale, Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_ofReal pos.le, Complex.real_smul,
    ← setIntegral_congr_set cube] at this
  exact this.symm

/-- The translates of the fundamental domain tile the space. -/
theorem integral_tsum_translates [Fintype ι] (b : Basis ι ℤ L) {f : E → ℂ} (cont : Continuous f) (int : Integrable f) :
    ∫ x in fundamentalDomain (b.ofZLatticeBasis ℝ), ∑' v : L, f (v + x) = ∫ x, f x := by
  have : MeasurableVAdd L E := inferInstanceAs (MeasurableVAdd L.toAddSubgroup E)
  have : VAddInvariantMeasure L E volume := inferInstanceAs (VAddInvariantMeasure L.toAddSubgroup E volume)
  have tiles := ZLattice.isAddFundamentalDomain b volume
  rw [tiles.integral_eq_tsum'' f int]
  exact integral_tsum (fun v => Continuous.aestronglyMeasurable (by fun_prop))
    ((tiles.lintegral_eq_tsum'' (‖f ·‖ₑ)).symm.trans_ne int.2.ne)

/-- **The Poisson summation formula.** -/
theorem tsum_fourier_dualLattice {f : E → ℂ} (cont : Continuous f) (int : Integrable f)
    (translates : Continuous fun x => ∑' v : L, f (v + x)) (summable : Summable fun w : dualLattice L => 𝓕 f w) :
    ∑' w : dualLattice L, 𝓕 f w = covolume L * ∑' v : L, f v := by
  let b := finBasis ℤ L
  have ne : ((covolume L : ℝ) : ℂ) ≠ 0 := mod_cast covolume_ne_zero L volume
  obtain ⟨G, hG⟩ := exists_on_torus (b.ofZLatticeBasis ℝ) translates fun u hu x => by
    rw [b.ofZLatticeBasis_span ℝ] at hu
    simpa [add_assoc] using (Equiv.addRight (⟨u, hu⟩ : L)).tsum_eq fun v => f (v + x)
  obtain ⟨m, wave⟩ := exists_frequencies L b
  have coefficient (w : dualLattice L) : mFourierCoeff G (m w) = 𝓕 f w / (covolume L : ℝ) := by
    rw [eq_div_iff ne, mul_comm, mFourierCoeff_eq_integral _ _ fun _ => 0, zero_add, ← integral_fundamentalDomain L b,
      Real.fourier_eq, ← integral_tsum_translates L b (by fun_prop) ((Real.fourierIntegral_convergent_iff _).2 int)]
    congr 1 with x
    refine (congrArg₂ (· * ·) (wave w x) (hG x)).trans (tsum_mul_left.symm.trans (tsum_congr fun v => ?_))
    obtain ⟨k, hk : (k : ℝ) = ⟪(w : E), v⟫⟩ := Submodule.mem_one.1 (w.2 v v.2)
    have one : 𝐞 (k : ℝ) = 1 := Circle.exp_two_pi_mul_int k
    rw [inner_add_left, real_inner_comm (w : E) v, ← hk, neg_add, AddChar.map_add_eq_mul,
      AddChar.map_neg_eq_inv _ (k : ℝ), one, inv_one, one_mul, Circle.smul_def, smul_eq_mul]
  have series := m.hasSum_iff.2 <| hasSum_mFourier_series_apply_of_summable (f := G)
    (m.summable_iff.1 ((summable.div_const _).congr fun w => (coefficient w).symm)) (toTorus (b.ofZLatticeBasis ℝ) 0)
  have origin (n) : mFourier n (toTorus (b.ofZLatticeBasis ℝ) 0) = 1 := by simp [mFourier, toTorus]
  simp only [Function.comp_def, coefficient, origin, hG, add_zero, smul_eq_mul, mul_one] at series
  rw [← series.tsum_eq, tsum_div_const, mul_div_cancel₀ _ ne]

end PolynomialFactoring
