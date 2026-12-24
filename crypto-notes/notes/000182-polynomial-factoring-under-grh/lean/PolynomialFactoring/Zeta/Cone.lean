import PolynomialFactoring.Zeta.Theta

/-!
# Integrating over the fundamental cone

The translates of the cone by units cover Minkowski space, once for each root of unity. On the cone the values of the
norm are spread uniformly.
-/

namespace PolynomialFactoring

open MeasureTheory Module NumberField NumberField.mixedEmbedding NumberField.Units fundamentalCone
open scoped Classical ENNReal

variable {K : Type} [Field K] [NumberField K] {a : mixedSpace K} {φ : mixedSpace K → ℝ≥0∞}

instance countable_ringOfIntegers : Countable (𝓞 K) := (RingOfIntegers.basis K).repr.injective.countable

theorem lintegral_comp_mul (ha : mixedEmbedding.norm a ≠ 0) (hφ : Measurable φ) :
    ∫⁻ x, φ (a * x) = .ofReal (mixedEmbedding.norm a)⁻¹ * ∫⁻ x, φ x := by
  have := lintegral_map (μ := volume) hφ (LinearMap.mulRight ℝ a).continuous_of_finiteDimensional.measurable
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume (abs_ne_zero.1 ((abs_det_mulRight a).trans_ne ha)),
    abs_inv, abs_det_mulRight, lintegral_smul_measure] at this
  simpa only [LinearMap.mulRight_apply, mul_comm _ a, smul_eq_mul] using this.symm

/-- The units that move a point into the cone are a coset of the roots of unity. -/
theorem tsum_unit_smul_mem_cone (ha : mixedEmbedding.norm a ≠ 0) (c : ℝ≥0∞) :
    ∑' u : (𝓞 K)ˣ, (if u • a ∈ fundamentalCone K then c else 0) = torsionOrder K * c := by
  obtain ⟨v, hv⟩ := exists_unit_smul_mem ha
  rw [← (Equiv.mulRight v).tsum_eq]
  simpa [Set.indicator_apply, mul_smul, unit_smul_mem_iff_mem_torsion hv, -unitSMul_smul, ENat.card_eq_coe_natCard,
    torsionOrder] using (tsum_subtype (torsion K : Set (𝓞 K)ˣ) fun _ => c).symm

theorem tsum_lintegral_cone (hφ : Measurable φ) (zero : ∀ x, mixedEmbedding.norm x = 0 → φ x = 0) :
    ∑' u : (𝓞 K)ˣ, ∫⁻ x in fundamentalCone K, φ (u • x) = torsionOrder K * ∫⁻ x, φ x := by
  have : Countable (𝓞 K)ˣ := Units.val_injective.countable
  have cone := measurableSet_fundamentalCone K
  have acts (u : (𝓞 K)ˣ) : Measurable fun x : mixedSpace K => u • x := measurable_const_mul (mixedEmbedding K u)
  have move (u : (𝓞 K)ˣ) :
      ∫⁻ x in fundamentalCone K, φ (u⁻¹ • x) = ∫⁻ x, if u • x ∈ fundamentalCone K then φ x else 0 := by
    have := lintegral_comp_mul ((norm_unit u).trans_ne one_ne_zero) ((hφ.comp (acts u⁻¹)).indicator cone)
    rw [norm_unit, inv_one, ENNReal.ofReal_one, one_mul, lintegral_indicator cone] at this
    simpa only [← unitSMul_smul, Set.indicator_apply, Function.comp_apply, inv_smul_smul] using this.symm
  rw [← (Equiv.inv _).tsum_eq]
  simp only [Equiv.inv_apply, move]
  rw [← lintegral_tsum fun u => by exact (hφ.ite (acts u cone) measurable_const).aemeasurable,
    ← lintegral_const_mul _ hφ]
  refine lintegral_congr fun x => ?_
  by_cases hx : mixedEmbedding.norm x = 0
  · simp [zero x hx]
  · exact tsum_unit_smul_mem_cone hx _

variable (K) in
theorem exists_volume_cone_le : ∃ κ > 0, ∀ t : ℝ,
    volume.restrict (fundamentalCone K) {x | mixedEmbedding.norm x ≤ t} = .ofReal (κ * t) := by
  have finite : volume (normLeOne K) ≠ ⊤ := (isBounded_normLeOne K).measure_lt_top.ne
  refine ⟨(volume (normLeOne K)).toReal, ENNReal.toReal_pos ?_ finite, fun t => ?_⟩
  · simp [volume_normLeOne K, regulator_pos, NNReal.pi_ne_zero]
  rw [Measure.restrict_apply' (measurableSet_fundamentalCone K), ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal finite]
  obtain le | pos := le_or_gt t 0
  · rw [ENNReal.ofReal_of_nonpos le, mul_zero]
    exact measure_mono_null (fun x hx => (norm_pos_of_mem hx.2).not_ge (le_trans hx.1 le)) measure_empty
  obtain ⟨r, hr, rfl⟩ : ∃ r : ℝ, 0 < r ∧ r ^ finrank ℚ K = t :=
    ⟨_, Real.rpow_pos_of_pos pos _, Real.rpow_inv_natCast_pow pos.le finrank_pos.ne'⟩
  have scaled : {x | mixedEmbedding.norm x ≤ r ^ finrank ℚ K} ∩ fundamentalCone K = (r⁻¹ • ·) ⁻¹' normLeOne K := by
    ext x
    rw [Set.mem_preimage, mem_normLeOne, smul_mem_iff_mem (inv_ne_zero hr.ne'), mixedEmbedding.norm_smul,
      abs_of_pos (inv_pos.2 hr), inv_pow, inv_mul_le_one₀ pos]
    exact and_comm
  rw [scaled, Measure.addHaar_preimage_smul _ (inv_ne_zero hr.ne'), mixedEmbedding.finrank, inv_pow, inv_inv,
    abs_of_pos pos, mul_comm]

end PolynomialFactoring
