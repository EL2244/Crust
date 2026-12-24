import ConcreteGap.Cut.Gaussian.Heat

/-!
# Monotone functions are continuous almost everywhere

The points where a monotone function lies between two rationals form an order-connected set, and the boundary of such a set has
no volume. Away from these countably many boundaries the function is continuous.
-/

namespace ConcreteGap.Gaussian
open MeasureTheory

variable {ι : Type*} [Fintype ι] {F : (ι → ℝ) → ℝ}

/-- The Gaussian density is at most one. -/
theorem stdGaussian_le_volume : stdGaussian ι ≤ volume := fun s => by
  have line : stdNormal ≤ volume := stdNormal_eq_withDensity.trans_le <| (withDensity_mono (g := 1)
    (.of_forall fun x => ENNReal.ofReal_le_one.2 (by linarith [normalPDF_le_half x]))).trans_eq withDensity_one
  have boxes : (stdGaussian ι).toOuterMeasure ≤ .pi fun _ => (volume : Measure ℝ).toOuterMeasure :=
    OuterMeasure.le_pi.2 fun t _ => (Measure.pi_pi (fun _ => stdNormal) t).trans_le (Finset.prod_le_prod fun i _ => line (t i))
  rw [volume_pi, Measure.pi_def]
  exact (boxes s).trans (le_toMeasure_apply _ _ s)

/-- **A monotone function is continuous almost everywhere.** -/
theorem ae_continuousAt_of_monotone (mono : Monotone F) : ∀ᵐ z ∂stdGaussian ι, ContinuousAt F z := by
  have null (p q : ℚ) : ∀ᵐ z ∂stdGaussian ι, z ∉ frontier (F ⁻¹' Set.Ioo p q) :=
    ae_mono stdGaussian_le_volume (compl_mem_ae_iff.2 (Set.ordConnected_Ioo.preimage_mono mono).null_frontier)
  filter_upwards [ae_all_iff.2 fun p => ae_all_iff.2 (null p)] with z away
  refine (nhds_basis_Ioo (F z)).tendsto_right_iff.2 fun _ ⟨lower, upper⟩ => ?_
  obtain ⟨p, lower, below⟩ := exists_rat_btwn lower
  obtain ⟨q, above, upper⟩ := exists_rat_btwn upper
  have inside := (mem_interior_iff_notMem_frontier (s := F ⁻¹' Set.Ioo p q) ⟨below, above⟩).2 (away p q)
  filter_upwards [mem_interior_iff_mem_nhds.1 inside] with y near using ⟨lower.trans near.1, near.2.trans upper⟩

end ConcreteGap.Gaussian
