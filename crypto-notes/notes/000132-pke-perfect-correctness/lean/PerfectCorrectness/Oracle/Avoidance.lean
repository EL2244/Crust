import Shared.Probability.PMF

/-!
# Avoiding infinitely many rare events

We make infinitely many independent uniform choices. If each bad event is made rare by one of them, whatever the others are,
then by a union bound some outcome avoids all the events.
-/

namespace PerfectCorrectness.Separation
open Function MeasureTheory

/-- An event is rare if one coordinate makes it so, since that coordinate may be drawn last. -/
theorem infinitePi_le_of_update {ι : Type} [DecidableEq ι] {Ω : ι → Type} [∀ i, MeasurableSpace (Ω i)]
    (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)] {E : Set (∀ i, Ω i)} (hE : MeasurableSet E) (i : ι)
    {ε : ENNReal} (rare : ∀ ω, μ i (update ω i ⁻¹' E) ≤ ε) : Measure.infinitePi μ E ≤ ε := by
  have redraw : (((Measure.infinitePi μ).prod (μ i)).map fun p => update p.1 i p.2) = Measure.infinitePi μ := by
    refine Measure.eq_infinitePi μ fun s t ht => ?_
    have box : (fun p : (∀ i, Ω i) × Ω i => update p.1 i p.2) ⁻¹' Set.pi s t =
        Set.pi (s.erase i) t ×ˢ if i ∈ s then t i else Set.univ := by
      ext p
      simp [forall_update_iff _ fun j x => j ∈ s → x ∈ t j]
      tauto
    rw [Measure.map_apply measurable_update' (.pi s.countable_toSet fun j _ => ht j), box, Measure.prod_prod,
      Measure.infinitePi_pi μ fun j _ => ht j]
    split_ifs with hi
    exacts [s.prod_erase_mul _ hi, by simp [hi]]
  rw [← redraw, Measure.map_apply measurable_update' hE, Measure.prod_apply (measurable_update' hE)]
  exact (lintegral_mono rare).trans (by simp)

/-- Some choice avoids all the events `Bad ℓ`, if each depends on finitely many coordinates and is made rare by the
`ℓ`-th. -/
theorem exists_avoiding {Ω : ℕ → Type} [∀ ℓ, Finite (Ω ℓ)] [∀ ℓ, Nonempty (Ω ℓ)] (Bad : ℕ → (∀ ℓ, Ω ℓ) → Prop)
    (finite : ∀ ℓ, ∃ k, DependsOn (Bad ℓ) (Set.Iic k))
    (rare : ∀ ℓ ω, ((unif (Ω ℓ)).pr fun x => Bad ℓ (update ω ℓ x)) ≤ 1 / 2 ^ (ℓ + 2)) : ∃ ω, ∀ ℓ, ¬Bad ℓ ω := by
  let (ℓ : ℕ) : MeasurableSpace (Ω ℓ) := ⊤
  let μ := Measure.infinitePi fun ℓ => (unif (Ω ℓ)).toPMF.toMeasure
  have each (ℓ : ℕ) : μ {ω | Bad ℓ ω} ≤ .ofReal (1 / 2 / 2 / 2 ^ ℓ) := by
    obtain ⟨k, depends⟩ := finite ℓ
    obtain ⟨g, eq⟩ := dependsOn_iff_exists_comp.1 depends
    have measurable : Measurable (Bad ℓ) := eq ▸ (measurable_of_finite g).comp (by fun_prop)
    refine infinitePi_le_of_update _ measurable.setOf ℓ fun ω => ?_
    rw [← ofReal_measureReal, Law.toPMF_toMeasure_real]
    exact ENNReal.ofReal_le_ofReal ((rare ℓ ω).trans_eq (by ring))
  have union : μ (⋃ ℓ, {ω | Bad ℓ ω}) < 1 := calc
    _ ≤ ∑' ℓ : ℕ, ENNReal.ofReal (1 / 2 / 2 / 2 ^ ℓ) := (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum each)
    _ < 1 := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (summable_geometric_two' _), tsum_geometric_two']
      exact ENNReal.ofReal_lt_one.2 one_half_lt_one
  by_contra! always
  exact union.ne ((congrArg μ (Set.iUnion_eq_univ_iff.2 always)).trans measure_univ)

end PerfectCorrectness.Separation
