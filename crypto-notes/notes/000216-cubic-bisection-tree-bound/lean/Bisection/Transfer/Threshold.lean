import Bisection.Background.Gaussians

/-! # Trading many numbers for one (Section 3)

Erase the Gaussians in a set `S`. Given the others, an event has some probability, and we now let it happen if one
uniform threshold is below that probability. All events use the same threshold, so no two of them disagree more often
than before (`lintegral_settle_diff_le`). -/

noncomputable section

open Function MeasureTheory Classical

namespace Bisection

/-- The uniform law on (0, 1). -/
def uniform : Measure ℝ := volume.restrict (Set.Ioo 0 1)

instance : IsProbabilityMeasure uniform := ⟨by simp [uniform]⟩

/-- A uniform threshold separates the probabilities `a` and `b` only if it falls between them. -/
theorem uniform_between_le (a b : ℝ) : uniform {u | Int.fract u < a ∧ ¬Int.fract u < b} ≤ .ofReal (a - b) := by
  rw [uniform, Measure.restrict_apply' measurableSet_Ioo, ← Real.volume_Ico]
  refine measure_mono fun u ⟨between, unit⟩ => ?_
  rw [Set.mem_ofPred_eq, Int.fract_eq_self.2 ⟨unit.1.le, unit.2⟩] at between
  exact ⟨not_lt.1 between.2, between.1⟩

variable {ι κ : Type} (S : Set ι) (u : ℝ) {A B : Set (ι → ℝ)} {L : Set ι}

/-- The probability of `A`, given that the variables outside `S` have the values in `Z`. -/
def erased (A : Set (ι → ℝ)) (Z : ι → ℝ) : ℝ := (gaussians ι).real {Z' | S.piecewise Z' Z ∈ A}

/-- The event `A` after the variables in `S` are traded for the threshold `u`. A threshold almost surely lies in (0, 1).
We take its fractional part so that a probability of 0 or 1 decides the event for every `u`. -/
def settle (A : Set (ι → ℝ)) : Set (ι → ℝ) := {Z | Int.fract u < erased S A Z}

/-- After the trade, the erased variables are no longer read. -/
theorem dependsOn_settle (h : DependsOn (· ∈ A) L) : DependsOn (· ∈ settle S u A) (L \ S) := by
  intro Y Z same
  have agree (Z' : ι → ℝ) : (S.piecewise Z' Y ∈ A) = (S.piecewise Z' Z ∈ A) :=
    h fun i hi => ite_congr rfl (fun _ => rfl) fun out => same i ⟨hi, out⟩
  simp only [settle, erased, Set.mem_ofPred_eq, agree]

/-- An event that reads none of the erased variables stays as it is. -/
theorem settle_of_disjoint (h : DependsOn (· ∈ A) L) (apart : ∀ i ∈ L, i ∉ S) : settle S u A = A := by
  ext Z
  have agree (Z' : ι → ℝ) : (S.piecewise Z' Z ∈ A) = (Z ∈ A) := h fun i hi => ite_eq_right (apart i hi)
  by_cases holds : Z ∈ A <;> simp [settle, erased, agree, holds, Int.fract_lt_one]

/-- The trade does not depend on the names of the variables. -/
theorem settle_comp {e : κ → ι} (he : Injective e) {A : Set (κ → ℝ)} (hA : MeasurableSet A) :
    settle S u {Z | Z ∘ e ∈ A} = {Z | Z ∘ e ∈ settle (e ⁻¹' S) u A} := by
  have same (Z : ι → ℝ) : erased S {Z | Z ∘ e ∈ A} Z = erased (e ⁻¹' S) A (Z ∘ e) :=
    gaussians_real_comp he (measurable_prodMk_left (x := Z ∘ e) (measurable_piecewise (e ⁻¹' S) hA))
  simp only [settle, same, Set.mem_ofPred_eq]

/-- The trade is measurable, jointly in a parameter on which the event and the threshold depend. -/
theorem measurableSet_settle {X : Type} [MeasurableSpace X] {u : X → ℝ} {A : X → Set (ι → ℝ)} (hu : Measurable u)
    (hA : MeasurableSet {p : X × (ι → ℝ) | p.2 ∈ A p.1}) :
    MeasurableSet {p : X × (ι → ℝ) | p.2 ∈ settle S (u p.1) (A p.1)} := by
  have redraw : Measurable fun q : (X × (ι → ℝ)) × (ι → ℝ) => (q.1.1, S.piecewise q.2 q.1.2) :=
    measurable_fst.fst.prodMk ((measurable_piecewise S).fun_comp (measurable_fst.snd.prodMk measurable_snd))
  exact ((hu.fun_comp measurable_fst).fract.lt
    (measurable_measure_prodMk_left (ν := gaussians ι) (redraw hA)).ennreal_toReal).setOf

/-- **The monotone coupling.** If `A` and `B` have the probabilities `a` and `b` given the remaining variables, then `A`
happened without `B` with probability at least `a - b`. After the trade, it does so no more often than that. -/
theorem lintegral_settle_diff_le (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ∫⁻ u, gaussians ι (settle S u A \ settle S u B) ∂uniform ≤ gaussians ι (A \ B) := by
  have joint := (measurableSet_settle S (A := fun _ => A) measurable_id' (measurable_snd hA)).diff
    (measurableSet_settle S (A := fun _ => B) measurable_id' (measurable_snd hB))
  have gap (Z : ι → ℝ) : erased S A Z - erased S B Z ≤ erased S (A \ B) Z := le_measureReal_sdiff
  calc ∫⁻ u, gaussians ι (settle S u A \ settle S u B) ∂uniform
      = ∫⁻ Z, uniform {u | Int.fract u < erased S A Z ∧ ¬Int.fract u < erased S B Z} ∂gaussians ι :=
        (Measure.prod_apply joint).symm.trans (Measure.prod_apply_symm joint)
    _ ≤ ∫⁻ Z, gaussians ι {Z' | S.piecewise Z' Z ∈ A \ B} ∂gaussians ι := lintegral_mono fun Z =>
      (uniform_between_le _ _).trans ((ENNReal.ofReal_le_ofReal (gap Z)).trans_eq ofReal_measureReal)
    _ = gaussians ι (A \ B) := by
      conv_rhs => rw [← gaussians_map_piecewise S, Measure.map_apply (measurable_piecewise S) (hA.diff hB)]
      exact (Measure.prod_apply (measurable_piecewise S (hA.diff hB))).symm

end Bisection
