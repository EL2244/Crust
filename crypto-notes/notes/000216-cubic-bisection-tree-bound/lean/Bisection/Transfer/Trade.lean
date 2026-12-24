import Bisection.Transfer.Threshold
import Shared.Probability.Measure.Pi

/-! # One trade for each vertex

A map `π` divides the Gaussians among the elements of a finite set `W`, which will be the vertices of a graph. We trade
the Gaussians of each `w` for a threshold `U w`, one `w` after another. This turns an event `A` in the Gaussians into an
event `trade π A` in the thresholds, which

* has the same probability (`uniforms_trade`),
* disagrees with another traded event no more often than before (`uniforms_trade_diff_le`),
* reads only the thresholds whose Gaussians `A` read (`dependsOn_trade`), and
* does not depend on the names of the Gaussians (`trade_comp`). -/

noncomputable section

open Function MeasureTheory

namespace Bisection

variable {ι κ W : Type} (π : ι → W) {A B : Set (ι → ℝ)} {L : Set ι}

/-- The event `A` after the trades for the elements of a list, which names the last trade first. These are the
functions `f_i` in the proof of Lemma 6.2. -/
def settleAll (U : W → ℝ) (A : Set (ι → ℝ)) : List W → Set (ι → ℝ)
  | [] => A
  | w :: done => settle (π ⁻¹' {w}) (U w) (settleAll U A done)

theorem dependsOn_settleAll (U : W → ℝ) (h : DependsOn (· ∈ A) L) :
    ∀ done, DependsOn (· ∈ settleAll π U A done) {i | i ∈ L ∧ π i ∉ done}
  | [] => h.mono fun _ hi => ⟨hi, List.not_mem_nil⟩
  | _ :: done => (dependsOn_settle _ _ (dependsOn_settleAll U h done)).mono fun _ hi =>
    ⟨hi.1.1, List.not_mem_cons_of_ne_of_not_mem hi.2 hi.1.2⟩

/-- A threshold matters only if it has replaced a variable that `A` reads. -/
theorem settleAll_congr {U U' : W → ℝ} (h : DependsOn (· ∈ A) L) {done : List W}
    (same : ∀ w ∈ done, w ∈ π '' L → U w = U' w) : settleAll π U A done = settleAll π U' A done := by
  induction done with
  | nil => rfl
  | cons w done ih =>
    rw [settleAll, settleAll, ih fun w' hw' => same w' (List.mem_cons_of_mem _ hw')]
    by_cases read : w ∈ π '' L
    · rw [same w List.mem_cons_self read]
    · have unchanged (u : ℝ) := settle_of_disjoint (π ⁻¹' {w}) u (dependsOn_settleAll π U' h done)
        fun i hi above => read ⟨i, hi.1, above⟩
      rw [unchanged, unchanged]

theorem measurableSet_settleAll (hA : MeasurableSet A) :
    ∀ done, MeasurableSet {p : (W → ℝ) × (ι → ℝ) | p.2 ∈ settleAll π p.1 A done}
  | [] => measurable_snd hA
  | w :: done => measurableSet_settle _ (A := (settleAll π · A done)) (measurable_pi_apply w)
    (measurableSet_settleAll hA done)

theorem settleAll_comp (U : W → ℝ) {e : κ → ι} (he : Injective e) {A : Set (κ → ℝ)} (hA : MeasurableSet A) :
    ∀ done, settleAll π U {Z | Z ∘ e ∈ A} done = {Z | Z ∘ e ∈ settleAll (π ∘ e) U A done}
  | [] => rfl
  | w :: done => by
    rw [settleAll, settleAll_comp U he hA done]
    exact settle_comp _ _ he (measurable_prodMk_left (x := U) (measurableSet_settleAll (π ∘ e) hA done))

variable [Fintype W]

instance : IsProbabilityMeasure (uniforms W) := inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ => uniform))

/-- Each trade uses a new threshold, so the monotone coupling applies to it with the earlier thresholds held fixed. -/
theorem lintegral_settleAll_diff_le (hA : MeasurableSet A) (hB : MeasurableSet B) {done : List W}
    (once : done.Nodup) :
    ∫⁻ U, gaussians ι (settleAll π U A done \ settleAll π U B done) ∂uniforms W ≤ gaussians ι (A \ B) := by
  classical
  induction done with
  | nil => simp [settleAll]
  | cons w done ih =>
    obtain ⟨new, once⟩ := List.nodup_cons.1 once
    have earlier (C : Set (ι → ℝ)) (U : W → ℝ) (u : ℝ) : settleAll π (update U w u) C done = settleAll π U C done :=
      settleAll_congr π (dependsOn_univ _) fun w' hw' _ => update_of_ne (ne_of_mem_of_not_mem hw' new) ..
    have measurable : Measurable fun U => gaussians ι (settleAll π U A (w :: done) \ settleAll π U B (w :: done)) :=
      measurable_measure_prodMk_left (ν := gaussians ι)
        ((measurableSet_settleAll π hA (w :: done)).diff (measurableSet_settleAll π hB (w :: done)))
    refine le_trans ?_ (ih once)
    conv_lhs => rw [show uniforms W = _ from (Measure.pi_map_update (fun _ => uniform) w).symm,
      lintegral_map measurable measurable_update', lintegral_prod _ (measurable.fun_comp measurable_update').aemeasurable]
    refine lintegral_mono fun U => ?_
    simp only [settleAll, earlier, update_self]
    exact lintegral_settle_diff_le _ (measurable_prodMk_left (x := U) (measurableSet_settleAll π hA done))
      (measurable_prodMk_left (x := U) (measurableSet_settleAll π hB done))

/-- The event `A` after all trades. It reads no Gaussian any more, so we may set them all to 0. -/
def trade (A : Set (ι → ℝ)) : Set (W → ℝ) := {U | 0 ∈ settleAll π U A Finset.univ.toList}

theorem measurableSet_trade (hA : MeasurableSet A) : MeasurableSet (trade π A) :=
  measurable_prodMk_right (y := 0) (measurableSet_settleAll π hA _)

/-- A traded event reads only the thresholds that have replaced its variables. -/
theorem dependsOn_trade (h : DependsOn (· ∈ A) L) : DependsOn (· ∈ trade π A) (π '' L) :=
  fun _ _ same => congrArg (0 ∈ ·) (settleAll_congr π h fun w _ => same w)

/-- The trades do not depend on the names of the variables. In particular, a permutation `e` of the variables with
`π ∘ e = π` does not change a traded event. -/
theorem trade_comp {e : κ → ι} (he : Injective e) {A : Set (κ → ℝ)} (hA : MeasurableSet A) :
    trade π {Z | Z ∘ e ∈ A} = trade (π ∘ e) A := by
  simp only [trade, settleAll_comp π _ he hA]
  rfl

/-- The certain event and the impossible one stay as they are. -/
theorem trade_const (p : Prop) : trade π {_Z | p} = {_U | p} := by
  have unchanged (U : W → ℝ) (done : List W) : settleAll π U {_Z | p} done = {_Z | p} := by
    induction done with
    | nil => rfl
    | cons w done ih => rw [settleAll, ih, settle_of_disjoint (L := ∅) _ _ (fun _ _ _ => rfl) (by simp)]
  simp only [trade, unchanged, Set.mem_ofPred_eq]

/-- One event happens without another no more often than before the trades. -/
theorem uniforms_trade_diff_le (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (uniforms W).real (trade π A \ trade π B) ≤ (gaussians ι).real (A \ B) := by
  have settled (C : Set (ι → ℝ)) (U : W → ℝ) : settleAll π U C Finset.univ.toList = {_Z | U ∈ trade π C} :=
    Set.ext fun Z => (dependsOn_settleAll π U (dependsOn_univ (· ∈ C)) _ (x := Z) (y := 0) (by simp)).to_iff
  refine ENNReal.toReal_mono (measure_ne_top _ _)
    (le_of_eq_of_le ?_ (lintegral_settleAll_diff_le π hA hB Finset.univ.nodup_toList))
  rw [← lintegral_indicator_one ((measurableSet_trade π hA).diff (measurableSet_trade π hB))]
  refine lintegral_congr fun U => ?_
  by_cases a : U ∈ trade π A <;> by_cases b : U ∈ trade π B <;> simp [settled, a, b]

/-- Comparing an event with the impossible one and with the certain one shows that it keeps its probability. -/
theorem uniforms_trade (hA : MeasurableSet A) : (uniforms W).real (trade π A) = (gaussians ι).real A := by
  have atMost := uniforms_trade_diff_le π hA (.const False)
  have atLeast := uniforms_trade_diff_le π (.const True) hA
  rw [trade_const] at atMost atLeast
  simp only [Set.ofPred_false, Set.sdiff_empty] at atMost
  simp only [Set.ofPred_true, ← Set.compl_eq_univ_sdiff, probReal_compl_eq_one_sub hA,
    probReal_compl_eq_one_sub (measurableSet_trade π hA)] at atLeast
  linarith

end Bisection
