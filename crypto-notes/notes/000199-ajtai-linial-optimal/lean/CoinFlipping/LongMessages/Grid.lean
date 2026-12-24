import CoinFlipping.Fibers
import CoinFlipping.LongMessages.Sampling

/-!
# From a product space to a finite grid (Lemma 9.2, first half)

On arbitrary probability spaces, the set on which `Q` can force a value need not be measurable. So in its place we
sample the smaller set on which `Q` has a positive chance of hitting the value by luck. Almost surely, whatever `Q` can
force inside the grid it can hit by luck.
-/

namespace CoinFlipping

open MeasureTheory

section Luck

variable {n : ℕ} {X : Fin n → Type} [∀ i, MeasurableSpace (X i)] {μ : ∀ i, Measure (X i)} {Q : Finset (Fin n)}
  {A : Set (∀ i, X i)} {x y : ∀ i, X i}

/-- The points from which `Q`, drawing its messages afresh, has a positive chance of landing in `A`. -/
def reachByLuck (μ : ∀ i, Measure (X i)) (Q : Finset (Fin n)) (A : Set (∀ i, X i)) : Set (∀ i, X i) :=
  {x | Measure.pi μ {z | Q.piecewise z x ∈ A} ≠ 0}

theorem reachByLuck_subset_reach : reachByLuck μ Q A ⊆ reach Q A := fun x hx =>
  let ⟨z, hz⟩ := nonempty_of_measure_ne_zero hx
  ⟨Q.piecewise z x, fun _ hi => ite_eq_right hi, hz⟩

theorem mem_reachByLuck_congr (h : y ∈ fiber Q x) : y ∈ reachByLuck μ Q A ↔ x ∈ reachByLuck μ Q A := by
  have (z : ∀ i, X i) : Q.piecewise z y = Q.piecewise z x := Q.piecewise_congr (fun _ _ => rfl) h
  simp only [reachByLuck, Set.mem_ofPred_eq, this]

variable [∀ i, IsProbabilityMeasure (μ i)]

variable (μ Q) in
/-- Drawing the messages of `Q` afresh preserves the distribution. -/
theorem measurePreserving_piecewise : MeasurePreserving (fun w : (∀ i, X i) × ∀ i, X i => Q.piecewise w.2 w.1)
    ((Measure.pi μ).prod (Measure.pi μ)) (Measure.pi μ) :=
  have split := measurePreserving_piEquivPiSubtypeProd μ (· ∈ Q)
  (split.symm _).comp <| ((measurePreserving_fst.comp split).prod (measurePreserving_snd.comp split)).comp
    Measure.measurePreserving_swap

theorem measurableSet_reachByLuck (hA : MeasurableSet A) : MeasurableSet (reachByLuck μ Q A) :=
  measurable_measure_prodMk_left (ν := Measure.pi μ) ((measurePreserving_piecewise μ Q).measurable hA)
    (measurableSet_singleton 0).compl

/-- From almost every point of `A`, luck can lead back to `A`. -/
theorem measure_diff_reachByLuck (hA : MeasurableSet A) : Measure.pi μ (A \ reachByLuck μ Q A) = 0 := by
  have measurable := hA.diff (measurableSet_reachByLuck (μ := μ) (Q := Q) hA)
  have redraw := measurePreserving_piecewise μ Q
  rw [← redraw.measure_preimage measurable.nullMeasurableSet]
  refine Measure.measure_prod_null_of_ae_null (redraw.measurable measurable) (.of_forall fun x => ?_)
  by_cases hx : x ∈ reachByLuck μ Q A
  · exact measure_mono_null (fun z hz => hz.2 ((mem_reachByLuck_congr fun _ hi => ite_eq_right hi).2 hx)) measure_empty
  · exact measure_mono_null (fun z hz => hz.1) (not_not.1 hx)

end Luck

/-- The first half of **Lemma 9.2**. On a suitable finite grid, no coalition does noticeably better than it does on the
whole space. -/
theorem exists_grid {n : ℕ} {X : Fin n → Type} [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (μ i)] {V : Type} [Finite V] (f : (∀ i, X i) → V) (hf : ∀ b, MeasurableSet {x | f x = b})
    {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ (m : ℕ) (g : (Fin n → Fin (m + 1)) → V), ∀ Q b, (unif _).pr (CanForce Q g b) ≤ forceProb μ Q f b + ξ := by
  have measurable (k : Finset (Fin n) × V) := measurableSet_reachByLuck (μ := μ) (Q := k.1) (hf k.2)
  obtain ⟨m, ω, avoids, typical⟩ := Grid.exists_typical μ measurable
    (measure_iUnion_null fun k : Finset (Fin n) × V => measure_diff_reachByLuck (Q := k.1) (hf k.2)) hξ
  refine ⟨m, fun a => f (Grid.point a ω), fun Q b => ?_⟩
  calc _ ≤ (unif _).pr fun a => Grid.point a ω ∈ reachByLuck μ Q {x | f x = b} := by
        refine Law.pr_mono _ fun a ⟨a', ha', hb⟩ => ?_
        refine (mem_reachByLuck_congr (y := Grid.point a' ω) fun i hi =>
          congrArg (β := X i) (fun k => ω (i, k)) (ha' i hi)).1 ?_
        exact not_not.1 fun h => avoids a' (Set.mem_iUnion.2 ⟨(Q, b), hb, h⟩)
    _ ≤ (Measure.pi μ).real (reachByLuck μ Q {x | f x = b}) + ξ := typical (Q, b)
    _ ≤ _ := by
        have : (Measure.pi μ).real {x | ¬CanForce Q f b x} ≤ (Measure.pi μ).real (reachByLuck μ Q {x | f x = b})ᶜ :=
          measureReal_mono fun x hx lucky => hx (reachByLuck_subset_reach lucky)
        rw [probReal_compl_eq_one_sub (measurable (Q, b))] at this
        rw [forceProb]
        linarith

/-- So a theorem about a random coalition with a chosen part need only be proved on finite grids. -/
theorem random_coalition_of_grids {n : ℕ} {X : Fin n → Type} [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (μ i)] {V : Type} [Finite V] (f : (∀ i, X i) → V) (hf : ∀ b, MeasurableSet {x | f x = b})
    {ρ : Law (Finset (Fin n))} {s p : ℝ}
    (grids : ∀ (m : ℕ) (g : (Fin n → Fin (m + 1)) → V), ∃ (b : V) (H : Finset (Fin n)), H.card ≤ s ∧
      p ≤ ρ.ex fun R => (unif _).pr (CanForce (H ∪ R) g b)) :
    ∃ (b : V) (H : Finset (Fin n)), H.card ≤ s ∧ p ≤ ρ.ex fun R => forceProb μ (H ∪ R) f b := by
  let success (k : V × {H : Finset (Fin n) // H.card ≤ s}) := ρ.ex fun R => forceProb μ (k.2.1 ∪ R) f k.1
  have nearly (ξ : ℝ) (hξ : 0 < ξ) : ∃ k, p ≤ success k + ξ := by
    obtain ⟨m, g, le⟩ := exists_grid μ f hf hξ
    obtain ⟨b, H, small, forces⟩ := grids m g
    exact ⟨(b, ⟨H, small⟩), forces.trans ((ρ.ex_mono fun R => le _ b).trans_eq (by rw [Law.ex_add, Law.ex_const]))⟩
  -- There are finitely many pairs `(b, H)`, so the best one serves for every `ξ`.
  have := (nearly 1 one_pos).nonempty
  obtain ⟨k, best⟩ := Finite.exists_max success
  refine ⟨k.1, k.2, k.2.2, le_of_forall_pos_le_add fun ξ hξ => ?_⟩
  obtain ⟨k', hk'⟩ := nearly ξ hξ
  exact hk'.trans (add_le_add (best k') le_rfl)

end CoinFlipping
