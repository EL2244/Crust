import ThresholdCircuits.Geometry.Obstruction

/-!
# Adding geodesics to an obstruction

Add a point `[x, y]_t` for all `x, y` and `t`. Choose one random threshold `U` in the unit interval, and retract
`[x, y]_t` to `y` if `U < t` and to `x` otherwise. The obstruction extends to the new points, with distances that are at
most the expected distances after this retraction.
-/

noncomputable section

namespace ThresholdCircuits

open MeasureTheory Geometry

variable {V V' : Type} {S : System} {ρ : V → V → ℝ}

/-- An obstruction extends below any bound `ρ₁` that some retraction meets on each load. -/
theorem System.IsObstruction.extend (h : S.IsObstruction ρ) (ι : V → V') (ρ₁ : V' → V' → ℝ)
    (old : ∀ u v, ρ₁ (ι u) (ι v) = ρ u v)
    (retract : ∀ β t, len ρ₁ β < t → ∃ π : V' → V, (∀ v, π (ι v) = v) ∧ len ρ (ThresholdCircuits.push π β) < t) :
    ∃ ρ', S.IsObstruction ρ' ∧ (∀ u v, ρ' u v ≤ ρ₁ u v) ∧ ∀ u v, ρ' (ι u) (ι v) = ρ u v := by
  obtain ⟨φ, resists, le, eq⟩ := (S.game V').extension (lenHom ρ₁)
    (fun β => le_of_not_gt fun lt => let ⟨_, _, lt⟩ := retract β 0 lt; not_le.2 lt (len_nonneg h.metric.nonneg _))
    (AddMonoidHom.mrange (Multiset.mapAddMonoidHom (Prod.map ι ι))) (by
      rintro σ' ⟨σ, rfl : ThresholdCircuits.push ι σ = σ'⟩ t red
      simp only [lenHom_apply, len_push, old]
      refine le_of_not_gt fun gt => ?_
      obtain ⟨π₀, fix₀, -⟩ := retract 0 1 one_pos
      obtain ⟨β, lt, le⟩ := h _ {β | len ρ β < len ρ σ} (S.push π₀ red fun β hβ => by
        obtain ⟨π, fix, lt⟩ := retract β _ (lt_of_le_of_lt hβ gt)
        refine ⟨π, fun e he => ?_, lt⟩
        obtain ⟨e, -, rfl⟩ := mem_push.1 he
        simp [fix, fix₀])
      simp only [len_push, fix₀] at le
      exact not_lt.2 le lt)
  obtain ⟨ρ', rfl⟩ := exists_eq_lenHom φ
  exact ⟨ρ', resists, fun u v => by simpa using le {(u, v)}, fun u v => by simpa [old] using eq _ ⟨{(u, v)}, rfl⟩⟩

namespace Geometry

/-- Where the threshold `U` retracts the point `[x, y]_t`. -/
def retraction (U : unitInterval) : V × V × ℝ → V
  | (x, y, t) => if U < t then y else x

/-- The expected distance between two points after the retraction. -/
def meanDistance (ρ : V → V → ℝ) (p q : V × V × ℝ) : ℝ := ∫ U, ρ (retraction U p) (retraction U q)

theorem integrable_retraction (ρ : V → V → ℝ) (p q : V × V × ℝ) :
    Integrable fun U => ρ (retraction U p) (retraction U q) := by
  have step {f : V → unitInterval → ℝ} (hf : ∀ v, Integrable (f v)) (p : V × V × ℝ) :
      Integrable fun U => f (retraction U p) U := by
    refine (Integrable.piecewise (s := {U : unitInterval | U < p.2.2}) (measurable_subtype_coe measurableSet_Iio)
      (hf p.2.1).integrableOn (hf p.1).integrableOn).congr (.of_forall fun U => ?_)
    exact (apply_ite (f · U) (U < p.2.2) p.2.1 p.1).symm
  exact step (fun u => step (fun v => integrable_const (ρ u v)) q) p

theorem meanDistance_eq (ρ : V → V → ℝ) (x y x' y' : V) {s t : ℝ} (hs : s ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1)
    (le : s ≤ t) : meanDistance ρ (x, y, s) (x', y', t) = (1 - t) * ρ x x' + (t - s) * ρ x y' + s * ρ y y' := by
  have steps (U : unitInterval) : ρ (retraction U (x, y, s)) (retraction U (x', y', t)) = ρ x x' +
      (Set.Iio ⟨t, ht⟩).indicator (fun _ => ρ x y' - ρ x x') U +
      (Set.Iio ⟨s, hs⟩).indicator (fun _ => ρ y y' - ρ x y') U := by
    simp only [retraction, Set.indicator, Set.mem_Iio, ← Subtype.coe_lt_coe]
    split_ifs <;> linarith
  have step (t : unitInterval) (c : ℝ) := (integrable_const (μ := volume) c).indicator (measurableSet_Iio (a := t))
  simp only [meanDistance, steps]
  rw [integral_add ((integrable_const _).fun_add (step ..)) (step ..), integral_add (integrable_const _) (step ..)]
  simp [measureReal_def, hs.1, ht.1]
  ring

/-- Some retraction makes a load no longer than it is on average. -/
theorem exists_retraction_le (ρ : V → V → ℝ) (β : Load (V × V × ℝ)) :
    ∃ U, len ρ (push (retraction U) β) ≤ len (meanDistance ρ) β := by
  suffices Integrable (fun U => len ρ (push (retraction U) β)) ∧
      ∫ U, len ρ (push (retraction U) β) = len (meanDistance ρ) β from this.2 ▸ exists_le_integral this.1
  induction β using Multiset.induction_on with
  | empty => simp
  | cons e β ih =>
    simp only [push_cons, len_cons, ← ih.2]
    exact ⟨(integrable_retraction ..).add ih.1, integral_add (integrable_retraction ..) ih.1⟩

/-- `ρ'` extends `ρ` along `ι`, and `γ x y` is a geodesic from `x` to `y`. Geodesics from a common point stay close. -/
structure Geodesics (ρ : V → V → ℝ) (ρ' : V' → V' → ℝ) (ι : V → V') (γ : V → V → ℝ → V') : Prop where
  old : ∀ x y, ρ' (ι x) (ι y) = ρ x y
  left : ∀ x y, ∀ t ∈ Set.Icc 0 1, ρ' (ι x) (γ x y t) = t * ρ x y
  right : ∀ x y, ∀ t ∈ Set.Icc 0 1, ρ' (γ x y t) (ι y) = (1 - t) * ρ x y
  along : ∀ x y, ∀ s ∈ Set.Icc 0 1, ∀ t ∈ Set.Icc 0 1, ρ' (γ x y s) (γ x y t) = |t - s| * ρ x y
  cone : ∀ z x y, ∀ t ∈ Set.Icc 0 1, ρ' (γ z x t) (γ z y t) ≤ t * ρ x y

end Geometry

/-- **Every obstruction extends to one with geodesics** between its points. -/
theorem System.IsObstruction.exists_geodesics (h : S.IsObstruction ρ) :
    ∃ (V' : Type) (ρ' : V' → V' → ℝ) (ι : V → V') (γ : V → V → ℝ → V'), S.IsObstruction ρ' ∧ Geodesics ρ ρ' ι γ := by
  let ι (v : V) : V × V × ℝ := (v, v, 0)
  let γ (x y : V) (t : ℝ) := (x, y, t)
  have fixed (U : unitInterval) (v : V) : retraction U (ι v) = v := ite_self _
  obtain ⟨ρ', h', le, old⟩ := h.extend ι (meanDistance ρ) (fun u v => by simp [meanDistance, fixed]) fun β t lt =>
    let ⟨U, le⟩ := exists_retraction_le ρ β
    ⟨retraction U, fixed U, le.trans_lt lt⟩
  have bound (x y x' y' : V) {s t : ℝ} (hs ht) (st : s ≤ t) :=
    (le _ _).trans_eq (meanDistance_eq ρ x y x' y' hs ht st)
  have left (x y : V) {t} (ht : t ∈ Set.Icc 0 1) : ρ' (ι x) (γ x y t) ≤ t * ρ x y := by
    simpa [h.metric.self] using bound x x x y unitInterval.zero_mem ht ht.1
  have right (x y : V) {t} (ht : t ∈ Set.Icc 0 1) : ρ' (γ x y t) (ι y) ≤ (1 - t) * ρ x y := by
    rw [h'.metric.symm, h.metric.symm]
    simpa [h.metric.self] using bound y y x y unitInterval.zero_mem ht ht.1
  have triangle (x y : V) (p) := old x y ▸ h'.metric.triangle (ι x) p (ι y)
  have along (x y : V) {s t} (hs : s ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1) (le : s ≤ t) :
      ρ' (γ x y s) (γ x y t) = |t - s| * ρ x y := by
    rw [abs_of_nonneg (sub_nonneg.2 le)]
    refine le_antisymm (by simpa [h.metric.self] using bound x y x y hs ht le) ?_
    linarith [left x y hs, right x y ht, triangle x y (γ x y s), h'.metric.triangle (γ x y s) (γ x y t) (ι y)]
  refine ⟨_, ρ', ι, γ, h', old, fun x y t ht => ?_, fun x y t ht => ?_, fun x y s hs t ht => ?_, fun z x y t ht => ?_⟩
  · linarith [left x y ht, right x y ht, triangle x y (γ x y t)]
  · linarith [left x y ht, right x y ht, triangle x y (γ x y t)]
  · rcases le_total s t with le | le
    · exact along x y hs ht le
    · rw [h'.metric.symm, abs_sub_comm, along x y ht hs le]
  · simpa [h.metric.self] using bound z x z y ht ht le_rfl

end ThresholdCircuits
