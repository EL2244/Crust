import VrfRefine.Raw.Witness.Seeds
/-! # The controls hold -/
noncomputable section
namespace VrfRefine.Raw.Witness
open Classical MeasureTheory Vrf.Core Vrf.Core.Proof VrfRefine.Raw.Proof
open Common hiding right

theorem passing : Passing := by
  refine ⟨fun Q R => ⟨fun E α p => congrArg E.law ?_, fun x t => ⟨left (call x), ⟨rfl, le_rfl, fun _ => trivial⟩, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩⟩,
    fun h => (nomatch h () ()), ?_, ?_⟩
  · let g : (x : Q ⊕ Q) → Prog Q R (Two R R x) | .inl x | .inr x => call x
    have : below (direct R) = fun x t => (·, t) <$> left (g x) := funext fun x => by cases x <;> rfl
    rw [ideal_eq, this, serve_still, Functor.map_map, id_map', show (p.via fun x => left (g x)) = left (p.via g) from (via_via ..).symm,
      aside, Vrf.Core.Proof.keeps_left, Functor.map_map, id_map']
    exact congrArg (Prog.via · p) (funext fun x => by cases x <;> rfl)
  · show ((Env.fixed _).law (pure (true = true)) True).toReal = 1
    rw [Env.law_pure]; simp
  · rw [Env.Pr, Env.law_fixed]
    show (PMF.pure (false = true) True).toReal = 0
    simp
theorem means : MeanPins := fun S B β => by
  let : ∀ s, MeasurableSpace (B s) := fun _ => ⊤
  refine ⟨fun s v => ?_, fun c p => ⟨fun ⟨f, p', l, ⟨i, e⟩, u⟩ => ?_, fun l => ⟨_, c, le_rfl, ⟨integrable_const c, by simp⟩, l⟩⟩⟩
  · have m : MeasurableSet ((fun G : (s : S) → B s => G s) ⁻¹' {v}) := measurable_pi_apply s trivial
    have : (fun G : (s : S) → B s => if G s = v then (1 : ℝ) else 0) = ((fun G : (s : S) → B s => G s) ⁻¹' {v}).indicator 1 :=
      funext fun G => by simp [Set.indicator_apply]
    rw [this]
    refine ⟨(integrable_const 1).indicator m, (integral_indicator_one m).trans ?_⟩
    rw [Measure.real, ← Measure.map_apply (measurable_pi_apply s) (s := {v}) trivial, Measure.infinitePi_map_eval, PMF.toMeasure_apply_singleton _ v trivial]
  · simpa using (integral_mono (integrable_const c) i l).trans (e.trans_le u)
theorem inhabitants : Inhabitants := fun _ _ _ _ r =>
  ⟨fun s => ⟨frozen (fun x => (s x).some) fun x => (r x).some⟩,
    fun _ _ _ => ⟨⟨Empty, fun _ => none, nofun, nofun, fun x _ => (r x).some⟩, nofun, nofun, nofun, nofun⟩,
    fun _ _ _ _ _ ⟨s⟩ ⟨d⟩ => ⟨⟨fun _ => s, fun _ => d, fun _ => s, fun _ => s⟩⟩⟩
theorem controls : PartsApart ∧ Slots ∧ Overlap ∧ NeedsCoins ∧ Unread ∧ Breaks ∧ Seeds ∧ Lanes ∧ Tries ∧ Passing ∧ MeanPins ∧ Inhabitants :=
  ⟨disjoint, slots, overlap, spare, unread, breaks, seeds, lanes, tries, passing, means, inhabitants⟩
end VrfRefine.Raw.Witness
