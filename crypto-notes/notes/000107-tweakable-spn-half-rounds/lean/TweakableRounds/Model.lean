import TweakableRounds.Statements
import TweakableRounds.Model.Renumbering
import TweakableRounds.Model.HCoefficients

/-!
# The general theorem (Section 5)

Sections 6 to 10 bound the ratio for one transcript (`Setting.Admits.ratio`). Here that bound becomes Theorem 5.4. The
H-coefficient technique turns it into Corollary 5.5, and Theorem 1.1 is the case of independent layers.
-/

noncomputable section
namespace TweakableRounds
open Finset Function Equiv Statements

/-- **Theorem 5.4.** -/
theorem every_transcript : EveryTranscript := by
  intro X Tw _ _ w r q p δ layers one_le_w one_le_r nonneg forward backward ε small entries triples few_entries few_triples
  -- There is nothing to prove if the ideal world cannot produce the transcript.
  by_cases possible : ∃ E S, Contains S entries ∧ Connects E triples
  swap
  · rw [Law.pr_eq_zero _ fun z h => possible ⟨z.1, z.2, h⟩, mul_zero]
    exact Law.pr_nonneg _ _
  have ideal : (((unif (Tweakable Tw (Fin w → X))).prod (unif _)).pr fun (E, S) => Contains S entries ∧ Connects E triples) =
      (unif _).pr (Contains · entries) * (unif _).pr (Connects · triples) := by
    rw [mul_comm, ← Law.pr_prod_and]
    exact Law.pr_congr _ fun _ => and_comm
  rw [ideal, Law.pr_prod]
  -- With no cipher query the ratio is 1.
  obtain rfl | nonempty := triples.eq_empty_or_nonempty
  · simpa [Connects] using mul_le_of_le_one_left ((unif _).pr_nonneg (Contains · entries))
      (sub_le_self 1 (show 0 ≤ 64 * r * q * (4 * ε) ^ r by unfold ε; positivity))
  -- The hypothesis and the bound are monotone in the number of cipher queries.
  have fewer : 64 * r * #triples * (4 * (w * (p + w * #triples) * δ)) ^ r ≤ 64 * r * q * (4 * ε) ^ r := by unfold ε; gcongr
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    (ratio_of_possible one_le_w one_le_r forward backward few_entries possible nonempty (le_trans (by unfold ε; gcongr) small))
  simpa using sub_le_sub_left fewer 1

/-- **Corollary 5.5.** The layers of all the users together are again layers that satisfy the two conditions. -/
theorem general : General := by
  intro X Tw _ _ w r q p δ layers one_le_w one_le_r nonneg forward backward ε small
  refine secure_of_pointwiseClose (by unfold ε; positivity) fun users => ?_
  refine every_transcript X (Fin users × Tw) w r q p δ ((layers.iid (Fin users)).map fun T i t => T t.1 i t.2)
    one_le_w one_le_r nonneg (fun i hi => universalGiven_map.2 ((forward i hi).users.mono ?_))
    (fun i hi => universalGiven_map.2 ((backward i hi).users.mono ?_)) small
  all_goals exact fun T T' same => funext fun k => funext fun (user, t) => congrArg (· user k t) same

section
variable {X Tw : Type} {w r : ℕ} {δ : ℝ} {layer : Fin (r + 1) → Law (Layer Tw X w)}

/-- Independent layers satisfy both conditions, since conditioning on the other layers does not affect an independent one. -/
theorem forward_backward_pi (universal : ∀ i, SuperUniversal δ (layer i)) :
    Forward δ (Law.pi layer) ∧ Backward δ (Law.pi layer) := by
  refine ⟨fun i _ => ?_, fun i _ => ?_⟩
  · exact universalGiven_pi i (fun T _ => funext fun k => update_of_ne k.2.ne ..) fun _ => by simpa using (universal i).1
  · exact universalGiven_pi i (fun T _ => funext fun k => update_of_ne (by have := k.2; omega) ..) fun _ => by
      simpa using (universal i).2

/-- Neither condition involves all the layers at once. So it is enough that any `r` of them are independent, that is, that the layers
look independent once any one of them is overwritten. -/
theorem forward_backward_of_all_but_one {layers : Law (Fin (r + 1) → Layer Tw X w)} (universal : ∀ i, SuperUniversal δ (layer i))
    (independent : ∀ j, layers.map (update · j 1) = (Law.pi layer).map (update · j 1)) : Forward δ layers ∧ Backward δ layers := by
  obtain ⟨forward, backward⟩ := forward_backward_pi universal
  have same {β : Type} (j) {f : (Fin (r + 1) → Layer Tw X w) → β} (ignores : ∀ T, f (update T j 1) = f T) :
      layers.map f = (Law.pi layer).map f := by
    simpa only [Law.map_map, ignores] using congrArg (·.map f) (independent j)
  refine ⟨fun i hi => (forward i hi).of_map_eq (same (Fin.last r) fun T => ?_),
    fun i hi => (backward i hi).of_map_eq (same ⟨i - 1, by omega⟩ fun T => ?_)⟩
  all_goals
    rw [update_of_ne (by grind)]
    exact congrArg _ (funext fun ⟨k, _⟩ => update_of_ne (by grind) ..)

end

/-- **Theorem 1.1.** -/
theorem main : Main := fun X Tw _ _ w r q p δ _ one_le_w one_le_r nonneg universal =>
  have ⟨forward, backward⟩ := forward_backward_pi universal
  general X Tw w r q p δ _ one_le_w one_le_r nonneg forward backward

end TweakableRounds
