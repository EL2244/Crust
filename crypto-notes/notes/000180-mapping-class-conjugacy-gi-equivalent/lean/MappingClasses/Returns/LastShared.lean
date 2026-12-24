import MappingClasses.Returns.Positions
import MappingClasses.Tracing.Arcs
import MappingClasses.Compute.Lifts

/-!
# Finding the last shared return to an edge

The crossings that `r` shares with another chord from `p` lie in a prefix of its cutting sequence. We want the one that
is nearest to the start of the edge `s`. By `Positions`, this is where a running sum is least among the crossings in one
direction, or greatest among those in the other. `Lowest` finds both, which leaves two candidates.
-/

noncomputable section

namespace MappingClasses

open Complexity Equiv

variable {T : Triangulation} {a b p r s y : Cusp} {k : ℕ} {u : Perm Cusp}

/-- The number of edges that are crossed by both the chord from `p` to `r` and the chord from `p` to `y`. -/
def sharedLength (p r y : Cusp) : ℕ :=
  bisect (fun k => k = 0 ∨ k ≤ weight p r ∧ Ccw (crossedEdge p r (k - 1)).1 (crossedEdge p r (k - 1)).2 y)
    (weight p r + 1)

theorem lt_sharedLength :
    k < sharedLength p r y ↔ k < weight p r ∧ Ccw (crossedEdge p r k).1 (crossedEdge p r k).2 y := by
  obtain ⟨-, yes, no⟩ := bisect_spec (N := weight p r + 1) (p := fun k =>
    k = 0 ∨ k ≤ weight p r ∧ Ccw (crossedEdge p r (k - 1)).1 (crossedEdge p r (k - 1)).2 y) (.inl rfl) (by omega)
  rw [← sharedLength] at yes no
  refine ⟨fun lt => ?_, fun h => lt_of_not_ge fun le => no (.inr ⟨by omega, ccw_crossedEdge_of_le le h.1 h.2⟩)⟩
  obtain ⟨le, shared⟩ := yes.resolve_left (by omega)
  exact ⟨by omega, ccw_crossedEdge_of_le (by omega) (by omega) shared⟩

namespace Triangulation

/-- The shared crossing of the oriented edge `c` that is nearest to its start if `σ = 1`, and to its end if `σ = -1`. -/
def extremeShared (T : Triangulation) (p r y : Cusp) (c : Chord) (σ : ℤ) : Perm Cusp :=
  carry c <| crossedEdge p r <|
    ((T.cuttingSequence p r).take (sharedLength p r y)).lowest (fun x => σ * T.drift p r x) (T.under c.1 c.2)

/-- If the edge has a shared crossing `u`, then `extremeShared` is a shared crossing that lies at least as far out. -/
theorem extremeShared_spec (hr : T.IsArc (p, r)) (edge : Farey a b) (hu : u ∈ T.deck) (hk : k < sharedLength p r y)
    (here : crossedEdge p r k = (u a, u b)) (σ : ℤ) :
    ∃ v ∈ T.deck, T.extremeShared p r y (a, b) σ = v ∧ σ * (T.layers (v a) p r - T.layers (u a) p r) ≤ 0 ∧
      ∃ i < sharedLength p r y, crossedEdge p r i = (v a, v b) := by
  have letter {i} : ((T.cuttingSequence p r).take (sharedLength p r y)).toList[i]? = some (T.under a b).val ↔
      i < sharedLength p r y ∧ T.under (crossedEdge p r i).1 (crossedEdge p r i).2 = T.under a b := by
    rw [Word.toList_take, List.getElem?_take, Option.ite_none_right_eq_some, cuttingSequence_eq_some, Fin.val_inj]
    exact and_congr_right fun h => and_iff_right (lt_sharedLength.1 h).1
  have lies : T.under (crossedEdge p r k).1 (crossedEdge p r k).2 = T.under a b := by rw [here, under_apply hu]
  have lowest := ((T.cuttingSequence p r).take (sharedLength p r y)).isLowest_lowest (σ * T.drift p r ·) (T.under a b)
  unfold extremeShared
  generalize Word.lowest _ _ _ = i at lowest ⊢
  obtain ⟨lt, le, -⟩ := lowest.least k (letter.2 ⟨hk, lies⟩)
  obtain ⟨hi, lies'⟩ := letter.1 (lowest.occurs lt)
  have crossed := (lt_sharedLength.1 hi).1
  obtain ⟨v, hv, h₁, h₂⟩ := (T.over_under edge).exists_deck (lies' ▸ T.over_under (crossedEdge_mem crossed).1)
  refine ⟨v, hv, carry_eq (deck_le_modular hv) edge.ne h₁ h₂, ?_, i, hi, Prod.ext h₁.symm h₂.symm⟩
  rw [Word.height_take hi.le, Word.height_take hk.le] at le
  rw [h₁, show u a = (crossedEdge p r k).1 by rw [here],
    hr.layers_sub_layers crossed (lt_sharedLength.1 hk).1 (lies'.trans lies.symm), mul_sub, sub_nonpos]
  simpa only [Word.height, Word.sum, List.sum_map_mul_left] using le

/-- Two candidates for the last return to the edge `s` that `r` shares with the chord from `p` to `y`. -/
def lastShared (T : Triangulation) (p r s y : Cusp) : List Lift :=
  [toLift (T.extremeShared p r y (p, s) 1), toLift (T.extremeShared p r y (s, p) (-1))]

/-- The last shared return is one of the two candidates. -/
theorem IsLastShared.mem_lastShared (h : T.IsLastShared p r s y u) (hr : T.IsArc (p, r)) (edge : Farey p s) :
    toLift u ∈ T.lastShared p r s y := by
  obtain ⟨k, here⟩ := exists_meetsAt edge h.mem
  have hu := h.mem.1
  have hk : k < sharedLength p r y := lt_sharedLength.2 ⟨here.lt, (here.mem_meets hu).1 h.shared⟩
  have unique {v i} (hv : v ∈ T.deck) (hi : i < sharedLength p r y)
      (there : crossedEdge p r i = (v p, v s) ∨ crossedEdge p r i = (v s, v p))
      (nearer : T.layers (v p) p r ≤ T.layers (u p) p r ∨ T.layers (u s) p r ≤ T.layers (v s) p r) : v = u := by
    obtain ⟨lt, shared⟩ := lt_sharedLength.1 hi
    have there : MeetsAt p r s v i := ⟨lt, there⟩
    have mem := (there.mem_meets hv).2 (crossedEdge_mem lt).2.2
    have time {w} (hw : w ∈ T.deck) : T.time p r w⁻¹ = T.layers (w p) p r := by rw [time, ← layers_apply hw]; simp
    have := (time_inv_le_time_inv hr h.mem mem).2 (h.nearest v mem ((there.mem_meets hv).2 shared))
    have total {w} (hw : w ∈ T.meets p r s) :
        T.layers (w p) p r + T.layers (w s) p r = T.arcInter (p, s) (p, r) + 1 := by
      rw [hr.layers_add_layers hw.2.symm, arcInter_congr (sameArc_smul hw.1 (p, s)) (.refl _)]
      rfl
    refine inv_injective (eq_of_time_eq hr (inv_mem_meets.2 mem) (inv_mem_meets.2 h.mem) ?_)
    rw [time hu, time hv] at this ⊢
    have := (total mem).trans (total h.mem).symm
    omega
  obtain here | here := here.eq
  · obtain ⟨v, hv, eq, le, i, hi, there⟩ := extremeShared_spec hr edge hu hk here 1
    simp [lastShared, eq, unique hv hi (.inl there) (by omega)]
  · obtain ⟨v, hv, eq, le, i, hi, there⟩ := extremeShared_spec hr edge.symm hu hk here (-1)
    simp [lastShared, eq, unique hv hi (.inr there) (by omega)]

@[polytime] theorem polyTime_lastShared :
    PolyTime fun I : Triangulation × Cusp × Cusp × Cusp × Cusp => I.1.lastShared I.2.1 I.2.2.1 I.2.2.2.1 I.2.2.2.2 := by
  polytime

end Triangulation

end MappingClasses
