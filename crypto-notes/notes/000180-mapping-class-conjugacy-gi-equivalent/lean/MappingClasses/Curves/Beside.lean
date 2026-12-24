import MappingClasses.Curves.PushOff
import MappingClasses.Curves.Regions

/-!
# Every curve runs beside an arc

Join the puncture to the curve by a simple path inside their piece. The arc follows this path, goes once around the
curve, and returns. This is the topological fact behind *Drawing curves* in Section 6.4.
-/

noncomputable section

namespace MappingClasses

open Equiv

namespace Triangulation

variable {T : Triangulation} {γ : Perm Cusp} {R : Set (Perm Cusp)} {x y : Cusp}

private theorem IsCurveSystem.conjSet_at (hR : T.IsCurveSystem R) {δ : Perm Cusp} (hδ : δ ∈ T.deck) :
    conjSet δ (regionAt R x) = regionAt R (δ x) := by
  rw [conjSet_regionAt (preservesOrder_of_mem hδ), preserves_iff.1 (hR.preserves hδ)]

/-- Go from `x` to a wall of its region, along a path `xy` that is simple inside the region, then around the curve and
back. The curve runs beside this arc. -/
theorem IsCurveSystem.runsBeside (hR : T.IsCurveSystem R) (wall : γ ∈ walls (regionAt R x)) (hy : y ∈ leftOf γ)
    (simple : ∀ δ ∈ T.deck, regionAt R (δ x) = regionAt R x → ¬ Linked x y (δ x) (δ y)) : T.RunsBeside γ⁻¹ x := by
  have hV := hR.isRegion_regionAt x
  obtain ⟨hγ, hx⟩ := wall.1
  have curve := hR.isCurve γ hγ
  have axis := curve.isHyperbolic
  -- `H` is the stabilizer of the region, which is the fundamental group of the piece.
  let H := T.deck ⊓ Subgroup.normalizer (regionAt R x)
  have mem_H {δ} (hδ : δ ∈ T.deck) : δ ∈ H ↔ regionAt R (δ x) = regionAt R x := by
    rw [← hR.conjSet_at hδ, ← preserves_iff, preserves_iff_mem_normalizer]
    exact and_iff_right hδ
  have self : γ ∈ H := ⟨curve.mem, preserves_iff_mem_normalizer.1 <| by
    rw [preserves_iff, ((hR.mem_walls_iff hV).1 wall).2, conjSet_regionRight axis.preservesOrder,
      preserves_iff.1 (hR.preserves curve.mem), mul_inv_cancel_right]⟩
  have right {δ} (hδ : δ ∈ H) : δ x ∉ leftOf γ := (((mem_H hδ.1).1 hδ).symm ▸ wall.1).2
  have ne {δ ε} (hδ : δ ∈ H) (hε : ε ∈ H) : δ y ≠ ε x := fun eq => right (mul_mem (H.inv_mem hδ) hε) (by simpa [← eq])
  have hy' := axis.apply_mem_leftOf.2 hy
  have turn := axis.ccw_right hy hx
  have turn' := axis.ccw_left hy hx
  -- A lift of the path that crossed the new arc would cross one of the two lifts at its ends.
  have unlinked {δ} (hδ : δ ∈ H) : ¬ Linked x (γ x) (δ x) (δ y) := by
    have first := simple δ hδ.1 ((mem_H hδ.1).1 hδ)
    have hε := mul_mem (H.inv_mem self) hδ
    have second : ¬ Linked (γ x) (γ y) (δ x) (δ y) := by
      simpa using mt axis.preservesOrder.linked_iff.1 (simple _ hε.1 ((mem_H hε.1).1 hε))
    by_cases left : δ y ∈ leftOf γ
    · have image : δ * γ * δ⁻¹ ∈ walls (regionAt R x) := by
        rwa [← (mem_H hδ.1).1 hδ, ← hR.conjSet_at hδ.1, ← conjSet_walls (preservesOrder_of_mem hδ.1), conj_mem_conjSet]
      obtain ⟨k, rfl⟩ := curve.exists_zpow_of_conj_eq hδ.1
        (hR.eq_of_mem_walls hV image wall ((apply_mem_leftOf_conj (preservesOrder_of_mem hδ.1)).2 hy) left)
      have outside :
          ¬ (Ccw ((γ ^ k) y) ((γ ^ (0 : ℤ)) x) ((γ ^ k) x) ∧ Ccw ((γ ^ k) y) ((γ ^ k) x) ((γ ^ (1 : ℤ)) x)) := by
        simp only [axis.ccw_zpow_right left hx]
        omega
      rw [zpow_zero, zpow_one, Perm.one_apply] at outside
      by_picture [axis.ccw_right left hx, outside]
    by_picture [turn, turn', axis.ccw_right hy' hx, first, second, axis.ccw_left hy (right hδ), axis.ccw_left hy left]
  -- So the arc is simple. A second lift of it in the same region follows two lifts of the path and a wall, none of
  -- which crosses the first. A lift in another region is separated from the first by an axis.
  have arc : T.IsArc (x, γ x) := ⟨turn.ne₂₃, fun δ mem => by
    show ¬ Linked x (γ x) (δ x) (δ (γ x))
    by_cases hδ : δ ∈ H
    · have h₂ : ¬ Linked x (γ x) (δ (γ x)) (δ (γ y)) := unlinked (mul_mem hδ self)
      have n₁ : δ y ≠ x ∧ δ y ≠ γ x := ⟨ne hδ (one_mem H), ne hδ self⟩
      have n₂ : δ (γ y) ≠ x ∧ δ (γ y) ≠ γ x := ⟨ne (mul_mem hδ self) (one_mem H), ne (mul_mem hδ self) self⟩
      have along : ¬ Linked (δ y) (δ (γ y)) x (γ x) := by
        simpa using mt (preservesOrder_of_mem mem).linked_iff.1
          (axis.not_linked hy hy' (right (H.inv_mem hδ)) (right (mul_mem (H.inv_mem hδ) self)))
      by_picture [unlinked hδ, n₁, along, n₂, h₂]
    obtain ⟨β, hβ, between⟩ :=
      Set.not_subset.1 (mt ((hR.isRegion_regionAt (δ x)).eq_of_subset hV) (mt (mem_H mem).2 hδ))
    have same := (mem_H curve.mem).1 self
    have far : β ∈ regionAt R (δ (γ x)) := by rwa [← hR.conjSet_at mem, same, hR.conjSet_at mem]
    exact (hR.isHyperbolic hβ.1).not_linked (by_contra fun h => between ⟨hβ.1, h⟩)
      (by_contra fun h => between (same ▸ ⟨hβ.1, h⟩)) hβ.2 far.2⟩
  have left : x ∈ leftOf γ⁻¹ := axis.mem_leftOf_inv.2 hx
  refine ⟨curve.inv.mem, arc.swap.congr ⟨_, curve.inv.mem, by simp, rfl⟩, Ccw.rotate left, ?_⟩
  -- It remains to see that the angle at `x` is less than a full turn. Otherwise the arc, turned once about `x`, would
  -- cross a lift of the path or leave the region.
  have next := mul_mem ((mem_H (T.loop_mem x)).2 (by rw [T.loop_apply_self])) self
  have apart {δ} (hδ : δ ∈ H) : ¬ Linked x (T.loop x (γ x)) (δ x) (δ y) := by
    simpa [T.loop_apply_self] using mt (preservesOrder_of_mem (T.loop_mem x)).linked_iff.1
      (unlinked (mul_mem (mul_mem self (H.inv_mem next)) hδ))
  have swap : T.loop x (γ x) ≠ γ⁻¹ x := fun eq => turn.ne₂₃ <|
    eq_of_deck_swap (mul_mem curve.mem (T.loop_mem x)) (congrArg γ (T.loop_apply_self x)) (by simp [eq])
  have across {z} (hz : z ∉ leftOf γ) : Ccw z (γ y) (γ⁻¹ y) := by
    simpa using (axis.ccw_zpow_left hy hz (i := -1) (j := 1)).2 (by omega)
  have outside : Ccw (T.loop x (γ x)) (γ y) (γ⁻¹ y) := across (right next)
  have later := T.ccw_loop turn.ne₂₃.symm
  have previous := apart (H.inv_mem self)
  rw [inv_inv]
  by_picture [axis.ccw_right hy' hx, across hx, later, outside, apart self, previous, swap, axis.inv.apply_ne x]

/-- Every boundary circle of the piece of a puncture runs beside an arc at that puncture. By Ptolemy's relation, a
shortest path to the circle is simple. -/
theorem IsCurveSystem.exists_runsBeside (hR : T.IsCurveSystem R) (hγ : γ ∈ walls (regionAt R x)) :
    ∃ β ∈ walls (regionAt R x), T.SameCurve γ β ∧ T.RunsBeside β⁻¹ x := by
  obtain ⟨y, hy⟩ := (hR.isHyperbolic hγ.1.1).exists_left
  induction hn : |Cusp.det x y|.toNat using Nat.strong_induction_on generalizing γ y with | _ n ih => ?_
  by_contra none
  have shortest {δ} (hδ : δ ∈ T.deck) (keeps : Preserves δ (regionAt R x)) : |Cusp.det x y| ≤ |Cusp.det x (δ y)| := by
    by_contra shorter
    have order := preservesOrder_of_mem hδ
    obtain ⟨β, wall, same, beside⟩ := ih _ (by have := abs_nonneg (Cusp.det x (δ y)); omega) (γ := δ * γ * δ⁻¹)
      (by rwa [← preserves_iff.1 keeps, ← conjSet_walls order, conj_mem_conjSet]) _
      ((apply_mem_leftOf_conj order).2 hy) rfl
    exact none ⟨β, wall, .trans ⟨δ, hδ, rfl⟩ same, beside⟩
  refine none ⟨γ, hγ, .refl γ, hR.runsBeside hγ hy fun δ hδ same linked => ?_⟩
  have keeps := preserves_iff.2 ((hR.conjSet_at hδ).trans same)
  have back := shortest (T.deck.inv_mem hδ) keeps.inv
  rw [← modular.abs_det_apply (deck_le_modular hδ) x (δ⁻¹ y), ← Perm.mul_apply, mul_inv_cancel, Perm.one_apply,
    Cusp.abs_det_comm (δ x)] at back
  have ptolemy := linked.ptolemy
  rw [modular.abs_det_apply (deck_le_modular hδ)] at ptolemy
  have ne : x ≠ δ x ∧ y ≠ δ y := by by_picture [linked]
  have := mul_pos (Cusp.abs_det_pos ne.1) (Cusp.abs_det_pos ne.2)
  have := mul_le_mul (shortest hδ keeps) back (abs_nonneg _) (abs_nonneg _)
  omega

/-- Every curve is an arc at any given puncture, pushed off it (compare Lemma A.2 of note 000179 on braids). -/
theorem IsCurve.exists_runsBeside (h : T.IsCurve γ) (x : Cusp) : ∃ β ∈ T.saturate {γ}, T.RunsBeside β x := by
  have hR := h.isCurveSystem
  have hV := hR.isRegion_regionAt x
  obtain ⟨α, mem⟩ : ∃ α, α ∈ regionAt (T.saturate {γ}) x :=
    (em _).elim (⟨γ, ·⟩) fun left => ⟨_, (hV.inv_mem_iff γ (subset_saturate rfl)).2 left⟩
  obtain ⟨α, wall, -⟩ := hR.exists_wall hV mem
  obtain ⟨β, wall, -, beside⟩ := hR.exists_runsBeside wall
  exact ⟨_, hR.inv_mem β wall.1.1, beside⟩

end Triangulation

end MappingClasses
