import MappingClasses.Compute.Searching
import MappingClasses.Tracing.Curves

/-!
# An edge across a curve, and the first strand on it

The axis of `γ` passes through the median of three consecutive cusps in an orbit of `γ`, which gives an edge that
crosses it. Following the strand at position `0` then gives the axis of the same curve that is nearest to the beginning
of this edge.
-/

noncomputable section

namespace MappingClasses

open Complexity Equiv

open Strand Triangulation

/-- One can find an edge that crosses a given axis. -/
theorem canFind_edgeAcross : CanFind (fun ((T, γ) : Triangulation × Lift) => T.IsCurve γ.1)
    fun (_, γ) (E : Chord) => Farey E.1 E.2 ∧ E.1 ∈ leftOf γ.1 ∧ E.2 ∉ leftOf γ.1 := by
  let edge (γ : Lift) : Chord := let t := canFind_median.run (⊤, γ.1 ⊤, γ.1 (γ.1 ⊤)); (t.1, t.2.1)
  have crosses {γ : Lift} (hyp : IsHyperbolic γ.1) (right : ⊤ ∉ leftOf γ.1) :
      Farey (edge γ).1 (edge γ).2 ∧ (edge γ).1 ∈ leftOf γ.1 ∧ (edge γ).2 ∉ leftOf γ.1 := by
    obtain ⟨x, hx⟩ := hyp.exists_left
    obtain ⟨t, amid⟩ := canFind_median.spec (⊤, γ.1 ⊤, γ.1 (γ.1 ⊤)) (show Ccw .. by
      by_picture [hyp.ccw_right hx right, hyp.ccw_right hx (mt hyp.apply_mem_leftOf.1 right)])
    exact ⟨t.farey, hyp.median_sides right t amid⟩
  classical
  refine ⟨fun (_, γ) => if ⊤ ∈ leftOf γ.1 then (edge γ⁻¹).swap else edge γ, by polytime, fun (T, γ) curve => ?_⟩
  have hyp := IsCurve.isHyperbolic curve
  dsimp only
  split_ifs with left
  · obtain ⟨edge, hx, hy⟩ := crosses (γ := γ⁻¹) hyp.inv fun right => hyp.mem_leftOf_inv.1 right left
    exact ⟨edge.symm, not_not.1 (mt hyp.mem_leftOf_inv.2 hy), hyp.mem_leftOf_inv.1 hx⟩
  · exact crosses hyp left

/-- One can find an edge that a given curve crosses, and the first lift of the curve along it. -/
theorem canFind_firstAxis : CanFind (fun ((T, γ) : Triangulation × Lift) => T.IsCurve γ.1)
    fun (T, γ) ((x, y, β) : Cusp × Cusp × Lift) => Farey x y ∧ β.1 ∈ T.curves [γ] ∧ x ∈ leftOf β.1 ∧ y ∉ leftOf β.1 ∧
      ∀ α ∈ T.curves [γ], x ∈ leftOf α → leftOf α ⊆ leftOf β.1 → α = β.1 := by
  refine canFind_edgeAcross.bind ⟨fun ((T, γ), E) =>
    (E.1, E.2, toLift (carry E (T.follow (canFind_systemCode.run (T, [γ])) E 0))),
    by polytime, fun ((T, γ), x, y) ⟨curve, edge, hx, hy⟩ => ?_⟩
  have system : T.IsCurveSystem (T.curves [γ]) := by simpa [curves, saturate] using IsCurve.isCurveSystem curve
  have family := system.isSideFamily
  obtain ⟨s, hs, first⟩ := family.exists_position_eq (x := x) (y := y) (k := 0) ((Nat.succ_pos _).trans_eq
    (family.position_add_position_neg (s := ofAxis γ.1) (across_ofAxis ▸ ⟨γ.1, ⟨mem_curves (by simp), hx, hy⟩, rfl⟩)))
  obtain ⟨β, ⟨hβ, hx, hy⟩, rfl⟩ := across_ofAxis ▸ hs
  have mem := (system.isCurve β hβ).mem
  dsimp only
  rw [(canFind_systemCode.spec (T, [γ]) system : _ = _), ← first, system.follow_eq hβ edge hx hy,
    carry_eq (c := (x, y)) (deck_le_modular mem) edge.ne rfl rfl, coe_toLift (deck_le_lifts mem)]
  refine ⟨edge, hβ, hx, hy, fun α hα left sub => system.eq_of_leftOf_eq hα hβ (sub.antisymm (ofAxis_le_iff.1 ?_))⟩
  refine ((ofAxis_le_iff.2 sub).eq_or_lt.resolve_right fun lt => ?_).ge
  have := family.position_lt_position (x := x) (y := y) (across_ofAxis ▸ ⟨α, ⟨hα, left, mt (sub ·) hy⟩, rfl⟩) lt
  omega

end MappingClasses
