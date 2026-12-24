import MappingClasses.Frames.Crossings
import MappingClasses.Curves.Beside
import MappingClasses.Curves.Systems
import MappingClasses.Tracing.FirstAxis

/-!
# Curves as arcs

Follow an edge to its first crossing with a curve, go once around the curve, and return. This is a simple arc that *runs
beside* the curve, in the sense that pushing it off its puncture gives the curve (`canFind_runsBeside`). It is the first
step of "drawing curves" in Section 6.4, for a single curve.

In a triangulation that contains the arc, an edge can cross the curve only near its two ends, where the curve passes the
puncture. So the axes that an edge crosses can be written down. This lets us carry any axis of the curve to any other,
and decide whether two axes cover the same curve.
-/

noncomputable section

namespace MappingClasses

open Complexity Equiv

namespace Triangulation

variable {T : Triangulation} {α β γ : Perm Cusp} {p q x : Cusp}

/-- The deck transformation that takes the chord `a` to its first lift on the left of the chord `c`. -/
def carryNext (T : Triangulation) (a c : Chord) : Perm Cusp := carry a (c.1, T.nextLift c a)

/-- Suppose that a chord does not cross the arc beside a curve. It can leave the left side of an axis of the curve only
at its very beginning, and we know which axis that is. -/
theorem RunsBeside.carryNext_spec (h : T.RunsBeside β x) (curve : T.IsCurve β) (apart : T.Apart (p, q) (x, β x))
    (same : T.SameCurve β α) (left : p ∈ leftOf α) (right : q ∉ leftOf α) :
    let δ := T.carryNext (x, β x) (p, q)
    δ ∈ T.deck ∧ δ * β * δ⁻¹ = α ∧ T.RunsBeside α p := by
  obtain ⟨δ, hδ, rfl, rfl⟩ : ∃ δ ∈ T.deck, δ * β * δ⁻¹ = α ∧ δ x = p := by
    have ne := (same.isCurve curve).apply_ne
    obtain ⟨δ, hδ, rfl⟩ := same
    obtain ⟨k, meets⟩ := (h.conj (.of_mem hδ)).of_separates (a := (p, q)) ne left right
    have mem := mul_mem hδ (zpow_mem h.mem k)
    simp only [conj_zpow, Perm.mul_apply, Perm.coe_inv, symm_apply_apply] at meets
    exact ⟨δ * β ^ k, mem, by group, (meets.resolve_right (apart _ mem)).symm⟩
  have beside := h.conj (.of_mem hδ)
  have order := (T.preservesOrder_of_mem (inv_mem (T.loop_mem (δ x)))) beside.ccw_loop
  have ccw := beside.ccw
  have image : (δ * β * δ⁻¹) (δ x) = δ (β x) := by simp
  have axis := (same.isCurve curve).isHyperbolic
  have after := axis.ccw_left left right
  have before := axis.inv.ccw_right (axis.mem_leftOf_inv.2 right) (axis.mem_leftOf_inv.not.2 (not_not.2 left))
  rw [Perm.inv_eq_iff_eq.2 (T.loop_apply_self _).symm, Perm.coe_inv (T.loop _), symm_apply_apply] at order
  rw [image] at order after
  have next : T.nextLift (δ x, q) (x, β x) = δ (β x) :=
    nextLift_eq ⟨δ, hδ, rfl, rfl⟩ after.rotate.rotate (order.trans before.rotate).asymm
  rw [carryNext, next, carry_eq (T.deck_le_modular hδ) h.isArc.ne rfl rfl]
  exact ⟨hδ, rfl, beside⟩

end Triangulation

/-- Two edges of another triangulation do not cross. -/
theorem IsLift.apart_of_farey {T T' : Triangulation} {φ : Perm Cusp} {p q : Cusp} {a : Chord} (hφ : IsLift T T' φ)
    (edge : Farey p q) (ha : Farey (φ a.1) (φ a.2)) : T.Apart (φ⁻¹ p, φ⁻¹ q) a :=
  (Triangulation.apart_smul_iff hφ).1 (Triangulation.apart_of_farey (by simpa [smul_chord] using edge) ha)

/-- Once the arc beside an axis `β` is known, one can carry `β` to any other axis of the curve. -/
private theorem canFind_carry :
    CanFind (fun ((T, x, β, α) : Triangulation × Cusp × Lift × Lift) =>
        T.RunsBeside β.1 x ∧ T.IsCurve β.1 ∧ T.SameCurve β.1 α.1)
      fun (T, _, β, α) (δ : Lift) => δ.1 ∈ T.deck ∧ δ.1 * β.1 * δ.1⁻¹ = α.1 := by
  refine ⟨fun (T, x, β, α) =>
    let F := canFind_frame.run (T, [(x, β.1 x)])
    let E := canFind_edgeAcross.run (F.1, F.2 * α * F.2⁻¹)
    toLift (T.carryNext (x, β.1 x) (F.2.1⁻¹ E.1, F.2.1⁻¹ E.2)), by polytime, fun (T, x, β, α) ⟨h, curve, same⟩ => ?_⟩
  obtain ⟨hφ, edges⟩ := canFind_frame.spec (T, [(x, β.1 x)]) (h.isArc.isArcSystem.mono fun _ => List.mem_singleton.1)
  dsimp only at hφ edges ⊢
  generalize canFind_frame.run _ = F at *
  obtain ⟨edge, left, right⟩ := canFind_edgeAcross.spec (F.1, F.2 * α * F.2⁻¹) ((same.isCurve curve).conj hφ)
  generalize canFind_edgeAcross.run _ = E at *
  obtain ⟨mem, eq, -⟩ := h.carryNext_spec curve (hφ.apart_of_farey edge (edges _ List.mem_cons_self)) same
    ((mem_leftOf_conj hφ.preservesOrder).1 left) (mt (mem_leftOf_conj hφ.preservesOrder).2 right)
  exact (coe_toLift (T.deck_le_lifts mem)).symm ▸ ⟨mem, eq⟩

/-- Every curve is a simple arc, pushed off its puncture to one side or the other, and one can find the arc. -/
theorem canFind_runsBeside : CanFind (fun ((T, γ) : Triangulation × Lift) => T.IsCurve γ.1)
    fun (T, γ) ((x, β) : Cusp × Lift) => (β = γ ∨ β = γ⁻¹) ∧ T.RunsBeside β.1 x := by
  classical
  refine ⟨fun (T, γ) =>
    -- The arc runs beside the first axis on an edge. We carry that axis to `γ`, or failing that to `γ⁻¹`.
    let first := canFind_firstAxis.run (T, γ)
    let δ := canFind_carry.run (T, first.1, first.2.2, γ)
    let δ' := canFind_carry.run (T, first.1, first.2.2, γ⁻¹)
    if δ.1 ∈ T.deck ∧ δ.1 * first.2.2.1 * δ.1⁻¹ = γ.1 then (δ.1 first.1, γ) else (δ'.1 first.1, γ⁻¹), by polytime,
    fun (T, γ) curve => ?_⟩
  obtain ⟨edge, mem, left, right, nearest⟩ := canFind_firstAxis.spec (T, γ) curve
  dsimp only at edge mem left right nearest ⊢
  generalize (canFind_firstAxis.run (T, γ)).1 = x, (canFind_firstAxis.run (T, γ)).2.2 = β at *
  have system : T.IsCurveSystem (T.curves [γ]) := by simpa [T.curves_eq_saturate] using curve.isCurveSystem
  have hβ := system.isCurve _ mem
  have wall : β.1⁻¹ ∈ walls (regionAt (T.curves [γ]) x) := by
    refine ⟨⟨system.inv_mem _ mem, fun h => hβ.isHyperbolic.mem_leftOf_inv.1 h left⟩, fun α ⟨hα, hx⟩ sub => ?_⟩
    have axis := system.isHyperbolic hα
    exact inv_eq_iff_eq_inv.1 <| nearest _ (system.inv_mem _ hα) (axis.mem_leftOf_inv.2 hx)
      ((axis.leftOf_inv_subset hβ.isHyperbolic.inv).2 sub)
  have beside : T.RunsBeside β.1 x := system.runsBeside wall (hβ.isHyperbolic.mem_leftOf_inv.2 right)
    fun δ hδ _ => edge.not_linked (edge.map (T.deck_le_modular hδ))
  split
  next h => exact ⟨.inl rfl, h.2 ▸ beside.conj (.of_mem h.1)⟩
  next h =>
    have same : T.SameCurve γ.1 β.1 ∨ T.SameCurve γ.1⁻¹ β.1 := by simpa [Triangulation.curves] using mem
    obtain ⟨hδ, eq⟩ := canFind_carry.spec (T, x, β, γ⁻¹) ⟨beside, hβ,
      (same.resolve_left fun same => h (canFind_carry.spec (T, x, β, γ) ⟨beside, hβ, same.symm⟩)).symm⟩
    exact ⟨.inr rfl, eq ▸ beside.conj (.of_mem hδ)⟩

/-- One can find a deck transformation that takes one axis of a curve to another. -/
theorem canFind_curveConjugator :
    CanFind (fun ((T, γ, γ') : Triangulation × Lift × Lift) => T.IsCurve γ.1 ∧ T.SameCurve γ.1 γ'.1)
      fun (T, γ, γ') (δ : Lift) => δ.1 ∈ T.deck ∧ δ.1 * γ.1 * δ.1⁻¹ = γ'.1 := by
  classical
  refine ⟨fun (T, γ, γ') =>
    let arc := canFind_runsBeside.run (T, γ)
    canFind_carry.run (T, arc.1, arc.2, if arc.2 = γ then γ' else γ'⁻¹), by polytime,
    fun (T, γ, γ') ⟨curve, same⟩ => ?_⟩
  obtain ⟨eq, beside⟩ := canFind_runsBeside.spec (T, γ) curve
  dsimp only at eq beside ⊢
  generalize (canFind_runsBeside.run (T, γ)).1 = x, (canFind_runsBeside.run (T, γ)).2 = β at *
  split
  next eq => exact eq ▸ canFind_carry.spec (T, x, β, γ') ⟨beside, eq ▸ curve, eq ▸ same⟩
  next ne =>
    obtain rfl := eq.resolve_left ne
    exact (canFind_carry.spec (T, x, γ⁻¹, γ'⁻¹) ⟨beside, curve.inv, same.inv⟩).imp_right fun eq => by
      simpa [mul_assoc] using congrArg (·⁻¹) eq

/-- One can decide whether `γ'` is an axis of the same oriented curve as `γ`. -/
theorem canFind_sameCurve : CanFind (fun ((T, γ, _) : Triangulation × Lift × Lift) => T.IsCurve γ.1)
    fun (T, γ, γ') (b : Bool) => b ↔ T.SameCurve γ.1 γ'.1 := by
  classical
  exact ⟨fun (T, γ, γ') =>
    let δ := canFind_curveConjugator.run (T, γ, γ')
    δ.1 ∈ T.deck ∧ δ.1 * γ.1 * δ.1⁻¹ = γ'.1, by polytime, fun (T, γ, γ') curve => decide_eq_true_iff.trans
      ⟨fun h => ⟨_, h⟩, fun same => canFind_curveConjugator.spec (T, γ, γ') ⟨curve, same⟩⟩⟩

end MappingClasses
