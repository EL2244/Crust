import MappingClasses.Closed.Periodic.Orbit
import MappingClasses.Closed.Twists
import MappingClasses.Closed.Words.Homotopy
import MappingClasses.Cutting.Canonical
import MappingClasses.Frames.Twists

/-!
# Drawing the orbit of a reducing curve

Curves that are disjoint on the closed surface may be given by preimages that cross. We put the puncture on one of them,
and want the preimages of the others that miss its arc, as in (8.1). The twist about such a curve has a lift that fixes
the arc, and the preimage is in the canonical reduction system of that lift. (The paper uses Lemma 8.4 here.)
-/

noncomputable section

namespace MappingClasses

open Complexity Equiv Triangulation

namespace Lines

variable {T : Triangulation} {W : Set T.Circle} {a : Chord} {γ : Lift}

/-- The canonical reduction system of the twist about `γ`, once it has been pushed so as to fix the arc `a`. -/
private def redraw (T : Triangulation) (a : Chord) (γ : Lift) : List Lift :=
  let τ := canFind_twist.run (T, γ, ⟨1⟩)
  canFind_crs.run (T, (canFind_pushBetween.run (T, τ.1 • a, a)).1 * τ)

/-- Apart from the two curves beside `a`, this gives just the preimage of the curve `γ` that misses `a`. -/
private theorem redraw_spec [T.IsClosed] (hW : T.IsWallSystem W) (ha : T.IsArc a) (hγ : T.IsCurve γ.1)
    (here : T.point a ∈ W) (mem : T.axis γ.1 ∈ W) : T.curves (redraw T a γ) ⊆ T.curvesOver W a ∧
      T.curvesOver (T.axis γ.1).walls a ⊆ T.pushOffs a ∪ T.curves (redraw T a γ) := by
  obtain ⟨δ, hδ, eq⟩ := canFind_twist.spec (T, γ, ⟨1⟩) hγ
  unfold redraw
  generalize canFind_twist.run _ = τ at eq
  rw [zpow_one] at eq
  have twist := hγ.isLift_twist
  have hτ : IsLift T T τ.1 := eq ▸ twist.deck_mul hδ
  have act : T.act τ.1 = T.act (T.twist γ.1) := by rw [eq, act_deck_mul hδ twist]
  obtain ⟨push, found⟩ := canFind_pushBetween.spec (T, τ.1 • a, a) ⟨‹_›, ha.map hτ, ha⟩
  dsimp only at push found ⊢
  generalize (canFind_pushBetween.run _).1 = P at push found
  have hφ := push.isLift.mul hτ
  obtain ⟨p, hp, back⟩ := hγ.sameCurve_act_twist fun y hy => hW.not_transverse _ here y (hW.walls_subset mem hy)
  rw [← act, act_point hτ ha] at back
  have fixed : T.act (P.1 * τ.1) (T.point a) = T.point a := (act_point hφ ha).trans (found ⟨p, hp, back.symm⟩).point_eq
  have walls : T.closedCrs (P.1 * τ.1) = (T.axis γ.1).walls := hγ.closedCrs_twist ▸ IsClosedPower.closedCrs_eq
    ⟨hφ, 1, Nat.one_pos, _, push_mem_pi push.mem, by rw [act_mul push.isLift hτ, push.act_eq, act, pow_one]⟩ twist
  rw [show T.curves _ = T.crs (P.1 * τ.1) from (canFind_crs.spec (T, P * τ) hφ).1]
  refine ⟨fun β hβ => (em (β ∈ T.pushOffs a)).elim (hW.pushOffs_subset ha here ·) fun new => ?_, ?_⟩
  · exact (ha.mem_curvesOver_of_mem_crs hφ fixed hβ new).imp_right (.imp_right fun h => hW.walls_subset mem (walls ▸ h))
  rintro β ⟨hβ, avoids, canonical⟩
  rw [← walls] at canonical
  exact (em _).imp_right fun new => ha.mem_crs_of_avoids hφ fixed hβ avoids new canonical.1 fun δ hδ avoids' finite =>
    mt (ha.transverse_of_crosses hβ hδ avoids avoids') (canonical.2 _ finite)

/-- If a curve crosses none of its images, then no two of its images cross. -/
theorem HasPeriod.isWallSystem [T.IsClosed] {f : Perm Cusp} {q : ℕ} {x : T.Circle} (period : HasPeriod T f q)
    (reduces : T.Reduces f x) : T.IsWallSystem (T.lines f x) where
  rev_mem _ := (period.fewCurves x).rev_mem
  apply_mem _ mem _ hp := (apply_mem_lines (pi_le_extended hp)).2 mem
  not_transverse := by
    rintro y ⟨g, hg, hy⟩ z ⟨h, hh, hz⟩
    have apart := mt (Circle.transverse_apply_iff (period.le_mod hg)).1 (reduces _ (mul_mem (inv_mem hg) hh))
    rw [← Perm.mul_apply, mul_inv_cancel_left] at apart
    rw [← Circle.rev_apply (period.le_mod hg)] at hy
    rw [← Circle.rev_apply (period.le_mod hh)] at hz
    rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;> simp only [Circle.Transverse, Circle.rev_rev] <;>
      by_picture [apart]

/-- Given a curve that crosses none of its images, one can find a preimage of its orbit, with the puncture on the
curve. -/
theorem canFind_orbitSystem : CanFind
    (fun ((T, f, q, a) : Triangulation × Lift × ℕ × Chord) =>
      T.IsClosed ∧ HasPeriod T f.1 q ∧ T.IsArc a ∧ T.Reduces f.1 (T.point a))
    fun (T, f, _, a) (L : List Lift) =>
      T.IsCurveSystem (T.curves L) ∧ T.pushOffs a ⊆ T.curves L ∧ T.axis '' T.curves L = T.lines f.1 (T.point a) := by
  refine ⟨fun (T, f, q, a) => [toLift (T.along a.swap), toLift (T.along a)] ++
    (List.range q).flatMap fun j => redraw T a (T.power f j * toLift (T.along a.swap) * (T.power f j)⁻¹),
    by polytime, ?_⟩
  rintro ⟨T, f, q, a⟩ ⟨_, period, ha, reduces⟩
  have hf := period.isLift
  have hW := period.isWallSystem reduces
  have beside {b} (hb : T.IsArc b) : (toLift (T.along b)).1 = T.beside b.swap := by
    rw [hb.along_eq, coe_toLift (deck_le_lifts hb.swap.beside_mem)]
  have right : _ = T.beside a := beside ha.swap
  simp only [hf.power_eq]
  rw [curves_append, show T.curves [toLift (T.along a.swap), toLift (T.along a)] = T.pushOffs a by
    simp [curves, pushOffs, saturate, right, beside ha]]
  generalize toLift (T.along a.swap) = β at right
  have image (j : ℕ) : (f ^ j * β * (f ^ j)⁻¹).1 = f.1 ^ j * T.beside a * (f.1 ^ j)⁻¹ := by simp [right]
  have same (j : ℕ) : ((T.act f.1 ^ j) (T.point a)).SameCurve (T.axis (f ^ j * β * (f ^ j)⁻¹).1) := by
    rw [image, ← act_pow hf]
    exact (ha.sameCurve_axis_beside.apply (act_mem_mod (hf.pow j))).trans
      (ha.isCurve_beside.sameCurve_act_axis (hf.pow j))
  have spec (j : ℕ) := redraw_spec hW ha (image j ▸ ha.isCurve_beside.conj (hf.pow j)) self_mem_lines
    (hW.mem_of_sameCurve ⟨_, pow_mem_extended j, .inl rfl⟩ (same j))
  generalize hR : T.pushOffs a ∪ T.curves _ = R
  have sub : R ⊆ T.curvesOver (T.lines f.1 (T.point a)) a := by
    refine hR ▸ Set.union_subset (hW.pushOffs_subset ha self_mem_lines) fun δ ⟨γ, mem, lift⟩ => ?_
    obtain ⟨j, -, mem⟩ := List.mem_flatMap.1 mem
    exact (spec j).1 ⟨γ, mem, lift⟩
  suffices eq : R = T.curvesOver (T.lines f.1 (T.point a)) a from
    eq ▸ ⟨hW.isCurveSystem ha, hW.pushOffs_subset ha self_mem_lines, hW.image_curvesOver ha self_mem_lines⟩
  refine sub.antisymm fun δ ⟨hδ, avoids, line⟩ => ?_
  obtain ⟨j, lt, wall⟩ := period.mem_lines_iff.1 line
  exact hR ▸ ((spec j).2 ⟨hδ, avoids, Circle.walls_eq (same j).mem_walls ▸ wall⟩).imp_right
    fun ⟨γ, mem, lift⟩ => ⟨γ, List.mem_flatMap.2 ⟨j, List.mem_range.2 lt, mem⟩, lift⟩

end Lines

end MappingClasses
