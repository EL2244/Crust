import MappingClasses.Closed.Words.Rooms
import MappingClasses.Frames.Twists
import MappingClasses.Frames.Crossings

/-!
# Pushing along a simple arc

A push along a simple arc is a product of two commuting twists, so its powers can be computed with the exponent in
binary. They move the other points of the circle monotonically, and fast enough that bisection finds the power at which
one point passes another. The paper locates such an exponent by Ivanov's inequality instead (Fact 8.13).
-/

noncomputable section

namespace MappingClasses

open Complexity Equiv

/-- The class `P` pushes the puncture around the loop `δ`. -/
structure Triangulation.Pushes (T : Triangulation) (P δ : Perm Cusp) : Prop where
  isLift : IsLift T T P
  mem : δ ∈ T.deck
  act_eq : T.act P = T.push δ

/-- The cusp that stands for a simple arc on the circle of the closed surface. -/
def Triangulation.direction (T : Triangulation) (a : Chord) : Cusp :=
  let q := (T.carryCusp a.1 ⊤).1 a.2
  (T.loop ⊤ ^ (canFind_wholeTurns.run (T, ⊤, 0, q)).val)⁻¹ q

@[ptime] theorem ptime_direction {A : Type} {e : A → Tree} {T : A → Triangulation} {a : A → Chord} (hT : PTime e T)
    (ha : PTime e a) : PTime e fun i => (T i).direction (a i) := by
  unfold Triangulation.direction
  polytime

namespace Triangulation

variable {T : Triangulation} [T.IsClosed] {a b c : Chord}

theorem IsArc.direction_eq (ha : T.IsArc a) : T.direction a = (T.point a).1 := by
  have mem := T.carryCusp_mem a.1 ⊤
  have top := T.carryCusp_apply_of_isClosed a.1 ⊤
  dsimp only [direction]
  generalize (T.carryCusp a.1 ⊤).1 = δ at *
  obtain ⟨low, high⟩ := canFind_wholeTurns.spec (T, ⊤, 0, δ a.2) ⟨by decide, top ▸ δ.injective.ne ha.ne.symm⟩
  generalize (canFind_wholeTurns.run _).val = k at *
  have back := inv_mem (zpow_mem (T.loop_mem ⊤) k)
  have fixed : (T.loop ⊤ ^ k)⁻¹ ⊤ = ⊤ := Perm.inv_eq_iff_eq.2 (T.zpow_loop_apply_self ⊤ k).symm
  rw [← ccw_apply_iff back, fixed, ← Perm.mul_apply _ (_ ^ _)] at low high
  rw [inv_mul_cancel, Perm.one_apply] at low
  rw [zpow_add_one, inv_mul_cancel_left] at high
  exact WithinTurn.eq_of_sameArc ⟨by by_picture [low, high, farey_base.ne], high⟩ (T.point a).withinTurn
    (.trans (.symm ⟨_, mul_mem back mem, by rw [Perm.mul_apply, top, fixed], rfl⟩) ha.sameArc_point)

/-- Algorithms compare points of the circle by their directions. -/
theorem ccw_direction (ha : T.IsArc a) (hb : T.IsArc b) (hc : T.IsArc c) :
    Ccw (T.direction a) (T.direction b) (T.direction c) ↔ Ccw (T.point a) (T.point b) (T.point c) := by
  rw [ha.direction_eq, hb.direction_eq, hc.direction_eq]
  rfl

/-- A power of a push is the quotient of the powers of the twists on the two sides of the arc. -/
theorem IsArc.zpow_push_eq (ha : T.IsArc a) (k : ℤ) :
    (T.point a).push ^ k = T.act (T.twist (T.beside a.swap)) ^ k * (T.act (T.twist (T.beside a)) ^ k)⁻¹ := by
  have twisting := ha.isTwisting_pushTwists
  have part (s : ℤ) : T.IsTwisting (T.pushOffs a) fun β => if T.pushTwists a β = s then k * s else 0 :=
    ⟨twisting.isCurveSystem, fun γ h => by rw [twisting.inv γ h], fun γ h δ hδ => by rw [twisting.conj γ h δ hδ]⟩
  have single {γ : Perm Cusp} (hγ : T.IsCurve γ) (s : ℤ) (sub : T.saturate {γ} ⊆ T.pushOffs a)
      (sign : ∀ β ∈ T.pushOffs a, T.pushTwists a β = s ↔ β ∈ T.saturate {γ}) :
      T.act (multitwist (T.pushOffs a) fun β => if T.pushTwists a β = s then k * s else 0) =
        T.act (T.twist γ) ^ (k * s) := by
    rw [← act_zpow hγ.isLift_twist, hγ.twist_zpow,
      ← (part s).multitwist_congr (d' := fun _ => k * s) hγ.isCurveSystem sub
      (fun β h => (ite_eq_left ((sign β (sub h)).2 h)).symm) fun β h no => ite_eq_right (mt (sign β h).1 no)]
    simp [saturate]
  have sum : (fun β => k * T.pushTwists a β) =
      (fun β => if T.pushTwists a β = 1 then k * 1 else 0) + fun β => if T.pushTwists a β = -1 then k * -1 else 0 := by
    funext β
    by_cases h : β ∈ T.saturate {T.beside a} <;> simp [pushTwists, h]
  rw [← ha.act_multitwist, ← act_zpow twisting.isLift, twisting.multitwist_zpow, sum,
    (part 1).multitwist_add (part (-1)), act_mul (part 1).isLift (part (-1)).isLift,
    single ha.swap.isCurve_beside 1 (fun _ h => mem_pushOffs_iff.2 (.inr h)) fun β h =>
      ⟨fun eq => (mem_pushOffs_iff.1 h).resolve_left fun h => by simp [pushTwists, h] at eq,
        ha.pushTwists_of_mem_swap⟩,
    single ha.isCurve_beside (-1) (fun _ h => mem_pushOffs_iff.2 (.inl h)) fun β _ => by simp [pushTwists]]
  simp

end Triangulation

open Triangulation

/-- One can push any number of times along a simple arc. -/
theorem canFind_pushPow : CanFind (fun ((T, a, _) : Triangulation × Chord × Binary ℤ) => T.IsClosed ∧ T.IsArc a)
    fun (T, a, k) (P : Lift) => IsLift T T P.1 ∧ T.act P.1 = (T.point a).push ^ k.val := by
  refine ⟨fun (T, a, k) =>
    canFind_twist.run (T, toLift (T.along a), k) * (canFind_twist.run (T, toLift (T.along a.swap), k))⁻¹,
    by polytime, ?_⟩
  rintro ⟨T, a, k⟩ ⟨closed, ha⟩
  have twist {b : Chord} (hb : T.IsArc b) : IsLift T T (canFind_twist.run (T, toLift (T.along b), k)).1 ∧
      T.act (canFind_twist.run (T, toLift (T.along b), k)).1 = T.act (T.twist (T.beside b.swap)) ^ k.val := by
    have val := (coe_toLift (deck_le_lifts hb.isCurve_along.mem)).trans hb.along_eq
    obtain ⟨δ, hδ, eq⟩ :=
      canFind_twist.spec (T, toLift (T.along b), k) (by simpa only [val] using hb.swap.isCurve_beside)
    have lift := hb.swap.isCurve_beside.isLift_twist
    rw [eq, val, act_mul (.of_mem hδ) (lift.zpow _), act_of_mem hδ, one_mul, act_zpow lift]
    exact ⟨(lift.zpow _).deck_mul hδ, rfl⟩
  obtain ⟨left, eq⟩ := twist ha
  obtain ⟨right, eq'⟩ := twist ha.swap
  refine ⟨left.mul right.inv, (act_mul left right.inv).trans ?_⟩
  rw [act_inv right, eq, eq', Prod.swap_swap, ha.zpow_push_eq]

/-- This many pushes along any arc take one of two arcs on the same side of it past the other. -/
def Triangulation.pushesBetween (T : Triangulation) (a b : Chord) : ℕ := (canFind_arcInter.run (T, a, b)).val + 3

theorem Triangulation.pushesBetween_eq {T : Triangulation} [T.IsClosed] {a b : Chord} (ha : T.IsArc a)
    (hb : T.IsArc b) : T.pushesBetween a b = T.arcInter (T.point a).chord (T.point b).chord + 3 :=
  congrArg (· + 3) ((canFind_arcInter.spec (T, a, b) hb).trans (arcInter_congr ha.sameArc_point hb.sameArc_point))

/-- If `y` and `z` lie on the left of the wall `x`, one can find the last push along `x` that does not take `y` past
`z`. -/
theorem canFind_pushFloor : CanFind
    (fun ((T, x, y, z) : Triangulation × Chord × Chord × Chord) => T.IsClosed ∧ T.IsArc x ∧ T.IsArc y ∧ T.IsArc z ∧
      T.point y ∈ (T.point x).side ∧ T.point z ∈ (T.point x).side)
    fun (T, x, y, z) (k : Binary ℤ) => ¬ Ccw (T.point x) (((T.point x).push ^ k.val) (T.point y)) (T.point z) ∧
      Ccw (T.point x) (((T.point x).push ^ (k.val + 1)) (T.point y)) (T.point z) := by
  refine ⟨fun (T, x, y, z) => ⟨bisect (fun n => ¬ Ccw (T.direction x)
    (T.direction ((canFind_pushPow.run (T, x, ⟨n - T.pushesBetween y z⟩)).1 • y)) (T.direction z))
    (T.pushesBetween y z + T.pushesBetween z y) - T.pushesBetween y z⟩, by polytime, ?_⟩
  rintro ⟨T, x, y, z⟩ ⟨closed, hx, hy, hz, sy, sz⟩
  have test (k : ℤ) : Ccw (T.direction x) (T.direction ((canFind_pushPow.run (T, x, ⟨k⟩)).1 • y)) (T.direction z) ↔
      Ccw (T.point x) (((T.point x).push ^ k) (T.point y)) (T.point z) := by
    obtain ⟨lift, eq⟩ := canFind_pushPow.spec (T, x, ⟨k⟩) ⟨closed, hx⟩
    rw [ccw_direction hx (hy.map lift) hz, ← act_point lift hy, eq]
  have back := Circle.ccw_pow_push sz sy (pushesBetween_eq hy hz).ge
  have forth := Circle.ccw_pow_push sy sz (pushesBetween_eq hz hy).ge
  simp only [test]
  generalize T.pushesBetween y z = m, T.pushesBetween z y = n at back forth
  obtain ⟨-, before, after⟩ := bisect_spec (N := m + n)
    (p := fun k => ¬ Ccw (T.point x) (((T.point x).push ^ (k - m : ℤ)) (T.point y)) (T.point z))
    (by simpa using ((Circle.ccw_zpow_push_iff (-m)).2 back).asymm) (by simpa using forth)
  exact ⟨before, by rwa [not_not, Nat.cast_succ, add_sub_right_comm] at after⟩

/-- One can find a point on the left of a wall. In a triangulation that contains the arc, the next edge is one. -/
theorem canFind_mem_side : CanFind (fun ((T, a) : Triangulation × Chord) => T.IsClosed ∧ T.IsArc a)
    fun (T, a) (b : Chord) => T.IsArc b ∧ T.point b ∈ (T.point a).side := by
  refine ⟨fun (T, a) =>
    let φ := (canFind_frame.run (T, [a])).2.1
    φ⁻¹ • (φ a.1, apex (φ a.1) (φ a.2)), by polytime, ?_⟩
  rintro ⟨T, a⟩ ⟨closed, ha⟩
  have spec := canFind_frame.spec (T, [a]) (by simpa using ha.isArcSystem)
  dsimp only
  generalize canFind_frame.run _ = frame at spec
  obtain ⟨T', φ⟩ := frame
  obtain ⟨hφ, edge⟩ := spec
  have := hφ.isClosed
  replace edge := edge a (.head _)
  have hb : T'.IsArc (φ.1 a.1, apex (φ.1 a.1) (φ.1 a.2)) := isArc_of_farey edge.triangle.rotate.rotate.farey.symm
  have side := hφ.inv.preservesOrder_circle ((inSector_apex (D := φ.1 • a) edge).mem_side (ha.map hφ) hb)
  rw [← hφ.inv.rev_circle, hφ.inv.circle_point (ha.map hφ), inv_smul_smul] at side
  exact ⟨hb.map hφ.inv, hφ.inv.circle_point hb ▸ side⟩

end MappingClasses
