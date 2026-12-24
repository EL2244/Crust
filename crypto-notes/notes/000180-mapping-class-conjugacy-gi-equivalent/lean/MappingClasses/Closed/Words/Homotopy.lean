import MappingClasses.Closed.Words.Rays
import MappingClasses.Frames.Curves

/-!
# Homotopy and isotopy on the closed surface

If the arc `b` is the image of the edge `ℓ` under a push, then `b` is one of the walls of `ℓ`. Take two rays that end on
opposite sides of `b`. One of them has to cross it, and bisection finds the place, and with it the push. This decides
whether two curves or two classes of the closed surface are equal. The paper moves the puncture along a path in the
curve graph instead (Lemmas 8.3 and 8.4).
-/

noncomputable section

namespace MappingClasses

open Complexity Equiv

open Triangulation

/-- If `b` is a wall of the edge `ℓ`, with the same direction, one can find a trail that ends on it. -/
private theorem canFind_pushFromEdge :
    CanFind (fun ((T, ℓ, b) : Triangulation × Chord × Chord) => T.IsClosed ∧ Farey ℓ.1 ℓ.2 ∧ T.IsArc b)
      fun (T, ℓ, b) (t : Trail) => (∃ p ∈ T.pi, p (T.point ℓ) = T.point b) →
        T.IsArc (⊤, t.1) ∧ T.site (T.tip t) (T.point ℓ) = T.point b := by
  refine ⟨fun (T, ℓ, b) => (Trail.change (fun t => Ccw (T.direction b) (T.direction (T.arcAt ℓ t)) (T.direction b.swap))
    (canFind_approach.run (T, ℓ, b, canFind_mem_side.run (T, b), b.swap))
    (canFind_approach.run (T, ℓ, b.swap, canFind_mem_side.run (T, b.swap), b))).2, by polytime, ?_⟩
  rintro ⟨T, ℓ, b⟩ ⟨closed, edge, hb⟩ ⟨p, hp, eq⟩
  have hℓ := T.isArc_of_farey edge
  have wall : T.point b ∈ (T.point ℓ).walls := ⟨p, hp, .inl eq.symm⟩
  obtain ⟨hs, x, hx, left⟩ := hℓ.approach_side hb
  obtain ⟨ht, y, hy, right⟩ := hℓ.approach_side hb.swap
  rw [hb.point_swap] at right
  have change := changesAt (g := fun t => Ccw (T.direction b) (T.direction (T.arcAt ℓ t)) (T.direction b.swap))
    (fun v => T.site v (T.point ℓ) ∈ (T.point b).side)
    (fun t ht => by rw [ccw_direction hb (hℓ.arcAt t ht).1 hb.swap, (hℓ.arcAt t ht).2, hb.point_swap]; rfl) hs ht
    (hx.mem_side (.inl rfl) wall left) fun h =>
      Ccw.asymm (EndAt.mem_side (.inl rfl) hy wall h) (Circle.mem_side_rev.1 right)
  rw [Prod.swap_swap] at change
  dsimp only
  generalize Trail.change _ _ _ = c at change
  obtain ⟨-, arc, farey, before, after⟩ := change
  -- The room of the edge lies on the left of `b`, and one of its walls does not lie strictly on the left.
  have t := farey.triangle
  have near := hℓ.endAt_anchor (X := (T.tip c.2, apex (T.tip c.1) (T.tip c.2))) t.ccw.ne₂₃
  obtain same | side := hℓ.faces_anchor wall (X := (_, _)) (Y := (_, _)) farey.ne t.ccw.ne₂₃ (sameRegion_next edge t)
    (.inr (EndAt.mem_side (.inl rfl) (hℓ.endAt_anchor (X := (_, _)) farey.ne) wall before))
  · refine ⟨arc, ((same ▸ near).resolve_right fun reversed => ?_).symm⟩
    refine Circle.apply_ne_rev (mul_mem hp (inv_mem (site_mem_pi (T.tip c.2)))) (T.site (T.tip c.2) (T.point ℓ)) ?_
    simpa using eq.trans reversed
  · exact absurd (near.mem_side (.inl rfl) wall side) after

/-- **Lemma 8.5(b).** One can find a push that takes the arc `a` to the arc `b`, if there is one. To get the paper's
lift of a class, let `a` be the image of an arc under any lift. -/
theorem canFind_pushBetween :
    CanFind (fun ((T, a, b) : Triangulation × Chord × Chord) => T.IsClosed ∧ T.IsArc a ∧ T.IsArc b)
      fun (T, a, b) ((P, δ) : Lift × Lift) =>
        T.Pushes P.1 δ.1 ∧ ((∃ p ∈ T.pi, p (T.point a) = T.point b) → T.SameArc (P.1 • a) b) := by
  refine (canFind_push_of_edge (fun _ x y => x = y) (fun hφ _ _ => hφ.circle.injective.eq_iff)
    canFind_pushFromEdge).mono (fun _ => id) ?_
  rintro ⟨T, a, b⟩ ⟨P, δ⟩ ⟨closed, ha, hb⟩ ⟨pushes, found⟩
  exact ⟨pushes,
    fun h => (point_eq_point_iff (ha.map pushes.isLift) hb).1 ((act_point pushes.isLift ha).symm.trans (found h))⟩

/-- One can find a simple arc that closes up to a given oriented curve. -/
private theorem canFind_arcOfCurve : CanFind (fun ((T, γ) : Triangulation × Lift) => T.IsCurve γ.1)
    fun (T, γ) (x : Cusp) => T.IsArc (x, γ.1 x) := by
  refine canFind_runsBeside.bind ⟨fun p => p.2.1, by polytime, ?_⟩
  rintro ⟨⟨T, γ⟩, x, β⟩ ⟨curve, rfl | rfl, beside⟩
  · exact beside.isArc
  · simpa [smul_chord] using beside.isArc.swap.map (.of_mem curve.mem)

/-- **Lemma 8.5(a), for curves.** One can decide whether two oriented curves are homotopic on the closed surface, and
find a conjugator. -/
theorem canFind_homotopy :
    CanFind (fun ((T, γ, γ') : Triangulation × Lift × Lift) => T.IsClosed ∧ T.IsCurve γ.1 ∧ T.IsCurve γ'.1)
      fun (T, γ, γ') (o : Option Lift) => (∀ δ ∈ o, δ.1 ∈ T.deck ∧ T.push δ.1 (T.axis γ.1) = T.axis γ'.1) ∧
        (o = none → ∀ p ∈ T.pi, p (T.axis γ.1) ≠ T.axis γ'.1) := by
  classical
  refine ⟨fun (T, γ, γ') =>
    let x := canFind_arcOfCurve.run (T, γ)
    let y := canFind_arcOfCurve.run (T, γ')
    let r := canFind_pushBetween.run (T, (x, γ.1 x), (y, γ'.1 y))
    if T.SameArc (r.1.1 • (x, γ.1 x)) (y, γ'.1 y) then some (T.carryCusp ⊤ y * r.2 * (T.carryCusp ⊤ x)⁻¹) else none,
    by polytime, ?_⟩
  rintro ⟨T, γ, γ'⟩ ⟨closed, hγ, hγ'⟩
  have ha : T.IsArc _ := canFind_arcOfCurve.spec (T, γ) hγ
  have hb : T.IsArc _ := canFind_arcOfCurve.spec (T, γ') hγ'
  obtain ⟨⟨lift, mem, eq⟩, found⟩ := canFind_pushBetween.spec (T, _, _) ⟨closed, ha, hb⟩
  have site (p : Cusp) := site_eq (T.carryCusp_mem ⊤ p) (carryCusp_apply_of_isClosed ⊤ p)
  have axis {β : Perm Cusp} {p : Cusp} (hβ : T.IsCurve β) (arc : T.IsArc (p, β p)) :
      T.axis β = T.site p (T.point (p, β p)) :=
    axis_eq (arc.push_wall hβ.mem rfl)
  simp only [axis hγ ha, axis hγ' hb]
  split
  next same =>
    refine ⟨?_, nofun⟩
    rintro _ ⟨⟩
    have first := mul_mem (T.carryCusp_mem ⊤ (canFind_arcOfCurve.run (T, γ'))) mem
    refine ⟨mul_mem first (inv_mem (T.carryCusp_mem ..)), ?_⟩
    rw [← same.point_eq, ← act_point lift ha, eq, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv,
      push_mul first (inv_mem (T.carryCusp_mem ..)), push_mul (T.carryCusp_mem ..) mem, push_inv (T.carryCusp_mem ..)]
    simp [site]
  next differ =>
    exact ⟨nofun, fun _ p hp takes => differ (found ⟨_, mul_mem (inv_mem (site_mem_pi _)) (mul_mem hp (site_mem_pi _)),
      Perm.inv_eq_iff_eq.2 takes⟩)⟩

/-- **Lemma 8.5(a), for classes.** One can decide whether a class is trivial on the closed surface. If it is, then after
a push it fixes an edge, and has to be a power of the push along that edge. -/
theorem canFind_mem_pi : CanFind (fun ((T, φ) : Triangulation × Lift) => T.IsClosed ∧ IsLift T T φ.1)
    fun (T, φ) (b : Bool) => b ↔ T.act φ.1 ∈ T.pi := by
  classical
  obtain ⟨a, edge⟩ : ∃ a : Chord, Farey a.1 a.2 := ⟨(⊤, 0), farey_base⟩
  refine ⟨fun (T, φ) =>
    let ψ := (canFind_pushBetween.run (T, φ.1 • a, a)).1.1 * φ.1
    let y := canFind_mem_side.run (T, a)
    decide (ψ * (canFind_pushPow.run (T, a, canFind_pushFloor.run (T, a, y, ψ • y))).1⁻¹ ∈ T.deck), by polytime, ?_⟩
  rintro ⟨T, φ⟩ ⟨closed, hφ⟩
  have ha := T.isArc_of_farey edge
  obtain ⟨⟨lift, mem, eq⟩, found⟩ := canFind_pushBetween.spec (T, φ.1 • a, a) ⟨closed, ha.map hφ, ha⟩
  obtain ⟨hy, side⟩ := canFind_mem_side.spec (T, a) ⟨closed, ha⟩
  dsimp only
  generalize (canFind_pushBetween.run _).1.1 = P, canFind_mem_side.run _ = y at *
  have hψ := lift.mul hφ
  obtain ⟨hQ, power⟩ := canFind_pushPow.spec (T, a, canFind_pushFloor.run (T, a, y, (P * φ.1) • y)) ⟨closed, ha⟩
  have same : T.act (P * φ.1) ∈ T.pi ↔ T.act φ.1 ∈ T.pi := by
    rw [act_mul lift hφ, eq, T.pi.mul_mem_cancel_left (push_mem_pi mem)]
  rw [decide_eq_true_iff, ← act_eq_act_iff hψ hQ, power]
  refine ⟨fun h => same.1 (h ▸ zpow_mem (Circle.push_mem_pi _) _), fun h => ?_⟩
  obtain ⟨j, hj⟩ := Circle.exists_eq_zpow_push (x := T.point a) (same.2 h) (by
    rw [act_point hψ ha, mul_smul]
    exact (found ⟨_, inv_mem h, Perm.inv_eq_iff_eq.2 (act_point hφ ha).symm⟩).point_eq)
  have image := act_point hψ hy
  rw [hj] at image ⊢
  have floor := canFind_pushFloor.spec (T, a, y, (P * φ.1) • y)
    ⟨closed, ha, hy, hy.map hψ, side, image ▸ (Circle.zpow_push_mem_side j).2 side⟩
  simp only [← image, Circle.ccw_zpow_push_lt_iff side] at floor
  exact congrArg _ (by omega)

end MappingClasses
