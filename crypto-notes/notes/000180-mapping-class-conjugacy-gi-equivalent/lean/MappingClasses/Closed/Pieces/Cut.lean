import MappingClasses.Closed.Pieces.Rims
import MappingClasses.Pieces.Curves

/-!
# Cutting a closed surface

To cut a closed surface along a curve system, we put the puncture on one of the curves, cut the punctured surface, and
discard the pair of pants around the puncture. Each cusp of a remaining piece stands for a wall of the closed surface.

The groups of the pieces inject when the puncture is filled in, because their closed paths miss the arc. They describe
the fundamental group of the closed surface as a graph of groups. This is an `Atlas`, the setting in which `Gluing`
proves Lemma 7.7.
-/

noncomputable section

namespace MappingClasses

open Equiv Triangulation

/-- The curve system `W` cuts the closed surface into the given pieces. The end `x` is the puncture of the piece
`pieceOf x` under `cusp x`, and is joined to the end `opp x`. -/
structure ClosedCut (T : Triangulation) (W : Set T.Circle) {I E : Type} (piece : I → Triangulation) (pieceOf : E → I)
    (cusp : E → Cusp) (opp : E → E) where
  /-- The curve on which the puncture has been put. -/
  arc : Chord
  /-- The map from the cusps of the punctured surface onto those of a piece. -/
  collapse : I → Cusp → Cusp
  system : T.IsWallSystem W
  isArc : T.IsArc arc
  point_mem : T.point arc ∈ W
  isPiece : ∀ i, T.IsPiece (T.curvesOver W arc) (piece i) (collapse i)
  /-- None of the pieces is the pair of pants around the puncture. -/
  outer : ∀ i p, ¬ T.IsPantsRim arc (T.rim (piece i) (collapse i) p)
  exists_end : ∀ i p, ∃ x, pieceOf x = i ∧ ∃ δ ∈ (piece i).deck, δ p = cusp x
  /-- Each side of each curve is exactly one end. -/
  existsUnique : ∀ w ∈ W, ∃! x, (T.axis (T.rim (piece (pieceOf x)) (collapse (pieceOf x)) (cusp x))).SameCurve w
  sameCurve_opp : ∀ x, (T.axis (T.rim (piece (pieceOf (opp x))) (collapse (pieceOf (opp x))) (cusp (opp x)))).SameCurve
    (T.axis (T.rim (piece (pieceOf x)) (collapse (pieceOf x)) (cusp x))).rev

namespace ClosedCut

variable {T : Triangulation} {W : Set T.Circle} {I E : Type} {piece : I → Triangulation} {pieceOf : E → I}
  {cusp : E → Cusp} {opp : E → E} (C : ClosedCut T W piece pieceOf cusp opp) {i j : I} {x y : E} {p q : Cusp}
  {g γ β : Perm Cusp} {b : Perm T.Circle} {v w : T.Circle}

/-- The curve for which a cusp of a piece stands. The piece lies on its right. -/
def rim (i : I) (p : Cusp) : Perm Cusp := T.rim (piece i) (C.collapse i) p

/-- The wall for which a cusp of a piece stands. -/
def wall (i : I) (p : Cusp) : T.Circle := T.axis (C.rim i p)

/-- The wall of an end. -/
abbrev wallOf (x : E) : T.Circle := C.wall (pieceOf x) (cusp x)

variable [T.IsClosed]

theorem rim_mem (i : I) (p : Cusp) : C.rim i p ∈ T.curvesOver W C.arc :=
  ((C.isPiece i).rim_cases p).resolve_left fun ⟨q, eq⟩ => C.outer i p ⟨none, eq ▸ sameCurve_loop _ q⟩

theorem isCurve (i : I) (p : Cusp) : T.IsCurve (C.rim i p) := (C.rim_mem i p).1

theorem wall_mem (i : I) (p : Cusp) : C.wall i p ∈ W := (C.rim_mem i p).2.2

theorem collapse_eq_iff : C.collapse i q = p ↔ q ∈ leftOf (C.rim i p) :=
  ((C.isPiece i).eq_iff_not_ccw q p).trans ((not_congr (C.isCurve i p).isHyperbolic.mem_leftOf_inv).trans not_not)

theorem eq_of_sameCurve (h : (C.wallOf x).SameCurve (C.wallOf y)) : x = y :=
  (C.existsUnique _ (C.wall_mem _ (cusp y))).unique h (.refl _)

include C in
theorem opp_ne (x : E) : opp x ≠ x := fun eq => by
  obtain ⟨b, hb, e⟩ := C.sameCurve_opp x
  rw [eq] at e
  exact Circle.apply_ne_rev hb _ e.symm

include C in
theorem opp_opp (x : E) : opp (opp x) = x :=
  C.eq_of_sameCurve ((C.sameCurve_opp _).trans ((C.wallOf x).rev_rev ▸ (C.sameCurve_opp x).rev))

/-- A non-trivial closed path of a piece is not peripheral in the punctured surface, and misses the arc. -/
theorem avoids_embed (hg : g ∈ (piece i).deck) (ne : g ≠ 1) :
    (∀ p, T.embed (C.collapse i) g p ≠ p) ∧ T.Avoids (T.embed (C.collapse i) g) C.arc := by
  have h := C.isPiece i
  by_cases! free : ∀ p, g p ≠ p
  · refine ⟨(h.induces_embed hg).apply_ne free, fun δ hδ => ?_⟩
    have same := C.collapse_eq_iff.2 ((not_not.1 ((C.rim_mem i _).2.1 δ hδ)).1 (C.collapse_eq_iff.1 rfl))
    simp [Separates, h.leftOf_eq (h.embed_mem hg) (h.induces_embed hg) free, same]
  obtain ⟨p, fixed⟩ := free
  obtain ⟨k, rfl⟩ := exists_eq_zpow_loop hg fixed
  have hk : k ≠ 0 := fun eq => ne (by simp [eq])
  rw [h.embed_eq (zpow_mem (h.rim_mem p) k) ((h.induces_rim p).zpow k)]
  have power {γ} (hγ : γ ∈ T.curvesOver W C.arc) {n : ℕ} (pos : 0 < n) : T.Avoids (γ ^ n) C.arc := by
    simpa only [Avoids, Separates, hγ.1.isHyperbolic.leftOf_pow pos] using hγ.2.1
  refine ⟨((C.isCurve i p).isHyperbolic.zpow hk).apply_ne, ?_⟩
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · simpa [rim] using power (C.rim_mem i p) (n := n) (by omega)
  · simpa [rim] using power ((C.system.isCurveSystem C.isArc).inv_mem _ (C.rim_mem i p)) (n := n) (by omega)

open Classical in
/-- A closed path of a piece, as a closed path of the closed surface. -/
def chart (i : I) (g : Perm Cusp) : T.pi :=
  if hg : g ∈ (piece i).deck then ⟨_, push_mem_pi ((C.isPiece i).embed_mem hg)⟩ else 1

theorem chart_val (hg : g ∈ (piece i).deck) : (C.chart i g).1 = T.push (T.embed (C.collapse i) g) := by
  rw [chart, dite_eq_left hg]

theorem chart_mul (hg : g ∈ (piece i).deck) (hγ : γ ∈ (piece i).deck) :
    C.chart i (g * γ) = C.chart i g * C.chart i γ := by
  have h := C.isPiece i
  rw [Subtype.ext_iff, Subgroup.coe_mul, C.chart_val hg, C.chart_val hγ, C.chart_val (mul_mem hg hγ), h.embed_mul hg hγ,
    push_mul (h.embed_mem hg) (h.embed_mem hγ)]

/-- The group of a piece injects into that of the closed surface. -/
theorem chart_inj (hg : g ∈ (piece i).deck) (hγ : γ ∈ (piece i).deck) (eq : C.chart i g = C.chart i γ) : g = γ := by
  have mem := mul_mem hg (inv_mem hγ)
  have one : C.chart i (g * γ⁻¹) = 1 := mul_right_cancel (b := C.chart i γ) (by simp [← C.chart_mul mem hγ, eq])
  by_contra ne
  obtain ⟨free, avoids⟩ := C.avoids_embed mem (mt mul_inv_eq_one.1 ne)
  exact avoids.notMem_contractible C.isArc free
    ((push_eq_one_iff ((C.isPiece i).embed_mem mem)).1 ((C.chart_val mem).symm.trans (congrArg Subtype.val one)))

theorem chart_loop (i : I) (p : Cusp) : (C.chart i ((piece i).loop p)).1 = (C.wall i p).push :=
  (C.chart_val (loop_mem ..)).trans (C.isCurve i p).push_axis.symm

theorem chart_wall (hg : g ∈ (piece i).deck) (p : Cusp) : (C.chart i g).1 (C.wall i p) = C.wall i (g p) := by
  rw [C.chart_val hg, wall, ← (C.isCurve i p).axis_deck_conj ((C.isPiece i).embed_mem hg)]
  exact congrArg T.axis ((C.isPiece i).rim_apply hg p).symm

/-- If a deck transformation of the closed surface takes a wall of one piece to a wall of another, then the pieces are
equal and it lies in their group. -/
theorem exists_chart_eq (hb : b ∈ T.pi) (eq : b (C.wall i p) = C.wall j q) :
    i = j ∧ ∃ g ∈ (piece i).deck, (C.chart i g).1 = b ∧ g p = q := by
  obtain ⟨x, rfl, δ, hδ, hx⟩ := C.exists_end i p
  obtain ⟨y, rfl, ε, hε, hy⟩ := C.exists_end j q
  obtain rfl : x = y := C.eq_of_sameCurve <| ((Circle.SameCurve.symm
    ⟨_, (C.chart _ δ).2, by rw [C.chart_wall hδ, hx]⟩).trans ⟨b, hb, eq.symm⟩).trans
    ⟨_, (C.chart _ ε).2, by rw [C.chart_wall hε, hy]⟩
  obtain ⟨g, hg, rfl⟩ : ∃ g ∈ (piece (pieceOf x)).deck, g p = q := ⟨_, mul_mem (inv_mem hε) hδ, by simp [hx, ← hy]⟩
  obtain ⟨k, hk⟩ := Circle.exists_eq_zpow_push (x := C.wall (pieceOf x) p) (mul_mem (inv_mem (C.chart _ g).2) hb)
    (by rw [Perm.mul_apply, eq, Perm.inv_eq_iff_eq, C.chart_wall hg])
  have turns := zpow_mem ((piece (pieceOf x)).loop_mem p) k
  have h := C.isPiece (pieceOf x)
  refine ⟨rfl, _, mul_mem hg turns, ?_, by simp [zpow_loop_apply_self]⟩
  rw [C.chart_mul hg turns, Subgroup.coe_mul, C.chart_val turns,
    h.embed_eq (zpow_mem (h.rim_mem p) k) ((h.induces_rim p).zpow k), push_zpow (h.rim_mem p), ← rim,
    ← (C.isCurve _ p).push_axis, ← wall, ← hk, mul_inv_cancel_left]

theorem wall_injective (i : I) : Function.Injective (C.wall i) := fun p q eq =>
  (piece i).loop_injective (C.chart_inj (loop_mem ..) (loop_mem ..) (Subtype.ext (by simp only [C.chart_loop, eq])))

/-- One can pass from any wall to any other by crossing regions and walls. -/
theorem wall_induction {P : T.Circle → Prop} (inside : ∀ b ∈ T.pi, ∀ i p q, P (b (C.wall i p)) → P (b (C.wall i q)))
    (across : ∀ w ∈ W, P w → P w.rev) (hv : v ∈ W) (hw : w ∈ W) (start : P v) : P w := by
  have hR := C.system.isCurveSystem C.isArc
  -- We walk through the regions of the punctured surface. One over the pair of pants touches a single wall, and any
  -- other is a translate of the region of a piece.
  have region {γ β} (hγ : γ ∈ T.curvesOver W C.arc) (hβ : β ∈ T.curvesOver W C.arc)
      (eq : regionRight (T.curvesOver W C.arc) γ = regionRight (T.curvesOver W C.arc) β) (holds : P (T.axis γ)) :
      P (T.axis β) := by
    obtain ⟨Y, c, p, h, fibre⟩ := hR.exists_piece_side hγ
    obtain ⟨q, fibre'⟩ := (h.regionOf_eq_regionRight_iff hβ).1 (eq ▸ (h.regionOf_eq_regionRight_iff hγ).2 ⟨p, fibre⟩)
    obtain rfl := h.rim_of_side hγ fibre
    obtain rfl := h.rim_of_side hβ fibre'
    by_cases inner : T.IsPantsRim C.arc (T.rim Y c p)
    · obtain ⟨u, one⟩ := C.system.exists_axis_rim_eq C.isArc C.point_mem h inner
      have back := across _ hγ.2.2 holds
      obtain e | e := one p hγ.1 <;> obtain e' | e' := one q hβ.1 <;> simp only [e, Circle.rev_rev] at holds back <;>
        rwa [e']
    obtain ⟨x, same, -⟩ := C.existsUnique _ hγ.2.2
    obtain ⟨δ, hδ, u, conj⟩ :=
      (C.isPiece _).exists_conj_rim h (C.isArc.sameCurve_of_outer (C.rim_mem ..) hγ (C.outer _ _) inner same)
    have axis (z) : T.axis (T.rim Y c z) = T.push δ (C.wall (pieceOf x) (u⁻¹ z)) := by
      rw [wall, ← (C.isCurve ..).axis_deck_conj hδ, rim, ← conj]
      simp
    rw [axis] at holds ⊢
    exact inside _ (push_mem_pi hδ) _ _ _ holds
  rw [← C.system.image_curvesOver C.isArc C.point_mem] at hv hw
  obtain ⟨γ, hγ, rfl⟩ := hv
  obtain ⟨β, hβ, rfl⟩ := hw
  exact hR.region_induction
    (P := fun V => ∀ β ∈ T.curvesOver W C.arc, V = regionRight (T.curvesOver W C.arc) β → P (T.axis β))
    (hR.isRegion_regionRight hγ) (fun β hβ eq => region hγ hβ eq start)
    (fun α hα ih β hβ eq => region (hR.inv_mem α hα.1) hβ eq (hα.1.1.axis_inv ▸ across _ hα.1.2.2 (ih α hα.1 rfl)))
    (hR.isRegion_regionRight hβ) β hβ rfl

theorem chart_loop_inv (i : I) (p : Cusp) : (C.chart i ((piece i).loop p))⁻¹.1 = (C.wall i p).rev.push := by
  rw [Circle.push_rev, ← C.chart_loop, Subgroup.coe_inv]

/-- The fundamental group of the closed surface is glued together from the groups of the pieces. -/
def atlas : Atlas piece pieceOf cusp opp T.pi where
  chart := C.chart
  side x := C.chart (pieceOf x) ((piece (pieceOf x)).loop (cusp x))
  opp_opp := C.opp_opp
  exists_end := C.exists_end
  chart_mul := C.chart_mul
  chart_inj := C.chart_inj
  chart_loop _ := rfl
  eq_zpow {x b} comm :=
    (Circle.exists_eq_zpow_push b.2
      ((Circle.conj_push_eq_iff (C.chart_loop ..) (C.chart_loop ..)).1 (mul_inv_eq_of_eq_mul comm.eq))).imp
      fun k eq => Subtype.ext (by rw [eq, ← C.chart_loop]; rfl)
  eq_of_isConj conj := C.eq_of_sameCurve ((Circle.isConj_iff_sameCurve (C.chart_loop ..) (C.chart_loop ..)).1 conj)
  isConj_inv_iff {x y} := by
    rw [Circle.isConj_iff_sameCurve (C.chart_loop ..) (C.chart_loop_inv ..)]
    refine ⟨fun same => ?_, fun h => h.1 ▸ C.sameCurve_opp x⟩
    obtain rfl := C.eq_of_sameCurve (same.trans (C.sameCurve_opp x).symm)
    exact ⟨rfl, C.opp_ne x⟩
  connected P inside across i s j t start := by
    have move {i j p q} {s t : T.pi} (eq : s.1 (C.wall i p) = t.1 (C.wall j q)) (holds : P j t) : P i s := by
      obtain ⟨rfl, g, hg, e, -⟩ := C.exists_chart_eq (i := i) (j := j) (p := p) (q := q) (t⁻¹ * s).2 (by simp [eq])
      simpa [Subtype.ext e] using inside i t g hg holds
    refine C.wall_induction (P := fun w => ∀ i p (s : T.pi), s.1 (C.wall i p) = w → P i s)
      (fun b hb i p q ih _ _ _ eq => move (t := ⟨b, hb⟩) eq (ih i p _ rfl)) (fun w hw ih i p s eq => ?_)
      (C.system.apply_mem _ (C.wall_mem i ⊤) _ s.2) (C.system.apply_mem _ (C.wall_mem j ⊤) _ t.2)
      (fun _ _ _ eq => move eq start) j ⊤ t rfl
    obtain ⟨x, ⟨b, hb, rfl⟩, -⟩ := C.existsUnique w hw
    obtain ⟨e, he, door⟩ := C.sameCurve_opp x
    rw [Circle.rev_apply (pi_le_mod hb), door] at eq
    exact move (t := ⟨b, hb⟩ * ⟨e, he⟩) eq (across x _ _
      ((Circle.conj_push_eq_iff (C.chart_loop ..) (C.chart_loop_inv ..)).2 door.symm) (ih _ (cusp x) ⟨b, hb⟩ rfl))

end ClosedCut

end MappingClasses
