import MappingClasses.Closed.Pushing.Curves
import MappingClasses.Pieces.Collapse

/-!
# Spinning a piece

To *spin* a triangulation about a curve through its vertex, drag the vertex along the curve for ever. In the limit, each
corner of a triangle has slid along a lift of the curve to its end. This file describes that limit on the cusps.

The two curves beside a simple arc `ℓ` cut the punctured surface into a pair of pants around the puncture and one or two
*outer* pieces, which are the pieces of the closed surface. Let `V` be a region of the universal cover over an outer
piece. Its boundary lines, `walls V`, become walls of the closed surface when the puncture is filled in. Every cusp lies
behind one of them, and `spin` sends it to the end of that wall. This map keeps the cyclic order, and its values are the
walls of one region of the closed surface.
-/

noncomputable section

namespace MappingClasses.Singular

open Equiv Triangulation

variable {T : Triangulation} {ℓ d d' : Chord} {V V' : Set (Perm Cusp)} {β γ φ : Perm Cusp} {p q r : Cusp} {z : T.Circle}

/-- `V` is a region that covers an outer piece. -/
def Outer (T : Triangulation) (ℓ : Chord) (V : Set (Perm Cusp)) : Prop :=
  T.IsArc ℓ ∧ ∃ d ∈ T.arcs {ℓ}, V = regionRight (T.pushOffs ℓ) (T.beside d)

/-- The end of the wall of `V` behind which the cusp `p` lies. -/
def spin (T : Triangulation) (V : Set (Perm Cusp)) (p : Cusp) : T.Circle :=
  T.axis (Classical.epsilon fun β => β ∈ walls V ∧ p ∈ leftOf β)

variable [T.IsClosed]

/-! ## The pair of pants -/

/-- A lift of `ℓ` begins in the region just to the left of the curve beside it. -/
theorem regionAt_fst (hℓ : T.IsArc ℓ) (hd : d ∈ T.arcs {ℓ}) :
    regionAt (T.pushOffs ℓ) d.1 = regionRight (T.pushOffs ℓ) (T.beside d)⁻¹ := by
  have hR := hℓ.isCurveSystem_pushOffs
  have arc := hℓ.of_mem_arcs hd
  have axis := arc.isCurve_beside.isHyperbolic
  have mem := hR.inv_mem _ (hℓ.beside_mem_pushOffs hd)
  obtain ⟨y, hy⟩ := axis.exists_right
  refine ((hR.mem_walls_iff (hR.isRegion_regionAt _)).1
    ⟨⟨mem, fun h => axis.mem_leftOf_inv.1 h arc.runsBeside.mem_leftOf⟩, fun β hβ sub => ?_⟩).2
  exact hR.eq_of_leftOf_eq hβ.1 mem (Set.Subset.antisymm (arc.runsBeside.leftOf_inv_subset axis.apply_ne
    (hR.isHyperbolic hβ.1) (by rw [arc.beside_apply]; exact arc.avoids_of_mem_pushOffs (hℓ.pushOffs_eq hd ▸ hβ.1)) hβ.2
    (sub (axis.mem_leftOf_inv.2 hy)) hy) sub)

/-- The lifts of `ℓ` in one region over the pair of pants hang together, so they all lie on one wall of the closed
surface. -/
theorem wall_eq_of_regionAt_eq (hℓ : T.IsArc ℓ) (hd : d ∈ T.arcs {ℓ}) (hd' : d' ∈ T.arcs {ℓ})
    (same : regionAt (T.pushOffs ℓ) d'.1 = regionAt (T.pushOffs ℓ) d.1) :
    T.wall d' = T.wall d ∨ T.wall d' = (T.wall d).rev := by
  let Inner (e : Chord) : Prop := e ∈ T.arcs {ℓ} ∧ regionAt (T.pushOffs ℓ) e.1 = regionAt (T.pushOffs ℓ) d.1 ∧
    (T.wall e = T.wall d ∨ T.wall e = (T.wall d).rev)
  have swap {e : Chord} (h : Inner e) : Inner e.swap := by
    refine ⟨swap_mem_arcs h.1, h.2.1 ▸ Set.ext fun β => and_congr_right fun hβ =>
      not_congr ((hℓ.avoids_of_mem_pushOffs hβ).iff h.1).symm, ?_⟩
    obtain eq | eq := h.2.2 <;> simp [(hℓ.of_mem_arcs h.1).wall_swap, eq, Circle.rev_rev]
  have along {e e' : Chord} (h : Inner e) (he' : e' ∈ T.arcs {ℓ}) (eq : T.beside e'.swap = T.beside e) : Inner e' := by
    replace he' := swap_mem_arcs he'
    refine swap (e := e'.swap) ⟨he', ?_⟩
    rw [regionAt_fst hℓ he', ← (hℓ.of_mem_arcs he').axis_beside, eq, ← regionAt_fst hℓ h.1,
      (hℓ.of_mem_arcs h.1).axis_beside]
    exact h.2
  -- Every lift of `ℓ` is such a one, or lies beyond the curve beside such a one.
  obtain h | ⟨e, h, beyond⟩ : Inner d' ∨ ∃ e, Inner e ∧ d'.1 ∉ leftOf (T.beside e) := by
    refine hℓ.lifted.induction (P := fun c => Inner c ∨ ∃ e, Inner e ∧ c.1 ∉ leftOf (T.beside e)) hd
      (.inl ⟨hd, rfl, .inl rfl⟩) (fun c hc => Or.imp swap (Exists.imp fun e h =>
        ⟨h.1, mt ((hℓ.avoids_beside h.1.1).iff hc).2 h.2⟩)) ?_ hd'
    rintro c hc c' hc' room (h | ⟨e, h, beyond⟩)
    · by_cases left : c'.1 ∈ leftOf (T.beside c.swap)
      exacts [.inl (along (swap h) hc' (hℓ.beside_swap_eq hc hc' room left)), .inr ⟨_, swap h, left⟩]
    · by_cases left : c'.1 ∈ leftOf (T.beside e)
      exacts [.inl (along h hc' (hℓ.beside_swap_eq_of_separates hc' hc room.symm h.1 left beyond)), .inr ⟨_, h, left⟩]
  · exact h.2.2
  · have : T.beside e ∈ regionAt (T.pushOffs ℓ) e.1 := same.trans h.2.1.symm ▸ ⟨hℓ.beside_mem_pushOffs h.1, beyond⟩
    exact absurd (hℓ.of_mem_arcs h.1).runsBeside.mem_leftOf this.2

/-- A region that touches three walls of the closed surface is an outer one. -/
theorem outer_of_ccw {α : Perm Cusp} (hℓ : T.IsArc ℓ) (hV : IsRegion (T.pushOffs ℓ) V) (hα : α ∈ walls V)
    (hβ : β ∈ walls V) (hγ : γ ∈ walls V) (ccw : Ccw (T.axis α) (T.axis β) (T.axis γ)) : Outer T ℓ V := by
  by_contra inner
  have key {β : Perm Cusp} (hβ : β ∈ walls V) :
      ∃ d ∈ T.arcs {ℓ}, regionAt (T.pushOffs ℓ) d.1 = V ∧ T.axis β = (T.wall d).rev := by
    obtain ⟨mem, eq⟩ := (hℓ.isCurveSystem_pushOffs.mem_walls_iff hV).1 hβ
    obtain ⟨d, hd, rfl | rfl⟩ := hℓ.mem_pushOffs.1 mem
    · exact absurd ⟨hℓ, d, hd, eq⟩ inner
    · have arc := hℓ.of_mem_arcs hd
      exact ⟨d, hd, eq ▸ regionAt_fst hℓ hd, by rw [arc.isCurve_beside.axis_inv, arc.axis_beside]⟩
  obtain ⟨a, ha, rfl, ea⟩ := key hα
  obtain ⟨b, hb, vb, eb⟩ := key hβ
  obtain ⟨c, hc, vc, ec⟩ := key hγ
  rw [ea, eb, ec] at ccw
  obtain e | e := wall_eq_of_regionAt_eq hℓ ha hb vb <;> obtain e' | e' := wall_eq_of_regionAt_eq hℓ ha hc vc <;>
    rw [e, e'] at ccw <;> by_picture [ccw]

/-! ## Outer regions -/

namespace Outer

variable (h : Outer T ℓ V)
include h

theorem system : T.IsCurveSystem (T.pushOffs ℓ) := h.1.isCurveSystem_pushOffs

theorem isRegion : IsRegion (T.pushOffs ℓ) V :=
  let ⟨_, hd, e⟩ := h.2
  e ▸ h.system.isRegion_regionRight (h.1.beside_mem_pushOffs hd)

theorem spin_eq (hβ : β ∈ walls V) (left : p ∈ leftOf β) : spin T V p = T.axis β :=
  have spec := Classical.epsilon_spec (p := fun β => β ∈ walls V ∧ p ∈ leftOf β) ⟨β, hβ, left⟩
  congrArg T.axis (h.system.eq_of_mem_walls h.isRegion spec.1 hβ spec.2 left)

/-- Every cusp lies behind a wall that runs beside a lift of `ℓ`. -/
theorem exists_beside (p : Cusp) : ∃ d ∈ T.arcs {ℓ}, T.beside d ∈ walls V ∧ p ∈ leftOf (T.beside d) ∧
    spin T V p = T.wall d ∧ regionRight (T.pushOffs d) (T.beside d) = V := by
  obtain ⟨hℓ, d, hd, eq⟩ := id h
  -- The lifts of `ℓ` cut the plane too. Take the side `e` of their region at `d` behind which `p` lies.
  obtain ⟨z, edge⟩ := exists_farey p
  obtain ⟨q, hq, -⟩ := hℓ.exists_sector edge.ne.symm
  obtain ⟨e, he, room, behind⟩ := hℓ.lifted.exists_side (swap_mem_arcs hd) hq
  have he' := swap_mem_arcs he
  have arc := hℓ.of_mem_arcs he'
  have mem := hℓ.beside_mem_pushOffs he'
  have start {e : Chord} (he : e ∈ T.arcs {ℓ}) : e.1 ∈ leftOf (T.beside e.swap) :=
    ((hℓ.avoids_beside (swap_mem_arcs he)).iff he).2 (hℓ.of_mem_arcs (swap_mem_arcs he)).runsBeside.mem_leftOf
  have left : p ∈ leftOf (T.beside e.swap) := by_contra fun right => behind <| by
    have := arc.isCurve_beside.isHyperbolic.ccw_left arc.runsBeside.mem_leftOf right
    rw [arc.beside_apply] at this
    exact this.rotate
  have wall : T.beside e.swap ∈ walls V := by
    have first : T.beside d ∈ walls V := eq ▸ h.system.mem_walls_regionRight (hℓ.beside_mem_pushOffs hd)
    obtain ⟨β, hβ, hides⟩ : ∃ β ∈ walls V, e.1 ∈ leftOf β := by
      by_contra! none
      have region := (h.system.eq_regionAt_iff h.isRegion).2 none
      have wall : (T.beside e.swap)⁻¹ ∈ walls V := (h.system.mem_walls_iff h.isRegion).2 ⟨h.system.inv_mem _ mem,
        regionAt_fst hℓ he' ▸ region.trans (Set.ext fun β => and_congr_right fun hβ =>
          not_congr ((hℓ.avoids_of_mem_pushOffs hβ).iff he))⟩
      refine hℓ.beside_ne_inv hd he' (h.system.eq_of_mem_walls h.isRegion first wall (start (swap_mem_arcs hd))
        (arc.isCurve_beside.isHyperbolic.mem_leftOf_inv.2 fun same => none _ first ?_))
      exact (show T.beside d = _ from hℓ.beside_swap_eq he (swap_mem_arcs hd) room.symm same) ▸ start he
    by_cases same : d.2 ∈ leftOf β
    · obtain rfl := h.system.eq_of_mem_walls h.isRegion first hβ (start (swap_mem_arcs hd)) same
      exact hℓ.beside_swap_eq (swap_mem_arcs hd) he room hides ▸ first
    obtain rfl | rfl := hℓ.eq_or_eq_of_between (swap_mem_arcs hd) he room (h.isRegion.subset hβ.1) same hides
    exacts [absurd first.1 ((h.isRegion.inv_mem_iff _ (h.isRegion.subset first.1)).1 hβ.1), hβ]
  exact ⟨_, he', wall, left, (h.spin_eq wall left).trans arc.axis_beside,
    hℓ.pushOffs_eq he' ▸ ((h.system.mem_walls_iff h.isRegion).1 wall).2.symm⟩

theorem spin_mem_walls (p : Cusp) : spin T V p ∈ (T.point ℓ).walls := by
  obtain ⟨d, hd, -, -, e, -⟩ := h.exists_beside p
  exact ⟨_, push_mem_pi (T.position_mem d.1), ((h.1.mem_arcs_iff_point (h.1.of_mem_arcs hd)).1 hd).imp
    (fun k => e.trans (congrArg _ k)) fun k => e.trans (congrArg _ k)⟩

theorem adjacent_of_notMem (hβ : β ∈ walls V) (hp : p ∈ leftOf β) (hq : q ∉ leftOf β) :
    (spin T V p).rev.Adjacent (spin T V q).rev := by
  obtain ⟨d, hd, wall, left, e, region⟩ := h.exists_beside p
  obtain ⟨d', -, wall', left', -⟩ := h.exists_beside q
  obtain rfl := h.system.eq_of_mem_walls h.isRegion hβ wall hp left
  rw [e, (h.1.of_mem_arcs hd).adjacent_iff, region]
  exact ⟨_, wall', fun k => hq (k ▸ left'), (h.spin_eq wall' left').symm⟩

theorem spin_eq_iff (hβ : β ∈ walls V) (hp : p ∈ leftOf β) : spin T V q = spin T V p ↔ q ∈ leftOf β :=
  ⟨fun e => by_contra fun hq => (h.adjacent_of_notMem hβ hp hq).2.1.1.ne₁₃ (e ▸ rfl),
    fun hq => (h.spin_eq hβ hq).trans (h.spin_eq hβ hp).symm⟩

/-- **The values of `spin` are the walls of one region.** -/
theorem adjacent_iff : (spin T V p).rev.Adjacent z.rev ↔ z ≠ spin T V p ∧ ∃ q, spin T V q = z := by
  obtain ⟨d, hd, wall, left, e, region⟩ := h.exists_beside p
  refine ⟨fun k => ⟨fun e => k.2.1.1.ne₁₃ (e ▸ rfl), ?_⟩, ?_⟩
  · rw [e, (h.1.of_mem_arcs hd).adjacent_iff, region] at k
    obtain ⟨β, hβ, -, rfl⟩ := k
    exact (h.system.isHyperbolic (h.isRegion.subset hβ.1)).exists_left.imp fun _ => h.spin_eq hβ
  · rintro ⟨ne, q, rfl⟩
    exact h.adjacent_of_notMem wall left (mt (h.spin_eq_iff wall left).2 ne)

/-- Two walls of the region face each other: each lies on the right of the other. -/
theorem facing (ne : spin T V q ≠ spin T V p) : Ccw (spin T V p).rev (spin T V q) (spin T V q).rev ∧
    Ccw (spin T V p).rev (spin T V q).rev (spin T V p) := by
  simpa only [Circle.Facing, Circle.rev_rev] using (h.adjacent_iff.2 ⟨ne, q, rfl⟩).2.1

/-- **Spinning keeps the cyclic order.** -/
theorem reflectsOrder : ReflectsOrder (spin T V) := by
  have key {p q r : Cusp} (o : Ccw p q r) : ¬ Ccw (spin T V q) (spin T V p) (spin T V r) := fun k => by
    obtain ⟨a, ha, wa, la, -, region⟩ := h.exists_beside p
    obtain ⟨b, -, wb, lb, -⟩ := h.exists_beside q
    obtain ⟨c, -, wc, lc, -⟩ := h.exists_beside r
    rw [h.spin_eq wa la, h.spin_eq wb lb, h.spin_eq wc lc] at k
    rw [← region] at wa wb wc
    exact ((h.1.of_mem_arcs ha).ccw_axis wa wb wc (fun e => k.ne₁₂ (e ▸ rfl)) (fun e => k.ne₁₃ (e ▸ rfl))
      (fun e => k.ne₂₃ (e ▸ rfl)) la lb lc o).asymm k.rotate
  exact fun p q r k => (ccw_or_ccw (mt (congrArg _) k.ne₁₂) (mt (congrArg _) k.ne₂₃)
    (mt (congrArg _) k.ne₁₃)).resolve_right fun o => key o k

theorem spin_conj (h' : Outer T ℓ (conjSet φ V)) (hφ : IsLift T T φ) (p : Cusp) :
    spin T (conjSet φ V) (φ p) = T.filled φ (spin T V p) := by
  obtain ⟨d, hd, wall, left, -⟩ := h.exists_beside p
  rw [h.spin_eq wall left, ← (h.1.of_mem_arcs hd).isCurve_beside.axis_conj hφ]
  exact h'.spin_eq (conjSet_walls hφ.preservesOrder ▸ conj_mem_conjSet.2 wall)
    ((apply_mem_leftOf_conj hφ.preservesOrder).2 left)

theorem deck_conj (hγ : γ ∈ T.deck) : Outer T ℓ (conjSet γ V) := by
  obtain ⟨d, hd, e⟩ := h.2
  refine ⟨h.1, γ • d, (sameArc_smul hγ d).mem_arcs hd, ?_⟩
  rw [e, conjSet_regionRight (preservesOrder_of_mem hγ), preserves_iff.1 (h.system.preserves hγ),
    (h.1.of_mem_arcs hd).beside_smul (.of_mem hγ)]

theorem spin_deck_conj (hγ : γ ∈ T.deck) (p : Cusp) : spin T (conjSet γ V) (γ p) = T.push γ (spin T V p) := by
  rw [h.spin_conj (h.deck_conj hγ) (.of_mem hγ), filled_of_mem hγ]

/-- Two outer regions that touch the same wall differ by a contractible loop. -/
theorem exists_contractible (h' : Outer T ℓ V') (e : spin T V p = spin T V' q) :
    ∃ γ ∈ T.deck, T.push γ = 1 ∧ ∀ r, spin T V' (γ r) = spin T V r := by
  obtain ⟨d, hd, -, -, ed, region⟩ := h.exists_beside p
  obtain ⟨d', hd', -, -, ed', region'⟩ := h'.exists_beside q
  have arc := h.1.of_mem_arcs hd
  rw [ed, ed'] at e
  rw [h.1.pushOffs_eq hd] at region
  rw [h.1.pushOffs_eq hd'] at region'
  rw [← arcs_singleton_eq hd] at hd'
  obtain ⟨_, rfl, same | same⟩ := hd' <;> obtain ⟨δ, hδ, rfl⟩ := sameArc_iff.1 same <;> rw [wall_deck_smul hδ] at e
  swap
  · exact absurd (by rw [Circle.rev_rev, ← arc.wall_swap, e]) (Circle.apply_ne_rev (push_mem_pi hδ) (T.wall _).rev)
  obtain ⟨k, hk⟩ := Circle.exists_eq_zpow_push (push_mem_pi hδ) e.symm
  have slide := zpow_mem arc.beside_mem (-k)
  have mem := mul_mem hδ slide
  have one := push_mul hδ slide
  rw [push_zpow arc.beside_mem, ← arc.push_wall arc.beside_mem arc.beside_apply, hk, zpow_neg (Circle.push _),
    mul_inv_cancel] at one
  refine ⟨_, mem, one, fun r => ?_⟩
  have := h.spin_deck_conj mem r
  rw [one, Perm.one_apply] at this
  rw [← this, ← region, ← region', conjSet_regionRight (preservesOrder_of_mem mem),
    preserves_iff.1 (h.system.preserves mem), ← arc.beside_smul (.of_mem mem), mul_smul, arc.beside_smul (.of_mem hδ),
    (arc.map (.of_mem slide)).beside_smul (.of_mem hδ), arc.beside_zpow_smul]

end Outer

/-- Every wall over `ℓ` belongs to an outer region. -/
theorem exists_outer (hℓ : T.IsArc ℓ) (hz : z ∈ (T.point ℓ).walls) : ∃ V p, Outer T ℓ V ∧ spin T V p = z := by
  obtain ⟨d, hd, g, hg, rfl⟩ : ∃ d ∈ T.arcs {ℓ}, ∃ g ∈ T.pi, z = g (T.point d) := by
    obtain ⟨g, hg, e | e⟩ := hz
    exacts [⟨ℓ, self_mem_arcs ℓ, g, hg, e⟩, ⟨_, swap_mem_arcs (self_mem_arcs ℓ), g, hg, hℓ.point_swap ▸ e⟩]
  have arc := hℓ.of_mem_arcs hd
  have h : Outer T ℓ _ := ⟨hℓ, d, hd, rfl⟩
  obtain ⟨γ, hγ, e⟩ := mem_pi_iff.1 (mul_mem hg (inv_mem (push_mem_pi (T.position_mem d.1))))
  refine ⟨_, γ d.1, h.deck_conj hγ, ?_⟩
  rw [h.spin_deck_conj hγ, h.spin_eq (h.system.mem_walls_regionRight (hℓ.beside_mem_pushOffs hd))
    arc.runsBeside.mem_leftOf, arc.axis_beside, e, Triangulation.wall]
  simp

end MappingClasses.Singular
