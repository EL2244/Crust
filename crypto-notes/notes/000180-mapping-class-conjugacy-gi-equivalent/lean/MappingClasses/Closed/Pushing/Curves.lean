import MappingClasses.Closed.Pushing.Embedded

/-!
# Curves on the closed surface

Every curve runs beside a simple arc, so its axis becomes a wall when the puncture is filled in. We translate what is
known about the regions of an arc into the language of curves. In particular, a curve of the closed surface that does
not cross an arc, and is not the curve of that arc, has exactly one preimage that misses it, and disjoint curves have
disjoint preimages. This is (8.1).

Two kinds of wall meet here. `x.walls` consists of lifts of a curve of the closed surface, whereas `walls V` consists of
the axes that bound a region `V` in the cover of the punctured surface.
-/

noncomputable section

namespace MappingClasses

open Equiv

namespace Triangulation

variable {T : Triangulation} [T.IsClosed] {α β γ δ φ : Perm Cusp} {a b c : Chord} {R V : Set (Perm Cusp)}
    {x y z : T.Circle}

/-- **Fact 8.1(a).** The push along an arc is the product of opposite twists about the curves beside it. -/
theorem IsArc.act_multitwist (ha : T.IsArc a) : T.act (multitwist (T.pushOffs a) (T.pushTwists a)) = (T.point a).push :=
  ha.slide_eq_push

/-! ## The wall of a curve -/

theorem axis_eq (h : x.push = T.push γ) : T.axis γ = x :=
  Circle.push_injective ((Classical.epsilon_spec (p := fun x : T.Circle => x.push = T.push γ) ⟨x, h⟩).trans h.symm)

theorem IsArc.axis_beside (ha : T.IsArc a) : T.axis (T.beside a) = T.wall a := axis_eq ha.push_wall_eq_beside

theorem IsCurve.push_axis (hγ : T.IsCurve γ) : (T.axis γ).push = T.push γ := by
  obtain ⟨a, ha, rfl | eq⟩ := hγ.exists_beside
  · rw [ha.axis_beside, ha.push_wall_eq_beside]
  have : (T.wall a).rev.push = T.push γ := by rw [Circle.push_rev, ha.push_wall_eq_beside, eq, push_inv hγ.mem, inv_inv]
  rwa [axis_eq this]

/-- Two axes become the same wall exactly if they differ by a contractible loop. -/
theorem IsCurve.axis_eq_axis_iff (hγ : T.IsCurve γ) (hβ : T.IsCurve β) :
    T.axis γ = T.axis β ↔ γ * β⁻¹ ∈ T.contractible := by
  rw [← push_eq_push_iff hγ.mem hβ.mem, ← hγ.push_axis, ← hβ.push_axis, Circle.push_injective.eq_iff]

theorem IsCurve.axis_inv (hγ : T.IsCurve γ) : T.axis γ⁻¹ = (T.axis γ).rev :=
  axis_eq (by rw [Circle.push_rev, hγ.push_axis, push_inv hγ.mem])

theorem IsCurve.axis_conj (hγ : T.IsCurve γ) (hφ : IsLift T T φ) : T.axis (φ * γ * φ⁻¹) = T.filled φ (T.axis γ) :=
  axis_eq (by rw [Circle.push_apply (filled_mem_mod hφ), hγ.push_axis, push_conj hφ hγ.mem])

theorem IsCurve.axis_deck_conj (hγ : T.IsCurve γ) (hδ : δ ∈ T.deck) : T.axis (δ * γ * δ⁻¹) = T.push δ (T.axis γ) := by
  rw [hγ.axis_conj (.of_mem hδ), filled_of_mem hδ]

theorem IsCurve.mem_walls_axis (hγ : T.IsCurve γ) : x ∈ (T.axis γ).walls ↔ ∃ β ∈ T.saturate {γ}, T.axis β = x := by
  constructor
  · rintro ⟨p, hp, rfl | rfl⟩ <;> obtain ⟨δ, hδ, rfl⟩ := mem_pi_iff.1 hp
    · exact ⟨_, ⟨γ, rfl, .inl ⟨δ, hδ, rfl⟩⟩, hγ.axis_deck_conj hδ⟩
    · exact ⟨_, ⟨γ, rfl, .inr ⟨δ, hδ, rfl⟩⟩, hγ.axis_inv ▸ hγ.inv.axis_deck_conj hδ⟩
  · rintro ⟨_, ⟨_, rfl, ⟨δ, hδ, rfl⟩ | ⟨δ, hδ, rfl⟩⟩, rfl⟩
    · exact ⟨_, push_mem_pi hδ, .inl (hγ.axis_deck_conj hδ)⟩
    · exact ⟨_, push_mem_pi hδ, .inr (hγ.axis_inv ▸ hγ.inv.axis_deck_conj hδ)⟩

/-- Every curve of the closed surface has a preimage. -/
theorem Circle.exists_isCurve (x : T.Circle) : ∃ γ, T.IsCurve γ ∧ T.axis γ = x :=
  ⟨_, x.isArc.isCurve_beside, x.isArc.axis_beside.trans (wall_chord x)⟩

/-- Disjoint curves stay disjoint when the puncture is filled in. One of the two runs beside an arc that misses the
other. -/
theorem IsCurveSystem.not_transverse (hR : T.IsCurveSystem R) (hγ : γ ∈ R) (hβ : β ∈ R) :
    ¬ (T.axis γ).Transverse (T.axis β) := by
  have hS : T.IsCurveSystem (T.saturate {γ, β}) := hR.saturate (by rintro _ (rfl | rfl) <;> assumption)
  have first : γ ∈ T.saturate {γ, β} := subset_saturate (.inl rfl)
  have hV := hS.isRegion_regionAt ⊤
  obtain ⟨ε, hε⟩ : ∃ ε, ε ∈ regionAt (T.saturate {γ, β}) ⊤ :=
    (em _).elim (⟨γ, ·⟩) fun h => ⟨γ⁻¹, (hV.inv_mem_iff γ first).2 h⟩
  obtain ⟨ε, wall, -⟩ := hS.exists_wall hV hε
  -- A boundary line `α` of the region of `∞` runs beside an arc, which stays in that region.
  obtain ⟨α, wall, -, runs⟩ := hS.exists_runsBeside wall
  have order := preservesOrder_of_mem runs.mem
  have same : regionAt (T.saturate {γ, β}) (α⁻¹ ⊤) = regionAt (T.saturate {γ, β}) ⊤ := by
    have eq := ((hS.mem_walls_iff hV).1 wall).2
    have := congrArg (conjSet α⁻¹) eq
    rwa [conjSet_regionAt order, conjSet_regionRight order, preserves_iff.1 (hS.preserves runs.mem), inv_mul_cancel,
      one_mul, inv_inv, ← eq] at this
  have apart {ε η} (hε : ε ∈ T.saturate {γ, β}) (hη : T.IsCurve η) (mem : α ∈ T.saturate {η}) :
      ¬ (T.axis ε).Transverse (T.axis η) := by
    have curve := hS.isCurve ε hε
    refine Avoids.not_transverse (fun δ hδ => ?_) runs.isArc curve.mem curve.isHyperbolic curve.push_axis ?_
    · have mem := hS.conj_mem ε hε δ⁻¹ (Subgroup.inv_mem _ hδ)
      have := Set.ext_iff.1 same (δ⁻¹ * ε * δ⁻¹⁻¹)
      simp only [regionAt, Set.mem_ofPred_eq, mem, true_and, not_iff_not,
        mem_leftOf_conj (preservesOrder_of_mem (Subgroup.inv_mem _ hδ))] at this
      exact not_not_intro this.symm
    rw [← runs.isArc.axis_beside, runs.beside_eq]
    exact Circle.mem_walls_symm (hη.mem_walls_axis.2 ⟨_, hη.isCurveSystem.inv_mem _ mem, rfl⟩)
  obtain ⟨η, rfl | rfl, mem⟩ := wall.1.1
  · exact fun crosses => apart (subset_saturate (.inr rfl)) (hR.isCurve _ hγ) ⟨_, rfl, mem⟩ (Linked.symm crosses)
  · exact apart first (hR.isCurve _ hβ) ⟨_, rfl, mem⟩

/-! ## Regions -/

theorem IsArc.pushOffs_eq (ha : T.IsArc a) (hb : b ∈ T.arcs {a}) : T.pushOffs b = T.pushOffs a :=
  Set.ext fun _ => by rw [ha.mem_pushOffs, (ha.of_mem_arcs hb).mem_pushOffs, arcs_singleton_eq hb]

/-- The curves of the chains of a region of an arc bound a region of the two curves beside it. -/
theorem IsArc.mem_walls_iff_bounds (ha : T.IsArc a) :
    β ∈ walls (regionRight (T.pushOffs a) (T.beside a.swap)) ↔ ∃ b, T.Bounds a b ∧ T.beside b.swap = β := by
  have hR := ha.isCurveSystem_pushOffs
  have self := self_mem_arcs (T := T) a
  have mem := ha.beside_mem_pushOffs (swap_mem_arcs self)
  have wall {b} (h : T.Bounds a b) : T.beside b.swap ∈ walls (regionRight (T.pushOffs a) (T.beside a.swap)) := by
    by_cases eq : T.beside a.swap = T.beside b.swap
    · exact eq ▸ hR.mem_walls_regionRight mem
    refine ⟨⟨ha.beside_mem_pushOffs (swap_mem_arcs h.mem), .inr (ha.leftOf_beside_ssubset self h.mem h.same eq)⟩, ?_⟩
    rintro α ⟨hα, position⟩ sub
    have left := sub (h.isArc ha).runsBeside_swap.mem_leftOf
    have strict := position.resolve_left fun sub => eq (ha.beside_swap_eq self h.mem h.same (sub left)).symm
    exact (ha.eq_or_eq_of_between self h.mem h.same hα
      (fun h => (hR.isHyperbolic mem).mem_leftOf_inv.1 (strict.1 h) ha.runsBeside_swap.mem_leftOf) left).resolve_left
      fun eq => strict.2 (eq ▸ fun _ => id)
  refine ⟨fun hβ => ?_, fun ⟨b, h, eq⟩ => eq ▸ wall h⟩
  obtain ⟨p, left⟩ := (hR.isHyperbolic hβ.1.1).exists_left
  obtain ⟨b, hb, same, left'⟩ := ha.exists_mem_leftOf_beside p
  exact ⟨b, ⟨hb, same⟩, hR.eq_of_mem_walls (hR.isRegion_regionRight mem) (wall ⟨hb, same⟩) hβ left' left⟩

private theorem IsArc.mem_walls_right (ha : T.IsArc a) :
    β ∈ walls (regionRight (T.pushOffs a) (T.beside a)) ↔ ∃ b, T.Bounds a.swap b ∧ T.beside b.swap = β :=
  pushOffs_swap (T := T) a ▸ ha.swap.mem_walls_iff_bounds

private theorem IsArc.axis_beside_swap (ha : T.IsArc a) : T.axis (T.beside a.swap) = (T.wall a).rev :=
  ha.swap.axis_beside.trans ha.wall_swap

/-- The walls that are adjacent to an arc on its right are those of the region beyond the curve beside it. -/
theorem IsArc.adjacent_iff (ha : T.IsArc a) : (T.wall a).rev.Adjacent x.rev ↔
    ∃ β ∈ walls (regionRight (T.pushOffs a) (T.beside a)), β ≠ T.beside a ∧ T.axis β = x := by
  simp only [← ha.wall_swap, ha.swap.adjacent_iff_bounds, ha.mem_walls_right]
  constructor
  · rintro ⟨ne, b, h, eq⟩
    exact ⟨_, ⟨b, h, rfl⟩, fun same => ne (eq ▸ (h.isArc ha.swap).wall_eq_of_beside_eq ha.swap same),
      by rw [(h.isArc ha.swap).axis_beside_swap, eq, Circle.rev_rev]⟩
  · rintro ⟨_, ⟨b, h, rfl⟩, ne, rfl⟩
    rw [(h.isArc ha.swap).axis_beside_swap, Circle.rev_rev]
    exact ⟨((h.beside_eq_or_facing ha.swap).resolve_left ne).1.ne₁₃.symm, b, h, rfl⟩

/-- The walls of that region keep their cyclic order. -/
theorem IsArc.ccw_axis (ha : T.IsArc a) (hα : α ∈ walls (regionRight (T.pushOffs a) (T.beside a)))
    (hβ : β ∈ walls (regionRight (T.pushOffs a) (T.beside a)))
    (hγ : γ ∈ walls (regionRight (T.pushOffs a) (T.beside a)))
    (ne₁ : α ≠ β) (ne₂ : β ≠ γ) (ne₃ : γ ≠ α) {p q r : Cusp} (hp : p ∈ leftOf α) (hq : q ∈ leftOf β) (hr : r ∈ leftOf γ)
    (ccw : Ccw p q r) : Ccw (T.axis α) (T.axis β) (T.axis γ) := by
  have hR := ha.isCurveSystem_pushOffs
  let V := regionRight (T.pushOffs a) (T.beside a)
  have hV : IsRegion _ V := hR.isRegion_regionRight (ha.beside_mem_pushOffs (self_mem_arcs a))
  -- The order does not depend on the cusps that we choose beyond the walls.
  have move {α β γ p q r p'} (hα : α ∈ walls V) (hβ : β ∈ walls V) (hγ : γ ∈ walls V) (ne₁ : α ≠ β) (ne₃ : γ ≠ α)
      (hp : p ∈ leftOf α) (hq : q ∈ leftOf β) (hr : r ∈ leftOf γ) (hp' : p' ∈ leftOf α) (ccw : Ccw p q r) :
      Ccw q r p' := by
    have h₁ : q ∉ leftOf α := fun h => ne₁ (hR.eq_of_mem_walls hV hα hβ h hq)
    have h₂ : r ∉ leftOf α := fun h => ne₃ (hR.eq_of_mem_walls hV hγ hα hr h)
    by_picture [ccw, (hR.isHyperbolic hα.1.1).not_linked hp hp' h₁ h₂, ne_of_mem_of_not_mem hp' h₁,
      ne_of_mem_of_not_mem hp' h₂]
  obtain ⟨b, hb, rfl⟩ := ha.mem_walls_right.1 hα
  obtain ⟨c, hc, rfl⟩ := ha.mem_walls_right.1 hβ
  obtain ⟨d, hd, rfl⟩ := ha.mem_walls_right.1 hγ
  have arc {b} (h : T.Bounds a.swap b) := h.isArc ha.swap
  have left {b} (h : T.Bounds a.swap b) := (arc h).runsBeside_swap.mem_leftOf
  have facing {b c} (hb : T.Bounds a.swap b) (hc : T.Bounds a.swap c) (ne : T.beside b.swap ≠ T.beside c.swap) :=
    ((hb.symm.trans hc).beside_eq_or_facing (arc hb)).resolve_left ne.symm
  have order := (hb.symm.trans hc).not_ccw_wall (hb.symm.trans hd) (arc hb) <|
    move hγ hα hβ ne₃ ne₂ hr (left hb) (left hc) (left hd) <| move hβ hγ hα ne₂ ne₁ hq hr (left hb) (left hc) <|
      move hα hβ hγ ne₁ ne₃ hp hq hr (left hb) ccw
  rw [(arc hb).axis_beside_swap, (arc hc).axis_beside_swap, (arc hd).axis_beside_swap]
  by_picture [facing hb hc ne₁, facing hc hd ne₂, facing hd hb ne₃, order]

theorem IsArc.eq_or_adjacent_iff (ha : T.IsArc a) :
    y = T.wall a ∨ (T.wall a).Adjacent y ↔ ∃ b, T.Bounds a b ∧ T.wall b = y := by
  rw [ha.adjacent_iff_bounds]
  exact ⟨fun h => h.elim (⟨a, .refl a, ·.symm⟩) (·.2), fun h => (em _).imp_right (⟨·, h⟩)⟩

/-- If no curve beside an arc separates two of its lifts, then they lie on the same wall, since the twists have the same
lift at both. -/
private theorem IsArc.wall_eq_of_regionAt_eq (ha : T.IsArc a) (same : T.SameArc a b)
    (eq : regionAt (T.pushOffs a) a.1 = regionAt (T.pushOffs a) b.1) : T.wall b = T.wall a := by
  have hb := ha.congr same
  have lift := ha.isLift_slideOn (self_mem_arcs a)
  have shift : twistShift (T.pushOffs a) (T.pushTwists a) a.1 b.1 = 1 := twistShift_eq_one fun β hβ =>
    not_not_intro (not_iff_not.1 (and_congr_right_iff.1 (Set.ext_iff.1 eq β) hβ))
  have lifts : (T.beside b.swap)⁻¹ * T.slideOn a b = (T.beside a.swap)⁻¹ * T.slideOn a a := by
    simp [slideOn, ha.pushTwists_beside_swap same, ha.pushTwists_beside_swap (.refl a),
      ← ha.isTwisting_pushTwists.twistShift_mul ⊤ a.1 b.1, shift, mul_assoc]
  have trivial : T.filled (T.slideOn a b) = 1 := by
    obtain ⟨δ, hδ, rfl⟩ := sameArc_iff.1 same
    rw [ha.slideOn_smul (self_mem_arcs a) hδ, filled_mul (lift.deck_mul hδ) (IsLift.of_mem hδ).inv,
      filled_mul (.of_mem hδ) lift, ha.filled_slideOn, mul_one, filled_inv (.of_mem hδ), mul_inv_cancel]
  have read {b} (hb : T.IsArc b) (mem : b ∈ T.arcs {a}) (trivial : T.filled (T.slideOn a b) = 1) :
      T.filled ((T.beside b.swap)⁻¹ * T.slideOn a b) = (T.wall b).push := by
    rw [filled_mul (.of_mem (inv_mem hb.swap.beside_mem)) (ha.isLift_slideOn mem), trivial, mul_one,
      filled_of_mem (inv_mem hb.swap.beside_mem), push_inv hb.swap.beside_mem, ← hb.swap.push_wall_eq_beside,
      hb.wall_swap, Circle.push_rev, inv_inv]
  exact Circle.push_injective (by rw [← read hb (same.mem_arcs (self_mem_arcs a)) trivial, lifts,
    read ha (self_mem_arcs a) ha.filled_slideOn])

/-- Just to the left of the curve beside a lift lies the region that holds the two ends of that lift. -/
private theorem IsArc.regionRight_inv_beside (ha : T.IsArc a) (hb : b ∈ T.arcs {a}) :
    regionRight (T.pushOffs a) (T.beside b)⁻¹ = regionAt (T.pushOffs a) b.1 ∧
      regionRight (T.pushOffs a) (T.beside b)⁻¹ = regionAt (T.pushOffs a) b.2 := by
  have hR := ha.isCurveSystem_pushOffs
  have arc := ha.of_mem_arcs hb
  have hγ := arc.isCurve_beside.isHyperbolic
  have mem := hR.inv_mem _ (ha.beside_mem_pushOffs hb)
  obtain ⟨p, right⟩ := hγ.exists_right
  have := ((hR.mem_walls_iff (hR.isRegion_regionAt b.1)).1
    ⟨⟨mem, fun h => hγ.mem_leftOf_inv.1 h arc.runsBeside.mem_leftOf⟩,
    fun β hβ sub => hR.eq_of_leftOf_eq hβ.1 mem (Set.Subset.antisymm (arc.runsBeside.leftOf_inv_subset hγ.apply_ne
      (hR.isHyperbolic hβ.1) (fun δ hδ => not_not_intro (arc.beside_apply ▸ (ha.avoids_of_mem_pushOffs hβ.1).iff
        (ha.lifted.apply_mem hδ hb))) hβ.2 (sub (hγ.mem_leftOf_inv.2 right)) right) sub)⟩).2.symm
  exact ⟨this, this.trans (Set.ext fun β => and_congr_right fun hβ => ((ha.avoids_of_mem_pushOffs hβ).iff hb).not)⟩

variable (T) in
/-- `V` is a region between the lifts of the two curves beside `a`, and on the closed surface it lies just to the left
of the wall of `b`. The regions that hold the punctures are counted as lying on the left of `a`. -/
private def LiesIn (a : Chord) (V : Set (Perm Cusp)) (b : Chord) : Prop :=
  b ∈ T.arcs {a} ∧ (V = regionRight (T.pushOffs a) (T.beside b.swap) ∨ T.SameArc a b ∧ V = regionAt (T.pushOffs a) b.1)

/-- It lies in only one region of the closed surface. -/
private theorem LiesIn.unique (h : T.LiesIn a V b) (ha : T.IsArc a) (h' : T.LiesIn a V c) :
    ∃ d, T.Bounds b d ∧ T.wall d = T.wall c := by
  have hR := ha.isCurveSystem_pushOffs
  have walls_iff {b} (hb : b ∈ T.arcs {a}) (β) := ha.pushOffs_eq hb ▸ (ha.of_mem_arcs hb).mem_walls_iff_bounds (β := β)
  have no_cusp {b} (hb : b ∈ T.arcs {a}) (p) :
      regionRight (T.pushOffs a) (T.beside b.swap) ≠ regionAt (T.pushOffs a) p :=
    let ⟨c, hc, same, left⟩ := (ha.of_mem_arcs hb).exists_mem_leftOf_beside p
    fun eq => (eq ▸ ((walls_iff hb _).2 ⟨c, ⟨hc, same⟩, rfl⟩).1 : _ ∈ regionAt _ p).2 left
  obtain ⟨⟨hb, rfl | ⟨sb, rfl⟩⟩, hc, eq | ⟨sc, eq⟩⟩ := And.intro h h'
  · obtain ⟨d, hd, eq⟩ :=
      (walls_iff hb _).1 (eq ▸ hR.mem_walls_regionRight (ha.beside_mem_pushOffs (swap_mem_arcs hc)))
    exact ⟨d, hd, (hd.isArc (ha.of_mem_arcs hb)).wall_eq_of_beside_eq (ha.of_mem_arcs hc) eq⟩
  · exact absurd eq (no_cusp hb _)
  · exact absurd eq.symm (no_cusp hc _)
  · exact ⟨b, .refl b, ((ha.congr sb).wall_eq_of_regionAt_eq (sb.symm.trans sc) (by rwa [ha.pushOffs_eq hb])).symm⟩

private theorem IsArc.exists_liesIn (ha : T.IsArc a) (h : α ∈ T.saturate {T.beside a}) :
    ∃ b, T.LiesIn a (regionRight (T.pushOffs a) α) b ∧ T.wall b = (T.axis α).rev := by
  obtain ⟨b, same, eq⟩ := ha.mem_saturate_beside.1 h
  have hb := ha.congr same
  have mem := same.mem_arcs (self_mem_arcs a)
  rcases eq with rfl | rfl
  · exact ⟨b.swap, ⟨swap_mem_arcs mem, .inl rfl⟩, by rw [hb.axis_beside, hb.wall_swap]⟩
  · exact ⟨b, ⟨mem, .inr ⟨same, (ha.regionRight_inv_beside mem).1⟩⟩,
      by rw [hb.isCurve_beside.axis_inv, hb.axis_beside, Circle.rev_rev]⟩

/-- Crossing the curve on the left of `a` does not change the region of the closed surface. -/
private theorem IsArc.exists_liesIn_across (ha : T.IsArc a) (h : α ∈ T.saturate {T.beside a.swap}) :
    ∃ e, T.LiesIn a (regionRight (T.pushOffs a) α) e ∧ T.LiesIn a (regionRight (T.pushOffs a) α⁻¹) e := by
  obtain ⟨e, same, eq⟩ := ha.swap.mem_saturate_beside.1 h
  have mem : e ∈ T.arcs {a} := ⟨a, rfl, .inr same⟩
  have outer : T.LiesIn a (regionRight _ (T.beside e)) e.swap := ⟨swap_mem_arcs mem, .inl rfl⟩
  have inner : T.LiesIn a (regionRight _ (T.beside e)⁻¹) e.swap :=
    ⟨swap_mem_arcs mem, .inr ⟨same.swap, (ha.regionRight_inv_beside mem).2⟩⟩
  rcases eq with rfl | rfl
  exacts [⟨_, outer, inner⟩, ⟨_, inner, outer⟩]

/-- Two lifts of a curve that bound one region become equal or adjacent walls. We put the puncture between the curve and
a second copy. Crossing that copy does not change the region of the closed surface that we are in. -/
theorem IsCurve.axis_eq_or_adjacent (hγ : T.IsCurve γ) (hβ : β ∈ walls (regionRight (T.saturate {γ}) γ)) :
    T.axis β = T.axis γ ∨ (T.axis γ).rev.Adjacent (T.axis β).rev := by
  have hS := hγ.isCurveSystem
  have self : γ ∈ T.saturate {γ} := subset_saturate rfl
  obtain ⟨memβ, region⟩ := (hS.mem_walls_iff (hS.isRegion_regionRight self)).1 hβ
  obtain ⟨a, ha, eq⟩ : ∃ a, T.IsArc a ∧ T.saturate {γ} = T.saturate {T.beside a} := by
    obtain ⟨a, ha, eq | eq⟩ := hγ.exists_beside <;> exact ⟨a, ha, by simp [eq, saturate, or_comm]⟩
  rw [eq] at self memβ region
  have hR := ha.isCurveSystem_pushOffs
  have sub {α} (h : α ∈ T.saturate {T.beside a}) : α ∈ T.pushOffs a := mem_pushOffs_iff.2 (.inl h)
  obtain ⟨b, start, wall_b⟩ := ha.exists_liesIn self
  obtain ⟨c, finish, wall_c⟩ := ha.exists_liesIn memβ
  have hb := ha.of_mem_arcs start.1
  rw [← Circle.rev_inj, ← wall_b, ← wall_c, hb.eq_or_adjacent_iff]
  -- The way from `γ` to `β` crosses only lifts of the second copy.
  refine hR.region_induction (P := fun W => (∀ α ∈ T.saturate {T.beside a}, α ∈ W → α ∈ regionRight (T.pushOffs a) γ) →
      ∀ c, T.LiesIn a W c → ∃ d, T.Bounds b d ∧ T.wall d = T.wall c) (hR.isRegion_regionRight (sub self))
    (fun _ _ => start.unique ha) (fun α hα ih inside c lies => ?_) (hR.isRegion_regionRight (sub memβ))
    (fun α hα h => ⟨h.1, (Set.ext_iff.1 region α |>.2 ⟨hα, h.2⟩).2⟩) c finish
  have other : α ∉ T.saturate {T.beside a} := fun h => ((hR.isRegion_regionRight (sub self)).inv_mem_iff α hα.1).1
    (inside _ (ha.isCurve_beside.isCurveSystem.inv_mem _ h) (hR.mem_walls_regionRight (hR.inv_mem _ hα.1)).1) hα
  obtain ⟨e, before, after⟩ := ha.exists_liesIn_across ((mem_pushOffs_iff.1 hα.1).resolve_left other)
  obtain ⟨d, hd, eq⟩ :=
    ih (fun ε hε h => inside ε hε (hR.regionRight_inv hα.1 ▸ .inr ⟨h, fun eq : ε = α => other (eq ▸ hε)⟩)) e before
  have next := (ha.of_mem_arcs after.1).eq_or_adjacent_iff.2 (after.unique ha lies)
  exact ((hd.isArc hb).eq_or_adjacent_iff.1 (eq ▸ next)).imp fun _ h => ⟨hd.trans h.1, h.2⟩

/-! ## Preimages that miss an arc -/

/-- A closed geodesic that misses an arc is primitive and simple if its image on the closed surface is. -/
private theorem Avoids.isCurve (avoids : T.Avoids γ a) (ha : T.IsArc a) (mem : γ ∈ T.deck) (free : ∀ p, γ p ≠ p)
    (eq : T.push γ = x.push) : T.IsCurve γ := by
  refine ⟨mem, free, fun δ hδ n root => ?_, fun δ hδ crosses => ?_⟩
  · rw [← root, push_pow hδ] at eq
    obtain ⟨k, power⟩ := Circle.exists_eq_zpow_push (x := x) (push_mem_pi hδ) <| Circle.push_injective <| by
      rw [Circle.push_apply (push_mem_mod hδ), ← eq, ← pow_succ', pow_succ, mul_inv_cancel_right]
    have : k * n - 1 = 0 :=
      Circle.zpow_push_eq_one (x := x) (by rw [zpow_sub_one, zpow_mul, ← power, zpow_natCast, eq, mul_inv_cancel])
    have := Int.eq_one_of_mul_eq_one_left (Int.natCast_nonneg n) (sub_eq_zero.1 this)
    omega
  · exact Circle.not_transverse_of_mem_walls (Circle.apply_mem_walls (push_mem_pi hδ) x.self_mem_walls) <|
      avoids.transverse (avoids.congr ⟨δ, hδ, rfl⟩) ha mem ((IsLift.of_mem hδ).conj_mem mem) crosses eq.symm
        (by rw [Circle.push_apply (push_mem_mod hδ), ← eq, push_deck_conj hδ mem])

/-- **(8.1), existence.** A curve of the closed surface that does not cross `a` has a preimage that misses it. -/
theorem IsArc.exists_avoids (ha : T.IsArc a) (h : ∀ y ∈ (T.point a).walls, ¬ x.Transverse y) :
    ∃ γ, T.IsCurve γ ∧ T.Avoids γ a ∧ T.axis γ = x := by
  rw [← walls_wall] at h
  by_cases same : x ∈ (T.wall a).walls
  · obtain ⟨b, hb, rfl⟩ := ha.mem_walls_wall.1 same
    exact ⟨_, (ha.of_mem_arcs hb).isCurve_beside, ha.avoids_beside hb, (ha.of_mem_arcs hb).axis_beside⟩
  have self := (T.wall a).self_mem_walls
  wlog left : Ccw x (T.wall a) x.rev generalizing x
  · have other : x.rev ∉ (T.wall a).walls := fun mem => same (by simpa using Circle.rev_mem_walls mem)
    obtain ⟨γ, hγ, avoids, eq⟩ :=
      this (x := x.rev) (fun y hy crosses => h y hy (by simpa [Circle.Transverse] using crosses.swap_left))
      other ((Circle.mem_side_or (ne_of_mem_of_not_mem self same) (ne_of_mem_of_not_mem self other)).resolve_left left)
    exact ⟨γ⁻¹, hγ.inv, avoids.inv hγ.isHyperbolic, by rw [hγ.axis_inv, eq, Circle.rev_rev]⟩
  obtain ⟨y, hy, facing⟩ : ∃ y ∈ (T.wall a).walls, x.Facing y := by
    have : x.Facing (T.wall a) ∨ x.Nested (T.wall a) := by
      by_picture [left, h _ self, (T.wall a).rev_ne, ne_of_mem_of_not_mem (Circle.rev_mem_walls self) same,
        Circle.rev_inj (x := x) (y := T.wall a)]
    exact this.elim (⟨_, self, ·⟩) fun nested => ⟨_, Circle.rev_mem_walls self, Circle.facing_rev.2 nested⟩
  -- The push along `x` keeps a region of the closed surface, so it comes from a loop `γ` in a region of `a`.
  obtain ⟨z, hz, adjacent⟩ := Circle.exists_adjacent_push (Circle.walls_eq hy ▸ h) (Circle.walls_eq hy ▸ same) facing
  obtain ⟨b, hb, rfl⟩ := ha.mem_walls_wall.1 (Circle.walls_eq hy ▸ hz)
  obtain ⟨moves, c, hc, eq⟩ := (ha.of_mem_arcs hb).adjacent_iff_bounds.1 adjacent
  obtain ⟨γ, mem, eq, keeps⟩ := hc.exists_push_eq (ha.of_mem_arcs hb) x.push_mem_pi eq
  have free (p) : γ p ≠ p := fun fixed =>
    moves (by rw [← eq, push_of_mem_contractible (mem_contractible_of_apply_eq mem fixed), Perm.one_apply])
  have avoids := keeps.avoids ha hb mem (isHyperbolic mem free)
  exact ⟨γ, avoids.isCurve ha mem free eq, avoids, axis_eq eq.symm⟩

/-- **(8.1), uniqueness.** Two preimages of one curve that miss `a` are equal, unless both run beside `a`. -/
theorem IsArc.sameCurve_of_axis_eq (ha : T.IsArc a) (hγ : T.IsCurve γ) (hβ : T.IsCurve β) (aγ : T.Avoids γ a)
    (aβ : T.Avoids β a) (eq : T.axis γ = T.axis β) : T.SameCurve γ β ∨ γ ∈ T.pushOffs a ∧ β ∈ T.pushOffs a := by
  suffices half : ∀ {γ β}, T.IsCurve γ → T.IsCurve β → T.Avoids γ a → T.Avoids β a → T.push γ = T.push β →
      γ ∉ T.pushOffs a → T.SameCurve β γ by
    have eq : T.push γ = T.push β := by rw [← hγ.push_axis, eq, hβ.push_axis]
    exact or_iff_not_imp_left.2 fun different => ⟨by_contra fun h => different (half hγ hβ aγ aβ eq h).symm,
      by_contra fun h => different (half hβ hγ aβ aγ eq.symm h)⟩
  intro γ β hγ hβ aγ aβ eq other
  -- Each axis lies in a region. We show that the regions differ by a contractible loop, and use that a piece injects.
  obtain ⟨b, hb, kγ⟩ := aγ.exists_bounds ha hγ.mem hγ.isHyperbolic
  obtain ⟨c, hc, kβ⟩ := aβ.exists_bounds ha hβ.mem hβ.isHyperbolic
  have arc := ha.of_mem_arcs hb
  obtain ⟨d, hd, behind⟩ :=
    arc.exists_bounds_notMem_side (arc.mem_walls_wall.2 ⟨c, (arcs_singleton_eq hb).symm ▸ hc, rfl⟩)
  have mem : d ∈ T.arcs {a} := arcs_singleton_eq hb ▸ hd.mem
  have kγ := kγ.smul_side arc hγ.mem hd
  have arc := hd.isArc arc
  have facing := (kγ.eq_zpow_or_facing arc hγ.mem).resolve_left fun ⟨k, power⟩ => other <| ha.mem_pushOffs.2
    ⟨_, swap_mem_arcs mem,
      (hγ.eq_of_zpow_eq arc.swap.isCurve_beside one_ne_zero ((zpow_one _).trans power)).imp (·.1) (·.1)⟩
  -- The wall of `c` is moved to an adjacent one, so it cannot lie strictly beyond that of `d`.
  have same : T.wall c = T.wall d := by
    have adjacent := (ha.of_mem_arcs hc).eq_or_adjacent_iff.2 ⟨_, kβ, eq ▸ wall_deck_smul hβ.mem c⟩
    have between := adjacent.imp_right fun h => And.intro h.2.1
      (h.2.2 _ ((ha.of_mem_arcs hc).mem_walls_wall.2 ⟨d, (arcs_singleton_eq hc).symm ▸ mem, rfl⟩))
    have image (y) : Ccw _ _ _ ↔ Ccw _ _ _ := Circle.apply_mem_side (x := T.wall d) (y := y) (push_mem_mod hγ.mem)
    by_picture [facing, behind, Circle.rev_inj (x := T.wall c) (y := T.wall d), image (T.wall c),
      Circle.rev_apply (push_mem_mod hγ.mem) (T.wall c) ▸ image (T.wall c).rev, between]
  obtain ⟨δ, hδ, near⟩ := arc.exists_bounds_of_wall_eq ((arcs_singleton_eq mem).symm ▸ hc) same
  have mδ := contractible_le_deck hδ
  have conj := (IsLift.of_mem mδ).conj_mem hβ.mem
  have moved : T.Bounds (δ • c) ((δ * β * δ⁻¹) • δ • c) := by
    simpa only [mul_smul, inv_smul_smul] using kβ.smul (ha.of_mem_arcs hc) mδ
  exact ⟨δ, mδ, (moved.smul_side (near.isArc arc) conj near.symm).eq_of_push_eq kγ arc conj hγ.mem
    (by simp [push_deck_conj mδ hβ.mem, push_of_mem_contractible hδ, eq])⟩

/-- **(8.1), disjointness.** If two curves that miss an arc cross, then they cross on the closed surface too. -/
theorem IsArc.transverse_of_crosses (ha : T.IsArc a) (hγ : T.IsCurve γ) (hβ : T.IsCurve β) (aγ : T.Avoids γ a)
    (aβ : T.Avoids β a) (crosses : Crosses γ β) : (T.axis γ).Transverse (T.axis β) :=
  aγ.transverse aβ ha hγ.mem hβ.mem crosses hγ.push_axis hβ.push_axis

end Triangulation

end MappingClasses
