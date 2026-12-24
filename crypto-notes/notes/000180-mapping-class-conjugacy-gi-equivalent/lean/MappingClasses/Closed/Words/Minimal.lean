import MappingClasses.Closed.Words.Rooms
import MappingClasses.Arcs.Crossings

/-!
# Arcs that cross at the puncture are in minimal position

If one arc has an end on each side of another, then a lift of it begins in every corner of every room of the other. A
lift that went behind a chain and came back would cross one of these. So the arc crosses no wall twice, and the two
curves cross on the closed surface exactly where the arcs do, and at the puncture.

Such pairs of arcs take the place of the paper's minimal pairs of curves (Definition 8.2).
-/

noncomputable section

namespace MappingClasses

open Equiv

namespace Triangulation

variable {T : Triangulation}

/-- The walls of `y` that cross the wall `x` from right to left. -/
def Circle.across (x y : T.Circle) : Set T.Circle := {w ∈ y.walls | Ccw x w x.rev ∧ Ccw x.rev w.rev x}

/-- The intersection number of two curves on the closed surface: the number of walls of one that cross a wall of the
other, up to translation along it. -/
def Circle.inter (x y : T.Circle) : ℕ := (Quotient.mk (Perm.SameCycle.setoid x.push) '' x.across y).ncard

/-- The lifts of the arc `y` that cross the chord of `x` from right to left. -/
def Circle.cuts (x y : T.Circle) : Set Chord := {c ∈ T.arcs {y.chord} | Ccw ⊤ c.1 x.1 ∧ Ccw ⊤ x.1 c.2}

variable [T.IsClosed] {w x y : T.Circle} {a ℓ c d X Z : Chord}

section
variable (ha : T.IsArc a) (hℓ : T.IsArc ℓ) (transverse : (T.point a).Transverse (T.point ℓ))
include ha hℓ transverse

/-- If the arc leaves a room by a door, it does not begin on or behind the chain of that door. -/
private theorem notMem_leftOf_along (hc : c ∈ T.arcs {ℓ}) (cuts : Ccw c.1 c.2 a.1 ∧ Ccw c.2 c.1 a.2) :
    a.1 ∉ leftOf (T.along c) := fun start => by
  have door := hℓ.of_mem_arcs hc
  have curve := door.isCurve_along
  have hγ := curve.isHyperbolic
  obtain ⟨t, either, side⟩ : ∃ t, (t = T.point a ∨ t = (T.point a).rev) ∧ Ccw (T.point c) t (T.point c).rev := by
    simp only [exists_eq_or_imp, exists_eq_left]
    obtain eq | eq := (hℓ.mem_arcs_iff_point door).1 hc <;> simp only [eq, Circle.rev_rev] <;> by_picture [transverse]
  obtain ⟨z, arc, rfl, sector⟩ := door.exists_inSector side
  have lift := (ha.mem_arcs_iff_point arc).2 either
  have out : z ∉ leftOf (T.along c) := door.along_eq ▸ sector.notMem_leftOf door arc
  have out' : (T.along c)⁻¹ z ∉ leftOf (T.along c) := by simpa using mt (hγ.zpow_apply_mem_leftOf (-1)).1 out
  have left := door.mem_leftOf_along
  have left' := hγ.apply_mem_leftOf.1 (door.along_apply.symm ▸ left : T.along c c.2 ∈ _)
  have stop : a.2 ∈ leftOf (T.along c) :=
    by_contra fun h => by by_picture [cuts.2, sector.1, hγ.not_linked left left' out h]
  have second := ha.lifted.not_linked (self_mem_arcs a) (ha.lifted.apply_mem (inv_mem curve.mem) lift)
  rw [Perm.inv_eq_iff_eq.2 door.along_apply.symm] at second
  by_picture [cuts, ha.lifted.not_linked (self_mem_arcs a) lift, ne_of_mem_of_not_mem start out,
    ne_of_mem_of_not_mem stop out,
    second, ne_of_mem_of_not_mem start out', ne_of_mem_of_not_mem stop out', hγ.not_linked start stop out out']

/-- The walls of the doors that the arc crosses are nested. -/
private theorem nested_of_cuts (hc : c ∈ T.arcs {ℓ}) (hd : d ∈ T.arcs {ℓ}) (near : Ccw d.1 d.2 a.1)
    (far : Ccw c.2 c.1 a.2) (ne : c ≠ d) (beyond : Beyond c.1 c.2 d.1 d.2) : (T.wall c).Nested (T.wall d) := by
  induction h : chordsBetween (T.arcs {ℓ}) c d.swap using Nat.strong_induction_on generalizing c d with | _ n ih => ?_
  have ne' := Prod.ext_iff.not.1 ne
  obtain room | ⟨e, he, left, right⟩ := hℓ.lifted.sameRegion_or hc (swap_mem_arcs hd)
  · have door := (hℓ.of_mem_arcs hd).swap
    have hγ := door.isCurve_along.isHyperbolic
    rw [← Circle.facing_rev, ← (hℓ.of_mem_arcs hd).wall_swap]
    refine (hℓ.adjacent_of_along_ne hc (swap_mem_arcs hd) room fun eq => ?_).2.1
    have start := notMem_leftOf_along ha hℓ transverse hc ⟨by by_picture [far, near, beyond], far⟩
    have stop := notMem_leftOf_along ha.swap hℓ
      (by rw [ha.point_swap, Circle.Transverse, Circle.rev_rev]; exact transverse.swap_left)
      (swap_mem_arcs hd) ⟨by dsimp only [Prod.swap]; by_picture [far, near, beyond], near⟩
    have left := door.mem_leftOf_along
    have := hγ.not_linked left (hγ.apply_mem_leftOf.1 (door.along_apply.symm ▸ left : T.along d.swap d.swap.2 ∈ _))
      (eq ▸ start) stop
    dsimp only [Prod.swap] at this
    by_picture [far, near, beyond, this]
  obtain ⟨first, second⟩ := hℓ.lifted.chordsBetween_lt hc (swap_mem_arcs hd) he left right
  dsimp only [OnLeft, Prod.swap] at right
  obtain ⟨b₁, b₂, ne₁, ne₂⟩ :
      Beyond c.1 c.2 e.2 e.1 ∧ Beyond e.2 e.1 d.1 d.2 ∧ ¬ (c.1 = e.2 ∧ c.2 = e.1) ∧ ¬ (e.2 = d.1 ∧ e.1 = d.2) := by
    by_picture [far.ne₁₂, near.ne₁₂, beyond, ne', left, right, hℓ.lifted.not_linked hc he, hℓ.lifted.not_linked hd he]
  exact (ih _ (h ▸ first) hc (swap_mem_arcs he) (by dsimp only [Prod.swap]; by_picture [near, b₂, hℓ.lifted.ne he]) far
    (Prod.ext_iff.not.2 ne₁) b₁ rfl).trans
    (ih _ (h ▸ second) (swap_mem_arcs he) hd near (by dsimp only [Prod.swap]; by_picture [far, b₁])
      (Prod.ext_iff.not.2 ne₂) b₂ rfl)

/-- The wall on which the arc begins lies before them all. -/
private theorem anchor_mem_side (hc : c ∈ T.arcs {ℓ}) (cuts : Ccw c.1 c.2 a.1 ∧ Ccw c.2 c.1 a.2) :
    Ccw (T.wall c) (T.anchor ℓ a) (T.wall c).rev ∧ Ccw (T.wall c) (T.anchor ℓ a).rev (T.wall c).rev := by
  obtain ⟨d, hd, eq, same⟩ := hℓ.exists_door ha.ne
  rw [hℓ.anchor_eq hd eq same]
  induction h : chordsBetween (T.arcs {ℓ}) d c using Nat.strong_induction_on generalizing c with | _ n ih => ?_
  obtain room | ⟨e, he, left, right⟩ := hℓ.lifted.sameRegion_or hd hc
  · by_picture [(hℓ.adjacent_of_along_ne hd hc room fun chain => notMem_leftOf_along ha hℓ transverse hc cuts
      (by rw [← chain, ← eq]; exact (hℓ.of_mem_arcs hd).mem_leftOf_along)).2.1]
  obtain ⟨cuts', beyond⟩ : (Ccw e.1 e.2 a.1 ∧ Ccw e.2 e.1 a.2) ∧ Beyond c.1 c.2 e.1 e.2 := by
    by_picture [cuts, (same e he).1 left, right, hℓ.lifted.not_linked hc he]
  by_picture [nested_of_cuts ha hℓ transverse hc he cuts'.1 cuts.2 (fun eq => right (eq ▸ onLeft_self c)) beyond,
    ih _ (h ▸ (hℓ.lifted.chordsBetween_lt hd hc he left right).1) he cuts' rfl]

end

/-- A path can get to the other side of a wall only through one of its doors. -/
theorem IsArc.exists_door_of_faces (hℓ : T.IsArc ℓ) (hw : w ∈ (T.point ℓ).walls) (hX : X.1 ≠ X.2) (hZ : Z.1 ≠ Z.2)
    (start : w.Faces (T.anchor ℓ X)) (stop : ¬ w.Faces (T.anchor ℓ Z)) :
    ∃ e ∈ T.arcs {ℓ}, OnLeft e X ∧ ¬ OnLeft e Z ∧ T.wall e = w := by
  obtain ⟨c, hc, eq, room⟩ := hℓ.exists_door hX
  obtain ⟨d, hd, eq', room'⟩ := hℓ.exists_door hZ
  rw [hℓ.anchor_eq hc eq room] at start
  rw [hℓ.anchor_eq hd eq' room'] at stop
  suffices ∃ e ∈ T.arcs {ℓ}, OnLeft e c ∧ ¬ OnLeft e d ∧ T.wall e = w from
    this.imp fun e ⟨he, h⟩ => ⟨he, by rwa [← room e he, ← room' e he]⟩
  clear eq eq' room room'
  induction h : chordsBetween (T.arcs {ℓ}) c d using Nat.strong_induction_on generalizing c d with | _ n ih => ?_
  have ne {e : Chord} (he : e ∈ T.arcs {ℓ}) : e.1 ≠ e.2 := hℓ.lifted.ne he
  obtain room | ⟨e, he, left, right⟩ := hℓ.lifted.sameRegion_or hc hd
  · exact absurd (hℓ.faces_anchor hw (ne hc) (ne hd) room (hℓ.anchor_door hc ▸ start)) (hℓ.anchor_door hd ▸ stop)
  obtain ⟨first, second⟩ := hℓ.lifted.chordsBetween_lt hc hd he left right
  have nested {f Y : Chord} {u v : Cusp} (hf : f ∈ T.arcs {ℓ}) (ne' : u ≠ v) (b : Beyond f.1 f.2 u v)
      (h : OnLeft (u, v) Y) : OnLeft f Y := by
    dsimp only [OnLeft] at h
    by_picture [ne hf, ne', b, h]
  by_cases before : w.Faces (T.wall e)
  swap
  · obtain ⟨f, hf, l, r, eq⟩ := ih _ (h ▸ first) c start hc e before he rfl
    have b : Beyond e.1 e.2 f.1 f.2 := by by_picture [ne he, ne hf, hℓ.lifted.not_linked he hf, r, l, left]
    exact ⟨f, hf, l, mt (nested he (ne hf) b) right, eq⟩
  by_cases after : w.Faces (T.wall e.swap)
  · obtain ⟨f, hf, l, r, eq⟩ := ih _ (h ▸ second) _ after (swap_mem_arcs he) d stop hd rfl
    dsimp only [OnLeft, Prod.swap] at l
    exact ⟨f, hf,
      nested hf (ne he) (by by_picture [ne he, ne hf, hℓ.lifted.not_linked he hf, l, r, right, ne hd]) left, r, eq⟩
  rw [(hℓ.of_mem_arcs he).wall_swap] at after
  exact ⟨e, he, left, right, by
    by_picture [before, after,
      Circle.not_transverse_of_mem_walls ((Circle.walls_eq hw).symm ▸ hℓ.wall_mem_walls_point he),
      Circle.rev_inj (x := T.wall e) (y := w)]⟩

namespace Circle

private theorem transverse_of_across (h : y ∈ x.across y) : (T.point x.chord).Transverse (T.point y.chord) := by
  rw [point_chord, point_chord]
  exact .inl h.2

/-- If `y` crosses `x` at the puncture, then the walls of its other crossings come in the same order as the
crossings. -/
theorem nested_wall (h : y ∈ x.across y) (hc : c ∈ x.cuts y) (hd : d ∈ x.cuts y) (ne : c ≠ d)
    (beyond : Beyond c.1 c.2 d.1 d.2) : (T.wall c).Nested (T.wall d) :=
  nested_of_cuts x.isArc y.isArc (transverse_of_across h) hc.1 hd.1 (by dsimp only [chord]; by_picture [hd.2])
    (by dsimp only [chord]; by_picture [hc.2]) ne beyond

/-- These walls are exactly those that cross `x` between `y` and its next translate. -/
theorem bijOn_wall (h : y ∈ x.across y) : Set.BijOn T.wall (x.cuts y) {w ∈ x.across y | Ccw (x.push y) w y} := by
  have anchor {a : Chord} {t : T.Circle} (ha : T.IsArc a) (either : t = y ∨ t = y.rev)
      (side : Ccw t (T.point a) t.rev) : T.anchor y.chord a = T.push (T.position a.1) t := by
    obtain ⟨q, arc, rfl, turn⟩ := t.exists_lift_before ha.ne.symm
    have door := (y.isArc.mem_arcs_iff_point arc).2 (by rwa [point_chord])
    rw [y.isArc.anchor_eq (X := a) door rfl ((turn.inSector arc ha side).sameRegion y.isArc door), wall]
  -- The chord of `x` begins on the wall `y` and ends on its next translate.
  have start := anchor x.isArc (.inr rfl) (by rw [point_chord, rev_rev]; by_picture [h.2])
  have stop : T.anchor y.chord x.chord.swap = x.push y :=
    anchor (t := y) x.isArc.swap (.inl rfl) (by rw [x.isArc.point_swap, point_chord]; by_picture [h.2])
  rw [chord_fst, push_of_mem_contractible (mem_contractible_of_apply_eq (T.position_mem ⊤) (T.position_apply_top ⊤)),
    Perm.one_apply] at start
  have moves := ccw_push h.2.1
  have moves' : Ccw x y.rev (x.push y).rev :=
    rev_apply (pi_le_mod x.push_mem_pi) y ▸ ccw_push_right h.2.2.rotate.rotate
  refine ⟨fun c ⟨hc, order⟩ => ?_, fun c hc d hd eq => by_contra fun ne => ?_, fun w ⟨⟨hw, crosses⟩, period⟩ => ?_⟩
  · have transverse := transverse_of_across h
    have near := anchor_mem_side x.isArc y.isArc transverse hc (by dsimp only [chord]; by_picture [order])
    have far :=
      anchor_mem_side x.isArc.swap y.isArc (by rw [x.isArc.point_swap, Transverse, rev_rev]; exact transverse.swap_left)
      (swap_mem_arcs hc) (by dsimp only [chord, Prod.swap]; by_picture [order])
    rw [start, rev_rev] at near
    rw [stop, (y.isArc.of_mem_arcs hc).wall_swap, rev_rev] at far
    have period : Ccw (x.push y) (T.wall c) y ∧ Ccw y.rev (T.wall c).rev (x.push y).rev := by
      by_picture [show Ccw (x.push y) y y.rev ∧ Ccw (x.push y) y.rev (x.push y).rev by by_picture [h.2, moves, moves'],
        near, far]
    exact ⟨⟨by simpa using y.isArc.wall_mem_walls_point hc, by by_picture [h.2.1, moves, period.1],
      by by_picture [h.2.2, moves', period.2]⟩, period.1⟩
  · obtain b | b : Beyond c.1 c.2 d.1 d.2 ∨ Beyond d.1 d.2 c.1 c.2 := by
      by_picture [hc.2, hd.2, y.isArc.lifted.not_linked hc.1 hd.1]
    exacts [(nested_wall h hc hd ne b).1.ne₁₂ eq, (nested_wall h hd hc (Ne.symm ne) b).1.ne₁₂ eq.symm]
  · have before : Ccw x w y := by by_picture [moves, period]
    obtain ⟨e, he, left, right, eq⟩ :=
      y.isArc.exists_door_of_faces (w := w) (by rwa [point_chord]) x.isArc.ne x.isArc.swap.ne
        (by rw [start]; by_picture [h.2, before, crosses, not_transverse_of_mem_walls hw, rev_inj (x := y) (y := w)])
        (by rw [stop]; by_picture [crosses, moves, period])
    dsimp only [OnLeft, chord, Prod.swap] at left right
    refine ⟨e, ⟨he, ?_⟩, eq⟩
    have other : ¬ (⊤ = e.1 ∧ x.1 = e.2) := fun same =>
      crosses.1.ne₁₂ (by rw [← eq, ← (Prod.ext_iff (x := x.chord) (y := e)).2 same, wall_chord])
    by_picture [show (⊤ : Cusp) ≠ x.1 from x.isArc.ne, left, right, other]

theorem inter_congr (h : w ∈ y.walls) : x.inter w = x.inter y := by simp only [inter, across, walls_eq h]

theorem ncard_cuts (x y : T.Circle) : (x.cuts y).ncard = T.arcInter x.chord y.chord := by
  have finite := y.isArc.lifted.finite_linked ⊤ x.1
  have split : {w ∈ T.arcs {y.chord} | Linked ⊤ x.1 w.1 w.2} = x.cuts y ∪ Prod.swap '' x.cuts y := by
    refine Set.ext fun w => ⟨fun ⟨hw, h⟩ => h.imp (fun h => ⟨hw, by by_picture [h]⟩) fun h =>
      ⟨w.swap, ⟨swap_mem_arcs hw, by dsimp only [Prod.swap]; by_picture [h]⟩, rfl⟩, ?_⟩
    rintro (⟨hw, h⟩ | ⟨w, ⟨hw, h⟩, rfl⟩)
    exacts [⟨hw, by by_picture [h]⟩, ⟨swap_mem_arcs hw, by dsimp only [Prod.swap]; by_picture [h]⟩]
  have count : _ = 2 * T.arcInter x.chord y.chord := ncard_arcs_linked y.isArc.ne ⊤ x.1
  rw [split] at finite count
  rw [Set.ncard_union_eq (Set.disjoint_left.2 ?_) (finite.subset Set.subset_union_left)
    (finite.subset Set.subset_union_right), Set.ncard_image_of_injective _ Prod.swap_injective] at count
  · omega
  · rintro _ ⟨-, h⟩ ⟨w, ⟨-, h'⟩, rfl⟩
    exact h.1.asymm h'.2

/-- The arcs cross as often as their curves, if we count the crossing at the puncture. -/
theorem Transverse.inter_eq (h : x.Transverse y) : x.inter y = T.arcInter x.chord y.chord + 1 := by
  wlog across : y ∈ x.across y generalizing y
  · have other : y.rev ∈ x.across y.rev :=
      ⟨self_mem_walls _, by simpa only [rev_rev] using Or.resolve_left h fun h => across ⟨self_mem_walls y, h⟩⟩
    rw [← inter_congr (rev_mem_walls (self_mem_walls y)), this (.inl other.2) other,
      ← arcInter_swap_right (b := y.chord)]
    exact congrArg (· + 1) (arcInter_congr (.refl _) y.isArc.swap.sameArc_point).symm
  have bijection := bijOn_wall across
  have finite : (x.cuts y).Finite :=
    (y.isArc.lifted.finite_linked ⊤ x.1).subset fun w ⟨hw, h⟩ => ⟨hw, by by_picture [h]⟩
  have side : y ∈ x.side := across.2.1
  -- Together with `y`, the walls of the crossings fill a half-open interval that meets every orbit once.
  have mem {w : T.Circle} : w ∈ insert y (T.wall '' x.cuts y) ↔ w ∈ x.across y ∧ Ccw x (x.push y) w ∧ ¬ Ccw x y w := by
    have : Ccw x (x.push y) w ∧ ¬ Ccw x y w ↔ w = y ∨ Ccw (x.push y) w y := by by_picture [ccw_push side]
    rw [bijection.image_eq, this, and_or_left, and_iff_right_of_imp fun eq : w = y => eq ▸ across]
    rfl
  rw [inter, eq_comm, ← ncard_cuts, ← bijection.injOn.ncard_image,
    ← Set.ncard_insert_of_notMem (a := y) (by simp [bijection.image_eq]) (finite.image _)]
  refine Set.BijOn.ncard_eq (f := Quotient.mk _) ⟨fun w hw => ⟨w, (mem.1 hw).1, rfl⟩, fun w hw w' hw' eq => ?_, ?_⟩
  · obtain ⟨k, rfl⟩ : x.push.SameCycle w w' := Quotient.exact eq
    obtain ⟨-, low, high⟩ := mem.1 hw
    obtain ⟨-, low', high'⟩ := mem.1 hw'
    have stays := (zpow_push_mem_side k).2 side
    rw [← ccw_zpow_push_iff k] at low high
    have : k < 1 := (ccw_zpow_push_lt_iff side).1 (by rw [zpow_one]; by_picture [low', high, Ccw.ne₁₂ stays])
    have : 0 < k + 1 := (ccw_zpow_push_lt_iff side).1 (by
      rw [zpow_add_one, zpow_zero, Perm.mul_apply, Perm.one_apply]; by_picture [low, high', Ccw.ne₁₂ side])
    obtain rfl : k = 0 := by omega
    rfl
  · rintro _ ⟨w, ⟨hw, left, right⟩, rfl⟩
    obtain ⟨k, period⟩ := exists_zpow_push_between side left
    have power := zpow_mem x.push_mem_pi k
    refine ⟨_, mem.2 ⟨⟨apply_mem_walls power hw, (zpow_push_mem_side k).2 left, ?_⟩, period⟩,
      Quotient.sound (Perm.sameCycle_zpow_left.2 .rfl)⟩
    simpa only [zpow_push_apply_self, zpow_push_apply_rev, rev_apply (pi_le_mod power)] using
      preservesOrder_of_mem_mod (pi_le_mod power) right

end Circle

end Triangulation

end MappingClasses
