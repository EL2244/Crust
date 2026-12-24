import MappingClasses.Arcs.Frames
import MappingClasses.Curves.Orbits

/-!
# A boundary circle with one side

Cut the surface along an arc system, to which we want to add an arc. A boundary circle with several sides can be
shortened by cutting off a corner, so the *monogons*, the circles with a single side, are the ones that need thought.
Beside a monogon runs a simple closed path `γ`. Either it surrounds a puncture, which is then joined to the corner by a
*spoke*, or it is a curve. In the second case any simple arc that *escapes* across the curve supplies a new arc: we
follow it until it meets the system again, and slide both ends of that segment into corners. If no early image of the
side under a class escapes, then the curve reduces the class.

Below, `E` holds the lifts of the system, and `R` those of the arc that may escape.
-/

noncomputable section

namespace MappingClasses.Growth

open Equiv Triangulation

/-- The consecutive sides `x y` and `y z` of a face of `E` cover the same side, and `γ` takes the second to the
first. -/
structure IsMonogon (T : Triangulation) (E : Set Chord) (γ : Perm Cusp) (x y z : Cusp) : Prop where
  system : T.IsLiftedSystem E
  corner : IsCorner E x y z
  mem : γ ∈ T.deck
  middle : γ y = x
  last : γ z = y

/-- A chord of `R` begins between `x` and `z`, and ends at `q`, on the right of the axis of `γ`. -/
def Escapes (R : Set Chord) (γ : Perm Cusp) (x z q : Cusp) : Prop := q ∉ leftOf γ ∧ ∃ p, (p, q) ∈ R ∧ Ccw x p z

/-- Of the chords that escape, the one that is nearest to `x` ends at `q`. -/
structure IsFirstEscape (R : Set Chord) (γ : Perm Cusp) (x z q : Cusp) : Prop where
  escapes : Escapes R γ x z q
  first : ∀ {q'}, Escapes R γ x z q' → ¬ Ccw z q q'

/-- We walk from `y` towards `q`. If we meet a chord of `E`, we follow it to the left. We arrive at `v`. -/
def Slides (E : Set Chord) (y q v : Cusp) : Prop := Misses E y q ∧ v = q ∨ ∃ b, IsFirstCrossed E y q b v

/-- `γ` is a curve that crosses none of its first `T.size` images under `f`. Its orbit is then an invariant curve system
(`Reduces.isCurveSystem`). -/
structure Reduces (T : Triangulation) (f γ : Perm Cusp) : Prop where
  isCurve : T.IsCurve γ
  not_crosses : ∀ n ≤ T.size, ∀ β, T.SameCurve (f ^ n * γ * (f ^ n)⁻¹) β → ¬ Crosses γ β

variable {T T' : Triangulation} {E R : Set Chord} {f γ δ φ : Perm Cusp} {p q t u v v' x y z : Cusp}

theorem Slides.misses (h : Slides E y q v) : Misses E y v := by
  obtain ⟨misses, rfl⟩ | ⟨b, first⟩ := h
  exacts [misses, first.misses_left]

theorem Slides.unique (h : Slides E y q v) (h' : Slides E y q v') : v = v' := by
  have crossed {b c} (first : IsFirstCrossed E y q b c) : ¬ Misses E y q := fun misses =>
    misses first.mem (.inl ⟨first.right, first.left⟩)
  obtain ⟨misses, eq⟩ | ⟨b, first⟩ := h <;> obtain ⟨misses', eq'⟩ | ⟨b', first'⟩ := h'
  exacts [eq.trans eq'.symm, (crossed first' misses).elim, (crossed first misses').elim, (first.unique first').2]

/-! ## Sliding the ends of a segment keeps it simple -/

/-- `p` is the corner `u`, or is hidden from `v` by a side that ends at `u`. -/
def Behind (E : Set Chord) (v u p : Cusp) : Prop := p = u ∨ ∃ x, (x, u) ∈ E ∧ Ccw x p u ∧ ¬ Ccw x v u

theorem Behind.deck (h : Behind E v u p) (hE : T.IsLiftedSystem E) (hδ : δ ∈ T.deck) : Behind E (δ v) (δ u) (δ p) :=
  h.imp (congrArg δ) fun ⟨x, mem, order⟩ => ⟨δ x, hE.apply_mem hδ mem, by simpa only [ccw_apply_iff hδ] using order⟩

theorem Behind.ccw {c d : Cusp} (h : Behind E v u p) (misses : Misses E c d) (order : Ccw c u d ∧ Ccw d v c) :
    p = u ∨ Ccw c p u :=
  h.imp_right fun ⟨x, mem, hides⟩ => by by_picture [order, misses mem, hides]

/-- If two translates of the chord `u v` crossed, then so would the same translates of the chord `p q`. -/
theorem apart_of_behind (hE : T.IsLiftedSystem E) (hR : T.IsLiftedSystem R) (mem : (p, q) ∈ R) (misses : Misses E u v)
    (hp : Behind E v u p) (hq : Behind E u v q) : T.Apart (u, v) (u, v) := by
  have key {u' v' p' q'} (mem' : (p', q') ∈ R) (misses' : Misses E u' v') (hp' : Behind E v' u' p')
      (hq' : Behind E u' v' q') (order : Ccw u u' v ∧ Ccw v v' u) : False := by
    have turned : Ccw v' u u' ∧ Ccw u' v v' := by by_picture [order]
    by_picture [order, hp.ccw (Misses.symm misses') turned, hp'.ccw misses order, hq.ccw misses' turned.symm,
      hq'.ccw (Misses.symm misses) order.symm, hR.not_linked mem mem']
  rintro δ hδ (order | order)
  · exact key (hR.apply_mem hδ mem) (Misses.deck misses hE hδ) (hp.deck hE hδ) (hq.deck hE hδ) order
  · exact key (hR.apply_mem hδ (hR.swap_mem mem)) (Misses.deck (Misses.symm misses) hE hδ) (hq.deck hE hδ)
      (hp.deck hE hδ) order

namespace IsMonogon

variable (h : IsMonogon T E γ x y z)
include h

theorem unique {z' : Cusp} (h' : IsMonogon T E δ x y z') : z = z' ∧ γ = δ := by
  obtain rfl := h.corner.unique h'.corner
  exact ⟨rfl, deck_ext h.mem h'.mem h.corner.ccw.ne₂₃ (h.middle.trans h'.middle.symm) (h.last.trans h'.last.symm)⟩

theorem sameArc : T.SameArc (x, y) (y, z) := .symm ⟨γ, h.mem, h.middle, h.last⟩

/-- The closed path `γ` is the side, pushed off its puncture. -/
theorem runsBeside : T.RunsBeside γ y := by
  have next : γ⁻¹ y = z := by simp [← h.last]
  refine ⟨h.mem, ?_, ?_, ?_⟩ <;> simp only [h.middle, next]
  · exact h.system.isArcSystem.isArc (h.system.swap_mem h.corner.first)
  · exact h.corner.ccw.rotate
  have turned : (y, T.loop y z) ∈ E := by
    simpa only [loop_apply_self] using h.system.apply_mem (T.loop_mem y) h.corner.second
  have ne : T.loop y z ≠ x := fun eq =>
    not_sameArc_swap (a := (x, y)) h.corner.ccw.ne₁₂ (h.sameArc.trans ⟨_, T.loop_mem y, T.loop_apply_self y, eq⟩)
  by_picture [h.corner.ccw, T.ccw_loop h.corner.ccw.ne₂₃.symm, h.corner.empty turned, ne]

/-- A cusp that moves in the same direction as the corners does not span a triangle with the side. One of the two other
edges would be longer than a period, and would cross its own translate. -/
theorem not_triangle (hφ : IsLift T T' φ) (order : Ccw p (γ x) x ∧ Ccw p x y ∧ Ccw p (γ t) t)
    (apart : ¬ Linked x (γ t) p (γ p)) : ¬ FareyTriangle (φ x) (φ y) (φ t) := fun triangle => by
  have simple {u v} (edge : Farey (φ u) (φ v)) : ¬ Linked u v (γ u) (γ v) :=
    ((isArc_smul_iff (a := (u, v)) hφ).1 (isArc_of_farey edge)).apart γ h.mem
  have left := hφ.ccw_iff.1 triangle.ccw
  have first := simple triangle.2.1
  have same := ccw_apply_iff (x := p) (y := y) (z := t) h.mem
  have same' := ccw_apply_iff (x := p) (y := t) (z := y) h.mem
  have left' := (ccw_apply_iff h.mem).2 left
  rw [h.middle] at first same same' left'
  by_picture [order, left, left', first, simple triangle.2.2.1, apart, same, same']

/-! ## Around a puncture -/

theorem ccw_of_fixed (fixed : γ p = p) (ne : u ≠ p) : Ccw p (γ u) u := by
  have := T.ccw_loop (p := p) (x := γ u) (fixed ▸ γ.injective.ne ne)
  simpa [h.runsBeside.eq_loop_inv fixed] using this

theorem order_of_fixed (fixed : γ p = p) : Ccw p x y ∧ Ccw p y z :=
  ⟨h.middle ▸ h.ccw_of_fixed fixed fun eq => h.corner.ccw.ne₁₂ (by rw [← h.middle, eq, fixed]),
    h.last ▸ h.ccw_of_fixed fixed fun eq => h.corner.ccw.ne₂₃ (by rw [← h.last, eq, fixed])⟩

/-- In any triangulation that contains the side, the puncture is the third corner of the triangle on its left. -/
theorem triangle_of_fixed (fixed : γ p = p) (hφ : IsLift T T' φ) (edge : Farey (φ x) (φ y)) :
    FareyTriangle (φ x) (φ y) (φ p) := by
  obtain ⟨t, eq⟩ := φ.surjective (apex (φ x) (φ y))
  have triangle : FareyTriangle (φ x) (φ y) (φ t) := eq ▸ edge.triangle
  suffices t = p from this ▸ triangle
  by_contra ne
  have order := (h.order_of_fixed fixed).1
  exact h.not_triangle hφ ⟨h.ccw_of_fixed fixed order.ne₁₂.symm, order, h.ccw_of_fixed fixed ne⟩
    (by rw [fixed]; by_picture []) triangle

/-- The spoke can be added to the system. -/
theorem insert_spoke (fixed : γ p = p) : T.IsArcSystem (insert (y, p) E) := by
  obtain ⟨T', φ, hφ, sub⟩ := h.system.isArcSystem.exists_frame
  exact hφ.isLiftedSystem.isArcSystem.mono
    (Set.insert_subset (h.triangle_of_fixed fixed hφ.inv (sub h.corner.first)).2.1 sub)

/-- The spoke is new. -/
theorem spoke_notMem (fixed : γ p = p) : (y, p) ∉ E := fun mem => by
  by_picture [h.order_of_fixed fixed, h.corner.empty mem]

/-! ## Beside a curve -/

variable (free : ∀ p, γ p ≠ p)
include free

/-- The corners lie on the left of the axis of `γ`, which we call its near side. -/
theorem corners_near : x ∈ leftOf γ ∧ y ∈ leftOf γ ∧ z ∈ leftOf γ :=
  have hγ := isHyperbolic h.mem free
  have near := h.runsBeside.mem_leftOf
  ⟨h.middle ▸ hγ.apply_mem_leftOf.2 near, near, hγ.apply_mem_leftOf.1 (h.last.symm ▸ near)⟩

theorem order_of_far (far : q ∉ leftOf γ) : Ccw q (γ x) x ∧ Ccw q x y ∧ Ccw q y z :=
  have hγ := isHyperbolic h.mem free
  have ⟨hx, hy, hz⟩ := h.corners_near free
  ⟨hγ.ccw_left hx far, h.middle ▸ hγ.ccw_left hy far, h.last ▸ hγ.ccw_left hz far⟩

/-- In any triangulation that contains the side, the third corner of the triangle on its left lies across the axis. -/
theorem far_of_triangle (hφ : IsLift T T' φ) (triangle : FareyTriangle (φ x) (φ y) (φ t)) :
    t ∉ leftOf γ := fun near => by
  have hγ := isHyperbolic h.mem free
  obtain ⟨p, far⟩ := hγ.exists_right
  have order := h.order_of_far free far
  exact h.not_triangle hφ ⟨order.1, order.2.1, hγ.ccw_left near far⟩
    (hγ.not_linked (h.corners_near free).1 (hγ.apply_mem_leftOf.2 near) far (mt hγ.apply_mem_leftOf.1 far)) triangle

/-- The first escaping segment gives an arc that can be added to the system. -/
theorem insert_segment (hR : T.IsLiftedSystem R) (hq : IsFirstEscape R γ x z q) (slides : Slides E y q v) :
    T.IsArcSystem (insert (y, v) E) := by
  have hγ := isHyperbolic h.mem free
  obtain ⟨far, p, mem, between⟩ := hq.escapes
  have order := (h.order_of_far free far).2
  -- The segment begins on the first of the two sides, or else its translate would come before it.
  have early : ¬ Ccw y p z := fun late => by
    have shifted : Ccw x (γ p) y := by simpa only [h.middle, h.last] using (ccw_apply_iff h.mem).2 late
    exact hq.first ⟨mt hγ.apply_mem_leftOf.1 far, γ p, hR.apply_mem h.mem mem, by by_picture [shifted, h.corner.ccw]⟩
      (hγ.ccw_right (h.corners_near free).2.2 far)
  have ⟨ne, outside, behind⟩ : y ≠ v ∧ ¬ Ccw x v y ∧ Behind E y v q := by
    obtain ⟨-, rfl⟩ | ⟨b, first⟩ := slides
    · exact ⟨by by_picture [order], by by_picture [order], .inl rfl⟩
    · exact ⟨first.left.ne₂₃.symm,
        by by_picture [order, first.right, first.left, h.system.not_linked h.corner.first first.mem],
        .inr ⟨b, first.mem, by by_picture [first.right, first.left]⟩⟩
  have start : p = y ∨ Ccw x p y := by by_picture [h.corner.ccw, between, early]
  exact h.system.insert_of_misses ⟨ne, apart_of_behind h.system hR mem slides.misses
    (start.imp_right fun hides => ⟨x, h.corner.first, hides, outside⟩) behind⟩ slides.misses

/-- That arc is new, because the segment does not just cut off a corner. -/
theorem segment_notMem (far : q ∉ leftOf γ) (slides : Slides E y q v) : (y, v) ∉ E := fun mem => by
  have order := h.order_of_far free far
  obtain ⟨-, rfl⟩ | ⟨b, first⟩ := slides
  · by_picture [order, h.corner.empty mem]
  obtain rfl : v = x := by
    by_picture [order.2, first.right, first.left, h.corner.empty mem, h.system.not_linked h.corner.first first.mem]
  have before : IsCorner E (γ v) v y := by simpa only [h.middle, h.last] using h.corner.deck h.system h.mem
  by_picture [order, first.right, before.empty (h.system.swap_mem first.mem)]

/-- If any chord of `R` crosses the axis, then one of them escapes. -/
theorem exists_escapes (hR : T.IsLiftedSystem R) (mem : (p, q) ∈ R) (separates : Separates γ p q) :
    ∃ q, Escapes R γ x z q := by
  have hγ := isHyperbolic h.mem free
  wlog near : p ∈ leftOf γ generalizing p q
  · exact this (hR.swap_mem mem) separates.symm (by simpa [Separates, near] using separates)
  have far : q ∉ leftOf γ := by simpa [Separates, near] using separates
  obtain ⟨k, meets⟩ := hγ.exists_linked_left h.runsBeside.mem_leftOf near far
  obtain ⟨p, rfl⟩ := (γ ^ k).surjective p
  obtain ⟨q, rfl⟩ := (γ ^ k).surjective q
  rw [hγ.zpow_apply_mem_leftOf] at far
  rw [(γ ^ k).injective.eq_iff, (hγ.preservesOrder.zpow k).linked_iff, h.middle] at meets
  exact ⟨q, far, p, by simpa using hR.apply_mem (inv_mem (zpow_mem h.mem k)) mem,
    by by_picture [(h.order_of_far free far).2, meets]⟩

/-- If none of the first images of the side escapes, then the curve beside it reduces the class. -/
theorem reduces (hf : IsLift T T f) (trapped : ∀ n ≤ T.size, ∀ q, ¬ Escapes (T.arcs {f ^ n • (x, y)}) γ x z q) :
    Reduces T f γ := by
  refine ⟨h.runsBeside.isCurve free, fun n le β same crosses => ?_⟩
  have hβ := same.mem ((hf.pow n).conj_mem h.mem)
  obtain ⟨δ, hδ, eq⟩ := same
  have hR := ((h.system.isArcSystem.isArc h.corner.first).map (hf.pow n)).isArcSystem.lifted
  obtain ⟨k, separates⟩ := crosses.exists_separates (isHyperbolic h.mem free) hβ (δ ((f ^ n) y))
  rw [show β (δ ((f ^ n) y)) = δ ((f ^ n) x) by simp [← eq, h.middle]] at separates
  obtain ⟨q, escapes⟩ := h.exists_escapes free hR
    (hR.apply_mem (zpow_mem hβ k) (hR.apply_mem hδ (subset_arcs rfl))) separates.symm
  exact trapped n le q escapes

end IsMonogon

end MappingClasses.Growth
