import MappingClasses.Frames.Intervals
import MappingClasses.Cover.Tree

/-!
# Combing a triangulation along an arc system

Give every arc of a system a preferred end, its *home*. The lifts of the arcs, which we call *walls*, cut the edges of
the triangulation into segments. Slide both ends of each segment along their walls to their homes. We show that the
walls and the slid segments together form a triangulation: they do not cross each other (`Slid.avoids`,
`Slid.not_linked`), and every other chord crosses one of them (`slid_of_avoids`).

This is Mosher's combing, done in one step. Note 000179 on braids uses the same construction for its Proposition 9.1(d),
and counts the sides of the faces. Here the reason is that, seen from any region between the walls, sliding is a
monotone map of the circle.
-/

noncomputable section

namespace MappingClasses

open Equiv

namespace Combing

/-- Chords that do not cross, each with a preferred end, its `home`. Every cusp counts as a wall too, of length zero, so
that the first and the last segment of an edge need no special treatment. -/
structure Walls where
  set : Set Chord
  home : Chord → Cusp
  self_mem : ∀ x, (x, x) ∈ set
  swap_mem : ∀ {w : Chord}, w ∈ set → (w.2, w.1) ∈ set
  not_linked : ∀ {u w : Chord}, u ∈ set → w ∈ set → ¬ Linked u.1 u.2 w.1 w.2
  finite : ∀ x y, {w ∈ set | Linked x y w.1 w.2}.Finite
  hasEnd_home : ∀ w, HasEnd w (home w)
  home_swap : ∀ {w : Chord}, w ∈ set → home (w.2, w.1) = home w

namespace Walls

variable (W : Walls) {u v w u' v' c c' : Chord} {p q r s x y z x' y' : Cusp}

/-- The two walls face each other, with no wall in between. -/
structure Facing (u v : Chord) : Prop where
  left : u ∈ W.set
  right : v ∈ W.set
  separate : Separate u v
  empty : ∀ w ∈ W.set, Within u w → Within v (w.2, w.1) → w = u ∨ (w.2, w.1) = v

/-- The walls `u` and `v` cut a segment out of the edge from `x` to `y`. -/
structure Segment (x y : Cusp) (u v : Chord) : Prop extends W.Facing u v where
  farey : Farey x y
  start : Hides u x
  finish : Hides v y

/-- The chord is a segment of an edge, after sliding. -/
def Slid (c : Chord) : Prop := ∃ x y u v, W.Segment x y u v ∧ c = (W.home u, W.home v)

/-- The chord from `p` to `q` crosses no wall. -/
def Avoids (p q : Cusp) : Prop := ∀ w ∈ W.set, ¬ Linked p q w.1 w.2

variable {W}

theorem Facing.symm (h : W.Facing u v) : W.Facing v u :=
  ⟨h.right, h.left, h.separate.symm, fun _ hw hv hu => (h.empty _ (W.swap_mem hw) hu hv).symm⟩

theorem Segment.symm (h : W.Segment x y u v) : W.Segment y x v u :=
  ⟨h.toFacing.symm, h.farey.symm, h.finish, h.start⟩

/-! ## Slid segments cross neither the walls nor each other -/

/-- A wall that hides all of `u` and has an end of `v` strictly in front of it is `u` itself. -/
theorem Facing.eq_of_within (h : W.Facing u v) (hw : w ∈ W.set) (within : Within u w) (hq : HasEnd v q)
    (front : Ccw w.2 q w.1) : w = u := by
  have separate : Separate w v := by by_picture [front, hq, W.not_linked hw h.right, within, h.separate]
  refine (h.empty w hw within (by by_picture [front, hq, separate])).resolve_right ?_
  rintro rfl
  by_picture [front, hq]

/-- A chord between the ends of two walls that face each other crosses no wall. -/
theorem Facing.avoids (h : W.Facing u v) (hp : HasEnd u p) (hq : HasEnd v q) : W.Avoids p q := by
  have key {w : Chord} (hw : w ∈ W.set) (back : Ccw w.1 p w.2) (front : Ccw w.2 q w.1) : False := by
    have out : ¬ Ccw u.1 q u.2 := by by_picture [hq, h.separate]
    obtain rfl := h.eq_of_within hw (by by_picture [back, front, hp, W.not_linked hw h.left, out]) hq front
    by_picture [back, hp]
  intro w hw linked
  obtain ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ := linked.symm
  exacts [key hw h₁ h₂, key (W.swap_mem hw) h₂ h₁]

/-- If two slid segments crossed, their walls would hide disjoint intervals. -/
theorem Facing.separate_of_linked (h : W.Facing u v) (h' : W.Facing u' v')
    (linked : Linked (W.home u) (W.home v) (W.home u') (W.home v')) : Separate u u' := by
  have key {u v u' v' : Chord} (h : W.Facing u v) (h' : W.Facing u' v')
      (linked : Linked (W.home u) (W.home v) (W.home u') (W.home v')) :
      InFront u' (W.home u) (W.home v) ∧ ¬ Within u u' := by
    have out : ¬ Ccw u'.1 (W.home v') u'.2 := by by_picture [W.hasEnd_home v', h'.separate]
    have front : InFront u' (W.home u) (W.home v) := by
      by_picture [linked, W.hasEnd_home u', out, h.avoids (W.hasEnd_home u) (W.hasEnd_home v) u' h'.left]
    refine ⟨front, fun within => ?_⟩
    have side : Ccw u'.2 (W.home v) u'.1 ∨ Within u' u := by by_picture [within, W.hasEnd_home u, front]
    obtain rfl : u' = u := side.elim (h.eq_of_within h'.left within (W.hasEnd_home v)) (·.antisymm within)
    by_picture [linked]
  obtain ⟨front, not_within⟩ := key h h' linked
  exact ((front.compare (by by_picture [W.hasEnd_home u]) (by by_picture [W.hasEnd_home v, h.separate])
    (W.not_linked h.left h'.left)).resolve_left not_within).resolve_left (key h' h linked.symm).2

/-- A slid segment crosses no wall. -/
theorem Slid.avoids (h : W.Slid c) : W.Avoids c.1 c.2 := by
  obtain ⟨x, y, u, v, h, rfl⟩ := h
  exact h.avoids (W.hasEnd_home u) (W.hasEnd_home v)

/-- Slid segments do not cross, because their edges do not. -/
theorem Slid.not_linked (h : W.Slid c) (h' : W.Slid c') : ¬ Linked c.1 c.2 c'.1 c'.2 := by
  obtain ⟨x, y, u, v, h, rfl⟩ := h
  obtain ⟨x', y', u', v', h', rfl⟩ := h'
  have key {x y x' y' : Cusp} {u v u' v' : Chord} (h : W.Segment x y u v) (h' : W.Segment x' y' u' v')
      (linked : Linked (W.home u) (W.home v) (W.home u') (W.home v')) :
      Ccw (W.home u) (W.home u') (W.home v) → Ccw x x' y :=
    ccw_of_ends (h.separate_of_linked h'.toFacing linked)
      (h.symm.separate_of_linked h'.toFacing linked.swap_left).symm h.separate.symm
      (W.hasEnd_home u) (W.hasEnd_home u') (W.hasEnd_home v) h.start h'.start h.finish
  exact fun linked => h.farey.not_linked h'.farey <| Or.imp
    (.imp (key h h' linked) (key h.symm h'.symm linked.swap_left.swap_right))
    (.imp (key h h'.symm linked.swap_right) (key h.symm h' linked.swap_left)) linked

/-! ## There is no room for another arc -/

variable (W) in
/-- Seen from the chord between `p` and `q`, the nearest wall that hides `x` is `u`. -/
structure Nearest (p q x : Cusp) (u : Chord) : Prop where
  mem : u ∈ W.set
  hides : Hides u x
  front : InFront u p q
  within : ∀ w ∈ W.set, Hides w x → InFront w p q → Within w u

/-- There is a nearest wall, because only finitely many lie in between. -/
theorem exists_nearest (ne : p ≠ q) (x : Cusp) : ∃ u, W.Nearest p q x u := by
  let S := {w ∈ W.set | Hides w x ∧ InFront w p q}
  have : Nonempty S := ⟨(x, x), W.self_mem x, hides_self x, by by_picture [ne]⟩
  have : IsPreorder Chord Within := { refl _ := by by_picture [], trans _ _ _ := Within.trans }
  have chain : IsChain Within S := fun u ⟨mem, hides, front⟩ v ⟨mem', hides', front'⟩ _ =>
    (front'.compare front.1 front.2.1 (W.not_linked mem mem')).imp_right
      (·.resolve_right (by by_picture [hides, hides']))
  obtain ⟨⟨u, mem, hides, front⟩, within⟩ := chain.directedOn.directed_val.finite_set_le
    (((W.finite x p).union (W.finite x q)).preimage Subtype.val_injective.injOn)
  refine ⟨u, mem, hides, front, fun w hw hides' front' => ?_⟩
  by_cases linked : Linked x p w.1 w.2 ∨ Linked x q w.1 w.2
  · exact within ⟨w, hw, hides', front'⟩ (by simpa [hw] using linked)
  · have cusp : w.1 = x ∧ w.2 = x := by by_picture [hides', front', linked]
    by_picture [cusp, hides]

/-- Two walls that can be seen from the same place face each other. -/
theorem Nearest.facing (hu : W.Nearest p q x u) (hv : W.Nearest p q y v) (avoids : W.Avoids p q)
    (new : (p, q) ∉ W.set) (ne : u ≠ v) : W.Facing u v := by
  have nested {x y : Cusp} {u v : Chord} (hu : W.Nearest p q x u) (hv : W.Nearest p q y v) (h : Within u v) : u = v :=
    h.antisymm (hu.within v hv.mem (h.hides hu.hides) hv.front)
  refine ⟨hu.mem, hv.mem, ((hv.front.compare hu.front.1 hu.front.2.1 (W.not_linked hu.mem hv.mem)).resolve_left
    (mt (nested hu hv) ne)).resolve_left (mt (nested hv hu) ne.symm), fun w hw hu' hv' => ?_⟩
  have other (w : Chord) (hw : w ∈ W.set) : ¬ (w.1 = p ∧ w.2 = q) := fun ⟨h₁, h₂⟩ => new (h₁ ▸ h₂ ▸ hw)
  have side : InFront w p q ∨ InFront (w.2, w.1) p q := by
    by_picture [other _ (W.self_mem p), avoids w hw, other w hw, other _ (W.swap_mem hw)]
  exact side.imp (fun h => (hu.within w hw (hu'.hides hu.hides) h).antisymm hu')
    fun h => (hv.within _ (W.swap_mem hw) (hv'.hides hv.hides) h).antisymm hv'

/-- If a monotone map of the circle fixes `p` and `q`, then the image of some edge joins them or crosses their chord. -/
theorem _root_.MappingClasses.Combing.exists_edge_of_monotone {κ : Cusp → Cusp}
    (mono : ∀ x y z, Ccw (κ x) (κ y) (κ z) → Ccw x y z) (hp : κ p = p) (hq : κ q = q) (ne : p ≠ q)
    (apart : ∀ x y, Farey x y → ¬ Linked p q (κ x) (κ y)) : ∃ x y, Farey x y ∧ κ x = p ∧ κ y = q := by
  by_contra none
  replace none {x y : Cusp} (h : Farey x y) (hx : κ x = p) : κ y ≠ q := fun hy => none ⟨x, y, h, hx, hy⟩
  -- On the way to `q`, each edge has an end that is mapped to `p`.
  have step {x y z : Cusp} (h : FareyTriangle x y z) (ahead : Ccw z y q) (hx : κ x = p) : κ z = p ∨ κ y = p := by
    have h₁ := mt (mono x z y) h.ccw.asymm
    have h₂ := mt (mono z q y) ahead.asymm
    rw [hx] at h₁
    rw [hq] at h₂
    have h₃ : κ y ≠ κ z ∨ κ y = p := by
      have h₃ := mt (mono x q y) (by by_picture [h.ccw, ahead])
      have h₄ := mt (mono x z q) (by by_picture [h.ccw, ahead])
      rw [hx, hq] at h₃ h₄
      by_picture [ne, h₃, h₄, none h.farey hx]
    by_picture [ne, h₁, h₂, h₃, apart y z h.rotate.farey, none h.farey hx, none h.rotate.rotate.farey.symm hx]
  have never {x y : Cusp} (h : Farey x y) (ahead : Ccw x y q) : ¬ (κ x = p ∨ κ y = p) := by
    refine h.induction_towards (P := fun x y => ¬ (κ x = p ∨ κ y = p)) ?_ ?_ ?_ ahead
    · exact fun x y h one => one.elim (none h.rotate.rotate.farey.symm · hq) (none h.rotate.farey · hq)
    · exact fun x y z h ahead ih one => ih (one.elim .inl (step h.rotate ahead))
    · exact fun x y z h ahead ih one => ih (one.elim (step h ahead) .inr)
  obtain ⟨y, edge⟩ := exists_farey p
  obtain ahead | ahead := ccw_or_ccw edge.ne (fun eq => none edge hp (eq ▸ hq)) ne
  exacts [never edge ahead (.inl hp), never edge.symm ahead (.inr hp)]

/-- A chord that crosses no wall and no slid segment is itself a wall or a slid segment. -/
theorem slid_of_avoids (avoids : W.Avoids p q) (new : (p, q) ∉ W.set)
    (apart : ∀ c, W.Slid c → ¬ Linked p q c.1 c.2) : W.Slid (p, q) := by
  have ne : p ≠ q := fun eq => new (eq ▸ W.self_mem p)
  choose wall nearest using W.exists_nearest ne
  have facing {x y : Cusp} (h : W.home (wall x) ≠ W.home (wall y)) : W.Facing (wall x) (wall y) :=
    (nearest x).facing (nearest y) avoids new (mt (congrArg W.home) h)
  have slid {x y : Cusp} (edge : Farey x y) (h : W.home (wall x) ≠ W.home (wall y)) :
      W.Slid (W.home (wall x), W.home (wall y)) :=
    ⟨x, y, _, _, ⟨facing h, edge, (nearest x).hides, (nearest y).hides⟩, rfl⟩
  -- Send each cusp to the home of the nearest wall that hides it. This map takes edges to slid segments or to points.
  obtain ⟨x, y, edge, hx, hy⟩ := exists_edge_of_monotone (κ := fun x => W.home (wall x))
    (fun x y z h => ccw_of_ends (facing h.ne₁₂).separate (facing h.ne₂₃).separate (facing h.ne₁₃.symm).separate
      (W.hasEnd_home _) (W.hasEnd_home _) (W.hasEnd_home _) (nearest x).hides (nearest y).hides (nearest z).hides h)
    (by by_picture [W.hasEnd_home (wall p), (nearest p).hides, (nearest p).front.1] : W.home (wall p) = p)
    (by by_picture [W.hasEnd_home (wall q), (nearest q).hides, (nearest q).front.2.1] : W.home (wall q) = q) ne
    fun x y edge linked => apart _ (slid edge linked.ne_right) linked
  exact hx ▸ hy ▸ slid edge (by rwa [hx, hy])

/-! ## Parallel segments

Follow two facing walls until they part. They do so in a triangle whose third corner is hidden by neither. -/

/-- If a segment does not slide onto a wall, then the far end of its edge is not an end of its first wall. -/
theorem Segment.not_hasEnd (h : W.Segment x y u v) (new : (W.home u, W.home v) ∉ W.set) : ¬ HasEnd u y := by
  intro hy
  have hv : HasEnd u (W.home v) := by by_picture [hy, h.finish, h.separate, W.hasEnd_home v]
  obtain hu | hu := W.hasEnd_home u <;> obtain hv | hv := hv <;> rw [← hu, ← hv] at new
  exacts [new (W.self_mem _), new h.left, new (W.swap_mem h.left), new (W.self_mem _)]

/-- The same two walls also cut a segment out of an edge just after which they part. -/
theorem Segment.exists_last (h : W.Segment x y u v) (hy : ¬ HasEnd u y) (hx : ¬ HasEnd v x) :
    ∃ x y, W.Segment x y u v ∧ ¬ Hides u (apex x y) ∧ ¬ Hides v (apex x y) := by
  obtain ⟨t, ahead, hu, hv⟩ : ∃ t, Ccw x y t ∧ ¬ Hides u t ∧ ¬ Hides v t := by
    by_cases cusp : u.1 = u.2
    · by_cases cusp' : v.1 = v.2
      · exact ⟨apex x y, h.farey.triangle.ccw, by by_picture [cusp, h.start, h.farey.triangle.ccw],
          by by_picture [cusp', h.finish, h.farey.triangle.ccw]⟩
      · exact ⟨v.2, by by_picture [cusp, h.start, cusp', hx, h.separate, h.finish]⟩
    · exact ⟨u.1, by by_picture [cusp, h.start, hy, h.finish, h.separate]⟩
  refine h.farey.induction_towards (P := fun x y => W.Segment x y u v →
    ∃ x y, W.Segment x y u v ∧ ¬ Hides u (apex x y) ∧ ¬ Hides v (apex x y)) ?_ ?_ ?_ ahead h
  · exact fun x y triangle h => ⟨x, y, h, triangle.apex_eq ▸ ⟨hu, hv⟩⟩
  · intro x y z triangle ahead ih h
    by_cases hz : Hides v z
    · exact ih ⟨h.toFacing, triangle.rotate.rotate.farey.symm, h.start, hz⟩
    have out : ¬ Hides u y := by by_picture [h.separate, h.finish]
    exact ⟨x, y, h, triangle.apex_eq.symm ▸ ⟨by by_picture [triangle.ccw, ahead, h.start, hu, out], hz⟩⟩
  · intro x y z triangle ahead ih h
    by_cases hz : Hides u z
    · exact ih ⟨h.toFacing, triangle.rotate.farey.symm, hz, h.finish⟩
    have out : ¬ Hides v x := by by_picture [h.separate, h.start]
    exact ⟨x, y, h, triangle.apex_eq.symm ▸ ⟨hz, by by_picture [triangle.ccw, ahead, h.finish, hv, out]⟩⟩

end Walls

end Combing

end MappingClasses
