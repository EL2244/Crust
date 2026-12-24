import MappingClasses.Closed.Words.Before
import MappingClasses.Closed.Words.Colours
import MappingClasses.Closed.Words.Tiles

/-!
# The median tile

The *median* of three points of the circle is the tile whose corners alternate with them. We want to push the puncture
to a corner of its triangle, much as the paper's Lemma 8.11 moves it into a region of a filling pair.

We replace each of the three points by a wall just before it, to which a trail leads. The tile lies in the median room
of these walls. They cut the walls of that room into three intervals, and the tile comes from the triangle with a corner
in each. The trails to two of the walls have to pass the wall of one of two corners, and that gives the push.
-/

noncomputable section

namespace MappingClasses

open Complexity Equiv

open Triangulation

namespace Triangulation

/-- The wall behind which `p` lies comes strictly between those on which the edges `X` and `Y` begin. -/
def BetweenWalls (T : Triangulation) (ℓ X Y : Chord) (p : Cusp) : Prop :=
  ¬ T.BehindWall ℓ X p ∧ ¬ T.BehindWall ℓ Y p ∧ Ccw X.1 p Y.1

/-- The wall through the tip of the trail ends between `a` and `b`. -/
def Reaches (T : Triangulation) (ℓ : Chord) (t : Trail) (a b : T.Circle) : Prop :=
  T.IsArc (⊤, t.1) ∧ ∃ y, T.EndAt ℓ (T.tip t) y ∧ Ccw a y b

variable {T : Triangulation} [T.IsClosed] {ℓ K X Y : Chord} {p q : Cusp} {t : Trail} (hℓ : Farey ℓ.1 ℓ.2)
    (hK : Farey K.1 K.2)
include hℓ hK

theorem betweenWalls_iff (hX : Farey X.1 X.2) (hY : Farey Y.1 Y.2) (rX : SameRegion (T.arcs {ℓ}) K X)
    (rY : SameRegion (T.arcs {ℓ}) K Y) (ne : T.shade ℓ K X.1 ≠ T.shade ℓ K Y.1) :
    T.BetweenWalls ℓ X Y p ↔ Ccw (T.shade ℓ K X.1) (T.shade ℓ K p) (T.shade ℓ K Y.1) := by
  rw [BetweenWalls, behindWall_iff hℓ hK hX rX, behindWall_iff hℓ hK hY rY]
  refine ⟨fun h => ?_, fun h => ⟨h.ne₁₂.symm, h.ne₂₃, ccw_of_shade hℓ hK h⟩⟩
  exact (ccw_or_ccw (Ne.symm h.1) h.2.1 ne).resolve_right fun k => by by_picture [h.2.2, ccw_of_shade hℓ hK k]

theorem Reaches.view (h : T.Reaches ℓ t (T.shade ℓ K p) (T.shade ℓ K q)) :
    T.shade ℓ K (T.view ℓ K (T.tip t)).1 = T.shade ℓ K p ∨
      Ccw (T.shade ℓ K p) (T.shade ℓ K (T.view ℓ K (T.tip t)).1) (T.shade ℓ K q) := by
  obtain ⟨-, y, hy, between⟩ := h
  have covers := (T.isView hℓ hK _).covers hy
  generalize (T.view ℓ K _).1 = r at covers
  by_picture [between, covers, (T.shade ℓ K r).rev_ne,
    fun h => T.shade_eq_of_covers (p := r) (q := p) hℓ hK h not_ccw_self_right]

end Triangulation

/-- One can find the triangle that lies amid three walls, up to a contractible loop. -/
private theorem canFind_triangle : CanFind
    (fun ((T, ℓ, _) : Triangulation × Chord × Trail × Trail × Trail) => T.IsClosed ∧ Farey ℓ.1 ℓ.2)
    fun (T, ℓ, r, s, t) (E : Chord) => ∀ x y z, FareyTriangle x y z →
      T.Reaches ℓ r (T.shade ℓ (x, y) z) (T.shade ℓ (x, y) x) →
      T.Reaches ℓ s (T.shade ℓ (x, y) x) (T.shade ℓ (x, y) y) →
      T.Reaches ℓ t (T.shade ℓ (x, y) y) (T.shade ℓ (x, y) z) →
      Ccw (T.shade ℓ (x, y) x) (T.shade ℓ (x, y) y) (T.shade ℓ (x, y) z) → ∃ ν ∈ T.contractible, E = (ν x, ν y) := by
  let Colour (T : Triangulation) (ℓ X Y : Chord) (p : Cusp) := T.BehindWall ℓ Y p ∨ T.BetweenWalls ℓ X Y p
  have fast : PolyTime fun ((T, ℓ, X, Y, Z) : Triangulation × Chord × Chord × Chord × Chord) =>
      tricolour (Colour T ℓ X Y) (Colour T ℓ Y Z) (Colour T ℓ Z X) Y Z X := by
    simp only [Colour]
    polytime
  refine ⟨_, (fast.call (e := enc) (x := fun ((T, ℓ, r, s, t) : Triangulation × Chord × Trail × Trail × Trail) =>
    let K := T.medianRoom ℓ (T.doorAt ℓ (T.tip r)) (T.doorAt ℓ (T.tip s)) (T.doorAt ℓ (T.tip t))
    (T, ℓ, T.view ℓ K (T.tip r), T.view ℓ K (T.tip s), T.view ℓ K (T.tip t))) (by polytime)).polyTime, ?_⟩
  rintro ⟨T, ℓ, r, s, t⟩ ⟨closed, hℓ⟩ x y z triangle hr hs ht order
  obtain ⟨hK, amid⟩ :=
    T.isAmid_medianRoom hℓ (T.farey_doorAt hℓ (T.tip r)) (T.farey_doorAt hℓ (T.tip s)) (T.farey_doorAt hℓ (T.tip t))
  simp only [anchor_doorAt hℓ] at amid
  dsimp only
  generalize T.medianRoom ℓ _ _ _ = K at hK amid
  have hV : Farey (x, y).1 (x, y).2 := triangle.farey
  -- The three tips lie behind different walls of the room of the triangle, so that room is their median.
  obtain ⟨ν, hν, room⟩ := amid.exists_sameRoom (V := (x, y)) hℓ (fun w hw faces => by
    have one {v v' : Cusp} (ne : T.shade ℓ (x, y) (T.view ℓ (x, y) v).1 ≠ T.shade ℓ (x, y) (T.view ℓ (x, y) v').1) :
        w.Faces (T.site v (T.point ℓ)) ∨ w.Faces (T.site v' (T.point ℓ)) := by_contra fun h =>
      ne (shade_eq_of_covers hℓ hV (fun k =>
        not_faces_shade hℓ hV hw faces (not_or.1 h).1 ((T.isView hℓ hV v).covers (.inl rfl))
        (not_or.1 h).2 (.inr (by rwa [Circle.rev_rev]))) ((T.isView hℓ hV v').covers (.inl rfl)))
    exact ⟨one (by by_picture [order, hr.view hℓ hV, hs.view hℓ hV]),
      one (by by_picture [order, hr.view hℓ hV, ht.view hℓ hV]),
      one (by by_picture [order, hs.view hℓ hV, ht.view hℓ hV])⟩) hK hV
  simp only [← shade_of_contractible hℓ hV hν room] at hr hs ht order
  obtain ⟨⟨hX, rX, -⟩, ⟨hY, rY, -⟩, hZ, rZ, -⟩ :=
    T.isView hℓ hK (T.tip r), T.isView hℓ hK (T.tip s), T.isView hℓ hK (T.tip t)
  have views := And.intro (hr.view hℓ hK) (And.intro (hs.view hℓ hK) (ht.view hℓ hK))
  generalize T.view ℓ K (T.tip r) = X, T.view ℓ K (T.tip s) = Y, T.view ℓ K (T.tip t) = Z at *
  have apart : Ccw (T.shade ℓ K X.1) (T.shade ℓ K Y.1) (T.shade ℓ K Z.1) := by by_picture [order, views]
  -- Colour each cusp by the interval between these three walls in which its shade lies.
  have colour {X Y : Chord} (hX : Farey X.1 X.2) (hY : Farey Y.1 Y.2) (rX : SameRegion (T.arcs {ℓ}) K X)
      (rY : SameRegion (T.arcs {ℓ}) K Y) (ne : T.shade ℓ K X.1 ≠ T.shade ℓ K Y.1) : Colour T ℓ X Y = fun p =>
        T.shade ℓ K p = T.shade ℓ K Y.1 ∨ Ccw (T.shade ℓ K X.1) (T.shade ℓ K p) (T.shade ℓ K Y.1) :=
    funext fun p => propext (or_congr (behindWall_iff hℓ hK hY rY) (betweenWalls_iff hℓ hK hX hY rX rY ne))
  rw [colour hX hY rX rY apart.ne₁₂, colour hY hZ rY rZ apart.ne₂₃, colour hZ hX rZ rX apart.ne₁₃.symm]
  exact ⟨ν, hν, tricolour_eq (fun a b c ha hb hc => ccw_of_shade (T := T) hℓ hK (by by_picture [apart, ha, hb, hc]))
    (fun p => by by_picture [apart]) hY hZ hX (.inl rfl) (.inl rfl) (.inl rfl)
      (triangle.map (deck_le_modular (contractible_le_deck hν)))
    (by by_picture [order, views]) (by by_picture [order, views]) (by by_picture [order, views])⟩

/-- One can push the puncture to the beginning of an edge, given rays to both sides of it. -/
private theorem canFind_drags_edge : CanFind
    (fun ((T, ℓ, K, r, s) : Triangulation × Chord × Chord × Trail × Trail) =>
      T.IsClosed ∧ Farey ℓ.1 ℓ.2 ∧ Farey K.1 K.2 ∧
      T.Reaches ℓ r (T.shade ℓ K K.2) (T.shade ℓ K K.1) ∧ T.Reaches ℓ s (T.shade ℓ K K.1) (T.shade ℓ K K.2))
    fun (T, _, K, _) (P : Lift) => T.Drags P ⊤ K.1 := by
  classical
  refine .bind (Q := fun (T, ℓ, K, _) (c : Trail × Trail) =>
    T.ChangesAt (fun v => T.shade ℓ K (T.view ℓ K v).1 = T.shade ℓ K K.1 ∨
      Ccw (T.shade ℓ K K.1) (T.shade ℓ K (T.view ℓ K v).1) (T.shade ℓ K K.2)) c)
    ⟨fun (T, ℓ, K, r, s) => Trail.change (fun t => T.BehindWall ℓ K (T.view ℓ K (T.tip t)).1 ∨
      T.BetweenWalls ℓ K (K.2, apex K.1 K.2) (T.view ℓ K (T.tip t)).1) s r, by polytime, ?_⟩
    ⟨fun ((T, ℓ, K, _), t, t') =>
      let E := (T.outlook ℓ K (T.tip t, T.tip t')).1
      if T.BehindWall ℓ E K.1 then canFind_drags_tip.run (T, t) * T.wallPush ℓ E K
      else canFind_drags_tip.run (T, t') * T.wallPush ℓ (E.2, apex E.1 E.2) (K.2, apex K.1 K.2) * T.stepPush K.2 K.1,
      by polytime, ?_⟩
  · rintro ⟨T, ℓ, K, r, s⟩ ⟨closed, hℓ, hK, hr, hs⟩
    have ne : T.shade ℓ K K.1 ≠ T.shade ℓ K K.2 := hs.2.elim fun _ h => h.2.ne₁₃
    exact changesAt _ (fun _ _ => or_congr (behindWall_iff hℓ hK hK (.refl K))
      (betweenWalls_iff (Y := (K.2, apex K.1 K.2)) hℓ hK hK hK.triangle.rotate.farey (.refl K)
        (sameRegion_next hℓ hK.triangle) ne))
      hs.1 hr.1 (hs.view hℓ hK) (by by_picture [ne, hr.view hℓ hK])
  rintro ⟨⟨T, ℓ, K, _, _⟩, t, t'⟩ ⟨⟨closed, hℓ, hK, -, hs⟩, ht, ht', edge, before, after⟩
  have ne : T.shade ℓ K K.1 ≠ T.shade ℓ K K.2 := hs.2.elim fun _ h => h.2.ne₁₃
  dsimp only at edge before after
  obtain ⟨E, eq, hE, room, room', site, site'⟩ := T.exists_edge_in_room hℓ hK edge fun eq => after (eq ▸ before)
  have hF : Farey (E.2, apex E.1 E.2).1 (E.2, apex E.1 E.2).2 := hE.triangle.rotate.farey
  have reach {t : Trail} {p : Cusp} (ht : T.IsArc (⊤, t.1)) (eq : T.site p = T.site (T.tip t)) :
      T.Drags (canFind_drags_tip.run (T, t)) ⊤ p :=
    have h := canFind_drags_tip.spec (T, t) ⟨closed, ht⟩
    ⟨h.isLift, eq ▸ h.act_eq⟩
  rw [shade_view hℓ hK hE room site] at before
  rw [shade_view hℓ hK hF room' site'] at after
  dsimp only at after ⊢
  rw [eq]
  split
  next h => exact (reach ht site).trans (drags_wallPush hℓ hE hK room.symm h)
  next h =>
    rw [behindWall_iff hℓ hK hE room] at h
    refine ((reach ht' site').trans (drags_wallPush (Y := (K.2, apex K.1 K.2)) hℓ hF hK.triangle.rotate.farey
      (room'.symm.trans (sameRegion_next hℓ hK.triangle)) ((behindWall_iff hℓ hK hF room').2 ?_))).trans
      (drags_stepPush (.inr hK.symm))
    dsimp only
    by_picture [ne, h, before, after, T.not_linked_shade hℓ hK hE hK]

/-- One can list the tiles, up to the fundamental group. -/
theorem canFind_tiles : CanFind (fun ((T, ℓ) : Triangulation × Chord) => T.IsClosed ∧ Farey ℓ.1 ℓ.2)
    fun (T, ℓ) (L : List (Chord × Chord × Chord)) => ∀ p a b c, T.TileAt ℓ p a b c → ∃ t ∈ L, ∃ q ∈ T.pi,
      (T.IsArc t.1 ∧ T.IsArc t.2.1 ∧ T.IsArc t.2.2) ∧ T.point t.1 = q a ∧ T.point t.2.1 = q b ∧
      T.point t.2.2 = q c := by
  let ends (T : Triangulation) (ℓ : Chord) (p q : Cusp) := [(T.stepPush p q).1 • ℓ, (T.stepPush p q).1 • ℓ.swap]
  refine ⟨fun (T, ℓ) => T.edges.flatMap fun E => (ends T ℓ E.1 E.1).flatMap fun a => (ends T ℓ E.1 E.2).flatMap fun b =>
    (ends T ℓ E.1 (apex E.1 E.2)).map fun c => (a, b, c), by simp only [ends]; polytime, ?_⟩
  rintro ⟨T, ℓ⟩ ⟨closed, hℓ⟩ p a b c tile
  have arc := T.isArc_of_farey hℓ
  obtain ⟨x, y, z, t, -, rfl, rfl, rfl⟩ := tile.exists_shades hℓ
  obtain ⟨δ, hδ, h₁, h₂⟩ := (T.over_under t.farey).exists_deck (T.over_edge _)
  have m := deck_le_modular hδ
  have corner {v w : Cusp} (edge : Farey v w) (room : SameRegion (T.arcs {ℓ}) (x, y) (v, w))
      (near : x = v ∨ Farey x v) :
      ∃ a ∈ ends T ℓ (δ x) (δ v), T.IsArc a ∧ T.point a = (T.site x)⁻¹ (T.shade ℓ (x, y) v) := by
    obtain ⟨lift, eq⟩ := T.drags_stepPush (near.imp (congrArg δ) (·.map m))
    obtain h | h : T.EndAt ℓ v (T.shade ℓ (x, y) v) := endAt_shade (E := (v, w)) hℓ edge room rfl
    · exact ⟨_, .head _, arc.map lift, by rw [← act_point lift arc, eq, h]; simp [site_apply hδ]⟩
    · refine ⟨_, .tail _ (.head _), arc.swap.map lift, ?_⟩
      rw [← act_point lift arc.swap, eq, h, arc.point_swap, Circle.rev_apply (pi_le_mod (site_mem_pi v))]
      simp [site_apply hδ]
  obtain ⟨a, ma, ha, ea⟩ := corner t.farey (.refl _) (.inl rfl)
  obtain ⟨b, mb, hb, eb⟩ := corner t.rotate.farey (sameRegion_next hℓ t) (.inr t.farey)
  obtain ⟨c, mc, hc, ec⟩ :=
    corner t.rotate.rotate.farey (sameRegion_next hℓ t.rotate.rotate).symm (.inr t.rotate.rotate.farey.symm)
  refine ⟨(a, b, c),
    List.mem_flatMap.2 ⟨(δ x, δ y), List.mem_map.2 ⟨_, List.mem_range.2 (Fin.is_lt _), (Prod.ext h₁ h₂).symm⟩, ?_⟩,
    _, inv_mem (site_mem_pi x), ⟨ha, hb, hc⟩, ea, eb, ec⟩
  exact List.mem_flatMap.2 ⟨a, ma, List.mem_flatMap.2 ⟨b, mb, List.mem_map.2 ⟨c, by rwa [(t.map m).apex_eq], rfl⟩⟩⟩

/-- One can push the puncture to the first corner of the median tile of three points. -/
theorem canFind_place : CanFind
    (fun ((T, ℓ, x, y, z) : Triangulation × Chord × Chord × Chord × Chord) => T.IsClosed ∧ Farey ℓ.1 ℓ.2 ∧
      (∀ w ∈ [x, y, z], T.IsArc w ∧ T.point w ∉ (T.point ℓ).walls) ∧ Ccw (T.point x) (T.point y) (T.point z))
    fun (T, ℓ, x, y, z) (P : Lift) => ∀ p a b c, T.TileAt ℓ p a b c → Ccw (T.point x) a (T.point y) →
      Ccw (T.point y) b (T.point z) → Ccw (T.point z) c (T.point x) → IsLift T T P.1 ∧ T.act P.1 = p := by
  refine ⟨fun (T, ℓ, x, y, z) =>
    let r := canFind_before.run (T, ℓ, z, x, y)
    let s := canFind_before.run (T, ℓ, x, y, z)
    canFind_drags_edge.run (T, ℓ, canFind_triangle.run (T, ℓ, r, s, canFind_before.run (T, ℓ, y, z, x)), r, s),
      by polytime, ?_⟩
  rintro ⟨T, ℓ, x, y, z⟩ ⟨closed, hℓ, arcs, order⟩ p a b c tile ha hb hc
  obtain ⟨hx, hy, hz⟩ := arcs x (by simp), arcs y (by simp), arcs z (by simp)
  obtain ⟨u, v, w, t, rfl, rfl, rfl, rfl⟩ := tile.exists_shades hℓ
  have reaches {x y z : Chord} {p q : Cusp} {a : T.Circle} (hx : T.IsArc x ∧ T.point x ∉ (T.point ℓ).walls)
      (hy : T.IsArc y) (hz : T.IsArc z) (order : Ccw (T.point z) (T.point x) (T.point y)) (edge : Farey p q)
      (ha : Ccw (T.point x) a (T.point y))
      (hb : Ccw (T.point y) (T.shade ℓ (u, v) p) (T.point z)) (hc : Ccw (T.point z) (T.shade ℓ (u, v) q) (T.point x)) :
      T.Reaches ℓ (canFind_before.run (T, ℓ, z, x, y)) (T.shade ℓ (u, v) q) a := by
    obtain ⟨arc, e, he, between⟩ := canFind_before.spec (T, ℓ, z, x, y) ⟨closed, hℓ, hz, hx.1, hy, hx.2, order⟩
    exact ⟨arc, e, he, by by_picture [order, ha, hc, between (u, v) p q t.farey edge hb hc]⟩
  have hr := reaches hx hy.1 hz.1 order.rotate.rotate t.rotate.farey ha hb hc
  have hs := reaches hy hz.1 hx.1 order t.rotate.rotate.farey hb hc ha
  obtain ⟨ν, hν, eq⟩ := canFind_triangle.spec (T, ℓ, _, _, _) ⟨closed, hℓ⟩ u v w t hr hs
    (reaches hz hx.1 hy.1 order.rotate t.farey hc ha hb) tile.1
  have moved := T.shade_of_contractible (K := (u, v)) (V := (ν u, ν v)) hℓ t.farey hν (.refl _)
  dsimp only
  rw [eq]
  obtain ⟨lift, eq⟩ := canFind_drags_edge.spec
    (T, ℓ, (ν u, ν v), canFind_before.run (T, ℓ, z, x, y), canFind_before.run (T, ℓ, x, y, z))
    ⟨closed, hℓ, t.farey.map (deck_le_modular (contractible_le_deck hν)), by
      simp only [moved]
      exact ⟨⟨hr.1, hr.2.imp fun e h => ⟨h.1, by by_picture [tile.1, h.2]⟩⟩, hs⟩⟩
  exact ⟨lift, by rw [eq, site_top, inv_one, one_mul, site_apply_of_contractible hν, site]⟩

end MappingClasses
