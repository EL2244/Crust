import MappingClasses.Closed.Words.Shades
import MappingClasses.Closed.Words.Straighten
import MappingClasses.Closed.Words.Rays

/-!
# Looking out from a room

The first door of a normal path tells behind which wall of a room a given place of the closed surface lies. With this
test, bisection finds the room in which the paths to three places part.

Knowing a room does not yet give a push into it. But where a ray passes from behind one wall of the room to behind
another, it has an edge in the room (`exists_edge_in_room`). We can push the puncture to that edge, and from there along
a wall.
-/

noncomputable section

namespace MappingClasses

open Complexity Equiv

namespace Triangulation

variable (T : Triangulation) (ℓ : Chord)

/-- Where the normal form of the path from `K` to `Z` leaves its first room. -/
def outlook (K Z : Chord) : Stop := T.exit ℓ K (canFind_straighten.run (T, ℓ, K, Z))

/-- A door at the cusp `v`. -/
def doorAt (v : Cusp) : Chord := (T.carryCusp ℓ.1 v).1 • ℓ

/-- An edge of the room of `K`. It begins on the wall on or behind which the cusp `v` lies on the closed surface. -/
def view (K : Chord) (v : Cusp) : Chord := (T.outlook ℓ K (T.doorAt ℓ v)).1

/-- A door in the wall on which the edge `Y` begins. It is the one through which we leave the room when we turn about
that cusp. -/
def doorBeside (Y : Chord) : Chord := (T.exit ℓ Y (T.loop Y.1 • Y)).1

/-- The cusp `p` lies on or behind the wall on which the edge `Y` begins. -/
def BehindWall (Y : Chord) (p : Cusp) : Prop := Ccw (T.along (T.doorBeside ℓ Y) p) p ((T.along (T.doorBeside ℓ Y))⁻¹ p)

/-- One wall of the room of `K` has both `Y` and `Z` behind it. -/
def OneWay (Y Z K : Chord) : Prop := T.Pinch (T.outlook ℓ K Y) (T.outlook ℓ K Z)

open Classical in
/-- The room of the closed surface in which the paths between three triangles part. -/
def medianRoom (X Y Z : Chord) : Chord :=
  if T.OneWay ℓ Y Z X then (lostAt (T.OneWay ℓ Y Z) X (canFind_straighten.run (T, ℓ, X, Y))).swap else X

/-- No wall separates the room of `K` from two of the three points. -/
def IsAmid (K : Chord) (x y z : T.Circle) : Prop := ∀ w ∈ (T.point ℓ).walls, w.Faces (T.anchor ℓ K) →
  (w.Faces x ∨ w.Faces y) ∧ (w.Faces x ∨ w.Faces z) ∧ (w.Faces y ∨ w.Faces z)

/-- The push along a wall, between the cusps of two edges of a room that begin on it. -/
def wallPush (X Y : Chord) : Lift :=
  canFind_pushPow.run (T, T.doorBeside ℓ X,
    ⟨T.foot (T.doorBeside ℓ X) (X, false) - T.foot (T.doorBeside ℓ X) (Y, false)⟩)

@[polytime] theorem polyTime_view :
    PolyTime fun p : Triangulation × Chord × Chord × Cusp => p.1.view p.2.1 p.2.2.1 p.2.2.2 := by
  polytime

@[polytime] theorem polyDecidable_behindWall :
    PolyDecidable {p : Triangulation × Chord × Chord × Cusp | p.1.BehindWall p.2.1 p.2.2.1 p.2.2.2} := by
  polytime

@[polytime] theorem polyTime_medianRoom : PolyTime fun p : Triangulation × Chord × Chord × Chord × Chord =>
    p.1.medianRoom p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
  have : PolyDecidable
      {p : Triangulation × Chord × Chord × Chord × Chord | p.1.OneWay p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2} := by
    polytime
  polytime

@[polytime] theorem polyTime_wallPush :
    PolyTime fun p : Triangulation × Chord × Chord × Chord => p.1.wallPush p.2.1 p.2.2.1 p.2.2.2 := by
  polytime

variable {T ℓ} [T.IsClosed] {E K V X Y Z : Chord} {p q v v' : Cusp} {s x y z : T.Circle} {ν : Perm Cusp}

theorem doorAt_fst (v : Cusp) : (T.doorAt ℓ v).1 = v := carryCusp_apply_of_isClosed ..

theorem site_apply_of_contractible (hν : ν ∈ T.contractible) (p : Cusp) : T.site (ν p) = T.site p := by
  rw [site_apply (contractible_le_deck hν), push_of_mem_contractible hν, one_mul]

theorem EndAt.covers (h : T.EndAt ℓ v x) (h' : T.EndAt ℓ v y) (hs : s ∈ (T.point ℓ).walls) (covers : s.Covers x) :
    s.Covers y := by
  simpa only [Circle.Covers, Circle.side, Set.mem_ofPred_eq, Circle.rev_rev] using
    mt (h'.mem_side h (Circle.rev_mem_walls hs)) (by simpa [Circle.side, Circle.Covers] using covers)

variable (hℓ : Farey ℓ.1 ℓ.2)
include hℓ

omit [T.IsClosed] in
theorem farey_doorAt (v : Cusp) : Farey (T.doorAt ℓ v).1 (T.doorAt ℓ v).2 :=
  hℓ.map (deck_le_modular (T.carryCusp_mem ..))

theorem anchor_doorAt (v : Cusp) : T.anchor ℓ (T.doorAt ℓ v) = T.site v (T.point ℓ) := by
  rw [(isArc_of_farey hℓ).anchor_door (D := T.doorAt ℓ v) (smul_mem_doors (self_mem_arcs ℓ) (T.carryCusp_mem ..)), wall,
    doorAt_fst, doorAt, point_deck_smul (T.carryCusp_mem ..), site]

theorem endAt_shade (hE : Farey E.1 E.2) (room : SameRegion (T.arcs {ℓ}) K E) (eq : T.site E.1 = T.site v) :
    T.EndAt ℓ v (T.shade ℓ K E.1) := by
  rw [shade_fst hℓ hE room, EndAt, ← eq]
  exact ((isArc_of_farey hℓ).endAt_anchor hE.ne).rev

theorem doorBeside_spec (hY : Farey Y.1 Y.2) : T.doorBeside ℓ Y ∈ T.arcs {ℓ} ∧
    SameRegion (T.arcs {ℓ}) Y (T.doorBeside ℓ Y) ∧ Y.1 ∈ leftOf (T.along (T.doorBeside ℓ Y)) := by
  have turned := hY.map (deck_le_modular (T.loop_mem Y.1))
  obtain ⟨stop, room, eq | ⟨door, right⟩⟩ := exit_spec (T := T) (Z := T.loop Y.1 • Y) hℓ hY turned
  · exact absurd ((isArc_of_farey hℓ).eq_one_of_sameRoom (T.loop_mem_contractible Y.1) hY.ne (by rwa [eq] at room))
      (T.loop_ne_one _)
  refine ⟨stop.door door, room, ?_⟩
  unfold doorBeside
  generalize T.exit ℓ Y _ = D at *
  simp only [smul_chord, loop_apply_self, OnLeft] at right turned
  obtain eq | eq : Y.1 = D.1.1 ∨ Y.1 = D.1.2 := by by_picture [(room _ (stop.door door)).2 (onLeft_self _), right]
  · exact eq ▸ stop.isArc.mem_leftOf_along
  · rw [eq, ← stop.isArc.isCurve_along.isHyperbolic.apply_mem_leftOf, stop.isArc.along_apply]
    exact stop.isArc.mem_leftOf_along

theorem behindWall_iff (hK : Farey K.1 K.2) (hY : Farey Y.1 Y.2) (room : SameRegion (T.arcs {ℓ}) K Y) :
    T.BehindWall ℓ Y p ↔ T.shade ℓ K p = T.shade ℓ K Y.1 := by
  obtain ⟨hD, same, mem⟩ := T.doorBeside_spec hℓ hY
  rw [shade_eq hℓ hD (room.trans same) mem]
  refine ⟨shade_eq hℓ hD (room.trans same), fun eq => ?_⟩
  obtain ⟨E, hE, room', behind, eq'⟩ := T.exists_shade hℓ hK p
  have : T.along E = T.along (T.doorBeside ℓ Y) := by_contra fun ne =>
    ((isArc_of_farey hℓ).adjacent_of_along_ne hE hD (room'.symm.trans (room.trans same)) ne).2.1.1.ne₁₃
      (Circle.rev_inj.1 (eq'.symm.trans eq))
  rwa [this] at behind

theorem drags_wallPush (hX : Farey X.1 X.2) (hY : Farey Y.1 Y.2) (room : SameRegion (T.arcs {ℓ}) X Y)
    (wall : T.BehindWall ℓ X Y.1) : T.Drags (T.wallPush ℓ X Y) X.1 Y.1 := by
  have arc := T.isArc_of_farey hℓ
  obtain ⟨hD, same, mem⟩ := T.doorBeside_spec hℓ hX
  unfold wallPush BehindWall at *
  generalize T.doorBeside ℓ X = D at *
  have door := arc.of_mem_arcs hD
  have site {Y : Chord} (hY : Farey Y.1 Y.2) (room : SameRegion (T.arcs {ℓ}) X Y) (mem : Y.1 ∈ leftOf (T.along D)) :
      T.site Y.1 = T.site D.1 * ((T.point D).push ^ T.foot D (Y, false))⁻¹ := by
    obtain ⟨k, eq⟩ := arc.exists_eq_along_zpow_apply hD hY.ne (room.symm.trans same) mem
    rw [foot_of_eq (farey_of_mem_doors hℓ hD) eq, eq, site_apply (door.along_zpow_mem k),
      push_zpow door.isCurve_along.mem, door.push_along, show T.wall D = T.site D.1 _ from rfl,
      Circle.push_apply (pi_le_mod (site_mem_pi _)), inv_zpow, conj_zpow]
    simp [mul_assoc]
  obtain ⟨lift, eq⟩ := canFind_pushPow.spec (T, D, ⟨T.foot D (X, false) - T.foot D (Y, false)⟩) ⟨inferInstance, door⟩
  exact ⟨lift, by simp [eq, site hX (.refl X) mem, site hY room wall, zpow_sub, mul_assoc]⟩

/-- On the closed surface, `Z` lies in the room of `K`, or behind the wall of the first door of the normal path. -/
theorem outlook_spec (hK : Farey K.1 K.2) (hZ : Farey Z.1 Z.2) : ∃ D, Farey D.1 D.2 ∧ SameRegion (T.arcs {ℓ}) K D ∧
    (T.outlook ℓ K Z = (D, false) ∧ (∃ ν ∈ T.contractible, ν • Z = D) ∨
      T.outlook ℓ K Z = (D, true) ∧ D ∈ T.arcs {ℓ} ∧ ¬ (T.wall D).Faces (T.anchor ℓ Z)) := by
  obtain ⟨normal, ν, hν, eq⟩ := canFind_straighten.spec (T, ℓ, K, Z) ⟨inferInstance, hℓ, hK, hZ⟩
  obtain ⟨stop, room, same | ⟨door, right⟩⟩ := exit_spec (T := T) hℓ hK normal.farey
  · exact ⟨_, normal.farey, by rwa [same] at room, .inl ⟨same, ν, hν, eq⟩⟩
  refine ⟨_, stop.farey, room, .inr ⟨Prod.ext rfl door, stop.door door, ?_⟩⟩
  rw [← (isArc_of_farey hℓ).anchor_smul_of_contractible hZ.ne hν, eq]
  exact (normal.separates hℓ (stop.door door) ((room _ (stop.door door)).2 (onLeft_self _)) right).2

/-- The edge `E` of the room of `K` begins on a wall that covers the wall through `v`. -/
structure IsView (T : Triangulation) (ℓ K : Chord) (v : Cusp) (E : Chord) : Prop where
  farey : Farey E.1 E.2
  room : SameRegion (T.arcs {ℓ}) K E
  covers : ∀ {y}, T.EndAt ℓ v y → (T.shade ℓ K E.1).Covers y

variable (T) in
theorem isView (hK : Farey K.1 K.2) (v : Cusp) : T.IsView ℓ K v (T.view ℓ K v) := by
  have arc := T.isArc_of_farey hℓ
  have edge := T.farey_doorAt hℓ v
  have anchor := arc.endAt_anchor edge.ne
  rw [doorAt_fst] at anchor
  obtain ⟨D, hD, room, ⟨eq, ν, hν, rfl⟩ | ⟨eq, door, behind⟩⟩ := T.outlook_spec hℓ hK edge <;> rw [view, eq] <;>
    refine ⟨hD, room, fun h => anchor.covers h (shade_mem_walls hℓ hK _) ?_⟩ <;>
    rw [Circle.Covers, shade_fst hℓ hD room, Circle.rev_rev]
  · simp [arc.anchor_smul_of_contractible edge.ne hν]
  · exact arc.anchor_door door ▸ fun h => behind (.inr h)

theorem shade_view (hK : Farey K.1 K.2) (hE : Farey E.1 E.2) (room : SameRegion (T.arcs {ℓ}) K E)
    (eq : T.site E.1 = T.site v) : T.shade ℓ K (T.view ℓ K v).1 = T.shade ℓ K E.1 :=
  shade_eq_of_covers hℓ hK ((T.isView hℓ hK v).covers (endAt_shade hℓ hE room eq)) not_ccw_self_right

/-- On the closed surface, an edge lies behind one wall of a room, or in the room. -/
theorem exists_edge_in_room (hK : Farey K.1 K.2) (edge : Farey v v')
    (ne : T.shade ℓ K (T.view ℓ K v).1 ≠ T.shade ℓ K (T.view ℓ K v').1) :
    ∃ E, (T.outlook ℓ K (v, v')).1 = E ∧ Farey E.1 E.2 ∧ SameRegion (T.arcs {ℓ}) K E ∧
      SameRegion (T.arcs {ℓ}) K (E.2, apex E.1 E.2) ∧ T.site E.1 = T.site v ∧ T.site E.2 = T.site v' := by
  have arc := T.isArc_of_farey hℓ
  obtain ⟨D, hD, room, ⟨eq, ν, hν, rfl⟩ | ⟨-, door, behind⟩⟩ := T.outlook_spec (Z := (v, v')) hℓ hK edge
  · exact ⟨_, congrArg Prod.fst eq, hD, room, room.trans (sameRegion_next hℓ hD.triangle),
      site_apply_of_contractible hν v, site_apply_of_contractible hν v'⟩
  have one {Y : Chord} (hY : Y.1 ≠ Y.2) (same : SameRegion (T.arcs {ℓ}) (v, v') Y) :
      T.shade ℓ K (T.view ℓ K Y.1).1 = T.shade ℓ K D.1 := by
    refine shade_eq_of_covers hℓ hK ((T.isView hℓ hK _).covers (arc.endAt_anchor hY)) ?_
    rw [Circle.Covers, shade_fst hℓ hD room, Circle.rev_rev, arc.anchor_door door]
    exact fun h => behind (arc.faces_anchor (arc.wall_mem_walls_point door) hY edge.ne same.symm (.inr h))
  exact absurd ((one (Y := (v, v')) edge.ne (.refl _)).trans
    (one (Y := (v', _)) edge.triangle.ccw.ne₂₃ (sameRegion_next hℓ edge.triangle)).symm) ne

/-! ## The median room -/

/-- If any wall separates a room from two places, then one of the room's own walls does. -/
theorem oneWay_iff (hK : Farey K.1 K.2) (hY : Farey Y.1 Y.2) (hZ : Farey Z.1 Z.2) : T.OneWay ℓ Y Z K ↔
    ∃ w ∈ (T.point ℓ).walls, w.Faces (T.anchor ℓ K) ∧ ¬ w.Faces (T.anchor ℓ Y) ∧ ¬ w.Faces (T.anchor ℓ Z) := by
  have arc := T.isArc_of_farey hℓ
  have inside {Y : Chord} {ν : Perm Cusp} {w : T.Circle} (hY : Farey Y.1 Y.2) (hν : ν ∈ T.contractible)
      (room : SameRegion (T.arcs {ℓ}) K (ν • Y)) (hw : w ∈ (T.point ℓ).walls) (faces : w.Faces (T.anchor ℓ K)) :
      w.Faces (T.anchor ℓ Y) :=
    arc.anchor_smul_of_contractible hY.ne hν ▸ arc.faces_anchor hw hK.ne (ν.injective.ne hY.ne) room faces
  obtain ⟨D, edge, room, ⟨eq, ν, hν, rfl⟩ | ⟨eq, hD, behind⟩⟩ := T.outlook_spec hℓ hK hY
  · exact iff_of_false (by simp [OneWay, Pinch, eq]) fun ⟨w, hw, faces, h, _⟩ => h (inside hY hν room hw faces)
  obtain ⟨E, -, room', ⟨eq', ν, hν, rfl⟩ | ⟨eq', hE, behind'⟩⟩ := T.outlook_spec hℓ hK hZ
  · exact iff_of_false (by simp [OneWay, Pinch, eq']) fun ⟨w, hw, faces, _, h⟩ => h (inside hZ hν room' hw faces)
  simp only [OneWay, Pinch, eq, eq', true_and]
  refine ⟨fun same => ?_, fun ⟨w, hw, faces, h, h'⟩ => by_contra fun ne => ?_⟩
  · have mem := arc.wall_mem_walls_point hD
    exact ⟨_, mem, arc.faces_anchor mem edge.ne hK.ne room.symm (.inl (arc.anchor_door hD)), behind,
      arc.wall_eq_of_along_eq hD hE same ▸ behind'⟩
  · have both := not_faces_shade (p := D.1) (t' := T.anchor ℓ Z) hℓ hK hw faces h
    rw [Circle.Covers, shade_fst hℓ edge room, Circle.rev_rev, arc.anchor_door hD] at both
    by_picture [(arc.adjacent_of_along_ne hD hE (room.symm.trans room') ne).2.1,
      both (fun h => behind (.inr h)) h', behind']

/-- No wall separates the median room from two of the three triangles. -/
theorem isAmid_medianRoom (hX : Farey X.1 X.2) (hY : Farey Y.1 Y.2) (hZ : Farey Z.1 Z.2) :
    Farey (T.medianRoom ℓ X Y Z).1 (T.medianRoom ℓ X Y Z).2 ∧
      T.IsAmid ℓ (T.medianRoom ℓ X Y Z) (T.anchor ℓ X) (T.anchor ℓ Y) (T.anchor ℓ Z) := by
  have arc := T.isArc_of_farey hℓ
  have apart {K : Chord} (hK : Farey K.1 K.2) (h : ¬ T.OneWay ℓ Y Z K) (w : T.Circle) (hw : w ∈ (T.point ℓ).walls)
      (faces : w.Faces (T.anchor ℓ K)) : w.Faces (T.anchor ℓ Y) ∨ w.Faces (T.anchor ℓ Z) :=
    by_contra fun no => h ((oneWay_iff hℓ hK hY hZ).2 ⟨w, hw, faces, not_or.1 no⟩)
  have keeps {K V : Chord} (hK : Farey K.1 K.2) (hV : Farey V.1 V.2) (room : SameRegion (T.arcs {ℓ}) K V)
      (h : T.OneWay ℓ Y Z K) : T.OneWay ℓ Y Z V :=
    let ⟨w, hw, faces, h⟩ := (oneWay_iff hℓ hK hY hZ).1 h
    (oneWay_iff hℓ hV hY hZ).2 ⟨w, hw, arc.faces_anchor hw hK.ne hV.ne room faces, h⟩
  unfold medianRoom
  split_ifs with h
  swap
  · exact ⟨hX, fun w hw faces => ⟨.inl faces, .inl faces, apart hX h w hw faces⟩⟩
  obtain ⟨normal, ν, hν, eq⟩ := canFind_straighten.spec (T, ℓ, X, Y) ⟨inferInstance, hℓ, hX, hY⟩
  rw [← eq] at normal ⊢
  have anchor := arc.anchor_smul_of_contractible hY.ne hν
  obtain ⟨hE, left, right, before, after⟩ := OfTriangles.isLostAt (g := T.OneWay ℓ Y Z)
    (fun x y z t => keeps (K := (x, y)) (V := (y, z)) t.farey t.rotate.farey (sameRegion_next hℓ t))
    hX normal.farey h fun h =>
      let ⟨_, _, faces, behind, _⟩ := (oneWay_iff hℓ normal.farey hY hZ).1 h
      behind (anchor ▸ faces)
  generalize lostAt _ X _ = E at *
  have door : E ∈ T.arcs {ℓ} :=
    by_contra fun no => after (keeps (V := E.swap) hE hE.symm (sameRegion_of_notMem hℓ hE no) before)
  have near := (normal.separates hℓ door left right).1
  have beyond := (arc.anchor_door (swap_mem_arcs door)).trans (isArc_of_farey hE).wall_swap
  have unlinked {w : T.Circle} (hw : w ∈ (T.point ℓ).walls) :=
    Circle.not_transverse_of_mem_walls ((Circle.walls_eq hw).symm ▸ arc.wall_mem_walls_point door)
  -- The wall that had `Y` and `Z` behind it is the one that we have just crossed.
  obtain ⟨u, hu, faces, farY, farZ⟩ := (oneWay_iff hℓ hE hY hZ).1 before
  have crossed := mt (apart (K := E.swap) hE.symm after u hu) (not_or.2 ⟨farY, farZ⟩)
  rw [beyond] at crossed
  rw [arc.anchor_door door] at faces
  obtain rfl : T.wall E = u := by by_picture [faces, crossed, unlinked hu, Circle.rev_inj (x := T.wall E) (y := u)]
  refine ⟨hE.symm, fun w hw faces => ?_⟩
  have one {t : T.Circle} (far : ¬ (T.wall E).Faces t) : w.Faces (T.anchor ℓ X) ∨ w.Faces t := by
    rw [beyond] at faces
    by_picture [(T.wall E).rev_ne, w.rev_ne, faces, unlinked hw, Circle.rev_eq_iff (x := T.wall E) (y := w), near, far]
  exact ⟨one farY, one farZ, apart (K := E.swap) hE.symm after w hw faces⟩

/-- The closed surface has only one such room. -/
theorem IsAmid.exists_sameRoom (h : T.IsAmid ℓ K x y z) (h' : T.IsAmid ℓ V x y z) (hK : Farey K.1 K.2)
    (hV : Farey V.1 V.2) : ∃ ν ∈ T.contractible, SameRegion (T.arcs {ℓ}) K (ν • V) := by
  have arc := T.isArc_of_farey hℓ
  obtain ⟨D, edge, room, ⟨-, ν, hν, rfl⟩ | ⟨-, hD, behind⟩⟩ := T.outlook_spec hℓ hK hV
  · exact ⟨ν, hν, room⟩
  have mem := arc.wall_mem_walls_point hD
  have near := h _ mem (arc.faces_anchor mem edge.ne hK.ne room.symm (.inl (arc.anchor_door hD)))
  have far := h' _ (Circle.rev_mem_walls mem) (Circle.faces_rev.2 behind)
  simp only [Circle.faces_rev] at far
  exact absurd near (by clear * - far; tauto)

end Triangulation

end MappingClasses
