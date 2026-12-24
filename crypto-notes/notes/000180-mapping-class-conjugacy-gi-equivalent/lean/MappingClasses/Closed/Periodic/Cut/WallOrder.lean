import MappingClasses.Closed.Pieces.Existence
import MappingClasses.Closed.Pieces.Restrict

/-!
# The walls of a piece lie in the order of its cusps

When the closed surface is cut along a curve system, each cusp of a piece corresponds to a wall that bounds a region of
the universal cover. We show that this correspondence preserves the cyclic order. `Closed/Pushing` proves it for the
walls of the curve on which the puncture lies, and we may put the puncture on any boundary curve of the piece. Every
other wall is a limit of these, on both circles, under the powers of its own loop.
-/

noncomputable section

namespace MappingClasses

open Equiv Triangulation

namespace ClosedCut

variable {T : Triangulation} [T.IsClosed] {W : Set T.Circle} {I E : Type} {piece : I → Triangulation} {pieceOf : E → I}
  {cusp : E → Cusp} {opp : E → E} (C : ClosedCut T W piece pieceOf cusp opp) {i : I} {p q r s : Cusp}

/-- The order is preserved for three walls of the curve on which the puncture lies. -/
private theorem ccw_wall_of_sameCurve (here : (T.point C.arc).SameCurve (C.wall i s)) {α β γ : Perm Cusp}
    (hα : α ∈ (piece i).deck) (hβ : β ∈ (piece i).deck) (hγ : γ ∈ (piece i).deck) (ccw : Ccw (α s) (β s) (γ s)) :
    Ccw (C.wall i (α s)) (C.wall i (β s)) (C.wall i (γ s)) := by
  have h := C.isPiece i
  have sub := C.system.pushOffs_subset C.isArc C.point_mem
  have beside : T.beside C.arc ∈ T.pushOffs C.arc := beside_dir_mem_pushOffs true
  have system := C.isArc.isCurveSystem_pushOffs
  have same := C.isArc.sameCurve_of_outer (sub beside) (C.rim_mem i s) (C.isArc.not_isPantsRim_beside true)
    (C.outer i s) (C.isArc.sameCurve_axis_beside.symm.trans here)
  have region (r) : regionRight (T.pushOffs C.arc) (C.rim i r) =
      regionOf (T.curvesOver W C.arc) (C.collapse i) ∩ T.pushOffs C.arc := by
    rw [(h.regionOf_eq_regionRight_iff (C.rim_mem i r)).2 ⟨r, Set.ext fun _ => C.collapse_eq_iff⟩]
    exact Set.ext fun β => ⟨fun k => ⟨⟨sub k.1, k.2⟩, k.1⟩, fun k => ⟨k.2, k.1.2⟩⟩
  have wall {g} (hg : g ∈ (piece i).deck) : C.rim i (g s) ∈ walls (regionRight (T.pushOffs C.arc) (C.rim i s)) :=
    (system.mem_walls_iff (system.isRegion_regionRight (system.mem_of_sameCurve beside same))).2
      ⟨system.mem_of_sameCurve beside (same.trans (h.sameCurve_rim hg s)), by rw [region, region]⟩
  obtain ⟨δ, hδ, eq⟩ := same
  rw [← eq, ← C.isArc.beside_smul (.of_mem hδ),
    ← C.isArc.pushOffs_eq (b := δ • C.arc) ⟨_, rfl, .inl ⟨δ, hδ, rfl, rfl⟩⟩] at wall
  choose behind lies using h.surjective
  have ne {p q} (ne : p ≠ q) : C.rim i p ≠ C.rim i q := fun eq => ne (C.wall_injective i (congrArg T.axis eq))
  exact (C.isArc.map (.of_mem hδ)).ccw_axis (wall hα) (wall hβ) (wall hγ) (ne ccw.ne₁₂) (ne ccw.ne₂₃) (ne ccw.ne₁₃.symm)
    (C.collapse_eq_iff.1 (lies _)) (C.collapse_eq_iff.1 (lies _)) (C.collapse_eq_iff.1 (lies _))
    (h.ccw (by simpa only [lies] using ccw))

/-- The order passes from one orbit of cusps to all cusps. -/
private theorem ccw_wall_of_orbit
    (orbit : ∀ g ∈ (piece i).deck, Ccw (g s) q r → Ccw (C.wall i (g s)) (C.wall i q) (C.wall i r)) (ccw : Ccw p q r) :
    Ccw (C.wall i p) (C.wall i q) (C.wall i r) := by
  obtain rfl | ne := eq_or_ne p s
  · exact orbit 1 (one_mem _) ccw
  have inj := C.wall_injective i
  refine (ccw_or_ccw (inj.ne ccw.ne₁₂) (inj.ne ccw.ne₂₃) (inj.ne ccw.ne₁₃)).resolve_right fun wrong => ?_
  have near := Circle.eventually_ccw_pow_push wrong (C.facing (i := i) ne).1.ne₁₂.symm
  obtain ⟨l, -, late⟩ := (piece i).exists_floor_loop ne.symm ccw.ne₁₃.symm
  obtain ⟨n, near, later⟩ := (near.and (tendsto_natCast_atTop_atTop.eventually_gt_atTop (l + 1))).exists
  rw [← (piece i).ccw_zpow_loop_iff ne.symm, zpow_natCast] at later
  have moves (k : ℕ) : C.wall i (((piece i).loop p ^ k) s) = ((C.wall i p).push ^ k) (C.wall i s) := by
    induction k with
    | zero => rfl
    | succ k ih => simp only [pow_succ', Perm.mul_apply, ← C.chart_wall (loop_mem ..), C.chart_loop, ih]
  have right := orbit _ (pow_mem ((piece i).loop_mem p) n) (by by_picture [ccw, late, later])
  rw [moves] at right
  by_picture [right, near]

/-- The walls of a piece lie in the order of its cusps. -/
theorem preservesOrder_wall (i : I) : PreservesOrder (C.wall i) := by
  obtain ⟨_, _, _, pieceOf', cusp', _, C', here⟩ := C.system.exists_closedCut (C.wall_mem i ⊤)
  obtain ⟨x, same, -⟩ := C'.existsUnique _ (C.wall_mem i ⊤)
  have order : PreservesOrder (C'.wall (pieceOf' x)) := fun _ _ _ =>
    C'.ccw_wall_of_orbit (s := cusp' x) fun _ hα ccw => ccw_rotate.2 <|
      C'.ccw_wall_of_orbit (s := cusp' x) (ccw := ccw.rotate) fun _ hβ ccw => ccw_rotate.2 <|
        C'.ccw_wall_of_orbit (s := cusp' x) (ccw := ccw.rotate) fun _ hγ =>
          C'.ccw_wall_of_sameCurve (here ▸ same.symm) hγ hα hβ
  have id (w) : (IsLift.one T).circle w = w := by rw [← act_eq_circle, act_one, Perm.one_apply]
  obtain ⟨b, hb, eq⟩ := same
  obtain ⟨u, walls⟩ := C.exists_walls C' (.one T) (b := ⟨b, hb⟩) (by simp [id]) ((id _).trans eq)
  intro p q r ccw
  simpa only [← walls, id] using
    preservesOrder_of_mem_mod (pi_le_mod hb) (order ((C.restricts_of_walls C' _ walls).isLift.ccw ccw))

end ClosedCut

end MappingClasses
