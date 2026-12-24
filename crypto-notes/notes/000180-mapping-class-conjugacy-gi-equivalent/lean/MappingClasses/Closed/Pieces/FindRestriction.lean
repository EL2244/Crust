import MappingClasses.Closed.Pieces.Restrict
import MappingClasses.Closed.Words.Britton
import MappingClasses.Closed.Words.Homotopy
import MappingClasses.Cutting.Restrict
import MappingClasses.Gluing.Screws
import MappingClasses.Leaf.Turning

/-!
# Computing restrictions and twist coefficients on a closed surface

A class takes the rim of an end to a closed path that, once the puncture is filled in, is a rim of another piece.
Britton's reduction (`Closed/Words/Britton`) finds that rim, and so tells us where the restriction takes the cusp. This
replaces the moving of the puncture in the proof of Lemma 8.5(d). The twist coefficient of a curve comes from the angles
by which the restrictions of one lift turn about its two sides.

In the algorithms, `L` lists the curves of the preferred preimage and `a` is the arc that they miss. The rim of the cusp
`p` of the piece `i` is computed as `T.boundary L i p`.
-/

noncomputable section

namespace MappingClasses

open Complexity Equiv Triangulation

variable {T : Triangulation} {γ γ' : Lift}

/-- A loop that conjugates `γ` to `γ'` on the closed surface, if there is one. -/
def Triangulation.homotopyPath (T : Triangulation) (γ γ' : Lift) : Lift := (canFind_homotopy.run (T, γ, γ')).getD 1

theorem isSome_homotopy_iff [T.IsClosed] (hγ : T.IsCurve γ.1) (hγ' : T.IsCurve γ'.1) :
    (canFind_homotopy.run (T, γ, γ')).isSome ↔ (T.axis γ.1).SameCurve (T.axis γ'.1) := by
  obtain ⟨sound, complete⟩ := canFind_homotopy.spec (T, γ, γ') ⟨‹_›, hγ, hγ'⟩
  generalize canFind_homotopy.run _ = answer at sound complete
  obtain _ | δ := answer
  · exact iff_of_false (by simp) fun ⟨p, hp, eq⟩ => complete rfl p hp eq.symm
  · exact iff_of_true rfl ⟨_, push_mem_pi (sound δ rfl).1, (sound δ rfl).2.symm⟩

theorem homotopyPath_spec [T.IsClosed] (hγ : T.IsCurve γ.1) (hγ' : T.IsCurve γ'.1)
    (same : (T.axis γ.1).SameCurve (T.axis γ'.1)) :
    (T.homotopyPath γ γ').1 ∈ T.deck ∧ T.push (T.homotopyPath γ γ').1 (T.axis γ.1) = T.axis γ'.1 := by
  obtain ⟨δ, eq⟩ := Option.isSome_iff_exists.1 ((isSome_homotopy_iff hγ hγ').2 same)
  rw [homotopyPath, eq]
  exact (canFind_homotopy.spec (T, γ, γ') ⟨‹_›, hγ, hγ'⟩).1 δ eq

/-- The cusp of the piece `j` whose rim becomes equal to `w` when the puncture is filled in. -/
def cuspWithRim (T : Triangulation) (L : List Lift) (a : Chord) (j : ℕ) (w : Lift) : Cusp :=
  let found := canFind_side.run (T, L, canFind_intoPiece.run (T, a, T.boundary L j ⊤, w))
  T.collapse L j (found.2.2⁻¹.1 (T.expand L found.1 found.2.1))

/-- The restriction of `ψ` from the piece `i` to the piece `j` can be found, since its values on cusps can. -/
theorem canFind_closedRestriction : CanFind
    (fun ((T, L, a, ψ, i, j) : Triangulation × List Lift × Chord × Lift × ℕ × ℕ) =>
      ∃ u, IsLift (T.piece L i) (T.piece L j) u ∧ ∀ p, cuspWithRim T L a j (ψ * T.boundary L i p * ψ⁻¹) = u p)
    fun (T, L, a, ψ, i, j) (u : Lift) => ∀ p, cuspWithRim T L a j (ψ * T.boundary L i p * ψ⁻¹) = u.1 p := by
  refine .of_ptime (f := fun x => ⟨_, x.2.choose_spec.1.mem_lifts⟩) (LiftTime.ptime_mk ?_) fun x => x.2.choose_spec.2
  exact .of_forward (fun x => x.2.choose_spec.1) (by polytime) (by polytime)
    (.congr (f := fun ⟨⟨(T, L, a, ψ, i, j), _⟩, p⟩ => cuspWithRim T L a j (ψ * T.boundary L i p * ψ⁻¹)) (by polytime)
      fun ⟨x, p⟩ => by exact (x.2.choose_spec.2 p).symm)

/-- A lift of `f` that takes the wall of `γ` to the wall of `γ'`, if there is one. -/
def Triangulation.aligned (T : Triangulation) (f γ γ' : Lift) : Lift := T.homotopyPath (f * γ * f⁻¹) γ' * f

/-- The twist coefficient of `f` about the curve whose sides are the cusps `p` and `q` of the pieces `i` and `j`. We
restrict one lift to both sides of the wall and add the angles. -/
def closedCoefficient (T : Triangulation) (L : List Lift) (a : Chord) (f : Lift) (i j : ℕ) (p q : Cusp) : Binary ℚ :=
  let ψ := T.aligned f (T.boundary L i p) (T.boundary L i p)
  let e := T.homotopyPath (T.boundary L j q) (T.boundary L i p)⁻¹
  ⟨-((canFind_turning.run (T.piece L i, canFind_closedRestriction.run (T, L, a, ψ, i, i), p)).val +
    (canFind_turning.run (T.piece L j, canFind_closedRestriction.run (T, L, a, e⁻¹ * ψ * e, j, j), q)).val)⟩

namespace ClosedCut

variable {W : Set T.Circle} {L : List Lift} {I E : Type} {ι : I → ℕ} {pieceOf : E → I} {cusp : E → Cusp} {opp : E → E}

/-- The pieces are those that the algorithm for punctured surfaces finds for the curves `L`, under the numbers `ι i`. -/
structure IsComputed (C : ClosedCut T W (fun i => T.piece L (ι i)) pieceOf cusp opp) : Prop where
  curves : T.curves L = T.curvesOver W C.arc
  collapse : C.collapse = fun i => T.collapse L (ι i)

namespace IsComputed

variable [T.IsClosed] {C : ClosedCut T W (fun i => T.piece L (ι i)) pieceOf cusp opp} (h : C.IsComputed) {i j : I}
  {p q : Cusp} {f ψ w : Lift}
include h

theorem system : T.IsCurveSystem (T.curves L) := h.curves ▸ C.system.isCurveSystem C.isArc

theorem boundary_eq (i : I) (p : Cusp) : (T.boundary L (ι i) p).1 = C.rim i p := by
  rw [h.system.boundary_eq, rim, h.collapse]
  rfl

/-- The algorithm finds the cusp that has the given rim. -/
theorem cuspWithRim_eq (hw : w.1 ∈ T.deck) (eq : T.push (C.rim j q) = T.push w.1) :
    cuspWithRim T L C.arc (ι j) w = q := by
  have piece := C.isPiece j
  let Φ : (T.piece L (ι j)).deck →* Perm Cusp := .mk' (T.embed (C.collapse j) ·) fun g g' => piece.embed_mul g.2 g'.2
  have reduced := canFind_intoPiece.spec (T, C.arc, T.boundary L (ι j) ⊤, w)
    ⟨‹_›, C.isArc, h.boundary_eq j ⊤ ▸ C.isCurve j ⊤, hw⟩ Φ.range (by rintro _ ⟨g, rfl⟩; exact piece.embed_mem g.2)
    ⟨⟨_, loop_mem _ ⊤⟩, (h.boundary_eq j ⊤).symm⟩
    (by rintro _ ⟨g, rfl⟩ ne; exact C.avoids_embed g.2 fun one => ne (by simp [show g = 1 from Subtype.ext one]))
    (C.rim j q) ⟨⟨_, loop_mem _ q⟩, rfl⟩ eq
  obtain ⟨-, hδ, fibre⟩ := canFind_side.spec (T, L, _) ⟨h.system, by rw [reduced, h.curves]; exact C.rim_mem j q⟩
  have collapse : T.collapse L (ι j) = C.collapse j := (congrFun h.collapse j).symm
  rw [cuspWithRim, collapse, C.collapse_eq_iff, ← reduced]
  exact (mem_leftOf_conj (preservesOrder_of_mem hδ)).1 ((Set.ext_iff.1 fibre _).1 (h.system.collapse_expand _ _))

variable (hf : IsLift T T f.1) (invariant : ∀ x, T.act f.1 x ∈ W ↔ x ∈ W)
include invariant

/-- The algorithm restricts any lift of the class that takes one wall of the piece `i` to a wall of the piece `j`. -/
theorem restricts {b : T.pi} (hψ : IsLift T T ψ.1) (same : T.act f.1 = b.1 * T.filled ψ.1)
    (eq : T.filled ψ.1 (C.wall i p) = C.wall j q) :
    C.atlas.Restricts C.atlas hf.onPi i j (canFind_closedRestriction.run (T, L, C.arc, ψ, ι i, ι j)).1 b ∧
      (canFind_closedRestriction.run (T, L, C.arc, ψ, ι i, ι j)).1 p = q := by
  obtain ⟨u, walls⟩ := C.exists_walls C hf (by simpa only [hf.circle_eq_act] using invariant) (i := i) (j := j) (p := p)
    (q := q) (b := b) (by rw [hf.circle_eq_act, same, Perm.mul_apply, eq])
  have r := C.restricts_of_walls C hf walls
  simp only [hf.circle_eq_act, same, Perm.mul_apply, b.1.injective.eq_iff] at walls
  have values (p) : cuspWithRim T L C.arc (ι j) (ψ * T.boundary L (ι i) p * ψ⁻¹) = u p := by
    have curve := (C.isCurve i p).conj hψ
    refine h.cuspWithRim_eq ?_ ?_ <;> simp only [Subgroup.coe_mul, Subgroup.coe_inv, h.boundary_eq]
    · exact curve.mem
    · rw [← curve.push_axis, ← (C.isCurve j _).push_axis, (C.isCurve i p).axis_conj hψ]
      exact congrArg _ (walls p).symm
  rw [show (canFind_closedRestriction.run (T, L, C.arc, ψ, ι i, ι j)).1 = u from Equiv.ext fun p =>
    (canFind_closedRestriction.spec (T, L, C.arc, ψ, ι i, ι j) ⟨u, r.isLift, values⟩ p).symm.trans (values p)]
  exact ⟨r, C.wall_injective j ((walls p).symm.trans eq)⟩

omit invariant in
include hf in
theorem aligned_spec (same : (T.act f.1 (C.wall i p)).SameCurve (C.wall j q))
    (eq : T.aligned f (T.boundary L (ι i) p) (T.boundary L (ι j) q) = ψ) :
    IsLift T T ψ.1 ∧ T.filled ψ.1 (C.wall i p) = C.wall j q ∧ ∃ b : T.pi, T.act f.1 = b.1 * T.filled ψ.1 := by
  have := homotopyPath_spec (T := T) (γ := f * T.boundary L (ι i) p * f⁻¹) (γ' := T.boundary L (ι j) q)
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, h.boundary_eq] at this
  obtain ⟨hδ, moves⟩ := this ((C.isCurve i p).conj hf) (C.isCurve j q)
    (((C.isCurve i p).sameCurve_act_axis hf).symm.trans same)
  rw [← eq, aligned, Subgroup.coe_mul, filled_mul (.of_mem hδ) hf, filled_of_mem hδ]
  exact ⟨hf.deck_mul hδ, by rwa [(C.isCurve i p).axis_conj hf] at moves,
    ⟨_, mul_mem (push_mem_pi hδ) (push_mem_pi (T.position_mem (f.1 ⊤)))⟩⁻¹, by simp [filled, mul_assoc]⟩

/-- **Lemma 7.5 on closed surfaces.** If the class fixes a curve of the system and each of its sides, then the algorithm
finds the twist coefficient. -/
theorem twistsBy {x : E} (same : (T.act f.1 (C.wallOf x)).SameCurve (C.wallOf x)) : C.atlas.TwistsBy hf.onPi x
    (closedCoefficient T L C.arc f (ι (pieceOf x)) (ι (pieceOf (opp x))) (cusp x) (cusp (opp x))).val := by
  obtain ⟨hψ, fixed, b, eq⟩ := h.aligned_spec hf same rfl
  have := homotopyPath_spec (T := T) (γ := T.boundary L (ι (pieceOf (opp x))) (cusp (opp x)))
    (γ' := (T.boundary L (ι (pieceOf x)) (cusp x))⁻¹)
  simp only [Subgroup.coe_inv, h.boundary_eq, (C.isCurve _ _).axis_inv] at this
  obtain ⟨he, door⟩ := this (C.isCurve ..) (C.isCurve ..).inv (C.sameCurve_opp x)
  simp only [closedCoefficient]
  generalize T.aligned f _ _ = ψ at hψ fixed eq
  generalize T.homotopyPath _ _ = e at he door
  -- The lift `ψ` fixes the wall, and `e` crosses it. So `e⁻¹ * ψ * e` is the same lift as seen from the other side.
  let d := (hf.onPi (T.fill ⟨e, he⟩))⁻¹ * (b * T.fill ⟨e, he⟩)
  have lift := hψ.deck_mul (inv_mem he)
  have beyond : T.filled (e⁻¹ * ψ * e).1 = (T.push e.1)⁻¹ * T.filled ψ.1 * T.push e.1 := by
    rw [← push_inv he, ← filled_of_mem he, ← filled_of_mem (inv_mem he), ← filled_mul (.of_mem (inv_mem he)) hψ]
    exact filled_mul lift (.of_mem he)
  obtain ⟨hu, pu⟩ := h.restricts hf invariant hψ eq fixed
  obtain ⟨hv, pv⟩ := h.restricts hf invariant (ψ := e⁻¹ * ψ * e) (b := d) (i := pieceOf (opp x)) (j := pieceOf (opp x))
    (p := cusp (opp x)) (q := cusp (opp x)) (lift.mul_deck he)
    (by rw [beyond]; simp [d, IsLift.onPi_val, fill, eq, mul_assoc]) (by
      rw [beyond, Perm.mul_apply, Perm.mul_apply, Perm.inv_eq_iff_eq, wall, door,
        ← Circle.rev_apply (filled_mem_mod hψ)]
      exact congrArg _ fixed)
  exact ⟨T.fill ⟨e, he⟩, _, _, b, d, _, _, (Circle.conj_push_eq_iff (C.chart_loop ..) (C.chart_loop_inv ..)).2 door,
    mul_inv_cancel_left .., hu, hv, canFind_turning.spec (_, _, _) ⟨hu.isLift, pu⟩,
    canFind_turning.spec (_, _, _) ⟨hv.isLift, pv⟩, rfl⟩

end IsComputed

end ClosedCut

end MappingClasses
