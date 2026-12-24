import MappingClasses.Closed.Pieces.Criterion
import MappingClasses.Examples.Ends

/-!
# Classes whose pieces are all pseudo-Anosov

If a class of a closed surface is pseudo-Anosov on every piece of an invariant curve system, then that system is its
canonical reduction system. For any curve with a finite orbit, some lift of a power preserves both it and the system on
the punctured surface. There the curve can neither enter a pseudo-Anosov piece nor lie inside one.
-/

noncomputable section

namespace MappingClasses

open Equiv Triangulation

variable {D : Dissection} {T Y : Triangulation} {W : Set T.Circle} {f φ δ g : Perm Cusp} {c : Cusp → Cusp} {y : Cusp}

section
variable [T.IsClosed] {hf : IsLift T T f} {C : ClosedCut T W D.piece D.pieceOf D.cusp D.opp}

/-- The pair of pants around the puncture has no curves. -/
private theorem not_isCurve_of_isPantsRim (piece : T.IsPiece (T.curvesOver W C.arc) Y c)
    (inner : T.IsPantsRim C.arc (T.rim Y c y)) : ¬ Y.IsCurve δ := by
  obtain ⟨Y₀, c₀, z, piece₀, pants, rims⟩ := C.system.exists_pants C.isArc C.point_mem
  obtain ⟨k, γ, hγ, eq⟩ := inner
  obtain ⟨g, induces, -⟩ := piece₀.exists_induces_of_fibre piece (.of_mem hγ) (piece.system.preserves hγ)
    (piece₀.fibre_of_conj_rim piece hγ (rims k ▸ eq))
  have lift := piece₀.isLift piece (.of_mem hγ) induces
  refine not_isCurve_of_size_le (p := g (z none)) (q := g (z (some true))) (lift.size_eq ▸ pants.size_eq.le)
    fun same => ?_
  obtain ⟨ε, hε, eq⟩ := puncture_eq_iff.1 (lift.puncture_eq_iff.1 same)
  cases C.isArc.eq_of_sameCurve_pantsRim (k := none) (l := some true)
    (by simpa only [eq, rims] using piece₀.sameCurve_rim hε (z none))

variable (h : D.Describes C.atlas hf.onPi) (rigid : ∀ i, (D.piece i).IsPseudoAnosov (D.firstReturn i).1)
  (power : T.IsClosedPower φ f)
include h rigid power

/-- On every other piece, a lift of a power is pseudo-Anosov. -/
private theorem isPseudoAnosov_of_not_isPantsRim (piece : T.IsPiece (T.curvesOver W C.arc) Y c)
    (outer : ¬ T.IsPantsRim C.arc (T.rim Y c y)) (returns : T.IsReturnMap φ c g) : Y.IsPseudoAnosov g := by
  have mem := (piece.rim_cases y).resolve_left fun ⟨q, eq⟩ => outer ⟨none, eq ▸ sameCurve_loop _ q⟩
  obtain ⟨x, same, -⟩ := C.existsUnique _ mem.2.2
  obtain ⟨γ, hγ, eq⟩ := C.isArc.sameCurve_of_outer mem (C.rim_mem ..) outer (C.outer _ _) same.symm
  obtain ⟨u, induces, -⟩ := piece.exists_induces_of_fibre (C.isPiece _) (.of_mem hγ) (piece.system.preserves hγ)
    (piece.fibre_of_conj_rim (C.isPiece _) hγ eq)
  have hg := piece.isLift_of_isReturnMap power.isLift returns
  have first := h.valid.isLift_firstReturn (D.pieceOf x)
  obtain ⟨k, pos, conj⟩ := h.exists_common_power power (returns.conj power.isLift hγ induces)
  exact (isPseudoAnosov_pow hg (D.period_pos _)).1 <| ((isPseudoAnosov_pow first pos).2 (rigid _)).conj (first.pow k)
    (((Conjugates.of_isLift (piece.isLift (C.isPiece _) (.of_mem hγ) induces) g).pow hg _).trans conj).symm

private theorem mem_of_hasFiniteOrbit (keeps : Preserves φ (T.curvesOver W C.arc)) (finite : T.HasFiniteOrbit φ δ) :
    δ ∈ T.curvesOver W C.arc := by
  have hφ := power.isLift
  have system := C.system.isCurveSystem C.isArc
  have reduction : T.IsReduction φ (T.curvesOver W C.arc) := ⟨system, keeps, fun Y c g piece returns =>
    (em (T.IsPantsRim C.arc (T.rim Y c ⊤))).imp
      (fun inner => isPeriodic_of_forall_hasFiniteOrbit (piece.isLift_of_isReturnMap hφ returns)
        fun _ curve => (not_isCurve_of_isPantsRim piece inner curve).elim)
      fun outer => isPseudoAnosov_of_not_isPantsRim h rigid power piece outer returns⟩
  -- A curve on the boundary of a pseudo-Anosov piece is canonical.
  have canonical {γ} (hγ : γ ∈ T.curvesOver W C.arc) (outer : ¬ T.IsPantsRim C.arc γ) : γ ∈ T.crs φ := by
    by_contra no
    obtain ⟨Y, c, y, piece, side⟩ := system.exists_piece_side hγ
    obtain ⟨ψ, lifts, fixes, -⟩ := reduction.isUntwisted hφ hγ no
    exact (isPseudoAnosov_of_not_isPantsRim h rigid power piece (y := y) (by rwa [piece.rim_of_side hγ side])
      (isReturnMap_iff.2 ⟨ψ, lifts, (piece.fixesEnds_iff hγ side).1 fixes⟩)).1 ⟨1, one_pos, one_mem _⟩
  by_contra new
  obtain ⟨Y, c, β, piece, curve, induces⟩ := system.exists_piece_curve finite.1 new fun γ hγ cross => by
    obtain ⟨_ | s, same⟩ : T.IsPantsRim C.arc γ := by_contra fun outer => (canonical hγ outer).2 δ finite cross.symm
    · exact hγ.1.not_sameCurve_loop _ same
    have mem := canonical (C.system.pushOffs_subset C.isArc C.point_mem (beside_dir_mem_pushOffs s))
      (C.isArc.not_isPantsRim_beside s)
    exact ((isCurveSystem_crs hφ).mem_of_sameCurve ((isCurveSystem_crs hφ).inv_mem _ mem) same).2 δ finite cross.symm
  obtain ⟨g, returns⟩ := piece.exists_isReturnMap hφ keeps
  exact (isPseudoAnosov_of_not_isPantsRim h rigid power piece (y := ⊤) (not_isCurve_of_isPantsRim piece · curve)
    returns).2 β ((piece.hasFiniteOrbit_iff hφ returns finite.1.mem induces curve).2 finite)

end

/-- A class preserves the curves along which it is dissected. -/
theorem Dissection.ClosedDissects.act_mem_iff (h : D.ClosedDissects T W f) (w : T.Circle) : T.act f w ∈ W ↔ w ∈ W := by
  obtain ⟨_, hf, C, h⟩ := h
  exact hf.circle_eq_act w ▸ C.circle_mem_iff C hf D.act h.isConj_side w

/-- If all pieces are pseudo-Anosov, the dissection is the one along the canonical reduction system. -/
theorem Dissection.ClosedDissects.closedCrs_eq (h : D.ClosedDissects T W f)
    (rigid : ∀ i, (D.piece i).IsPseudoAnosov (D.firstReturn i).1) : T.closedCrs f = W := by
  have invariant := h.act_mem_iff
  obtain ⟨_, hf, C, h⟩ := h
  have only {y} (finite : T.ClosedFiniteOrbit f y) (base : T.ClosedFiniteOrbit f (T.point C.arc)) : y ∈ W := by
    obtain ⟨φ, power, fixed⟩ := base.exists_fixes hf
    obtain ⟨ψ, δ, ⟨hψ, m, hm, q, hq, eqψ⟩, fixed, hδ, same⟩ :=
      C.isArc.exists_common_lift power.isLift fixed ((power.closedFiniteOrbit_iff hf).2 finite)
    obtain ⟨n, hn, p, hp, eqφ⟩ := power.act_eq
    obtain ⟨z, hz, eq⟩ := exists_pi_mul_pow (pow_mem (act_mem_mod hf) n) hp m
    rw [eqφ, eq, ← mul_assoc, ← pow_mul] at eqψ
    have powers (k : ℕ) : ∀ w, (T.act f ^ k) w ∈ W ↔ w ∈ W :=
      MulAction.mem_stabilizer_set.1 (pow_mem ((MulAction.mem_stabilizer_set (a := T.act f)).2 invariant) k)
    refine C.system.mem_of_sameCurve (mem_of_hasFiniteOrbit h rigid ⟨hψ, _, Nat.mul_pos hn hm, _, mul_mem hq hz, eqψ⟩
      (C.system.carries hψ (fun w => ?_) (C.isArc.sameArc_of_act_eq hψ fixed)) hδ).2.2 same
    rw [hψ.circle_eq_act, eqψ]
    exact (C.system.apply_mem_iff ⟨_, mul_mem hq hz⟩ _).trans (powers _ w)
  have finite {w} (hw : w ∈ W) : T.ClosedFiniteOrbit f w :=
    (C.system.exists_period (act_mem_mod hf) (fun w => (invariant w).2) hw).imp fun _ => .imp_right And.right
  exact Set.ext fun w => ⟨fun mem => only mem.1 (finite C.point_mem),
    fun hw => ⟨finite hw, fun y hy => C.system.not_transverse w hw y (only hy (finite C.point_mem))⟩⟩

end MappingClasses
