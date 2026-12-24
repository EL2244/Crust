import MappingClasses.Closed.Pieces.Criterion
import MappingClasses.Closed.Pieces.FindRestriction
import MappingClasses.Cutting.Dissect

/-!
# Computing the dissection of a closed class (Lemma 8.5(d))

We cut the punctured surface and discard the pair of pants. Tests for homotopy tell us how the ends are joined and how
the class permutes them. Then we restrict the class to each piece, and a power of it to the two sides of each curve. The
puncture stays in one place throughout, and the system need not be the canonical one.
-/

noncomputable section

namespace MappingClasses

open Complexity Equiv Triangulation

/-! ## Assembling the dissection -/

section

variable {T : Triangulation} {W : Set T.Circle} {L : List Lift} {f : Lift} {n k : ℕ} {ι : Fin n → ℕ}
  {pieceOf : Fin k → Fin n} {cusp : Fin k → Cusp} {opp : Fin k → Fin k}

/-- The dissection, once the permutations of the ends and the pieces are known. The end `base i` lies in the piece
`i`. -/
private def assemble (T : Triangulation) (L : List Lift) (a : Chord) (f : Lift) (ι : Fin n → ℕ)
    (pieceOf : Fin k → Fin n) (cusp : Fin k → Cusp) (opp : Fin k → Fin k) (base : Fin n → Fin k) (act : Perm (Fin k))
    (next : Perm (Fin n)) : Dissection where
  count := n
  ends := k
  piece i := T.piece L (ι i)
  next := next
  map i := canFind_closedRestriction.run (T, L, a,
    T.aligned f (T.boundary L (ι i) (cusp (base i))) (T.boundary L (ι (next i)) (cusp (act (base i)))), ι i, ι (next i))
  pieceOf := pieceOf
  cusp := cusp
  act := act
  opp := opp
  screw x := closedCoefficient T L a (T.power f (Cutting.firstTime T.size fun q => act^[q] x = x)) (ι (pieceOf x))
    (ι (pieceOf (opp x))) (cusp x) (cusp (opp x))

/-- The screw number of a curve is the twist coefficient of the first power that fixes it. -/
private theorem exists_twistsBy [T.IsClosed] {C : ClosedCut T W (fun i => T.piece L (ι i)) pieceOf cusp opp}
    (h : C.IsComputed) (hf : IsLift T T f.1) (invariant : ∀ x, T.act f.1 x ∈ W ↔ x ∈ W) {act : Perm (Fin k)}
    (moves : ∀ x, (T.act f.1 (C.wallOf x)).SameCurve (C.wallOf (act x))) (x : Fin k) :
    ∃ q, IsLeast {q | 0 < q ∧ (act ^ q) x = x} q ∧ C.atlas.TwistsBy hf.onPi^[q] x
      (closedCoefficient T L C.arc (T.power f (Cutting.firstTime T.size fun q => act^[q] x = x)) (ι (pieceOf x))
        (ι (pieceOf (opp x))) (cusp x) (cusp (opp x))).val := by
  have mem := act_mem_mod hf
  have orbit (q : ℕ) : ((T.act f.1 ^ q) (C.wallOf x)).SameCurve (C.wallOf (act^[q] x)) := by
    induction q with
    | zero => exact .refl _
    | succ q ih =>
      rw [pow_succ', Function.iterate_succ_apply']
      exact (ih.apply mem).trans (moves _)
  have least := Cutting.isLeast_firstTime (test := fun q => act^[q] x = x) (fun _ => decide_eq_true_iff)
    ((C.system.exists_period mem (fun w => (invariant w).2) (C.wall_mem (pieceOf x) (cusp x))).imp
      fun q => .imp_right (.imp_right fun back => (C.eq_of_sameCurve (back.trans (orbit q))).symm))
  refine ⟨_, by simpa only [Perm.coe_pow] using! least, ?_⟩
  generalize Cutting.firstTime _ _ = q at least
  rw [hf.onPi_iterate, hf.power_eq]
  refine h.twistsBy (f := f ^ q) (hf.pow q) (fun w => ?_) (by simpa [act_pow hf, least.1.2] using orbit q)
  rw [Subgroup.coe_pow, act_pow hf]
  exact MulAction.mem_stabilizer_set.1 (pow_mem ((MulAction.mem_stabilizer_set (a := T.act f.1)).2 invariant) q) w

/-- If `act` says where the class takes each end, then it permutes the ends and the pieces, and `assemble` is right. -/
private theorem closedDissects_assemble [T.IsClosed] {C : ClosedCut T W (fun i => T.piece L (ι i)) pieceOf cusp opp}
    (h : C.IsComputed) (hf : IsLift T T f.1) (invariant : ∀ x, T.act f.1 x ∈ W ↔ x ∈ W) {base : Fin n → Fin k}
    (inside : ∀ i, pieceOf (base i) = i) {act : Fin k → Fin k}
    (moves : ∀ x, (T.act f.1 (C.wallOf x)).SameCurve (C.wallOf (act x))) :
    ∃ ends pieces, (assemble T L C.arc f ι pieceOf cusp opp base (.ofBijective act ends)
      (.ofBijective (fun i => pieceOf (act (base i))) pieces)).ClosedDissects T W f.1 := by
  have mem := act_mem_mod hf
  have ends : Function.Bijective act := Finite.injective_iff_bijective.1 fun x y eq =>
    C.eq_of_sameCurve <| hf.sameCurve_circle.1 <| by
      rw [hf.circle_eq_act, hf.circle_eq_act]
      exact (moves x).trans (eq ▸ (moves y).symm)
  choose lift wall b eq using fun i => h.aligned_spec hf (i := i) (j := pieceOf (act (base i))) (p := cusp (base i))
    (q := cusp (act (base i))) (by simpa only [ClosedCut.wallOf, inside] using moves (base i)) rfl
  have r (i) := (h.restricts hf invariant (lift i) (eq i) (wall i)).1
  have near (x) := (r (pieceOf x)).map_end (x' := act x)
    ((Circle.isConj_iff_sameCurve (C.chart_loop ..) (hf.onPi_push_wall (C.chart_loop ..))).2
      (hf.circle_eq_act _ ▸ (moves x).symm))
  refine ⟨ends, Finite.surjective_iff_bijective.1 fun j => ?_, ‹_›, hf, C, ?_, fun i => ⟨_, r i⟩, fun x => (near x).1,
    fun x => ?_, fun x fixed => absurd fixed (C.opp_ne x), fun x _ => ?_⟩
  · obtain ⟨x, eq⟩ := ends.2 (base j)
    exact ⟨pieceOf x, (near x).1.symm.trans (eq ▸ inside j)⟩
  · exact (pieceOf (C.existsUnique _ C.point_mem).exists.choose).pos
  · exact (congrArg (fun j => (T.piece L (ι j)).puncture _) (near x).1).trans (puncture_eq_iff.2 (near x).2).symm
  exact exists_twistsBy h hf invariant (act := .ofBijective act ends) moves x

/-- The test by which ends are compared. -/
private theorem test_iff [T.IsClosed] {C : ClosedCut T W (fun i => T.piece L (ι i)) pieceOf cusp opp} (h : C.IsComputed)
    {γ : Lift} (hγ : T.IsCurve γ.1) (y : Fin k) :
    (canFind_homotopy.run (T, γ, T.boundary L (ι (pieceOf y)) (cusp y))).isSome ↔
      (T.axis γ.1).SameCurve (C.wallOf y) := by
  rw [isSome_homotopy_iff hγ (h.boundary_eq _ _ ▸ C.isCurve ..), h.boundary_eq]
  rfl

end

/-! ## Running time

The numbers of pieces and ends depend on the input. So all data are functions of an input `a : A` with the code `e a`,
and `PTime e x` says that `x a` can be computed from this code in polynomial time. -/

attribute [local ptime] Cutting.ptime_ofBijective

private theorem ptime_dissection {A : Type} {e : A → Tree} {n k : A → ℕ} {piece next map pieceOf cusp act opp screw}
    (hn : PTime e n) (hk : PTime e k) (h₁ : PTime e (piece : ∀ a, Fin (n a) → Triangulation))
    (h₂ : PTime e (next : ∀ a, Perm (Fin (n a)))) (h₃ : PTime e (map : ∀ a, Fin (n a) → Lift))
    (h₄ : PTime e (pieceOf : ∀ a, Fin (k a) → Fin (n a))) (h₅ : PTime e (cusp : ∀ a, Fin (k a) → Cusp))
    (h₆ : PTime e (act : ∀ a, Perm (Fin (k a)))) (h₇ : PTime e (opp : ∀ a, Fin (k a) → Fin (k a)))
    (h₈ : PTime e (screw : ∀ a, Fin (k a) → Binary ℚ)) :
    PTime e fun a => (⟨n a, k a, piece a, next a, map a, pieceOf a, cusp a, act a, opp a, screw a⟩ : Dissection) :=
  show PTime e fun a => (n a, k a, piece a, next a, map a, pieceOf a, cusp a, act a, opp a, screw a) by polytime

/-- The dissection can be computed from the pieces of the closed surface. -/
private theorem exists_ptime_closedDissects {A : Type} {e : A → Tree} {T : A → Triangulation} {L : A → List Lift}
    {f : A → Lift} {n k : A → ℕ} {W : ∀ a, Set (T a).Circle} {ι : ∀ a, Fin (n a) → ℕ}
    {pieceOf : ∀ a, Fin (k a) → Fin (n a)} {cusp : ∀ a, Fin (k a) → Cusp} {arc : A → Chord}
    (closed : ∀ a, (T a).IsClosed)
    (cut : ∀ a, ∃ opp, ∃ C : ClosedCut (T a) (W a) (fun i => (T a).piece (L a) (ι a i)) (pieceOf a) (cusp a) opp,
      C.arc = arc a ∧ C.IsComputed)
    (lift : ∀ a, IsLift (T a) (T a) (f a).1) (invariant : ∀ a x, (T a).act (f a).1 x ∈ W a ↔ x ∈ W a) (hT : PTime e T)
    (hL : PTime e L) (hf : PTime e f) (harc : PTime e arc) (hn : PTime e n) (hk : PTime e k) (hι : PTime e ι)
    (hpieceOf : PTime e pieceOf) (hcusp : PTime e cusp) : ∃ D : A → Dissection, PTime e D ∧
      ∀ a, (D a).ClosedDissects (T a) (W a) (f a).1 ∧ (D a).count = n a ∧ (D a).ends = k a := by
  choose opp C arcs h using cut
  obtain ⟨rim, hrim, rims⟩ : ∃ rim : ∀ a, Fin (k a) → Lift, PTime e rim ∧
      ∀ a x, rim a x = (T a).boundary (L a) (ι a (pieceOf a x)) (cusp a x) := ⟨_, by polytime, fun _ _ => rfl⟩
  have val (a x) : (rim a x).1 = (C a).rim (pieceOf a x) (cusp a x) := rims a x ▸ (h a).boundary_eq _ _
  have test {a} {γ : Lift} (hγ : (T a).IsCurve γ.1) (y) := rims a y ▸ test_iff (h a) hγ y
  -- The opposite of an end is the one whose rim is homotopic to the reverse of its own.
  have hopp : PTime e opp := .lam (by polytime) <| .of_unique
    (p := fun x y => (canFind_homotopy.run (T x.1, (rim x.1 x.2)⁻¹, rim x.1 y)).isSome) (by polytime) (by polytime)
    <| by
      rintro ⟨a, x⟩ y
      rw [test (by simpa [val] using ((C a).isCurve _ _).inv), Subgroup.coe_inv, val, ((C a).isCurve _ _).axis_inv]
      exact ⟨fun same => ((C a).eq_of_sameCurve (((C a).sameCurve_opp x).trans same)).symm,
        fun eq => eq ▸ ((C a).sameCurve_opp x).symm⟩
  -- Its image under the class is found in the same way.
  have image (a x y) : (canFind_homotopy.run (T a, f a * rim a x * (f a)⁻¹, rim a y)).isSome ↔
      ((T a).act (f a).1 ((C a).wallOf x)).SameCurve ((C a).wallOf y) := by
    have same := ((C a).isCurve (pieceOf a x) (cusp a x)).sameCurve_act_axis (lift a)
    rw [test (by simpa [val] using ((C a).isCurve _ _).conj (lift a))]
    simpa [val] using! Iff.intro same.trans same.symm.trans
  obtain ⟨act, hact, moves⟩ := PDec.exists_ptime (e := ext e fun a => Fin (k a)) (ι := fun x => Fin (k x.1))
    (p := fun x y => (canFind_homotopy.run (T x.1, f x.1 * rim x.1 x.2 * (f x.1)⁻¹, rim x.1 y)).isSome) (by polytime)
    (by polytime) fun ⟨a, x⟩ => ((C a).existsUnique _ ((invariant a _).2 ((C a).wall_mem _ (cusp a x)))).exists.imp
      fun y same => (image a x y).2 same.symm
  -- Choose an end in each piece.
  obtain ⟨base, hbase, inside⟩ := PDec.exists_ptime (e := ext e fun a => Fin (n a)) (ι := fun i => Fin (k i.1))
    (p := fun i x => pieceOf i.1 x = i.2) (by polytime) (by polytime) fun ⟨a, i⟩ =>
      ((C a).exists_end i ⊤).imp fun _ => And.left
  obtain ⟨act, hact, moves⟩ : ∃ act : ∀ a, Fin (k a) → Fin (k a), PTime e act ∧
      ∀ a x, ((T a).act (f a).1 ((C a).wallOf x)).SameCurve ((C a).wallOf (act a x)) :=
    ⟨fun a x => act ⟨a, x⟩, .lam (by polytime) hact, fun a x => (image ..).1 (moves ⟨a, x⟩)⟩
  obtain ⟨base, hbase, inside⟩ : ∃ base : ∀ a, Fin (n a) → Fin (k a), PTime e base ∧ ∀ a i, pieceOf a (base a i) = i :=
    ⟨fun a i => base ⟨a, i⟩, .lam (by polytime) hbase, fun a i => inside ⟨a, i⟩⟩
  choose ends pieces right using fun a => closedDissects_assemble (h a) (lift a) (invariant a) (inside a) (moves a)
  simp only [arcs] at right
  refine ⟨_, ?_, fun a => ⟨right a, rfl, rfl⟩⟩
  apply ptime_dissection <;> polytime

/-- The pieces that do not contain the puncture. -/
private def outerPieces (D : Dissection) : Finset (Fin D.count) := {i | ¬ ∃ x, D.pieceOf x = i ∧ D.opp x = x}

/-- The ends of the pieces that do not contain the puncture. -/
private def outerEnds (D : Dissection) : Finset (Fin D.ends) := {x | D.pieceOf x ∈ outerPieces D}

/-- The piece of an end, after both have been renumbered. -/
private def outerPieceOf (D : Dissection) (x : Fin (sorted (outerEnds D)).length) :
    Fin (sorted (outerPieces D)).length :=
  ⟨(sorted (outerPieces D)).idxOf (D.pieceOf ((sorted (outerEnds D)).get x)),
    List.idxOf_lt_length_of_mem (mem_sorted.2 (Finset.mem_filter.1 (mem_sorted.1 (List.get_mem _ x))).2)⟩

private theorem isWallSystem_of_pushOffs_subset {T : Triangulation} [T.IsClosed] {a : Chord} {R : Set (Perm Cusp)}
    (ha : T.IsArc a) (hR : T.IsCurveSystem R) (sub : T.pushOffs a ⊆ R) :
    T.IsWallSystem (T.axis '' R) ∧ T.point a ∈ T.axis '' R ∧ R = T.curvesOver (T.axis '' R) a :=
  ⟨hR.isWallSystem, hR.isWallSystem.mem_of_sameCurve ⟨_, sub (beside_dir_mem_pushOffs true), rfl⟩
    ha.sameCurve_axis_beside.symm, (hR.curvesOver_image ha sub).symm⟩

/-- Cut the punctured surface, and keep the pieces that do not contain the puncture. -/
private theorem exists_ptime_of_system {A : Type} {e : A → Tree} {T : A → Triangulation} {L : A → List Lift}
    {f : A → Lift} {arc : A → Chord} (closed : ∀ a, (T a).IsClosed) (lift : ∀ a, IsLift (T a) (T a) (f a).1)
    (isArc : ∀ a, (T a).IsArc (arc a)) (system : ∀ a, (T a).IsCurveSystem ((T a).curves (L a)))
    (beside : ∀ a, (T a).pushOffs (arc a) ⊆ (T a).curves (L a))
    (invariant : ∀ a x, (T a).act (f a).1 x ∈ (T a).axis '' (T a).curves (L a) ↔ x ∈ (T a).axis '' (T a).curves (L a))
    (hT : PTime e T) (hL : PTime e L) (hf : PTime e f) (harc : PTime e arc) : ∃ D : A → Dissection, PTime e D ∧
      ∀ a, (D a).ClosedDissects (T a) ((T a).axis '' (T a).curves (L a)) (f a).1 ∧
        (D a).ends + 2 ≤ 2 * ((D a).count + (T a).genus) := by
  -- The pieces and ends of the punctured surface are those of the dissection of the identity.
  obtain ⟨D, hD, cuts⟩ : ∃ D : A → Dissection, PTime e D ∧ ∀ a,
      ((D a).Dissects (T a) ((T a).curves (L a)) 1 fun i => (T a).collapse (L a) i) ∧
      (D a).piece = fun i => (T a).piece (L a) i.1 :=
    ⟨fun a => Cutting.dissection (f := 1) (system a) (.one _) .one, by apply ptime_dissection <;> polytime,
      fun a => ⟨Cutting.dissects_dissection (f := 1) .., rfl⟩⟩
  choose walls mem lies using fun a => isWallSystem_of_pushOffs_subset (isArc a) (system a) (beside a)
  have cutsInto (a) := lies a ▸ (cuts a).2 ▸ (cuts a).1.cutsInto
  obtain ⟨D', fast, right⟩ := exists_ptime_closedDissects (e := e) (L := L) (arc := arc)
    (ι := fun a i => ((sorted (outerPieces (D a))).get i).1) (pieceOf := fun a y => outerPieceOf (D a) y)
    (cusp := fun a y => (D a).cusp ((sorted (outerEnds (D a))).get y)) closed (fun a => by
      obtain ⟨opp, C, eq, collapse⟩ := (cutsInto a).exists_closedCut (walls a) (isArc a) (mem a)
        (pieceOf' := outerPieceOf (D a)) (nodup_sorted _).injective_get (nodup_sorted _).injective_get
        (by simp [outerPieceOf]) (fun i => (Finset.mem_filter.1 (mem_sorted.1 (List.get_mem _ i))).2)
        fun y outer => List.get_of_mem (by simpa [outerEnds, outerPieces] using outer)
      exact ⟨opp, C, eq, eq ▸ lies a, collapse⟩)
    lift invariant hT hL hf harc (by polytime) (by polytime) (by polytime) (by polytime) (by polytime)
  refine ⟨D', fast, fun a => ⟨(right a).1, ?_⟩⟩
  -- Discarding the pair of pants does not raise the Betti number.
  have fewer := (cutsInto a).card_outer (walls a) (isArc a) (mem a) (s := outerPieces (D a)) (by simp [outerPieces])
  have betti := (cuts a).1.betti
  rw [Fintype.card_fin] at fewer
  rw [(right a).2.1, (right a).2.2, length_sorted, length_sorted, outerEnds]
  omega

/-- **Lemma 8.5(d).** Given an invariant curve system, with the puncture on one of its curves, one can find the
dissection along it. The dual graph has first Betti number at most the genus. -/
theorem canFind_closedDissects : CanFind
    (fun ((T, f, a, L) : Triangulation × Lift × Chord × List Lift) => T.IsClosed ∧ IsLift T T f.1 ∧ T.IsArc a ∧
      T.IsCurveSystem (T.curves L) ∧ T.pushOffs a ⊆ T.curves L ∧
      ∀ x, T.act f.1 x ∈ T.axis '' T.curves L ↔ x ∈ T.axis '' T.curves L)
    fun (T, f, _, L) (D : Dissection) =>
      D.ClosedDissects T (T.axis '' T.curves L) f.1 ∧ D.ends + 2 ≤ 2 * (D.count + T.genus) := by
  have : Nonempty Dissection := ⟨⟨0, 0, Fin.elim0, 1, Fin.elim0, Fin.elim0, Fin.elim0, 1, Fin.elim0, Fin.elim0⟩⟩
  have clock {P : Triangulation × Lift × Chord × List Lift → Prop} {Q : _ → Dissection → Prop}
      (h : ∃ f : {a // P a} → Dissection, PTime (sub enc P) f ∧ ∀ a, Q a.1 (f a)) : CanFind P Q :=
    .of_ptime h.choose_spec.1 h.choose_spec.2 Cutting.recognized_dissection
  apply clock
  exact exists_ptime_of_system (·.2.1) (·.2.2.1) (·.2.2.2.1) (·.2.2.2.2.1) (·.2.2.2.2.2.1) (·.2.2.2.2.2.2)
    (by polytime) (by polytime) (by polytime) (by polytime)

end MappingClasses
