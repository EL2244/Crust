import MappingClasses.Gluing.Betti
import MappingClasses.Gluing.Charts
import MappingClasses.Gluing.Screws
import MappingClasses.Gluing.Turning
import MappingClasses.Pieces.Canonical
import MappingClasses.Pieces.Iterate
import MappingClasses.Pieces.Restrict

/-!
# The dissection of a class along a curve system

We say what it means for a record to be the dissection of a class of a punctured surface, and translate this into the
language of the fundamental group, in which the criterion for conjugacy is proved.
-/

noncomputable section

namespace MappingClasses

open Equiv

/-- `D` is the dissection of the class `f` along the invariant curve system `R`, and `c i` collapses the universal cover
onto a region over the piece `i`. -/
structure Dissection.Dissects (D : Dissection) (T : Triangulation) (R : Set (Perm Cusp)) (f : Perm Cusp)
    (c : Fin D.count → Cusp → Cusp) : Prop where
  isLift : IsLift T T f
  preserves : Preserves f R
  isPiece : ∀ i, T.IsPiece R (D.piece i) (c i)
  /-- Every piece is listed once: the centre of each triangle lies in exactly one of them. -/
  existsUnique : ∀ x y z, FareyTriangle x y z → ∃! i, ∃ δ ∈ T.deck, Ccw (c i (δ x)) (c i (δ y)) (c i (δ z))
  /-- The maps between the pieces are the restrictions of `f`. -/
  induces : ∀ i, ∃ δ ∈ T.deck, Induces (c i) (c (D.next i)) (δ * f) (D.map i).1
  existsUnique_end : ∀ i p, ∃! x, D.pieceOf x = i ∧ D.puncture x = (D.piece i).puncture p
  pieceOf_act : ∀ x, D.pieceOf (D.act x) = D.next (D.pieceOf x)
  puncture_act :
    ∀ x, D.puncture (D.act x) = (D.piece (D.next (D.pieceOf x))).puncture ((D.map (D.pieceOf x)).1 (D.cusp x))
  /-- An end that is a puncture of the surface. -/
  of_cusp : ∀ x p, c (D.pieceOf x) ⁻¹' {D.cusp x} = {p} → D.opp x = x ∧ (D.screw x).val = 0
  /-- An end that is a side of a curve. -/
  of_side : ∀ x, ∀ γ ∈ R, c (D.pieceOf x) ⁻¹' {D.cusp x} = leftOf γ → T.HasScrew f γ (D.screw x).val ∧
    ∃ γ', T.SameCurve γ⁻¹ γ' ∧ c (D.pieceOf (D.opp x)) ⁻¹' {D.cusp (D.opp x)} = leftOf γ'

namespace Dissection.Dissects

variable {D : Dissection} {T : Triangulation} {R : Set (Perm Cusp)} {f : Perm Cusp} {c : Fin D.count → Cusp → Cusp}

/-- The list of pieces. -/
def cut (h : D.Dissects T R f c) : Cut T R := ⟨D.count, D.piece, c, h.isPiece, h.existsUnique⟩

theorem cutsInto (h : D.Dissects T R f c) : T.CutsInto R D.piece D.pieceOf D.cusp D.opp c where
  nonempty := ⟨⟨0, h.cut.count_pos⟩⟩
  isPiece := h.isPiece
  exists_end i p :=
    let ⟨x, ⟨same, name⟩, _⟩ := h.existsUnique_end i p
    ⟨x, same, Triangulation.puncture_eq_iff.1 (by rw [← name, puncture, same])⟩
  eq_of_fibre x y δ hδ fibre := by
    obtain ⟨same, g, hg, -, near⟩ := h.cut.eq_of_fibre (i := D.pieceOf x) (j := D.pieceOf y) hδ fibre
    refine (h.existsUnique_end (D.pieceOf y) (D.cusp y)).unique ⟨same, ?_⟩ ⟨rfl, rfl⟩
    rw [puncture, show D.pieceOf x = D.pieceOf y from same]
    exact Triangulation.puncture_eq_iff.2 ⟨g, hg, near⟩
  of_cusp x p fibre := (h.of_cusp x p fibre).1
  of_side x γ hγ fibre := (h.of_side x γ hγ fibre).2

/-- The twist coefficient at a curve can be read off the atlas. -/
theorem twistsBy (h : D.Dissects T R f c) {g : Perm Cusp} (hg : IsLift T T g) (preserves : Preserves g R)
    {x : Fin D.ends} (ne : D.opp x ≠ x) {θ : ℚ} (twists : T.TwistsBy g (h.cutsInto.side x).1 θ) :
    h.cutsInto.atlas.TwistsBy hg.deckEquiv x θ := by
  have cuts := h.cutsInto
  -- On one side of the curve, a translation number becomes an angle.
  have restrict {x : Fin D.ends} (ne : D.opp x ≠ x) (a : T.deck) {θ : ℚ} (comm : Commute (a.1⁻¹ * g) (cuts.side x).1)
      (slides : Slides (a.1⁻¹ * g) (cuts.side x).1 θ) : ∃ u,
      cuts.atlas.Restricts cuts.atlas hg.deckEquiv (D.pieceOf x) (D.pieceOf x) u a ∧
        (D.piece (D.pieceOf x)).Turns u (D.cusp x) θ := by
    obtain ⟨-, mem, fibre, -⟩ := (cuts.side_cases x).resolve_left fun h => ne h.1
    have lift := hg.deck_mul (inv_mem a.2)
    obtain ⟨u, hu, -⟩ := (h.isPiece _).exists_induces_of_keeps lift
      ((cuts.system.preserves (inv_mem a.2)).mul preserves) fibre
      fun _ => apply_mem_leftOf_of_commute lift.preservesOrder comm
    exact ⟨u, (cuts.restricts_iff cuts hg).2 hu, ((h.isPiece _).slides_iff mem fibre lift comm hu).1 slides⟩
  -- To do the same on the far side, we move the region there to that of a chart, by `e⁻¹`.
  obtain ⟨δ, hδ, comm, left, right, hl, hr, rfl⟩ := twists
  obtain ⟨e, he⟩ := isConj_iff.1 (cuts.isConj_inv_iff.2 ⟨rfl, ne⟩)
  have side : (cuts.side (D.opp x)).1 = e.1⁻¹ * (cuts.side x).1⁻¹ * e.1⁻¹⁻¹ := by
    rw [← Subgroup.coe_inv _ (cuts.side x), ← he]
    simp [mul_assoc]
  let d : T.deck := (hg.deckEquiv e)⁻¹ * (⟨δ, hδ⟩⁻¹ * e)
  have far : d.1⁻¹ * g = e.1⁻¹ * (δ * g) * e.1⁻¹⁻¹ := by simp [d, mul_assoc]
  obtain ⟨u, hu, tu⟩ := restrict ne ⟨δ, hδ⟩⁻¹ (θ := right) (by simpa using comm) (by simpa using hr)
  obtain ⟨v, hv, tv⟩ := restrict (x := D.opp x) (by rwa [cuts.opp_opp, ne_comm]) d
    (far ▸ side ▸ comm.inv_right.conj _)
    (far ▸ side ▸ hl.conj (Triangulation.preservesOrder_of_mem (inv_mem e.2)))
  exact ⟨e, u, v, _, d, _, _, he, mul_inv_cancel_left .., hu, hv, tu, tv, by ring⟩

/-- A dissection of `f` describes its action on the fundamental group. -/
theorem describes (h : D.Dissects T R f c) : D.Describes h.cutsInto.atlas h.isLift.deckEquiv := by
  have cuts := h.cutsInto
  have restricts (i : Fin D.count) :
      ∃ a, cuts.atlas.Restricts cuts.atlas h.isLift.deckEquiv i (D.next i) (D.map i).1 a :=
    let ⟨δ, hδ, induces⟩ := h.induces i
    ⟨⟨δ, hδ⟩⁻¹, (cuts.restricts_iff cuts h.isLift).2 (by simpa using induces)⟩
  refine ⟨h.cut.count_pos, restricts, h.pieceOf_act, h.puncture_act, fun x fixed => ?_, fun x ne => ?_⟩
  · obtain ⟨p, fibre⟩ | ⟨γ, hγ, fibre⟩ := (h.isPiece (D.pieceOf x)).fibre (D.cusp x)
    · exact (h.of_cusp x p fibre).2
    obtain ⟨-, p, loop⟩ := (cuts.side_cases x).resolve_right fun h => h.1 fixed
    rw [← cuts.side_of_curve hγ fibre, loop] at hγ
    exact absurd (T.loop_apply_self p) ((cuts.system.isCurve _ hγ).apply_ne p)
  -- A power of `f` fixes the end `x` exactly if it fixes the oriented curve there. So both definitions of the screw
  -- number use the same power.
  have iterate (n : ℕ) : h.isLift.deckEquiv^[n] = (h.isLift.pow n).deckEquiv := by
    induction n with
    | zero => exact funext fun γ => Subtype.ext (by simp)
    | succ n ih => exact funext fun γ => Subtype.ext (by simp [ih, pow_succ, mul_assoc])
  have moved (n : ℕ) : IsConj (cuts.side ((D.act ^ n) x)) (h.isLift.deckEquiv^[n] (cuts.side x)) := by
    induction n with
    | zero => exact .refl _
    | succ n ih =>
      rw [pow_succ', Perm.mul_apply, Function.iterate_succ_apply']
      exact ((restricts _).choose_spec.isConj_side (h.pieceOf_act _)
        (by rw [← h.puncture_act, puncture, h.pieceOf_act])).trans (h.isLift.deckEquiv.toMonoidHom.map_isConj ih)
  have returns (n : ℕ) : (D.act ^ n) x = x ↔ T.SameCurve (cuts.side x).1 (f ^ n * (cuts.side x).1 * (f ^ n)⁻¹) := by
    have moved := iterate n ▸ moved n
    refine ⟨fun eq => ?_, fun ⟨δ, hδ, eq⟩ =>
      cuts.eq_of_isConj (moved.trans (isConj_iff.2 ⟨⟨δ, hδ⟩, Subtype.ext eq⟩).symm)⟩
    rw [eq] at moved
    obtain ⟨δ, eq⟩ := isConj_iff.1 moved
    exact ⟨δ, δ.2, congrArg Subtype.val eq⟩
  obtain ⟨-, mem, fibre, -⟩ := (cuts.side_cases x).resolve_left fun h => ne h.1
  obtain ⟨q, least, twists⟩ := (h.of_side x _ mem fibre).1
  exact ⟨q, by simpa only [returns] using least, iterate q ▸ h.twistsBy _ (h.preserves.pow q) ne twists⟩

theorem valid (h : D.Dissects T R f c) : D.Valid := h.describes.valid

theorem restricts_iterate (h : D.Dissects T R f c) (i : Fin D.count) :
    ∀ n, h.cut.Restricts h.cut (f ^ n) i ((D.next ^ n) i) (D.iterate i n).1
  | 0 => .one
  | n + 1 => by
    rw [pow_succ', pow_succ']
    exact Cut.Restricts.mul (C' := h.cut) h.isLift ⟨h.valid.isLift _, h.induces _⟩ (h.restricts_iterate i n)

theorem isReturnMap (h : D.Dissects T R f c) (i : Fin D.count) : T.IsReturnMap f (c i) (D.firstReturn i).1 :=
  ⟨_, D.period_pos i, by simpa only [cut, D.next_pow_period, firstReturn] using (h.restricts_iterate i (D.period i)).2⟩

/-- Every puncture of the surface is an end. -/
theorem vertices_le (h : D.Dissects T R f c) : T.vertices ≤ (Finset.univ.filter fun x => D.opp x = x).card := by
  have cuts := h.cutsInto
  choose x a fixed loop using cuts.exists_side_eq_loop
  rw [← T.ncard_range_puncture, ← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard_of_injOn (fun n => x (Function.invFun T.puncture n)) (by simp [fixed])
    fun m hm n hn eq => ?_
  rw [← Function.invFun_eq hm, ← Function.invFun_eq hn]
  dsimp only at eq
  generalize Function.invFun T.puncture m = p, Function.invFun T.puncture n = q at eq
  refine Triangulation.puncture_eq_iff.2 ⟨_, (a q * (a p)⁻¹).2, T.loop_injective ?_⟩
  rw [Triangulation.loop_deck_apply (a q * (a p)⁻¹).2, ← loop, ← loop, eq]
  simp [mul_assoc]

/-- The dual graph has first Betti number at most the genus. -/
theorem betti (h : D.Dissects T R f c) :
    (Finset.univ.filter fun x => D.opp x ≠ x).card + 2 ≤ 2 * (D.count + T.genus) :=
  h.valid.betti h.cut.sum_size h.vertices_le

/-- The pieces of the canonical reduction system are periodic or pseudo-Anosov, and their graph has at most as many
independent cycles as the surface has handles. -/
theorem isCanonical (h : D.Dissects T (T.crs f) f c) : D.IsCanonical T.genus :=
  ⟨h.valid, fun i => (Triangulation.isReduction_crs h.isLift).types _ _ _ (h.isPiece i) (h.isReturnMap i), h.betti⟩

end Dissection.Dissects

end MappingClasses
