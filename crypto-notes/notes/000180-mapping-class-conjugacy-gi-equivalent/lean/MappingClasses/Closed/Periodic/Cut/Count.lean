import MappingClasses.Closed.Periodic.Cut.Centres
import MappingClasses.Closed.Pieces.Criterion

/-!
# Centres add up under cutting

Cut the closed surface along a curve system that a periodic class preserves. Every centre lies in exactly one cell
(`Cut/Cells`), and up to the fundamental group the cells are the pieces and the curves. So we can add up the counts of
`Cut/Centres`.
-/

noncomputable section

namespace MappingClasses

open Equiv Triangulation Lines

variable {T : Triangulation} {W : Set T.Circle} {f : Perm Cusp} {D : Dissection} {q : ℕ}

section

variable [T.IsClosed] {hf : IsLift T T f} {C : ClosedCut T W D.piece D.pieceOf D.cusp D.opp}
  (h : D.Describes C.atlas hf.onPi)
include h

/-- Some lift of the class moves the walls of a piece as the restriction moves its cusps. -/
private theorem exists_covers (i : Fin D.count) :
    ∃ ψ, Covers T f ψ ∧ ∀ p, ψ (C.wall i p) = C.wall (D.next i) ((D.map i).1 p) := by
  obtain ⟨c, r⟩ := h.restricts i
  refine ⟨_, Covers.act.mul (inv_mem c.2), fun p => Perm.inv_eq_iff_eq.2 ?_⟩
  have eq := r.eq _ ((D.piece i).loop_mem p)
  rw [← r.isLift.loop_apply] at eq
  rw [(Circle.conj_push_eq_iff (C.chart_loop ..) (hf.onPi_push_wall (C.chart_loop ..))).1 eq.symm, act_eq_circle hf]

/-- The number of centres in a piece. -/
private theorem centresIn_piece (period : HasPeriod T f q) (i : Fin D.count) :
    Finite (centresIn T f (Set.range (C.wall i))) ∧ Nat.card (centresIn T f (Set.range (C.wall i))) =
      if D.next i = i then (D.piece i).centres (D.map i).1 1 else 0 := by
  obtain ⟨ψ, covers, walls⟩ := exists_covers h i
  split
  next fixed =>
    have lift := h.valid.isLift i
    rw [fixed] at walls lift
    obtain ⟨e⟩ := Permutes.nonempty_equiv walls period covers
    obtain ⟨F, finite, all⟩ := (Permutes.isPeriodic walls period covers).exists_finite_torsion lift
    have : Finite ((D.piece i).conjClass '' (D.piece i).rotationLifts (D.map i).1 1) := by
      refine ((finite.image (D.piece i).conjClass).subset ?_).to_subtype
      rintro _ ⟨v, ⟨same, n, r⟩, rfl⟩
      obtain ⟨δ, hδ, mem⟩ := all v ((mem_overgroup lift).2 ⟨1, same⟩)
        (isOfFinOrder_iff_pow_eq_one.2 ⟨n, Nat.zero_lt_of_lt r.two_le, r.pow_eq_one⟩)
      exact ⟨_, mem, (conjClass_eq_iff.2 ⟨δ, hδ, rfl⟩).symm⟩
    exact ⟨.of_equiv _ e.symm, by rw [Nat.card_congr e, centres_eq_ncard, Nat.card_coe_set_eq]⟩
  next moved =>
    rw [Set.eq_empty_of_forall_notMem (s := centresIn T f _)]
    · exact ⟨inferInstance, by simp⟩
    rintro _ ⟨χ, ⟨hχ, keeps⟩, -⟩
    obtain ⟨p, eq⟩ := keeps ⟨⊤, rfl⟩
    exact moved (C.exists_chart_eq ((mem_rotations_one.1 hχ).1.div_mem covers)
      ((congrArg χ (Perm.inv_eq_iff_eq.2 (walls ⊤).symm)).trans eq.symm)).1

/-- The number of centres on a curve. -/
private theorem centresIn_curve (period : HasPeriod T f q) (x : Fin D.ends) :
    Finite (centresIn T f {C.wallOf x, (C.wallOf x).rev}) ∧
      Nat.card (centresIn T f {C.wallOf x, (C.wallOf x).rev}) = if D.act x = D.opp x then 2 else 0 := by
  have moves : (C.wallOf (D.act x)).SameCurve (T.act f (C.wallOf x)) := act_eq_circle hf ▸
    (Circle.isConj_iff_sameCurve (C.chart_loop ..) (hf.onPi_push_wall (C.chart_loop ..))).1 (h.isConj_side x)
  split
  next reversed =>
    obtain ⟨b, hb, eq⟩ := (reversed ▸ moves).symm.trans (C.sameCurve_opp x)
    have two := ncard_centresIn_pair (w := C.wallOf x) period (Covers.act.mul hb) eq.symm
    rw [← Nat.card_coe_set_eq] at two
    exact ⟨Nat.finite_of_card_ne_zero (by omega), two⟩
  next ne =>
    rw [Set.eq_empty_of_forall_notMem (s := centresIn T f _)]
    · exact ⟨inferInstance, by simp⟩
    intro c mem
    obtain ⟨ψ, covers, reverses, -⟩ := exists_of_mem_centresIn_pair hf mem
    exact ne (C.eq_of_sameCurve ((moves.trans ⟨_, covers, reverses.symm.trans (by simp)⟩).trans
      (C.sameCurve_opp x).symm))

omit h

variable (C) in
/-- One cell over each piece and each curve. -/
private def cell : Fin D.count ⊕ {x // x < D.opp x} → Set T.Circle
  | .inl i => Set.range (C.wall i)
  | .inr x => {C.wallOf x.1, (C.wallOf x.1).rev}

/-- A centre lies in at most one of these cells. -/
private theorem eq_of_mem_centresIn (hf : IsLift T T f) {k l c} (hk : c ∈ centresIn T f (cell C k))
    (hl : c ∈ centresIn T f (cell C l)) : k = l := by
  have bounds : ∀ k, BoundsCell W (cell C k) := Sum.rec (fun i => boundsCell_of_boundsRegion (C.boundsRegion i))
    fun _ => boundsCell_pair C.system (C.wall_mem ..)
  have maps {k l} : c ∈ centresIn T f (cell C k) → c ∈ centresIn T f (cell C l) →
      ∃ b ∈ T.pi, Set.MapsTo b (cell C k) (cell C l) := fun ⟨ψ, hψ, eq⟩ ⟨χ, hχ, eq'⟩ => by
    obtain ⟨b, hb, rfl⟩ := centre_eq_centre_iff.1 (eq.trans eq'.symm)
    exact ⟨b, hb, (bounds k).mapsTo (bounds l) C.system hf hb hψ.2 hχ.1 hχ.2⟩
  have mixed {x i} : ¬ ∃ b ∈ T.pi, Set.MapsTo b (cell C (.inr x)) (cell C (.inl i)) := fun ⟨b, hb, maps⟩ => by
    obtain ⟨⟨p, hp⟩, r, hr⟩ := And.intro (maps (.inl rfl)) (maps (.inr rfl))
    rw [← Circle.rev_apply (pi_le_mod hb), ← hp] at hr
    exact (C.facing (i := i) (by rintro rfl; exact Circle.rev_ne _ hr.symm : p ≠ r)).1.ne₁₂ hr.symm
  obtain ⟨b, hb, into⟩ := maps hk hl
  rcases k with i | x <;> rcases l with j | y
  · obtain ⟨p, eq⟩ := into ⟨⊤, rfl⟩
    rw [(C.exists_chart_eq hb eq.symm).1]
  · exact (mixed (maps hl hk)).elim
  · exact (mixed (maps hk hl)).elim
  obtain eq | eq := into (.inl rfl)
  · rw [Subtype.ext (C.eq_of_sameCurve ⟨b, hb, eq.symm⟩)]
  · have eq : x.1 = D.opp y.1 := C.eq_of_sameCurve (.trans ⟨b, hb, Eq.symm eq⟩ (C.sameCurve_opp y.1).symm)
    exact (lt_asymm y.2 (by simpa only [eq, C.opp_opp] using x.2)).elim

/-- Every centre lies in one of them. -/
private theorem exists_mem_centresIn (hf : IsLift T T f) (invariant : ∀ x, T.act f x ∈ W ↔ x ∈ W) {ψ : Perm T.Circle}
    (hψ : ψ ∈ T.rotations f 1) : ∃ k, T.centre ψ ∈ centresIn T f (cell C k) := by
  obtain ⟨covers, n, r⟩ := mem_rotations_one.1 hψ
  have few : FewCurves W := ⟨Finset.univ.image C.wallOf, Set.ext fun w => by
    simpa using Iff.intro
      (fun hw => (C.existsUnique w hw).exists.imp (q := fun x => w ∈ (C.wallOf x).walls) fun _ => (·.mem_walls))
      fun ⟨_, mem⟩ => C.system.walls_subset (C.wall_mem ..) mem⟩
  obtain ⟨v, hv, found⟩ := reverses_or_nearest r (covers.mem_mod hf) C.system few
    (fun x => by simpa [invariant] using C.system.apply_mem_iff ⟨_, covers⟩ (T.act f x)) C.point_mem
  obtain ⟨x, same, -⟩ := C.existsUnique v hv
  obtain reverses | keeps := found
  · have curve {x v} (lt : x < D.opp x) (same : (C.wallOf x).SameCurve v) (reverses : ψ v = v.rev) :
        T.centre ψ ∈ centresIn T f (cell C (.inr ⟨x, lt⟩)) := by
      obtain ⟨b, hb, eq⟩ := same
      refine centre_mem_centresIn hf hψ hb ?_
      rw [cell, Set.image_pair, ← Circle.rev_apply (pi_le_mod hb), ← eq]
      rintro _ (rfl | rfl) <;> simp [← Circle.rev_apply (covers.mem_mod hf), reverses]
    obtain lt | lt := lt_or_gt_of_ne (C.opp_ne x)
    · exact ⟨_, curve (lt.trans_eq (C.opp_opp x).symm) ((C.sameCurve_opp x).trans same.rev)
        (by rw [← Circle.rev_apply (covers.mem_mod hf), reverses])⟩
    · exact ⟨_, curve lt same reverses⟩
  · obtain ⟨b, hb, eq⟩ := same
    exact ⟨.inl (D.pieceOf x), centre_mem_centresIn hf hψ hb <| keeps _ ((C.boundsRegion _).image
      (preservesOrder_of_mem_mod (pi_le_mod hb)) (Circle.rev_apply (pi_le_mod hb)) (C.system.apply_mem_iff ⟨b, hb⟩))
      ⟨_, ⟨_, rfl⟩, eq.symm⟩⟩

end

namespace Dissection.ClosedDissects

/-- A periodic class is periodic on each piece that it preserves. -/
theorem isPeriodic (h : D.ClosedDissects T W f) (period : HasPeriod T f q) {i : Fin D.count} (fixed : D.next i = i) :
    (D.piece i).IsPeriodic (D.map i).1 := by
  obtain ⟨_, _, C, h⟩ := h
  obtain ⟨ψ, covers, walls⟩ := exists_covers h i
  rw [fixed] at walls
  exact Permutes.isPeriodic walls period covers

/-- The centres are those of the pieces that stay in place, and two on each curve that is reversed. -/
theorem closedCentres_eq (h : D.ClosedDissects T W f) (period : HasPeriod T f q)
    (invariant : ∀ x, T.act f x ∈ W ↔ x ∈ W) :
    T.closedCentres f 1 = (∑ i, if D.next i = i then (D.piece i).centres (D.map i).1 1 else 0) +
      ∑ x, if x < D.opp x ∧ D.act x = D.opp x then 2 else 0 := by
  obtain ⟨_, hf, C, h⟩ := h
  have : ∀ k, Finite (centresIn T f (cell C k)) :=
    Sum.rec (fun i => (centresIn_piece h period i).1) fun x => (centresIn_curve h period x.1).1
  have count := Nat.card_eq_of_bijective (α := Σ k, centresIn T f (cell C k)) (β := T.centre '' T.rotations f 1)
    (fun c => ⟨c.2.1, c.2.2.imp fun _ => .imp_left And.left⟩) ⟨?_, ?_⟩
  · rw [closedCentres, ← Nat.card_coe_set_eq, ← count, Nat.card_sigma, Fintype.sum_sum_type]
    simp only [cell, (centresIn_piece h period _).2, (centresIn_curve h period _).2, ite_and]
    rw [← Finset.sum_filter (fun x => x < D.opp x), Finset.sum_subtype (p := fun x => x < D.opp x) _ (by simp)]
  · rintro ⟨k, c, hk⟩ ⟨l, _, hl⟩ ⟨⟩
    obtain rfl := eq_of_mem_centresIn hf hk hl
    rfl
  · rintro ⟨_, ψ, hψ, rfl⟩
    obtain ⟨k, mem⟩ := exists_mem_centresIn (C := C) hf invariant hψ
    exact ⟨⟨k, _, mem⟩, rfl⟩

end Dissection.ClosedDissects

end MappingClasses
