import MappingClasses.Arcs.Basic

/-!
# Intersection numbers of arcs

Geodesics are in minimal position (Fact 6.1(a)), so we can define the intersection number of two arcs as the number of
lifts of one that cross a fixed lift of the other. It is finite because a chord passes through finitely many triangles.
It is symmetric, classes preserve it, and the normal coordinates of an arc are its intersection numbers with the edges.
-/

noncomputable section

namespace MappingClasses

open Equiv

/-- If finitely many chords of `E` cross each edge, then finitely many cross any chord. -/
theorem finite_linked_of_farey {E : Set Chord} (h : ∀ x y, Farey x y → {w ∈ E | Linked x y w.1 w.2}.Finite)
    (c d : Cusp) : {w ∈ E | Linked c d w.1 w.2}.Finite := by
  -- Finitely many chords lie between an edge and a cusp on its left.
  let between (x y d : Cusp) (u v : Cusp) : Prop := Beyond x y u v ∧ Ccw u v d
  have half (d x y : Cusp) (edge : Farey x y) (left : Ccw x y d) :
      {w ∈ E | between x y d w.1 w.2 ∨ between x y d w.2 w.1}.Finite := by
    have step {x y z : Cusp} (t : FareyTriangle x y z) {P : Cusp → Cusp → Prop}
        (rest : {w ∈ E | P w.1 w.2 ∨ P w.2 w.1}.Finite)
        (cases : ∀ u v, between x y d u v → u = x ∧ v = y ∨ Linked y z u v ∨ Linked z x u v ∨ P u v) :
        {w ∈ E | between x y d w.1 w.2 ∨ between x y d w.2 w.1}.Finite := by
      refine ((Set.toFinite {(x, y), (y, x)}).union
        ((h y z t.rotate.farey).union ((h z x t.rotate.rotate.farey).union rest))).subset ?_
      rintro ⟨u, v⟩ ⟨mem, k | k⟩
      · exact (cases u v k).imp (by simp +contextual) (.imp (⟨mem, ·⟩) (.imp (⟨mem, ·⟩) (⟨mem, .inl ·⟩)))
      · exact (cases v u k).imp (by simp +contextual)
          (.imp (⟨mem, ·.swap_right⟩) (.imp (⟨mem, ·.swap_right⟩) (⟨mem, .inr ·⟩)))
    refine edge.induction_towards (b := d)
      (P := fun x y => {w ∈ E | between x y d w.1 w.2 ∨ between x y d w.2 w.1}.Finite)
      (fun x y t => step t (P := fun _ _ => False) (by simp) ?_) (fun x y z t side ih => step t ih ?_)
      (fun x y z t side ih => step t ih ?_) left
    all_goals intro u v; simp only [between]
    exacts [by by_picture [t.ccw], by by_picture [t.ccw, side], by by_picture [t.ccw, side]]
  -- A chord that crosses `cd` crosses the first edge on the way from `c` to `d`, or lies between that edge and an end.
  obtain rfl | ne := eq_or_ne c d
  · exact Set.finite_empty.subset fun w hw => hw.2.ne_left rfl
  by_cases edge : Farey c d
  · exact h c d edge
  obtain ⟨⟨x, y⟩, t, left⟩ := exists_first_edge ne edge
  dsimp only at t left
  refine ((h y x t.farey).union ((half d x y t.farey.symm left).union (half c y x t.farey t.ccw))).subset ?_
  rintro ⟨u, v⟩ ⟨mem, (linked : Linked c d u v)⟩
  simp only [Set.mem_union, Set.mem_ofPred_eq, mem, true_and, between]
  by_picture [t.ccw, left, linked]

namespace Triangulation

/-- The crossings of two arcs, each named by the deck transformation that moves the chord `b` across `a`. -/
def crossers (T : Triangulation) (a b : Chord) : Set (Perm Cusp) := {γ | γ ∈ T.deck ∧ Linked a.1 a.2 (γ b.1) (γ b.2)}

/-- The geometric intersection number of two arcs. -/
def arcInter (T : Triangulation) (a b : Chord) : ℕ := (T.crossers a b).ncard

variable {T T' : Triangulation} {φ γ : Perm Cusp} {a b c a' b' : Chord} {x y u v : Cusp} {e : Fin T.size}

theorem inv_mem_crossers (h : γ ∈ T.crossers a b) : γ⁻¹ ∈ T.crossers b a :=
  ⟨inv_mem h.1, by simpa using (preservesOrder_of_mem (inv_mem h.1)).linked h.2.symm⟩

theorem image_inv_crossers : (·⁻¹) '' T.crossers a b = T.crossers b a :=
  Set.Subset.antisymm (Set.image_subset_iff.2 fun _ => inv_mem_crossers) fun γ h => ⟨γ⁻¹, inv_mem_crossers h, inv_inv γ⟩

theorem injOn_crossers : Set.InjOn (· • b) (T.crossers a b) := fun γ hγ _ hδ =>
  T.injOn_smul_chord (fun eq => hγ.2.ne_right (congrArg γ eq)) hγ.1 hδ.1

/-- The crossings correspond to the lifts of `b` that cross the chord `a`. -/
theorem image_smul_crossers : (· • b) '' T.crossers a b = {w | T.SameArc b w ∧ Linked a.1 a.2 w.1 w.2} := by
  refine Set.Subset.antisymm (Set.image_subset_iff.2 fun γ h => ⟨sameArc_smul h.1 b, h.2⟩) fun w h => ?_
  obtain ⟨γ, mem, rfl⟩ := sameArc_iff.1 h.1
  exact ⟨γ, ⟨mem, h.2⟩, rfl⟩

theorem arcInter_eq_ncard : T.arcInter a b = {w | T.SameArc b w ∧ Linked a.1 a.2 w.1 w.2}.ncard := by
  rw [← image_smul_crossers, injOn_crossers.ncard_image, arcInter]

theorem finite_sameArc_linked (T : Triangulation) (b : Chord) (x y : Cusp) :
    {w | T.SameArc b w ∧ Linked x y w.1 w.2}.Finite := by
  refine finite_linked_of_farey (E := {w | T.SameArc b w}) (fun u v edge => ?_) x y
  have : (T.crossers b (u, v)).Finite := .of_finite_image
    (image_smul_crossers ▸ (finite_farey_linked b.1 b.2).subset fun w h => ⟨h.1.farey edge, h.2⟩) injOn_crossers
  have := (this.image (·⁻¹)).image (· • b)
  rwa [image_inv_crossers, image_smul_crossers] at this

/-- Any two arcs, simple or not, cross finitely often. -/
theorem finite_crossers (T : Triangulation) (a b : Chord) : (T.crossers a b).Finite :=
  .of_finite_image (image_smul_crossers ▸ T.finite_sameArc_linked b a.1 a.2) injOn_crossers

theorem arcInter_comm (T : Triangulation) (a b : Chord) : T.arcInter a b = T.arcInter b a := by
  rw [arcInter, ← image_inv_crossers, Set.ncard_image_of_injective _ inv_injective, arcInter]

theorem arcInter_swap_right : T.arcInter a b.swap = T.arcInter a b :=
  congrArg Set.ncard (Set.ext fun _ => and_congr_right fun _ => linked_swap_right)

theorem arcInter_eq_zero : T.arcInter a b = 0 ↔ T.Apart a b := by
  rw [arcInter, Set.ncard_eq_zero (T.finite_crossers a b), Set.eq_empty_iff_forall_notMem]
  exact forall_congr' fun _ => not_and

theorem arcInter_congr (ha : T.SameArc a a') (hb : T.SameArc b b') : T.arcInter a b = T.arcInter a' b' := by
  have right {a b b'} (h : T.SameArc b b') : T.arcInter a b = T.arcInter a b' := by
    rw [arcInter_eq_ncard, arcInter_eq_ncard]
    exact congrArg Set.ncard (Set.ext fun _ => and_congr_left fun _ => ⟨h.symm.trans, h.trans⟩)
  rw [right hb, arcInter_comm, right ha, arcInter_comm]

/-- Classes preserve intersection numbers (Fact 6.1(b)). -/
theorem arcInter_smul (hφ : IsLift T T' φ) : T'.arcInter (φ • a) (φ • b) = T.arcInter a b := by
  rw [arcInter_eq_ncard, arcInter_eq_ncard,
    ← Set.ncard_preimage_of_injective_subset_range (MulAction.injective φ) fun w _ => MulAction.surjective φ w]
  exact congrArg Set.ncard (Set.ext fun _ => and_congr (sameArc_smul_iff hφ) hφ.linked_iff)

/-- The normal coordinates of an arc are its intersection numbers with the edges. -/
theorem crossings_eq_arcInter (h : T.Over u v e) (x y : Cusp) : T.crossings x y e = T.arcInter (x, y) (u, v) := by
  rw [arcInter_eq_ncard]
  exact congrArg Set.ncard (Set.ext fun _ => and_congr_left fun _ =>
    ⟨h.exists_deck, fun ⟨_, mem, h₁, h₂⟩ => h₁ ▸ h₂ ▸ h.map mem⟩)

/-- The normal coordinates add up to twice the weight, since each edge is counted in both directions. -/
theorem sum_crossings (T : Triangulation) (x y : Cusp) : ∑ e, T.crossings x y e = 2 * weight x y := by
  classical
  rw [← ncard_farey_linked, Set.ncard_eq_toFinset_card _ (finite_farey_linked x y),
    Finset.card_eq_sum_card_fiberwise (f := fun w : Chord => T.under w.1 w.2) (t := Finset.univ) fun _ _ => by simp]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← Set.ncard_coe_finset]
  exact congrArg Set.ncard (Set.ext fun w => by simp [over_iff, and_right_comm])

/-- The lifts of an arc in both directions cross a chord twice as often as the lifts in one direction. -/
theorem ncard_arcs_linked (ne : a.1 ≠ a.2) (x y : Cusp) :
    {w ∈ T.arcs {a} | Linked x y w.1 w.2}.ncard = 2 * T.arcInter (x, y) a := by
  rw [two_mul]
  nth_rw 2 [← arcInter_swap_right]
  rw [arcInter_eq_ncard, arcInter_eq_ncard, ← Set.ncard_union_eq
    (Set.disjoint_left.2 fun w h h' => not_sameArc_swap ne (h.1.trans h'.1.symm))
    (T.finite_sameArc_linked ..) (T.finite_sameArc_linked ..)]
  exact congrArg Set.ncard (Set.ext fun w => by simp [arcs, or_and_right])

/-- A chord crosses finitely many lifts of finitely many arcs. -/
theorem finite_arcs_linked {A : Set Chord} (h : A.Finite) (x y : Cusp) : {w ∈ T.arcs A | Linked x y w.1 w.2}.Finite :=
  (h.biUnion fun a _ => (T.finite_sameArc_linked a x y).union (T.finite_sameArc_linked a.swap x y)).subset
    fun _ ⟨⟨_, ha, same⟩, linked⟩ => Set.mem_biUnion ha (same.imp (⟨·, linked⟩) (⟨·, linked⟩))

end Triangulation

end MappingClasses
