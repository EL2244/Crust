import MappingClasses.Arcs.Systems
import MappingClasses.Tracing.Sides

/-!
# Coordinates determine arcs and classes

Sections 6.1 and 6.2 state that a simple arc and a class are determined by their coordinates, and here is the proof. We
use the words of `Tracing/Positions`: the *strands* are the lifts of the arc, and the *position* of a strand on an edge
is the number of strands that cross the edge before it.

Two simple arcs with the same coordinates have lifts that begin in the same corner of a triangle, and cross the opposite
side at the same position. The numbers of crossings tell how many strands cut off each corner of a triangle. So the two
lifts take the same turn in every triangle, keep equal positions, and end together. A class is determined by the images
of the edges.
-/

noncomputable section

namespace MappingClasses

open Equiv

variable {T T' : Triangulation} {φ ψ γ : Perm Cusp} {a b : Chord} {u v x y x' y' z : Cusp} {e : Fin T.size}

namespace Triangulation

open Strand

theorem arcCode_eq_arcCode : T.arcCode x y = T.arcCode x' y' ↔ ∀ e, T.crossings x y e = T.crossings x' y' e ∧
    (T.Begins x y e ↔ T.Begins x' y' e) ∧ (T.EndsNearer x y e ↔ T.EndsNearer x' y' e) := by
  simp [arcCode, List.ofFn_inj, funext_iff]

theorem Begins.deck (h : T.Begins x y e) (hγ : γ ∈ T.deck) : T.Begins (γ x) (γ y) e :=
  let ⟨v, u, above, t, inside⟩ := h
  ⟨γ v, γ u, above.map hγ, t.map (deck_le_modular hγ), inside.imp (congrArg γ) (ccw_apply_iff hγ).2⟩

theorem EndsNearer.deck (h : T.EndsNearer x y e) (hγ : γ ∈ T.deck) : T.EndsNearer (γ x) (γ y) e :=
  let ⟨v, u, above, t, inside, δ, hδ, eq, nearer⟩ := h
  ⟨γ v, γ u, above.map hγ, t.map (deck_le_modular hγ), (ccw_apply_iff hγ).2 inside, γ * δ * γ⁻¹,
    (IsLift.of_mem hγ).conj_mem hδ, by simp [eq], by simpa [ccw_apply_iff hγ] using nearer⟩

/-- The coordinates of an arc do not depend on the lift. -/
theorem SameArc.arcCode_eq (h : T.SameArc a b) : T.arcCode a.1 a.2 = T.arcCode b.1 b.2 := by
  have ends {a b : Chord} (e) : T.SameArc a b →
      (T.Begins a.1 a.2 e → T.Begins b.1 b.2 e) ∧ (T.EndsNearer a.1 a.2 e → T.EndsNearer b.1 b.2 e) :=
    fun ⟨γ, hγ, h₁, h₂⟩ => h₁ ▸ h₂ ▸ ⟨(·.deck hγ), (·.deck hγ)⟩
  refine arcCode_eq_arcCode.2 fun e => ⟨?_, ⟨(ends e h).1, (ends e h.symm).1⟩, (ends e h).2, (ends e h.symm).2⟩
  simp only [crossings_eq_arcInter (T.over_liftEdge e)]
  exact arcInter_congr h (.refl _)

/-! ## The first crossing -/

/-- Only one lift of an oriented arc begins in a given corner. -/
private theorem eq_of_same_corner (t : FareyTriangle x v u) (same : T.SameArc (x, y) (x, z)) (hy : Ccw v y u)
    (hz : Ccw v z u) : y = z := by
  obtain ⟨γ, hγ, (fixed : γ x = x), (rfl : γ y = z)⟩ := same
  have copy : FareyTriangle x (γ v) (γ u) := fixed ▸ t.map (deck_le_modular hγ)
  have : γ v = v := by
    by_picture [t.ccw, copy.ccw, t.rotate.farey.not_linked copy.farey, copy.rotate.farey.not_linked t.farey, hz,
      (ccw_apply_iff hγ).2 hy]
  rw [eq_one_of_mem_deck hγ t.farey.ne fixed this, Perm.one_apply]

/-- The strands before the first one that ends at `x` are those that cut off the corner. -/
private theorem position_eq_corner {F : Set (Cusp → ℤ)} {s : Cusp → ℤ} (h : T.IsSideFamily F) (hs : s ∈ across F u v)
    (zero : s x = 0) (first : ∀ t ∈ across F u v, t x = 0 → s ≤ t) : position F s u v = corner F u v x := by
  refine congrArg Set.ncard (Set.ext fun t => and_congr_right fun ht =>
    ⟨fun lt => ?_, fun turns => h.lt_of_apply_lt (z := x) ht hs (by omega)⟩)
  have le : t x ≤ s x := lt.le x
  have := mt (first t ht) lt.not_ge
  have := h.range t ht.1 x
  omega

/-- The position at which an arc crosses its first edge, counted from one end of the edge or from the other. -/
private theorem first_position (h : T.IsArc (x, y)) (above : T.Over x v e) (t : FareyTriangle x v u) (hy : Ccw v y u)
    (hs : ofChord (x, y) ∈ across (T.arcSides {(x, y)}) u v) :
    (T.EndsNearer x y e → position (T.arcSides {(x, y)}) (ofChord (x, y)) u v = corner (T.arcSides {(x, y)}) u v x) ∧
    (¬ T.EndsNearer x y e →
      position (T.arcSides {(x, y)}) (-ofChord (x, y)) v u = corner (T.arcSides {(x, y)}) v u x) := by
  have family := h.isArcSystem.isSideFamily (Set.finite_singleton _)
  have zero : ofChord (x, y) x = 0 := by simp [ofChord_eq_zero]
  -- A strand that ends in this corner is one of the two ends of the arc.
  have ends {s} (hs : s ∈ across (T.arcSides {(x, y)}) u v) (zero : s x = 0) :
      s = ofChord (x, y) ∨ ∃ z, s = ofChord (x, z) ∧ Ccw v z u ∧ T.SameArc (y, x) (x, z) := by
    obtain ⟨⟨⟨w, z⟩, ⟨_, rfl, same⟩, rfl⟩, left, right⟩ := hs
    obtain ⟨rfl, hz⟩ : w = x ∧ Ccw v z u := by
      simp only [ofChord_eq_one, ofChord_eq_neg_one, ofChord_eq_zero] at left right zero
      by_picture [t.ccw, left, right, zero]
    exact same.imp (fun same => by rw [eq_of_same_corner t same hy hz]) fun same => ⟨z, rfl, hz, same⟩
  constructor
  · rintro ⟨v', u', above', t', hy', γ, hγ, eq, nearer⟩
    obtain rfl : v' = v := by
      by_picture [t.ccw, t'.ccw, t.rotate.farey.not_linked t'.farey, t'.rotate.farey.not_linked t.farey, hy, hy']
    refine position_eq_corner family hs zero fun s hs zero => ?_
    obtain rfl | ⟨z, rfl, hz, same⟩ := ends hs zero
    · exact le_rfl
    obtain rfl := eq_of_same_corner t (same.symm.trans (c := (x, γ x)) ⟨γ, hγ, eq, rfl⟩) hz (nearer.trans hy)
    exact ofChord_le h.ne (show Beyond x (γ x) x y by by_picture [t.ccw, hy, nearer])
  · refine fun farther => position_eq_corner family (family.neg_mem_across.2 hs) (by simpa using zero)
      fun s hs zero => ?_
    suffices -s ≤ ofChord (x, y) from fun w => neg_le.1 (this w)
    obtain eq | ⟨z, eq, hz, γ, hγ, h₁, (rfl : γ x = z)⟩ := ends (family.neg_mem_across.2 hs) (by simpa using zero)
    · exact eq.le
    have : ¬ Ccw v (γ x) y := fun nearer => farther ⟨v, u, above, t, hy, γ, hγ, h₁, nearer⟩
    exact eq ▸ ofChord_le (show x ≠ γ x by by_picture [t.ccw, hz])
      (show Beyond x y x (γ x) by by_picture [t.ccw, hy, hz, this])

/-! ## Following two strands -/

/-- In two systems with the same numbers of crossings, strands at the same position lead to the same cusp. -/
private theorem apply_eq_zero_of_position_eq {F F' : Set (Cusp → ℤ)} {s' : Cusp → ℤ} (h : T.IsSideFamily F)
    (h' : T.IsSideFamily F') (counts : ∀ {u v}, Farey u v → (across F u v).ncard = (across F' u v).ncard)
    (edge : Farey u v) (left : Ccw u v y) : ofChord (x, y) ∈ across F u v → s' ∈ across F' u v →
      position F (ofChord (x, y)) u v = position F' s' u v → s' y = 0 := by
  have reverse {s s' u v} (edge : Farey u v) (hs : s ∈ across F u v) (hs' : s' ∈ across F' u v) :
      position F (-s) v u = position F' (-s') v u ↔ position F s u v = position F' s' u v := by
    have := h.position_add_position_neg hs
    have := h'.position_add_position_neg hs'
    have := counts edge
    omega
  -- The position and the three counts decide on which side of a strand the apex lies.
  have turn {s s' u v w} (uv : Farey u v) (vw : Farey v w) (wu : Farey w u) (hs : s ∈ across F u v)
      (hs' : s' ∈ across F' u v) (same : position F s u v = position F' s' u v) : s w = -1 ↔ s' w = -1 := by
    rw [← h.position_lt_corner_iff hs, ← h'.position_lt_corner_iff hs', same, h.corner_eq, h'.corner_eq, counts uv,
      counts vw, counts wu]
  have side {s u v w} (t : FareyTriangle u v w) (hs : s ∈ across F u v) (hs' : s' ∈ across F' u v)
      (same : position F s u v = position F' s' u v) : s' w = s w := by
    have h₁ := turn t.1 t.2.1 t.2.2.1 hs hs' same
    have h₂ : -s w = -1 ↔ -s' w = -1 := turn t.1.symm t.2.2.1.symm t.2.1.symm (h.neg_mem_across.2 hs)
      (h'.neg_mem_across.2 hs') ((reverse t.1 hs hs').2 same)
    have := h.range s hs.1 w
    have := h'.range s' hs'.1 w
    omega
  -- Walk towards `y`. A turn keeps the position, if that is counted from the corner about which we turn.
  refine edge.induction_towards (b := y) (P := fun u v => ofChord (x, y) ∈ across F u v → s' ∈ across F' u v →
    position F (ofChord (x, y)) u v = position F' s' u v → s' y = 0) ?_ ?_ ?_ left
  · exact fun u v t hs hs' same => by simp [side t hs hs' same, ofChord_eq_zero]
  · intro u v w t beyond ih hs hs' same
    have turns : ofChord (x, y) w = -1 := ofChord_eq_neg_one.2 <| show Ccw y x w by
      by_picture [t.ccw, beyond, show Ccw y x v from ofChord_eq_neg_one.1 hs.2.2]
    have turns' := (side t hs hs' same).trans turns
    exact ih ⟨hs.1, hs.2.1, turns⟩ ⟨hs'.1, hs'.2.1, turns'⟩
      (by rw [h.position_turn hs turns, h'.position_turn hs' turns', same])
  · intro u v w t beyond ih hs hs' same
    have turns : ofChord (x, y) w = 1 := ofChord_eq_one.2 <| show Ccw x y w by
      by_picture [t.ccw, beyond, show Ccw x y u from ofChord_eq_one.1 hs.2.1]
    have turns' := (side t hs hs' same).trans turns
    have next : ofChord (x, y) ∈ across F w v := ⟨hs.1, turns, hs.2.2⟩
    have next' : s' ∈ across F' w v := ⟨hs'.1, turns', hs'.2.2⟩
    refine ih next next' ((reverse t.2.1.symm next next').1 ?_)
    rw [h.position_turn (h.neg_mem_across.2 hs) (congrArg (-·) turns),
      h'.position_turn (h'.neg_mem_across.2 hs') (congrArg (-·) turns'), reverse t.1 hs hs', same]

/-- Two lifts with the same coordinates that begin inside the same corner end at the same cusp. -/
private theorem eq_of_arcCode_eq (h : T.IsArc (x, y)) (h' : T.IsArc (x, y')) (eq : T.arcCode x y = T.arcCode x y')
    (above : T.Over x v e) (t : FareyTriangle x v u) (hy : Ccw v y u) (hy' : Ccw v y' u) : y = y' := by
  rw [arcCode_eq_arcCode] at eq
  have family := h.isArcSystem.isSideFamily (Set.finite_singleton _)
  have family' := h'.isArcSystem.isSideFamily (Set.finite_singleton _)
  have counts {u v} (edge : Farey u v) :
      (across (T.arcSides {(x, y)}) u v).ncard = (across (T.arcSides {(x, y')}) u v).ncard := by
    rw [← crossings_eq_ncard_across h.ne (T.over_under edge), ← crossings_eq_ncard_across h'.ne (T.over_under edge)]
    exact (eq _).1
  have mem {y} (hy : Ccw v y u) : ofChord (x, y) ∈ across (T.arcSides {(x, y)}) u v :=
    (ofChord_mem_across (subset_arcs (Set.mem_singleton _))).2
      (show Ccw x y u ∧ Ccw y x v by by_picture [t.ccw, hy])
  have stops := apply_eq_zero_of_position_eq family family' counts t.2.1.symm hy.rotate.rotate (mem hy) (mem hy') <| by
    have start := first_position h above t hy (mem hy)
    have start' := first_position h' above t hy' (mem hy')
    have := family.position_add_position_neg (mem hy)
    have := family'.position_add_position_neg (mem hy')
    have := counts t.2.1.symm
    simp only [family.corner_eq, family'.corner_eq, (eq e).2.2, counts t.1, counts t.1.symm, counts t.2.1,
      counts t.2.1.symm, counts t.2.2.1, counts t.2.2.1.symm] at start start'
    by_cases nearer : T.EndsNearer x y' e
    · exact (start.1 nearer).trans (start'.1 nearer).symm
    · have := (start.2 nearer).trans (start'.2 nearer).symm
      clear start start'
      omega
  by_picture [t.ccw, hy, hy', show ¬ Ccw x y' y ∧ ¬ Ccw y' x y from ofChord_eq_zero.1 stops]

/-- An arc with the coordinates of an edge crosses no edge. -/
private theorem not_ccw_of_arcCode_eq (t : FareyTriangle x v u) (eq : T.arcCode x v = T.arcCode x y) : ¬ Ccw v y u := by
  have same := (arcCode_eq_arcCode.1 eq (T.under v u)).1
  simp only [crossings_eq_arcInter (T.over_under t.2.1)] at same
  have apart : T.Apart (x, y) (v, u) := by
    rw [← arcInter_eq_zero, ← same, arcInter_eq_zero]
    exact apart_of_farey t.1 t.2.1
  by_picture [t.ccw, show ¬ Linked x y v u from apart.not_linked]

/-- An oriented simple arc is determined by its coordinates. -/
theorem arcCode_eq_iff (ha : T.IsArc a) (hb : T.IsArc b) : T.arcCode a.1 a.2 = T.arcCode b.1 b.2 ↔ T.SameArc a b := by
  refine ⟨fun eq => ?_, SameArc.arcCode_eq⟩
  obtain ⟨x, y⟩ := a
  dsimp only at eq
  obtain ⟨v, u, t, hy⟩ : ∃ v u, FareyTriangle x v u ∧ (y = v ∨ Ccw v y u) := by
    by_cases edge : Farey x y
    · exact ⟨y, _, edge.triangle, .inl rfl⟩
    · obtain ⟨E, t, left⟩ := exists_first_edge (a := x) (b := y) ha.ne edge
      exact ⟨E.2, E.1, t.rotate.rotate, .inr left.rotate⟩
  -- Pass to the lift of the second arc that begins in the same corner.
  have above := T.over_under t.farey
  obtain ⟨y', same, hy'⟩ : ∃ y', T.SameArc b (x, y') ∧ (y' = v ∨ Ccw v y' u) := by
    obtain ⟨v', u', above', t', hy'⟩ := (arcCode_eq_arcCode.1 eq _).2.1.1 ⟨v, u, above, t, hy⟩
    obtain ⟨γ, hγ, rfl, rfl⟩ := above'.exists_deck above
    obtain rfl := (t'.map (deck_le_modular hγ)).unique t
    exact ⟨γ b.2, sameArc_smul hγ b, hy'.imp (congrArg γ) (ccw_apply_iff hγ).2⟩
  replace eq : T.arcCode x y = T.arcCode x y' := eq.trans same.arcCode_eq
  suffices y = y' from this ▸ same.symm
  rcases hy with rfl | hy <;> rcases hy' with rfl | hy'
  exacts [rfl, (not_ccw_of_arcCode_eq t eq hy').elim, (not_ccw_of_arcCode_eq t eq.symm hy).elim,
    eq_of_arcCode_eq ha (hb.congr same) eq above t hy hy']

end Triangulation

/-! ## Classes -/

open Triangulation

/-- **The Alexander method.** A class is determined by the images of the oriented edges. -/
theorem IsLift.mul_inv_mem_iff (hφ : IsLift T T' φ) (hψ : IsLift T T' ψ) :
    φ * ψ⁻¹ ∈ T'.deck ↔ ∀ e, T'.SameArc (φ • T.liftEdge e) (ψ • T.liftEdge e) := by
  refine ⟨fun mem e => .symm ⟨_, mem, by simp, by simp⟩, fun same => ?_⟩
  suffices ψ⁻¹ * φ ∈ T.deck by simpa using hψ.conj_mem this
  refine (hψ.inv.mul hφ).mem_deck_of_forall_over fun e => ⟨_, _, T.over_liftEdge e, ?_⟩
  obtain ⟨γ, hγ, h₁, h₂⟩ : T.SameArc (T.liftEdge e) ((ψ⁻¹ * φ) • T.liftEdge e) := by
    simpa [mul_smul] using (same e).symm.map hψ.inv
  have := (T.over_liftEdge e).map hγ
  rwa [h₁, h₂] at this

/-- Two lifts have the same coordinates if and only if they represent the same class. -/
theorem classCode_eq_iff (hφ : IsLift T T' φ) (hψ : IsLift T T' ψ) :
    classCode T T' φ = classCode T T' ψ ↔ φ * ψ⁻¹ ∈ T'.deck := by
  rw [hφ.mul_inv_mem_iff hψ, classCode, classCode, List.ofFn_inj, funext_iff]
  have arc (e) : T.IsArc (T.liftEdge e) := isArc_of_farey (T.over_liftEdge e).farey
  exact forall_congr' fun e =>
    arcCode_eq_iff (a := (φ _, φ _)) (b := (ψ _, ψ _)) ((arc e).map hφ) ((arc e).map hψ)

end MappingClasses
