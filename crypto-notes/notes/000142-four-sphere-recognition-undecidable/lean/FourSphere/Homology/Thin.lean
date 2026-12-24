import FourSphere.Homotopy.Marking

/-!
# Removing a thin set from a ball

A convex open set of `ℝ⁴` stays connected when pieces of planes are removed, and stays simply connected when pieces of
lines are removed. In both cases we cone off to a generic point.
-/
namespace FourSphere.Homology

open Set Metric Module

/-- The set lies in finitely many affine subspaces of dimension at most `d`. -/
def Thin (d : ℕ) (Z : Set (R 4)) : Prop :=
  ∃ S : Set (AffineSubspace ℝ (R 4)), S.Finite ∧ ∀ z ∈ Z, ∃ s ∈ S, finrank ℝ s.direction ≤ d ∧ z ∈ s

/-- The points that `Z` hides from `a`. -/
def hidden (a : R 4) (Z : Set (R 4)) : Set (R 4) := {w | ∃ t ∈ Icc (0 : ℝ) 1, AffineMap.lineMap a w t ∈ Z}

variable {d : ℕ} {Y Z B : Set (R 4)} {a : R 4}

namespace Thin

theorem union : Thin d Y → Thin d Z → Thin d (Y ∪ Z)
  | ⟨S, hS, onS⟩, ⟨T, hT, onT⟩ => ⟨S ∪ T, hS.union hT, fun z hz =>
    hz.elim (fun h => (onS z h).imp fun _ => .imp_left .inl) fun h => (onT z h).imp fun _ => .imp_left .inr⟩

theorem succ : Thin d Z → Thin (d + 1) Z
  | ⟨S, finite, cover⟩ => ⟨S, finite, fun z hz => (cover z hz).imp fun _ h => ⟨h.1, h.2.1.step, h.2.2⟩⟩

protected theorem hidden (h : Thin d Z) (ha : a ∉ Z) : Thin (d + 1) (hidden a Z) := by
  obtain ⟨S, finite, cover⟩ := h
  refine ⟨_, finite.image fun s : AffineSubspace ℝ (R 4) => affineSpan ℝ (insert a (s : Set (R 4))), fun w ⟨t, _, hit⟩ => ?_⟩
  obtain ⟨s, hs, dim, mem⟩ := cover _ hit
  have ne : t ≠ 0 := fun e => ha (by simpa [e] using hit)
  refine ⟨_, mem_image_of_mem _ hs, ?_, ?_⟩
  · rw [direction_affineSpan]
    exact (finrank_vectorSpan_insert_le s a).trans (Nat.succ_le_succ dim)
  · simpa [ne] using
      AffineMap.lineMap_mem t⁻¹ (mem_affineSpan ℝ (mem_insert a s)) (mem_affineSpan ℝ (mem_insert_of_mem a mem))

open MeasureTheory in
/-- Finitely many hyperplanes have measure zero, so they do not cover an open set. -/
theorem exists_notMem (h : Thin 3 Z) (hB : IsOpen B) (ne : B.Nonempty) : ∃ w ∈ B, w ∉ Z := by
  obtain ⟨S, finite, cover⟩ := h
  have null : volume (⋃ s ∈ {s ∈ S | finrank ℝ s.direction ≤ 3}, (s : Set (R 4))) = 0 :=
    (measure_biUnion_null_iff (finite.sep _).countable).2 fun s hs => Measure.addHaar_affineSubspace _ s fun top => by
      have dim := hs.2
      rw [top, AffineSubspace.direction_top] at dim
      simp at dim
  refine not_subset.1 fun sub => hB.measure_ne_zero volume ne (measure_mono_null (fun z hz => ?_) null)
  obtain ⟨s, hs, dim, mem⟩ := cover z (sub hz)
  exact mem_biUnion (x := s) ⟨hs, dim⟩ mem

end Thin

theorem subset_hidden : Z ⊆ hidden a Z := fun _ h => ⟨1, by simp, by simpa using h⟩

/-- The straight path from `x` to a point that is not hidden. -/
noncomputable def sightLine (convex : Convex ℝ B) (x w : ↥(B \ Z)) (seen : w.1 ∉ hidden x Z) : Path x w :=
  (Path.segment x.1 w.1).within (A := B \ Z) fun t => ⟨convex.lineMap_mem x.2.1 w.2.1 t.2, fun hit => seen ⟨t, t.2, hit⟩⟩

theorem Thin.isPathConnected (h : Thin 2 Z) (convex : Convex ℝ B) (hB : IsOpen B) (ne : B.Nonempty) :
    IsPathConnected (B \ Z) := by
  obtain ⟨x, hx⟩ := h.succ.exists_notMem hB ne
  refine .of_base ⟨x, hx⟩ fun y => ?_
  obtain ⟨w, hw, seen⟩ := ((h.hidden hx.2).union (h.hidden y.2.2)).exists_notMem hB ne
  obtain ⟨xw, yw⟩ := not_or.1 seen
  let apex : ↥(B \ Z) := ⟨w, hw, fun h => xw (subset_hidden h)⟩
  exact ⟨(sightLine convex ⟨x, hx⟩ apex xw).trans (sightLine convex y apex yw).symm⟩

/-- Two sides of a triangle that misses `Z` are homotopic to the third. -/
theorem hol_triangle {G : Type} [Group G] (m : Holonomy (B \ Z) G) (convex : Convex ℝ B) {x y w : ↥(B \ Z)}
    (seen : w.1 ∉ hidden y (hidden x Z)) (xy : y.1 ∉ hidden x Z) (yw : w.1 ∉ hidden y Z) (xw : w.1 ∉ hidden x Z) :
    m.hol (sightLine convex x y xy) * m.hol (sightLine convex y w yw) = m.hol (sightLine convex x w xw) := by
  have sub : convexHull ℝ {x.1, y.1, w.1} ⊆ B \ Z := by
    simp only [← convexJoin_singleton_segment, subset_def, mem_convexJoin, segment_eq_image_lineMap]
    rintro _ ⟨_, rfl, _, ⟨s, hs, rfl⟩, t, ht, rfl⟩
    exact ⟨convex.lineMap_mem x.2.1 (convex.lineMap_mem y.2.1 w.2.1 hs) ht, fun hit => seen ⟨s, hs, t, ht, hit⟩⟩
  have triangle := convex_convexHull ℝ {x.1, y.1, w.1}
  obtain ⟨a, ha⟩ := (triangle.isSimplyConnected (by simp)).exists_potential (m.restrict sub)
  have side {u v : ↥(B \ Z)} (seen) (hu : u.1 ∈ ({x.1, y.1, w.1} : Set _)) (hv : v.1 ∈ ({x.1, y.1, w.1} : Set _)) :
      m.hol (sightLine convex u v seen) = (a u)⁻¹ * a v :=
    ha _ _ (triangle.path ⟨u, subset_convexHull ℝ _ hu⟩ ⟨v, subset_convexHull ℝ _ hv⟩)
  rw [side xy (by simp) (by simp), side yw (by simp) (by simp), side xw (by simp) (by simp), mul_assoc, mul_inv_cancel_left]

theorem Thin.isSimplyConnected (h : Thin 1 Z) (convex : Convex ℝ B) (hB : IsOpen B) (ne : B.Nonempty)
    (isOpen : IsOpen (B \ Z)) : IsSimplyConnected (B \ Z) := by
  have connected := h.succ.isPathConnected convex hB ne
  refine .of_homotopic connected fun {x y} p q => ?_
  obtain ⟨G, _, m, marking⟩ := connected.exists_isMarking
  -- Every path is homotopic to the one that goes straight to a generic point and straight back.
  let Coned {x y : ↥(B \ Z)} (p : Path x y) : Prop := ∃ bad, Thin 3 bad ∧ ∀ w : ↥(B \ Z), w.1 ∉ bad → ∀ xw yw,
    m.hol p * m.hol (sightLine convex y w yw) = m.hol (sightLine convex x w xw)
  have cone {x y : ↥(B \ Z)} (p : Path x y) : Coned p := by
    refine Path.induction_on_cover (P := Coned) (U := fun b : {b : R 4 × ℝ // ball b.1 b.2 ⊆ B \ Z} => ball b.1.1 b.1.2)
      (fun b => .of_isOpen isOpen_ball b.2)
      (fun x hx => let ⟨r, pos, sub⟩ := Metric.isOpen_iff.1 isOpen x hx; ⟨⟨(x, r), sub⟩, mem_ball_self pos⟩) ?_ ?_ ?_ p
    · intro b x y p inside
      have small := convex_ball b.1.1 b.1.2
      have xy : y.1 ∉ hidden x Z := fun ⟨t, ht, hit⟩ =>
        (b.2 (small.lineMap_mem (p.source_mem inside) (p.target_mem inside) ht)).2 hit
      refine ⟨_, (h.hidden x.2.2).hidden xy, fun w seen xw yw => ?_⟩
      have straight : p.Homotopic (sightLine convex x y xy) :=
        ((small.isSimplyConnected ⟨_, inside 0⟩).homotopic (p.restrict inside) (small.path _ _)).mono b.2
      rw [m.hol_homotopic straight, hol_triangle m convex seen xy yw xw]
    · rintro _ y _ p q ⟨bad, thin, eq⟩ ⟨bad', thin', eq'⟩
      refine ⟨_, thin.union (thin'.union (h.hidden y.2.2).succ), fun w good xw zw => ?_⟩
      simp only [mem_union, not_or] at good
      rw [m.hol_trans, mul_assoc, eq' w good.2.1 good.2.2 zw, eq w good.1 xw good.2.2]
    · exact fun e ih => by simpa only [Coned, m.hol_homotopic e] using ih
  obtain ⟨bad, thin, eq⟩ := cone p
  obtain ⟨bad', thin', eq'⟩ := cone q
  obtain ⟨w, hw, good⟩ := ((thin.union thin').union ((h.hidden x.2.2).union (h.hidden y.2.2)).succ).exists_notMem hB ne
  simp only [mem_union, not_or] at good
  let apex : ↥(B \ Z) := ⟨w, hw, fun h => good.2.1 (subset_hidden h)⟩
  exact marking.injective (mul_right_cancel ((eq apex good.1.1 good.2.1 good.2.2).trans (eq' apex good.1.2 _ _).symm))

end FourSphere.Homology
