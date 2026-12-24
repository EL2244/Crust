import RelationGap.Definitions.Topology
import RelationGap.Background.Cells.Attachment

/-!
# The skeleta of a CW complex

Each skeleton is obtained from the one before by attaching cells.
-/

open Set Topology RelCWComplex

namespace RelationGap.CWSpace

variable (Y : CWSpace) {m n : ℕ}

/-- The characteristic map of a cell, on the closed disc. -/
def map (e : Y.Cell n) : C(Disc n, Y) :=
  ⟨fun x => RelCWComplex.map n e x, (continuousOn n e).comp_continuous continuous_subtype_val Subtype.prop⟩

/-- The union of the cells of dimension less than `n`. So `below 0` is empty, and `below 2` is the 1-skeleton. -/
def below (n : ℕ) : Set Y := skeletonLT (univ : Set Y) n

theorem range_map (e : Y.Cell n) : range (Y.map e) = closedCell n e := by ext; simp [map, closedCell]

theorem mem_openCell {e : Y.Cell n} {y : Y} : y ∈ openCell n e ↔ ∃ x ∉ Disc.sphere n, Y.map e x = y :=
  ⟨fun ⟨x, hx, h⟩ => ⟨⟨x, Metric.ball_subset_closedBall hx⟩, (mem_ball_zero_iff.1 hx).ne, h⟩,
    fun ⟨x, hx, h⟩ => ⟨x, mem_ball_zero_iff.2 (Disc.notMem_sphere.1 hx), h⟩⟩

theorem mem_below {y : Y} : y ∈ Y.below n ↔ ∃ m < n, ∃ e : Y.Cell m, ∃ x ∉ Disc.sphere m, Y.map e x = y := by
  simp only [below, SetLike.mem_coe, CWComplex.mem_skeletonLT_iff, mem_openCell, Nat.cast_lt, exists_prop]

/-- Every point comes from exactly one interior point of exactly one cell. -/
theorem partition : Function.Bijective fun p : Σ n, Y.Cell n × {x // x ∉ Disc.sphere n} => Y.map p.2.1 p.2.2 := by
  refine ⟨fun ⟨m, e, x, hx⟩ ⟨n, f, y, hy⟩ h => ?_, fun y => ?_⟩
  · cases eq_of_not_disjoint_openCell <| not_disjoint_iff.2
      ⟨_, (Y.mem_openCell (e := e)).2 ⟨x, hx, h⟩, (Y.mem_openCell (e := f)).2 ⟨y, hy, rfl⟩⟩
    obtain rfl : x = y := Subtype.ext <| (RelCWComplex.map m e).injOn
      (by simpa [source_eq] using Disc.notMem_sphere.1 hx) (by simpa [source_eq] using Disc.notMem_sphere.1 hy) h
    rfl
  · obtain ⟨n, e, h⟩ := mem_iUnion₂.1 (CWComplex.iUnion_openCell_eq_complex.ge (mem_univ y))
    obtain ⟨x, hx, h⟩ := Y.mem_openCell.1 h
    exact ⟨⟨n, e, x, hx⟩, h⟩

/-- A CW complex is locally path-connected, because it is a quotient of a disjoint union of discs. -/
instance : LocallyPathConnectedSpace Y := by
  refine IsQuotientMap.locallyPathConnectedSpace (f := fun p : Σ e : Σ n, Y.Cell n, Disc e.1 => Y.map p.1.2 p.2) <|
    isQuotientMap_iff_isClosed.2 ⟨Y.partition.2.forall.2 fun ⟨n, e, x⟩ => ⟨⟨⟨n, e⟩, x⟩, rfl⟩, fun A => ?_⟩
  rw [isClosed_sigma_iff]
  refine ⟨fun h e => h.preimage (Y.map e.2).continuous, fun h => (CWComplex.closed univ A (subset_univ A)).2 fun n e => ?_⟩
  rw [← range_map, ← image_preimage_eq_inter_range]
  exact (Y.map e).continuous.isClosedMap _ (h ⟨n, e⟩)

@[simp] theorem below_zero : Y.below 0 = ∅ := CWComplex.skeletonLT_zero_eq_empty

theorem below_mono (h : m ≤ n) : Y.below m ⊆ Y.below n := skeletonLT_mono (Nat.cast_le.2 h)

theorem below_succ : Y.below (n + 1) = Y.below n ∪ ⋃ e : Y.Cell n, range (Y.map e) := by
  simp only [below, range_map, skeletonLT_union_iUnion_closedCell_eq_skeletonLT_succ, Nat.cast_succ]

theorem map_mem_below (h : m < n) (e : Y.Cell m) (x : Disc m) : Y.map e x ∈ Y.below n :=
  Y.below_mono h (Y.below_succ.ge (.inr (mem_iUnion.2 ⟨e, x, rfl⟩)))

variable {Y} in
theorem DimLE.below_eq_univ (h : Y.DimLE n) : Y.below (n + 1) = univ := by
  refine eq_univ_of_forall (Y.partition.2.forall.2 fun ⟨m, e, x⟩ => ?_)
  exact Y.map_mem_below (not_le.1 fun hm => (h m hm).false e) e x

/-- A cell meets the cells of lower dimension just along its boundary. -/
theorem map_mem_below_iff (e : Y.Cell n) (x : Disc n) : Y.map e x ∈ Y.below n ↔ x ∈ Disc.sphere n :=
  ⟨fun h => not_not.1 fun hx => disjoint_left.1 (disjoint_skeletonLT_openCell le_rfl) h (Y.mem_openCell.2 ⟨x, hx, rfl⟩),
    fun h => cellFrontier_subset_skeletonLT n e ⟨x, mem_sphere_zero_iff_norm.2 h, rfl⟩⟩

theorem attachment (n : ℕ) : Attachment (Y.below n) (Y.below (n + 1)) (Y.map (n := n)) where
  mem_iff {_} := by simp only [below_succ, mem_union, mem_iUnion, mem_range]
  cell_mem_iff := Y.map_mem_below_iff _ _
  injective {e f x y} hx h := by
    have hy : y ∉ Disc.sphere n := by rwa [← Y.map_mem_below_iff f, ← h, Y.map_mem_below_iff]
    cases @Y.partition.1 ⟨n, e, x, hx⟩ ⟨n, f, y, hy⟩ h
    exact ⟨rfl, rfl⟩
  openIn {O} hO hΦ b _ hb := by
    have : IsClosed (Y.below (n + 1) \ O) := by
      refine CWComplex.isClosed_of_disjoint_openCell_or_isClosed_inter_closedCell (subset_univ _) fun m _ e => ?_
      obtain hm | hm := le_or_gt (n + 1) m
      · exact .inl ((disjoint_skeletonLT_openCell (Nat.cast_le.2 hm)).mono_left fun _ h => h.1)
      rw [← range_map, ← image_preimage_eq_inter_range, show Y.map e ⁻¹' (Y.below (n + 1) \ O) = (Y.map e ⁻¹' O)ᶜ from
        Set.ext fun x => and_iff_right (Y.map_mem_below hm e x)]
      refine .inr ((Y.map e).continuous.isClosedMap _ (isClosed_compl_iff.2 ?_))
      obtain hm | rfl := Nat.lt_succ_iff_lt_or_eq.1 hm
      exacts [hO.preimage _ (Y.map_mem_below hm e), hΦ e]
    refine eventually_nhdsWithin_iff.2 (Filter.mem_of_superset (this.compl_mem_nhds fun h => h.2 hb) ?_)
    exact fun x hx hB => not_not.1 fun hO => hx ⟨hB, hO⟩

end RelationGap.CWSpace
