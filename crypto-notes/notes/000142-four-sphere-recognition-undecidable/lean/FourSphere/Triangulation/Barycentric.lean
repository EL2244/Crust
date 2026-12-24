import FourSphere.Triangulation.Realization

/-!
# Every compact semilinear set can be triangulated

The set is a union of cells of an arrangement of hyperplanes. Choose a point in each of its cells. The simplices are
spanned by the points of the chains of cells, in which each cell lies in the closure of the next.
-/
noncomputable section

namespace FourSphere

open Set

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Coords E] {ι : Type} [Hyperplanes ι E] {L : List ι}
  {N C : Set E} {n : ℕ} {p : ℕ → E} {x y : E} {c d : ℕ → ℝ}

/-- The points `p 0, …, p (n - 1)` represent the cells of `N`, each once. -/
structure Represents (L : List ι) (N : Set E) (n : ℕ) (p : ℕ → E) : Prop where
  mem : ∀ v ∈ List.range n, p v ∈ N
  cover : ∀ x ∈ N, ∃ v ∈ List.range n, x ∈ cell L (p v)
  distinct : ∀ u ∈ List.range n, ∀ v ∈ List.range n, p v ∈ cell L (p u) → u = v

/-- The cells of the two points lie in `C`, and one is in the closure of the other. -/
def Incident (L : List ι) (C : Set E) (x y : E) : Prop := x ∈ C ∧ (x ∈ closedCell L y ∨ y ∈ closedCell L x)

open Classical in
/-- The barycentric subdivision of the cells of `C`. -/
def barycentric (L : List ι) (C : Set E) (n : ℕ) (p : ℕ → E) : SimplicialComplex where
  faces := (Finset.range n).powerset.filter fun σ => ∀ u ∈ σ, ∀ v ∈ σ, Incident L C (p u) (p v)
  down_closed σ hσ τ sub := by
    simp only [Finset.mem_filter, Finset.mem_powerset] at hσ ⊢
    exact ⟨sub.trans hσ.1, fun u hu v hv => hσ.2 u (sub hu) v (sub hv)⟩

/-- The point with the barycentric coordinates `c`. -/
def combination (n : ℕ) (p : ℕ → E) (c : ℕ → ℝ) : E := ∑ v ∈ Finset.range n, c v • p v

theorem mem_barycentric {σ : Finset ℕ} :
    σ ∈ (barycentric L C n p).faces ↔ σ ⊆ Finset.range n ∧ ∀ u ∈ σ, ∀ v ∈ σ, Incident L C (p u) (p v) := by
  simp only [barycentric, Finset.mem_filter, Finset.mem_powerset]

theorem verticesBelow_barycentric : (barycentric L C n p).VerticesBelow n := fun _ h => (mem_barycentric.1 h).1

theorem barycentric_mono (sub : C ⊆ N) : (barycentric L C n p).faces ⊆ (barycentric L N n p).faces := fun _ h =>
  mem_barycentric.2 ((mem_barycentric.1 h).imp_right fun h u hu v hv => (h u hu v hv).imp_left (@sub _))

/-- Nonnegative weights on a chain of cells of `C`. -/
structure OnChain (L : List ι) (C : Set E) (n : ℕ) (p : ℕ → E) (c : ℕ → ℝ) : Prop where
  nonneg : ∀ v, 0 ≤ c v
  lt : ∀ v, c v ≠ 0 → v < n
  incident : ∀ u v, c u ≠ 0 → c v ≠ 0 → Incident L C (p u) (p v)

theorem mem_space_barycentric :
    c ∈ (barycentric L C n p).space ↔ OnChain L C n p c ∧ ∑ v ∈ Finset.range n, c v = 1 := by
  classical
  simp only [verticesBelow_barycentric.mem_space, mem_barycentric]
  constructor
  · rintro ⟨nonneg, one, σ, ⟨sub, chain⟩, zero⟩
    have mem (v) (h : c v ≠ 0) : v ∈ σ := by_contra fun no => h (zero v no)
    exact ⟨⟨nonneg, fun v h => Finset.mem_range.1 (sub (mem v h)),
      fun u v hu hv => chain u (mem u hu) v (mem v hv)⟩, one⟩
  · rintro ⟨h, one⟩
    refine ⟨h.nonneg, one, (Finset.range n).filter (c · ≠ 0),
      ⟨Finset.filter_subset _ _, fun u hu v hv => ?_⟩, fun v no => ?_⟩
    · exact h.incident u v (Finset.mem_filter.1 hu).2 (Finset.mem_filter.1 hv).2
    · exact by_contra fun ne => no (Finset.mem_filter.2 ⟨Finset.mem_range.2 (h.lt v ne), ne⟩)

open Classical in
/-- The number of hyperplanes that miss the point. It drops on the boundary of a cell. -/
def cellRank (L : List ι) (x : E) : ℕ := (L.toFinset.filter fun a => form a x ≠ 0).card

theorem cellRank_lt (h : y ∈ closedCell L x) (no : x ∉ closedCell L y) : cellRank L y < cellRank L x := by
  refine Finset.card_lt_card ⟨fun a => ?_, fun sub => no fun a ha => ?_⟩
  · have := h a
    simp only [Finset.mem_filter, List.mem_toFinset]; grind
  · have := h a ha
    have := @sub a
    simp only [Finset.mem_filter, List.mem_toFinset] at this; grind

/-! ## Distinct simplices do not overlap -/

/-- A positive combination of the points of a chain has the signs of the top of the chain. -/
theorem OnChain.exists_top (h : OnChain L C n p c) (ne : ∑ v ∈ Finset.range n, c v ≠ 0) : ∃ top, c top ≠ 0 ∧ ∀ a ∈ L,
    (0 ≤ ∑ v ∈ Finset.range n, c v * form a (p v) ↔ 0 ≤ form a (p top)) ∧
    (0 < ∑ v ∈ Finset.range n, c v * form a (p v) ↔ 0 < form a (p top)) := by
  obtain ⟨u, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero ne
  obtain ⟨top, mem, highest⟩ := ((Finset.range n).filter (c · ≠ 0)).exists_max_image (fun v => cellRank L (p v))
    ⟨u, Finset.mem_filter.2 hu⟩
  rw [Finset.mem_filter] at mem
  have below (v) (hv : c v ≠ 0) : p v ∈ closedCell L (p top) := by_contra fun no =>
    (cellRank_lt ((h.incident v top hv mem.2).2.resolve_left no) no).not_ge
      (highest v (Finset.mem_filter.2 ⟨Finset.mem_range.2 (h.lt v hv), hv⟩))
  have sum (f : ℕ → ℝ) (hf : ∀ v, c v ≠ 0 → 0 ≤ f v) : c top * f top ≤ ∑ v ∈ Finset.range n, c v * f v :=
    Finset.single_le_sum (f := fun v => c v * f v) (fun v _ => by
      by_cases hv : c v = 0
      · simp [hv]
      · exact mul_nonneg (h.nonneg v) (hf v hv)) mem.1
  refine ⟨top, mem.2, fun a ha => ?_⟩
  have pos := (h.nonneg top).lt_of_ne' mem.2
  have up (s : 0 ≤ form a (p top)) := sum (fun v => form a (p v)) fun v hv => (below v hv a ha).1 s
  have down (s : form a (p top) ≤ 0) := sum (fun v => -form a (p v)) fun v hv =>
    neg_nonneg.2 (not_lt.1 (mt (below v hv a ha).2 s.not_gt))
  simp only [mul_neg, Finset.sum_neg_distrib, neg_le_neg_iff] at up down
  exact ⟨⟨fun s => not_lt.1 fun t => by linarith [down t.le, mul_neg_of_pos_of_neg pos t],
      fun s => (mul_nonneg pos.le s).trans (up s)⟩,
    fun s => not_le.1 fun t => by linarith [down t, mul_nonneg pos.le (neg_nonneg.2 t)],
    fun s => (mul_pos pos s).trans_le (up s.le)⟩

theorem form_combination (a : ι) (one : ∑ v ∈ Finset.range n, c v = 1) :
    form a (combination n p c) = ∑ v ∈ Finset.range n, c v * form a (p v) := by
  obtain ⟨A, b, eq⟩ : ∃ (A : E →ₗ[ℝ] ℝ) (b : ℝ), ∀ x, form a x = A x + b := ⟨_, _, congrFun (form (E := E) a).decomp⟩
  simp only [eq, combination, map_sum, map_smul, smul_eq_mul, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
    one, one_mul]

/-- If two combinations agree, cancel their common part. What is left on the two sides would have the same top. -/
theorem Represents.injOn (h : Represents L N n p) : InjOn (combination n p) (barycentric L C n p).space := by
  intro c hc d hd eq
  rw [mem_space_barycentric] at hc hd
  have excess {c d : ℕ → ℝ} (hc : OnChain L C n p c) (hd : OnChain L C n p d) :
      OnChain L C n p fun v => c v - min (c v) (d v) :=
    have ne {v} (h : c v - min (c v) (d v) ≠ 0) : c v ≠ 0 := fun zero => h (by simp [zero, hd.nonneg v])
    ⟨by simp, fun v h => hc.lt v (ne h), fun u v hu hv => hc.incident u v (ne hu) (ne hv)⟩
  have mass : ∑ v ∈ Finset.range n, (d v - min (d v) (c v)) = ∑ v ∈ Finset.range n, (c v - min (c v) (d v)) := by
    simp only [Finset.sum_sub_distrib, hc.2, hd.2, min_comm]
  by_cases zero : ∑ v ∈ Finset.range n, (c v - min (c v) (d v)) = 0
  · funext v
    have e := (Finset.sum_eq_zero_iff_of_nonneg fun v _ => (excess hc.1 hd.1).nonneg v).1 zero v
    have e' := (Finset.sum_eq_zero_iff_of_nonneg fun v _ => (excess hd.1 hc.1).nonneg v).1 (mass.trans zero) v
    by_cases hv : v < n
    · linarith [e (Finset.mem_range.2 hv), e' (Finset.mem_range.2 hv), min_comm (c v) (d v)]
    · rw [not_not.1 (mt (hc.1.lt v) hv), not_not.1 (mt (hd.1.lt v) hv)]
  obtain ⟨u, hu, signs⟩ := (excess hc.1 hd.1).exists_top zero
  obtain ⟨v, hv, signs'⟩ := (excess hd.1 hc.1).exists_top (mass.trans_ne zero)
  have same (a : ι) : ∑ v ∈ Finset.range n, (d v - min (d v) (c v)) * form a (p v) =
      ∑ v ∈ Finset.range n, (c v - min (c v) (d v)) * form a (p v) := by
    simp only [sub_mul, Finset.sum_sub_distrib, ← form_combination a hc.2, ← form_combination a hd.2, eq, min_comm]
  simp only [same] at signs'
  obtain rfl : u = v := h.distinct u (List.mem_range.2 ((excess hc.1 hd.1).lt u hu)) v
    (List.mem_range.2 ((excess hd.1 hc.1).lt v hv)) <| forall₂_and.1 fun a ha => by
      simp only [← (signs a ha).1, ← (signs a ha).2, ← (signs' a ha).1, ← (signs' a ha).2, imp_self, and_self]
  rcases le_total (c u) (d u) with le | le
  exacts [(hu (by simp [le])).elim, (hv (by simp [le])).elim]

/-! ## The simplices cover the set -/

/-- The ray from a point `z` of a bounded cell through another point `x` of the cell hits the boundary of the cell. -/
theorem exists_exit {z : E} {r : ℝ} (bounded : ∀ y ∈ closedCell L z, ‖y‖ ≤ r) (hx : x ∈ cell L z) (ne : x ≠ z) :
    ∃ y ∈ closedCell L z, z ∉ closedCell L y ∧ ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ x = (1 - t) • y + t • z := by
  have ratio (a) (ha : a ∈ L) : ∃ ρ : ℝ, 0 ≤ ρ ∧ form a x = ρ * form a z ∧ (form a z = 0 → ρ = 1) := by
    have := hx.1 a ha
    rcases lt_trichotomy (form a z) 0 with s | s | s
    · exact ⟨-form a x / -form a z, div_nonneg (by grind) (by linarith), by simp [s.ne], by simp [s.ne]⟩
    · exact ⟨1, zero_le_one, by grind, fun _ => rfl⟩
    · exact ⟨form a x / form a z, div_nonneg (this.1 s.le) s.le, by simp [s.ne'], by simp [s.ne']⟩
  choose! ρ nonneg eq flat using ratio
  have ray (s : ℝ) (a) (ha : a ∈ L) : form a (z + s • (x - z)) = (1 - s * (1 - ρ a)) * form a z := by
    rw [form_line a, eq a ha]; ring
  have inside (s : ℝ) (small : ∀ a ∈ L, s * (1 - ρ a) ≤ 1) : z + s • (x - z) ∈ closedCell L z := fun a ha => by
    have := sub_nonneg.2 (small a ha)
    rw [ray s a ha]
    exact ⟨mul_nonneg this, fun pos => not_le.1 fun le => by linarith [mul_nonneg this (neg_nonneg.2 le)]⟩
  obtain ⟨b, hb, falls⟩ : ∃ b ∈ L, ρ b < 1 := by
    by_contra! rises
    have pos := norm_pos_iff.2 (sub_ne_zero.2 ne)
    obtain ⟨s, hs⟩ := exists_nat_gt ((r + ‖z‖) / ‖x - z‖)
    have := bounded _ (inside s fun a ha => by linarith [mul_nonneg s.cast_nonneg (sub_nonneg.2 (rises a ha))])
    have far := norm_sub_le (z + (s : ℝ) • (x - z)) z
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg s.cast_nonneg] at far
    linarith [(div_lt_iff₀ pos).1 hs]
  classical
  obtain ⟨a, ha, first⟩ := L.toFinset.exists_min_image ρ ⟨b, List.mem_toFinset.2 hb⟩
  simp only [List.mem_toFinset] at ha first
  have pos : 0 < 1 - ρ a := by linarith [first b hb]
  refine ⟨_, inside (1 - ρ a)⁻¹ fun b hb => (inv_mul_le_one₀ pos).2 (by linarith [first b hb]), fun back => ?_,
    ρ a, nonneg a ha, by linarith, by rw [smul_add, smul_inv_smul₀ pos.ne']; module⟩
  have := back a ha
  rw [ray _ a ha, inv_mul_cancel₀ pos.ne', sub_self, zero_mul] at this
  linarith [flat a ha (le_antisymm (not_lt.1 (mt this.2 (lt_irrefl 0))) (this.1 le_rfl))]

/-- A point lies between the chosen point of its cell and a point of a lower cell. -/
theorem Represents.exists_weights (h : Represents L N n p) (sub : C ⊆ N) (cells : IsUnionOfCells L C)
    (compact : IsCompact C) (hx : x ∈ C) :
    ∃ c ∈ (barycentric L C n p).space, combination n p c = x ∧ ∀ v, c v ≠ 0 → p v ∈ closedCell L x := by
  induction rank : cellRank L x using Nat.strong_induction_on generalizing x with | _ k ih
  obtain ⟨u, hu, mem⟩ := h.cover x (sub hx)
  rw [List.mem_range] at hu
  have inC : p u ∈ C := cells x hx mem.symm
  simp only [mem_space_barycentric] at ih ⊢
  obtain rfl | ne := eq_or_ne x (p u)
  · exact ⟨fun v => if v = u then 1 else 0,
      ⟨⟨fun v => by positivity, by simpa, by simp +contextual [Incident, inC, mem.1]⟩,
      by simp [hu]⟩, by simp [combination, hu], by simp [mem.1]⟩
  have closed := cells.closedCell_subset compact.isClosed inC
  obtain ⟨r, bounded⟩ := compact.isBounded.exists_norm_le
  obtain ⟨y, hy, lower, t, t₀, t₁, eq⟩ := exists_exit (fun y hy => bounded y (closed hy)) mem ne
  obtain ⟨c, ⟨chain, one⟩, rfl, below⟩ := ih _ (rank ▸ cellRank_lt (closedCell_subset mem.2 hy)
    fun h => lower (closedCell_subset h mem.2)) (closed hy) rfl
  have support {v} (hv : ((1 - t) * c v + if v = u then t else 0) ≠ 0) : v = u ∨ c v ≠ 0 := by
    by_contra! no; simp [no] at hv
  have under {v} (hv : v = u ∨ c v ≠ 0) : p v ∈ closedCell L (p u) :=
    hv.elim (· ▸ mem_closedCell_self) fun hv => closedCell_subset hy (below v hv)
  refine ⟨fun v => (1 - t) * c v + if v = u then t else 0, ⟨⟨fun v => ?_, fun v hv => ?_, fun v w hv hw => ?_⟩, ?_⟩, ?_,
    fun v hv => closedCell_subset mem.2 (under (support hv))⟩
  · exact add_nonneg (mul_nonneg (by linarith) (chain.nonneg v)) (by positivity)
  · exact (support hv).elim (· ▸ hu) (chain.lt v)
  · refine ⟨closed (under (support hv)), ?_⟩
    rcases support hv with rfl | cv
    · exact .inr (under (support hw))
    rcases support hw with rfl | cw
    exacts [.inl (under (.inr cv)), (chain.incident v w cv cw).2]
  · simp [Finset.sum_add_distrib, ← Finset.mul_sum, one, hu]
  · simp [eq, combination, add_smul, Finset.sum_add_distrib, mul_smul, Finset.smul_sum, hu]

/-- A simplex lies in the cell at the top of its chain. -/
theorem IsUnionOfCells.mapsTo (cells : IsUnionOfCells L C) :
    MapsTo (combination n p) (barycentric L C n p).space C := by
  intro c hc
  obtain ⟨chain, one⟩ := mem_space_barycentric.1 hc
  obtain ⟨top, ne, signs⟩ := chain.exists_top (one.trans_ne one_ne_zero)
  refine cells _ (chain.incident top top ne ne).1 (forall₂_and.1 fun a ha => ?_)
  simp only [form_combination a one, signs a ha, imp_self, and_self]

/-- **The barycentric subdivision triangulates every compact union of cells.** -/
theorem Represents.bijOn (h : Represents L N n p) (sub : C ⊆ N) (cells : IsUnionOfCells L C) (compact : IsCompact C) :
    BijOn (combination n p) (barycentric L C n p).space C :=
  ⟨cells.mapsTo, h.injOn, fun _ hx => (h.exists_weights sub cells compact hx).imp fun _ h => ⟨h.1, h.2.1⟩⟩

end FourSphere
