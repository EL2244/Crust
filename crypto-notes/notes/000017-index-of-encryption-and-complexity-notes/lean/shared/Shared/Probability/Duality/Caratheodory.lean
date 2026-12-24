import Mathlib

/-!
# Carathéodory's theorem for cones

It gives the form for convex hulls with a count of the points. Mathlib's `convexHull_eq_union` is the form with affinely
independent points.
-/

open Finset

variable {K V ι n : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup V] [Module K V]

/-- A nonnegative combination of vectors is a positive combination of linearly independent ones among them. -/
theorem caratheodory_cone (v : ι → V) (s : Finset ι) (y : ι → K) (hy : ∀ i ∈ s, 0 ≤ y i) :
    ∃ t ⊆ s, ∃ z : ι → K, (∀ i ∈ t, 0 < z i) ∧ LinearIndependent K (fun i : t => v i) ∧
      ∑ i ∈ t, z i • v i = ∑ i ∈ s, y i • v i := by
  classical
  induction s using Finset.strongInduction generalizing y with
  | H s ih =>
  by_cases drop : ∃ z : ι → K, (∀ i ∈ s, 0 ≤ z i) ∧ ∑ i ∈ s, z i • v i = ∑ i ∈ s, y i • v i ∧ ∃ k ∈ s, z k = 0
  · obtain ⟨z, hz, e, k, hk, zero⟩ := drop
    obtain ⟨t, sub, u, hu, indep, e'⟩ := ih _ (erase_ssubset hk) z fun i hi => hz i (mem_of_mem_erase hi)
    refine ⟨t, sub.trans (erase_subset _ _), u, hu, indep, ?_⟩
    rw [e', ← e]
    exact sum_erase s (by rw [zero, zero_smul])
  refine ⟨s, subset_rfl, y, fun i hi => (hy i hi).lt_of_ne fun e => drop ⟨y, hy, rfl, i, hi, e.symm⟩, ?_, rfl⟩
  -- moving along a linear relation would make some coefficient vanish
  have nonpos (g : ι → K) (rel : ∑ i ∈ s, g i • v i = 0) (j) (hj : j ∈ s) : g j ≤ 0 := not_lt.1 fun pos => by
    obtain ⟨k, hk, least⟩ := exists_min_image (s.filter (0 < g ·)) (fun i => y i / g i) ⟨j, mem_filter.2 ⟨hj, pos⟩⟩
    obtain ⟨hk, gk⟩ := mem_filter.1 hk
    refine drop ⟨fun i => y i - y k / g k * g i, fun i hi => sub_nonneg.2 ?_, ?_, k, hk, ?_⟩
    · rcases lt_or_ge 0 (g i) with gi | gi
      · exact (le_div_iff₀ gi).1 (least i (mem_filter.2 ⟨hi, gi⟩))
      · exact (mul_nonpos_of_nonneg_of_nonpos (div_nonneg (hy k hk) gk.le) gi).trans (hy i hi)
    · simp only [sub_smul, mul_smul, sum_sub_distrib, ← smul_sum, rel, smul_zero, sub_zero]
    · exact sub_eq_zero.2 (div_mul_cancel₀ _ gk.ne').symm
  refine Fintype.linearIndependent_iff.2 fun g rel j => ?_
  obtain ⟨G, hG⟩ : ∃ G : ι → K, ∀ i : s, g i = G i := ⟨fun i => if h : i ∈ s then g ⟨i, h⟩ else 0, fun i => by simp⟩
  simp only [hG] at rel ⊢
  rw [sum_coe_sort s fun i => G i • v i] at rel
  exact (nonpos G rel j j.2).antisymm
    (neg_nonpos.1 (nonpos (fun i => -G i) (by simp only [neg_smul, sum_neg_distrib, rel, neg_zero]) j j.2))

/-- A convex combination of points of `Kⁿ` is a convex combination of at most `n + 1` of them. -/
theorem caratheodory [Fintype n] (v : ι → n → K) (s : Finset ι) (y : ι → K) (hy : ∀ i ∈ s, 0 ≤ y i) :
    ∃ t ⊆ s, t.card ≤ Fintype.card n + 1 ∧ ∃ z : ι → K, (∀ i ∈ t, 0 < z i) ∧ ∑ i ∈ t, z i = ∑ i ∈ s, y i ∧
      ∀ j, ∑ i ∈ t, z i * v i j = ∑ i ∈ s, y i * v i j := by
  obtain ⟨t, sub, z, hz, indep, e⟩ := caratheodory_cone (fun i (o : Option n) => o.elim 1 (v i)) s y hy
  refine ⟨t, sub, ?_, z, hz, ?_, fun j => ?_⟩
  · simpa using indep.fintype_card_le_finrank
  · simpa using congrFun e none
  · simpa using congrFun e (some j)

/-- A point of the convex hull of `S ⊆ Kⁿ` is a convex combination of at most `n + 1` points of `S`. -/
theorem caratheodory_convexHull [Fintype n] {S : Set (n → K)} {x : n → K} (h : x ∈ convexHull K S) :
    ∃ t : Finset (n → K), ↑t ⊆ S ∧ t.card ≤ Fintype.card n + 1 ∧ ∃ z : (n → K) → K, (∀ p ∈ t, 0 < z p) ∧
      ∑ p ∈ t, z p = 1 ∧ ∀ j, ∑ p ∈ t, z p * p j = x j := by
  rw [convexHull_eq_union_convexHull_finite_subsets] at h
  obtain ⟨s, sub, hs⟩ := Set.mem_iUnion₂.1 h
  obtain ⟨y, y0, y1, rfl⟩ := Finset.mem_convexHull'.1 hs
  obtain ⟨t, sub', card, z, z0, z1, hz⟩ := caratheodory (fun p : n → K => p) s y y0
  exact ⟨t, fun p hp => sub (sub' hp), card, z, z0, z1.trans y1, fun j => (hz j).trans (by simp)⟩
