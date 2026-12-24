import PolyhedronDiameter.Definitions.LayerSystems

/-!
# Links and minors (Section 2.2)

Lemma 2.3: minors inherit the properties of a sequence, and a face that occurs in both end windows gives a minor that is
shorter by just those windows.
-/

namespace PolyhedronDiameter
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {K L : Family V} {S T U : Finset V} {𝒦 ℳ 𝒩 : List (Family V)}

omit [Fintype V] [DecidableEq V] in
theorem IsComplex.subset_mem (hK : IsComplex K) (le : S ⊆ T) (hT : T ∈ K) : S ∈ K := hK.isLowerSet le hT

/-! ## Links -/

@[simp] theorem mem_link : U ∈ link K T ↔ Disjoint U T ∧ U ∪ T ∈ K := by simp [link]

@[simp] theorem mem_support {x : V} : x ∈ support K ↔ {x} ∈ K := by simp [support]

@[simp] theorem mem_unionOf : T ∈ unionOf 𝒦 ↔ ∃ K ∈ 𝒦, T ∈ K := by simp [unionOf]

@[simp] theorem link_empty (K : Family V) : link K ∅ = K := by ext; simp

theorem link_mono (h : K ⊆ L) (T : Finset V) : link K T ⊆ link L T := fun _ hU =>
  mem_link.2 ⟨(mem_link.1 hU).1, h (mem_link.1 hU).2⟩

theorem link_link (K : Family V) (h : Disjoint T S) : link (link K S) T = link K (T ∪ S) := by
  ext U
  simp only [mem_link, disjoint_union_left, disjoint_union_right, union_assoc]
  tauto

theorem link_comm (K : Family V) (S T : Finset V) : link (link K S) T = link (link K T) S := by
  ext U
  simp only [mem_link, disjoint_union_left, union_right_comm U T S, disjoint_comm (a := S) (b := T)]
  tauto

theorem IsComplex.link_subset (hK : IsComplex K) (T : Finset V) : link K T ⊆ K := fun _ hU =>
  hK.subset_mem subset_union_left (mem_link.1 hU).2

protected theorem IsComplex.link (hK : IsComplex K) (hT : T ∈ K) : IsComplex (link K T) where
  empty_mem := by simpa using hT
  isLowerSet _ _ h hU := mem_link.2
    ⟨(mem_link.1 hU).1.mono_left h, hK.subset_mem (union_subset_union h Subset.rfl) (mem_link.1 hU).2⟩

/-- The link of a set that is not a face is the empty family. -/
theorem IsComplex.link_eq_empty (hK : IsComplex K) (hT : T ∉ K) : link K T = ∅ :=
  eq_empty_of_forall_notMem fun _ hU => hT (hK.subset_mem subset_union_right (mem_link.1 hU).2)

omit [Fintype V] in
theorem IsComplex.inter (hK : IsComplex K) (hL : IsComplex L) : IsComplex (K ∩ L) where
  empty_mem := mem_inter.2 ⟨hK.empty_mem, hL.empty_mem⟩
  isLowerSet := coe_inter K L ▸ hK.isLowerSet.inter hL.isLowerSet

theorem maximal_of_link (h : Maximal (· ∈ link K S) U) : Maximal (· ∈ K) (U ∪ S) := by
  obtain ⟨disjoint, face⟩ := mem_link.1 h.1
  refine ⟨face, fun T hT le => ?_⟩
  have split : T \ S ∪ S = T := sdiff_union_of_subset (subset_union_right.trans le)
  rw [h.eq_of_le (y := T \ S) (mem_link.2 ⟨sdiff_disjoint, by rwa [split]⟩)
    (subset_sdiff.2 ⟨subset_union_left.trans le, disjoint⟩), split]

/-! ## Unions -/

theorem subset_unionOf (h : K ∈ 𝒦) : K ⊆ unionOf 𝒦 := fun _ hT => mem_unionOf.2 ⟨K, h, hT⟩

theorem IsConvex.isComplex_unionOf (h : IsConvex 𝒦) (ne : 𝒦 ≠ []) : IsComplex (unionOf 𝒦) where
  empty_mem := subset_unionOf (List.head_mem ne) (h.isComplex _ (List.head_mem ne)).empty_mem
  isLowerSet _ _ le hT := by
    obtain ⟨K, hK, hT⟩ := mem_unionOf.1 hT
    exact subset_unionOf hK ((h.isComplex K hK).subset_mem le hT)

/-! ## Lemma 2.3(a) -/

/-- Three terms of `l.map f` come from three terms of `l`, in the same order. -/
theorem three_of_map {α β : Type*} {f : α → β} {l : List α} {x y z : β} (h : [x, y, z].Sublist (l.map f)) :
    ∃ a b c, [a, b, c].Sublist l ∧ f a = x ∧ f b = y ∧ f c = z := by
  obtain ⟨three, order, e⟩ := List.sublist_map_iff.1 h
  obtain ⟨a, b, c, rfl⟩ := (List.length_eq_three (l := three)).1 (by simpa using (congrArg List.length e).symm)
  exact ⟨a, b, c, order, by simpa using e.symm⟩

/-- A nonempty run of terms is a minor. -/
theorem IsMinor.of_infix (h : ℳ <:+: 𝒦) (ne : ℳ ≠ []) (convex : IsConvex 𝒦) : IsMinor ℳ 𝒦 :=
  ⟨ℳ, ∅, h, ne, fun K hK => (convex.isComplex K (h.subset hK)).empty_mem, by simp⟩

theorem IsMinor.ne_nil (h : IsMinor ℳ 𝒦) : ℳ ≠ [] := by
  obtain ⟨run, S, -, ne, -, rfl⟩ := h
  simpa using ne

/-- A minor of a convex sequence is convex. -/
theorem IsMinor.isConvex (h : IsMinor ℳ 𝒦) (convex : IsConvex 𝒦) : IsConvex ℳ := by
  obtain ⟨run, S, isRun, -, face, rfl⟩ := h
  refine ⟨fun _ term => ?_, fun _ _ _ links U hU => ?_⟩
  · obtain ⟨K, hK, rfl⟩ := List.mem_map.1 term
    exact (convex.isComplex K (isRun.subset hK)).link (face K hK)
  · obtain ⟨K, K', K'', order, rfl, rfl, rfl⟩ := three_of_map links
    simp only [mem_inter, mem_link] at hU ⊢
    exact ⟨hU.1.1, convex.between K K' K'' (order.trans isRun.sublist) (mem_inter.2 ⟨hU.1.2, hU.2.2⟩)⟩

theorem IsMinor.isComplex_unionOf (h : IsMinor ℳ 𝒦) (convex : IsConvex 𝒦) : IsComplex (unionOf ℳ) :=
  (h.isConvex convex).isComplex_unionOf h.ne_nil

/-- A minor has no new faces. -/
theorem IsMinor.unionOf_subset (h : IsMinor ℳ 𝒦) (convex : IsConvex 𝒦) : unionOf ℳ ⊆ unionOf 𝒦 := by
  obtain ⟨run, S, isRun, -, -, rfl⟩ := h
  intro U hU
  obtain ⟨_, term, hU⟩ := mem_unionOf.1 hU
  obtain ⟨K, hK, rfl⟩ := List.mem_map.1 term
  exact subset_unionOf (isRun.subset hK) ((convex.isComplex K (isRun.subset hK)).link_subset S hU)

/-- A minor of a minor is a minor. -/
theorem IsMinor.trans (h : IsMinor 𝒩 ℳ) (h' : IsMinor ℳ 𝒦) : IsMinor 𝒩 𝒦 := by
  obtain ⟨outer, S, isOuter, -, -, rfl⟩ := h'
  obtain ⟨_, T, isInner, ne, face, rfl⟩ := h
  obtain ⟨run, isRun, rfl⟩ := List.infix_map_iff.1 isInner
  replace ne : run ≠ [] := by simpa using ne
  replace face (K) (hK : K ∈ run) := mem_link.1 (face _ (List.mem_map_of_mem hK))
  refine ⟨run, T ∪ S, isRun.trans isOuter, ne, fun K hK => (face K hK).2, ?_⟩
  rw [List.map_map]
  exact List.map_congr_left fun K hK => link_link K (face K hK).1

/-- A minor of a layer system is a layer system. -/
theorem IsMinor.isLayerSystem (h : IsMinor ℳ 𝒦) (system : IsLayerSystem 𝒦) : IsLayerSystem ℳ := by
  refine ⟨h.isConvex system.convex, ?_⟩
  obtain ⟨run, S, isRun, -, -, rfl⟩ := h
  exact List.pairwise_map.2 ((system.maximal_once.sublist isRun.sublist).imp
    fun once U hU hU' => once _ (maximal_of_link hU) (maximal_of_link hU'))

/-! ## Lemma 2.3(b) -/

/-- **A step.** If `T` is a face in the first `w` terms and in the last `w` terms, then its links in the terms between these
windows form a minor. This is the only real use of convexity. -/
theorem IsConvex.between_windows (convex : IsConvex 𝒦) {w : ℕ} (long : 2 * w < 𝒦.length)
    (first : T ∈ unionOf (𝒦.take w)) (last : T ∈ unionOf (𝒦.drop (𝒦.length - w))) :
    ∃ ℳ, IsMinor ℳ 𝒦 ∧ ℳ.length + 2 * w = 𝒦.length ∧ unionOf ℳ ⊆ link (unionOf 𝒦) T := by
  obtain ⟨middle, length, split⟩ : ∃ middle : List (Family V),
      middle.length + 2 * w = 𝒦.length ∧ 𝒦.take w ++ middle ++ 𝒦.drop (𝒦.length - w) = 𝒦 := by
    refine ⟨(𝒦.drop w).take (𝒦.length - 2 * w), by rw [List.length_take, List.length_drop]; omega, ?_⟩
    rw [← List.take_add, show w + (𝒦.length - 2 * w) = 𝒦.length - w by omega, List.take_append_drop]
  have isRun : middle <:+: 𝒦 := ⟨_, _, split⟩
  obtain ⟨L, hL, inL⟩ := mem_unionOf.1 first
  obtain ⟨R, hR, inR⟩ := mem_unionOf.1 last
  have face (K) (hK : K ∈ middle) : T ∈ K := by
    refine convex.between L K R ?_ (mem_inter.2 ⟨inL, inR⟩)
    rw [← split]
    exact ((List.singleton_sublist.2 hL).append (List.singleton_sublist.2 hK)).append (List.singleton_sublist.2 hR)
  refine ⟨_, ⟨middle, T, isRun, List.ne_nil_of_length_pos (by omega), face, rfl⟩, by simpa using length, fun U hU => ?_⟩
  obtain ⟨_, term, hU⟩ := mem_unionOf.1 hU
  obtain ⟨K, hK, rfl⟩ := List.mem_map.1 term
  exact link_mono (subset_unionOf (isRun.subset hK)) T hU

end PolyhedronDiameter
