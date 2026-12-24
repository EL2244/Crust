import Mathlib
/-!
# Matchings whose labels span

The matroid version of Haxell's theorem, which Christoph, Knierim, Martinsson and Steiner use for zero-sum cycles. The edges of
a hypergraph have at most three vertices each, and are labeled by vectors. After deleting at most five vertices for each
dimension, some matching among the remaining edges spans the labels of all of them.
-/
namespace AdditiveBases
open Finset Module Submodule
variable {V ε F M : Type*} [Field F] [AddCommGroup M] [Module F M]
  {verts : ε → Finset V} {γ : ε → M} {A A' : Finset V} {N N' : Finset ε}

variable (verts A N) in
/-- The edges in `N` lie within the set `A` of vertices, and are disjoint. -/
structure IsMatching : Prop where
  within : ∀ e ∈ N, verts e ⊆ A
  disjoint : (N : Set ε).PairwiseDisjoint verts

theorem IsMatching.mono (h : IsMatching verts A N) (hA : A ⊆ A') (hN : N' ⊆ N) : IsMatching verts A' N' :=
  ⟨fun e he => (h.within e (hN he)).trans hA, h.disjoint.subset hN⟩

theorem IsMatching.union [DecidableEq ε] (h : IsMatching verts A N) (h' : IsMatching verts A N')
    (apart : ∀ e ∈ N, ∀ f ∈ N', Disjoint (verts e) (verts f)) : IsMatching verts A (N ∪ N') where
  within e he := (mem_union.1 he).elim (h.within e) (h'.within e)
  disjoint := coe_union N N' ▸ h.disjoint.union h'.disjoint fun e he f hf _ => apart e he f hf

variable (F γ N) in
/-- The span of the labels of the edges in `N`. -/
def labels : Submodule F M := span F (γ '' N)

theorem mem_labels {e : ε} (h : e ∈ N) : γ e ∈ labels F γ N := subset_span ⟨e, h, rfl⟩

theorem labels_union [DecidableEq ε] : labels F γ (N ∪ N') = labels F γ N ⊔ labels F γ N' := by
  simp only [labels, coe_union, Set.image_union, span_union]

variable (F verts γ A N) in
/-- `N` is a matching within `A`, and no other one has a strictly larger span. -/
abbrev IsMaximal : Prop := MaximalFor (IsMatching verts A) (labels F γ) N

theorem IsMatching.exists_maximal [Finite ε] (h : IsMatching verts A N) :
    ∃ N', IsMaximal F verts γ A N' ∧ labels F γ N ≤ labels F γ N' := by
  obtain ⟨N', ⟨matching, le⟩, maximal⟩ := Set.Finite.exists_maximalFor (labels F γ)
    {N' | IsMatching verts A N' ∧ labels F γ N ≤ labels F γ N'} (Set.toFinite _) ⟨N, h, le_rfl⟩
  exact ⟨N', ⟨matching, fun _ h' le' => maximal ⟨h', le.trans le'⟩ le'⟩, le⟩

variable [FiniteDimensional F M]

/-- Whatever some edges add to a subspace `U` can be added with one edge for each dimension. -/
theorem exists_independent_subset (U : Submodule F M) (N : Finset ε) :
    ∃ T ⊆ N, labels F γ N ≤ U ⊔ labels F γ T ∧ finrank F ↥(U ⊔ labels F γ T) = finrank F U + #T := by
  classical
  have one_more (e : ε) (T : Finset ε) : labels F γ (insert e T) = labels F γ T ⊔ span F {γ e} := by
    rw [labels, coe_insert, Set.image_insert_eq, span_insert, sup_comm, labels]
  induction N using Finset.induction_on with
  | empty => exact ⟨∅, subset_rfl, le_sup_right, by rw [show U ⊔ labels F γ ∅ = U by simp [labels]]; rfl⟩
  | insert e N he ih =>
    obtain ⟨T, hT, le, dim⟩ := ih
    rw [one_more]
    by_cases spanned : γ e ∈ U ⊔ labels F γ T
    · exact ⟨T, hT.trans (subset_insert e N), sup_le le ((span_singleton_le_iff_mem _ _).2 spanned), dim⟩
    · refine ⟨insert e T, insert_subset_insert e hT, ?_⟩
      rw [one_more, ← sup_assoc, finrank_sup_span_singleton spanned, dim, card_insert_of_notMem fun h => he (hT h)]
      exact ⟨sup_le_sup_right le _, rfl⟩

variable [Finite ε]

/-- If a maximal matching misses the label of an edge `e`, then deleting `5k` vertices leaves a maximal matching whose span has
`k` fewer dimensions, for some `k ≥ 1`. -/
theorem IsMaximal.shrink (h : IsMaximal F verts γ A N) (small : ∀ e, #(verts e) ≤ 3) {e : ε} (he : verts e ⊆ A)
    (missing : γ e ∉ labels F γ N) : ∃ k > 0, ∃ A' N', IsMaximal F verts γ A' N' ∧
      #A ≤ #A' + 5 * k ∧ finrank F (labels F γ N') + k ≤ finrank F (labels F γ N) := by
  classical
  have := Fintype.ofFinite ε
  -- Among the matchings with the same span, take one in which `e` meets the fewest edges.
  let met (N : Finset ε) : Finset ε := {f ∈ N | ¬ Disjoint (verts f) (verts e)}
  obtain ⟨N₀, ⟨matching, same⟩, fewest⟩ := Set.exists_min_image {N' | IsMatching verts A N' ∧ labels F γ N ≤ labels F γ N'}
    (fun N' => #(met N')) (Set.toFinite _) ⟨N, h.prop, le_rfl⟩
  -- It meets at least one, or it could be added.
  have blocked : (met N₀).Nonempty := filter_nonempty_iff.2 <| by
    by_contra! free
    have larger := matching.union (N' := {e}) ⟨by simpa, by simp⟩ (by simpa)
    exact missing (h.le_of_le larger (by rw [labels_union]; exact le_sup_of_le_left same) (mem_labels (by simp)))
  -- Delete `e` and the edges that it meets, and extend the rest to a maximal matching `N'`.
  let X := verts e ∪ (met N₀).biUnion fun f => verts f \ verts e
  have size : #X ≤ 3 + #(met N₀) * 2 := (card_union_le _ _).trans <| Nat.add_le_add (small e) <|
    card_biUnion_le_card_mul _ _ _ fun f hf => Nat.le_of_lt_succ <|
      (card_lt_card (lt_of_le_of_ne sdiff_subset (mt Finset.sdiff_eq_self_iff_disjoint.1 (mem_filter.1 hf).2))).trans_le (small f)
  have rest : IsMatching verts (A \ X) (N₀ \ met N₀) := by
    refine ⟨fun f hf => ?_, (matching.mono subset_rfl sdiff_subset).disjoint⟩
    obtain ⟨hf, unmet⟩ := mem_sdiff.1 hf
    rw [subset_sdiff, disjoint_union_right, disjoint_biUnion_right]
    exact ⟨matching.within f hf, by simpa [met, hf] using unmet, fun g hg =>
      (matching.disjoint hf (mem_filter.1 hg).1 fun eq => unmet (eq ▸ hg)).mono_right sdiff_subset⟩
  obtain ⟨N', maximal, extends_rest⟩ := rest.exists_maximal (F := F) (γ := γ)
  have avoids (f : ε) (hf : f ∈ N') : Disjoint (verts f) X := (subset_sdiff.1 (maximal.prop.within f hf)).2
  -- Some deleted edges `T` restore the span. By the choice of `N₀`, all of them are needed.
  obtain ⟨T, hT, restores, dim⟩ := exists_independent_subset (γ := γ) (labels F γ N') (met N₀)
  have joined : IsMatching verts A (N' ∪ T) :=
    (maximal.prop.mono sdiff_subset subset_rfl).union (matching.mono subset_rfl (hT.trans (filter_subset _ _)))
      fun f hf g hg => (avoids f hf).mono_right (sdiff_le_iff.1 (subset_biUnion_of_mem (fun f => verts f \ verts e) (hT hg)))
  have restored : labels F γ N ≤ labels F γ (N' ∪ T) := by
    rw [← sdiff_union_of_subset (filter_subset _ _ : met N₀ ⊆ N₀)] at same
    rw [labels_union] at same ⊢
    exact same.trans (sup_le (le_sup_of_le_left extends_rest) restores)
  have needed : #(met N₀) ≤ #T := (fewest _ ⟨joined, restored⟩).trans <| card_le_card fun f hf =>
    (mem_union.1 (mem_filter.1 hf).1).resolve_left fun h => (mem_filter.1 hf).2 ((avoids f h).mono_right subset_union_left)
  have bound := finrank_mono (h.le_of_le joined restored)
  rw [labels_union] at bound
  have := blocked.card_pos
  have : #A ≤ #(A \ X) + #X := card_le_card_sdiff_add_card
  exact ⟨#(met N₀), blocked.card_pos, A \ X, N', maximal, by omega, by omega⟩

/-- **Haxell's theorem for vector labels.** Some set `A` omits at most five vertices for each dimension, and contains a matching
whose labels span those of all the edges within `A`. -/
theorem exists_spanning_matching [Fintype V] (small : ∀ e, #(verts e) ≤ 3) (γ : ε → M) :
    ∃ A N, Fintype.card V ≤ #A + 5 * finrank F M ∧ IsMatching verts A N ∧ ∀ e, verts e ⊆ A → γ e ∈ labels F γ N := by
  obtain ⟨N, start, -⟩ := IsMatching.exists_maximal (F := F) (γ := γ) (⟨by simp, by simp⟩ : IsMatching verts univ ∅)
  have budget : Fintype.card V + 5 * finrank F (labels F γ N) ≤ #(univ : Finset V) + 5 * finrank F M := by
    have := (labels F γ N).finrank_le
    rw [card_univ]; omega
  generalize (univ : Finset V) = A at start budget
  induction hd : finrank F (labels F γ N) using Nat.strong_induction_on generalizing A N with | _ d ih
  by_cases done : ∀ e, verts e ⊆ A → γ e ∈ labels F γ N
  · exact ⟨A, N, by omega, start.prop, done⟩
  obtain ⟨e, he, missing⟩ := not_forall₂.1 done
  obtain ⟨k, pos, A', N', maximal, size, dim⟩ := start.shrink small he missing
  exact ih _ (by omega) N' A' maximal (by omega) rfl

end AdditiveBases
