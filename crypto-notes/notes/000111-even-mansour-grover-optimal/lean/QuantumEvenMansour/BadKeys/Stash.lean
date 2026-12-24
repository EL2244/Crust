import QuantumEvenMansour.BadKeys.Overflow

/-! # The items that do not fit

Insert the items in a fixed order, and put an item in the *stash* if it raises the overflow. These are the redundant edges
of Definition 11.8. The stash is as small as possible, and an item stays in it when items are added or buckets closed. -/

noncomputable section
namespace QuantumEvenMansour.BadKeys
open Finset
variable {α β : Type} [DecidableEq α] [Fintype β] [DecidableEq β] (ends : α → Finset β) (L : ℕ)

/-- An item that does not fit still does not fit when there are more items and fewer buckets. -/
theorem overflow_lt_mono {G G' : Finset α} {Z Z' : Finset β} {a : α} (sub : G ⊆ G') (closed : Z ⊆ Z') (new : a ∉ G')
    (h : overflow ends L G Z < overflow ends L (insert a G) Z) :
    overflow ends L G' Z' < overflow ends L (insert a G') Z' := by
  obtain ⟨S, hS⟩ := exists_surplus ends L (insert a G) Z
  obtain ⟨S', hS'⟩ := exists_surplus ends L G' Z'
  have super := surplus_supermodular ends L (insert a G) G' Z Z' S S'
  rw [insert_union, union_eq_right.2 sub, union_eq_right.2 closed, insert_inter_of_notMem new, inter_eq_left.2 sub,
    inter_eq_left.2 closed] at super
  linarith [surplus_le ends L (insert a G') Z' (S ∪ S'), surplus_le ends L G Z (S ∩ S')]

/-- The stash after those items of `G` that are on the list have been inserted, from the last to the first. -/
def stashAfter (G : Finset α) (Z : Finset β) : List α → Finset α
  | [] => ∅
  | a :: earlier =>
    if a ∈ G ∧ overflow ends L (earlier.toFinset ∩ G) Z < overflow ends L (insert a (earlier.toFinset ∩ G)) Z then
      insert a (stashAfter G Z earlier)
    else stashAfter G Z earlier

theorem stashAfter_subset (G : Finset α) (Z : Finset β) (l : List α) : ∀ a ∈ stashAfter ends L G Z l, a ∈ l ∧ a ∈ G := by
  induction l with
  | nil => simp [stashAfter]
  | cons a l ih =>
    have old : ∀ b ∈ stashAfter ends L G Z l, b ∈ a :: l ∧ b ∈ G := fun b hb => (ih b hb).imp_left (List.mem_cons_of_mem a)
    rw [stashAfter]
    split_ifs with h
    · exact (forall_mem_insert ..).2 ⟨⟨List.mem_cons_self, h.1⟩, old⟩
    · exact old

theorem stashAfter_mono {G G' : Finset α} {Z Z' : Finset β} (sub : G ⊆ G') (closed : Z ⊆ Z') {l : List α}
    (nodup : l.Nodup) : stashAfter ends L G Z l ⊆ stashAfter ends L G' Z' l := by
  induction l with
  | nil => exact Subset.refl _
  | cons a l ih =>
    obtain ⟨new, nodup⟩ := List.nodup_cons.1 nodup
    rw [stashAfter, stashAfter]
    split_ifs with h h' h'
    · exact insert_subset_insert a (ih nodup)
    · exact (h' ⟨sub h.1, overflow_lt_mono ends L (inter_subset_inter_left sub) closed (by simp [new]) h.2⟩).elim
    · exact (ih nodup).trans (subset_insert _ _)
    · exact ih nodup

/-- The size of the stash is the overflow, and the other items fit. -/
theorem stashAfter_spec (G : Finset α) (Z : Finset β) {l : List α} (nodup : l.Nodup) :
    (#(stashAfter ends L G Z l) : ℤ) = overflow ends L (l.toFinset ∩ G) Z ∧
      overflow ends L ((l.toFinset ∩ G) \ stashAfter ends L G Z l) Z ≤ 0 := by
  induction l with
  | nil => simp [stashAfter, overflow_empty]
  | cons a l ih =>
    obtain ⟨new, nodup⟩ := List.nodup_cons.1 nodup
    obtain ⟨size, fit⟩ := ih nodup
    rw [stashAfter, List.toFinset_cons]
    by_cases mem : a ∈ G
    swap
    · rw [ite_eq_right fun h => mem h.1, insert_inter_of_notMem mem]
      exact ⟨size, fit⟩
    have unstashed : a ∉ stashAfter ends L G Z l := fun h => new (stashAfter_subset ends L G Z l a h).1
    have absent : a ∉ l.toFinset ∩ G := by simp [new]
    have lower := overflow_mono ends L (subset_insert a (l.toFinset ∩ G)) Z
    have upper := overflow_le_add ends L (l.toFinset ∩ G) (insert a (l.toFinset ∩ G)) Z
    rw [show #(insert a (l.toFinset ∩ G) \ (l.toFinset ∩ G)) = 1 by
      rw [insert_sdiff_of_notMem _ absent, Finset.sdiff_self]; rfl] at upper
    rw [insert_inter_of_mem mem]
    split_ifs with h
    · rw [card_insert_of_notMem unstashed]
      refine ⟨by omega, (overflow_mono ends L (fun b => ?_) Z).trans fit⟩
      simp only [mem_sdiff, mem_insert]
      grind
    · have same := not_and.1 h mem
      rw [insert_sdiff_of_notMem _ unstashed]
      exact ⟨by omega, (not_lt.1 (mt (overflow_lt_mono ends L sdiff_subset (Subset.refl Z) absent) same)).trans fit⟩

variable [Fintype α]

/-- The items of `G` that do not fit. -/
def stash (G : Finset α) (closed : Finset β) : Finset α := stashAfter ends L G closed univ.toList

theorem stash_subset (G : Finset α) (Z : Finset β) : stash ends L G Z ⊆ G :=
  fun a ha => (stashAfter_subset ends L G Z _ a ha).2

theorem stash_mono {G G' : Finset α} {Z Z' : Finset β} (sub : G ⊆ G') (closed : Z ⊆ Z') :
    stash ends L G Z ⊆ stash ends L G' Z' :=
  stashAfter_mono ends L sub closed (nodup_toList _)

theorem card_stash (G : Finset α) (Z : Finset β) : (#(stash ends L G Z) : ℤ) = overflow ends L G Z := by
  simpa [stash] using (stashAfter_spec ends L G Z (nodup_toList univ)).1

/-- Outside the stash, no set of buckets confines more items than it can hold. -/
theorem card_confined_le (G : Finset α) (Z S : Finset β) : #{a ∈ G \ stash ends L G Z | ends a ⊆ S} ≤ L * #(S \ Z) := by
  have fit : overflow ends L (G \ stash ends L G Z) Z ≤ 0 := by
    simpa [stash] using (stashAfter_spec ends L G Z (nodup_toList univ)).2
  exact_mod_cast sub_nonpos.1 ((surplus_le ends L _ Z S).trans fit)

end QuantumEvenMansour.BadKeys
