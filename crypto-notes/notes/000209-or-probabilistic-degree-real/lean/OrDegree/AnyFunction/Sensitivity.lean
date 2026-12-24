import OrDegree.Background.Cube

/-! # Block sensitivity, and Nisan's bound on the size of certificates -/

noncomputable section

namespace OrDegree

open Finset

variable {ι : Type} [DecidableEq ι] {f : (ι → Bool) → Bool} {x : ι → Bool} {𝓑 : Finset (Finset ι)}

/-- The blocks in `𝓑` are disjoint, and flipping any one of them changes the value of `f` at `x`. -/
structure SensitiveBlocks (f : (ι → Bool) → Bool) (x : ι → Bool) (𝓑 : Finset (Finset ι)) : Prop where
  sensitive : ∀ B ∈ 𝓑, f (flipOn x B) ≠ f x
  disjoint : (𝓑 : Set (Finset ι)).PairwiseDisjoint id

theorem nonempty_of_sensitive {B : Finset ι} (h : f (flipOn x B) ≠ f x) : B.Nonempty :=
  nonempty_iff_ne_empty.2 fun empty => h (by rw [empty, flipOn_empty])

variable [Fintype ι]

open Classical in
/-- The largest number of disjoint sensitive blocks at any input. -/
def blockSensitivity (f : (ι → Bool) → Bool) : ℕ := ({𝓑 | ∃ x, SensitiveBlocks f x 𝓑} : Finset _).sup card

theorem SensitiveBlocks.card_le (h : SensitiveBlocks f x 𝓑) : #𝓑 ≤ blockSensitivity f :=
  le_sup (by simpa using ⟨x, h⟩)

theorem exists_sensitiveBlocks (f : (ι → Bool) → Bool) : ∃ x 𝓑, SensitiveBlocks f x 𝓑 ∧ blockSensitivity f = #𝓑 := by
  classical
  obtain ⟨𝓑, h, largest⟩ := exists_mem_eq_sup {𝓑 | ∃ x, SensitiveBlocks f x 𝓑}
    ⟨∅, mem_filter.2 ⟨mem_univ _, origin, by simp, by simp⟩⟩ card
  obtain ⟨x, h⟩ := (mem_filter.1 h).2
  exact ⟨x, 𝓑, h, largest⟩

theorem blockSensitivity_le_card (f : (ι → Bool) → Bool) : blockSensitivity f ≤ Fintype.card ι := by
  obtain ⟨x, 𝓑, h, size⟩ := exists_sensitiveBlocks f
  rw [size]
  exact (card_le_card_biUnion h.disjoint fun B hB => nonempty_of_sensitive (h.sensitive B hB)).trans (card_le_univ _)

/-- A minimal sensitive block is small, because once it is flipped, each of its bits is sensitive. -/
theorem exists_small_block {B : Finset ι} (h : f (flipOn x B) ≠ f x) :
    ∃ M ⊆ B, #M ≤ blockSensitivity f ∧ f (flipOn x M) ≠ f x := by
  obtain ⟨M, sub, minimal⟩ := exists_minimal_le_of_wellFoundedLT (fun M => f (flipOn x M) ≠ f x) B h
  have bits : SensitiveBlocks f (flipOn x M) (M.image singleton) := by
    refine ⟨forall_mem_image.2 fun i hi => ?_, pairwiseDisjoint_range_singleton.subset coe_image_subset_range⟩
    have undo : flipOn (flipOn x M) {i} = flipOn x (M.erase i) := funext fun j => by
      by_cases hj : j = i <;> simp [flipOn, hj, hi]
    rw [undo, not_not.1 (minimal.not_prop_of_lt (erase_ssubset hi))]
    exact minimal.prop.symm
  exact ⟨M, sub, card_image_of_injective M singleton_injective ▸ bits.card_le, minimal.prop⟩

/-- **Nisan's theorem.** The value at any input is certified by the bits of a largest family of small sensitive blocks. -/
theorem exists_certificate (f : (ι → Bool) → Bool) (x : ι → Bool) :
    ∃ C : Finset ι, #C ≤ blockSensitivity f ^ 2 ∧ ∀ y, (∀ i ∈ C, y i = x i) → f y = f x := by
  classical
  obtain ⟨𝓑, h, largest⟩ := exists_max_image {𝓑 | SensitiveBlocks f x 𝓑 ∧ ∀ B ∈ 𝓑, #B ≤ blockSensitivity f} card
    ⟨∅, mem_filter.2 ⟨mem_univ _, ⟨by simp, by simp⟩, by simp⟩⟩
  obtain ⟨blocks, small⟩ := (mem_filter.1 h).2
  refine ⟨𝓑.biUnion id, ?_, fun y agree => by_contra fun ne => ?_⟩
  · rw [sq]
    exact (card_biUnion_le_card_mul 𝓑 id _ small).trans (Nat.mul_le_mul_right _ blocks.card_le)
  obtain ⟨B, outside, rfl⟩ := exists_flipOn_eq (R := (𝓑.biUnion id)ᶜ) fun i hi => agree i (notMem_compl.1 hi)
  obtain ⟨M, sub, size, sensitive⟩ := exists_small_block ne
  have fresh : ∀ B ∈ 𝓑, Disjoint M B :=
    (disjoint_biUnion_right M 𝓑 id).1 (subset_compl_iff_disjoint_right.1 (sub.trans outside))
  have more : SensitiveBlocks f x (insert M 𝓑) :=
    ⟨by simpa [sensitive] using blocks.sensitive, coe_insert M 𝓑 ▸ blocks.disjoint.insert fun B hB _ => fresh B hB⟩
  have := largest _ (mem_filter.2 ⟨mem_univ _, more, by simpa [size] using small⟩)
  rw [card_insert_of_notMem fun hM => (nonempty_of_sensitive sensitive).ne_empty (disjoint_self.1 (fresh M hM))] at this
  omega

end OrDegree
