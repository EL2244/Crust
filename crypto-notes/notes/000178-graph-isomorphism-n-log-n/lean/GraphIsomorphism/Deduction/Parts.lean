import GraphIsomorphism.Deduction.Cycles

/-!
# Several parts

A group can induce the alternating group on each part and yet not their product, for instance by moving two parts in
unison. Lemma 7.2 says that two parts always suffice to see this.
-/

noncomputable section

namespace GraphIsomorphism.Deduction

open Equiv Finset MulAction PermGroups Pointwise

variable {A X : Type} [Group A] [MulAction A X] [DecidableEq X] {parts : Finset (Finset X)} {Δ Δ' T : Finset X} {z : X}
  {H M : Subgroup A} {g : A}

/-- Different parts are disjoint. -/
def Separate (parts : Finset (Finset X)) : Prop := (parts : Set (Finset X)).PairwiseDisjoint id

theorem _root_.GraphIsomorphism.IsGiantOn.separate (h : IsGiantOn H parts) : Separate parts :=
  fun Δ hΔ Δ' hΔ' ne => disjoint_left.2 fun z hz hz' => ne (h.disjoint Δ hΔ Δ' hΔ' z hz hz')

/-- A part stays in place if one of its points stays inside it. -/
theorem Separate.smul_eq (h : Separate parts) (hΔ : Δ ∈ parts) (image : g • Δ ∈ parts) (hz : z ∈ Δ)
    (stays : g • z ∈ Δ) : g • Δ = Δ :=
  h.elim_finset image hΔ (g • z) (smul_mem_smul_finset hz) stays

/-- `H` induces the product of the alternating groups on the parts. -/
def Alternates (H : Subgroup A) (parts : Finset (Finset X)) : Prop := ∀ Δ ∈ parts, Induces H Δ (ground parts)

theorem Alternates.mono (h : Alternates H parts) (le : H ≤ M) : Alternates M parts :=
  fun Δ hΔ => (h Δ hΔ).mono le Subset.rfl

/-- What remains of the parts when the points of `T` are pinned. -/
def free (parts : Finset (Finset X)) (T : Finset X) : Finset (Finset X) := parts.image fun Δ => Δ \ T

theorem sdiff_mem_free (h : Δ ∈ parts) : Δ \ T ∈ free parts T := mem_image_of_mem _ h

theorem forall_mem_free {P : Finset X → Prop} : (∀ E ∈ free parts T, P E) ↔ ∀ Δ ∈ parts, P (Δ \ T) := by simp [free]

@[simp] theorem free_empty : free parts ∅ = parts := by simp [free]

theorem ground_free : ground (free parts T) = ground parts \ T := by
  ext z
  simp only [mem_ground, free, mem_image, exists_exists_and_eq_and, mem_sdiff]
  grind

theorem Separate.free (h : Separate parts) : Separate (free parts T) :=
  forall_mem_free.2 fun _ hΔ => forall_mem_free.2 fun _ hΔ' ne =>
    (h hΔ hΔ' (ne_of_apply_ne (· \ T) ne)).mono sdiff_le sdiff_le

theorem invariant_free (h : Invariant H parts) (pins : Invariant H T) : Invariant H (free parts T) := fun g hg =>
  forall_mem_free.2 fun Δ hΔ => by
    rw [smul_finset_sdiff, pins.smul_eq hg]
    exact sdiff_mem_free (h g hg Δ hΔ)

/-- **Lemma 7.2.** If every 3-cycle is induced on each union of two large parts, then it is induced on all parts at
once. -/
theorem alternates_of_two_parts (inv : Invariant H parts) (large : ∀ Δ ∈ parts, #parts + 5 ≤ #Δ)
    (two : ∀ Δ ∈ parts, ∀ Δ' ∈ parts, Induces H Δ (Δ ∪ Δ')) : Alternates H parts := by
  intro Δ hΔ
  have inside {S} (sub : S ⊆ parts) : Invariant (fixing H parts) (ground S) := fun g hg z hz => by
    obtain ⟨E, hE, hz⟩ := mem_ground.1 hz
    exact mem_ground.2 ⟨E, hE, by rwa [← (mem_fixing.1 hg).2 E (sub hE), smul_mem_smul_finset_iff]⟩
  -- There are too few parts for the alternating group to be visible in the way they are permuted.
  have pair (Δ') (hΔ' : Δ' ∈ parts) : Induces (fixing H parts) Δ (ground {Δ, Δ'}) := by
    let Y := fixing H (Δ' \ Δ) ⊓ stabilizer A Δ
    have le : Y ≤ H := inf_le_left.trans fixing_le
    have all : Induces Y Δ Δ := fun c hc => by
      obtain ⟨g, hg, eq⟩ := two Δ hΔ Δ' hΔ' c hc
      refine ⟨g, ⟨mem_fixing.2 ⟨hg, fun z hz => ?_⟩, mem_stabilizer_finset'.2 fun z hz => ?_⟩,
        fun z hz => eq z (mem_union_left _ hz)⟩
      · rw [eq z (mem_union_right _ (mem_sdiff.1 hz).1), hc.apply_of_notMem (mem_sdiff.1 hz).2]
      · exact eq z (mem_union_left _ hz) ▸ hc.apply_mem hz
    intro c hc
    obtain ⟨g, hg, eq⟩ :=
      all.kernel (fun g hg _ hz => mem_stabilizer_finset'.1 hg.2 hz) (inv.mono le) (large Δ hΔ) c hc
    refine ⟨g, fixing_mono le Subset.rfl hg, fun z hz => ?_⟩
    by_cases h : z ∈ Δ
    · exact eq z h
    · rw [hc.apply_of_notMem h, (mem_fixing.1 (fixing_le hg).1).2 z (by simpa [mem_ground, h] using hz)]
  -- Commutators take in one more part at a time.
  have many (S : Finset (Finset X)) (sub : S ⊆ parts) : Induces (fixing H parts) Δ (ground (insert Δ S)) := by
    induction S using Finset.induction_on with
    | empty => simpa using pair Δ hΔ
    | insert Δ' S _ ih =>
      obtain ⟨hΔ', sub⟩ := insert_subset_iff.1 sub
      refine ((ih sub).commutator (pair Δ' hΔ') (by have := large Δ hΔ; omega) (subset_ground (mem_insert_self ..))
        (subset_ground (mem_insert_self ..)) (inside (by simp [insert_subset_iff, hΔ, hΔ']))
        (inside (insert_subset hΔ sub))
        fun g hg h hh => mul_mem (mul_mem (mul_mem hg hh) (inv_mem hg)) (inv_mem hh)).mono le_rfl fun z => ?_
      simp only [mem_union, mem_ground, mem_insert, mem_singleton]
      grind
  exact (many parts Subset.rfl).mono fixing_le (by rw [insert_eq_of_mem hΔ])

end GraphIsomorphism.Deduction
