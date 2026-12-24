import DegreeFalls.SecondExample.OneBlock

/-!
# Adding a group of variables `x`

The rule behind Step 2 of Lemma 10.5. Regularity with a group `V` of new variables reduces to two cases: either `V` does
not appear and there are `q` fewer forms, or `V` appears once, as a block of its own, and the degree in the old
variables is lower by one.
-/

namespace DegreeFalls.SecondExample
open Finset Λ Function

variable {K α β κ J : Type} [DecidableEq α] [DecidableEq J] {σ : J → Block α} {j j' : J} {V : Finset α} {L b : ℕ}

/-- The variables `V` leave the block `j`, with one of its degrees, and become the block `j'`, of length `L`. -/
def splitOff (σ : J → Block α) (j j' : J) (V : Finset α) (L : ℕ) : J → Block α :=
  update (update σ j ⟨(σ j).vars \ V, (σ j).length, (σ j).bound - 1⟩) j' ⟨V, L, 1⟩

@[simp] theorem splitOff_new : splitOff σ j j' V L j' = ⟨V, L, 1⟩ := update_self ..

theorem splitOff_old (ne : j ≠ j') : splitOff σ j j' V L j = ⟨(σ j).vars \ V, (σ j).length, (σ j).bound - 1⟩ := by
  rw [splitOff, update_of_ne ne, update_self]

theorem splitOff_other {i : J} (ne : i ≠ j) (ne' : i ≠ j') : splitOff σ j j' V L i = σ i := by
  rw [splitOff, update_of_ne ne', update_of_ne ne]

theorem Separate.splitOff (separate : Separate σ) (sub : V ⊆ (σ j).vars) : Separate (splitOff σ j j' V L) := by
  refine (separate.shrink sdiff_subset).update fun i _ => ?_
  rcases eq_or_ne i j with rfl | ne
  · rw [update_self]
    exact sdiff_disjoint
  · rw [update_of_ne ne]
    exact (separate ne).mono_right sub

/-- A monomial that avoids `V`, and leaves room for one more variable of the block `j`, stays within the bounds. -/
theorem mem_bounds_splitOff (ne : j ≠ j') {s : Finset (α ⊕ κ × β)} (avoids : Disjoint s (V.disjSum ∅))
    {d d' : (J → ℕ) × ℕ} (mem : degree (weight σ) s + d ∈ bounds σ b) (new : d'.1 j' ≤ 1) (room : d'.1 j < d.1 j)
    (others : ∀ i, i ≠ j → i ≠ j' → d'.1 i = 0) (y : d'.2 ≤ d.2) :
    degree (weight (splitOff σ j j' V L)) s + d' ∈ bounds (splitOff σ j j' V L) b := by
  rw [degree_add_mem_bounds] at mem ⊢
  refine ⟨fun i => ?_, by omega⟩
  have := mem.1 i
  rcases eq_or_ne i j' with rfl | hj'
  · have : s.toLeft ∩ V = ∅ := eq_empty_of_forall_notMem fun x hx =>
      disjoint_left.1 avoids (mem_toLeft.1 (mem_inter.1 hx).1) (inl_mem_disjSum.2 (mem_inter.1 hx).2)
    simpa [this] using new
  rcases eq_or_ne i j with rfl | hj
  · have : #(s.toLeft ∩ ((σ i).vars \ V)) ≤ #(s.toLeft ∩ (σ i).vars) :=
      card_le_card (inter_subset_inter_left sdiff_subset)
    simp only [splitOff_old ne]
    omega
  · rw [splitOff_other hj hj', others i hj hj']
    omega

variable [Field K] [CharP K 2] [IsAlgClosed K] [Fintype α] [Fintype β] [DecidableEq β] [Fintype κ] [DecidableEq κ]
  [Fintype J] {Δ : Set (Finset (α ⊕ κ × β))} {Y : Finset β}

/-- **Adding the unmarked variables `V` to the block `j`.** The place `j'` is not yet in use. -/
theorem HasExample.add_x (separate : Separate σ) (ne : j ≠ j') (spare : (σ j').length = 0) (sub : V ⊆ (σ j).vars)
    (unmarked : ∀ x ∈ V, Unrestricted Δ (.inl x)) {q m : ℕ} (hm : (σ j).bound ≤ m)
    (fewer_forms : HasExample K Δ Y b (update σ j ⟨(σ j).vars \ V, (σ j).length - q, (σ j).bound⟩))
    (lower_degree : HasExample K Δ Y b (splitOff σ j j' V (q + Nat.log 2 m))) : HasExample K Δ Y b σ := by
  have separate' := separate.splitOff (j' := j') (L := q + Nat.log 2 m) sub
  obtain ⟨g, high, split, support⟩ :=
    fewer_forms.common lower_degree (separate.shrink sdiff_subset) separate' q (σ j).vars
  have old_of {X : Finset α} (h : Disjoint X V) (p : ℕ × κ) : sequence X g p ∈ old K (V.disjSum ∅) :=
    sequence_mem_old p fun x hx y _ => by simp [disjoint_left.1 h hx]
  have setting : Deformable (weight σ) (fun _ => formDegree j) (blocksIdeal Δ σ g (univ.erase j)) (V.disjSum ∅)
      (Pi.single j 1, 0) (sequence ((σ j).vars \ V) g) (sequence V g) :=
    { graded := separate.graded_block sdiff_subset
      new_form := separate.sequence_mem_forms sub g
      new_degree := by simpa using fun x hx => separate.weight_eq (sub hx)
      ne_zero := by simp
      le_degree := by simp [formDegree]
      old_ideal := separate.isOld_others sub unmarked
      old_form := old_of sdiff_disjoint
      linear := fun p => sequence_mem _ fun x hx y _ =>
        var_mul_mem_linearIn (inl_mem_disjSum.2 hx) (var_mem_old (by simp)) }
  have others : blocksIdeal Δ (splitOff σ j j' V (q + Nat.log 2 m)) g ((univ.erase j).erase j') =
      blocksIdeal Δ σ g (univ.erase j) := by
    refine blocksIdeal_congr (Finset.ext fun p => ?_) fun i hi => ?_
    · by_cases h : p.1 = j <;> by_cases h' : p.1 = j' <;> simp_all [splitOff_other]
    · rw [splitOff_other (ne_of_mem_erase (mem_of_mem_erase hi)) (ne_of_mem_erase hi)]
  refine .of_deformation separate sdiff_subset sub (fun x y hy => ⟨support x y hy, support x y hy⟩) hm setting high
    ?_ ?_
  · -- (b) In the second system, the block `j` is regular modulo the other old blocks.
    have reg := split.block (j := j) (A := (univ.erase j).erase j') separate' (by simp)
    rw [others, splitOff_old ne] at reg
    refine (setting.old_ideal.regular_mod setting.old_form reg).regrade fun _ _ s nonzero hs => ?_
    rw [mem_shift, add_assoc] at hs
    exact mem_bounds_splitOff ne (by_contra fun h => nonzero (Ideal.mem_sup_right (monomial_mem_idealOf_var h))) hs
      (by simp [formDegree, ne]) (by simp [formDegree]) (fun i hi _ => Pi.single_eq_of_ne hi _) le_rfl
  · -- (c) The new block is regular modulo all others, and has degree `1`, so it has no syzygies at all.
    have reg := split.block (j := j') (A := insert j ((univ.erase j).erase j')) separate' (by simp [ne.symm])
    intro u hold deg
    have no_syzygy := mem_of_no_room (u := u) (separate'.graded_block Subset.rfl) reg
      (fun d _ _ h => by simpa [formDegree] using h.1 j') fun p _ => mem_supported.2 fun s hs => by
        by_contra nonzero
        exact hs (mem_bounds_splitOff ne (by_contra fun h => nonzero (mem_supported.1 (hold p) s h))
          (d := formDegree j) (by_contra fun h => nonzero (mem_supported.1 (deg p) s h)) (by simp [formDegree])
          (by simp [formDegree, ne]) (fun i _ hi => Pi.single_eq_of_ne hi _) le_rfl)
    rwa [blocksIdeal_insert, others, splitOff_old ne, splitOff_new] at no_syzygy

end DegreeFalls.SecondExample
