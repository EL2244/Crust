import OptimalRounds.Sparse.ThreeRounds.Layers

/-!
# Mixing one more patch (Step 5 of Lemma 12.7)

A function is mixed on a set of words if the alternating group of the set fixes it. Mixing one more patch hardly
disturbs the patches that are mixed already. For those patches form components, and the new patch has a large overlap
with each component that it meets. So mixing the patch is nearly the same as mixing its union with these components.
-/

noncomputable section
namespace OptimalRounds.Sparse
open Equiv Finset ColumnGraph AESIndependence

variable {Pos W E : Type} [Fintype Pos] [DecidableEq Pos] [Fintype W] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {m a σ r : ℕ} {H : ColumnGraph Pos m a} {η : ℝ}

/-- If two sets share `σ` words, then mixing one and then the other is, up to `η`, the same as mixing their union. -/
def OverlapsMerge (ρ : OrthRep (Perm (Pos → W)) E) (σ : ℕ) (η : ℝ) : Prop :=
  ∀ (I I' : Finset Pos) (v : E), σ ≤ #(I ∩ I') → ρ.Fixed (altOn W I') v →
    ‖ρ.avg (altOn W I) v - ρ.avg (altOn W (I ∪ I')) v‖ ≤ η * ‖v‖

variable [DecidableEq W] [Nonempty W] {ρ : OrthRep (Perm (Pos → W)) E}

/-- A set `I` can be enlarged by the components of several mixed sets, with an error `η` for each of them. -/
theorem OverlapsMerge.enlarge (merge : OverlapsMerge ρ σ η) (five : 5 ≤ Fintype.card W) (I : Finset Pos) (v : E)
    (sets : Finset (Finset Pos)) (h : ∀ B ∈ sets, ρ.Fixed (altOn W B) v ∧ σ ≤ #(I ∩ B)) :
    ∃ K, I ⊆ K ∧ (∀ B ∈ sets, B ⊆ K) ∧ (∀ B, ρ.Fixed (altOn W B) v → ¬Disjoint B (K \ I) → B ⊆ K) ∧
      ‖ρ.avg (altOn W I) v - ρ.avg (altOn W K) v‖ ≤ #sets * η * ‖v‖ := by
  induction sets using Finset.induction with
  | empty => exact ⟨I, by simp⟩
  | insert B sets new ih =>
    obtain ⟨⟨mixed, overlap⟩, others⟩ := (forall_mem_insert _ _ _).1 h
    obtain ⟨K, start, contains, closed, near⟩ := ih others
    obtain ⟨C, sub, hC, swallows⟩ := exists_component (P := fun K => ρ.Fixed (altOn W K) v)
      (fun _ _ h h' meet => (OrthRep.fixed_sup.2 ⟨h, h'⟩).mono (altOn_union_le five meet)) mixed
    refine ⟨K ∪ C, start.trans subset_union_left, ?_, fun B' mixed' meet => ?_, ?_⟩
    · exact (forall_mem_insert _ _ _).2
        ⟨sub.trans subset_union_right, fun B' h => (contains B' h).trans subset_union_left⟩
    · rw [union_sdiff_distrib, disjoint_union_right, not_and_or] at meet
      exact meet.elim (fun h => (closed B' mixed' h).trans subset_union_left)
        fun h => (swallows B' mixed' fun apart => h (apart.mono_right sdiff_subset)).trans subset_union_right
    · have step := merge K C v (overlap.trans (card_le_card (inter_subset_inter start sub))) hC
      refine (norm_sub_le_norm_sub_add_norm_sub _ (ρ.avg (altOn W K) v) _).trans ?_
      rw [card_insert_of_notMem new, Nat.cast_succ]
      linarith

/-- **Mixing one more patch is gentle.** The result is close to a vector that is mixed on the new patch and on all the
old ones. -/
theorem OverlapsMerge.gentle (merge : OverlapsMerge ρ σ η) (hη : 0 ≤ η) (five : 5 ≤ Fintype.card W) (P : Patches H σ r)
    (c : Fin m) (v : E) : ∃ v', ‖v'‖ ≤ ‖v‖ ∧ ‖P.mix ρ c v - v'‖ ≤ ((a ^ 2) ^ (2 * r) : ℕ) * η * ‖v‖ ∧
      ∀ c', c' = c ∨ ρ.Fixed (altOn W (P.patch c')) v → ρ.Fixed (altOn W (P.patch c')) v' := by
  classical
  let touched := {c' ∈ H.ball (2 * r) c | ρ.Fixed (altOn W (P.patch c')) v ∧ ¬Disjoint (P.patch c) (P.patch c')}
  obtain ⟨K, start, contains, closed, near⟩ := merge.enlarge five (P.patch c) v (touched.image P.patch)
    (forall_mem_image.2 fun c' h => (mem_filter.1 h).2.imp_right (P.overlap c c'))
  have inside {B} (sub : B ⊆ K) := (ρ.fixed_avg (altOn W K) v).mono (altOn_mono sub)
  refine ⟨ρ.avg (altOn W K) v, (ρ.isProjection _).norm_le v, near.trans ?_, ?_⟩
  · gcongr ?_ * η * ‖v‖
    exact Nat.cast_le.2 (card_image_le.trans ((card_filter_le _ _).trans card_ball_le))
  rintro c' (rfl | mixed)
  · exact inside start
  by_cases apart : Disjoint K (P.patch c')
  · exact mixed.avg (normalizes_of_disjoint apart altOn_le altOn_le)
  obtain ⟨i, hK, hi⟩ := not_disjoint_iff.1 apart
  by_cases hc : i ∈ P.patch c
  · have meet := not_disjoint_iff.2 ⟨i, hc, hi⟩
    exact inside (contains _ (mem_image_of_mem _ (mem_filter.2 ⟨not_not.1 (mt P.disjoint meet), mixed, meet⟩)))
  · exact inside (closed _ mixed (not_disjoint_iff.2 ⟨i, hi, mem_sdiff.2 ⟨hK, hc⟩⟩))

end OptimalRounds.Sparse
