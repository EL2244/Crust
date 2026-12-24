import EssentialCovers.Background
import EssentialCovers.Freezing
import EssentialCovers.Staircase
import EssentialCovers.WhyTwo.Terms

/-!
# Without cancellation, one variable would do (Section 3.1)

If no coefficient is negative, then any matching of the equations with different variables leaves a vertex uncovered. The argument
of Section 2 then gives Saxton's bound.
-/

open Finset

namespace EssentialCovers

variable {n : ℕ} {C : Finset (Equation ℝ n)}

theorem survives_of_nonneg (nonneg : ∀ e ∈ C, ∀ i, 0 ≤ e.coeff i) (v : C ↪ Fin n) (matched : IsMatching C v) : Survives C v :=
  survives_iff_permanent.2 <| ne_of_gt <|
    permanent_pos (fun e _ => nonneg e e.2 _) fun e => (nonneg e e.2 _).lt_of_ne' (Equation.mem_vars.1 (matched e))

/-- Lemma 2.1 with one variable for each equation. -/
theorem IsCover.exists_card_involved_lt (cover : IsCover C) (nonneg : ∀ e ∈ C, ∀ i, 0 ≤ e.coeff i) :
    ∃ J ⊆ C, #(involved J) < #J := by
  by_contra! hall
  obtain ⟨v, matched⟩ := exists_matching Equation.vars hall
  exact (survives_of_nonneg nonneg v matched).not_isCover cover

/-- **Saxton's bound.** -/
theorem IsEssentialCover.le_card_of_nonneg (h : IsEssentialCover C) (nonneg : ∀ e ∈ C, ∀ i, 0 ≤ e.coeff i) : n + 1 ≤ #C := by
  suffices #(involved C) + 1 ≤ 1 * #C by rwa [h.card_involved, one_mul] at this
  refine staircase one_pos h.isCover.nonempty fun D proper => ?_
  obtain ⟨x, vertex, missed⟩ := not_isCover_iff.1 (h.irredundant D proper)
  -- Freezing creates no negative coefficient.
  obtain ⟨J, frozen, few⟩ := (h.isCover.freeze vertex missed).exists_card_involved_lt <|
    forall_mem_image.2 fun e he i => ite_nonneg le_rfl (nonneg e (sdiff_subset he) i)
  exact exists_unfrozen ⟨J, frozen, by omega⟩

end EssentialCovers
