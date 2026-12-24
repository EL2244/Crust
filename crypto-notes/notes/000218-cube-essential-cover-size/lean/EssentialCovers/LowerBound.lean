import EssentialCovers.Background
import EssentialCovers.CrowdedSet
import EssentialCovers.Freezing
import EssentialCovers.Staircase

/-!
# The lower bound (Section 2)

Lemma 2.1 promises only some crowded set, perhaps a tiny one. When no hyperplane is redundant, the lemma can be used again and
again, until the crowded set is the whole cover.
-/

open Finset

namespace EssentialCovers

variable {K : Type} [Field K] [CharZero K] {n : ℕ} {C : Finset (Equation K n)}

/-- A cover with no redundancy is itself crowded. -/
theorem IsCover.crowded (cover : IsCover C) (irredundant : ∀ D ⊂ C, ¬ IsCover D) : Crowded C := by
  -- It is enough to find the next step of the staircase, after any proper subset `D`.
  refine staircase two_pos cover.nonempty fun D proper => ?_
  -- Some vertex `x` satisfies no equation of `D`.
  obtain ⟨x, vertex, missed⟩ := not_isCover_iff.1 (irredundant D proper)
  -- With the variables of `D` frozen at `x`, the other equations cover the cube.
  have rest : IsCover ((C \ D).image (EssentialCovers.freeze (involved D) x)) := cover.freeze vertex missed
  -- By Lemma 2.1, some `k` of them involve at most `2k - 2` new variables.
  exact exists_unfrozen rest.exists_crowded

/-- An essential cover by `m` hyperplanes involves all `n` variables, so `n ≤ 2m - 2`. -/
theorem IsEssentialCover.le_card (h : IsEssentialCover C) : ⌈(n : ℚ) / 2⌉₊ + 1 ≤ #C := by
  have crowded := h.isCover.crowded h.irredundant
  rw [Crowded, h.card_involved] at crowded
  rw [ceil_half]
  omega

/-- The same count for the condition of Sauermann and Xu. -/
theorem le_card_of_nondegenerate (hn : 1 ≤ n) (h : ∀ y ∈ cube K n, ∀ i, ∃ e ∈ C, e.Holds y ∧ e.coeff i ≠ 0) :
    ⌈(n : ℚ) / 2⌉₊ + 1 ≤ #C := by
  have origin : (0 : Fin n → K) ∈ cube K n := fun _ => .inl rfl
  have all : involved C = univ :=
    eq_univ_of_forall fun i => mem_involved.2 ((h 0 origin i).imp fun _ he => ⟨he.1, he.2.2⟩)
  have crowded : Crowded C := by
    refine staircase two_pos ((h 0 origin ⟨0, hn⟩).imp fun _ => And.left) fun D proper => ?_
    by_cases full : ∀ i, i ∈ involved D
    · -- If `D` involves every variable, then any other equation is a step with no new variable.
      obtain ⟨e, he, outside⟩ := exists_of_ssubset proper
      refine ⟨{e}, singleton_subset_iff.2 (mem_sdiff.2 ⟨he, outside⟩), ?_⟩
      rw [sdiff_eq_empty_iff_subset.2 (show _ ⊆ D.biUnion Equation.vars from fun i _ => full i)]
      simp
    -- Otherwise the equations that involve a new variable cover the cube, and we can freeze at any vertex.
    obtain ⟨i, new⟩ := not_forall.1 full
    have rest : IsCover (C \ D) := fun y vertex => (h y vertex i).imp fun e he =>
      ⟨mem_sdiff.2 ⟨he.1, fun inside => new (mem_involved.2 ⟨e, inside, he.2.2⟩)⟩, he.2.1⟩
    exact exists_unfrozen (rest.image_freeze (involved D) origin).exists_crowded
  rw [Crowded, all, card_univ, Fintype.card_fin] at crowded
  rw [ceil_half]
  omega

end EssentialCovers
