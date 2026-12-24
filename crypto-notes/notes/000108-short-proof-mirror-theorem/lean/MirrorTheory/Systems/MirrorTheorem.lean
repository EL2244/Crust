import MirrorTheory.Systems.GluingHelps
/-!
# The mirror theorem for systems of equations

Corollary 3.2 and Theorem 1.2 are the theorems on rigid sets, read through equation (2.1).
-/
open Finset
open Fintype (card)

namespace MirrorTheory

theorem forbidden_values : ForbiddenValues := by
  intro G _ _ F p e S acyclic hS small
  obtain ⟨k, X, h⟩ := S.exists_describes acyclic
  rw [h.sum_nontrivialComponents] at small
  simpa only [Fintype.card_fin] using h.le_card_solutions (Q := fun P => P.Injective ∧ ∀ a, P a ∉ F)
    (X.forbidden_values (h.nonDegenerate hS) h.card_le_maxSize small)

theorem mirror_theorem : MirrorTheorem := by
  intro G _ _ p e S acyclic hS small
  obtain ⟨k, X, h⟩ := S.exists_describes acyclic
  rw [h.sum_nontrivialComponents] at small
  exact h.le_card_solutions (X.mirror (h.nonDegenerate hS) small)

/-- The sum of the cubes is at most `p` times the largest square. -/
theorem System.sum_cubes_le {G V E : Type} [Fintype V] (S : System G V E) {c : ℕ} (hc : 2 ≤ S.maxSize → S.maxSize ^ 2 ≤ c) :
    ∑ A ∈ S.nontrivialComponents, #A ^ 3 ≤ c * card V := calc
  _ ≤ ∑ A ∈ S.nontrivialComponents, c * #A := sum_le_sum fun A hA =>
    have le := S.card_le_maxSize (mem_filter.1 hA).1
    Nat.mul_le_mul_right #A ((Nat.pow_le_pow_left le 2).trans (hc ((mem_filter.1 hA).2.trans le)))
  _ ≤ ∑ A ∈ S.components, c * #A := sum_le_sum_of_subset (filter_subset _ _)
  _ = _ := by rw [← mul_sum, S.sum_card_components]

theorem usual_form : UsualForm := by
  intro G _ _ p e S acyclic hS small
  refine mirror_theorem G p e S acyclic hS ?_
  have usual := S.sum_cubes_le fun _ => le_rfl
  have patarin := S.sum_cubes_le (c := (2 * (S.maxSize - 1)) ^ 2) fun _ => Nat.pow_le_pow_left (by omega) 2
  simp only [Fintype.card_fin, mul_pow, mul_assoc] at usual patarin small
  omega

end MirrorTheory
