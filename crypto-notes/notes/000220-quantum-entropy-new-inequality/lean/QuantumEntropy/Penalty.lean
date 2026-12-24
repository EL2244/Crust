import QuantumEntropy.Statements
import QuantumEntropy.Systems.Entropy

/-!
# Two facts about the penalty (Section 7.1)

On every state the penalty is at least its largest term, and it vanishes at a table that violates the inequality of
Zhang and Yeung.
-/

namespace QuantumEntropy
open Finset

/-! ## The penalty is at least its largest term -/

/-- If any two of several numbers have a nonnegative sum, then at most one is negative, and so the whole sum is nonnegative. -/
theorem sum_nonneg_of_pairs {ι : Type} [DecidableEq ι] {J : Finset ι} {c : ι → ℝ} (several : 1 < J.card)
    (pairs : ∀ j ∈ J, ∀ k ∈ J, j ≠ k → 0 ≤ c j + c k) : 0 ≤ ∑ j ∈ J, c j := by
  by_cases! all : ∀ j ∈ J, 0 ≤ c j
  · exact sum_nonneg all
  obtain ⟨j, hj, negative⟩ := all
  obtain ⟨k, hk, ne⟩ := exists_mem_ne several j
  have rest : c k ≤ ∑ l ∈ J.erase j, c l := single_le_sum
    (fun l hl => by linarith [pairs l (mem_of_mem_erase hl) j hj (ne_of_mem_erase hl)]) (mem_erase.2 ⟨ne, hk⟩)
  rw [← add_sum_erase J c hj]
  linarith [pairs k hk j hj ne]

/-- **Lemma 7.2** needs only the basic inequalities. -/
theorem Basic.penalty_dominates {V : Type} [Fintype V] [DecidableEq V] {n : V → ℕ} {S : Finset (Families n) → ℝ}
    (basic : Basic S) (four : ∀ v, 4 ≤ n v) : 0 ≤ penalty S ∧ CopiesUpTo S (penalty S) := by
  -- By weak monotonicity, any two conditional entropies of one system have a nonnegative sum.
  have some (v : V) (i : Fin (n v)) (J : Finset (Fin (n v))) (hi : i ∉ J) (several : n v - 1 - 1 ≤ J.card) :
      0 ≤ ∑ j ∈ J, condEntropy S {⟨v, i⟩} {⟨v, j⟩} :=
    sum_nonneg_of_pairs (by have := four v; omega) fun j hj k hk ne => basic.weak_monotonicity _ _ _
      (disjoint_singleton.2 (sigma_mk_injective.ne (ne_of_mem_of_not_mem hj hi).symm))
      (disjoint_singleton.2 (sigma_mk_injective.ne (ne_of_mem_of_not_mem hk hi).symm))
      (disjoint_singleton.2 (sigma_mk_injective.ne ne))
  have all (v : V) (i : Fin (n v)) := some v i (univ.erase i) (by simp) (by simp [card_erase_of_mem])
  refine ⟨sum_nonneg fun v _ => sum_nonneg fun i _ => all v i, fun v i j ne => ?_⟩
  refine le_trans ?_ ((single_le_sum (fun i _ => all v i) (mem_univ i)).trans
    (single_le_sum (fun v _ => sum_nonneg (s := univ) fun i _ => all v i) (mem_univ v)))
  rw [← add_sum_erase _ _ (mem_erase.2 ⟨ne.symm, mem_univ j⟩)]
  exact le_add_of_nonneg_right (some v i _ (by simp) (by simp [card_erase_of_mem, ne.symm]))

theorem penalty_dominates : PenaltyDominates := fun _ _ _ _ four ρ => ρ.basic.penalty_dominates four

/-! ## The basic inequalities do not imply the inequality -/

/-- The rank function of the Vámos matroid, with its eight elements grouped into four pairs. -/
def vamos (W : Finset Label) : ℕ := if W = ∅ then 0 else if W.card = 1 then 2 else if W.card = 2 ∧ W ≠ {.a, .b} then 3 else 4

/-- The Vámos table, in which every system is treated as identical to the others with its label. -/
def vamosTable {α : Type} (label : α → Label) (J : Finset α) : ℝ := vamos (J.image label)

theorem basic_vamosTable {α : Type} [DecidableEq α] (label : α → Label) : Basic (vamosTable label) := by
  have submodular : ∀ X Y : Finset Label, vamos (X ∪ Y) + vamos (X ∩ Y) ≤ vamos X + vamos Y := by decide +kernel
  have monotone : ∀ X Y : Finset Label, X ⊆ Y → vamos X ≤ vamos Y := by decide +kernel
  have nonneg (X Y : Finset α) : 0 ≤ condEntropy (vamosTable label) X Y :=
    sub_nonneg.2 (Nat.cast_le.2 (monotone _ _ (image_subset_image subset_union_right)))
  have strong (X Y Z : Finset Label) : (vamos (X ∪ (Y ∪ Z)) + vamos Z : ℝ) ≤ vamos (X ∪ Z) + vamos (Y ∪ Z) := by
    exact_mod_cast le_trans (add_le_add (monotone _ (X ∪ Z ∪ (Y ∪ Z)) (show X ∪ (Y ∪ Z) ⊆ X ∪ Z ∪ (Y ∪ Z) by sets))
      (monotone Z ((X ∪ Z) ∩ (Y ∪ Z)) (by sets))) (submodular (X ∪ Z) (Y ∪ Z))
  refine ⟨by simp [vamosTable, vamos], fun X Y Z _ _ _ => ?_, fun X Y Z _ _ _ => add_nonneg (nonneg X Y) (nonneg X Z)⟩
  simp only [condInfo, condEntropy, vamosTable, image_union]
  linarith [strong (X.image label) (Y.image label) (Z.image label)]

theorem penalizedZY_vamosTable (C : ℝ) : penalizedZY C (vamosTable Sigma.fst) = -1 := by
  rw [penalizedZY, show penalty (vamosTable Sigma.fst) = 0 by simp [penalty, condEntropy, vamosTable], mul_zero, add_zero]
  simp only [ZY, info, condInfo, condEntropy, vamosTable, image_union, image_singleton, image_empty, original]
  norm_cast

theorem violation_without_penalty : ViolationWithoutPenalty := fun n _ => by
  refine ⟨vamosTable Sigma.fst, basic_vamosTable _, ?_, by simp [penalty, condEntropy, vamosTable]⟩
  simp only [ZY, info, condInfo, condEntropy, vamosTable, image_union, image_singleton, image_empty]
  norm_cast

theorem inequality_is_independent : InequalityIsIndependent := ⟨_, basic_vamosTable Sigma.fst, penalizedZY_vamosTable⟩

end QuantumEntropy
