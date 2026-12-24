import OneInstance.Counting.Counts
import OneInstance.Definitions.LWE

/-!
# Secret vectors are the vectors with the right counts
-/

namespace OneInstance.Parameters
variable {P : Parameters}

/-- In the three sets, the counts add up to `2n`. -/
theorem sum_t (listed : P ∈ sets) : ∑ b, P.t b = P.n + P.n := by
  simp only [sets, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl <;> decide +kernel

theorem pairOfList_ofFn (f : Fin (P.n + P.n) → ℕ) : P.pairOfList (List.ofFn f) = fun i => (f (finSumFinEquiv i) : Zq) := by
  funext i
  rw [pairOfList, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

/-- The list `L` has `2n` entries, with the counts `t`. -/
theorem exists_entries (listed : P ∈ sets) :
    ∃ entry : Fin (P.n + P.n) → Fin (P.η + 1), P.L = List.ofFn (fun i => (entry i).val) ∧ counts entry = P.t := by
  obtain ⟨entry, list, -, right⟩ := exists_nondecreasing P.t (sum_t listed)
  refine ⟨entry, ?_, right⟩
  have mapped := congrArg (List.map Fin.val) list
  simp only [List.map_ofFn, List.map_flatMap, List.map_replicate] at mapped
  exact mapped.symm

/-- A vector is a secret vector if the absolute values of its entries have the counts `t`. -/
theorem mem_Ω_of_counts (listed : P ∈ sets) {e : P.Pair} (size : Fin P.n ⊕ Fin P.n → Fin (P.η + 1))
    (right : counts size = P.t) (signed : ∀ i, e i = ((size i).val : Zq) ∨ e i = -((size i).val : Zq)) : e ∈ P.Ω := by
  obtain ⟨entry, list, same⟩ := exists_entries listed
  obtain ⟨π, reordered⟩ := exists_reorder (right.trans ((counts_reorder entry finSumFinEquiv).trans same).symm)
  refine ⟨(π, fun i => decide (e i ≠ ((size i).val : Zq))), funext fun i => ?_⟩
  simp only [shuffle, list, pairOfList_ofFn, reordered, decide_eq_true_eq]
  split_ifs with negative
  exacts [((signed i).resolve_left negative).symm, (not_not.1 negative).symm]

end OneInstance.Parameters
