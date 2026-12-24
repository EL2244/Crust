import OneInstance.Counting.Nondecreasing
import Shared.Probability.Basic

/-!
# Sorting by random numbers

If there were no ties, the resulting order would be uniform. With ties, each order is more likely by at most a small factor.
-/

namespace OneInstance
open Finset

variable {N M : ℕ}

/-- A stable sort by attached numbers applies the permutation that sorts these numbers. -/
theorem mergeSort_zip {α : Type} (numbers : Fin N → Fin M) (entry : Fin N → α) :
    (((List.ofFn numbers).zip (List.ofFn entry)).mergeSort fun a b => a.1 ≤ b.1).map Prod.snd
      = List.ofFn fun i => entry (Tuple.sort numbers i) := by
  -- Both break ties by position.
  let key (i : Fin N) := toLex (numbers i, i)
  have sorted : ((List.finRange N).mergeSort fun i j => key i ≤ key j) = List.ofFn (Tuple.sort numbers) :=
    List.Perm.eq_of_pairwise (le := fun i j => decide (key i ≤ key j))
      (fun i j _ _ le ge => congrArg (ofLex · |>.2) (le_antisymm (of_decide_eq_true le) (of_decide_eq_true ge)))
      (List.pairwise_mergeSort (by simpa using fun i j k => le_trans) (by simp [le_total]) _)
      (List.pairwise_ofFn.2 fun i j lt => decide_eq_true (Tuple.eq_sort_iff'.1 rfl lt).le)
      ((List.mergeSort_perm _ _).trans (by simpa [List.ofFn_id] using ((Tuple.sort numbers).ofFn_comp_perm id).symm))
  have numbered : ((List.ofFn numbers).zip (List.ofFn entry)).zipIdx
      = (List.finRange N).map fun i => ((numbers i, entry i), i.val) := List.ext_getElem (by simp) (by simp)
  rw [← List.mergeSort_zipIdx, numbered, ← List.map_mergeSort (r := fun i j => key i ≤ key j), sorted]
  · simp [Function.comp_def]
  · simp only [key, List.zipIdxLE, Prod.Lex.toLex_le_toLex]
    grind

/-- The numbers that lead to a given order are determined by their sorted sequence. So each order has at most
`∏ (1 + i / M)` times the uniform probability. -/
theorem mass_sort_le [NeZero M] (π : Equiv.Perm (Fin N)) :
    (law fun numbers : Fin N → Fin M => Tuple.sort numbers).mass π
      ≤ (∏ i ∈ range N, (1 + (i : ℝ) / M)) * (unif (Equiv.Perm (Fin N))).mass π := by
  have positive : (0 : ℝ) < M := Nat.cast_pos.2 (NeZero.pos M)
  have few : #{numbers : Fin N → Fin M | Tuple.sort numbers = π} ≤ (M + N - 1).choose N := by
    rw [← card_image_of_injective _ (π.surjective.injective_comp_right (γ := Fin M))]
    refine card_nondecreasing_le _ fun f sorted => ?_
    obtain ⟨numbers, leads, rfl⟩ := mem_image.1 sorted
    exact (mem_filter.1 leads).2 ▸ Tuple.monotone_sort numbers
  have factor : ∏ i ∈ range N, (1 + (i : ℝ) / M) = (N.factorial * (M + N - 1).choose N : ℕ) / (M : ℝ) ^ N := by
    rw [← Nat.ascFactorial_eq_factorial_mul_choose', Nat.ascFactorial_eq_prod_range, Nat.cast_prod]
    simp only [one_add_div positive.ne', prod_div_distrib, prod_const, card_range, Nat.cast_add]
  have : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N.factorial_ne_zero
  rw [Law.mass_def, pr_law, pr_unif, mass_unif, factor, Fintype.card_perm, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin, Nat.cast_pow, Nat.cast_mul]
  refine (div_le_div_of_nonneg_right (Nat.cast_le.2 few) (pow_pos positive N).le).trans_eq ?_
  field_simp

end OneInstance
