import Superlinear.Routing.Tools

/-! # Prefix sums of a sorted list (Lemma 17.3, Step 1)

If the items with equal keys are next to each other, the answer at a location follows from the item and the answer
before it. So a circuit of linear size computes all prefix sums. -/

noncomputable section
namespace Superlinear.Recursion
open Complexity Finset
set_option synthInstance.maxSize 4096
variable {ι : Type} [Fintype ι] {k n v : ℕ}

/-- The running sum of the words before the location `p`. It starts again from 0 whenever the key changes. -/
def runningSum (key : ℕ → Word k) (word : ℕ → Word v) : (p : ℕ) → Word v
  | 0 => bin v 0
  | p + 1 => if key p = key (p + 1) then bin v (num (runningSum key word p) + num (word p)) else bin v 0

/-- In a sorted list, the running sum covers all earlier items with the same key. -/
theorem runningSum_eq {key : ℕ → Word k} {word : ℕ → Word v}
    (sorted : ∀ i j, i ≤ j → j < n → num (key i) ≤ num (key j)) :
    ∀ p < n, runningSum key word p = bin v (∑ j ∈ range p, if key j = key p then num (word j) else 0)
  | 0, _ => rfl
  | p + 1, hp => by
    rw [runningSum, runningSum_eq sorted p (by omega)]
    split_ifs with same
    · refine num_injective ?_
      rw [sum_range_succ, ite_eq_left same, ← same]
      simp only [num_bin_eq_mod, Nat.mod_add_mod]
    · -- The key has just changed, so no earlier item has it.
      refine congrArg _ (sum_eq_zero fun j hj => ite_eq_right fun eq => same (num_injective ?_)).symm
      exact le_antisymm (sorted _ _ p.le_succ hp) (eq ▸ sorted j p (Nat.le_of_lt_succ (mem_range.1 hj)) (by omega))

/-- Each running sum takes one comparison of keys and one addition. The location `p` holds the item `item p`. -/
theorem hasCirc_runningSum (item : ℕ → ι) (n k v : ℕ) :
    HasCirc (fun (x : ι → Word k × Word v) (p : Fin n) =>
      runningSum (fun j => (x (item j)).1) (fun j => (x (item j)).2) p) (Fintype.card (Fin n) * (2 * k + 8 * v)) := by
  let before (p : Fin n) : Fin n := ⟨p - 1, Nat.sub_lt_of_lt p.2⟩
  refine HasCirc.rank Fin.val (step := fun p (x, sums) =>
      if p.val = 0 then bin v 0
      else if (x (item (p - 1))).1 = (x (item p)).1 then bin v (num (sums (before p)) + num (x (item (p - 1))).2)
      else bin v 0) (fun p => by gates) (fun p x sums sums' agree => ?_) ?_
  · by_cases first : p.val = 0
    · simp only [ite_eq_left first]
    · simp only [agree (before p) (Nat.sub_one_lt first)]
  · rintro x ⟨_ | p, hp⟩ <;> simp [runningSum, before]

/-- **A linear scan.** If the `n` items are sorted by their keys in the given order, a circuit of linear size computes
their prefix sums. -/
theorem exists_scan [Nonempty ι] (order : ι ≃ Fin n) (k v : ℕ) :
    ∃ scan : (ι → Word k × Word v) → ι → Word v, HasCirc scan (n * (2 * k + 8 * v)) ∧
      ∀ x, (∀ i j, (order i).val ≤ order j → num (x i).1 ≤ num (x j).1) → scan x = prefixSums (fun i => order i) x := by
  obtain ⟨item, item_eq⟩ : ∃ item : ℕ → ι, ∀ p (h : p < n), item p = order.symm ⟨p, h⟩ :=
    ⟨fun p => if h : p < n then order.symm ⟨p, h⟩ else Classical.arbitrary ι, fun p h => dite_eq_left h⟩
  have item_order (j : ι) : item (order j) = j := (item_eq _ (order j).2).trans (order.symm_apply_apply j)
  refine ⟨_, (Circ.reindex (hasCirc_runningSum item n k v) order).mono (by simp), fun x sorted => funext fun i => ?_⟩
  refine (runningSum_eq (n := n) (fun a b le hb => sorted _ _ ?_) _ (order i).2).trans (congrArg (bin v) ?_)
  · simpa [item_eq a (by omega), item_eq b hb] using le
  · have earlier : range (order i) = (range n).filter (· < (order i).val) := by grind
    rw [earlier, sum_filter, ← Fin.sum_univ_eq_sum_range, ← order.sum_comp]
    simp only [item_order, ite_and]

end Superlinear.Recursion
