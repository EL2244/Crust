import Mathlib

/-!
# The counts of a vector

The counts say how often each value occurs. They determine a vector up to order, and any counts are those of a
nondecreasing vector.
-/

namespace OneInstance
open Finset

section
variable {ι κ α : Type} [Fintype ι] [Fintype κ] [DecidableEq α]

/-- How often the value `b` occurs in `x`. -/
def counts (x : ι → α) (b : α) : ℕ := #{i | x i = b}

theorem counts_reorder (x : ι → α) (π : κ ≃ ι) : counts (fun k => x (π k)) = counts x :=
  funext fun _ => card_equiv π (by simp)

theorem counts_append (x : ι → α) (y : κ → α) (b : α) : counts (Sum.elim x y) b = counts x b + counts y b := by
  simp only [counts, card_filter]
  exact Fintype.sum_sum_type _

theorem sum_counts [Fintype α] (x : ι → α) : ∑ b, counts x b = Fintype.card ι :=
  (card_eq_sum_card_fiberwise fun _ _ => mem_univ _).symm

theorem prod_by_counts [Fintype α] {M : Type} [CommMonoid M] (x : ι → α) (φ : α → M) :
    ∏ i, φ (x i) = ∏ b, φ b ^ counts x b := by
  simp [← prod_fiberwise' univ x φ, counts]

theorem sum_by_counts [Fintype α] {R : Type} [Semiring R] (x : ι → α) (φ : α → R) :
    ∑ i, φ (x i) = ∑ b, counts x b * φ b := by
  simp [← sum_fiberwise' univ x φ, counts]

/-- Two vectors with the same counts differ only in order. -/
theorem exists_reorder {x y : ι → α} (same : counts x = counts y) : ∃ π : Equiv.Perm ι, ∀ i, y (π i) = x i :=
  ⟨Equiv.ofFiberEquiv (f := x) (g := y) fun b =>
      Fintype.equivOfCardEq (by simpa only [Fintype.card_subtype, counts] using congrFun same b),
    Equiv.ofFiberEquiv_map _⟩

end

/-- Writing down `c 0` zeros, `c 1` ones and so on gives a nondecreasing vector with the counts `c`. -/
theorem exists_nondecreasing {k N : ℕ} (c : Fin k → ℕ) (total : ∑ b, c b = N) :
    ∃ f : Fin N → Fin k, List.ofFn f = (List.finRange k).flatMap (fun b => List.replicate (c b) b) ∧
      Monotone f ∧ counts f = c := by
  have sums (φ : Fin k → ℕ) : (((List.finRange k).flatMap fun b => List.replicate (c b) b).map φ).sum = ∑ b, c b * φ b := by
    rw [Fin.sum_univ_def]
    induction List.finRange k with
    | nil => rfl
    | cons b l rest => simp [List.flatMap_cons, rest]
  have sorted : ((List.finRange k).flatMap fun b => List.replicate (c b) b).SortedLE :=
    (List.pairwise_flatMap.2 ⟨by simp, (List.pairwise_le_finRange k).imp (by simp +contextual)⟩).sortedLE
  generalize (List.finRange k).flatMap (fun b => List.replicate (c b) b) = l at sums sorted ⊢
  obtain rfl : l.length = N := by simpa [total] using sums fun _ => 1
  refine ⟨l.get, List.ofFn_get l, sorted.monotone_get, funext fun b => ?_⟩
  rw [counts, card_filter]
  exact (Fin.sum_univ_fun_getElem l fun a => if a = b then 1 else 0).trans (by simp [sums])

end OneInstance
