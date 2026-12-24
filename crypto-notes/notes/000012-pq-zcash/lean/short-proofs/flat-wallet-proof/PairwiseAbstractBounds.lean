import PairwiseKernelModules
import PairwiseRankThreeLemma
import PairwiseTwoPlanes
import SharpSplitMain

/-! A tail sum and an averaging lemma for the staggered test. -/
open Polynomial Finset Module
namespace SampledLists
open PinProtocolCounts
open UniformProbability (Pr Pr_mono Pr_false Pr_nonneg)

def tailB (n t0 ρ1 : ℕ) (Q : ℚ) : ℚ := ∑ ρ ∈ Ico ρ1 t0, (∑ u ∈ range (ρ + 1), (n.choose u : ℚ)) / Q ^ ρ

open Classical in
lemma avg {β : Type} (S : Finset β) (w : β → ℚ) (hw : ∀ i, 0 ≤ w i) (rel : β → β → Prop) {al : ℚ} (h0 : 0 < al)
    (h : ∑ i ∈ S, ∑ j ∈ S, (if rel i j then w i * w j else 0) ≤ al ^ 2) :
    ∑ i ∈ S, w i ≤ al ∨ ∃ j ∈ S, ∑ i ∈ S, (if rel i j then w i else 0) ≤ al := by
  by_contra! n
  rw [sum_comm] at h
  have := (sum_le_sum (f := fun j => al * w j) fun j hj => (mul_le_mul_of_nonneg_right (n.2 j hj).le
    (hw j)).trans (le_of_eq (by rw [sum_mul]; simp only [ite_mul, zero_mul]))).trans h
  rw [← mul_sum] at this
  nlinarith [n.1]

end SampledLists
