import Shared.LinearAlgebra.Binomial

/-! # A small subset has a short name -/

namespace EvaluationWithoutOT
open Finset

/-- If the members of `U` can be numbered with `b` bits, then its subsets with at most `n` members can be with
`(b + 1) n` bits. -/
theorem exists_numbering_of_subsets {α : Type} {U : Finset α} {b : ℕ} (few : #U ≤ 2 ^ b) (n : ℕ) :
    ∃ name : ℕ → Finset α, ∀ h ⊆ U, #h ≤ n → ∃ i < 2 ^ ((b + 1) * n), name i = h := by
  classical
  let V := (range (n + 1)).biUnion U.powersetCard
  have short : #V ≤ 2 ^ ((b + 1) * n) := calc
    #V ≤ ∑ k ∈ range (n + 1), (#U).choose k := card_biUnion_le.trans (by simp)
    _ ≤ (#U + 1) ^ n := Nat.sum_choose_le_add_one_pow ..
    _ ≤ _ := by rw [pow_mul]; gcongr; grind
  refine ⟨fun i => V.toList.getD i ∅, fun h sub le => ?_⟩
  obtain ⟨i, hi, e⟩ := List.getElem_of_mem (show h ∈ V.toList by simp [V, sub, le])
  exact ⟨i, (V.length_toList ▸ hi).trans_le short, (List.getD_eq_getElem _ _ hi).trans e⟩

end EvaluationWithoutOT
