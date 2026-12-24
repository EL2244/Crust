import Shared.Complexity.PolyTime.Calculus.Matrix
import Shared.Complexity.PolyTime.Binary.Nat
import SuperlinearShares.Selectors.Embedding

/-!
# The access structure of sums is explicit

This is Lemma 10.5. Dynamic programming finds the size and the sum of every subset of the parties in `Y`.
-/

noncomputable section

namespace SuperlinearShares

open Finset Party Complexity

variable {N m d : ℕ}

/-- The dynamic program. Its state is the set of the pairs of a size and a sum modulo `N` that have been reached. -/
def sizesAndSums (l : List (Fin N)) : Finset (Fin (N + 1) × Fin N) :=
  l.foldr (β := Finset (Fin (N + 1) × Fin N)) (init := {x | x.1.val = 0 ∧ x.2.val = 0}) fun j reached =>
    {x | x ∈ reached ∨ ∃ x' ∈ reached, x.1.val = x'.1.val + 1 ∧ x.2.val = (j.val + x'.2.val) % N}

theorem mem_sizesAndSums {l : List (Fin N)} (distinct : l.Nodup) (x : Fin (N + 1) × Fin N) :
    x ∈ sizesAndSums l ↔ ∃ Z ⊆ l.toFinset, x.1.val = #Z ∧ x.2.val = (∑ j ∈ Z, j.val) % N := by
  induction l generalizing x with
  | nil => simp [sizesAndSums]
  | cons j l ih =>
    obtain ⟨new, distinct⟩ := List.nodup_cons.1 distinct
    rw [sizesAndSums, List.foldr_cons, ← sizesAndSums, mem_filter]
    simp only [ih distinct, mem_univ, true_and, List.toFinset_cons]
    constructor
    · rintro (⟨Z, sub, h⟩ | ⟨x', ⟨Z, sub, size', sum'⟩, size, sum⟩)
      · exact ⟨Z, sub.trans (subset_insert _ _), h⟩
      · have hj : j ∉ Z := fun h => new (List.mem_toFinset.1 (sub h))
        exact ⟨insert j Z, insert_subset_insert _ sub, by rw [card_insert_of_notMem hj, size, size'],
          by rw [sum_insert hj, sum, sum', Nat.add_mod_mod]⟩
    · rintro ⟨Z, sub, size, sum⟩
      by_cases hj : j ∈ Z
      · have smaller := card_erase_add_one hj
        exact .inr ⟨(⟨#(Z.erase j), by omega⟩, ⟨(∑ i ∈ Z.erase j, i.val) % N, Nat.mod_lt _ j.pos⟩),
          ⟨Z.erase j, subset_insert_iff.1 sub, rfl, rfl⟩, size.trans smaller.symm,
          by rw [sum, Nat.add_mod_mod, add_sum_erase _ _ hj]⟩
      · exact .inl ⟨Z, (subset_insert_iff_of_notMem hj).1 sub, size, sum⟩

theorem sumStructure_authorized_iff_reached (A : Finset (Party m (2 * m) ⊕ Fin (2 * m))) :
    (sumStructure m d).Authorized A ↔
      ∃ x ∈ sizesAndSums ((List.finRange (2 * m)).filter fun j => .inl (y j) ∈ A), ∃ a b : Fin m,
        x.1.val = (a.val + b.val) % m + d ∧ .inr x.2 ∈ A ∧ .inl (p a) ∈ A ∧ ∀ b' ≠ b, .inl (q b') ∈ A := by
  have present (a b Z) : (∀ v ∈ coalition a b Z, .inl v ∈ A) ↔ .inl (p a) ∈ A ∧ (∀ b' ≠ b, .inl (q b') ∈ A) ∧
      Z ⊆ ((List.finRange (2 * m)).filter fun j => .inl (y j) ∈ A).toFinset := by
    simp [subset_iff]
  simp only [sumStructure, present, mem_sizesAndSums ((List.nodup_finRange _).filter _)]
  constructor
  · rintro ⟨a, b, Z, c, size, sum, hc, hp, hq, hy⟩
    exact ⟨(⟨#Z, Nat.lt_succ_of_le (by simpa using card_le_univ Z)⟩, c), ⟨Z, hy, rfl, sum.symm⟩, a, b, size, hc, hp, hq⟩
  · rintro ⟨x, ⟨Z, hy, card, sum⟩, a, b, size, hc, hp, hq⟩
    exact ⟨a, b, Z, x.2, card.symm.trans size, sum.symm, hc, hp, hq, hy⟩

/-- **Lemma 10.5.** -/
theorem polyDecidable_sumStructure : PolyDecidable
    {x : Σ m, ℕ × Finset (Party m (2 * m) ⊕ Fin (2 * m)) | (sumStructure x.1 x.2.1).Authorized x.2.2} := by
  simp only [sumStructure_authorized_iff_reached]
  polytime

end SuperlinearShares
