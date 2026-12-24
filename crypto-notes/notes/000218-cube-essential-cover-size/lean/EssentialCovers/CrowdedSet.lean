import EssentialCovers.Basic
import List123.Definitions
import List123.Criterion

/-!
# Every cover is crowded somewhere (Lemma 2.1)

This is the counting criterion of the companion note 000214, with the values `0` and `1` allowed for each variable. Theorem 1.1 takes
nothing else from that note.
-/

open Finset

namespace EssentialCovers

variable {K : Type} [Field K] {n : ℕ} {C : Finset (Equation K n)}

/-- The matrix of coefficients, with a row for each equation and a column for each variable. -/
def matrix (C : Finset (Equation K n)) : Matrix C (Fin n) K := .of fun e => e.val.coeff

/-- If no set is crowded, then every `k` rows have nonzero entries in at least `2k - 1` columns. -/
theorem enough_columns (uncrowded : ∀ J ⊆ C, ¬ Crowded J) (rows : Finset C) :
    2 * #rows - 1 ≤ #(List123.occurring (matrix C) rows) := by
  have same : involved (rows.image Subtype.val) = List123.occurring (matrix C) rows := by
    ext i
    simp [List123.mem_occurring, matrix]
  have count := uncrowded (rows.image Subtype.val) (image_subset_iff.2 fun e _ => e.2)
  rw [Crowded, same, card_image_of_injective _ Subtype.val_injective] at count
  omega

/-- **Lemma 2.1.** Every cover contains a crowded set. -/
theorem IsCover.exists_crowded [CharZero K] (cover : IsCover C) : ∃ J ⊆ C, Crowded J := by
  classical
  by_contra! uncrowded
  obtain ⟨y, bits, missed⟩ :=
    List123.counting_criterion K C (Fin n) (matrix C) (fun e => e.val.rhs) (fun _ => {0, 1}) (by simp)
      fun rows _ => by simpa [List123.spareValues] using enough_columns uncrowded rows
  obtain ⟨e, he, holds⟩ := cover y (by simpa [cube] using bits)
  exact missed ⟨e, he⟩ holds

end EssentialCovers
