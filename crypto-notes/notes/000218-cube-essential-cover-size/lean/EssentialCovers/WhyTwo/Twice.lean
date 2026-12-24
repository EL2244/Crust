import EssentialCovers.Background
import EssentialCovers.WhyTwo.Terms
import List123.Applications.Permanents
import List123.Splitting

/-!
# Cancellation costs at most a factor of two (Section 3.2)

The first theorem is the paper's explanation of the factor of two: it follows from the splitting theorem by writing every row twice.
The second gains the last unit, for which the paper refers to the companion note 000214, and so do we.
-/

open Finset

namespace EssentialCovers

variable {K : Type} [Field K] [CharZero K] {n : ℕ} {C : Finset (Equation K n)}

/-- If every `k` equations involve at least `2k` variables, then some term survives. -/
theorem exists_survives_of_two_each (hall : ∀ J ⊆ C, 2 * #J ≤ #(involved J)) : ∃ v, Survives C v := by
  -- Write every row twice. Hall's theorem matches the rows with different columns, so there is no zero on the diagonal.
  obtain ⟨w, matched⟩ := exists_multiple_matching 2 Equation.vars hall
  -- This square matrix splits into a nonzero determinant and a nonzero permanent.
  obtain ⟨k, l, rows, cols, det, per⟩ := List123.splitting_theorem K (C × Fin 2) ((matrix C).submatrix Prod.fst w)
    ⟨1, fun p => Equation.mem_vars.1 (matched p)⟩
  -- The determinant cannot take both copies of a row, so the permanent keeps one.
  have kept (e : C) : ∃ r, (rows (.inr r)).1 = e := by
    obtain ⟨r₀ | r₀, first⟩ := rows.surjective (e, 0)
    on_goal 2 => exact ⟨r₀, by rw [first]⟩
    obtain ⟨r₁ | r₁, second⟩ := rows.surjective (e, 1)
    on_goal 2 => exact ⟨r₁, by rw [second]⟩
    have different : r₀ ≠ r₁ := fun same => by simp [same, second] at first
    exact absurd (Matrix.det_zero_of_row_eq different (by ext; simp [first, second])) det
  choose copy hcopy using kept
  -- Expanding along the surplus copies leaves a nonzero permanent with each row exactly once.
  obtain ⟨c, nonzero⟩ := exists_permanent_submatrix_ne_zero per (rows := copy) fun e e' same => by
    rw [← hcopy e, same, hcopy]
  refine ⟨c.trans (.trans .inr (cols.toEmbedding.trans w)), survives_iff_permanent.2 ?_⟩
  convert nonzero using 2
  ext e e'
  simp [hcopy]

/-- One variable fewer is enough: some term survives unless some set is crowded. -/
theorem exists_survives (uncrowded : ∀ J ⊆ C, ¬ Crowded J) : ∃ v, Survives C v :=
  (List123.hasFullPermanentRank_of_count (matrix C) fun rows _ => enough_columns uncrowded rows).imp
    fun _ => survives_iff_permanent.2

end EssentialCovers
