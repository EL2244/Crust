import Mathlib
import Shared.Algebra.Representations.Young.SumOfSquares
/-! # Standard tableaux, counted by their shape below the top row (Section 10.1) -/
noncomputable section
namespace FregeModP
open Finset
open scoped Nat

/-- The paper's F_r(λ): the number of standard tableaux with `r` entries that have the shape `η` below the top row. -/
def tailCount (r : ℕ) (η : YoungDiagram) : ℕ := #{T : StandardTableau r | T.shape.tail = η}

/-- The paper's unit vector w_r. -/
def tailVector (r : ℕ) (η : YoungDiagram) : ℝ := tailCount r η / √(r !)

/-- The shapes that a tableau with `r` entries can have below the top row. These are the support of F_r and w_r. -/
def tails (r : ℕ) : Finset YoungDiagram := univ.image fun T : StandardTableau r => T.shape.tail

/-- The inner product ⟨w_r, w_r'⟩. -/
def overlap (r r' : ℕ) : ℝ := ∑ η ∈ tails r, tailVector r η * tailVector r' η

variable {r : ℕ} {η : YoungDiagram}

theorem mem_tails_iff_tailCount : η ∈ tails r ↔ tailCount r η ≠ 0 := by
  simp [tails, tailCount, filter_eq_empty_iff]

theorem tailCount_of_notMem (h : η ∉ tails r) : tailCount r η = 0 := not_not.1 (mt mem_tails_iff_tailCount.2 h)

/-- The number of entries and the shape below the top row determine the shape. -/
theorem tailCount_eq_numTableaux (T : StandardTableau r) : tailCount r T.shape.tail = T.shape.numTableaux := by
  rw [← StandardTableau.card_filter_shape T.card_shape]
  refine congrArg card (filter_congr fun S _ => ⟨fun tail => ?_, fun h => by rw [h]⟩)
  have top : S.shape.rowLen 0 = T.shape.rowLen 0 := by
    have hS := S.shape.card_tail_add_rowLen
    have hT := T.shape.card_tail_add_rowLen
    rw [StandardTableau.card_shape] at hS hT
    rw [tail] at hS
    omega
  refine YoungDiagram.ext_mem ?_
  rintro ⟨_ | i, j⟩
  · rw [YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen, top]
  · rw [← YoungDiagram.mem_tail (c := (i, j)), tail, YoungDiagram.mem_tail]

/-- There are `r !` pairs of tableaux of the same shape. -/
theorem sum_tailCount_sq (r : ℕ) : ∑ η ∈ tails r, tailCount r η ^ 2 = r ! :=
  calc ∑ η ∈ tails r, tailCount r η ^ 2
      = ∑ T : StandardTableau r, tailCount r T.shape.tail := by
        rw [← sum_fiberwise_of_maps_to' (t := tails r) fun T h => mem_image_of_mem _ h]
        exact sum_congr rfl fun η _ => by rw [sum_const, smul_eq_mul, sq, tailCount]
    _ = ∑ T : StandardTableau r, T.shape.numTableaux := by simp only [tailCount_eq_numTableaux]
    _ = ∑ μ ∈ YoungDiagram.ofCard r, μ.numTableaux ^ 2 := by
        rw [← sum_fiberwise_of_maps_to' (t := YoungDiagram.ofCard r) (by simp)]
        refine sum_congr rfl fun μ hμ => ?_
        rw [sum_const, smul_eq_mul, sq, StandardTableau.card_filter_shape (YoungDiagram.mem_ofCard.1 hμ)]
    _ = r ! := YoungDiagram.sum_numTableaux_sq r

theorem tailVector_nonneg (r : ℕ) (η : YoungDiagram) : 0 ≤ tailVector r η :=
  div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)

/-- w_r is a unit vector. -/
theorem sum_tailVector_sq (r : ℕ) : ∑ η ∈ tails r, tailVector r η ^ 2 = 1 := by
  simp only [tailVector, div_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← sum_div]
  exact (div_eq_one_iff_eq (mod_cast r.factorial_ne_zero)).2 (mod_cast sum_tailCount_sq r)

/-- The projection of w_r onto some coordinates has length at most 1. -/
theorem sum_tailVector_sq_le (r : ℕ) (s : Finset YoungDiagram) : ∑ η ∈ s, tailVector r η ^ 2 ≤ 1 :=
  calc ∑ η ∈ s, tailVector r η ^ 2
      ≤ ∑ η ∈ s ∪ tails r, tailVector r η ^ 2 :=
        sum_le_sum_of_subset_of_nonneg subset_union_left fun _ _ _ => sq_nonneg _
    _ = ∑ η ∈ tails r, tailVector r η ^ 2 :=
        (sum_subset subset_union_right fun η _ h => by simp [tailVector, tailCount_of_notMem h]).symm
    _ = 1 := sum_tailVector_sq r

end FregeModP
