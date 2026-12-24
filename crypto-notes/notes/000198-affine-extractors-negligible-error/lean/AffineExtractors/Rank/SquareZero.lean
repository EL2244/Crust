import Shared.LinearAlgebra.RankBlocks
import Shared.LinearAlgebra.RankNormalForm

/-!
# Matrices with square zero

If `A² = 0`, then the size of `A` exceeds twice its rank by the dimension of its homology `ker A / im A`. In
characteristic 2 the matrix `A ⊗ 1 + 1 ⊗ B` again has square zero, and its homology is the tensor product of those of
`A` and `B`.

The paper sees this by counting Jordan blocks of size one. We use the projection onto these blocks, which is described
by equations that pass to tensor products.
-/

namespace AffineExtractors

open Kronecker Matrix

variable {𝕃 m n : Type} [Field 𝕃] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
  {A E : Matrix m m 𝕃} {B F : Matrix n n 𝕃}

/-- `A` has square zero, and `E` is a projection onto a complement of its image inside its kernel. -/
structure IsHomology (A E : Matrix m m 𝕃) : Prop where
  square_zero : A * A = 0
  projection : E * E = E
  into_kernel : A * E = 0
  kills_image : E * A = 0
  homotopy : ∃ G, A * G + G * A + E = 1

theorem exists_isHomology (square_zero : A * A = 0) : ∃ E, IsHomology A E := by
  obtain ⟨G, inverse⟩ := A.exists_mul_mul_eq_self
  have h₁ (M : Matrix m m 𝕃) : M * A * A = 0 := by rw [mul_assoc, square_zero, mul_zero]
  have h₂ (M : Matrix m m 𝕃) : M * A * G * A = M * A := by simpa only [mul_assoc] using congrArg (M * ·) inverse
  refine ⟨(1 - A * G) * (1 - G * A), square_zero, ?_, ?_, ?_, G * (1 - G * A), ?_⟩ <;>
    simp only [mul_sub, sub_mul, mul_one, one_mul, zero_mul, ← mul_assoc, square_zero, inverse, h₁, h₂] <;> abel

theorem IsHomology.rank_eq (h : IsHomology A E) : 2 * A.rank + E.rank = Fintype.card m := by
  obtain ⟨G, homotopy⟩ := h.homotopy
  -- `A * G + E` is a projection onto the kernel of `A`.
  have kernel : A * (A * G + E) = 0 := by simp [mul_add, ← mul_assoc, h.square_zero, h.into_kernel]
  have homology : E * (A * G + E) = E := by simp [mul_add, ← mul_assoc, h.kills_image, h.projection]
  have image : (A * G + E) * A = A := by simpa [add_mul, mul_assoc, h.square_zero] using congrArg (· * A) homotopy
  apply le_antisymm
  · have frobenius := rank_mul_add_rank_mul_le E (A * G + E) A
    rw [homology, image, h.kills_image, rank_zero] at frobenius
    have := rank_add_rank_le_card_of_mul_eq_zero kernel
    omega
  · rw [← rank_one (R := 𝕃), ← homotopy, two_mul]
    exact (rank_add_le ..).trans <| Nat.add_le_add_right
      ((rank_add_le ..).trans (Nat.add_le_add (rank_mul_le_left ..) (rank_mul_le_right ..))) _

/-- The Künneth formula. -/
theorem IsHomology.kronecker [CharP 𝕃 2] (h : IsHomology A E) (h' : IsHomology B F) :
    IsHomology (A ⊗ₖ 1 + 1 ⊗ₖ B) (E ⊗ₖ F) := by
  obtain ⟨AA, EE, AE, EA, G, hG⟩ := h
  obtain ⟨BB, FF, BF, FB, H, hH⟩ := h'
  have two (M : Matrix (m × n) (m × n) 𝕃) : M + M = 0 := Matrix.ext fun _ _ => CharTwo.add_self_eq_zero _
  refine ⟨?_, ?_, ?_, ?_, G ⊗ₖ 1 + E ⊗ₖ H, ?_⟩ <;>
    simp only [mul_add, add_mul, ← mul_kronecker_mul, mul_one, one_mul, AA, EE, AE, EA, BB, FF, BF, FB, zero_kronecker,
      kronecker_zero, add_zero, zero_add, two]
  calc _ = (A * G + G * A) ⊗ₖ 1 + E ⊗ₖ (B * H + H * B + F) + (G ⊗ₖ B + G ⊗ₖ B) := by
        simp only [add_kronecker, kronecker_add]
        abel
    _ = 1 := by rw [two, add_zero, hH, ← add_kronecker, hG, one_kronecker_one]

end AffineExtractors
