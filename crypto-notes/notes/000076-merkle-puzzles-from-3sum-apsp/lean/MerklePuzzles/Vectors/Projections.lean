import Shared.Probability.RandomLinear

/-!
# Counting zero vectors by their projections

The zero vector is orthogonal to every vector, and any other vector to a fraction `1 / q` of them. So the number of zero
vectors in a family is determined by the total number of its scalar projections that vanish. Both the Fourier transform
and matrix multiplication count such projections.
-/

namespace MerklePuzzles
open Finset

variable {F ι I : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype ι] [DecidableEq ι] [Fintype I]

/-- The number of vectors that are orthogonal to `v`. -/
theorem card_orthogonal (v : ι → F) :
    Fintype.card F * (univ.filter fun μ : ι → F => μ ⬝ᵥ v = 0).card =
      Fintype.card (ι → F) * (1 + (Fintype.card F - 1) * if v = 0 then 1 else 0) := by
  have pos : 0 < Fintype.card F := Fintype.card_pos
  split_ifs with zero
  · rw [mul_one, Nat.add_sub_cancel' pos, filter_true_of_mem fun μ _ => by simp [zero], card_univ, mul_comm]
  have chance : (unif (ι → F)).pr (· ⬝ᵥ v = 0) = (unif F).mass 0 := congrArg (·.mass 0) (law_dotProduct_left zero)
  rw [pr_unif, mass_unif, div_eq_div_iff (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (Nat.cast_ne_zero.2 pos.ne'),
    one_mul] at chance
  rw [mul_zero, add_zero, mul_one, mul_comm]
  exact_mod_cast chance

/-- The number of zero vectors, from the number of projections that vanish. -/
theorem card_zeros (v : I → ι → F) :
    (univ.filter fun i => v i = 0).card =
      (Fintype.card F * (∑ μ : ι → F, (univ.filter fun i => μ ⬝ᵥ v i = 0).card) / Fintype.card (ι → F) -
        Fintype.card I) / (Fintype.card F - 1) := by
  have swap : ∑ μ : ι → F, (univ.filter fun i => μ ⬝ᵥ v i = 0).card =
      ∑ i, (univ.filter fun μ : ι → F => μ ⬝ᵥ v i = 0).card := by
    simp only [card_filter]; exact sum_comm
  rw [swap, mul_sum]
  simp only [card_orthogonal]
  rw [← mul_sum, Nat.mul_div_cancel_left _ Fintype.card_pos, sum_add_distrib, ← mul_sum, ← card_filter, sum_const,
    card_univ, smul_eq_mul, mul_one, Nat.add_sub_cancel_left,
    Nat.mul_div_cancel_left _ (Nat.sub_pos_of_lt Fintype.one_lt_card)]

end MerklePuzzles
