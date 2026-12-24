import PlantedXor.Noise
import Shared.Complexity.Bits.Binary
import Shared.Cryptography.Noise.UniformMatrices
import Shared.LinearAlgebra.Rank

/-!
# Multiplying by uniform matrices on both sides

Any matrix of rank `r` becomes noise of inner dimension `r` in this way. A uniform matrix stays almost uniform, provided
that the product is somewhat smaller than the matrix. The paper multiplies by invertible matrices instead; with
rectangular ones the law of the noise comes out exactly.
-/

noncomputable section
namespace PlantedXor.TopUp
open Complexity Cryptography Finset Matrix
open scoped Kronecker

/-- A matrix to multiply by on the left, and one on the right. -/
abbrev Frame (n : ℕ) (X : Type) : Type := Matrix (Fin n) X F2 × Matrix X (Fin n) F2

variable {J X : Type} [Fintype J] [Fintype X] [DecidableEq X] {n : ℕ}

/-- Only the rank of a matrix survives in a uniform frame. -/
theorem law_framed (T : Matrix X X F2) : (law fun O : Frame n X => O.1 * T * O.2) = noise n T.rank := by
  generalize hr : T.rank = r
  obtain ⟨B, C, rfl, hB, hC⟩ := exists_rank_factorization hr
  obtain ⟨B', hB⟩ := rank_eq_card_width_iff_exists_left_inverse.1 (hB.trans (Fintype.card_fin r).symm)
  obtain ⟨C', hC⟩ := rank_eq_card_height_iff_exists_right_inverse.1 (hC.trans (Fintype.card_fin r).symm)
  have left : (law fun O : Matrix (Fin n) X F2 => O * B) = unif _ :=
    Noise.law_additive (fun _ _ => Matrix.add_mul ..) fun Y => ⟨Y * B', by simp only [Matrix.mul_assoc, hB, Matrix.mul_one]⟩
  have right : (law fun O : Matrix X (Fin n) F2 => C * O) = unif _ :=
    Noise.law_additive (fun _ _ => Matrix.mul_add ..) fun Y =>
      ⟨C' * Y, by simp only [← Matrix.mul_assoc, hC, Matrix.one_mul]⟩
  exact (law_congr fun O => by simp only [Matrix.mul_assoc]).trans
    (law_comp (law_pair_unif left fun _ => right) fun Y : Frame n (Fin r) => Y.1 * Y.2)

/-- The same for a family, with further noise added. -/
theorem framed_add_noise (T : J → Matrix X X F2) (r : J → ℕ) :
    ((unif (J → Frame n X)).bind fun O => (Law.pi fun j => noise n (r j)).map fun N j => (O j).1 * T j * (O j).2 + N j) =
      Law.pi fun j => noise n ((T j).rank + r j) := by
  simp only [noise_add, ← law_framed, law_bind]
  rw [Law.pi_bind, unif_fun]
  exact Law.bind_congr _ fun O => (Law.pi_map _ fun j N => (O j).1 * T j * (O j).2 + N).symm

/-- A frame of full rank takes uniform matrices to uniform matrices. -/
theorem law_framed_unif {O : Frame n X} (left : ∀ s, O.1ᵀ *ᵥ s = 0 → s = 0) (right : ∀ s, O.2 *ᵥ s = 0 → s = 0) :
    (law fun U : Matrix X X F2 => O.1 * U * O.2) = unif (Square n) := by
  obtain ⟨B, hB⟩ := rank_eq_card_height_iff_exists_right_inverse.1
    ((rank_transpose O.1).symm.trans (rank_eq_card_width_iff.2 left))
  obtain ⟨C, hC⟩ := rank_eq_card_width_iff_exists_left_inverse.1 (rank_eq_card_width_iff.2 right)
  refine Noise.law_additive (fun _ _ => by rw [Matrix.mul_add, Matrix.add_mul]) fun Y => ⟨B * Y * C, ?_⟩
  calc O.1 * (B * Y * C) * O.2 = O.1 * B * Y * (C * O.2) := by simp only [Matrix.mul_assoc]
    _ = Y := by rw [hB, hC, Matrix.one_mul, Matrix.mul_one]

/-- A uniform family in uniform frames is almost uniform, even given the frames. -/
theorem close_framed : Close (Fintype.card J * (2 * (2 ^ n / 2 ^ Fintype.card X)))
    ((unif (J → Frame n X)).bind fun O => law fun U : J → Matrix X X F2 => (O, fun j => (O j).1 * U j * (O j).2))
    ((unif (J → Frame n X)).prod (unif (J → Square n))) := by
  let bad (O : Frame n X) : Prop := (¬∀ s, O.1ᵀ *ᵥ s = 0 → s = 0) ∨ ¬∀ s, O.2 *ᵥ s = 0 → s = 0
  have rare : (unif (Frame n X)).pr bad ≤ 2 * (2 ^ n / 2 ^ Fintype.card X) := by
    refine (Law.pr_or_le _ _ _).trans ((add_le_add ?_ ?_).trans_eq (two_mul _).symm)
    · exact (pr_unif_fst fun A : Matrix (Fin n) X F2 => ¬∀ s, Aᵀ *ᵥ s = 0 → s = 0).trans_le
        (Noise.pr_dependent_rows.trans_eq (by simp))
    · exact (pr_unif_snd fun A : Matrix X (Fin n) F2 => ¬∀ s, A *ᵥ s = 0 → s = 0).trans_le
        (Noise.pr_dependent_columns.trans_eq (by simp))
  refine (Close.of_bad _ (bad := fun O : J → Frame n X => ∃ j, bad (O j)) fun O good => ?_).mono
    (Law.pr_exists_le_card_mul_const _ fun j => ?_)
  · refine law_comp (law_pi_unif (X := fun j (U : Matrix X X F2) => (O j).1 * U * (O j).2) fun j => ?_) (Prod.mk O)
    exact law_framed_unif (not_not.1 fun h => good ⟨j, .inl h⟩) (not_not.1 fun h => good ⟨j, .inr h⟩)
  · rw [unif_fun]
    exact (Law.pr_pi_apply (fun _ => unif (Frame n X)) j bad).trans_le rare

/-! ## A matrix whose rank is a given number -/

/-- Block number `i` of this diagonal matrix has rank `2 ^ i`, if the blocks are large enough. -/
def doubling (b W : ℕ) : Matrix (Fin b × Fin W) (Fin b × Fin W) F2 :=
  diagonal fun x => if x.2.val < 2 ^ x.1.val then 1 else 0

/-- The binary digits of `r` select blocks of total rank `r`. -/
theorem rank_doubling {b W r : ℕ} (digits : r < 2 ^ b) (le : r ≤ W) :
    (doubling b W * (diagonal (bin b r) ⊗ₖ (1 : Matrix (Fin W) (Fin W) F2))).rank = r := by
  rw [doubling, ← diagonal_one, diagonal_kronecker_diagonal, diagonal_mul_diagonal, rank_diagonal, Fintype.card_subtype,
    card_filter, Fintype.sum_prod_type]
  refine Eq.trans (sum_congr rfl fun i _ => ?_) (num_bin digits)
  have fits : (bin b r i).val * 2 ^ i.val ≤ W :=
    (single_le_sum (f := fun i => (bin b r i).val * 2 ^ i.val) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans
      ((num_bin digits).trans_le le)
  rcases F2.eq_zero_or_one (bin b r i) with h | h
  · simp [h]
  · simpa [h, ZMod.val_one, Fin.card_filter_val_lt] using fits

end PlantedXor.TopUp
