import Superlinear.Definitions
import Shared.Complexity.Bits.Basic
import Shared.LinearAlgebra.Rank
import Shared.Probability.Fourier.Binary

/-! # Characters of matrices (Section 21.2)

The characters of the square matrices over F₂ are indexed by matrices `Ξ` of the same shape. On a sum of `j` random
matrices of rank one, a character of rank `ρ` has the mean `2 ^ (-jρ)`. We use this fact twice: for small `j`, to
interpolate, and for large `j`, to see that the sum is nearly uniform. -/

noncomputable section
namespace Superlinear.LinearSystems
open Complexity Finset Matrix

/-- Square matrices over F₂. -/
abbrev Square (m : ℕ) : Type := Matrix (Fin m) (Fin m) F2

/-- Two arrays `Y` and `Z`, each with a word of `m` bits at every position in `P`. -/
abbrev TwoArrays (P : Type) (m : ℕ) : Type := (P → Word m) × (P → Word m)

variable {m : ℕ} {J : Type} [Fintype J]

theorem card_square (m : ℕ) : Fintype.card (Square m) = 2 ^ (m * m) := by
  rw [card_eq_two_pow_len]
  simp

/-- The sign of the linear form `Ξ` in the entries of `M`. -/
def character (Ξ M : Square m) : ℝ := bitSign (∑ i, Ξ i ⬝ᵥ M i)

theorem character_comm (Ξ M : Square m) : character Ξ M = character M Ξ :=
  congrArg bitSign (sum_congr rfl fun _ _ => dotProduct_comm _ _)

theorem character_add (Ξ Ξ' M : Square m) : character (Ξ + Ξ') M = character Ξ M * character Ξ' M := by
  simp only [character, dotProduct, Matrix.add_apply, add_mul, sum_add_distrib, bitSign_add]

@[simp] theorem character_zero (M : Square m) : character 0 M = 1 := by simp [character, dotProduct]

@[simp] theorem abs_character (Ξ M : Square m) : |character Ξ M| = 1 := abs_bitSign _

/-- On a uniform matrix, every character but the trivial one has the mean zero. -/
theorem ex_character (Ξ : Square m) : (unif (Square m)).ex (character Ξ) = if Ξ = 0 then 1 else 0 := by
  obtain ⟨Ξ, rfl⟩ := Matrix.of.surjective Ξ
  rw [← ex_unif_equiv Matrix.of]
  show (unif (Fin m → Word m)).ex (fun M => bitSign (∑ i, Ξ i ⬝ᵥ M i)) = _
  simp only [bitSign_sum]
  rw [ex_unif_prod fun i (row : Word m) => bitSign (Ξ i ⬝ᵥ row)]
  simp only [Cube.ex_bitSign_dotProduct, Fintype.prod_boole]
  exact ite_cond_congr (propext funext_iff.symm)

/-- The characters are orthogonal. -/
theorem sum_character_mul (M N : Square m) :
    ∑ Ξ, character Ξ M * character Ξ N = if M = N then (Fintype.card (Square m) : ℝ) else 0 := by
  simp only [character_comm _ M, character_comm _ N, ← character_add]
  rw [sum_eq_card_mul_ex_unif, ex_character]
  simp [LinearBits.add_eq_zero]

/-! ## Sums of matrices of rank one -/

/-- The matrix `Yᵀ Z = ∑ j, Y j ⊗ Z j`, a sum of matrices of rank at most one. -/
def outerSum (Y Z : J → Word m) : Square m := (of Y)ᵀ * of Z

/-- The distribution of this sum for uniform words. -/
def randomOuterSum (J : Type) [Fintype J] (m : ℕ) : Law (Square m) :=
  (unif (J → Word m)).bind fun Z => (unif (J → Word m)).map fun Y => outerSum Y Z

theorem ex_randomOuterSum (f : Square m → ℝ) : (randomOuterSum J m).ex f =
    (unif (J → Word m)).ex fun Z => (unif (J → Word m)).ex fun Y => f (outerSum Y Z) := rfl

/-- A linear form in the entries of the sum is a bilinear form in the words. -/
theorem character_outerSum (Ξ : Square m) (Y Z : J → Word m) :
    character Ξ (outerSum Y Z) = bitSign (∑ j, Y j ⬝ᵥ Ξ *ᵥ Z j) := by
  simp only [character, outerSum, dotProduct, mulVec, Matrix.mul_apply, transpose_apply, of_apply, mul_sum]
  rw [sum_comm (s := (univ : Finset J))]
  exact congrArg _ (sum_congr rfl fun l _ =>
    sum_comm.trans (sum_congr rfl fun j _ => sum_congr rfl fun l' _ => by ring))

theorem pr_mulVec_eq_zero (Ξ : Square m) : ((unif (Word m)).pr fun z => Ξ *ᵥ z = 0) = 1 / 2 ^ Ξ.rank := by
  generalize rank : Ξ.rank = ρ
  obtain ⟨B, C, rfl, hB, hC⟩ := exists_rank_factorization rank
  have injective := rank_eq_card_width_iff.1 (hB.trans (Fintype.card_fin ρ).symm)
  have onto := rank_eq_card_height_iff_surjective.1 (hC.trans (Fintype.card_fin ρ).symm)
  have kernel (z : Word m) : (B * C) *ᵥ z = 0 ↔ C *ᵥ z = 0 := by
    rw [← mulVec_mulVec]
    exact ⟨injective _, fun h => by rw [h, mulVec_zero]⟩
  simp only [kernel]
  exact (pr_eq_of_unif (law_of_surjective (AddMonoidHom.mk' C.mulVec (mulVec_add C)) onto) 0).trans (by simp)

/-- **The mean of a character on a random sum.** The mean over `Y` vanishes unless every word of `Z` is in the kernel of
`Ξ`. -/
theorem ex_character_randomOuterSum (Ξ : Square m) :
    (randomOuterSum J m).ex (character Ξ) = (1 / 2 ^ Ξ.rank) ^ Fintype.card J := by
  have inner (Z : J → Word m) : ((unif (J → Word m)).ex fun Y => character Ξ (outerSum Y Z)) =
      ∏ j, if Ξ *ᵥ Z j = 0 then 1 else 0 := by
    simp only [character_outerSum, bitSign_sum, dotProduct_comm _ (Ξ *ᵥ _)]
    rw [ex_unif_prod fun j (y : Word m) => bitSign (Ξ *ᵥ Z j ⬝ᵥ y)]
    exact prod_congr rfl fun j _ => Cube.ex_bitSign_dotProduct _
  simp only [ex_randomOuterSum, inner]
  rw [ex_unif_prod fun (_ : J) (z : Word m) => if Ξ *ᵥ z = 0 then 1 else 0, ← Law.pr_eq, pr_mulVec_eq_zero,
    prod_const, card_univ]

end Superlinear.LinearSystems
