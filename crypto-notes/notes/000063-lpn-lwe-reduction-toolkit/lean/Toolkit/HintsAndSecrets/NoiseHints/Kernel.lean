import Toolkit.Background
import Shared.LinearAlgebra.RankNormalForm
/-!
# The kernel of the hint matrix

Let `Y` be a generalized inverse of `Z`, so that `Z Y Z = Z`. Then `u ↦ u - Y Z u` is a projection onto the kernel of `Z`.
This is how the reduction draws from the kernel. Together with the columns of a uniform matrix, the kernel almost always
spans the whole space.
-/
namespace Toolkit.NoiseHints
noncomputable section
open Classical Law Matrix
open Fintype (card)
variable {F k m n : Type} [Field F] [Fintype k] [Fintype m] [Fintype n] {Z : Matrix k m F} {Y : Matrix m k F}

/-- The columns of `U - Y Z U` lie in the kernel of `Z`. -/
theorem in_kernel (hY : Z * Y * Z = Z) (U : Matrix m k F) : Z * (U - Y * (Z * U)) = 0 := by
  simp only [Matrix.mul_sub, ← Matrix.mul_assoc, hY, sub_self]

/-- The kernel of `Z` and the columns of `A` span the whole space. That is, `Z A` has the same rank as `Z`. -/
def Spans (Z : Matrix k m F) (A : Matrix m n F) : Prop := ∀ u, ∃ s, Z *ᵥ (A *ᵥ s) = Z *ᵥ u

variable [Fintype F]

/-- A uniform `k × n` matrix has a right inverse, except with probability `|F| ^ (k - n)`. -/
theorem pr_no_right_inverse (wide : card k ≤ card n) :
    ((unif (Matrix k n F)).pr fun C => ¬ ∃ X : Matrix n k F, C * X = 1) ≤ (card F : ℝ)⁻¹ ^ (card n - card k) := by
  rw [inv_pow_sub₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero) wide, inv_mul_eq_div]
  simpa only [← rank_eq_card_height_iff_exists_right_inverse, rank_eq_card_height_iff, mulVec_transpose]
    using Cryptography.Noise.pr_dependent_rows (F := F) (ι := k) (κ := n)

/-- A uniform matrix spans the space together with the kernel, except with probability `|F| ^ (k - n)`. -/
theorem pr_not_spans (hY : Z * Y * Z = Z) (wide : card k ≤ card n) :
    ((unif (Matrix m n F)).pr fun A => ¬ Spans Z A) ≤ (card F : ℝ)⁻¹ ^ (card n - card k) := by
  -- The part of `A` that `Z` sees can be replaced by a fresh uniform matrix `C`.
  have redraw (f : Matrix m n F → ℝ) : (unif _).ex f
      = (unif (Matrix m n F)).ex fun A => (unif (Matrix k n F)).ex fun C => f (A + Y * (C + -(Z * A))) := by
    rw [ex_congr _ fun A => ex_unif_add_right (-(Z * A)) fun C => f (A + Y * C), ex_comm]
    simp only [ex_unif_add_right, ex_const]
  -- Then it is enough that `C` has a right inverse.
  have enough (A : Matrix m n F) (C : Matrix k n F) :
      (∃ X : Matrix n k F, C * X = 1) → Spans Z (A + Y * (C + -(Z * A))) := by
    rintro ⟨X, hX⟩ u
    have ZYZ (v) : Z *ᵥ (Y *ᵥ (Z *ᵥ v)) = Z *ᵥ v := by simp only [mulVec_mulVec, ← Matrix.mul_assoc, hY]
    have CX (v) : C *ᵥ (X *ᵥ v) = v := by rw [mulVec_mulVec, hX, one_mulVec]
    refine ⟨X *ᵥ (Z *ᵥ u), ?_⟩
    simp only [add_mulVec, mulVec_add, neg_mulVec, mulVec_neg, ← mulVec_mulVec, ZYZ, CX]
    abel
  rw [pr, redraw]
  exact ex_le_const _ fun A => (pr_mono _ fun C => mt (enough A C)).trans (pr_no_right_inverse wide)

/-- If they span, then a uniform combination of the columns plus a uniform vector of the kernel is uniform. -/
theorem Spans.uniform_sum {A : Matrix m n F} (spans : Spans Z A) (Y : Matrix m k F) (f : (m → F) → ℝ) :
    ((unif (n → F)).ex fun s => (unif (m → F)).ex fun u => f (A *ᵥ s + (u - Y *ᵥ (Z *ᵥ u))))
      = (unif (m → F)).ex f := by
  rw [← ex_unif_pair fun p : (n → F) × (m → F) => f (A *ᵥ p.1 + (p.2 - Y *ᵥ (Z *ᵥ p.2)))]
  refine ex_unif_onto (fun p : (n → F) × (m → F) => A *ᵥ p.1 + (p.2 - Y *ᵥ (Z *ᵥ p.2))) (fun _ _ => ?_) (fun u => ?_) f
  · simp only [Prod.fst_add, Prod.snd_add, mulVec_add]; abel
  · obtain ⟨s, hs⟩ := spans u
    exact ⟨(s, u - A *ᵥ s), by simp only [mulVec_sub, hs]; abel⟩

end
end Toolkit.NoiseHints
