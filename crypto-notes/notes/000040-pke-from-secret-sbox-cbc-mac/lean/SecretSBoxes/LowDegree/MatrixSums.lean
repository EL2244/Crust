import SecretSBoxes.LowDegree.Talagrand
import Shared.LinearAlgebra.SingularValues
import Shared.Probability.Matrix.Azuma

/-!
# The norm of a sum of independent matrices

Add `n` independent matrices with mean zero, norm at most one and at most `2 ^ k` rows. The norm of the sum has mean
`O(√(n k))`. The paper takes this from the matrix Bernstein inequality, and Hoeffding's does as well. Talagrand's inequality
then gives an exponential tail.
-/

noncomputable section
namespace SecretSBoxes.LowDegree
open Real Matrix Finset

variable {ι α d : Type}

/-- The symmetric matrix with the blocks `A` and `Aᵀ` off its diagonal. -/
def dilation : Matrix d d ℝ →+ Matrix (d ⊕ d) (d ⊕ d) ℝ :=
  .mk' (fun A => fromBlocks 0 A Aᵀ 0) fun A B => by simp [fromBlocks_add]

variable [Fintype d]

theorem opNorm_dilation (A : Matrix d d ℝ) : (dilation A).opNorm = A.opNorm := by
  have image (g f : d → ℝ) : l2Norm (dilation A *ᵥ Sum.elim g f) ^ 2 = l2Norm (A *ᵥ f) ^ 2 + l2Norm (Aᵀ *ᵥ g) ^ 2 := by
    simp [dilation, fromBlocks_mulVec, l2Norm_sq_sumElim]
  refine le_antisymm ((opNorm_le_iff_sq (opNorm_nonneg _)).2 fun v => ?_) ((opNorm_le_iff_sq (opNorm_nonneg _)).2 fun f => ?_)
  · have transposed := l2Norm_mulVec_sq_le Aᵀ (v ∘ .inl)
    rw [opNorm_transpose] at transposed
    rw [← Sum.elim_comp_inl_inr v, image, l2Norm_sq_sumElim]
    linarith [l2Norm_mulVec_sq_le A (v ∘ .inr)]
  · simpa [image, l2Norm_sq_sumElim] using l2Norm_mulVec_sq_le (dilation A) (Sum.elim 0 f)

variable [Nonempty d]

theorem opNorm_attained (A : Matrix d d ℝ) : ∃ g f, l2Norm g = 1 ∧ l2Norm f = 1 ∧ g ⬝ᵥ A *ᵥ f = A.opNorm := by
  classical
  obtain ⟨f, f_unit, stretch⟩ := exists_l2Norm_mulVec_eq_opNorm A
  by_cases zero : A *ᵥ f = 0
  · exact ⟨f, f, f_unit, f_unit, by rw [← stretch, zero, dotProduct_zero, l2Norm_zero]⟩
  · refine ⟨(l2Norm (A *ᵥ f))⁻¹ • A *ᵥ f, f, l2Norm_normalize zero, f_unit, ?_⟩
    rw [smul_dotProduct, dotProduct_self_eq_l2Norm_sq, smul_eq_mul, sq, inv_mul_cancel_left₀ (l2Norm_pos.2 zero).ne',
      stretch]

variable [Fintype ι] [Fintype α] [Nonempty α] {X : ι → α → Matrix d d ℝ} (bounded : ∀ i a, (X i a).opNorm ≤ 1)
  (centered : ∀ i, ∑ a, X i a = 0)
include bounded centered

/-- **The mean** of the norm, by the matrix Hoeffding inequality for the dilations. -/
theorem ex_opNorm_le [Nonempty ι] {k : ℕ} (k_pos : 0 < k) (rows : Fintype.card d ≤ 2 ^ k) :
    ((unif (ι → α)).ex fun x => (∑ i, X i (x i)).opNorm) ≤ 3 * √(Fintype.card ι * k) := by
  classical
  have hoeffding := Law.matrix_hoeffding (μ := fun _ : ι => unif α) (X := fun i a => dilation (X i a)) (c := fun _ => 1)
    (fun i a => isHermitian_zero.fromBlocks (conjTranspose_eq_transpose_of_trivial _) isHermitian_zero)
    (fun i r s => by rw [ex_unif, ← Matrix.sum_apply, ← map_sum, centered, map_zero, Matrix.zero_apply, zero_div])
    (fun i a _ => (opNorm_dilation _).trans_le (bounded i a)) univ
  have square := hoeffding.ex_opNorm_sq_le (by positivity)
  simp only [← unif_pi, ← map_sum, opNorm_dilation, one_pow, sum_const, card_univ, nsmul_one] at square
  have logarithm : log (2 * Fintype.card (d ⊕ d)) ≤ k + 2 := calc
    _ ≤ log (2 ^ (k + 2)) := log_le_log (by positivity) (by rw [Fintype.card_sum, pow_add]; norm_cast; omega)
    _ ≤ _ := by
      rw [log_pow, Nat.cast_add, Nat.cast_ofNat]
      exact mul_le_of_le_one_right (by positivity) (by linarith [log_two_lt_d9])
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ((Law.ex_sq_le _ _).trans (square.trans ?_))
  rw [mul_pow, sq_sqrt (by positivity)]
  nlinarith [(Nat.one_le_cast (α := ℝ)).2 k_pos, (Fintype.card ι).cast_nonneg (α := ℝ)]

/-- **The tail** of the norm, which is the largest of the sums `∑ i, gᵀ (X i) f` over unit vectors `g` and `f`. -/
theorem ex_exp_opNorm_le {v : ℝ}
    (variance : ∀ g f, l2Norm g = 1 → l2Norm f = 1 → (∑ i, (unif α).ex fun a => (g ⬝ᵥ X i a *ᵥ f) ^ 2) ≤ v) :
    ((unif (ι → α)).ex fun x => exp (∑ i, X i (x i)).opNorm) ≤
      exp (6 * ((unif (ι → α)).ex fun x => (∑ i, X i (x i)).opNorm) + 2 * v) := by
  -- Finitely many pairs of vectors are enough: one for each outcome.
  choose g f g_unit f_unit attains using fun x : ι → α => opNorm_attained (∑ i, X i (x i))
  have norm_eq (x : ι → α) : (∑ i, X i (x i)).opNorm = ⨆ y, ∑ i, g y ⬝ᵥ X i (x i) *ᵥ f y := by
    simp only [← dotProduct_sum, ← sum_mulVec]
    refine le_antisymm (Finite.le_ciSup_of_le x (attains x).ge) (ciSup_le fun y => (le_abs_self _).trans ?_)
    simpa only [g_unit, f_unit, mul_one] using abs_dotProduct_mulVec_le (g y) (∑ i, X i (x i)) (f y)
  simp only [norm_eq]
  rw [unif_fun]
  refine talagrand (unif α) (h := fun y i a => g y ⬝ᵥ X i a *ᵥ f y) (fun y i a => ?_) (fun y i => ?_)
    fun y => variance _ _ (g_unit y) (f_unit y)
  · exact (abs_dotProduct_mulVec_le _ _ _).trans (by simpa only [g_unit, f_unit, mul_one] using bounded i a)
  · rw [ex_unif, ← dotProduct_sum, ← sum_mulVec, centered, zero_mulVec, dotProduct_zero, zero_div]

end SecretSBoxes.LowDegree
