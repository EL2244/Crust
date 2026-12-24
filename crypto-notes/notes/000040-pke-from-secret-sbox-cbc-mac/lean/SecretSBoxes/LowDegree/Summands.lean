import SecretSBoxes.LowDegree.Walsh
import Shared.LinearAlgebra.OperatorNorm

/-!
# The matrices `X(v, a)`

Fix the S-box `T`. If the other S-box reads the position `v` and finds `a` there, then a difference `d` between the two
states becomes `a + T (v + d)`. The paper's `X(v, a)` is the matrix of this permutation, less its uniform part.

These matrices have norm at most one, and sum to zero over `a`. But in any fixed direction they are far smaller than one
for most `v` and `a`, provided that `T` has no good linear approximation. That is Parseval's identity.
-/

noncomputable section
namespace SecretSBoxes.LowDegree
open Matrix Finset

variable {w : ℕ} (T : SBox w)

/-- `X(v, a)`. -/
def summand (v a : Word w) : Matrix (Word w) (Word w) ℝ :=
  Matrix.of fun d d' => (if a + T (v + d) = d' then 1 else 0) - 1 / N w

theorem summand_mulVec (v a : Word w) (f : Word w → ℝ) (d : Word w) :
    (summand T v a *ᵥ f) d = f (a + T (v + d)) - (∑ x, f x) / N w := by
  simp only [mulVec, dotProduct, summand, of_apply, sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul,
    sum_ite_eq, mem_univ, ite_true, ← mul_sum]
  ring

theorem opNorm_summand_le (v a : Word w) : (summand T v a).opNorm ≤ 1 := by
  refine (opNorm_le_iff_sq zero_le_one).2 fun f => ?_
  have N_pos : (0 : ℝ) < N w := by positivity
  obtain ⟨mean, total⟩ : ∃ mean, ∑ x, f x = N w * mean := ⟨_, (mul_div_cancel₀ _ N_pos.ne').symm⟩
  simp only [l2Norm_sq_real, summand_mulVec, total, mul_div_cancel_left₀ _ N_pos.ne', one_pow, one_mul]
  calc ∑ d, (f (a + T (v + d)) - mean) ^ 2
      = ∑ x, (f x - mean) ^ 2 :=
        ((Equiv.addLeft v).trans (T.trans (Equiv.addLeft a))).sum_comp fun x => (f x - mean) ^ 2
    _ = ∑ x, f x ^ 2 - N w * mean ^ 2 := by
        simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, total, sum_const, card_univ,
          card_word, nsmul_eq_mul]
        ring
    _ ≤ ∑ x, f x ^ 2 := sub_le_self _ (by positivity)

theorem sum_summand (v : Word w) : ∑ a, summand T v a = 0 := by
  ext d d'
  simp [Matrix.sum_apply, summand, ← eq_sub_iff_add_eq]

/-- Transform `gᵀ X(v, a) f` in both `v` and `a`. Each coefficient is a product of three factors. -/
theorem walsh_summand (g f : Word w → ℝ) (α β : Word w) :
    walsh (fun v => walsh (fun a => g ⬝ᵥ summand T v a *ᵥ f) β) α =
      if β = 0 then 0 else correlation T α β * (walsh f β * walsh g α) := by
  split_ifs with zero
  · simp [walsh, zero, ← dotProduct_sum, ← sum_mulVec, sum_summand]
  · have inner (v : Word w) :
        walsh (fun a => g ⬝ᵥ summand T v a *ᵥ f) β = ∑ d, g d * walsh f β * bitSign (β ⬝ᵥ T (v + d)) := by
      refine (walsh_sum g _ β).trans (sum_congr rfl fun d _ => ?_)
      simp only [summand_mulVec, walsh_sub, walsh_const _ zero, walsh_shift]
      ring
    simp only [inner, walsh_sum, walsh_shift fun b => bitSign (β ⬝ᵥ T b)]
    rw [walsh.eq_1 g, mul_sum, mul_sum]
    exact sum_congr rfl fun d _ => by rw [correlation]; ring

/-- **The variance** of `∑ v, gᵀ X(v, F v) f`, for a uniform function `F`, is at most `N Λ²`. -/
theorem variance_summand_le (g f : Word w → ℝ) (g_unit : l2Norm g = 1) (f_unit : l2Norm f = 1) :
    (∑ v, (unif (Word w)).ex fun a => (g ⬝ᵥ summand T v a *ᵥ f) ^ 2) ≤ linearity T ^ 2 / N w := by
  simp only [ex_unif (Word w), ← sum_div, card_word]
  gcongr
  refine le_of_mul_le_mul_left (a := (N w : ℝ) * N w) ?_ (by positivity)
  calc (N w : ℝ) * N w * ∑ v, ∑ a, (g ⬝ᵥ summand T v a *ᵥ f) ^ 2
      = ∑ β, ∑ α, walsh (fun v => walsh (fun a => g ⬝ᵥ summand T v a *ᵥ f) β) α ^ 2 := by
        simp only [parseval, ← mul_sum]
        conv_rhs => rw [sum_comm]
        simp only [parseval, ← mul_sum, mul_assoc]
    _ ≤ ∑ β, ∑ α, linearity T ^ 2 * (walsh f β * walsh g α) ^ 2 := by
        refine sum_le_sum fun β _ => sum_le_sum fun α _ => ?_
        rw [walsh_summand]
        split_ifs with zero
        · rw [zero_pow two_ne_zero]
          positivity
        · have le : |correlation T α β| ≤ linearity T := Finite.le_ciSup_of_le (α, ⟨β, zero⟩) le_rfl
          rw [mul_pow, ← sq_abs (correlation T α β)]
          gcongr
    _ = N w * N w * linearity T ^ 2 := by
        simp only [mul_pow, ← mul_sum, ← sum_mul, parseval]
        rw [← l2Norm_sq_real, ← l2Norm_sq_real, g_unit, f_unit]
        ring

end SecretSBoxes.LowDegree
