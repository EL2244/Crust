import CollisionMemory.Reaction
import CollisionMemory.Planting
import CollisionMemory.Loss
import Shared.Probability.Birthday

/-!
# Element distinctness (Corollary 3.4(iii))

Restrict the input to `M²` values. A uniform function then has no collision with probability noticeably above 1/2. So an
algorithm for element distinctness notices a planted collision with constant advantage.
-/

noncomputable section
namespace CollisionMemory
open Finset Function Filter

theorem le_pr_injective {M : ℕ} [NeZero (M ^ 2)] (large : 11 ≤ M) : 21 / 40 ≤ (unif (Fin M → Fin (M ^ 2))).pr Injective := by
  have M11 : (11 : ℝ) ≤ M := mod_cast large
  have total : ∑ i ∈ range M, (i / M ^ 2 : ℝ) ≤ 1 / 2 := by
    rw [← sum_div, ← Nat.cast_sum, div_le_div_iff₀ (by positivity) two_pos, one_mul, sq]
    exact_mod_cast (sum_range_id_mul_two M).trans_le (Nat.mul_le_mul_left M (M.sub_le 1))
  rw [pr_unif_injective, Fintype.card_fin, Fintype.card_fin, Nat.descFactorial_div_pow_eq_prod (Nat.le_self_pow two_ne_zero M),
    Nat.cast_pow]
  calc _ ≤ Real.exp (-(11 / 10 * (1 / 2))) := by numerical
    _ ≤ ∏ i ∈ range M, Real.exp (-(11 / 10 * (i / M ^ 2))) := by rw [← Real.exp_sum, sum_neg_distrib, ← mul_sum]; gcongr
    _ ≤ _ := prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun i hi => by
      have lt : (i : ℝ) < M := mod_cast mem_range.1 hi
      have small : (i / M ^ 2 : ℝ) ≤ 1 / 10 := by rw [div_le_iff₀ (by positivity)]; nlinarith
      have nonneg : (0 : ℝ) ≤ i / M ^ 2 := by positivity
      exact (Real.exp_le_exp.2 (by nlinarith)).trans (Real.exp_neg_sub_sq_le_one_sub (by linarith))

/-- **Element distinctness needs `T²S ≥ M ^ (2 - o(1))`.** -/
theorem distinctness_tradeoff : DistinctnessTradeoff := by
  rw [DistinctnessTradeoff, show (2 : ℝ) = (2 : ℕ) by norm_num]
  refine tradeoff_of_bound 2 3 (by norm_num) 1 0 ?_
  filter_upwards [eventually_ge_atTop 11] with M large
  rintro _ T S h ℓ - parameters ⟨N, range, A, within, yes, no⟩
  have : NeZero (M ^ 2) := ⟨pow_ne_zero _ (NeZero.ne M)⟩
  let a (f : Fin M → Fin (M ^ 2)) : ℝ := A.acceptance fun j => Fin.castLE range (f j)
  have accepts : Accepts T (min S T) a := within.fits.accepts.substitute id fun _ => Fin.castLE range
  have uniform : (unif (Fin M → Fin (M ^ 2))).ex a ≤ 13 / 20 := by
    classical
    refine (Law.ex_mono _ (ψ := fun f => if Injective f then 1 / 3 else 1) fun f => ?_).trans ?_
    · split_ifs with injective
      exacts [no _ ((Fin.castLE_injective range).comp injective), accepts.le_one f]
    · rw [Law.ex_ite]
      linarith [le_pr_injective large]
  have notices : sumPairs (fun _ _ : Fin M => (1 / 60 : ℝ)) ≤ sumPairs (copyEffect a) := sumPairs_mono fun i j ne => by
    have : 2 / 3 ≤ (unif (Fin M → Fin (M ^ 2))).ex fun f => a (update f j (f i)) :=
      Law.const_le_ex _ fun f => yes _ ⟨(i, j), ne, by simp only [update_self, update_of_ne ne]⟩
    rw [copyEffect]
    linarith
  have small := (le_abs_self _).trans (accepts.abs_plantedEffect_le parameters
    ((Fintype.card_fin _).trans_le (Nat.le_self_pow (by norm_num) M))
    ((Fintype.card_fin _).trans_le (Nat.pow_le_pow_right (by omega) (by norm_num))))
  rw [plantedEffect_eq_sumPairs, Υ_sq] at small
  rw [sumPairs_const, Fintype.card_fin] at notices
  rw [pow_zero]
  have M11 : (11 : ℝ) ≤ M := by exact_mod_cast large
  linarith [mul_le_mul_of_nonneg_left M11 (Nat.cast_nonneg M : (0 : ℝ) ≤ M)]

end CollisionMemory
