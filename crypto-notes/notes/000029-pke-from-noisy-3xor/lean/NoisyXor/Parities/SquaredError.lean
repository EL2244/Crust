import NoisyXor.Notions
import Shared.LinearAlgebra.Estimates
import Shared.Probability.Basic

/-! # The truth has the least squared error

A hypothesis gives the law of the output for each tuple. Every key is a hypothesis, and so is the claim that the outputs
are independent of the tuples. The squared error of a false hypothesis exceeds that of the true one, by an amount that
grows with the number of samples and with the mean square distance between the two. -/

noncomputable section
namespace NoisyXor.Parities.Checking
open Complexity Finset

variable {A : Type} {N : ℕ}

/-- The squared error of the prediction `ν` when the output is `y`. -/
def loss (ν : Law F2) (y : F2) : ℝ := ((if y = 1 then 1 else 0) - ν.mass 1) ^ 2

def squaredError (out : A → Law F2) (seen : Fin N → A × F2) : ℝ := ∑ j, loss (out (seen j).1) (seen j).2

def distance (tuple : Law A) (out out' : A → Law F2) : ℝ := tuple.ex fun a => ((out a).mass 1 - (out' a).mass 1) ^ 2

/-- If two predictions differ by `d`, the difference of their losses has the mean `d ^ 2` and is at most `2 |d|`. -/
theorem ex_exp_loss_le (ν ν' : Law F2) :
    (ν.ex fun y => Real.exp ((loss ν y - loss ν' y) / 8)) ≤ 1 - (ν.mass 1 - ν'.mass 1) ^ 2 / 16 := by
  have bounded (a b : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
      Real.exp ((a ^ 2 - b ^ 2) / 8) ≤ 1 + (a ^ 2 - b ^ 2) / 8 + (a - b) ^ 2 / 16 := by
    have ha := (sq_le_one_iff_abs_le_one a).2 ha
    have hb := (sq_le_one_iff_abs_le_one b).2 hb
    have := mul_le_mul_of_nonneg_left (show (a + b) ^ 2 ≤ 4 by nlinarith [sq_nonneg (a - b)]) (sq_nonneg (a - b))
    exact (Real.exp_le_one_add_add_sq (by linarith [sq_nonneg b])).trans (by linarith)
  have cases (y : F2) : Real.exp ((loss ν y - loss ν' y) / 8) = if y = 1
      then Real.exp (((1 - ν.mass 1) ^ 2 - (1 - ν'.mass 1) ^ 2) / 8)
      else Real.exp (((0 - ν.mass 1) ^ 2 - (0 - ν'.mass 1) ^ 2) / 8) := by unfold loss; split_ifs <;> rfl
  have near (ν : Law F2) : |1 - ν.mass 1| ≤ 1 ∧ |0 - ν.mass 1| ≤ 1 := by
    constructor <;> exact abs_le.2 ⟨by linarith [ν.mass_le_one 1], by linarith [ν.mass_nonneg 1]⟩
  rw [ν.ex_congr cases, Law.ex_ite, ← Law.mass_def]
  linarith [mul_le_mul_of_nonneg_left (bounded _ _ (near ν).1 (near ν').1) (ν.mass_nonneg 1),
    mul_le_mul_of_nonneg_left (bounded _ _ (near ν).2 (near ν').2) (sub_nonneg.2 (ν.mass_le_one 1))]

/-- The probability that another hypothesis beats the true one by the margin `c`, which may be negative. -/
theorem pr_beats_truth (tuple : Law A) (out out' : A → Law F2) {c : ℝ} {B : ℕ}
    (enough : 16 * B ≤ 2 * c + N * distance tuple out out') :
    (((joint tuple out).iid (Fin N)).pr fun seen => squaredError out' seen + c ≤ squaredError out seen) ≤ 1 / 2 ^ B := by
  let gain (p : A × F2) : ℝ := Real.exp ((loss (out p.1) p.2 - loss (out' p.1) p.2) / 8)
  have one : (joint tuple out).ex gain ≤ Real.exp (-(distance tuple out out' / 16)) := by
    refine (tuple.ex_mono fun a => ex_exp_loss_le (out a) (out' a)).trans ?_
    rw [Law.ex_sub, Law.ex_const, Law.ex_div_const, ← distance]
    linarith [Real.add_one_le_exp (-(distance tuple out out' / 16))]
  have large (seen : Fin N → A × F2) (h : squaredError out' seen + c ≤ squaredError out seen) :
      Real.exp (c / 8) ≤ ∏ j, gain (seen j) := by
    rw [← Real.exp_sum, ← sum_div, sum_sub_distrib, Real.exp_le_exp, ← squaredError, ← squaredError]
    linarith
  refine ((Law.pr_mono _ large).trans
    (Law.pr_ge_le _ (fun _ => prod_nonneg fun _ _ => (Real.exp_pos _).le) (Real.exp_pos _))).trans ?_
  rw [Law.ex_pi_prod _ fun _ => gain, prod_const, card_univ, Fintype.card_fin,
    div_le_div_iff₀ (Real.exp_pos _) (by positivity), one_mul]
  have nonneg : 0 ≤ (joint tuple out).ex gain := Law.ex_nonneg _ _ fun _ => (Real.exp_pos _).le
  have two := Real.exp_one_gt_two.le
  calc _ ≤ Real.exp (-(distance tuple out out' / 16)) ^ N * Real.exp 1 ^ B := by gcongr
    _ ≤ _ := by rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]; linarith

end NoisyXor.Parities.Checking
