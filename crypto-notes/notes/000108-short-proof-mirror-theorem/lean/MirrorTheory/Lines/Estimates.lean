import MirrorTheory.Lines.Parallel
import Shared.LinearAlgebra.Binomial
/-!
# Random lines against loose points

We compare `k` lines of `ξ` points, thrown into `h` planes, with `k ξ` loose points. Put `X = k / h`. To first order the
logarithms of both probabilities are `-k X / 2`. The second-order term is about `-k X² / 6` for the lines, which is the loss
from triangles, and about `ξ` times smaller for the loose points.

The paper compares the two step by step. Here each is summed by itself.
-/
noncomputable section
open Finset Real
open Fintype (card)

namespace MirrorTheory.Lines

/-- The probability that `p` independent uniform points among `N` are distinct. -/
def loose (N p : ℕ) : ℝ := N.descFactorial p / (N : ℝ) ^ p

theorem exp_le_loose {N p : ℕ} (h : 2 * p ≤ N) : exp (-(p * (p - 1) / N / 2 + p * (p / N) ^ 2 / 3)) ≤ loose N p := by
  rw [loose, Nat.descFactorial_div_pow_eq_prod (by omega)]
  induction p with
  | zero => simp
  | succ p ih =>
    have N_pos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
    have half : (p : ℝ) / N ≤ 1 / 2 := by
      rw [div_le_div_iff₀ N_pos two_pos]; exact_mod_cast (by omega : p * 2 ≤ 1 * N)
    have factor : exp (-(p / N) - (-(p / N)) ^ 2) ≤ 1 - (p : ℝ) / N :=
      (le_log_iff_exp_le (by linarith)).1 (sub_sq_le_log_one_add (by linarith))
    have earlier := ih (by omega)
    rw [prod_range_succ]
    refine le_trans ?_ (mul_le_mul earlier factor (exp_pos _).le ((exp_pos _).le.trans earlier))
    rw [← exp_add, exp_le_exp]
    have : (0 : ℝ) ≤ (p + 1 / 3) * (N : ℝ)⁻¹ ^ 2 := by positivity
    simp only [Nat.cast_succ, div_eq_mul_inv _ (N : ℝ)]
    linarith

theorem loose_le_exp {N p : ℕ} (h : p ≤ N) :
    loose N p ≤ exp (-(p * (p - 1) / N / 2 + p * (p - 1) * (2 * p - 1) / N / N / 12)) := by
  rw [loose, Nat.descFactorial_div_pow_eq_prod h]
  induction p with
  | zero => simp
  | succ p ih =>
    have lt_one : (p : ℝ) / N < 1 := (div_lt_one (Nat.cast_pos.2 (by omega))).2 (Nat.cast_lt.2 h)
    have factor : 1 - (p : ℝ) / N ≤ exp (-(p / N) - (p / N) ^ 2 / 2) :=
      (log_le_iff_le_exp (by linarith)).1 (log_one_sub_le_neg_sub_sq_div_two (by positivity) lt_one)
    rw [prod_range_succ]
    refine (mul_le_mul (ih (by omega)) factor (by linarith) (exp_pos _).le).trans_eq ?_
    rw [← exp_add, Nat.cast_succ]
    exact congrArg exp (by ring)

variable {ι Plane Dir : Type} [Fintype ι] [Fintype Plane] [Nonempty Plane] [Fintype Dir] [Nonempty Dir]

theorem pr_parallel_le_exp (long : 64 ≤ card Dir) (T : Finset ι) (few : 2 * #T ≤ card Plane) :
    ((unif (Plane × Dir)).iid ι).pr (Parallel T) ≤
      exp (-((1 - 2 / card Dir) * (#T - 1) * (#T / card Plane) / 2 + 3 / 20 * (#T - 3 / 2) * (#T / card Plane) ^ 2)) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using Law.pr_le_one _ _
  | insert i T hi ih =>
    rw [card_insert_of_notMem hi] at few ⊢
    have few : 2 * #T ≤ card Plane := by omega
    have step := pr_parallel_insert_le (Dir := Dir) hi few
    have earlier := ih few
    have long : (64 : ℝ) ≤ card Dir := by exact_mod_cast long
    have c_le : 1 - 2 / (card Dir : ℝ) ≤ 1 := sub_le_self _ (div_nonneg two_pos.le (by linarith))
    have le_c : 31 / 32 ≤ 1 - 2 / (card Dir : ℝ) := by
      linarith [div_le_div_of_nonneg_left two_pos.le (by norm_num) long]
    have x_nonneg : (0 : ℝ) ≤ #T / card Plane := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have x_lt : (#T : ℝ) / card Plane < 1 := (div_lt_one (Nat.cast_pos.2 Fintype.card_pos)).2 (Nat.cast_lt.2 (by omega))
    generalize 1 - 2 / (card Dir : ℝ) = c at *
    generalize hx : (#T : ℝ) / card Plane = x at *
    have lt_one : c * x < 1 := (mul_le_of_le_one_left x_nonneg c_le).trans_lt x_lt
    have factor : 1 - c * x ≤ exp (-(c * x) - (c * x) ^ 2 / 2) :=
      (log_le_iff_le_exp (by linarith)).1 (log_one_sub_le_neg_sub_sq_div_two (mul_nonneg (by linarith) x_nonneg) lt_one)
    refine step.trans ((mul_le_mul earlier factor (by linarith) (exp_pos _).le).trans ?_)
    have second_order : (31 / 32 * x) ^ 2 ≤ (c * x) ^ 2 := by gcongr
    have := sq_nonneg x
    rw [← exp_add, exp_le_exp]
    simp only [← hx, Nat.cast_succ, div_eq_mul_inv _ (card Plane : ℝ)] at second_order this ⊢
    linarith [sq_nonneg (card Plane : ℝ)⁻¹]

/-- The loss exceeds the gain from repeats once `X ≥ 20 / ξ`, and it exceeds the head start once `X² ≥ 16 / h`. -/
theorem pr_parallel_le_loose {k h ξ : ℕ} (hh : card Plane = h) (hξ : card Dir = ξ) (long : 64 ≤ ξ) (few : 2 * k ≤ h)
    (repeats : 20 * h ≤ k * ξ) (head_start : 16 * h ≤ k * k) :
    ((unif (Plane × Dir)).iid (Fin k)).pr (Parallel univ) ≤ exp (-(k * (k / h) ^ 2 / 50)) * loose (h * ξ ^ 2) (k * ξ) := by
  have h_pos : (0 : ℝ) < h := Nat.cast_pos.2 (hh ▸ Fintype.card_pos)
  have ξ_ge : (64 : ℝ) ≤ ξ := by exact_mod_cast long
  have ξ_pos : (0 : ℝ) < ξ := by linarith
  have room : 2 * (k * ξ) ≤ h * ξ ^ 2 := by rw [← mul_assoc]; exact Nat.mul_le_mul few (Nat.le_self_pow two_ne_zero ξ)
  refine (pr_parallel_le_exp (hξ ▸ long) univ (by simpa [hh] using few)).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_left (exp_le_loose room) (exp_pos _).le))
  have density : ((k * ξ : ℕ) : ℝ) / (h * ξ ^ 2 : ℕ) = k / h / ξ := by push_cast; field_simp
  have pairs : ((k * ξ : ℕ) : ℝ) * ((k * ξ : ℕ) - 1) / (h * ξ ^ 2 : ℕ) = k * (k / h) - k / h / ξ := by push_cast; field_simp
  rw [← exp_add, exp_le_exp, density, pairs, hh, hξ, card_univ, Fintype.card_fin]
  have few : (k : ℝ) / h ≤ 1 / 2 := by rw [div_le_div_iff₀ h_pos two_pos]; exact_mod_cast (by omega : k * 2 ≤ 1 * h)
  have repeats : (20 : ℝ) / ξ ≤ k / h := by rw [div_le_div_iff₀ ξ_pos h_pos]; exact_mod_cast repeats
  have head_start : (16 : ℝ) ≤ k * (k / h) := by rw [← mul_div_assoc, le_div_iff₀ h_pos]; exact_mod_cast head_start
  have X_nonneg : (0 : ℝ) ≤ k / h := by positivity
  generalize (k : ℝ) / h = X at *
  have repeats := mul_le_mul_of_nonneg_left repeats (by positivity : 0 ≤ k * X)
  have long := div_le_div_of_nonneg_left (by positivity : 0 ≤ k * X ^ 2) (by norm_num) ξ_ge
  have : 0 ≤ X / ξ := by positivity
  rw [show ((k * ξ : ℕ) : ℝ) * (X / ξ) ^ 2 = k * X ^ 2 / ξ by push_cast; field_simp]
  simp only [div_eq_mul_inv _ (ξ : ℝ)] at repeats long this ⊢
  linarith [mul_le_mul_of_nonneg_left few X_nonneg, mul_le_mul_of_nonneg_left head_start X_nonneg]

end MirrorTheory.Lines
