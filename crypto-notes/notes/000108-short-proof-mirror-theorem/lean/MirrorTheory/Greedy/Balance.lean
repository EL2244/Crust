import MirrorTheory.Greedy.Concentration
import MirrorTheory.Greedy.Trace
/-!
# Gains against losses

Inequality (4.2), put together from Lemmas 4.3, 4.4 and 4.5.
-/
noncomputable section
open Finset Real

namespace MirrorTheory.Greedy
variable {Ω : Type} [DecidableEq Ω] (P : Greedy Ω) {i : ℕ}

theorem b_pos (hi : i ≤ P.k) : 0 < P.b i := by
  refine lt_of_lt_of_le (b := 14 / 15) (by norm_num) (Law.const_le_ex_support _ fun S hS => ?_)
  simp only [Law.pr_not]
  linarith [P.sum_pr_mem_covered_le hi hS,
    one_sub_sum_le_prod_one_sub S (fun x _ => (P.covered i).pr_nonneg (x ∈ ·)) fun x _ => Law.pr_le_one _ _]

variable [Fintype Ω]

/-- Lemma 4.4 in logarithms. -/
theorem log_forecasts (hi : i ≤ P.k) :
    log (P.b i) + 13 / 15 * ∑ j ∈ range i, P.repeats i j - θ ^ 2 * ∑ j ∈ range i, P.loss i j ≤
      log ((P.covered i).ex (P.free i)) := by
  have drift := P.forecasts hi
  have low := P.ex_free_ge hi
  have high : (P.covered i).ex (P.free i) ≤ 1 := Law.ex_le_const _ fun _ => Law.pr_le_one _ _
  generalize (P.covered i).ex (P.free i) = a at *
  have pos : 0 < a := by linarith
  have : (P.b i - a) / a ≤ θ ^ 2 * ∑ j ∈ range i, P.loss i j - 13 / 15 * ∑ j ∈ range i, P.repeats i j := by
    rw [div_le_iff₀ pos]
    linarith [mul_le_mul_of_nonneg_left low (sum_nonneg fun j (_ : j ∈ range i) => P.loss_nonneg i j),
      mul_le_mul_of_nonneg_left high (sum_nonneg fun j (_ : j ∈ range i) => P.repeats_nonneg i j)]
  linarith [log_sub_log_le pos (P.b_pos hi)]

/-- **Inequality (4.2).** In the greedy process the sets fit at least as well as loose points, up to `4 s m`. -/
theorem balance : ∑ i ∈ Icc 1 P.k, log (P.b i) + (P.γ / 3 - 4 * P.s * P.m) ≤
    ∑ i ∈ Icc 1 P.k, (P.covered i).ex fun U => log (P.free i U) := by
  obtain hk | hk := Nat.eq_zero_or_pos P.k
  · simp [γ, m, hk]
  have forecasts := sum_le_sum fun i (hi : i ∈ Icc 1 P.k) => P.log_forecasts (mem_Icc.1 hi).2
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← γ] at forecasts
  have concentration := P.concentration hk
  rw [sum_sub_distrib] at concentration
  linarith [P.total_loss_le hk, P.γ_nonneg, mul_le_mul_of_nonneg_right P.s_le P.γ_nonneg, mul_nonneg (P.s_nonneg hk) P.m_nonneg]

end MirrorTheory.Greedy
