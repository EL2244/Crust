import MirrorTheory.Greedy.OnePoint
import Shared.Probability.Concentration.Chebyshev
import Shared.LinearAlgebra.Estimates
/-!
# The fraction of free positions is concentrated (Lemma 4.3)

No single step has much effect on `a_i`, so its variance is small, and `E ln a_i` is almost `ln E a_i`.

The paper uses symmetry to skip step 0. We treat that step like the others, which gives `0.77 s m` in place of `0.39 s m`. The
constants of Theorem 3.1 have room for this.
-/
noncomputable section
open Finset Real

namespace MirrorTheory.Greedy
variable {Ω : Type} [DecidableEq Ω] [Fintype Ω] (P : Greedy Ω) {i j : ℕ}

/-- Above `1 / θ`, the logarithm bends no more than a parabola with second derivative `-θ²`. -/
theorem parabola_le_log {a b : ℝ} (ha : 15 / 16 ≤ a) (hb : 15 / 16 ≤ b) :
    log b + (a - b) / b - θ ^ 2 / 2 * (a - b) ^ 2 ≤ log a := by
  have a_pos : 0 < a := by linarith
  have b_pos : 0 < b := by linarith
  have bend {c : ℝ} (hc : 15 / 16 ≤ c) : (a - b) ^ 2 / (b * c) ≤ θ ^ 2 * (a - b) ^ 2 := calc
    _ ≤ (a - b) ^ 2 / (15 / 16 * (15 / 16)) := by gcongr
    _ = _ := by ring
  obtain h | h := le_total b a
  · have := sub_sq_div_two_le_log_one_add (div_nonneg (sub_nonneg.2 h) b_pos.le)
    rw [show 1 + (a - b) / b = a / b by field_simp; ring, log_div a_pos.ne' b_pos.ne', div_pow, sq b] at this
    linarith [bend hb]
  · have := calc log b - log a ≤ sinh (log b - log a) := self_le_sinh_iff.2 (sub_nonneg.2 (log_le_log a_pos h))
      _ = (a - b) ^ 2 / (b * a) / 2 - (a - b) / b := by
        rw [sinh_eq, neg_sub, exp_sub, exp_sub, exp_log a_pos, exp_log b_pos]; field_simp; ring
    linarith [bend ha]

/-- The forecast of `a_i` is a martingale, and each step adds little to its variance. -/
theorem variance_forecast_free_le (hi : i ≤ P.k) (hj : j ≤ i) :
    ((P.covered j).variance fun U => (P.run j U i).ex (P.free i)) ≤ 1.16 ^ 2 * P.load i * ∑ t ∈ range j, P.load t := by
  induction j with
  | zero => simp [Law.variance]
  | succ j ih =>
    have lipschitz := P.lipschitz_run_const (P.lipschitz_free hi) hi hj
    rw [covered_succ, Law.variance_bind, sum_range_succ, mul_add, add_comm]
    refine add_le_add ?_ (Law.ex_le_const_support _ fun U hU => ?_)
    · simpa only [P.run_eq_bind hj, Law.ex_bind, Law.ex_map] using ih (by omega)
    · refine (Law.variance_le_ex_sub_sq _ _ ((P.run (j + 1) U i).ex (P.free i))).trans ?_
      rw [Law.ex_map]
      refine Law.ex_le_const_support _ fun B hB => ?_
      have near := P.abs_union_draw_sub_le lipschitz (by omega) (P.card_covered (by omega) hU) hB
      rw [sum_const, nsmul_eq_mul, P.card_draw (by omega) hB] at near
      rw [← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) near 2).trans_eq (by rw [load, load]; ring)

theorem ex_free_ge (hi : i ≤ P.k) : 15 / 16 ≤ (P.covered i).ex (P.free i) :=
  Law.const_le_ex_support _ fun _ hU => P.free_ge hi (P.card_covered hi hU)

theorem log_ex_sub_ex_log_le (hi : i ≤ P.k) :
    log ((P.covered i).ex (P.free i)) - (P.covered i).ex (fun U => log (P.free i U)) ≤ 0.77 * (P.κ * P.load i) := by
  have parabola := (P.covered i).ex_mono_support fun U hU =>
    parabola_le_log (P.free_ge hi (P.card_covered hi hU)) (P.ex_free_ge hi)
  rw [Law.ex_sub, Law.ex_add, Law.ex_div_const, Law.ex_sub, Law.ex_const, Law.ex_const, sub_self, zero_div, Law.ex_const_mul,
    ← Law.variance] at parabola
  have variance := P.variance_forecast_free_le hi le_rfl
  simp only [run_self, Law.ex_pure] at variance
  have : ∑ t ∈ range i, P.load t ≤ P.κ := sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun t _ _ => P.load_nonneg t
  linarith [mul_le_mul_of_nonneg_left this (P.load_nonneg i), (P.covered i).variance_nonneg (P.free i)]

/-- **Lemma 4.3.** -/
theorem concentration (hk : 1 ≤ P.k) :
    ∑ i ∈ Icc 1 P.k, (log ((P.covered i).ex (P.free i)) - (P.covered i).ex fun U => log (P.free i U)) ≤ 0.77 * (P.s * P.m) := by
  refine (sum_le_sum fun i hi => P.log_ex_sub_ex_log_le (mem_Icc.1 hi).2).trans ?_
  rw [← mul_sum, ← mul_sum, ← κ']
  linarith [mul_le_mul (P.κ_le hk) P.κ'_le_m P.κ'_nonneg (by linarith [P.s_nonneg hk])]

end MirrorTheory.Greedy
