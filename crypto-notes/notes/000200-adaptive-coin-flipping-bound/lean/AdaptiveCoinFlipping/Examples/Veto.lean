import AdaptiveCoinFlipping.Statements
import AdaptiveCoinFlipping.Examples.Polls
import Shared.LinearAlgebra.Estimates
import Shared.LinearAlgebra.Logb

/-!
# The veto

With `k` corruptions, the best chance of heads is the chance that none of the other `n - k` players vetoes.
-/

namespace AdaptiveCoinFlipping

open Filter Real Topology Protocol

variable {n : ℕ}

theorem veto_rate_nonneg (n : ℕ) : 0 ≤ log 2 / n := div_nonneg log_two_pos.le n.cast_nonneg

theorem veto_rate_lt_one (hn : 1 ≤ n) : log 2 / n < 1 :=
  (div_le_self log_two_pos.le (Nat.one_le_cast.2 hn)).trans_lt log_two_lt_one

/-- The chance that none of `m` honest players vetoes. -/
theorem stuffed_veto (hn : 1 ≤ n) (m k : ℕ) : stuffed (log 2 / n) false true m k (· = 0) = (1 - log 2 / n) ^ m := by
  simpa [stuffed, Law.mass] using mass_binomial (veto_rate_nonneg n) (veto_rate_lt_one hn).le m 0

theorem mem_support_veto (hn : 1 ≤ n) (a : Bool) : a ∈ (coin (log 2 / n)).support :=
  mem_support_coin (div_pos log_two_pos (Nat.cast_pos.2 hn)) (veto_rate_lt_one hn) a

theorem veto_nearly_fair : Tendsto (fun n => ((veto n).outcome .idle).mass true) atTop (𝓝 (1 / 2)) := by
  have honest {n : ℕ} (hn : 1 ≤ n) : ((veto n).outcome .idle).mass true = (1 - log 2 / n) ^ n :=
    (mass_outcome_idle_poll (v := false) (f := (· = 0)) _).trans (by rw [stuffed_veto hn, List.length_finRange])
  have limit := tendsto_one_add_div_pow_exp (-log 2)
  rw [exp_neg, exp_log two_pos, ← one_div] at limit
  refine limit.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [honest hn, neg_div, sub_eq_add_neg]

theorem veto_tails (hn : 1 ≤ n) : (veto n).CanForce 1 false 1 := by
  have best := canForce_poll_iff (f := (· = 0)) (b := false) (p := 1) (mem_support_veto hn true) (by simp [Favors]) hn
  rw [Nat.cast_one] at best
  exact best.2 (by simp [stuffed])

theorem veto_heads {k ε : ℝ} (forced : (veto n).CanForce k true (1 - ε)) : (1 - 2 * ε) * n ≤ k := by
  have ⟨A, _, few, wins⟩ := forced
  have hε : 0 ≤ ε := by linarith [((veto n).outcome A).mass_le_one true]
  rcases le_or_gt (n : ℝ) k with everyone | not_everyone
  · linarith [mul_nonneg hε n.cast_nonneg]
  have floor_le := Nat.floor_le few.nonneg
  have hk : ⌊k⌋₊ < n := Nat.cast_lt.1 (floor_le.trans_lt not_everyone)
  have hn : 1 ≤ n := by omega
  have pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  -- If a fraction `x` of the players is left honest, then heads has probability at most `2⁻ˣ ≤ 1 - x / 2`.
  let x : ℝ := (n - ⌊k⌋₊ : ℕ) / n
  have x_le : x ≤ 1 := (div_le_one pos).2 (Nat.cast_le.2 (n.sub_le _))
  have bound :=
    calc 1 - ε ≤ stuffed (log 2 / n) false true (n - ⌊k⌋₊) ⌊k⌋₊ (· = 0) :=
          (canForce_poll_iff (mem_support_veto hn false) (by simp [Favors]) hk.le).1
            ((canForce_floor few.nonneg).2 forced)
      _ = (1 - log 2 / n) ^ (n - ⌊k⌋₊) := stuffed_veto hn _ _
      _ ≤ exp (x * -log 2 + (1 - x) * 0) :=
          (one_sub_pow_le_exp_neg_mul (veto_rate_lt_one hn).le _).trans_eq (congrArg exp (by simp only [x]; ring))
      _ ≤ x * exp (-log 2) + (1 - x) * exp 0 :=
          convexOn_exp.2 trivial trivial (div_nonneg (Nat.cast_nonneg _) pos.le) (sub_nonneg.2 x_le)
            (add_sub_cancel x 1)
      _ = 1 - x / 2 := by rw [exp_neg, exp_log two_pos, exp_zero]; ring
  have left_honest := (div_le_iff₀ pos).1 (show x ≤ 2 * ε by linarith)
  rw [Nat.cast_sub hk.le] at left_honest
  linarith

theorem veto_is_one_sided : VetoIsOneSided := ⟨veto_nearly_fair, fun _ => veto_tails, fun _ _ _ => veto_heads⟩

end AdaptiveCoinFlipping
