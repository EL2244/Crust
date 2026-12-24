import EarlyWarning.Statements.Exchange
import EarlyWarning.Hybrid
import EarlyWarning.Security.Recovery
import EarlyWarning.Tests

/-! # Testing an attack on the exchange itself (Section 9.4) -/

noncomputable section
namespace EarlyWarning

theorem test_on_the_exchange : TestOnTheExchange := fun Coins coins => by
  refine ⟨exchangePlan_calls _, fun A => ⟨exchangePlan_detects, fun ops time loud => ?_⟩⟩
  -- The test is not quiet, so at some number of errors the attack is 32 times as good as the baseline.
  obtain ⟨v, few, often⟩ : ∃ v ≤ 120, 2 ^ (45.5 - (v : ℕ) : ℝ) < (messageRecovery coins).success A v := by
    by_contra! rare
    exact loud (exchangePlan_quiet rare)
  -- Its output and its queries then list the secret just as often, which guessing does not explain.
  obtain ⟨B, time, short, finds⟩ := exists_finder time v
  have guessing : (2 ^ (40.5 : ℝ) + 1 : ℝ) / M ^ K ≤ 2 ^ (40.5 - v : ℝ) :=
    calc _ ≤ (2 ^ (40.5 : ℝ) + 1 : ℝ) / 2 ^ 153 := div_secrets_le (by numerical)
      _ ≤ 2 ^ (40.5 - (120 : ℕ) : ℝ) := by numerical
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le one_le_two (sub_le_sub_left (Nat.cast_le.2 few) _)
  have factor : (2 : ℝ) ^ (45.5 - v : ℝ) = 32 * 2 ^ (40.5 - v : ℝ) := by
    rw [show (45.5 - v : ℝ) = (5 : ℕ) + (40.5 - v) by norm_num; ring, Real.rpow_add two_pos, Real.rpow_natCast]
    norm_num
  -- So one of the 30 distinguishers of the hybrid argument has a large advantage.
  obtain ⟨D, time, large⟩ := B.exists_distinguisher (ε := 2 ^ (40.5 - v : ℝ)) time short (few.trans (by norm_num [t_eq]))
    (by linarith [Real.rpow_pos_of_pos two_pos (40.5 - v)])
  exact ⟨v, few, D, time.mono (by numerical), large⟩

end EarlyWarning
