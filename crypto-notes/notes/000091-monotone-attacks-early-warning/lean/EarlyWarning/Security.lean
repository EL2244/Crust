import EarlyWarning.Correctness
import EarlyWarning.Hybrid
import EarlyWarning.Security.FailedAttempts

/-!
# The eavesdropper (Section 9.3)

We pass from the exchange to one attempt, from the advantage to the probability of a query at the secret, and from there to the
assumption.

The paper charges the reduction for 100 failed attempts in every case, which is why its `T₀` is `2 ^ 7` times the time of an
attempt. Here the assumption is applied separately for each number `m` of failed attempts. They add time in proportion to `m`,
but occur with probability at most `0.137 ^ m`.
-/

set_option exponentiation.threshold 512

noncomputable section
namespace EarlyWarning
open scoped Classical

variable {ops : Set (ℕ → ℕ → ℕ)} {T : ℝ}

/-- The recipient's bits can be replaced by the indicators of the events that it recovers the secret. -/
theorem advantage_le_exchangeGap (A : Hashes → View → Law Bool) :
    advantage A ≤ |exchangeCoins.ex (exchangeGap A)| + 200 / 2 ^ 512 := by
  let game (real : Bool) (O : Hashes) (run : List Attempt) : Law Bool :=
    (unif Key).bind fun other => A O (view run fun a => if real then a.senderKey else other)
  let ideal (real : Bool) : ℝ :=
    exchangeCoins.ex fun coins => (unif Hashes).ex fun O => (game real O (coins.map (·.ideal O))).pr (· = true)
  have close (real : Bool) : |(eavesdrop A real).pr (· = true) - ideal real| ≤ 100 / 2 ^ 512 := close_ideal_exchange (game real) _
  have gap : exchangeCoins.ex (exchangeGap A) = ideal true - ideal false := by
    simp only [ideal, game, Law.pr_bind, ← Law.ex_sub]
    rfl
  rw [advantage, gap, abs_le]
  constructor <;> linarith [abs_le.1 (close true), abs_le.1 (close false), abs_le.1 (le_refl |ideal true - ideal false|)]

/-- **Steps 2 and 3.** An attacker on one attempt recognizes the key only by listing the secret, and this is hard. -/
theorem ex_abs_keyGap_le (hard : DecodingCosts ops (2 ^ 162)) {A : Hashes → Shown → Law Bool} {Q : ℝ} (S : Simulator ops A Q T)
    (few : Q ≤ T) (long : 2 ^ 38 ≤ T) : ((attemptCoins t).ex fun c => |keyGap A c|) ≤ 0.2 * (T + 2 ^ 8) / 2 ^ 128 := by
  obtain ⟨B, time, lists, finds⟩ := S.exists_finder (IsWiring.const 0) t
  calc _ ≤ B.finds t := (Law.ex_mono _ (S.abs_keyGap_le _)).trans finds
    _ ≤ _ := Finder.finds_le hard time (fun A b body => (lists A b body).trans (by linarith)) (by linarith)

theorem pr_seed_repeats_le (past : List AttemptCoins) :
    (attemptCoins t).pr (·.seed ∈ usedSeeds past) ≤ past.length / 2 ^ 256 := by
  have uniform : (attemptCoins t).map (·.seed) = unif Seed := by
    simp only [attemptCoins, Law.bind_map, Law.map_map, Law.map_const, Law.bind_const, Law.bind_pure]
  have seeds : (Nat.card Seed : ℝ) = 2 ^ 256 := by
    rw [Nat.card_fun, Nat.card_fin, Nat.card_fin]
    norm_num
  rw [← Law.pr_map _ AttemptCoins.seed (· ∈ usedSeeds past), uniform, Law.pr_mem]
  simp only [mass_unif', seeds, Finset.sum_const, nsmul_eq_mul, mul_one_div]
  exact div_le_div_of_nonneg_right (Nat.cast_le.2 (card_usedSeeds_le past)) (by norm_num)

/-- **Step 1.** After some failed attempts, an eavesdropper is an attacker on one attempt, unless a seed repeats. -/
theorem abs_gap_after_failures_le (hard : DecodingCosts ops (2 ^ 162)) {A : Hashes → View → Law Bool} (time : RunsWithHashes ops A T)
    (long : 2 ^ 38 ≤ T) (past : List AttemptCoins) (failed : ∀ c ∈ past, ¬c.Decodable) :
    |(attemptCoins t).ex fun c => if c.Decodable then exchangeGap A (past ++ [c]) else 0| ≤
      0.25 * T / 2 ^ 128 + 0.04 * T / 2 ^ 128 * past.length := by
  have nonneg : (0 : ℝ) ≤ past.length := Nat.cast_nonneg _
  let single (c : AttemptCoins) : ℝ := (unif Hashes).ex fun O₀ => |keyGap (afterFailures A past O₀) c|
  have reduce (c : AttemptCoins) :
      |if c.Decodable then exchangeGap A (past ++ [c]) else 0| ≤ single c + if c.seed ∈ usedSeeds past then 1 else 0 := by
    have : 0 ≤ single c := Law.ex_nonneg _ _ fun _ => abs_nonneg _
    split_ifs with decodable repeats
    · linarith [abs_exchangeGap_le_one A (past ++ [c])]
    · rw [exchangeGap_append A failed decodable repeats, add_zero]
      exact Law.abs_ex_le _ _
    all_goals rw [abs_zero]; linarith
  have small : (attemptCoins t).ex single ≤ 0.2 * (T + 1 + 43 * 2 ^ 30 * (past.length + 1) + 2 ^ 8) / 2 ^ 128 := by
    refine (Law.ex_comm _ _ _).trans_le (Law.ex_le_const _ fun O₀ => ?_)
    obtain ⟨S⟩ := time.simulator (isWiring_viewAfter (past.map (·.ideal O₀))) O₀
      (card_usedSeeds_le past) (card_usedPoints_le past O₀)
    rw [size_bool, Nat.cast_one] at S
    exact ex_abs_keyGap_le hard S (by linarith) (by linarith)
  refine (abs_ex_le_ex _ reduce).trans ?_
  rw [Law.ex_add, ← Law.pr_eq]
  linarith [pr_seed_repeats_le past, mul_le_mul_of_nonneg_right long nonneg]

/-- **Theorem 9.1.** The bounds for each number of failed attempts add up to a geometric series. -/
theorem security : Security := by
  intro ops hard A T long time
  have series : |exchangeCoins.ex (exchangeGap A)| ≤ 0.25 * T / 2 ^ 128 / 0.863 + 0.04 * T / 2 ^ 128 * (1 - 0.863) / 0.863 ^ 2 := by
    rw [exchangeCoins]
    exact abs_ex_untilSuccess_le pr_decodable (by norm_num) (by linarith) (fun _ => exchangeGap_of_failed A)
      (abs_gap_after_failures_le hard time long) 100
  grw [advantage_le_exchangeGap, series]
  norm_num
  linarith

end EarlyWarning
