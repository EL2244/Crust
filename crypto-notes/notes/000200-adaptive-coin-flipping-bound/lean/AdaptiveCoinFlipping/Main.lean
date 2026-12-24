import AdaptiveCoinFlipping.Statements
import AdaptiveCoinFlipping.Tails
import AdaptiveCoinFlipping.Heads
import Shared.LinearAlgebra.Numerical

/-!
# Theorem 1.1 and the conjecture of Ben-Or and Linial

The value at the root decides between the two attacks, and `δ = √(ln(1/ε) / n)` balances their costs.
-/

namespace AdaptiveCoinFlipping

open Real

theorem main_theorem : MainTheorem := by
  intro n M _ P ε hε half
  have hε1 : ε < 1 := by linarith
  have hℓ : 0 < log (1 / ε) := log_pos (one_lt_one_div hε hε1)
  rcases le_or_gt (n : ℝ) (5 * √(n * log (1 / ε))) with everyone | not_everyone
  · exact P.exists_canForce_all.imp fun b h => h.mono everyone (by linarith)
  have hn : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) not_everyone
  obtain ⟨δ, hδ, ℓ_eq⟩ : ∃ δ > 0, log (1 / ε) = δ ^ 2 * n :=
    ⟨√(log (1 / ε) / n), by positivity, by rw [sq_sqrt (by positivity), div_mul_cancel₀ _ hn.ne']⟩
  -- The allowed number of corruptions is `5δn`, and `δ < 1/5`.
  rw [show n * log (1 / ε) = (δ * n) ^ 2 by rw [ℓ_eq]; ring, sqrt_sq (by positivity)] at not_everyone ⊢
  have δ_small : 5 * δ < 1 := lt_of_mul_lt_mul_right (by linarith) hn.le
  rcases le_total (value ε δ P) ε with small | large
  · refine ⟨false, (canForce_tails hε hε1.le hδ small).mono ?_ le_rfl⟩
    rw [div_le_iff₀ hδ]
    linarith
  · refine ⟨true, (canForce_heads hε hε1.le hδ large).mono ?_ le_rfl⟩
    have rate : 9 / 10 * δ ≤ log (1 + δ) := by
      linarith [sub_sq_div_two_le_log_one_add hδ.le, mul_lt_mul_of_pos_right δ_small hδ]
    rw [div_le_iff₀ (by linarith), ℓ_eq]
    linarith [mul_le_mul_of_nonneg_left rate (mul_pos hδ hn).le]

theorem twelve_root_n : TwelveRootN := by
  intro n M _ P
  refine (main_theorem n M P (1 / 200) (by norm_num) (by norm_num)).imp fun b h => h.mono ?_ (by norm_num)
  have : 5 * √(log (1 / (1 / 200))) ≤ 12 := by numerical
  rw [sqrt_mul n.cast_nonneg]
  linarith [mul_le_mul_of_nonneg_left this (sqrt_nonneg n)]

theorem benOr_linial_conjecture : BenOrLinialConjecture := by
  intro M _ P k withstands
  obtain ⟨p, hp, safe⟩ := withstands_iff.1 withstands
  obtain ⟨ε, hε, small⟩ := exists_between (lt_min one_half_pos (half_pos (sub_pos.2 hp)))
  rw [lt_min_iff] at small
  refine ⟨5 * √(log (1 / ε)), safe.mono fun n safe => not_lt.1 fun many => ?_⟩
  obtain ⟨b, forced⟩ := main_theorem n (M n) (P n) ε hε small.1
  exact safe b (forced.mono (by rw [sqrt_mul n.cast_nonneg]; linarith) (by linarith [small.2]))

end AdaptiveCoinFlipping
