import CoinFlipping.Background.Averaging
import CoinFlipping.LongMessages.Grid
import CoinFlipping.LongMessages.RandomCoalition
import CoinFlipping.LongMessages.Sorting
import CoinFlipping.Statements
import Shared.LinearAlgebra.Estimates
import Shared.LinearAlgebra.Numerical

/-!
# One round with long messages (Section 9)

Sample a finite grid (`exists_grid`) and sort the function on it (`exists_monotone`). Against a monotone function, a
random set of players and a bounded number of teams can force a value (`random_coalition_of_monotone`). If the random
set has density about `1 / log² n`, then the teams together have at most `√n` members.
-/

namespace CoinFlipping

open MeasureTheory Real

/-- **Theorem 9.1.** -/
theorem randomCoalition : RandomCoalition := by
  intro n β η hβ hβ' hη hη' X _ μ _ f hf
  refine random_coalition_of_grids μ f (fun b => hf (.singleton b)) fun m g => ?_
  obtain ⟨sorted, monotone, le⟩ := exists_monotone g
  obtain ⟨b, H, small, forces⟩ := random_coalition_of_monotone hβ hβ'.le hη hη'.le monotone
  exact ⟨b, H, small, forces.trans (Law.ex_mono _ fun R => le _ b)⟩

/-- The density `β = (4800 / (η² ln n))²` leaves `√n` players to be chosen, and keeps the coalition within the bound. -/
private theorem exists_density {n η : ℝ} (hn : 1 < n) (hη : 0 < η) (hη' : η ≤ 1) : ∃ β > 0,
    exp (600 / ((η / 2) ^ 2 * √β)) = √n ∧ √n + 2 * β * n ≤ 10 ^ 8 / η ^ 4 * (n / logb 2 n ^ 2) := by
  have n0 : 0 < n := one_pos.trans hn
  have log0 := log_pos hn
  refine ⟨(4800 / (η ^ 2 * log n)) ^ 2, by positivity, ?_, ?_⟩
  · rw [sqrt_sq (by positivity), ← exp_log (sqrt_pos.2 n0), log_sqrt n0.le]
    congr 1
    field_simp
    norm_num
  · have root : √n ≤ 4 * (n / (η ^ 4 * log n ^ 2)) := by
      have := pow_le_pow_left₀ (log_nonneg (one_le_sqrt.2 hn.le)) (log_le_sqrt (sqrt_nonneg n)) 2
      rw [sq_sqrt (sqrt_nonneg n), log_sqrt n0.le] at this
      rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
      calc _ ≤ √n * (1 ^ 4 * (4 * √n)) := by gcongr; linarith
        _ = 4 * n := by linarith [mul_self_sqrt n0.le]
    calc _ ≤ 4 * (n / (η ^ 4 * log n ^ 2)) + 2 * (4800 / (η ^ 2 * log n)) ^ 2 * n := by linarith
      _ = (4 + 2 * 4800 ^ 2) * (n / (η ^ 4 * log n ^ 2)) := by ring
      _ ≤ 10 ^ 8 * log 2 ^ 2 * (n / (η ^ 4 * log n ^ 2)) := mul_le_mul_of_nonneg_right (by numerical) (by positivity)
      _ = _ := by rw [logb]; field_simp

/-- **Theorem 1.2.** -/
theorem longMessages : LongMessages := by
  intro n η hn hη hη' X _ μ _ f hf
  obtain ⟨β, hβ, chosen, size⟩ := exists_density (n := n) (by exact_mod_cast hn) hη (by linarith)
  rcases lt_or_ge β 1 with sparse | dense
  · obtain ⟨b, H, small, forces⟩ := randomCoalition n β (η / 2) hβ sparse (by linarith) (by linarith) X μ f hf
    obtain ⟨R, few, forces⟩ := exists_fixed_subset (p := fun R => forceProb μ (H ∪ R) f b) (by omega) hβ sparse.le
      (by linarith) (fun _ => sub_le_self 1 measureReal_nonneg) forces
    have : ((H ∪ R).card : ℝ) ≤ H.card + R.card := by exact_mod_cast Finset.card_union_le H R
    exact ⟨b, H ∪ R, by linarith, by linarith⟩
  · -- The set of all players satisfies the bound.
    refine ⟨f fun i => (nonempty_of_isProbabilityMeasure (μ i)).some, Finset.univ, ?_, ?_⟩
    · rw [Finset.card_univ, Fintype.card_fin]
      linarith [sqrt_nonneg n, le_mul_of_one_le_left n.cast_nonneg dense, n.cast_nonneg (α := ℝ)]
    · simp [forceProb, canForce_univ, hη.le]

end CoinFlipping
