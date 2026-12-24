import Shared.Probability.Concentration.Binomial

/-! # Fixing a random set -/

namespace CoinFlipping

/-- If a `β`-random set succeeds with probability `1 - η`, then some fixed set of at most twice the expected size
succeeds with probability `1 - 2η`. -/
theorem exists_fixed_subset {n : ℕ} {β η : ℝ} (hn : 0 < n) (hβ : 0 < β) (hβ' : β ≤ 1) (hη : 0 < η)
    {p : Finset (Fin n) → ℝ} (hp : ∀ R, p R ≤ 1) (mean : 1 - η ≤ (randomSubset (Fin n) β).ex p) :
    ∃ R : Finset (Fin n), R.card ≤ 2 * β * n ∧ 1 - 2 * η ≤ p R := by
  have size : ((randomSubset (Fin n) β).ex fun R => R.card) = n * β := by
    simpa [pr_randomSubset_mem hβ.le hβ'] using (randomSubset (Fin n) β).ex_card_filter Finset.univ fun i R => i ∈ R
  have n0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have a0 : 0 < 2 * β * n := by positivity
  have b0 : 0 < 2 * η := by positivity
  obtain ⟨R, hR⟩ := (randomSubset (Fin n) β).exists_le_ex fun R => R.card / (2 * β * n) + (1 - p R) / (2 * η)
  rw [Law.ex_add, Law.ex_div_const, Law.ex_div_const, Law.ex_sub, Law.ex_const, size] at hR
  have first : n * β / (2 * β * n) ≤ 1 / 2 := (div_le_iff₀ a0).2 (by linarith)
  have second : (1 - (randomSubset (Fin n) β).ex p) / (2 * η) ≤ 1 / 2 := (div_le_iff₀ b0).2 (by linarith)
  have := div_nonneg (Nat.cast_nonneg R.card) a0.le
  have := div_nonneg (sub_nonneg.2 (hp R)) b0.le
  exact ⟨R, (div_le_one a0).1 (by linarith), by linarith [(div_le_one (a := 1 - p R) b0).1 (by linarith)]⟩

end CoinFlipping
