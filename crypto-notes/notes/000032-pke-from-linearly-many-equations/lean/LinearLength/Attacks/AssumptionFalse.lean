import LinearLength.Attacks.AttackersMultipliers
import LinearLength.Attacks.LowNoise
import LinearLength.Attacks.OnTheLists

/-!
# The assumption is false at low noise (Section 5.1)

The attacker keeps one equation from each block, and takes the multipliers whose local rate `ρ` is just below `1 / 3` in
the three parts of that equation. There are almost `ρ ^ 3 M` of them, so Theorem 5.1 applies up to a noise rate of
almost `1 / 27`. The field that decryption needs is far larger than the test needs it to be.
-/

noncomputable section

namespace LinearLength
open Filter Real

variable {η : ℝ} {n : ℕ}

/-- Every `n ≥ n₀` is large enough for the test, as long as its `ε` is at least `2 ^ (-105)`. The reason is that
`n₀ ≥ 8 q log q` and `q ≥ 2 ^ 105`. -/
theorem enoughBits_of_n₀_le (nonneg : 0 ≤ η) (below : η < 1) (θ : Directions η) (large : n₀ η ≤ n) {ρ τ : ℝ}
    (gap : 1 ≤ 2 ^ 105 * ((1 - 3 * ρ) * τ / 2)) : LowNoise.EnoughBits (GF (logq η)) n ρ τ := by
  rw [LowNoise.EnoughBits, θ.card_eq, Nat.cast_pow, Nat.cast_ofNat, logb_two_two_pow]
  generalize (1 - 3 * ρ) * τ / 2 = ε at gap
  have logq_large : (105 : ℝ) ≤ logq η := by exact_mod_cast le_logq nonneg below
  have n_large := many_bits nonneg below large
  calc (logq η + 4 : ℝ) ≤ (logq η + 4) * (2 ^ 105 * ε) := le_mul_of_one_le_right (by linarith) gap
    _ = (logq η + 4) * 2 ^ 105 * ε := (mul_assoc ..).symm
    _ ≤ (n - 1) * ε := mul_le_mul_of_nonneg_right (by linarith) (by linarith)

/-- On any three parts of the blocks, the test tolerates a fraction of errors that is almost `1 / 27`. -/
theorem Blocks.exists_robustTest (nonneg : 0 ≤ η) (below : η < 1) (θ : Directions η) (large : n₀ η ≤ n) :
    ∃ c : ℕ, ∀ p m,
      HasRobustTest ((blocks θ m).select p) (GF n) (1 / 27 - 1 / 10 ^ 7) (((blocks θ m).M + 2) ^ c) := by
  -- The local rate `(x + 1) / 2 ^ 29` is the last multiple of `2 ^ (-29)` below `1 / 3`.
  let x : ℕ := 2 ^ 29 / 3 - 1
  obtain ⟨c, tests⟩ := exists_robustTest_of_localCodes (GF (logq η)) (ρ := (x + 1) / 2 ^ 29) (γ := (x / 2 ^ 29) ^ 3)
    (τ := 1 / 10 ^ 8) (η := 1 / 27 - 1 / 10 ^ 7) (by norm_num [x]) (by norm_num)
    (enoughBits_of_n₀_le nonneg below θ large (by norm_num [x])) (by norm_num [x])
  refine ⟨c, fun p m => ?_⟩
  obtain ⟨T, L, codes⟩ :=
    exists_localCodes (seven_le_logh nonneg below) θ.card_eq θ p m (x := x) (by decide) (by decide)
  exact tests _ T L (card_unknown_le θ m) codes

/-- **The assumption is false at noise rates below about `1 / 27`.** -/
theorem false_at_low_noise : FalseAtLowNoise := by
  intro η nonneg low
  have easy (θ : Directions η) (n) (large : n ≥ n₀ η) : Easy (fun m => Hct (blocks θ m)) (nonzero (GF n)) η := by
    obtain ⟨c, robust⟩ := Blocks.exists_robustTest nonneg (by linarith) θ large
    obtain ⟨a, pos, separates⟩ := separates_of_tolerates (η' := 1 / 27 - 1 / 10 ^ 7) nonneg (by linarith)
    refine easy_of_select (c := c) Hct_mem_schemeLists pos fun p m => ?_
    obtain ⟨test, circuit, complete, sound⟩ := robust p m
    exact ⟨test, circuit, separates complete sound⟩
  refine ⟨easy, fun ⟨θ, n, large, hard⟩ => ?_⟩
  have mem := Hct_mem_schemeLists (θ := θ)
  have grow := tendsto_atTop_mono (fun m => (M_schemeLists mem m).1) (Blocks.tendsto_M θ)
  exact (easy θ n large).not_hard grow (hard _ mem)

end LinearLength
