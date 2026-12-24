import CollisionMemory.ManyCollisions
import CollisionMemory.ManyCollisions.Disjoint

/-! # The collisions need not be disjoint (Remark 7.3) -/

namespace CollisionMemory
open Filter

/-- Apply Theorem 7.2(b) to `k / lg² N` disjoint collisions. -/
theorem distinct_collisions_tradeoff : DistinctCollisionsTradeoff := by
  intro p p_pos ε ε_pos
  obtain ⟨δ, δ_pos, tradeoff⟩ := many_collisions_tradeoff (p / 2) (half_pos p_pos) (ε / 2) (half_pos ε_pos)
  have large (C : ℝ) : ∀ᶠ n : ℕ in atTop, C ≤ (n : ℝ) := by growth
  have log_small : ∀ᶠ n : ℕ in atTop, Real.logb 2 n ≤ (n : ℝ) ^ δ := by growth
  have logs_small (a : ℝ) (ha : 0 < a) : ∀ᶠ n : ℕ in atTop, 16 * Real.logb 2 n ^ 4 ≤ (n : ℝ) ^ a := by growth
  filter_upwards [tradeoff, large (Real.exp 4 / (p / 2)), log_small, logs_small _ (half_pos ε_pos), eventually_ge_atTop 2]
    with N tradeoff large log_small logs_small two_le _ M le k k_pos T T_pos S S_pos A within writeOnly success
  have N_pos : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  obtain ⟨L, log, L_pos, L_le⟩ := exists_bits two_le
  have log_le : Real.logb 2 M ≤ (N : ℝ) ^ δ := by
    rcases M.eq_zero_or_pos with rfl | M_pos
    · simpa using Real.rpow_nonneg N_pos.le δ
    · exact (Real.logb_le_logb_of_le one_lt_two (Nat.cast_pos.2 M_pos) (Nat.cast_le.2 le)).trans log_small
  obtain ⟨j, below, above⟩ : ∃ j, L ^ 2 * j ≤ k - 1 ∧ k - 1 < L ^ 2 * (j + 1) :=
    ⟨_, Nat.mul_div_le _ _, Nat.lt_mul_div_succ _ (Nat.pow_pos L_pos)⟩
  have rare : Real.exp 4 / N ≤ p / 2 := (div_le_iff₀ N_pos).2 ((div_le_iff₀' (half_pos p_pos)).1 large)
  have disjoint := tradeoff M log_le (j + 1) j.succ_pos T T_pos S S_pos A within (fun _ => writeOnly)
    (by linarith [success.trans (distinctCollisionsProb_le (k := j + 1) A le log (below.trans_lt (by omega)))])
  have loss : ((L : ℝ) ^ 2) ^ 2 ≤ (N : ℝ) ^ (ε / 2) := by linarith [pow_le_pow_left₀ (Nat.cast_nonneg L) L_le 4]
  have k_le : (k : ℝ) ≤ (L : ℝ) ^ 2 * (j + 1 : ℕ) := by exact_mod_cast (by omega : k ≤ L ^ 2 * (j + 1))
  calc (k : ℝ) ^ 2 * (N : ℝ) ^ (1 - ε) ≤ ((L : ℝ) ^ 2 * (j + 1 : ℕ)) ^ 2 * (N : ℝ) ^ (1 - ε) := by gcongr
    _ ≤ (N : ℝ) ^ (ε / 2) * ((j + 1 : ℕ) : ℝ) ^ 2 * (N : ℝ) ^ (1 - ε) := by rw [mul_pow]; gcongr
    _ = ((j + 1 : ℕ) : ℝ) ^ 2 * (N : ℝ) ^ (1 - ε / 2) := by
      rw [show 1 - ε / 2 = ε / 2 + (1 - ε) by ring, Real.rpow_add N_pos]; ring
    _ ≤ _ := disjoint

end CollisionMemory
