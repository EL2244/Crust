import CoinFlipping.Rounds.Induction
import Shared.LinearAlgebra.GrowthTactic

/-!
# Many rounds (Section 10)

Theorems 1.3 and 1.4 come from the same induction, `Force.add`. For Theorem 1.4 it starts from no rounds at all, and
for Theorem 1.3 from the bound `n / log² n` for one round.
-/

namespace CoinFlipping

open Filter Finset

/-- With `log* n - O(1)` rounds, Corollary 10.5 applies with as large an `N` as we like. -/
theorem exists_block_count {ε : ℝ} (hε : 0 < ε) : ∃ N c : ℕ, 512 ≤ N ∧ 5 / N + 2 / N < ε ∧
    ∀ n r, r + c ≤ logStar n → 5 * (N : ℝ) ^ 4 ≤ iterLog r n := by
  obtain ⟨N, hN, small⟩ : ∃ N : ℕ, 512 ≤ N ∧ 7 / (N : ℝ) < ε := Eventually.exists (f := atTop) (by growth)
  refine ⟨N, 5 * N ^ 4 + 1, hN, lt_of_eq_of_lt (by ring) small, fun n r h => ?_⟩
  exact le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) (two_pow_le_iterLog_of_lt_logStar (c := 5 * N ^ 4) h)

/-- **Theorem 1.4**, for coin flipping. -/
theorem coinNeedsLogStar : CoinNeedsLogStar := by
  intro ε hε
  obtain ⟨N, c, hN, small, large⟩ := exists_block_count hε
  have : (0 : ℝ) ≤ 2 / N := by positivity
  refine ⟨c, fun n r hr hn Msg P => ?_⟩
  obtain ⟨b, Q, few, strong⟩ := (force_of_le_iterLog (Out := Bool) hN (Nat.pow_le_pow_right two_pos (by omega : 2 ≤ N)) hr
    (large n r hn)).mono (α' := ε) (by linarith) le_rfl Msg P
  exact ⟨b, Q, few, Protocol.canForce_of_lt_power (by linarith)⟩

/-- **Theorem 1.4**, for leader election. The coalition forces the leader into one of `N` blocks, and recruits that
block. -/
theorem electionNeedsLogStar : ElectionNeedsLogStar := by
  intro ε hε
  obtain ⟨N, c, hN, small, large⟩ := exists_block_count hε
  have N0 : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  refine ⟨c, fun n r hr hn Msg P => ?_⟩
  obtain ⟨block, -, size⟩ := exists_blocks n (N := N) (by omega)
  have outputs : 2 * Fintype.card (Fin N) ≤ 2 ^ N := by simpa using Nat.mul_le_pow (a := 2) (by omega) N
  obtain ⟨k, Q, few, strong⟩ := force_of_le_iterLog hN outputs hr (large n r hn) Msg (P.map block)
  refine ⟨Q ∪ univ.filter (block · = k), ?_, Protocol.canForce_of_lt_power ?_⟩
  · have one : (1 : ℝ) ≤ n / N := (one_le_div N0).2 <| by
      have : (N : ℝ) ≤ N ^ 4 := by exact_mod_cast Nat.le_self_pow (by omega) N
      linarith [large n r hn, iterLog_le_self r n]
    have size : (#{i | block i = k} : ℝ) ≤ n / N + 1 := by simpa using size {k}
    calc _ ≤ (Q.card : ℝ) + #{i | block i = k} := by exact_mod_cast card_union_le _ _
      _ ≤ 5 / N * n + 2 * (n / N) := by linarith
      _ = (5 / N + 2 / N) * n := by ring
      _ ≤ ε * n := mul_le_mul_of_nonneg_right small.le n.cast_nonneg
  · refine lt_of_lt_of_le ?_ (strong.trans (Protocol.power_map_le subset_union_left fun i hi => by simp [hi]))
    linarith [div_pos two_pos N0]

/-- Theorem 1.3 for two rounds or more: Proposition 10.4 with `N = 2 ^ j` blocks, where `j = ⌊log⁽ʳ⁾ n / 5⌋`. -/
theorem force_several_rounds {C η : ℝ} (hC : 0 ≤ C) (hη : 0 < η)
    (one : ∀ N, 2 ≤ N → Force Bool 1 N (C / Real.logb 2 N ^ 2) η) :
    ∃ L : ℝ, ∀ n k : ℕ, 1 ≤ k → L ≤ iterLog (k + 1) n →
      Force Bool (k + 1) n (36 * (C + 1) / iterLog (k + 1) n ^ 2) (2 * η) := by
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, ∀ j ≥ J, 9 ≤ j ∧ 5 / (2 : ℝ) ^ j ≤ 1 / (j : ℝ) ^ 2 ∧ 5 / (2 : ℝ) ^ j ≤ η := by growth
  refine ⟨5 * J, fun n k hk hL => ?_⟩
  set ℓ := iterLog (k + 1) n
  obtain ⟨nine, negligible, error⟩ := hJ ⌊ℓ / 5⌋₊ (Nat.le_floor (by linarith))
  have below : (⌊ℓ / 5⌋₊ : ℝ) ≤ ℓ / 5 := Nat.floor_le (div_nonneg (iterLog_nonneg _ _) (by norm_num))
  have above := Nat.lt_floor_add_one (ℓ / 5)
  generalize ⌊ℓ / 5⌋₊ = j at *
  have nine' : (9 : ℝ) ≤ j := by exact_mod_cast nine
  have hN : 512 ≤ 2 ^ j := Nat.pow_le_pow_right two_pos nine
  have enough : 5 * (2 ^ j) ^ 4 ≤ 2 ^ (j * 5) := by
    rw [pow_mul, pow_succ' _ 4]
    exact Nat.mul_le_mul_right _ (by omega)
  have large : 2 ^ (j * 5) ≤ iterLog k n := (natCast_le_iterLog_succ (by omega)).1 (by push_cast; linarith)
  have := (one (2 ^ j) (by omega)).add hη.le hN (Nat.pow_le_pow_right two_pos (by omega : 2 ≤ 2 ^ j)) hk
    (le_trans (by exact_mod_cast enough) large)
  push_cast at this
  rw [add_comm 1 k, Real.logb_two_two_pow] at this
  refine this.mono ?_ (by linarith)
  have ℓ0 : 0 < ℓ := by linarith
  calc C / j ^ 2 + 5 / 2 ^ j ≤ (C + 1) / j ^ 2 := by rw [add_div]; linarith
    _ ≤ (C + 1) / (ℓ / 6) ^ 2 := by gcongr; linarith
    _ = _ := by field_simp; norm_num

/-- **Theorem 1.3.** -/
theorem manyRounds : ManyRounds := by
  intro η hη
  obtain ⟨δ, δ0, half, error⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 2 ∧ 2 * δ < η :=
    ⟨min η 1 / 3, by positivity, by linarith [min_le_right η 1], by linarith [min_le_left η 1]⟩
  obtain ⟨C, C0, one⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ N, 2 ≤ N → Force Bool 1 N (C / Real.logb 2 N ^ 2) δ :=
    ⟨_, by positivity, fun N hN => force_one_round hN δ0 half⟩
  obtain ⟨L, several⟩ := force_several_rounds C0 δ0 one
  refine ⟨36 * (C + 1) + L ^ 2, fun n r hr hn Msg P => ?_⟩
  suffices Force Bool r n ((36 * (C + 1) + L ^ 2) / iterLog r n ^ 2) (2 * δ) by
    obtain ⟨b, Q, few, strong⟩ := this Msg P
    exact ⟨b, Q, few.trans_eq (by ring), Protocol.canForce_of_lt_power (by linarith)⟩
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  have := sq_nonneg L
  rcases k.eq_zero_or_pos with rfl | hk
  · have two : (2 : ℝ) ^ 1 ≤ n := (natCast_le_iterLog_succ (r := 0) one_pos).1 (by exact_mod_cast hn)
    rw [iterLog_succ_of_pos (one_pos.trans_le hn)]
    exact (one n (by exact_mod_cast two)).mono (div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)) (by linarith)
  rcases le_total L (iterLog (k + 1) n) with large | bounded
  · exact (several n k hk large).mono (div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)) le_rfl
  · refine (force_all_players _ _ _).mono ((one_le_div (by positivity)).2 ?_) (by linarith)
    linarith [pow_le_pow_left₀ (iterLog_nonneg _ _) bounded 2]

end CoinFlipping
