import CoinFlipping.Agreement.Tables
import CoinFlipping.Rounds.Induction
import Shared.LinearAlgebra.GrowthTactic

/-!
# Byzantine agreement (Section 11)

For each choice of its coins a protocol is defeated by some failure pattern (`exists_defeating_pattern`). There are so
few patterns that a small coalition can force which one it is (Corollary 10.5), and then carry it out
(`exists_attack`).
-/

namespace CoinFlipping

open Filter Finset

/-- The attack with `m = a r` blocks and `N = 4 m³`. -/
theorem agreement_fails {n r a : ℕ} {Msg : Type} (P : AgreementProtocol n Msg) (hr : 1 ≤ r) (ha : 8 ≤ a)
    (hn : 5 * (4 * (a * r : ℝ) ^ 3) ^ 4 ≤ iterLog (r + 1) n) :
    ∃ (input : Fin n → Bool) (Q : Finset (Fin n)) (σ : Strategy Q (Fin n → Msg)),
      (Q.card : ℝ) ≤ 8 / a * n ∧ 1 - 8 / a ≤ prob (P.outputs input σ r) fun output => ¬Agreed Q input output := by
  obtain ⟨m, hm⟩ : ∃ m, m = a * r := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = 4 * m ^ 3 := ⟨_, rfl⟩
  have m_r : 8 * r ≤ m := hm ▸ Nat.mul_le_mul_right r ha
  have m_a : a ≤ m := hm ▸ Nat.le_mul_of_pos_right a hr
  have N_m : 8 ^ 2 * m ≤ m ^ 3 := Nat.mul_le_mul_right m (Nat.pow_le_pow_left (by omega) 2)
  replace hn : 5 * (N : ℝ) ^ 4 ≤ iterLog (r + 1) n := by rw [hN, hm]; exact_mod_cast hn
  -- Divide the players into blocks, and force a pattern.
  obtain ⟨block, lower, upper⟩ := exists_blocks n (N := m) (by omega)
  have n_N : N ≤ n := by
    have : 5 * N ^ 4 ≤ n := by exact_mod_cast hn.trans (iterLog_le_self _ _)
    linarith [Nat.le_self_pow (by omega : 4 ≠ 0) N, N.zero_le]
  obtain ⟨x, -⟩ := (P.send ⟨0, by omega⟩ ⟨true, [], []⟩).support_nonempty
  let W : Network n m Msg := ⟨block, x ⟨0, by omega⟩⟩
  obtain ⟨F, Q, few, strong⟩ := force_of_le_iterLog (N := N) (by omega)
    ((Nat.mul_le_mul_left 2 (Pattern.card_le (by omega))).trans
      (by rw [← pow_succ']; exact Nat.pow_le_pow_right two_pos (by omega)))
    r.succ_pos hn _ (W.auxiliary P (r := r) (by omega))
  -- The forcing set is far smaller than a block.
  have a0 : (0 : ℝ) < a := Nat.cast_pos.2 (by omega)
  have m0 : (0 : ℝ) < m := Nat.cast_pos.2 (by omega)
  have N0 : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have large : (2 : ℝ) ≤ n / m := (le_div_iff₀ m0).2 (by exact_mod_cast (by omega : 2 * m ≤ n))
  have tiny : (Q.card : ℝ) ≤ n / m / 4 := calc
    _ ≤ 5 / (20 * m : ℝ) * n := few.trans (by gcongr; exact_mod_cast (by omega : 20 * m ≤ N))
    _ = _ := by ring
  obtain ⟨σ, wins⟩ := Network.exists_attack (W := W) (Q := Q) (p := 1 - 8 / a)
    (fun u => lt_of_lt_of_le (by
      rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le (by omega)]
      exact_mod_cast (le_div_iff₀ m0).1 (by linarith : (2 * Q.card + 1 : ℝ) ≤ n / m)) (lower u))
    (sub_nonneg.2 ((div_le_one a0).2 (by exact_mod_cast ha)))
    (lt_of_lt_of_le (sub_lt_sub_left ((div_lt_div_iff₀ N0 a0).2 (by exact_mod_cast (by omega : 5 * a < 8 * N))) 1) strong)
  refine ⟨_, _, σ, ?_, wins⟩
  have faulty : (#F.faulty : ℝ) ≤ 2 * r := by exact_mod_cast F.card_faulty_le
  have r1 : (1 : ℝ) ≤ r := Nat.one_le_cast.2 hr
  calc _ ≤ (Q.card : ℝ) + #{i | block i ∈ F.faulty} := by exact_mod_cast card_union_le _ _
    _ ≤ 4 * r * (n / m) + 2 * r * (2 * (n / m)) :=
      add_le_add (by linarith [mul_le_mul_of_nonneg_right r1 (two_pos.le.trans large)])
        ((upper _).trans (mul_le_mul faulty (by linarith) (by linarith) (by linarith)))
    _ = 8 / a * n := by rw [hm]; push_cast; field_simp; ring

/-- **Theorem 11.1.** -/
theorem agreementNeedsLogStar : AgreementNeedsLogStar := by
  intro ε hε
  obtain ⟨a, ha, small⟩ : ∃ a : ℕ, 8 ≤ a ∧ 8 / (a : ℝ) ≤ ε := Eventually.exists (f := atTop) (by growth)
  have a0 : (0 : ℝ) < a := Nat.cast_pos.2 (by omega)
  have room : ∀ᶠ L : ℕ in atTop, 2 < ε * L ∧ 5 * (4 * (a * L : ℝ) ^ 3) ^ 4 ≤ 2 ^ ⌊ε * L / 2⌋₊ := by growth
  filter_upwards [tendsto_logStar.eventually room] with n ⟨two, room⟩ r hr rounds Msg P
  have spare : r + 1 + ⌊ε * logStar n / 2⌋₊ < logStar n := by
    rw [← Nat.cast_lt (α := ℝ)]
    push_cast
    linarith [Nat.floor_le (by linarith : 0 ≤ ε * logStar n / 2)]
  obtain ⟨input, Q, σ, few, wins⟩ := agreement_fails P hr ha
    (le_trans (by gcongr; omega) (room.trans (two_pow_le_iterLog_of_lt_logStar spare)))
  exact ⟨input, Q, σ, few.trans (mul_le_mul_of_nonneg_right small n.cast_nonneg), by linarith⟩

end CoinFlipping
