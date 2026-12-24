import MerkleKeySize.Attack
import MerkleKeySize.Total.Attacker

/-! # Theorem 3.7 and its relatives

The work is done in `nonAdaptive_attack`. What is left is to choose the number of rounds and the size of the checksum. -/

namespace MerkleKeySize
open Real KEM

private theorem log_card_with_checksum (l k : ℕ) :
    log (Fintype.card (BitString l × Option (Fin k))) = l * log 2 + log (k + 1) := by
  rw [Fintype.card_prod, Nat.cast_mul, log_mul (by simp) (Nat.cast_ne_zero.2 Fintype.card_ne_zero), log_card_bitString]
  simp

theorem eve_decrypts_if_alice_is_non_adaptive : EveDecryptsIfAliceIsNonAdaptive := by
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (3 / ε)
  have k0 : (0 : ℝ) < k := lt_trans (by positivity) hk
  have : NeZero k := ⟨(Nat.cast_pos.1 k0).ne'⟩
  refine ⟨k * (5 * k ^ 3), fun b l κ W E pos hW nonAdaptive => ?_⟩
  obtain ⟨n, hn⟩ : ∃ n, n = 5 * k ^ 3 * W * (b + l + 1) := ⟨_, rfl⟩
  have W0 : (0 : ℝ) < W := Nat.cast_pos.2 pos
  have n0 : (0 : ℝ) < n := by rw [hn]; push_cast; positivity
  have : NeZero n := ⟨(Nat.cast_pos.1 n0).ne'⟩
  refine (E.breakable_start (k * n)).mono (by rw [hn]; exact le_of_eq (by ring)) ?_
  -- Markov's inequality: Eve loses little by giving up after `k n` queries.
  have bound (T : ℕ) : E.start.ex (·.value T) ≤ T * (1 / (k * n)) + E.start.ex (·.value (k * n)) := by
    rcases le_total T (k * n) with few | many
    · exact le_add_of_nonneg_of_le (by positivity) (Law.ex_mono _ fun σ : E.State => σ.value_mono few)
    · refine le_add_of_le_of_nonneg (Law.ex_le_const _ fun σ : E.State => (σ.value_le_one T).trans ?_)
        (Law.ex_nonneg _ _ fun σ : E.State => σ.value_nonneg _)
      rw [mul_one_div, one_le_div (by positivity)]
      exact_mod_cast many
  have attack := nonAdaptive_attack hW nonAdaptive pos bound n k (log_card_bitString b) (log_card_with_checksum l k)
  have gaveUp : (n - 1 : ℝ) * (1 / (k * n)) ≤ 1 / k := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) k0]
    linarith
  have nats : b * log 2 + (l * log 2 + log (k + 1)) ≤ 2 * (k * (b + l + 1)) := by
    have one : log 2 ≤ 2 * k := by linarith [log_two_lt_one, Nat.one_le_cast (α := ℝ).2 (NeZero.pos k)]
    linarith [log_le_sub_one_of_pos (x := k + 1) (by positivity),
      mul_le_mul_of_nonneg_left one (show (0 : ℝ) ≤ b + l by positivity)]
  have distance : √(5 * (b * log 2 + (l * log 2 + log (k + 1))) * W / (2 * n)) ≤ 1 / k := sqrt_le_iff.2 ⟨by positivity,
    calc _ ≤ 5 * (2 * (k * (b + l + 1))) * W / (2 * n : ℝ) := by gcongr 5 * ?_ * _ / _
      _ = _ := by rw [hn]; push_cast; field_simp⟩
  linarith [(div_lt_comm₀ hε k0).1 hk, mul_one_div (3 : ℝ) k]

theorem total_length : TotalLength := by
  intro b l κ W bits E hW nonAdaptive secure correct hκ
  by_contra! short
  have length0 : (0 : ℝ) ≤ b + l := by positivity
  have pos : 0 < W := Nat.pos_of_ne_zero fun zero => by simp [zero] at short; linarith
  have W0 : (0 : ℝ) < W := Nat.cast_pos.2 pos
  have level : (0 : ℝ) < 2 ^ bits := by positivity
  have hn := Nat.le_ceil ((2 : ℝ) ^ bits / 3)
  have hn' := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 2 ^ bits / 3 by positivity)
  generalize ⌈(2 : ℝ) ^ bits / 3⌉₊ = n at hn hn'
  have : NeZero n := ⟨(Nat.cast_pos (α := ℝ).1 (by linarith)).ne'⟩
  have few : (b + l + 8) * (13 * W) ≤ (2 : ℝ) ^ bits := (le_div_iff₀ (by positivity)).1 (by linarith)
  -- An attacker with `T` queries has a budget of `T + 1`.
  have bound (T : ℕ) : E.start.ex (·.value T) ≤ T * ((2 : ℝ) ^ bits)⁻¹ + ((2 ^ bits)⁻¹ + 1 / Fintype.card (BitString κ)) :=
    (Law.ex_mono _ fun σ : E.State => σ.value_mono T.le_succ).trans
      ((secure.ex_start_value_le T.succ_pos).trans_eq (by push_cast; ring))
  have extra : ((2 : ℝ) ^ bits)⁻¹ ≤ 104⁻¹ :=
    inv_anti₀ (by norm_num) (le_trans (by nlinarith [Nat.one_le_cast (α := ℝ).2 pos]) few)
  have attack := nonAdaptive_attack hW nonAdaptive pos bound n 255
    (log_card_bitString b) (log_card_with_checksum l 255)
  rw [show ((255 : ℕ) + 1 : ℝ) = 2 ^ 8 by norm_num, log_pow] at attack
  push_cast at attack
  have queries : (n - 1) * ((2 : ℝ) ^ bits)⁻¹ ≤ 1 / 3 := (div_le_iff₀ level).2 (by linarith)
  have distance : √(5 * (b * log 2 + (l * log 2 + 8 * log 2)) * W / (2 * n)) ≤ 0.633 := by
    refine sqrt_le_iff.2 ⟨by norm_num, (div_le_iff₀ (by linarith)).2 ?_⟩
    linarith [mul_le_mul few log_two_lt_d9.le log_two_pos.le level.le]
  rw [KEM.failure] at correct
  linarith [inv_card_bitString_le hκ]

theorem merkle_total_length_is_nearly_optimal : MerkleTotalLengthIsNearlyOptimal := by
  intro b l κ W bits E cheap pos hW nonAdaptive secure correct hκ
  have W0 : (0 : ℝ) < W := Nat.cast_pos.2 pos
  have lower := total_length b l κ W bits E hW nonAdaptive secure correct hκ
  have upper : (puzzleCount bits W : ℝ) < 2 ^ (bits + 1) / W + 1 := Nat.ceil_lt_add_one (by positivity)
  rw [rpow_sub two_pos, show (2 : ℝ) ^ (7 : ℝ) = 128 by norm_num, le_div_comm₀ W0 (by norm_num)] at cheap
  rw [rpow_add two_pos, rpow_one, mul_div_right_comm] at upper
  rw [mul_comm, ← div_div] at lower
  rw [mul_right_comm 140]
  exact Nat.mul_le_mul_right _ (Nat.cast_le (α := ℝ).1 (by push_cast; linarith))

end MerkleKeySize
