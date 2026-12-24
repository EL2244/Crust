import ShortCollisions.Statements
import ShortCollisions.MerkleDamgard.FromTrees
import ShortCollisions.MerkleDamgard.Accidents

/-!
# The main bound, and the conjecture for `B ≥ √T`

Few roots of the offline graph lead to an accident (`typically_trees`), and by the selection lemma only the roots have to be counted
(`advantage_le_of_good_roots`).
-/

noncomputable section
namespace ShortCollisions
open Real MD

/-- **The main bound.** The term `S² T³ / N²` is `T` tries at the roots above the `(S T)² / N` accidents. -/
theorem main_bound : MainBound := by
  refine ⟨2 ^ 101, fun N M S T B _ _ adm => ?_⟩
  have N16 : (16 : ℝ) ≤ N := by exact_mod_cast adm.sixteen_le
  have log0 : 0 ≤ log N := log_nonneg (by linarith)
  have trees := typically_trees (V := Fin N) (Block := Fin N × Fin N) S (3 * T) B
  rw [Fintype.card_fin] at trees
  refine (advantage_le_of_good_roots adm le_rfl (by positivity) trees).trans ?_
  -- Of the bad roots, `S log N` are due to the conditioning, and the conjectured bound absorbs those.
  have logs : log N ≤ lg N ^ 5 :=
    (log_le_logb_two (by linarith)).trans (le_self_pow₀ (one_le_logb one_lt_two (by linarith)) (by norm_num))
  have advice : (S * T / N : ℝ) ≤ stb N S T B := by
    rw [stb]; gcongr; exact_mod_cast (Nat.le_mul_of_pos_right (S * T) adm.blocks_pos).trans (Nat.le_add_right _ (T ^ 2))
  have conditioning := mul_le_mul logs advice (by positivity) (log0.trans logs)
  push_cast
  have forced : 0 ≤ log N * (S * T / N) := by positivity
  have chance : (0 : ℝ) ≤ S ^ 2 * T ^ 3 / N ^ 2 := by positivity
  simp only [div_eq_mul_inv, ← inv_pow] at conditioning forced chance ⊢
  linarith only [conditioning, forced, chance]

/-- The conjectured bound is at least one unless `S T B ≤ N` and `T² ≤ N`. -/
theorem trivial_or_sparse (N S T B : ℕ) [NeZero N] : 1 ≤ stb N S T B ∨ (S * T * B ≤ N ∧ T ^ 2 ≤ N) := by
  refine (le_total N (S * T * B + T ^ 2)).imp (fun h => ?_) fun h => by omega
  rw [stb, one_le_div (Nat.cast_pos.2 (NeZero.pos N))]
  exact_mod_cast h

/-- In the four ranges the conjectured bound absorbs the unwanted term. -/
theorem unwanted_term_le {N S T B : ℕ} (advice : S * T * B ≤ N) (time : T ^ 2 ≤ N)
    (range : T ≤ B ^ 2 ∨ S * T ^ 2 ≤ B * N ∨ S ^ 4 ≤ N ∨ S ^ 2 * T ≤ N) : S ^ 2 * T ^ 3 ≤ (S * T * B + T ^ 2) * N := by
  have first (h : S * T ^ 2 ≤ B * N) : S ^ 2 * T ^ 3 ≤ (S * T * B + T ^ 2) * N := by
    linarith [Nat.mul_le_mul_left (S * T) h, Nat.zero_le (T ^ 2 * N)]
  have second (h : S ^ 2 * T ≤ N) : S ^ 2 * T ^ 3 ≤ (S * T * B + T ^ 2) * N := by
    linarith [Nat.mul_le_mul_left (T ^ 2) h, Nat.zero_le (S * T * B * N)]
  rcases range with h | h | h | h
  · exact first (by linarith [Nat.mul_le_mul_left (S * T) h, Nat.mul_le_mul_left B advice])
  · exact first h
  · exact second (Nat.mul_self_le_mul_self_iff.1 (by linarith [Nat.mul_le_mul h time]))
  · exact second h

/-- **The STB conjecture for `B ≥ √T`.** -/
theorem conjecture_above_square_root : ConjectureAboveSquareRoot := by
  obtain ⟨c, bound⟩ := main_bound
  refine ⟨2 * max c 1, fun N M S T B _ _ adm range => ?_⟩
  have N16 : (16 : ℝ) ≤ N := by exact_mod_cast adm.sixteen_le
  have pos : (0 : ℝ) < N := by linarith
  have logs : 1 ≤ lg N ^ 5 := one_le_pow₀ (one_le_logb one_lt_two (by linarith))
  have nonneg : 0 ≤ stb N S T B := by rw [stb]; positivity
  have le_logs := le_mul_of_one_le_left nonneg logs
  obtain trivial | ⟨advice, time⟩ := trivial_or_sparse N S T B
  · nlinarith [(mdGame N M B).advantage_le_one S T, le_max_right c 1]
  have absorbed : (S ^ 2 * T ^ 3 / N ^ 2 : ℝ) ≤ stb N S T B := by
    rw [stb, sq (N : ℝ), ← div_div, div_le_div_iff_of_pos_right pos, div_le_iff₀ pos]
    exact_mod_cast unwanted_term_le advice time range
  have c0 : 0 ≤ max c 1 := zero_le_one.trans (le_max_right c 1)
  linarith [bound N M S T B adm, mul_le_mul (le_max_left c 1) (absorbed.trans le_logs) (by positivity) c0,
    mul_le_mul_of_nonneg_right (le_max_left c 1) (nonneg.trans le_logs)]

end ShortCollisions
