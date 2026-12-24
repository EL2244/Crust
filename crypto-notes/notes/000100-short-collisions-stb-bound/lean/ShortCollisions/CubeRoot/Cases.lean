import ShortCollisions.CubeRoot.Theorem
import ShortCollisions.MerkleDamgard.Theorem

/-! # The conjecture for `B ≥ T ^ (1/3)`, from the bound with a free parameter `h` -/

noncomputable section
namespace ShortCollisions
open Real

/-- In the three ranges the conjectured bound absorbs the term `√κ S T / N`. -/
theorem sqrt_term_le {N S T B : ℕ} [NeZero N] (advice : S * T * B ≤ N) (range : T ≤ B ^ 3 ∨ S * T ^ 2 ≤ B ^ 2 * N ∨ S ^ 3 ≤ N) :
    √(S * T ^ 2 / N) * (S * T / N) ≤ stb N S T B := by
  have pos : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have first (h : S * T ^ 2 ≤ B ^ 2 * N) : S * T ^ 2 * (S * T) ^ 2 ≤ (S * T * B + T ^ 2) ^ 2 * N :=
    calc _ ≤ (S * T * B) ^ 2 * N := by linarith [Nat.mul_le_mul_left ((S * T) ^ 2) h]
      _ ≤ _ := by gcongr; omega
  have squares : S * T ^ 2 * (S * T) ^ 2 ≤ (S * T * B + T ^ 2) ^ 2 * N := by
    rcases range with h | h | h
    · exact first (by linarith [Nat.mul_le_mul_left (S * T) h, Nat.mul_le_mul_left (B ^ 2) advice])
    · exact first h
    · calc _ ≤ (T ^ 2) ^ 2 * N := by linarith [Nat.mul_le_mul_left (T ^ 4) h]
        _ ≤ _ := by gcongr; omega
  rw [stb, ← mul_div_assoc, div_le_div_iff_of_pos_right pos]
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [mul_pow, sq_sqrt (by positivity), div_mul_eq_mul_div, div_le_iff₀ pos]
  exact_mod_cast squares

/-- **The conjecture for `B ≥ T ^ (1/3)` and `S T B ≤ N ^ (1 - δ)`.** Take `h = ⌈1 / δ⌉ + 1`. -/
theorem conjecture_above_cube_root : ConjectureAboveCubeRoot := by
  obtain ⟨c, bound⟩ := cube_root_bound
  refine ⟨3 * |c| + 1, fun N M S T B _ _ adm range δ δ0 δ1 gap => ?_⟩
  have N16 : (16 : ℝ) ≤ N := by exact_mod_cast adm.sixteen_le
  have pos : (0 : ℝ) < N := by linarith
  have logs : 1 ≤ lg N ^ 5 := one_le_pow₀ (one_le_logb one_lt_two (by linarith))
  have inv : 1 ≤ δ⁻¹ := (one_le_inv₀ δ0).2 δ1
  have base : 3 ≤ 6 / δ := by rw [div_eq_mul_inv]; linarith
  obtain trivial | ⟨advice, time⟩ := trivial_or_sparse N S T B
  · exact (Game.advantage_le_one _ _ _).trans (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_rpow (by linarith) (by positivity)) logs) trivial)
  have ceil : (⌈δ⁻¹⌉₊ + 1 : ℝ) ≤ 3 * δ⁻¹ := by linarith [Nat.ceil_lt_add_one (zero_le_one.trans inv)]
  -- The conjectured bound absorbs the third term, since `κ ≤ N` and `(S T B / N) ^ (h - 1) ≤ 1 / N`.
  have last : (S * T ^ 2 / N : ℝ) * (S * T * B / N) ^ (⌈δ⁻¹⌉₊ + 1) ≤ stb N S T B := by
    have small : (S * T * B / N : ℝ) ^ ⌈δ⁻¹⌉₊ ≤ (N : ℝ)⁻¹ :=
      calc _ ≤ ((N : ℝ) ^ (-δ)) ^ ⌈δ⁻¹⌉₊ := pow_le_pow_left₀ (by positivity)
            (by rwa [div_le_iff₀ pos, ← rpow_add_one pos.ne', neg_add_eq_sub]) _
        _ ≤ _ := by
          rw [← rpow_natCast, ← rpow_mul pos.le, ← rpow_neg_one (N : ℝ)]
          exact rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith [Nat.le_ceil δ⁻¹, mul_inv_cancel₀ δ0.ne'])
    have κ : (S * T ^ 2 / N : ℝ) ≤ N := by
      have : S ≤ N := ((Nat.le_mul_of_pos_right S (adm.blocks_pos.trans adm.blocks_le)).trans
        (Nat.le_mul_of_pos_right _ adm.blocks_pos)).trans advice
      rw [div_le_iff₀ pos]; exact_mod_cast Nat.mul_le_mul this time
    calc _ ≤ N * ((N : ℝ)⁻¹ * (S * T * B / N)) := by rw [pow_succ _ ⌈δ⁻¹⌉₊]; gcongr
      _ ≤ _ := by rw [mul_inv_cancel_left₀ pos.ne', stb]; gcongr; exact le_add_of_nonneg_right (sq_nonneg _)
  -- The factor in front comes from `2 h ≤ 6 / δ`.
  have factor : (2 * (⌈δ⁻¹⌉₊ + 1 : ℕ) : ℝ) ^ (c * (⌈δ⁻¹⌉₊ + 1 : ℕ)) * 3 ≤ (6 / δ) ^ ((3 * |c| + 1) / δ) := by
    push_cast
    have h0 : (0 : ℝ) ≤ ⌈δ⁻¹⌉₊ := Nat.cast_nonneg _
    calc _ ≤ (6 / δ) ^ (|c| * (3 * δ⁻¹)) * (6 / δ) ^ δ⁻¹ := mul_le_mul
          ((rpow_le_rpow_of_exponent_le (by linarith) (mul_le_mul (le_abs_self c) ceil (by positivity) (abs_nonneg c))).trans
            (rpow_le_rpow (by positivity) (by rw [div_eq_mul_inv]; linarith) (by positivity)))
          (base.trans (self_le_rpow_of_one_le (by linarith) inv)) (by norm_num) (by positivity)
      _ = _ := by rw [← rpow_add (by linarith)]; congr 1; ring
  have nonneg : 0 ≤ lg N ^ 5 * stb N S T B := mul_nonneg (by linarith) (by rw [stb]; positivity)
  refine (bound N M S T B (⌈δ⁻¹⌉₊ + 1) adm (by omega)).trans ((mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add le_rfl (sqrt_term_le advice range)) last) (mul_nonneg (by positivity) (by linarith))).trans ?_)
  linarith [mul_le_mul_of_nonneg_right factor nonneg]

/-- **Without the gap `δ`.** Take `δ = √(lg lg N / lg N)`. If `S T B > N ^ (1 - δ)`, then the bound is at least one. -/
theorem conjecture_almost_above_cube_root : ConjectureAlmostAboveCubeRoot := by
  obtain ⟨c, bound⟩ := conjecture_above_cube_root
  refine ⟨3 * |c| + 5, fun N M S T B _ _ adm range => ?_⟩
  have N16 : (16 : ℝ) ≤ N := by exact_mod_cast adm.sixteen_le
  have pos : (0 : ℝ) < N := by linarith
  have l4 : 4 ≤ lg N := (le_logb_iff_pow_le (k := 4) one_lt_two pos).2 (by linarith)
  have l0 : 0 < lg N := by linarith
  have ll1 : 1 ≤ lg (lg N) := one_le_logb one_lt_two (by linarith)
  have ll_le : lg (lg N) ≤ lg N := logb_two_le_self l0.le
  have two_l : (2 : ℝ) ^ lg N = N := two_rpow_logb pos
  have two_ll : (2 : ℝ) ^ lg (lg N) = lg N := two_rpow_logb l0
  have square := sq_sqrt (by positivity : 0 ≤ lg N * lg (lg N))
  have r0 := sqrt_nonneg (lg N * lg (lg N))
  -- Now `δ = r / lg N`. Each of `(6 / δ) ^ (1 / δ)`, `lg N` and `N ^ δ` is at most a fixed power of `2 ^ r`.
  generalize √(lg N * lg (lg N)) = r at square r0
  have low : lg (lg N) ≤ r := le_of_pow_le_pow_left₀ two_ne_zero r0 (by nlinarith)
  have high : r ≤ lg N := le_of_pow_le_pow_left₀ two_ne_zero l0.le (by nlinarith)
  have r_pos : 0 < r := by linarith
  have nonneg : 0 ≤ stb N S T B := by rw [stb]; positivity
  rcases le_total (S * T * B : ℝ) ((N : ℝ) ^ (1 - r / lg N)) with gap | full
  · refine (bound N M S T B adm range (r / lg N) (by positivity) ((div_le_one l0).2 high) gap).trans
      (mul_le_mul_of_nonneg_right ?_ nonneg)
    have base : 1 ≤ 6 / (r / lg N) := by rw [div_div_eq_mul_div, le_div_iff₀ r_pos]; linarith
    have cube : 6 / (r / lg N) ≤ (2 : ℝ) ^ (lg (lg N) * (3 : ℕ)) := by
      rw [rpow_mul zero_le_two, two_ll, rpow_natCast, div_div_eq_mul_div, div_le_iff₀ r_pos]
      exact le_trans (by nlinarith [mul_pos l0 l0]) (le_mul_of_one_le_right (by positivity) (by linarith))
    calc _ ≤ ((2 : ℝ) ^ (lg (lg N) * (3 : ℕ))) ^ (|c| / (r / lg N)) * (2 : ℝ) ^ (lg (lg N) * (5 : ℕ)) := by
          rw [rpow_mul zero_le_two _ (5 : ℕ), two_ll, rpow_natCast]
          exact mul_le_mul_of_nonneg_right ((rpow_le_rpow_of_exponent_le base (by gcongr; exact le_abs_self c)).trans
            (rpow_le_rpow (by positivity) cube (by positivity))) (by positivity)
      _ ≤ _ := by
          have : lg (lg N) * (3 : ℕ) * (|c| / (r / lg N)) = 3 * |c| * r := by
            push_cast; field_simp; rw [square]; ring
          rw [← rpow_mul zero_le_two, ← rpow_add two_pos, this]
          exact rpow_le_rpow_of_exponent_le one_le_two (by push_cast; linarith)
  · have large : (2 : ℝ) ^ (-r) ≤ stb N S T B := by
      have : (N : ℝ) ^ (1 - r / lg N) = (2 : ℝ) ^ (-r) * N := by
        rw [sub_eq_neg_add, rpow_add_one pos.ne']
        conv_lhs => enter [1, 1]; rw [← two_l]
        rw [← rpow_mul zero_le_two, mul_neg, mul_div_cancel₀ _ l0.ne']
      rw [stb, le_div_iff₀ pos]
      linarith [sq_nonneg (T : ℝ)]
    refine (Game.advantage_le_one _ _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left large (by positivity)))
    rw [← rpow_add two_pos]
    exact one_le_rpow one_le_two (by nlinarith [abs_nonneg c])

end ShortCollisions
