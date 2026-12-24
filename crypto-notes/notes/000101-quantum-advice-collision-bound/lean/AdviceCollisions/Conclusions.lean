import AdviceCollisions.Attacks.Classical
import AdviceCollisions.Attacks.Quantum
import AdviceCollisions.Loss

/-!
# The conclusions of Section 1

The upper bound and the attacks differ by a factor `N ^ o(1)`.
-/

noncomputable section
namespace AdviceCollisions
open Filter

local notation "lg" => Real.logb 2

/-- No adversary beats the formula for the quantum attack by a power of `N`. -/
theorem eventually_success_le {c δ : ℝ} (c_pos : 0 < c) (δ_pos : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], ∀ (M S T : ℕ) (A : Adversary (ZMod N) (Fin M) S T),
      A.success T ≤ (N : ℝ) ^ δ * (c * min 1 ((T + S / lg N) * T ^ 2 / N)) := by
  have slower : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (δ / 2) * lg N ≤ (N : ℝ) ^ δ * c := by growth
  filter_upwards [gains_only_add (δ / 2) (half_pos δ_pos), slower, eventually_ge_atTop 16] with N upper slower hN _ M S T A
  have N_ge : (1 : ℝ) ≤ N := Nat.one_le_cast.2 (by omega)
  have lg_ge : 1 ≤ lg N := by linarith [four_le_lg hN]
  have lg_pos := zero_lt_one.trans_le lg_ge
  rw [← mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right slower (by positivity))
  rw [mul_min_of_nonneg _ _ (by positivity), mul_one]
  refine le_min ((A.success_le_one T).trans (one_le_mul_of_one_le_of_one_le (Real.one_le_rpow N_ge (by positivity)) lg_ge)) ?_
  calc _ ≤ _ := upper M S T A
    _ ≤ (S + lg N * T) * T ^ 2 / (N : ℝ) ^ (1 - δ / 2) := by
        gcongr
        exact le_mul_of_one_le_left T.cast_nonneg lg_ge
    _ = _ := by
        rw [Real.rpow_sub (by linarith), Real.rpow_one, div_div_eq_mul_div]
        linear_combination -(N : ℝ) ^ (δ / 2) * S * T ^ 2 / N * mul_inv_cancel₀ lg_pos.ne'

theorem two_blocks_and_classical_advice_are_enough : TwoBlocksAndClassicalAdviceAreEnough := by
  obtain ⟨c, c_pos, attack⟩ := quantum_attack
  intro δ δ_pos
  filter_upwards [eventually_success_le c_pos δ_pos, eventually_ge_atTop 16] with N upper hN _ M S T hM
  obtain ⟨simple, classical, lower⟩ := attack N M S T hN hM
  exact ⟨simple, classical, fun A => (upper M S T A).trans (mul_le_mul_of_nonneg_left lower (by positivity))⟩

theorem one_resource_is_enough : OneResourceIsEnough := by
  obtain ⟨⟨c, c_pos, attack⟩, c', c'_pos, attack'⟩ := And.intro quantum_attack classical_attack
  intro δ δ_pos
  filter_upwards [eventually_success_le (half_pos (lt_min c_pos c'_pos)) δ_pos, eventually_ge_atTop 16]
    with N upper hN _ M S T hM hT
  obtain ⟨quantum, -, lower⟩ := attack N M 0 T hN hM
  obtain ⟨classical, lower'⟩ := attack' N M S T hN hM hT
  refine ⟨quantum, classical, fun A => (upper M S T A).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩
  have lg_pos : 0 < lg N := by linarith [four_le_lg hN]
  -- A sum of two gains is at most twice the larger one.
  have split {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : z ≤ x + y) : min c c' * min 1 z ≤ c * min 1 x + c' * min 1 y := calc
    _ ≤ min c c' * (min 1 x + min 1 y) := mul_le_mul_of_nonneg_left (by simp only [min_def]; split_ifs <;> linarith) (by positivity)
    _ ≤ _ := by rw [mul_add]; gcongr ?_ * _ + ?_ * _; exacts [min_le_left _ _, min_le_right _ _]
  have both := split (x := T * T ^ 2 / N) (y := (1 + S / lg N) * T ^ 2 / N) (z := (T + S / lg N) * T ^ 2 / N)
    (by positivity) (by positivity) (by rw [← add_div, ← add_mul]; gcongr ?_ * _ / _; linarith)
  rw [Nat.cast_zero, zero_div, add_zero] at lower
  linarith [quantum.success_mono hT, le_max_left (quantum.success T) (classical.success T),
    le_max_right (quantum.success T) (classical.success T)]

theorem long_messages_have_a_higher_threshold : LongMessagesHaveAHigherThreshold := by
  intro γ _ δ δ_pos
  have slower : ∀ᶠ N : ℕ in atTop, 2 ≤ (N : ℝ) ^ (δ / 2) := by growth
  filter_upwards [gains_only_add (δ / 2) (half_pos δ_pos), slower] with N upper slower _ M S T B hB long few threshold A
  have N_pos : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have advice : (S * T ^ 2 : ℝ) ≤ (N : ℝ) ^ (1 + δ - γ) := by
    rw [Real.rpow_sub N_pos, le_div_iff₀ (Real.rpow_pos_of_pos N_pos _)]
    exact (mul_le_mul_of_nonneg_left long (by positivity)).trans threshold
  have queries : (T : ℝ) ^ 3 ≤ (N : ℝ) ^ (1 + δ - γ) :=
    few.trans (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 (NeZero.pos N)) (by linarith))
  calc _ ≤ _ := (A.success_mono hB).trans (upper M S T A)
    _ ≤ (N : ℝ) ^ (δ / 2) * (N : ℝ) ^ (1 + δ - γ) / (N : ℝ) ^ (1 - δ / 2) := div_le_div_of_nonneg_right
        (by linarith [mul_le_mul_of_nonneg_right slower (Real.rpow_pos_of_pos N_pos (1 + δ - γ)).le]) (by positivity)
    _ = _ := by rw [← Real.rpow_add N_pos, ← Real.rpow_sub N_pos]; congr 1; ring

theorem cube_root_is_needed : CubeRootIsNeeded := by
  intro p p_pos δ δ_pos
  have slower : ∀ᶠ N : ℕ in atTop, 2 * (N : ℝ) ^ (1 - 3 * δ) ≤ p * (N : ℝ) ^ (1 - δ) := by growth
  filter_upwards [gains_only_add δ δ_pos, slower] with N upper slower _ M T A succeeds
  have N_pos : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have cost := (le_div_iff₀ (Real.rpow_pos_of_pos N_pos _)).1 (succeeds.trans (upper M T T A))
  refine le_of_pow_le_pow_left₀ three_ne_zero T.cast_nonneg ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul N_pos.le, show (1 / 3 - δ) * (3 : ℕ) = 1 - 3 * δ by push_cast; ring]
  linarith

theorem cube_root_is_enough : CubeRootIsEnough := by
  obtain ⟨⟨c, c_pos, attack⟩, c', c'_pos, attack'⟩ := And.intro quantum_attack classical_attack
  refine ⟨min c c', lt_min c_pos c'_pos, fun δ δ_pos => ?_⟩
  have faster : ∀ᶠ N : ℕ in atTop, 2 ≤ (N : ℝ) ^ (1 / 3 + δ) ∧ N * lg N ≤ ((N : ℝ) ^ (1 / 3 + δ)) ^ 3 := by growth
  filter_upwards [faster, eventually_ge_atTop 16] with N faster hN _ M T hM hT
  have N_pos : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have two_le : 2 ≤ T := by exact_mod_cast faster.1.trans hT
  have lg_ge : 1 ≤ lg N := by linarith [four_le_lg hN]
  have cube : N ≤ (T : ℝ) ^ 3 / lg N := (le_div_iff₀ (by linarith)).2 (faster.2.trans (pow_le_pow_left₀ (by positivity) hT 3))
  obtain ⟨quantum, -, lower⟩ := attack N M 0 T hN hM
  obtain ⟨classical, lower'⟩ := attack' N M T T hN hM two_le
  rw [min_eq_left ((one_le_div N_pos).2 (by push_cast; linear_combination cube + div_le_self (pow_nonneg T.cast_nonneg 3) lg_ge)),
    mul_one] at lower
  rw [min_eq_left ((one_le_div N_pos).2 (by linear_combination cube + sq_nonneg (T : ℝ))), mul_one] at lower'
  exact ⟨⟨quantum, (min_le_left _ _).trans (lower.trans (quantum.success_mono two_le))⟩, classical, (min_le_right _ _).trans lower'⟩

end AdviceCollisions
