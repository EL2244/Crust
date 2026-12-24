import ManyRounds.Statements
import ManyRounds.SumOfProducts.Cipher
import ManyRounds.SumOfProducts.Count

/-! # The first ingredient: width makes up for rounds (Sections 2 and 7)

Guess the bits that pass between the rounds, and let each column check the ones that it sends. A bit of the ciphertext is
the sum, over all guesses, of the product of the checks. The identity shortens this sum to about 1/√log D guessed bits for
each wire, whatever the checks are. A round does no more than add n wires. -/

noncomputable section
namespace ManyRounds
open Filter Complexity
open CircuitMinimization.Identity (arcs)

theorem cipher_is_a_short_sum_of_products : Statements.CipherIsAShortSumOfProducts := by
  intro J factors γ pos small
  filter_upwards [exists_blocks factors pos small] with D ⟨Q, w, blocks, hops, fits, count⟩ r rounds
  obtain ⟨R, rfl⟩ : ∃ R, r = R + 1 := ⟨r - 1, by omega⟩
  obtain ⟨M₀, count⟩ := eventually_atTop.1 count
  refine eventually_atTop.2 ⟨M₀ + 1, fun u large C o => ?_⟩
  -- Deal the columns out evenly among the sites.
  obtain ⟨d, room, even⟩ : ∃ d, D ≤ 2 ^ (J * Q) * d ∧ 2 ^ (J * Q) * d ≤ 2 * D :=
    ⟨_, (Nat.lt_mul_div_succ D (Nat.two_pow_pos _)).le, by have := Nat.mul_div_le D (2 ^ (J * Q)); rw [Nat.mul_succ]; omega⟩
  obtain ⟨m, few, sum⟩ := C.isSumOfProducts o R blocks hops room even
  refine ⟨m, ?_, sum⟩
  -- This takes fewer than 4rn arcs.
  have long : u ≤ 2 * u * D ^ 2 :=
    le_trans (by omega) (Nat.le_mul_of_pos_right _ (Nat.pow_pos ((Nat.two_pow_pos _).trans_le fits)))
  have wires : arcs Q J (R * (2 * u) * d ^ 2) ≤ 4 * (R * (2 * u * D ^ 2)) := calc
    _ = R * (2 * u) * (2 ^ (J * Q) * d) ^ 2 := by rw [arcs, show 4 ^ (J * Q) = _ from mul_pow 2 2 _]; ring
    _ ≤ R * (2 * u) * (2 * D) ^ 2 := by gcongr
    _ = _ := by ring
  generalize 2 * u * D ^ 2 = n at *
  have count := count (4 * ((R + 1) * n)) (by rw [Nat.succ_mul R]; omega) _ (wires.trans_lt (by rw [Nat.succ_mul R]; omega))
  rw [Nat.cast_mul 4, Nat.cast_ofNat, mul_div_cancel_left₀ _ (by norm_num)] at count
  have := few.trans (Real.rpow_le_rpow_of_exponent_le one_le_two
    (count.trans (sub_le_iff_le_add.2 (Nat.lt_floor_add_one _).le)))
  rw [Real.rpow_natCast] at this
  exact (Nat.cast_le (α := ℝ)).1 (by rwa [Nat.cast_pow, Nat.cast_ofNat])

/-- For any number of rounds, a wide enough cipher has no more products than one of its lookup tables has entries. -/
theorem few_products {r J : ℕ} (rounds : 1 ≤ r) (factors : 1 ≤ J) : ∀ᶠ D in atTop, ∀ᶠ u in atTop,
    ∀ (C : Design D u) (o : Idx (State D C.K)), ∃ m ≤ 2 ^ (2 * (2 * u * D ^ 2) / 2 ^ J),
      IsSumOfProducts (fun key p => bit o (C.cipher r key p)) m (2 ^ J) (2 * (2 * u * D ^ 2) / 2 ^ J) := by
  have grows := (tendsto_rpow_atTop (y := 1 / 4) (by norm_num)).comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [cipher_is_a_short_sum_of_products J factors (1 / 4) (by norm_num) (by norm_num),
    grows.eventually_ge_atTop (r * 2 ^ J)] with D sum (rate : _ ≤ Real.log D ^ (1 / 4 : ℝ))
  filter_upwards [sum r rounds] with u sum C o
  obtain ⟨m, few, sum⟩ := sum C o
  refine ⟨m, few.trans (Nat.pow_le_pow_right two_pos ((Nat.le_div_iff_mul_le (Nat.two_pow_pos J)).2 ?_)), sum⟩
  generalize 2 * u * D ^ 2 = n
  have r_pos : (0 : ℝ) < r := by exact_mod_cast rounds
  have g_pos : 0 < Real.log D ^ (1 / 4 : ℝ) := lt_of_lt_of_le (by positivity) rate
  generalize Real.log D ^ (1 / 4 : ℝ) = g at *
  refine le_trans ((Nat.cast_le (α := ℝ)).1 ?_) (show n ≤ 2 * n by omega)
  push_cast
  refine (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (by positivity)).trans ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ g_pos]
  nlinarith [mul_le_mul_of_nonneg_left rate (Nat.cast_nonneg (α := ℝ) n)]

end ManyRounds
