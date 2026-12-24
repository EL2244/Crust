import CircuitMinimization.Identity.Wires
import Foundations.Math.ExpBounds
import Foundations.Math.Growth

/-! # The number of products

This is Step 3 of Lemma 7.3. With Q blocks the identity costs about 1/√Q bits for each wire, and there is room for about
log D blocks. -/

noncomputable section
namespace ManyRounds
open Pke Filter Real
open CircuitMinimization.Identity (logProducts)

private theorem eventually_logb_le (a b : ℝ) {δ : ℝ} (ha : 0 ≤ a) (pos : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, a * logb 2 n + b ≤ (n : ℝ) ^ δ := by
  have two : 0 < log 2 := log_pos one_lt_two
  filter_upwards [eventually_mul_rpow_le (2 * (a / (δ / 2) / log 2)) (show δ / 2 < δ by linarith),
    eventually_mul_rpow_le (2 * b) pos] with n main constant
  rw [rpow_zero] at constant
  have : a * logb 2 n ≤ a / (δ / 2) / log 2 * (n : ℝ) ^ (δ / 2) :=
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (log_le_rpow_div (Nat.cast_nonneg n) (half_pos pos)) two.le) ha).trans (le_of_eq (by ring))
  linarith

/-- The number of guessed bits that the identity spends on a wire. -/
def costOfWire (Q K w : ℝ) : ℝ := w * (logb 2 Q + 3) / Q + 2 * K * exp (-(w ^ 2 / (2 * Q)))

theorem wires_are_cheap {K c γ : ℝ} (hK : 0 ≤ K) (hc : 0 ≤ c) (small : γ < 1 / 2) :
    ∀ᶠ Q : ℕ in atTop, ∃ w : ℕ, 0 < w ∧ costOfWire Q K w * (c * (Q : ℝ) ^ γ) ≤ 1 := by
  have slack : 0 < (1 / 2 - γ) / 3 := by linarith
  filter_upwards [eventually_logb_le 1 3 zero_le_one slack, eventually_logb_le 0 ((2 + 2 * K) * c) le_rfl slack,
    eventually_ge_atTop 1] with Q logs constant one
  replace one : (1 : ℝ) ≤ Q := by exact_mod_cast one
  have pos : (0 : ℝ) < Q := by linarith
  -- Let y = √Q, let x be a small power of Q, and take w ≈ xy.
  have square : (Q : ℝ) ^ (1 / 2 : ℝ) * (Q : ℝ) ^ (1 / 2 : ℝ) = Q := by rw [← rpow_add pos, add_halves, rpow_one]
  have split : (Q : ℝ) ^ γ * ((Q : ℝ) ^ ((1 / 2 - γ) / 3)) ^ 3 = (Q : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← rpow_natCast, ← rpow_mul pos.le, ← rpow_add pos]; congr 1; push_cast; ring
  have y_one : 1 ≤ (Q : ℝ) ^ (1 / 2 : ℝ) := one_le_rpow one (by norm_num)
  have g_pos := rpow_pos_of_pos pos γ
  generalize (Q : ℝ) ^ ((1 / 2 - γ) / 3) = x, (Q : ℝ) ^ (1 / 2 : ℝ) = y, (Q : ℝ) ^ γ = g at *
  have logb_pos : 0 ≤ logb 2 Q := logb_nonneg one_lt_two one
  have log_le : log Q ≤ logb 2 Q := (le_div_iff₀ (log_pos one_lt_two)).2
    (mul_le_of_le_one_right (log_nonneg one) (by linarith [log_le_sub_one_of_pos (show (0 : ℝ) < 2 from two_pos)]))
  have x_three : 3 ≤ x := by linarith
  have xy : 1 ≤ x * y := by nlinarith
  refine ⟨⌈x * y⌉₊, (Nat.cast_pos (α := ℝ)).1 (by linarith [Nat.le_ceil (x * y)]), ?_⟩
  have above := Nat.le_ceil (x * y)
  have below := Nat.ceil_lt_add_one (show 0 ≤ x * y by linarith)
  generalize (⌈x * y⌉₊ : ℝ) = w at *
  have tail : exp (-(w ^ 2 / (2 * Q))) ≤ 1 / Q := by
    rw [one_div, ← exp_log (inv_pos.2 pos), log_inv, exp_le_exp, neg_le_neg_iff, le_div_iff₀ (by linarith)]
    calc _ = 2 * log Q * Q := by ring
      _ ≤ x ^ 2 * Q := mul_le_mul_of_nonneg_right (by nlinarith) pos.le
      _ = (x * y) ^ 2 := by rw [← square]; ring
      _ ≤ _ := pow_le_pow_left₀ (by linarith) above 2
  have cost : costOfWire Q K w ≤ (2 + 2 * K) * (x * y * x) / Q := calc
    _ ≤ 2 * (x * y) * x / Q + 2 * K * (x * y * x / Q) :=
      add_le_add (div_le_div_of_nonneg_right (mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)) pos.le)
        (mul_le_mul_of_nonneg_left (tail.trans (div_le_div_of_nonneg_right (by nlinarith) pos.le)) (by linarith))
    _ = _ := by ring
  refine (mul_le_mul_of_nonneg_right cost (mul_nonneg hc g_pos.le)).trans ?_
  rw [div_mul_eq_mul_div, div_le_one pos]
  calc _ = (2 + 2 * K) * c * (x * y * x * g) := by ring
    _ ≤ x * (x * y * x * g) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (mul_nonneg (by linarith) (by linarith)) g_pos.le)
    _ = g * x ^ 3 * y := by ring
    _ = Q := by rw [split, square]

/-- With many wires, nothing else matters. -/
theorem eventually_logProducts_le {Q K w η : ℝ} (hQ : 1 ≤ Q) (hK : 0 ≤ K) (hw : 0 ≤ w) (pos : 0 < η) :
    ∀ᶠ M : ℕ in atTop, ∀ E : ℕ, E < M → logProducts E Q K w ≤ (costOfWire Q K w + η) * M - 1 := by
  have Q_pos : 0 < Q := by linarith
  have logb_pos : 0 ≤ logb 2 Q := logb_nonneg one_lt_two hQ
  filter_upwards [eventually_logb_le (Q * K / η) ((2 * logb 2 Q + 4) / η) (by positivity) one_pos] with M rest E few
  rw [rpow_one, div_mul_eq_mul_div, ← add_div, div_le_iff₀ pos] at rest
  have few : (E + 1 : ℝ) ≤ M := by exact_mod_cast few
  have wires : costOfWire Q K w * E ≤ costOfWire Q K w * M :=
    mul_le_mul_of_nonneg_left (by linarith) (by have := exp_pos (-(w ^ 2 / (2 * Q))); unfold costOfWire; positivity)
  have logs : Q * K * logb 2 (E + 1) ≤ Q * K * logb 2 M :=
    mul_le_mul_of_nonneg_left (logb_le_logb_of_le one_lt_two (by positivity) few) (by positivity)
  rw [show logProducts E Q K w = costOfWire Q K w * E + Q * K * logb 2 (E + 1) + 2 * logb 2 Q + 3 by
    unfold logProducts costOfWire; ring]
  linarith

theorem exists_blocks {J : ℕ} (factors : 1 ≤ J) {γ : ℝ} (pos : 0 < γ) (small : γ < 1 / 2) : ∀ᶠ D : ℕ in atTop,
    ∃ Q w : ℕ, 0 < Q ∧ 0 < w ∧ 2 ^ (J * Q) ≤ D ∧
      ∀ᶠ M : ℕ in atTop, ∀ E : ℕ, E < M → logProducts E Q (2 ^ J) w ≤ M / 4 / log D ^ γ - 1 := by
  obtain ⟨Q₀, cheap⟩ := eventually_atTop.1
    (wires_are_cheap (K := 2 ^ J) (c := 8 * (2 * J)) (by positivity) (by positivity) small)
  filter_upwards [tendsto_log_two.eventually (eventually_ge_atTop ((Q₀ + 1) * J)), eventually_ge_atTop 2] with D wide two
  have many : Q₀ + 1 ≤ Nat.log 2 D / J := (Nat.le_div_iff_mul_le factors).2 wide
  have fits : 2 ^ (J * (Nat.log 2 D / J)) ≤ D :=
    (Nat.pow_le_pow_right two_pos (Nat.mul_div_le _ _)).trans (Nat.pow_log_le_self 2 (by omega))
  have full : D ≤ 2 ^ (2 * J * (Nat.log 2 D / J)) :=
    (Nat.lt_pow_succ_log_self one_lt_two D).le.trans (Nat.pow_le_pow_right two_pos (lt_two_mul_mul_div (by omega)))
  generalize Nat.log 2 D / J = Q at *
  obtain ⟨w, hops, cheap⟩ := cheap Q (by omega)
  have log_pos : 0 < log D := log_pos (by exact_mod_cast two)
  have rate : log D ^ γ ≤ 2 * J * (Q : ℝ) ^ γ := by
    have : log D ≤ (2 * J * Q : ℕ) := (log_le_iff_le_exp (by exact_mod_cast (by omega : 0 < D))).2
      (le_trans (by exact_mod_cast full) (two_pow_le_exp _))
    push_cast at this
    refine (rpow_le_rpow log_pos.le this pos.le).trans ?_
    rw [mul_rpow (by positivity) (Nat.cast_nonneg Q)]
    exact mul_le_mul_of_nonneg_right ((rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ 2 * J))
      (show γ ≤ 1 by linarith)).trans (rpow_one _).le) (rpow_nonneg (Nat.cast_nonneg Q) γ)
  have g_pos := rpow_pos_of_pos log_pos γ
  generalize log D ^ γ = g at *
  have cost : costOfWire Q (2 ^ J) w ≤ 1 / (8 * g) :=
    ((le_div_iff₀ (by linarith)).2 cheap).trans (one_div_le_one_div_of_le (by linarith) (by linarith))
  refine ⟨Q, w, by omega, hops, fits, (eventually_logProducts_le (Q := Q) (K := 2 ^ J) (w := w) (η := 1 / (8 * g))
    (by exact_mod_cast (by omega : 1 ≤ Q)) (by positivity) (by positivity) (by positivity)).mono fun M h E few => ?_⟩
  exact (h E few).trans (sub_le_sub_right ((mul_le_mul_of_nonneg_right (add_le_add cost le_rfl) (Nat.cast_nonneg M)).trans
    (le_of_eq (by field_simp; ring))) 1)

end ManyRounds
