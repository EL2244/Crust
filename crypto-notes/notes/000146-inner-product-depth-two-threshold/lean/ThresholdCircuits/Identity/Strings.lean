import ThresholdCircuits.Identity.Partitions.Growth
import Shared.LinearAlgebra.GrowthTactic
import Shared.LinearAlgebra.Logb

/-!
# Bits and sizes of partitions

A partition of size `m` holds about `κ √m` bits. The errors are `O(log N)` when the sizes are `O(N²)`.
-/

noncomputable section

namespace ThresholdCircuits.Identity

open Real

/-- The constant in `log₂ p(m) = κ √m + O(log m)`. -/
def κ : ℝ := 2 * ζ / log 2

theorem two_le_κ : 2 ≤ κ :=
  (le_div_iff₀ (log_pos one_lt_two)).2 (by linarith [log_le_sub_one_of_pos two_pos, one_le_ζ])

theorem logb_p_le (m : ℕ) : logb 2 (p m) ≤ κ * √m := by
  rw [logb, κ, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right ((log_le_iff_le_exp (Nat.cast_pos.2 (p_pos m))).2 (p_le m)) (log_pos one_lt_two).le

theorem le_logb_p (m : ℕ) : κ * √m ≤ logb 2 (p m) + 1036 * logb 2 (m + 1) + 8288 := by
  have l0 := log_pos one_lt_two
  have half : 1 / 2 ≤ log 2 := le_trans (by norm_num) (one_sub_inv_le_log_of_pos two_pos)
  have := (le_log_iff_exp_le (Nat.cast_pos.2 (p_pos m))).2 (le_p m)
  rw [κ, div_mul_eq_mul_div, div_le_iff₀ l0, add_mul, add_mul, mul_assoc 1036, logb, logb, div_mul_cancel₀ _ l0.ne',
    div_mul_cancel₀ _ l0.ne']
  linarith

variable {N : ℕ}

theorem one_le_logb (hN : 1 ≤ N) : 1 ≤ logb 2 (2 * N) := by
  have : (1 : ℝ) ≤ N := Nat.one_le_cast.2 hN
  exact (logb_self_eq_one one_lt_two).ge.trans (logb_le_logb_of_le one_lt_two two_pos (by linarith))

theorem logb_size_le (hN : 1 ≤ N) {j C : ℕ} (h : j ≤ C * N ^ 2) : logb 2 (j + 1) ≤ (C + 2) * logb 2 (2 * N) := by
  have : j + 1 ≤ (2 * N) ^ (C + 2) :=
    calc j + 1 ≤ (C + 1) * N ^ 2 := by linarith [Nat.one_le_pow 2 N hN]
      _ ≤ (2 * N) ^ C * (2 * N) ^ 2 := Nat.mul_le_mul
          (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by omega) C)) (Nat.pow_le_pow_left (by omega) 2)
      _ = _ := (pow_add ..).symm
  refine (logb_le_logb_of_le (y := (2 * N) ^ (C + 2)) one_lt_two (by positivity) (by exact_mod_cast this)).trans_eq ?_
  rw [logb_pow]; push_cast; rfl

/-- The strings of `n ≤ N` bits fit into the partitions of some size `m = O(N²)` with `κ √m ≤ n + O(log N)`. -/
theorem exists_size : ∃ C : ℕ, ∀ N n : ℕ, 1 ≤ N → n ≤ N →
    ∃ m, 2 ^ n ≤ p m ∧ m ≤ C * N ^ 2 ∧ κ * √m ≤ n + C * logb 2 (2 * N) := by
  obtain ⟨s₀, large⟩ : ∃ s₀ : ℕ, ∀ s ≥ s₀, 1036 * logb 2 ((s : ℝ) ^ 2 + 1) + 8288 ≤ s := by growth
  obtain ⟨B, hB⟩ : ∃ B, B = (s₀ + 1) ^ 2 := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ := exists_nat_ge (1036 * (B + 2) + 8288 + κ)
  have κ2 := two_le_κ
  have B0 : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  refine ⟨C, fun N n hN hn => ?_⟩
  have too_small {m} (h : ¬ 2 ^ n ≤ p m) : κ * √m ≤ n + 1036 * logb 2 (m + 1) + 8288 := by
    have : logb 2 (p m) ≤ n :=
      (logb_le_iff_le_pow one_lt_two (Nat.cast_pos.2 (p_pos m))).2 (by exact_mod_cast (not_le.1 h).le)
    linarith [le_logb_p m]
  have crude : 2 ^ n ≤ p (B * N ^ 2) := by
    have hs : s₀ + N ≤ (s₀ + 1) * N := by linarith [Nat.le_mul_of_pos_right s₀ hN]
    rw [hB, ← mul_pow]
    generalize (s₀ + 1) * N = s at hs
    have lower := le_logb_p (s ^ 2)
    rw [Nat.cast_pow, sqrt_sq (Nat.cast_nonneg s)] at lower
    have : logb 2 (2 ^ n) ≤ logb 2 (p (s ^ 2)) := by
      rw [logb_two_two_pow]
      linarith [large s (by omega), mul_le_mul_of_nonneg_right κ2 (Nat.cast_nonneg s),
        (Nat.cast_le.2 (by omega) : (n : ℝ) ≤ s)]
    exact_mod_cast (logb_le_logb one_lt_two (by positivity) (Nat.cast_pos.2 (p_pos _))).1 this
  -- Take the least size that is large enough.
  obtain ⟨m, enough, small, least⟩ : ∃ m, 2 ^ n ≤ p m ∧ m ≤ B * N ^ 2 ∧ ∀ k < m, ¬ 2 ^ n ≤ p k :=
    have h : ∃ m, 2 ^ n ≤ p m := ⟨_, crude⟩
    ⟨Nat.find h, Nat.find_spec h, Nat.find_min' h crude, fun _ => Nat.find_min h⟩
  refine ⟨m, enough, small.trans (Nat.mul_le_mul_right _ (Nat.cast_le.1 (by linarith : (B : ℝ) ≤ C))), ?_⟩
  have L1 := one_le_logb hN
  cases m with
  | zero => rw [Nat.cast_zero, sqrt_zero, mul_zero]; positivity
  | succ m =>
    have step : √(m + 1 : ℕ) ≤ √m + 1 :=
      (sqrt_le_left (by positivity)).2 (by push_cast; linarith [sq_sqrt (Nat.cast_nonneg m), sqrt_nonneg m])
    linarith [too_small (least m m.lt_succ_self), logb_size_le hN (m.le_succ.trans small),
      mul_le_mul_of_nonneg_left step (show 0 ≤ κ by linarith), mul_le_mul_of_nonneg_left L1 (show 0 ≤ κ by linarith),
      mul_le_mul_of_nonneg_right hC (zero_le_one.trans L1)]

/-- For `j = O(N²)`, a rank of `(j + 1)² p(j)` takes `κ √j + O(log N)` bits. -/
theorem exists_exponent (B : ℕ) : ∃ C : ℕ, ∀ N j : ℕ, 1 ≤ N → j ≤ B * N ^ 2 →
    ∃ r : ℕ, (j + 1) ^ 2 * p j ≤ 2 ^ r ∧ r ≤ κ * √j + C * logb 2 (2 * N) := by
  refine ⟨2 * B + 5, fun N j hN hj => ?_⟩
  have p1 : (1 : ℝ) ≤ p j := Nat.one_le_cast.2 (p_pos j)
  have j1 : (1 : ℝ) ≤ j + 1 := le_add_of_nonneg_left (Nat.cast_nonneg j)
  have split : logb 2 ((j + 1) ^ 2 * p j) = 2 * logb 2 (j + 1) + logb 2 (p j) := by
    rw [logb_mul (by positivity) (by positivity), logb_pow]; push_cast; rfl
  refine ⟨⌈logb 2 ((j + 1) ^ 2 * p j)⌉₊, ?_, (Nat.ceil_lt_add_one ?_).le.trans ?_⟩
  · refine (Nat.cast_le (α := ℝ)).1 ?_
    push_cast
    exact (logb_le_iff_le_pow one_lt_two (by positivity)).1 (Nat.le_ceil _)
  · linarith [logb_nonneg one_lt_two p1, logb_nonneg one_lt_two j1]
  · push_cast
    linarith [logb_p_le j, logb_size_le hN hj, one_le_logb hN]

/-- Adding at most `δ` to both coordinates adds at most `2δ` to the length of a vector. -/
theorem sqrt_sq_add_sq_le {x y a b δ : ℝ} (x0 : 0 ≤ x) (y0 : 0 ≤ y) (δ0 : 0 ≤ δ) (hx : x ≤ a + δ) (hy : y ≤ b + δ) :
    √(x ^ 2 + y ^ 2) ≤ √(a ^ 2 + b ^ 2) + 2 * δ := by
  have ha : a ≤ √(a ^ 2 + b ^ 2) := le_sqrt_of_sq_le (by linarith [sq_nonneg b])
  have hb : b ≤ √(a ^ 2 + b ^ 2) := le_sqrt_of_sq_le (by linarith [sq_nonneg a])
  rw [sqrt_le_left (by positivity)]
  linarith [pow_le_pow_left₀ x0 hx 2, pow_le_pow_left₀ y0 hy 2, mul_le_mul_of_nonneg_left (add_le_add ha hb) δ0,
    sq_sqrt (show 0 ≤ a ^ 2 + b ^ 2 by positivity), sq_nonneg δ]

/-- Sizes add, so the squares of the numbers of bits add. -/
theorem squares_add {r r' n₁ n₂ i j m₁ m₂ : ℕ} {δ δ' : ℝ} (δ0 : 0 ≤ δ) (δ0' : 0 ≤ δ') (e : i + j = 2 * (m₁ + m₂))
    (h₁ : κ * √m₁ ≤ n₁ + δ) (h₂ : κ * √m₂ ≤ n₂ + δ) (hr : r ≤ κ * √i + δ') (hr' : r' ≤ κ * √j + δ') :
    √(r ^ 2 + r' ^ 2) ≤ √(2 * (n₁ ^ 2 + n₂ ^ 2)) + 4 * δ + 2 * δ' := by
  have nonneg (k : ℕ) : 0 ≤ κ * √k := mul_nonneg (by linarith [two_le_κ]) (sqrt_nonneg _)
  have e : (i : ℝ) + j = 2 * (m₁ + m₂) := by exact_mod_cast e
  have ranks := sqrt_sq_add_sq_le (Nat.cast_nonneg r) (Nat.cast_nonneg r') δ0' hr hr'
  have wires := mul_le_mul_of_nonneg_left (sqrt_sq_add_sq_le (nonneg m₁) (nonneg m₂) δ0 h₁ h₂) (sqrt_nonneg 2)
  rw [show (κ * √i) ^ 2 + (κ * √j) ^ 2 = 2 * ((κ * √m₁) ^ 2 + (κ * √m₂) ^ 2) by
    simp only [mul_pow, sq_sqrt (Nat.cast_nonneg _)]; linear_combination κ ^ 2 * e] at ranks
  rw [sqrt_mul two_pos.le] at ranks ⊢
  linarith [mul_le_mul_of_nonneg_right ((sqrt_le_left (x := 2) two_pos.le).2 (by norm_num)) δ0]

end ThresholdCircuits.Identity
