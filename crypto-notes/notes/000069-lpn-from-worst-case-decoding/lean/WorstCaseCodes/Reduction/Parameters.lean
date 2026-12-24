import WorstCaseCodes.Reduction.GoodPairs

/-!
# Choosing the parameters (Section 3.1)

Take `ω ≈ w ^ (-γ)`, and round the rate of the errors down to the grid. Under the condition (3.1), these parameters are in
range, and every term in the probability of failure is `O(1 / X)`, where `X` is a number that can be made as large as we like
by raising the constant in (3.1).
-/

noncomputable section
namespace WorstCaseCodes
open Complexity Cryptography Real

/-- The logarithm `Λ` in the number of layers is the one in the condition (3.1), up to a constant factor. -/
theorem natLog_le_log {n m : ℕ} {ε : ℝ} (hn : 0 < n) (hm : 0 < m) (pos : 0 < ε) (le : ε ≤ 1) :
    (Nat.log 2 (4 * m * n * ⌈1 / ε⌉₊) + 1 : ℕ) ≤ 4 * log (4 * m * n / ε) := by
  have one : 1 ≤ 1 / ε := one_le_one_div pos le
  have size : (1 : ℝ) ≤ m * n := by exact_mod_cast Nat.mul_pos hm hn
  have ceiling : ⌈1 / ε⌉₊ ≤ 2 * (1 / ε) := Nat.ceil_le_two_mul (by linarith)
  have nonzero : 4 * m * n * ⌈1 / ε⌉₊ ≠ 0 := (Nat.mul_pos (by positivity) (Nat.ceil_pos.2 (by linarith))).ne'
  have four : 2 ^ 2 ≤ 4 * m * n / ε := by rw [div_eq_mul_one_div]; nlinarith
  have power : (2 : ℝ) ^ Nat.log 2 (4 * m * n * ⌈1 / ε⌉₊) ≤ 2 * (4 * m * n / ε) :=
    calc _ ≤ (4 * m * n * ⌈1 / ε⌉₊ : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 nonzero
      _ ≤ 4 * m * n * (2 * (1 / ε)) := mul_le_mul_of_nonneg_left ceiling (by positivity)
      _ = _ := by ring
  have upper := log_le_log (by positivity) power
  have lower := log_le_log (by positivity) four
  rw [log_mul two_ne_zero (by linarith)] at upper
  rw [log_pow] at upper lower
  push_cast at lower ⊢
  nlinarith [log_two_gt_d9, (Nat.log 2 (4 * m * n * ⌈1 / ε⌉₊)).cast_nonneg (α := ℝ)]

/-- The constant in the bound `O(1 / X)` on the probability of failure. -/
def failureConstant (h : ℕ) : ℝ := 2 * (2 * B h + 3) + (2 * B h + 1) * (4 * (2 ^ h) ^ 2) + 2 ^ h * (B h + 1) + 4

/-- The estimates of Section 3.1, free of real exponents: `g` stands for `w ^ (γ / 6)`, so that `1 / ω ≈ g ^ 6` and the
minimum distance is `n / g ^ 2`. -/
theorem Params.inRange_of_large {h : ℕ} (P : Params h) {X w g τ : ℝ} (h_pos : 0 < h) (m_pos : 0 < P.m) (T_pos : 0 < P.T)
    (X_large : 196 * 2 ^ K h ≤ X) (X_large' : (2 ^ h) ^ 2 ≤ X) (X_le_w : X ≤ w) (X_le_g : X ≤ g) (X_le_b : X ≤ P.b)
    (w_above : P.w ≤ w) (w_below : w ≤ 2 * P.w) (b_above : P.b ^ h ≤ 2 ^ h * g ^ 3) (b_below : g ^ 3 ≤ P.b ^ h)
    (levels : w ^ 2 ≤ (g ^ 6) ^ h) (half : τ ≤ 1 / 2) (condition : X * (w ^ 2 * g ^ 6) * P.Λ ≤ τ * P.n) :
    P.InRange ∧ 2 * (2 * P.w) < P.n / g ^ 2 ∧ 0 < τ ∧
      P.badProb τ (P.n / g ^ 2) + 4 / P.n + 2 / P.w ≤ failureConstant h / X := by
  have X_ge : 196 ≤ X := le_trans (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ one_le_two)) X_large
  have X_pos : 0 < X := by linarith
  have g_one : 1 ≤ g := by linarith
  have g_pos : 0 < g := by linarith
  have w_pos : 0 < w := by linarith
  have Pw_pos : 0 < P.w := by linarith
  have b_pos : (0 : ℝ) < P.b := by linarith
  have long : X * (w ^ 2 * g ^ 6) ≤ P.n / 2 := by
    linarith [le_mul_of_one_le_right (by positivity : 0 ≤ X * (w ^ 2 * g ^ 6))
        (Nat.one_le_cast.2 (Nat.succ_pos _) : (1 : ℝ) ≤ P.Λ),
      mul_le_mul_of_nonneg_right half P.n.cast_nonneg]
  have n_pos : (0 : ℝ) < P.n := by linarith [(by positivity : 0 < X * (w ^ 2 * g ^ 6))]
  have Λ_pos : (0 : ℝ) < P.Λ := Nat.cast_pos.2 (Nat.succ_pos _)
  have τ_pos : 0 < τ := (mul_pos_iff_of_pos_right n_pos).1 (lt_of_lt_of_le (by positivity) condition)
  have N_eq : (P.N : ℝ) = (P.b ^ h) ^ 2 := by rw [Params.N, Nat.cast_pow, pow_mul']
  have N_pos : (0 : ℝ) < P.N := by rw [N_eq]; positivity
  have η_eq : P.η = P.w / P.n := by rw [Params.w, mul_div_cancel_right₀ _ n_pos.ne']
  have mixing : P.N * P.w ^ 2 ≤ (2 ^ h) ^ 2 * (w ^ 2 * g ^ 6) :=
    calc _ ≤ (2 ^ h * g ^ 3) ^ 2 * w ^ 2 := by rw [N_eq]; gcongr
      _ = _ := by ring
  have wide : w * g ^ 2 ≤ w ^ 2 * g ^ 6 :=
    mul_le_mul (le_self_pow₀ (by linarith) two_ne_zero) (pow_le_pow_right₀ g_one (by norm_num))
      (by positivity) (by positivity)
  have one : 1 ≤ w * g ^ 2 := one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ g_one)
  refine ⟨⟨h_pos, m_pos, T_pos, by exact_mod_cast X_large.trans X_le_b, by linarith, ?sparse, ?few⟩, ?far, τ_pos, ?failure⟩
  case sparse =>
    rw [η_eq, Params.ω, ← mul_div_assoc, div_le_div_iff₀ n_pos N_pos]
    linarith [mul_le_mul_of_nonneg_right X_large' (by positivity : 0 ≤ w ^ 2 * g ^ 6)]
  case few =>
    rw [Params.ω, one_div_pow, mul_one_div, div_le_one (by positivity), N_eq]
    calc P.w ^ 2 ≤ w ^ 2 := by gcongr
      _ ≤ ((g ^ 3) ^ 2) ^ h := by rwa [← pow_mul g]
      _ ≤ _ := by gcongr
  case far =>
    rw [lt_div_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_right X_ge (by positivity : 0 ≤ w ^ 2 * g ^ 6),
      mul_le_mul_of_nonneg_right w_above (sq_nonneg g)]
  have heavy : (2 * B h + 1) / P.w + 2 / P.w ≤ 2 * (2 * B h + 3) / X :=
    calc _ ≤ (2 * B h + 1) / (X / 2) + 2 / (X / 2) := by gcongr <;> linarith
      _ = _ := by field_simp; ring
  have noisy : (2 * B h + 1) * (P.J * P.w * P.η) / τ ≤ (2 * B h + 1) * (4 * (2 ^ h) ^ 2) / X :=
    calc _ = (2 * B h + 1) * (4 * P.Λ) * (P.N * P.w ^ 2) / (τ * P.n) := by rw [η_eq, Params.J]; push_cast; field_simp
      _ ≤ (2 * B h + 1) * (4 * P.Λ) * ((2 ^ h) ^ 2 * (w ^ 2 * g ^ 6)) / (X * (w ^ 2 * g ^ 6) * P.Λ) :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left mixing (by positivity)) (by positivity) condition
      _ = _ := by field_simp
  have skipping : (2 * P.b) ^ h * (B h + 1) * P.ω * P.n / (P.n / g ^ 2) ≤ 2 ^ h * (B h + 1) / X :=
    calc _ = 2 ^ h * (B h + 1) * g ^ 2 / P.b ^ h := by rw [Params.ω, N_eq, mul_pow]; field_simp
      _ ≤ 2 ^ h * (B h + 1) * g ^ 2 / g ^ 3 := by gcongr
      _ = 2 ^ h * (B h + 1) / g := by field_simp
      _ ≤ _ := by gcongr
  have sampling : (4 / P.n : ℝ) ≤ 4 / X := by gcongr; linarith [le_mul_of_one_le_right X_pos.le (one.trans wide)]
  rw [failureConstant, Params.badProb, add_div _ _ X, add_div _ _ X, add_div _ _ X]
  linarith

end WorstCaseCodes
