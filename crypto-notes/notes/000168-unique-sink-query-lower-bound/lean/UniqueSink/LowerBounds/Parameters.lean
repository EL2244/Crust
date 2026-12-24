import Shared.LinearAlgebra.Limits

/-!
# Choosing the parameters

Section 6.2 of the paper. To withstand 2^(n^γ) queries, `h` must be of the order of n^γ. The remaining factor of about n^(1 − γ)
is shared equally between the number `P` of phases and the growth `16 ^ L` of the blocks. This gives about
(1 − γ)(log n)/8 levels, and `P ^ L = 2 ^ (4 L²)` steps.
-/

noncomputable section
namespace UniqueSink
open Filter Real Topology

/-- Parameters that fit in dimension `n`: `P` phases on each of `L` levels, and `h` witnesses per block. -/
structure Parameters (n : ℕ) where
  (P h L : ℕ)
  P_pos : 0 < P
  h_pos : 0 < h
  fits : 4 * P * h * 16 ^ L ≤ n

/-- The number of steps for which the cubes hold. -/
def Parameters.steps {n : ℕ} (c : Parameters n) : ℕ := c.P ^ c.L

/-- The paper's ε. -/
def Parameters.error {n : ℕ} (c : Parameters n) : ℝ := (c.L + 1) * n * exp (-c.h / 4)

/-- If both the dimension and the number of queries are at most `2 ^ g`, then `36 g` witnesses per block are enough. -/
theorem Parameters.error_le {n Q : ℕ} (c : Parameters n) {g : ℝ} (dimension : n ≤ (2 : ℝ) ^ g) (queries : Q ≤ (2 : ℝ) ^ g)
    (witnesses : 36 * g ≤ c.h) : (2 * Q + 1) ^ 2 * c.error ≤ 1 / n := by
  have room : 4 * 16 ^ c.L ≤ n :=
    le_trans (Nat.mul_le_mul_right _ (by linarith [Nat.mul_pos c.P_pos c.h_pos])) c.fits
  have levels : c.L < 16 ^ c.L := Nat.lt_pow_self (by norm_num)
  have hn : (4 : ℝ) ≤ n := by exact_mod_cast (by omega : 4 ≤ n)
  have hL : (c.L + 1 : ℝ) ≤ n := by exact_mod_cast (by omega : c.L + 1 ≤ n)
  have hg : 0 ≤ g := (rpow_le_rpow_left_iff one_lt_two).1 (by rw [rpow_zero]; linarith)
  have two : (2 : ℝ) ^ g ≤ exp g := exp_one_rpow g ▸ rpow_le_rpow zero_le_two (by linarith [add_one_le_exp 1]) hg
  have hQ : 2 * Q + 1 ≤ exp g ^ 2 := by
    have := mul_le_mul_of_nonneg_right (hn.trans (dimension.trans two)) (exp_pos g).le
    linarith
  rw [le_div_iff₀ (by linarith), error]
  calc _ ≤ (exp g ^ 2) ^ 2 * (exp g * exp g * exp (-(7 * g))) * exp g := by gcongr <;> linarith
    _ = 1 := by simp only [sq, ← exp_add]; exact (congrArg exp (by ring)).trans exp_zero

/-- The parameters for up to 2^(n^γ) queries. -/
theorem eventually_parameters {γ η : ℝ} (γ_pos : 0 < γ) (γ_lt : γ < 1) (η_pos : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∃ c : Parameters n, c.L ≤ logb 2 n / 8 ∧
      2 * (n : ℝ) ^ (((1 - γ) ^ 2 / 16 - η) * logb 2 n) ≤ c.steps ∧ c.steps ≤ (2 : ℝ) ^ (n : ℝ) ^ γ ∧
      ∀ Q : ℕ, Q ≤ (2 : ℝ) ^ (n : ℝ) ^ γ → (2 * Q + 1) ^ 2 * c.error ≤ 1 / n := by
  -- A factor n^κ of the dimension is set aside to absorb the constants.
  obtain ⟨κ, κ_pos, κ_le, κ_fits⟩ : ∃ κ, 0 < κ ∧ κ ≤ η ∧ κ ≤ 1 - γ :=
    ⟨min η (1 - γ), lt_min η_pos (by linarith), min_le_left .., min_le_right ..⟩
  have large : ∀ᶠ y : ℝ in atTop, 1 ≤ y ∧ 148 ≤ y ^ κ ∧ 1 ≤ logb 2 y ∧ 4 / η ≤ logb 2 y ∧ logb 2 y ^ 2 ≤ y ^ γ := by
    have log2 : 0 < log 2 ^ 2 := pow_pos (log_pos one_lt_two) 2
    filter_upwards [eventually_ge_atTop 1, (tendsto_rpow_atTop κ_pos).eventually_ge_atTop 148,
      (tendsto_logb_atTop one_lt_two).eventually_ge_atTop 1, (tendsto_logb_atTop one_lt_two).eventually_ge_atTop (4 / η),
      (isLittleO_log_pow_rpow_atTop 2 γ_pos).bound log2] with y h₁ h₂ h₃ h₄ h₅
    rw [norm_of_nonneg (sq_nonneg _), norm_of_nonneg (rpow_nonneg (by linarith) γ)] at h₅
    exact ⟨h₁, h₂, h₃, h₄, by rwa [logb, div_pow, div_le_iff₀' log2]⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually large] with n ⟨hn, constants, x_pos, x_large, x_small⟩
  have n_pos : (0 : ℝ) < n := by linarith
  have power (a : ℝ) : (n : ℝ) ^ a = 2 ^ (logb 2 n * a) := by
    rw [rpow_mul zero_le_two, rpow_logb two_pos one_lt_two.ne' n_pos]
  have mono {a b : ℝ} (le : a ≤ b) : (2 : ℝ) ^ a ≤ 2 ^ b := rpow_le_rpow_of_exponent_le one_le_two le
  generalize logb 2 n = x at *
  have g_pos : 1 ≤ (n : ℝ) ^ γ := one_le_rpow hn γ_pos.le
  obtain ⟨y, hy⟩ : ∃ y, y = x * (1 - γ - κ) / 8 := ⟨_, rfl⟩
  have y_pos : 0 ≤ y := hy ▸ div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
  have y_le : y ≤ x / 8 := by linarith [mul_nonneg (by linarith : 0 ≤ x) (by linarith : 0 ≤ γ + κ)]
  obtain ⟨L, L_le, L_gt⟩ : ∃ L : ℕ, L ≤ y ∧ y < L + 1 := ⟨⌊y⌋₊, Nat.floor_le y_pos, Nat.lt_floor_add_one y⟩
  obtain ⟨h, h_ge, h_lt⟩ : ∃ h : ℕ, 36 * (n : ℝ) ^ γ ≤ h ∧ h < 36 * (n : ℝ) ^ γ + 1 :=
    ⟨⌈36 * (n : ℝ) ^ γ⌉₊, Nat.le_ceil _, Nat.ceil_lt_add_one (by linarith)⟩
  have L_pos := L.cast_nonneg (α := ℝ)
  have sixteen (m : ℕ) : (16 : ℝ) ^ m = 2 ^ (4 * m : ℝ) := by
    rw [show (4 * m : ℝ) = (4 * m : ℕ) by simp, rpow_natCast, pow_mul]; norm_num
  have fits : (4 * 16 ^ L * h * 16 ^ L : ℝ) ≤ n := calc
    _ = 4 * h * (16 : ℝ) ^ (L + L) := by ring
    _ ≤ (n : ℝ) ^ κ * (n : ℝ) ^ γ * (n : ℝ) ^ (1 - γ - κ) :=
      mul_le_mul (by linarith [mul_le_mul_of_nonneg_right constants (zero_le_one.trans g_pos)])
        (by rw [sixteen, power]; exact mono (by push_cast; linarith)) (by positivity) (by positivity)
    _ = n := by rw [← rpow_add n_pos, ← rpow_add n_pos, show κ + γ + (1 - γ - κ) = 1 by ring, rpow_one]
  let c : Parameters n := ⟨16 ^ L, h, L, by positivity, Nat.cast_pos (α := ℝ).1 (by linarith), by exact_mod_cast fits⟩
  have steps : (c.steps : ℝ) = 2 ^ (4 * (L * L) : ℝ) := by
    rw [← Nat.cast_mul, ← sixteen, pow_mul]
    simp [Parameters.steps, c]
  refine ⟨c, L_le.trans y_le, ?_, ?_, fun Q queries => c.error_le ?_ queries h_ge⟩
  · have rounding : y ^ 2 - 2 * y ≤ L * L := by
      linarith [mul_le_mul_of_nonneg_right (by linarith : y - L ≤ 1) (by linarith : 0 ≤ y + L)]
    have setAside : ((1 - γ) ^ 2 - 2 * η) * x ^ 2 ≤ 64 * y ^ 2 := by
      rw [show 64 * y ^ 2 = (1 - γ - κ) ^ 2 * x ^ 2 by rw [hy]; ring]
      exact mul_le_mul_of_nonneg_right (by linarith [sq_nonneg κ, mul_pos γ_pos κ_pos]) (sq_nonneg x)
    have slack := mul_le_mul_of_nonneg_right ((div_le_iff₀ η_pos).1 x_large) (by linarith : 0 ≤ x)
    rw [steps, power, mul_comm, ← rpow_add_one two_ne_zero]
    exact mono (by linarith)
  · rw [steps]
    exact mono (by linarith [mul_self_le_mul_self L_pos (L_le.trans y_le), sq_nonneg x])
  · refine ((rpow_one _).symm.trans (power 1)).trans_le (mono ?_)
    linarith [mul_le_mul_of_nonneg_left x_pos (by linarith : 0 ≤ x)]

/-- The parameters for one query at a time: let γ go to zero. -/
theorem eventually_parameters_sequential {η : ℝ} (η_pos : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∃ c : Parameters n, c.L ≤ logb 2 n / 8 ∧
      2 * (n : ℝ) ^ ((1 / 16 - η) * logb 2 n) ≤ c.steps ∧ (2 * c.steps + 1) ^ 2 * c.error ≤ 1 / n := by
  obtain ⟨γ, γ_pos, γ_le, γ_half⟩ : ∃ γ, 0 < γ ∧ γ ≤ η ∧ γ ≤ 1 / 2 :=
    ⟨min η (1 / 2), lt_min η_pos (by norm_num), min_le_left .., min_le_right ..⟩
  filter_upwards [eventually_parameters (η := (1 - γ) ^ 2 / 16 - (1 / 16 - η)) γ_pos (by linarith) (by linarith [sq_nonneg γ])]
    with n ⟨c, levels, long, short, small⟩
  exact ⟨c, levels, by rwa [sub_sub_cancel] at long, small _ short⟩

/-- What holds in the end for every fixed η > 0 also holds for some η = o(1). -/
theorem exists_littleO {Claim : ℕ → ℝ → Prop} (each : ∀ η > 0, ∀ᶠ n in atTop, Claim n η) :
    ∃ o : ℕ → ℝ, Tendsto o atTop (𝓝 0) ∧ ∀ᶠ n in atTop, Claim n (o n) := by
  obtain ⟨k, -, grows, claim⟩ := exists_tendsto_atTop_forall_lt fun j : ℕ => each (1 / (j + 1 : ℕ)) (by positivity)
  refine ⟨fun n => 1 / k n, (tendsto_const_div_atTop_nhds_zero_nat 1).comp grows, ?_⟩
  filter_upwards [grows.eventually_ge_atTop 1] with n pos
  simpa only [Nat.sub_add_cancel pos] using claim n (k n - 1) (by omega)

end UniqueSink
