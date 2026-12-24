import RandomWiring.Obstruction.LargeBlocks

/-! # The heights of the gadgets in terms of `log n` -/

namespace RandomWiring
open Filter

variable (F : Type) [Words F] {a : ℕ} (three_le : 3 ≤ a)
include three_le

theorem eventually_log : ∀ᶠ h in atTop, let k : ℝ := Nat.log 2 (blockLength F a h)
    0 < diffusion a h ∧ k ≤ (a + 1) * diffusion a h ∧ diffusion a h ≤ 2 * k ∧ 1 ≤ k ∧
      Real.logb 2 (blockLength F a h) ≤ 2 * k := by
  filter_upwards [eventually_diffusion F three_le, (tendsto_diffusion three_le).eventually_ge_atTop 2] with h ⟨_, _⟩ _
  have := Real.natLog_two_le_logb (blockLength F a h)
  have := Real.logb_lt_natLog_two_add_one (blockLength F a h)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- A small multiple of `log n` is below a given multiple of `D`. -/
theorem eventually_linear_fits (K : ℝ) {s : ℝ} (s_pos : 0 < s) : ∀ᶠ c : ℕ in atTop, ∀ᶠ h in atTop, ∀ e : ℕ,
    c * e ≤ Nat.log 2 (blockLength F a h) → K * e ≤ s * diffusion a h := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop ((a + 1) * K / s)] with c large
  filter_upwards [eventually_log F three_le] with h ⟨_, log_le, _⟩ e fits
  have fits : (c * e : ℝ) ≤ (a + 1) * diffusion a h := le_trans (by exact_mod_cast fits) log_le
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < a + 1)
  nlinarith [mul_le_mul_of_nonneg_right ((div_le_iff₀ s_pos).1 large) (Nat.cast_nonneg e)]

omit three_le in
theorem rpow_two_thirds_cube {D : ℝ} (nonneg : 0 ≤ D) : (D ^ (2 / 3 : ℝ)) ^ 3 = D ^ 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul nonneg, ← Real.rpow_natCast]
  norm_num

/-- A small multiple of `(log n) ^ (2/3)` is below a given multiple of `D ^ (2/3)`. -/
theorem eventually_short_fits (K : ℕ) : ∀ᶠ c : ℕ in atTop, ∀ᶠ h in atTop, ∀ e : ℕ,
    c * e ^ 3 ≤ Nat.log 2 (blockLength F a h) ^ 2 → K * e ≤ diffusion a h ^ (2 / 3 : ℝ) := by
  filter_upwards [eventually_ge_atTop ((a + 1) ^ 2 * K ^ 3)] with c large
  filter_upwards [eventually_log F three_le] with h ⟨D_pos, log_le, _⟩ e fits
  refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (Real.rpow_nonneg D_pos.le _) ?_
  rw [rpow_two_thirds_cube D_pos.le]
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < (a + 1) ^ 2)
  calc ((a : ℝ) + 1) ^ 2 * (K * e) ^ 3 ≤ (Nat.log 2 (blockLength F a h) : ℝ) ^ 2 := by
        rw [mul_pow, ← mul_assoc]
        exact_mod_cast (Nat.mul_le_mul_right _ large).trans fits
    _ ≤ _ := by rw [← mul_pow]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) log_le 2

/-- A large multiple of `(log n) ^ (2/3)` is above a given multiple of `D ^ (2/3)`. -/
theorem eventually_short_below (K : ℕ) : ∀ᶠ c : ℕ in atTop, ∀ᶠ h in atTop, ∀ x H : ℕ,
    c * Nat.log 2 (blockLength F a h) ^ 2 ≤ x ^ 3 → H ≤ diffusion a h ^ (2 / 3 : ℝ) → K * H ≤ x := by
  filter_upwards [eventually_ge_atTop (K ^ 3 * 4)] with c large
  filter_upwards [eventually_log F three_le] with h ⟨D_pos, _, D_le, _⟩ x H above short
  have cube : H ^ 3 ≤ (2 * Nat.log 2 (blockLength F a h)) ^ 2 := by
    exact_mod_cast ((pow_le_pow_left₀ (Nat.cast_nonneg H) short 3).trans_eq (rpow_two_thirds_cube D_pos.le)).trans
      (pow_le_pow_left₀ D_pos.le D_le 2)
  refine (Nat.pow_le_pow_iff_left (n := 3) (by norm_num)).1 (le_trans ?_ ((Nat.mul_le_mul_right _ large).trans above))
  rw [mul_pow]
  exact (Nat.mul_le_mul_left _ cube).trans_eq (by ring)

/-- The ciphertexts have logarithmic depth. -/
theorem eventually_cipherDepth (C : ℕ) : ∀ᶠ c : ℕ in atTop, ∀ᶠ h in atTop, ∀ r : ℕ,
    r ≤ C * Real.logb 2 (blockLength F a h) → cipherDepth F a r ≤ c * Nat.log 2 (blockLength F a h) := by
  filter_upwards [eventually_ge_atTop (4 + 2 * (a * width F) * (C * 2))] with c large
  filter_upwards [eventually_log F three_le] with h ⟨_, _, _, one_le, log_le⟩ r rounds
  have one_le : 1 ≤ Nat.log 2 (blockLength F a h) := by exact_mod_cast one_le
  have rounds : r ≤ C * (2 * Nat.log 2 (blockLength F a h)) := by
    exact_mod_cast rounds.trans (mul_le_mul_of_nonneg_left log_le (Nat.cast_nonneg C))
  refine le_trans ?_ (Nat.mul_le_mul_right _ large)
  unfold cipherDepth
  nlinarith [Nat.mul_le_mul_left (2 * (a * width F)) rounds]

/-- The circuits for the upper gadget have polynomial size. -/
theorem eventually_upper_size (C : ℕ) : ∀ᶠ c : ℕ in atTop, ∀ᶠ h in atTop,
    3 * blockLength F a h ^ C ≤ blockLength F a h ^ c := by
  filter_upwards [eventually_ge_atTop (1 + C)] with c large
  filter_upwards [(tendsto_blockLength F three_le).eventually_ge_atTop 3] with h three
  exact ((AtMostPow.of_le_base (by omega) three).mul ⟨by omega, le_rfl⟩).le large

end RandomWiring
