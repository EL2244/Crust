import Mathlib

/-! # Comparing exponentials -/

noncomputable section
namespace OptimalRounds
open Filter Real

/-- A gain `y ^ m` outweighs any fixed number of losses `w ^ m`, if `w` is close to 1. -/
theorem exists_pow_mul_lt_one {y : ℝ} (pos : 0 < y) (lt : y < 1) {k : ℕ} (hk : k ≠ 0) :
    ∃ w : ℝ, 1 < w ∧ w ^ k * y < 1 := by
  obtain ⟨c, one_lt, below⟩ := exists_between ((one_lt_div pos).2 lt)
  refine ⟨c ^ (k⁻¹ : ℝ), one_lt_rpow one_lt (by positivity), ?_⟩
  rwa [rpow_inv_natCast_pow (by positivity) hk, ← lt_div_iff₀ pos]

/-- A constant times an exponentially small number is exponentially small. -/
theorem eventually_mul_pow_le {θ θ' : ℝ} (pos : 0 < θ) (lt : θ < θ') (c : ℝ) :
    ∀ᶠ m : ℕ in atTop, c * θ ^ m ≤ θ' ^ m :=
  ((isLittleO_pow_pow_of_lt_left pos.le lt).const_mul_left c).eventuallyLE.mono fun m small =>
    (le_norm_self _).trans (small.trans_eq (norm_of_nonneg (pow_pos (pos.trans lt) m).le))

/-- A fixed loss for each of `m / D` words is at most `w ^ m` in all, if `D` is large. -/
theorem eventually_pow_div_le {w c : ℝ} (hw : 1 < w) (hc : 0 ≤ c) : ∀ᶠ D : ℕ in atTop, ∀ m : ℕ, c ^ (m / D) ≤ w ^ m :=
  ((tendsto_pow_atTop_atTop_of_one_lt hw).eventually_ge_atTop c).mono fun D large m =>
    calc c ^ (m / D) ≤ (w ^ D) ^ (m / D) := by gcongr
      _ ≤ w ^ m := by rw [← pow_mul]; exact pow_le_pow_right₀ hw.le (Nat.mul_div_le m D)

theorem eventually_natCast_le_pow {w : ℝ} (hw : 1 < w) : ∀ᶠ m : ℕ in atTop, m ≤ w ^ m := by
  simpa [abs_of_pos (one_pos.trans hw)] using (isLittleO_coe_const_pow_of_one_lt (R := ℝ) hw).eventuallyLE

/-- A double exponential outgrows an exponential. -/
theorem eventually_mul_pow_le_exp {γ Δ : ℝ} (hγ : 0 < γ) (hΔ : 0 < Δ) (c : ℝ) :
    ∀ᶠ j : ℕ in atTop, c * Δ ^ j ≤ exp (γ * (3 / 2) ^ j) := by
  obtain ⟨n, faster⟩ := pow_unbounded_of_one_lt Δ (by norm_num : (1 : ℝ) < 3 / 2)
  have : (0 : ℝ) < n.factorial := Nat.cast_pos.2 n.factorial_pos
  filter_upwards [eventually_mul_pow_le hΔ faster (c * n.factorial / γ ^ n)] with j large
  calc c * Δ ^ j = γ ^ n * (c * n.factorial / γ ^ n * Δ ^ j) / n.factorial := by field_simp
    _ ≤ γ ^ n * ((3 / 2) ^ n) ^ j / n.factorial := by gcongr
    _ ≤ exp (γ * (3 / 2) ^ j) := by
      rw [pow_right_comm, ← mul_pow]
      apply pow_div_factorial_le_exp
      positivity

end OptimalRounds
