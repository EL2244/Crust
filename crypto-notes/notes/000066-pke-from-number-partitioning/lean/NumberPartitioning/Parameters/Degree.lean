import NumberPartitioning.Statements
import NumberPartitioning.Parameters.Choice
import Shared.LinearAlgebra.GrowthTactic

/-!
# The degree of the running time

In part (a) we have `m / ℓ² = 2450 C`, so the least number of copies is a power of `m` with exponent between 14 and about
57.2 times `2450 C`. And `m` is `ℓ²` up to a constant.
-/

noncomputable section
namespace NumberPartitioning
open Filter Real

/-- Whatever `k` is, if `m ^ k ≤ 2 ^ ℓ` then the scheme has at least `m ^ (14 m / ℓ²)` copies. -/
theorem Parameters.rpow_le_R (P : Parameters) {ℓ : ℕ} (long : P.m ^ 256 ≤ 2 ^ ℓ) (le : P.m ^ P.k ≤ 2 ^ ℓ) :
    (P.m : ℝ) ^ (14 * (P.m / ℓ ^ 2) : ℝ) ≤ P.R := by
  have one_lt : 1 < P.m := P.two_le_m
  have largest : P.k ≤ Nat.log P.m (2 ^ ℓ) := Nat.le_log_of_pow_le one_lt le
  have k_pos := P.k_pos
  calc _ ≤ 1 / bias P.m (Nat.log P.m (2 ^ ℓ)) ^ 2 := (inv_bias_sq_mem P.m_large long
        (Nat.pow_log_le_self _ (Nat.two_pow_pos ℓ).ne') (Nat.lt_pow_of_log_lt one_lt (by omega))).1
    _ ≤ 1 / bias P.m P.k ^ 2 :=
        one_div_le_one_div_of_le (pow_pos P.γ_pos 2) (pow_le_pow_left₀ P.γ_pos.le (bias_mono k_pos largest) 2)
    _ ≤ 2 * P.m / bias P.m P.k ^ 2 := div_le_div_of_nonneg_right (by exact_mod_cast (by omega : 1 ≤ 2 * P.m)) (sq_nonneg _)
    _ ≤ P.R := P.R_large

variable {C ℓ : ℕ} {m : ℝ}

theorem pow_le_least_copies (hℓ : (1 : ℝ) ≤ ℓ) (below : (ℓ : ℝ) ^ 2 ≤ m) :
    (ℓ : ℝ) ^ (68000 * C) ≤ m ^ (14 * (2450 * C) : ℝ) := by
  rw [← rpow_natCast]
  calc _ ≤ (ℓ : ℝ) ^ (2 * (14 * (2450 * C)) : ℝ) :=
        rpow_le_rpow_of_exponent_le hℓ (by push_cast; linarith [C.cast_nonneg (α := ℝ)])
    _ ≤ _ := by rw [rpow_mul ℓ.cast_nonneg, rpow_two]; exact rpow_le_rpow (by positivity) below (by positivity)

theorem enough_copies_le_pow (hC : (1 : ℝ) ≤ C) (hℓ : (1 : ℝ) ≤ ℓ) (nonneg : 0 ≤ m) (above : 2 * m ≤ ℓ ^ (2.05 : ℝ)) :
    2 * m * m ^ (57.2 * (2450 * C) : ℝ) ≤ ℓ ^ (290000 * C) := by
  have pos : (0 : ℝ) < ℓ := one_pos.trans_le hℓ
  rw [← rpow_natCast]
  calc _ ≤ (ℓ : ℝ) ^ (2.05 : ℝ) * ((ℓ : ℝ) ^ (2.05 : ℝ)) ^ (57.2 * (2450 * C) : ℝ) :=
        mul_le_mul above (rpow_le_rpow nonneg (by linarith) (by positivity)) (rpow_nonneg nonneg _) (by positivity)
    _ = (ℓ : ℝ) ^ (2.05 + 2.05 * (57.2 * (2450 * C)) : ℝ) := by rw [← rpow_mul pos.le, ← rpow_add pos]
    _ ≤ _ := rpow_le_rpow_of_exponent_le hℓ (by push_cast; linarith)

/-- **The scheme of part (a) has degree at least 68,000.** -/
theorem degree_is_enormous : DegreeIsEnormous := by
  intro C hC
  filter_upwards [eventually_ge_atTop 1000, eventually_within_budget fun ℓ => (2450 * C * ℓ ^ 2) ^ 256,
    eventually_within_budget fun ℓ => ℓ ^ (290000 * C),
    (by growth : ∀ᶠ ℓ : ℕ in atTop, 2 * (2450 * C * (ℓ : ℝ) ^ 2) ≤ ℓ ^ (2.05 : ℝ))] with ℓ large long few above
  have square : ℓ ^ 2 ≤ 2450 * C * ℓ ^ 2 := Nat.le_mul_of_pos_left _ (by omega)
  have cast : ((2450 * C * ℓ ^ 2 : ℕ) : ℝ) = 2450 * C * ℓ ^ 2 := by push_cast; rfl
  generalize 2450 * C * ℓ ^ 2 = m at *
  have hℓ : (1 : ℝ) ≤ ℓ := Nat.one_le_cast.2 (le_trans (by decide) large)
  have le : ℓ ≤ m := (Nat.le_self_pow two_ne_zero ℓ).trans square
  have ratio : (m / ℓ ^ 2 : ℝ) = 2450 * C := (div_eq_iff (pow_pos (one_pos.trans_le hℓ) 2).ne').2 cast
  constructor
  · have feasible : Feasible m (ℓ ^ (290000 * C)) ℓ := ⟨large.trans le, le, long, by
      rw [ratio, Nat.cast_pow]
      exact enough_copies_le_pow (Nat.one_le_cast.2 hC) hℓ m.cast_nonneg (cast.symm ▸ above)⟩
    exact ⟨feasible.parameters, ⟨rfl, max_le few feasible.pow_le⟩, le_rfl⟩
  · rintro P ⟨rfl, fits⟩
    have many := P.rpow_le_R long (le_of_max_le_right fits)
    rw [ratio] at many
    rw [← Nat.cast_le (α := ℝ), Nat.cast_pow] at square ⊢
    exact (pow_le_least_copies hℓ square).trans many

end NumberPartitioning
