import LinearLength.Background.Field
import LinearLength.Statements
import Shared.LinearAlgebra.Logb

/-! # The parameters of Section 4.3 -/

noncomputable section

namespace LinearLength

variable {η : ℝ} {n : ℕ}

theorem ψ_pos (below : η < 1) : 0 < ψ η := pow_pos (sub_pos.2 below) 15

theorem ψ_le (nonneg : 0 ≤ η) (below : η < 1) : ψ η ≤ 1 - η :=
  pow_le_of_le_one (by linarith) (by linarith) (by norm_num)

/-- The logarithm of `h`. -/
def logh (η : ℝ) : ℕ := Nat.clog 2 ⌈120 / ψ η⌉₊

theorem le_two_pow_logh (η : ℝ) : 120 / ψ η ≤ 2 ^ logh η :=
  (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_pow_clog one_lt_two _)

theorem seven_le_logh (nonneg : 0 ≤ η) (below : η < 1) : 7 ≤ logh η := by
  have small : (120 : ℝ) ≤ 120 / ψ η := (le_div_iff₀ (ψ_pos below)).2 (by linarith [ψ_le nonneg below])
  have : (2 : ℝ) ^ 6 < 2 ^ logh η := by linarith [le_two_pow_logh η]
  exact (pow_lt_pow_iff_right₀ one_lt_two).1 this

theorem le_logq (nonneg : 0 ≤ η) (below : η < 1) : 105 ≤ logq η := Nat.mul_le_mul_left 15 (seven_le_logh nonneg below)

/-- The field has fifteen distinct elements to choose from. -/
theorem Directions.nonempty (nonneg : 0 ≤ η) (below : η < 1) : Nonempty (Directions η) := by
  refine Function.Embedding.nonempty_of_card_le (le_trans ?_ (Nat.lt_two_pow_self.le.trans GF.two_pow_le_card))
  rw [Fintype.card_fin]
  linarith [le_logq nonneg below]

theorem Directions.card_eq (θ : Directions η) : Fintype.card (GF (logq η)) = 2 ^ logq η := by
  refine GF.card_eq fun zero => ?_
  have many := Fintype.card_le_of_embedding θ
  rw [zero, GF.card_zero] at many
  simp at many

/-- Every `n ≥ n₀` satisfies the inequality (4.1), with `γ = 1 / q`. -/
theorem enough_bits (θ : Directions η) (large : n₀ η ≤ n) :
    8 * Real.logb 2 (Fintype.card (GF (logq η))) / (1 / 2 ^ logq η * ψ η) ≤ n := by
  refine le_of_eq_of_le ?_ (Nat.ceil_le.1 large)
  rw [θ.card_eq, Nat.cast_pow, Nat.cast_ofNat, Real.logb_two_two_pow, ← div_div, div_div_eq_mul_div, div_one]

/-- So `n` is huge at every noise rate, since `q ≥ 2 ^ 105`. -/
theorem many_bits (nonneg : 0 ≤ η) (below : η < 1) (large : n₀ η ≤ n) : (8 * logq η * 2 ^ 105 : ℝ) ≤ n :=
  calc _ ≤ (8 * logq η * 2 ^ logq η : ℝ) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two (le_logq nonneg below)) (by positivity)
    _ ≤ n * ψ η := (div_le_iff₀ (ψ_pos below)).1 (Nat.ceil_le.1 large)
    _ ≤ n := mul_le_of_le_one_right n.cast_nonneg (by linarith [ψ_le nonneg below])

/-- **The constants at noise rate `1 / 2`.** There `h = 2 ^ 22` and `n₀ = 2640 * 2 ^ 345`. -/
theorem constants_at_one_half : ConstantsAtOneHalf := by
  have clean : ψ (1 / 2) = 1 / 2 ^ 15 := by norm_num [ψ]
  have field : logq (1 / 2) = 330 := by
    rw [logq, clean, show (120 / (1 / 2 ^ 15) : ℝ) = (3932160 : ℕ) by norm_num, Nat.ceil_natCast]
    decide +kernel
  have bits : n₀ (1 / 2) = 8 * 330 * 2 ^ 330 * 2 ^ 15 := by
    rw [n₀, field, clean, div_div_eq_mul_div, div_one, ← Nat.ceil_natCast (R := ℝ) (8 * 330 * 2 ^ 330 * 2 ^ 15)]
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [ConstantsAtOneHalf, bits]
  exact ⟨field, by decide +kernel⟩

end LinearLength
