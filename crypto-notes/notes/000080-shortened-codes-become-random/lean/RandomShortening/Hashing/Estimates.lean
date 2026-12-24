import Shared.LinearAlgebra.Estimates
import RandomShortening.Basic.Parameters

/-! # Two numerical estimates for the hashing argument -/

namespace RandomShortening.Params

variable {F : Type} (p : Params F)

theorem N_pos_real : (0 : ℝ) < p.N := by have := p.sizes; exact Nat.cast_pos.2 (by omega)

theorem N_le_two_pow : p.N ≤ 2 ^ p.κ := p.N_le_D.trans (p.D_eq ▸ Nat.pow_le_pow_right two_pos p.ℓ_le_κ)

/-- The probability that rows fail to span, or to be linearly independent, is negligible. -/
theorem degenerate_le {K room : ℕ} (hK : K ≤ 2 ^ p.κ) (hroom : p.g ≤ room) :
    2 * p.β + 2 * (2⁻¹ ^ room + K * p.β) + p.chance ≤ 1 / (8 * p.N) / 2 ^ p.κ := by
  have sizes := p.sizes
  have β_pos := p.β_pos
  have N_pos := p.N_pos_real
  have anti {i j : ℕ} (h : i ≤ j) : (2⁻¹ : ℝ) ^ j ≤ 2⁻¹ ^ i := pow_le_pow_of_le_one (by norm_num) (by norm_num) h
  have h₁ : p.β ≤ p.chance := anti (by omega)
  have h₂ : 2⁻¹ ^ room ≤ p.chance := anti (by omega)
  have h₃ : K * p.β ≤ p.chance :=
    calc K * p.β ≤ 2 ^ p.κ * 2⁻¹ ^ (p.κ + 3 * p.κ) :=
          mul_le_mul (by exact_mod_cast hK) (anti (by omega)) β_pos.le (by positivity)
      _ = p.chance := by rw [pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow, one_mul, chance]
  have N_le : (p.N : ℝ) ≤ 2 ^ p.κ := by exact_mod_cast p.N_le_two_pow
  have large : (64 : ℝ) ≤ 2 ^ p.κ := le_trans (by norm_num) (pow_le_pow_right₀ one_le_two (by omega : 6 ≤ p.κ))
  calc _ ≤ 8 * p.chance := by linarith
    _ = 8 / (2 ^ p.κ * 2 ^ p.κ) / 2 ^ p.κ := by rw [chance, inv_pow, Nat.mul_comm, pow_mul]; field_simp
    _ ≤ 8 / (64 * p.N) / 2 ^ p.κ := by gcongr
    _ = _ := by field_simp; norm_num

/-- Losing a fraction `1 / 2M` at a time, `M N` times over, leaves almost nothing. -/
theorem decay_le {M : ℕ} (hM : 0 < M) : (1 - 1 / (2 * M) : ℝ) ^ (M * p.N) ≤ 1 / 2 ^ (p.κ + p.a) := by
  have one_le : (1 : ℝ) ≤ M := Nat.one_le_cast.2 hM
  have sizes := p.sizes
  have half : 2 * (p.κ + p.a : ℕ) ≤ (p.N : ℝ) := by exact_mod_cast (by omega : 2 * (p.κ + p.a) ≤ p.N)
  calc _ ≤ _ := Real.one_sub_pow_le_exp_neg_mul ((div_le_one (by linarith)).2 (by linarith)) _
    _ = 1 / Real.exp (p.N / 2) := by rw [one_div (Real.exp _), ← Real.exp_neg]; congr 1; push_cast; field_simp
    _ ≤ 1 / Real.exp 1 ^ (p.κ + p.a) := by rw [← Real.exp_nat_mul]; gcongr; linarith
    _ ≤ _ := by gcongr; exact Real.exp_one_gt_two.le

end RandomShortening.Params
