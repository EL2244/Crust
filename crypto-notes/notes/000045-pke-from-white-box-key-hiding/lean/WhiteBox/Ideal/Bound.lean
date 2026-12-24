import Shared.Cryptography.Asymptotics
import WhiteBox.Definitions.Cipher

/-! # The size of the bound in Theorem 7.1 -/

noncomputable section
namespace WhiteBox.Ideal
open Complexity Cryptography Filter Real Shared

/-- The three terms are for a lucky walk, for a collision, and for a guess at the tables. -/
def bound (p : Params) (q : ℕ) : ℝ :=
  2 * q * exp (-(p.L - 3) / 64) + q ^ 2 * 2 ^ (p.b + 1) / 2 ^ p.n + 1 / 2 ^ ((2 ^ p.a - 1) * p.b * p.L)

/-- It covers a guess and the losses of Lemmas 7.2 and 7.3, since `2 ≤ 2 ^ b`. -/
theorem sum_le_bound (p : Params) (q : ℕ) :
    1 / 2 ^ ((2 ^ p.a - 1) * p.b * p.L) +
      (2 * (q ^ 2 / 2 ^ p.n) + (q ^ 2 * (2 ^ p.b / 2 ^ p.n) + 2 * q * exp (-(p.L - 3) / 64))) ≤ bound p q := by
  have word : 2 * (q ^ 2 / 2 ^ p.n : ℝ) ≤ q ^ 2 * (2 ^ p.b / 2 ^ p.n) :=
    (mul_le_mul_of_nonneg_right (le_self_pow₀ one_le_two p.positive.2.2.ne') (by positivity)).trans_eq (by ring)
  have twice : (q ^ 2 * 2 ^ (p.b + 1) / 2 ^ p.n : ℝ) = 2 * (q ^ 2 * (2 ^ p.b / 2 ^ p.n)) := by ring
  rw [bound, twice]
  linarith

/-- It says nothing if there is only one table, or if the queries can cover a fifth of all blocks. -/
theorem one_le_bound {p : Params} {q : ℕ} (positive : 1 ≤ q) (h : p.L < 2 ∨ 2 ^ p.n < 5 * q) : 1 ≤ bound p q := by
  refine le_add_of_le_of_nonneg ?_ (by positivity)
  obtain short | many := h
  · have one : (1 : ℝ) ≤ q := by exact_mod_cast positive
    have short : (p.L : ℝ) < 2 := by exact_mod_cast short
    exact le_add_of_le_of_nonneg (one_le_mul_of_one_le_of_one_le (by linarith) (one_le_exp (by linarith))) (by positivity)
  · refine le_add_of_nonneg_of_le (by positivity) ((one_le_div (by positivity)).2 ?_)
    have four : 2 ^ 2 ≤ 2 ^ (p.b + 1) := Nat.pow_le_pow_right two_pos (Nat.succ_le_succ p.positive.2.2)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' positive
    exact_mod_cast le_trans (by rw [add_sq]; omega : 2 ^ p.n ≤ (k + 1) ^ 2 * 2 ^ 2) (Nat.mul_le_mul_left _ four)

theorem negligible_exp {L : ℕ → ℝ} (many : Tendsto (fun t : ℕ => L t / log t) atTop atTop) :
    Negligible fun t => exp (-(L t - 3) / 64) := negligible_def.2 fun c => by
  filter_upwards [many.eventually_ge_atTop (64 * c + 3 : ℝ), eventually_gt_atTop 0,
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1] with t many pos (one : 1 ≤ log t)
  rw [le_div_iff₀ (by linarith)] at many
  rw [abs_of_pos (exp_pos _), ← exp_log (Nat.cast_pos.2 pos : (0 : ℝ) < t), ← exp_nat_mul, one_div, ← exp_neg, exp_le_exp]
  linarith

/-- With many tables and a long block, it is negligible for polynomially many queries. -/
theorem negligible_bound {p : ℕ → Params} (many : Tendsto (fun t : ℕ => (p t).L / log t) atTop atTop)
    (long : ∀ t, ((p t).a + (p t).b) * (p t).L + 2 * t ≤ (p t).n) {q : ℕ → ℕ} (polynomial : PolyBounded q) :
    Negligible fun t => bound (p t) (q t) := by
  have collision (t : ℕ) : (2 ^ ((p t).b + 1) / 2 ^ (p t).n : ℝ) ≤ 1 / 2 ^ t := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
    have := long t
    have := (p t).positive
    have := Nat.le_mul_of_pos_right ((p t).a + (p t).b) (p t).positive.1
    exact pow_le_pow_right₀ one_le_two (by omega)
  have guess (p : Params) : (1 / 2 ^ ((2 ^ p.a - 1) * p.b * p.L) : ℝ) ≤ exp (-(p.L - 3) / 64) := by
    obtain ⟨-, address, entry⟩ := p.positive
    rw [← one_div_pow]
    calc _ ≤ (1 / 2 : ℝ) ^ p.L := pow_le_pow_of_le_one (by norm_num) (by norm_num)
          (Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.sub_pos_of_lt (Nat.one_lt_two_pow address.ne')) entry))
      _ ≤ exp (-1 / 64) ^ p.L := pow_le_pow_left₀ (by norm_num) (le_trans (by norm_num) (add_one_le_exp _)) _
      _ ≤ _ := by rw [← exp_nat_mul, exp_le_exp]; linarith
  have walk := negligible_exp many
  refine (((walk.poly_mul ((PolyBounded.const 2).mul polynomial)).add
    (Negligible.inv_two_pow.poly_mul (polynomial.pow 2))).add walk).of_le (.of_forall fun t => ?_)
  rw [bound, abs_of_nonneg (by positivity), mul_div_assoc]
  push_cast
  grw [collision t, guess (p t)]

end WhiteBox.Ideal
