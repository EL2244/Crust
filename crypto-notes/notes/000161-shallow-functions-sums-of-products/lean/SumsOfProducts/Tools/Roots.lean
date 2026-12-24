import Shared.LinearAlgebra.Logb

/-! # Fractional powers of `n`, in terms of whole numbers -/

noncomputable section

namespace SumsOfProducts

open Filter Real

/-- The number `K = ⌊n ^ (1 / 10)⌋` of arguments of a gate, and of players in the first step. -/
def tenthRoot (n : ℕ) : ℕ := ⌊(n : ℝ) ^ (1 / 10 : ℝ)⌋₊

theorem le_rpow_div_iff {k n a b : ℕ} (hb : b ≠ 0) : k ≤ (n : ℝ) ^ (a / b : ℝ) ↔ k ^ b ≤ n ^ a := by
  have n_nonneg : (0 : ℝ) ≤ n := n.cast_nonneg
  rw [← pow_le_pow_iff_left₀ k.cast_nonneg (rpow_nonneg n_nonneg _) hb, ← rpow_natCast ((n : ℝ) ^ _),
    ← rpow_mul n_nonneg, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 hb), rpow_natCast]
  norm_cast

theorem le_tenthRoot {k n : ℕ} : k ≤ tenthRoot n ↔ k ^ 10 ≤ n := by
  rw [tenthRoot, Nat.le_floor_iff (rpow_nonneg n.cast_nonneg _)]
  simpa using le_rpow_div_iff (k := k) (n := n) (a := 1) (b := 10) (by omega)

theorem eventually_tenthRoot {large : ℕ → Prop} (h : ∀ᶠ K in atTop, large K) :
    ∀ᶠ n in atTop, large (tenthRoot n) ∧ tenthRoot n ^ 10 ≤ n ∧ n ≤ tenthRoot n ^ 11 := by
  obtain ⟨K₀, h⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop ((K₀ + 2 ^ 10) ^ 10)] with n hn
  have big := le_tenthRoot.2 hn
  refine ⟨h _ (by omega), le_tenthRoot.1 le_rfl, ?_⟩
  calc n ≤ (tenthRoot n * 2) ^ 10 := le_of_not_ge fun le => by have := le_tenthRoot.2 le; omega
    _ = tenthRoot n ^ 10 * 2 ^ 10 := mul_pow _ _ _
    _ ≤ tenthRoot n ^ 10 * tenthRoot n := Nat.mul_le_mul_left _ (by omega)

/-- If `σ` is smaller than `n` by a root of `t`, and `t` is at least a root of `n`, then `σ` is smaller than `n` by a
power of `n`. -/
theorem le_rpow_one_sub {σ e t k n : ℕ} (small : σ ^ e * t ≤ n ^ e) (root : n ≤ t ^ k) (pos : 0 < e * k) (hn : 0 < n) :
    σ ≤ (n : ℝ) ^ (1 - 1 / (e * k : ℕ) : ℝ) := by
  have power : σ ^ (e * k) * n ≤ n ^ (e * k) := by
    rw [pow_mul, pow_mul]
    exact (Nat.mul_le_mul_left _ root).trans (mul_pow _ t k ▸ Nat.pow_le_pow_left small k)
  obtain ⟨b, hb⟩ : ∃ b, e * k = b + 1 := ⟨e * k - 1, by omega⟩
  rw [hb] at power ⊢
  rw [show (1 - 1 / (b + 1 : ℕ) : ℝ) = b / (b + 1 : ℕ) by push_cast; field_simp; ring, le_rpow_div_iff b.succ_ne_zero]
  exact Nat.le_of_mul_le_mul_right power hn

theorem eventually_log_pow_le (k : ℕ) : ∀ᶠ n in atTop, (Nat.log 2 n + 1) ^ k ≤ n := by
  have exponential : ∀ᶠ l : ℕ in atTop, ((l : ℝ) ^ k / 2 ^ l) < 1 / 2 :=
    (tendsto_pow_const_div_const_pow_of_one_lt k one_lt_two).eventually_lt_const one_half_pos
  obtain ⟨l₀, large⟩ := eventually_atTop.1 exponential
  filter_upwards [eventually_ge_atTop (2 ^ l₀), eventually_ne_atTop 0] with n hn n_pos
  have lt := large (Nat.log 2 n + 1) ((Nat.le_log_of_pow_le one_lt_two hn).trans (Nat.le_succ _))
  rw [div_lt_div_iff₀ (by positivity) two_pos] at lt
  norm_cast at lt
  have := Nat.pow_log_le_self 2 n_pos
  omega

end SumsOfProducts
