import Vrf.Symmetric.AnyKey.Proof.Effort
/-! # The figures for the crate -/
noncomputable section
namespace Vrf.Symmetric.AsconVrf
open Vrf.Core Finset
theorem shared_le {W : ℝ} (h0 : 0 ≤ W) (h : W ≤ 2 ^ 100) : Select.sharedBound W (1.00001 / 2 ^ 128) (2 ^ 256) 12 ≤ 1.005 * W / 2 ^ 128 := by
  have term : ∀ r : ℕ, r ∈ Icc 2 12 → (r : ℝ) ^ 12 / r.factorial * ((4 * W) ^ r / (2 ^ 256) ^ (r - 1)) ≤ 1 / 2 ^ 30 := fun r m => by
    obtain ⟨a, b⟩ := mem_Icc.1 m
    obtain ⟨k, rfl⟩ : ∃ k, r = k + 2 := ⟨r - 2, by omega⟩
    have c : ((k + 2 : ℕ) : ℝ) ^ 12 / (k + 2).factorial ≤ 2 ^ 22 := by
      have : k ≤ 10 := by omega
      interval_cases k <;> norm_num [Nat.factorial]
    have d : (4 * W) ^ (k + 2) / ((2 : ℝ) ^ 256) ^ (k + 2 - 1) ≤ 1 / 2 ^ 52 := by
      rw [show k + 2 - 1 = k + 1 from rfl, show (4 * W) ^ (k + 2) / ((2 : ℝ) ^ 256) ^ (k + 1) = (4 * W / 2 ^ 256) ^ k * ((4 * W) ^ 2 / 2 ^ 256) by
        rw [div_pow]; field_simp; ring]
      calc _ ≤ (1 : ℝ) ^ k * ((4 * 2 ^ 100) ^ 2 / 2 ^ 256) := by gcongr; rw [div_le_one (by positivity)]; linarith [show (4 : ℝ) * 2 ^ 100 ≤ 2 ^ 256 by norm_num]
        _ = _ := by norm_num
    calc _ ≤ (2 : ℝ) ^ 22 * (1 / 2 ^ 52) := mul_le_mul c d (by positivity) (by positivity)
      _ = _ := by norm_num
  have sum := sum_le_card_nsmul _ _ _ term
  have a : √(1.00001 / 2 ^ 128 : ℝ) ≤ 1.00001 / 2 ^ 64 := Real.sqrt_le_iff.2 ⟨by positivity, by norm_num⟩
  have b : √W ≤ 2 ^ 50 := Real.sqrt_le_iff.2 ⟨by positivity, h.trans (by norm_num)⟩
  have c : √((2 : ℝ) ^ 256) = 2 ^ 128 := by rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num
  rw [Select.sharedBound, c]
  calc _ ≤ (1 + (12 : ℕ) * ((Icc 2 12).card • (1 / 2 ^ 30 : ℝ))) * W * (1.00001 / 2 ^ 64 + (12 : ℕ) * 2 ^ 50 / 2 ^ 128) ^ 2 := by gcongr; exact sum
    _ = W * ((1 + 12 * (11 * (1 / 2 ^ 30))) * (1.00001 / 2 ^ 64 + 12 * 2 ^ 50 / 2 ^ 128) ^ 2) := by simp; ring
    _ ≤ W * (1.005 / 2 ^ 128) := by gcongr; norm_num
    _ = _ := by ring
theorem work_mono (e : Effort) {a b : ℕ} (h : a ≤ b) : e.work a ≤ e.work b := by
  simp only [Effort.work_eq, Core.work]; gcongr
theorem one_le_work (e : Effort) {a : ℕ} (h : 1 ≤ a) : 1 ≤ e.work a := by
  simp only [Effort.work_eq, Core.work]
  exact one_le_pow₀ (le_add_of_le_of_nonneg (Real.one_le_sqrt.2 (by exact_mod_cast h.trans (Nat.le_add_left ..))) (by positivity))
theorem crateFigures : CrateFigures := fun P e m => by
  intro N h
  have one : 1 ≤ N := one_le_work e (by omega)
  have two : e.work (2 * m) ≤ N := work_mono e (by nlinarith)
  have tiny : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by norm_num))
  have last : 1.01 * e.work (2 * m) / 2 ^ 141 ≤ 1.01 * N / 2 ^ 141 := by gcongr
  cases e with
  | classical q =>
    have sq : 18 * N ^ 2 / 2 ^ 256 ≤ 18 * (2 ^ 110 * N) / 2 ^ 256 := by rw [sq]; gcongr
    simp only [crateErr]
    generalize (1 : ℝ) / 2 ^ 1000 = z at tiny ⊢
    linarith
  | quantum q d c =>
    have le := work_mono (.quantum q d c) (show (m + 1) * (640 + Vole.Cipher.nv P) + 641 ≤ (m + 1) * (640 + Vole.Cipher.nv P) + 653 by omega)
    have := shared_le (Effort.work_nonneg _) (le.trans h)
    simp only [crateErr]
    generalize (1 : ℝ) / 2 ^ 1000 = z at tiny ⊢
    linarith
end Vrf.Symmetric.AsconVrf
