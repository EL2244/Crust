import Vrf.Symmetric.AnyKey.Proof.Figures
/-! # Where the quantum bound on uniqueness for the crate passes 1/2 -/
noncomputable section
namespace Vrf.Symmetric.AsconVrf
open Vrf.Core Finset
/-- The bound is below 1/10 up to the work 2^120, honest calls included, and above 1/2 from the work 2^121. -/
def CrateHalf : Prop := ∀ (P : Vole.Cipher.Params) (q d h m : ℕ), let e := Effort.quantum q d h
  (e.work ((m + 1) * (640 + Vole.Cipher.nv P) + 641) ≤ 2 ^ 120 → crateErr P e m < 1 / 10) ∧ (2 ^ 121 ≤ e.work 0 → 1 / 2 < crateErr P e m)
theorem shared_grows {W W' : ℝ} (h0 : 0 ≤ W) (h : W ≤ W') :
    Select.sharedBound W (1.00001 / 2 ^ 128) (2 ^ 256) 12 ≤ Select.sharedBound W' (1.00001 / 2 ^ 128) (2 ^ 256) 12 := by
  have := h0.trans h
  unfold Select.sharedBound; gcongr
theorem crateHalf : CrateHalf := fun P q d h m => by
  intro e
  have c : √((2 : ℝ) ^ 256) = 2 ^ 128 := by rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num
  have tiny : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by norm_num))
  have tiny0 : (0 : ℝ) ≤ 1 / 2 ^ 1000 := by positivity
  have w0 (n) : 0 ≤ e.work n := Effort.work_nonneg _
  constructor <;> intro hW <;> simp only [crateErr, e] <;> simp only [← show e = Effort.quantum q d h from rfl]
  · have two : e.work (2 * m) ≤ 2 ^ 120 := (work_mono e (by nlinarith)).trans hW
    have a : √(1.00001 / 2 ^ 128 : ℝ) ≤ 1.00001 / 2 ^ 64 := Real.sqrt_le_iff.2 ⟨by positivity, by norm_num⟩
    have b : √((2 : ℝ) ^ 120) = 2 ^ 60 := by rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num
    have s : Select.sharedBound (2 ^ 120) (1.00001 / 2 ^ 128) (2 ^ 256) 12 ≤ 0.09 := by
      rw [Select.sharedBound, b, c]
      grw [a]
      norm_num [sum_Icc_succ_top, Nat.factorial]
    have := (shared_grows (w0 _) hW).trans s
    generalize (1 : ℝ) / 2 ^ 1000 = z at tiny ⊢
    linarith
  · have a : 1 / 2 ^ 64 ≤ √(1.00001 / 2 ^ 128 : ℝ) := Real.le_sqrt_of_sq_le (by norm_num)
    have b : 1.41 * 2 ^ 60 ≤ √((2 : ℝ) ^ 121) := Real.le_sqrt_of_sq_le (by norm_num)
    have s : 0.8 ≤ Select.sharedBound (2 ^ 121) (1.00001 / 2 ^ 128) (2 ^ 256) 12 := by
      rw [Select.sharedBound, c]
      grw [← a, ← b]
      norm_num [sum_Icc_succ_top, Nat.factorial]
    have := s.trans (shared_grows (by positivity) (hW.trans (work_mono e (Nat.zero_le ((m + 1) * (640 + Vole.Cipher.nv P) + 641)))))
    have := w0 (2 * m); have := w0 ((m + 1) * (640 + Vole.Cipher.nv P) + 641)
    generalize (1 : ℝ) / 2 ^ 1000 = z at tiny0 ⊢
    have : 0 ≤ e.work ((m + 1) * (640 + Vole.Cipher.nv P) + 641) / 2 ^ 140 + 1.01 * e.work (2 * m) / 2 ^ 141 := by positivity
    linarith
end Vrf.Symmetric.AsconVrf
