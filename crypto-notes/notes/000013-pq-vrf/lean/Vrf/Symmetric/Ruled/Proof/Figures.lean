import Vrf.Symmetric.AnyKey.Proof.Figures
import Vrf.Symmetric.Statement.AsconRuled
import Vrf.Vole.Proof.CompleteFigures
/-! # The figures for hashed trees -/
noncomputable section
namespace Vrf.Symmetric.AsconVrf
open Classical Vrf.Core Vole
theorem chain_le {W : ℝ} (h0 : 0 ≤ W) (h : W ≤ 2 ^ 100) : Select.chainBound W (1 / 2 ^ 128) (2 ^ 256) 4 ≤ 1.001 * W / 2 ^ 128 := by
  have a : √(1 / 2 ^ 128 : ℝ) = 1 / 2 ^ 64 := by rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num
  have b : √W ≤ 2 ^ 50 := Real.sqrt_le_iff.2 ⟨by positivity, h.trans (by norm_num)⟩
  have c : √((2 : ℝ) ^ 256) = 2 ^ 128 := by rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num
  rw [Select.chainBound, a, c]
  calc _ ≤ (1 + 8 * (2 ^ 100) ^ 2 / 2 ^ 256) ^ 4 * W * (1 / 2 ^ 64 + (4 : ℕ) * 2 ^ 50 / 2 ^ 128) ^ 2 := by gcongr
    _ = W * ((1 + 8 * (2 ^ 100) ^ 2 / 2 ^ 256) ^ 4 * (1 / 2 ^ 64 + 4 * 2 ^ 50 / 2 ^ 128) ^ 2) := by push_cast; ring
    _ ≤ W * (1.001 / 2 ^ 128) := by gcongr; norm_num
    _ = _ := by ring
theorem ruledFigures : RuledFigures := by
  refine ⟨fun nv dg e m => ?_, fun G z b hb hb' hc h1 h2 h3 => ?_⟩
  · intro W h
    have W0 : 0 ≤ W := Effort.work_nonneg _
    have one : e.work ((m + 1) * nv) ≤ W := work_mono e (by nlinarith)
    have two : e.work ((m + 2) * nv) ≤ W := work_mono e (by nlinarith)
    have last : e.work (2 * m) ≤ W := work_mono e (by nlinarith)
    have := chain_le (Effort.work_nonneg _) (two.trans h)
    have sq : e.work ((m + 1) * nv) ^ 2 ≤ 2 ^ 100 * W := by rw [sq]; exact mul_le_mul (one.trans h) one (Effort.work_nonneg _) (by positivity)
    cases e <;> cases dg <;> simp only [hashedErr, boundTwo] <;> linarith
  · have hi : 2 ^ (b - 64) / 9 ≤ 2 ^ 64 := (Nat.div_le_self _ _).trans (Nat.pow_le_pow_right two_pos (by omega))
    have e : Nat.card {c : G.Chal // c ≠ 0 ∧ True} = 2 ^ b - 1 := by
      simp only [and_true]
      rw [← hc, Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    have := (stallFigures b 9 hb hb' (by decide) le_rfl).1
    rw [stuck, valid, e, Nat.card_eq_fintype_card, hc, h1, h2, h3, min_eq_left hi, Nat.cast_sub Nat.one_le_two_pow]
    simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using this
end Vrf.Symmetric.AsconVrf
