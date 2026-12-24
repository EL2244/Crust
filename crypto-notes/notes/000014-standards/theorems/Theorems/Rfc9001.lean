import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Standards.Rfc9001.Kernel
import Standards.Rfc9001.Lemmas

/-! The arithmetic of Appendix B: the limits of 6.6 from the bounds that it quotes, for the target 2^-57. -/
namespace Standards.Rfc9001

private theorem sq_le_iff {x : ℝ} (hx : 0 ≤ x) (k : ℕ) : x ^ 2 ≤ 2 ^ k ↔ x ≤ 2 ^ (k / 2 : ℝ) := by
  rw [← pow_le_pow_iff_left₀ hx (by positivity) two_ne_zero, ← Real.rpow_natCast (2 ^ _),
    ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast 2 k]
  norm_num

/-- B.1.1. -/
theorem confidentiality_GCM {q l : ℝ} (hq : 0 ≤ q) (hl : 0 < l) :
    2 * (q * l) ^ 2 / 2 ^ 128 ≤ 1 / 2 ^ 57 ↔ q ≤ 2 ^ 35 / l := by
  rw [le_div_iff₀ hl, ← pow_le_pow_iff_left₀ (a := q * l) (by positivity) (by positivity) two_ne_zero]
  constructor <;> intro h <;> linarith

/-- B.1.2, for keys of `k + 64` bits: the fourth term gives `l + 1` in the place of `l`. -/
theorem integrity_GCM {v l : ℝ} (hl : 0 < l) (k : ℕ) :
    128 * (v + v * l) / 2 ^ (k + 64) ≤ 1 / 2 ^ 57 ↔ v ≤ 2 ^ k / (l + 1) := by
  rw [div_le_iff₀ (by positivity), le_div_iff₀ (by positivity), pow_add]
  constructor <;> intro h <;> linarith

/-- B.2. -/
theorem limit_CCM {s l : ℝ} (hs : 0 ≤ s) (hl : 0 < l) :
    (2 * l * s) ^ 2 / 2 ^ 128 ≤ 1 / 2 ^ 57 ↔ s ≤ 2 ^ (34.5 : ℝ) / l := by
  rw [le_div_iff₀ hl, show (34.5 : ℝ) = (69 : ℕ) / 2 by norm_num, ← sq_le_iff (by positivity)]
  constructor <;> intro h <;> linarith

/-- 6.6: the limits are those of Appendix B for `l = 2^12`, and for `q = v`. -/
theorem limits (n : ℕ) : (confidentialityGCM n ↔ (n : ℝ) ≤ 2 ^ 35 / 2 ^ 12) ∧
    (integrityGCM n ↔ (n : ℝ) ≤ 2 ^ 64 / 2 ^ 12) ∧ (confidentialityCCM n ↔ (n : ℝ) ≤ 2 ^ (21.5 : ℝ)) ∧
    (integrityCCM n ↔ (n + n : ℝ) ≤ 2 ^ (34.5 : ℝ) / 2 ^ 12) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num [confidentialityGCM]
  · norm_num [integrityGCM]
  · rw [show (21.5 : ℝ) = (43 : ℕ) / 2 by norm_num, ← sq_le_iff (by positivity), confidentialityCCM, decide_eq_true_eq]
    norm_cast
  · rw [← limit_CCM (by positivity) (by positivity), integrityCCM, decide_eq_true_eq, ← Nat.cast_le (α := ℝ)]
    push_cast
    constructor <;> intro h <;> linarith

/-- B.1.1, B.1.2, B.2: the limits for packets of at most 2^11 bytes, `l = 2^7`. -/
theorem limits_small : (2 ^ 35 / 2 ^ 7 : ℝ) = 2 ^ 28 ∧ (2 ^ 64 / 2 ^ 7 : ℝ) = 2 ^ 57 ∧
    (2 ^ (34.5 : ℝ) / 2 ^ 7 / 2 : ℝ) = 2 ^ (26.5 : ℝ) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  rw [show (34.5 : ℝ) = 26.5 + (8 : ℕ) by norm_num, Real.rpow_add_natCast two_ne_zero]
  ring

end Standards.Rfc9001
