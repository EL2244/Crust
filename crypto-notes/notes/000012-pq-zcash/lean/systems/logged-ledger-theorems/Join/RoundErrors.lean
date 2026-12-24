import Join.KitDigits
/-! The round errors of the leaf protocol, and the bits of its rows, lie below εL. -/
open Finset Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option exponentiation.threshold 2000
namespace LoggedLedger
open TapeTheorems TapeTheorems.CompiledLine
variable {C : Car} {F B K' : Type} [Field F] [Field B] [Field K'] [Algebra F B] [Algebra F C.K] [Algebra B C.K]
  [Algebra B K'] [Fintype B] [Fintype K']
theorem frac_le (a b x n z : ℕ) (b0 : 0 < b) (x0 : 0 < x) (c : a * 2 ^ z ≤ b * x ^ n) : (1 / x : ℝ) ^ n * a / b ≤ 1 / 2 ^ z := by
  rw [one_div_pow, one_div_mul_eq_div, div_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm ((x : ℝ) ^ n)]
  exact_mod_cast c
theorem bits_half (n : ℕ) : ClaimLayer.bits (1000 * n + 500) ≤ 0.7072 / 2 ^ n := by
  refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) ?_
  rw [ClaimLayer.bits, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), show -(((1000 * n + 500 : ℕ) : ℝ) / 1000) * (2 : ℕ) =
    -((n * 2 + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_neg (by norm_num), Real.rpow_natCast, div_pow, ← pow_mul, pow_succ,
    inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have : (0 : ℝ) < 2 ^ (n * 2) := by positivity
  nlinarith
/-- The errors of the leaf protocol at a row with 119.5, 116, 111.5 bits, axes of at most 1,081 points and degrees of at most 315, 155, 5,400 lie below εL. -/
theorem leaf_errors {S : Car} {K : Type} [Field K] [Algebra F K] [Algebra B K] {Z : Seven S F B K} {r : ClaimLayer.Row}
    (b : r.b1 = 119500 ∧ r.b6 = 116000 ∧ r.b7 = 111500)
    (ax : ∀ hd q i, #((Z.n hd q).D i) ≤ 1081 ∧ (Z.n hd q).dg i ≤ ![315, 155, 5400] i) :
    (ClaimLayer.bits r.b1 ≤ εL 0 ∧ 1 / 2 ^ 125 ≤ εL 1 ∧ ClaimLayer.bits r.b6 ≤ εL 5 ∧ ClaimLayer.bits r.b7 ≤ εL 6) ∧
    (∀ hd q (i : Fin 3), ((Z.n hd q).dg i : ℝ) / (2 ^ 128 - #((Z.n hd q).D i)) ≤ εL (i + 2)) ∧ ∀ i, 0 ≤ εL i := by
  refine ⟨⟨b.1 ▸ bits_half 119, le_rfl, ClaimLayer.LayerProofs.bits_le b.2.1.ge, b.2.2 ▸ bits_half 111⟩, fun hd q i => ?_,
    fun i => by unfold εL; split <;> positivity⟩
  have a : (#((Z.n hd q).D i) : ℝ) ≤ 1081 := by exact_mod_cast (ax hd q i).1
  refine le_trans (div_le_div₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (ax hd q i).2) (by norm_num) (sub_le_sub_left a _)) ?_
  fin_cases i <;> norm_num [εL]
end LoggedLedger
