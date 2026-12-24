import Mathlib

/-!
# The parameters of Theorem 1.1

Both errors of the simulation are set to `1 / E`, where `E = 2 ⌈1 / ε⌉`.
-/

noncomputable section
namespace QuantumOracleQueries

/-- The number `k` of Theorem 6.1(b), if both errors are `1 / E`. -/
def tailExponent (S E : ℕ) : ℕ := S + Nat.clog 2 (16 * E ^ 2)

theorem tailExponent_eq (S E : ℕ) : S + ⌈Real.logb 2 (16 * E / (1 / E))⌉₊ = tailExponent S E := by
  rw [tailExponent, ← Real.natCeil_logb_natCast, div_div_eq_mul_div, div_one, mul_assoc, ← sq]
  push_cast
  rfl

variable {ε : ℝ}

theorem two_errors_le (hε : 0 < ε) : 1 / ((2 * ⌈1 / ε⌉₊ : ℕ) : ℝ) + 1 / (2 * ⌈1 / ε⌉₊ : ℕ) ≤ ε :=
  calc _ = 1 / (⌈1 / ε⌉₊ : ℝ) := by push_cast; ring
    _ ≤ 1 / (1 / ε) := one_div_le_one_div_of_le (by positivity) (Nat.le_ceil _)
    _ = ε := one_div_one_div ε

/-- The bound of Theorem 6.1(b) becomes that of Theorem 1.1. -/
theorem queries_bound (S T : ℕ) (hε : 0 < ε) (small : ε ≤ 1 / 2) :
    (2 ^ 33 * T ^ 6 * tailExponent S (2 * ⌈1 / ε⌉₊) ^ 3 * (2 * ⌈1 / ε⌉₊) ^ 6 : ℕ) ≤
      2 ^ 33 * 11 ^ 3 * 3 ^ 6 * T ^ 6 * (S + Real.logb 2 (1 / ε)) ^ 3 / ε ^ 6 := by
  rw [div_eq_mul_one_div _ (ε ^ 6), ← one_div_pow]
  have large : 2 ≤ 1 / ε := (le_div_iff₀ hε).2 (by linarith)
  generalize 1 / ε = x at large
  have hE : ((2 * ⌈x⌉₊ : ℕ) : ℝ) ≤ 3 * x := by push_cast; linarith [Nat.ceil_lt_add_one (show 0 ≤ x by linarith)]
  have positive : (1 : ℝ) ≤ (2 * ⌈x⌉₊ : ℕ) := by push_cast; linarith [Nat.le_ceil x]
  generalize 2 * ⌈x⌉₊ = E at hE positive
  have hk : (tailExponent S E : ℝ) ≤ 11 * (S + Real.logb 2 x) := by
    have one_le : 1 ≤ Real.logb 2 x := (Real.le_logb_iff_rpow_le one_lt_two (by linarith)).2 (by rwa [Real.rpow_one])
    have square : (16 * E / (1 / E) : ℝ) = 16 * E ^ 2 := by field_simp
    have power : (16 * E ^ 2 : ℝ) ≤ x ^ 10 :=
      calc (16 * E ^ 2 : ℝ) ≤ 16 * (4 * x) ^ 2 := by gcongr; linarith
        _ = 2 ^ 8 * x ^ 2 := by ring
        _ ≤ x ^ 8 * x ^ 2 := by gcongr
        _ = x ^ 10 := by ring
    have logs := (Real.logb_le_logb_of_le one_lt_two (by positivity) power).trans_eq (Real.logb_pow 2 x 10)
    have rounded := Nat.ceil_lt_add_one (Real.logb_nonneg one_lt_two (show (1 : ℝ) ≤ 16 * E ^ 2 by nlinarith only [positive]))
    rw [← tailExponent_eq, square]
    push_cast at logs ⊢
    linarith [S.cast_nonneg (α := ℝ)]
  calc _ = 2 ^ 33 * (T : ℝ) ^ 6 * tailExponent S E ^ 3 * E ^ 6 := by push_cast; ring
    _ ≤ 2 ^ 33 * T ^ 6 * (11 * (S + Real.logb 2 x)) ^ 3 * (3 * x) ^ 6 := by
        have := (Nat.cast_nonneg _).trans hk
        gcongr
    _ = _ := by ring

end QuantumOracleQueries
