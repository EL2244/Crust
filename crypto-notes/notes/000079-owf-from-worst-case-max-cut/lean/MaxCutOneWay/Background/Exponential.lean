import MaxCutOneWay.Background.Costs
import MaxCutOneWay.Definitions.Hardness

/-!
# The scale `n = 2 ^ N`

For cuts, costs are powers of `2 ^ N`, and every polynomial in `N` counts as `n ^ o(1)`. Opening the namespace
`Exponential` selects this scale.
-/

noncomputable section
namespace MaxCutOneWay
open MerklePuzzles Filter

theorem exponential_pos (a : ℝ) (N : ℕ) : 0 < exponential a N := Real.rpow_pos_of_pos two_pos _

theorem exponential_mono {a b : ℝ} (le : a ≤ b) (N : ℕ) : exponential a N ≤ exponential b N :=
  Real.rpow_le_rpow_of_exponent_le one_le_two (mul_le_mul_of_nonneg_right le N.cast_nonneg)

theorem exponential_add (a b : ℝ) (N : ℕ) : exponential (a + b) N = exponential a N * exponential b N := by
  simp only [exponential, add_mul, Real.rpow_add two_pos]

theorem exponential_neg (a : ℝ) (N : ℕ) : exponential (-a) N = 1 / exponential a N := by
  simp only [exponential, neg_mul, Real.rpow_neg zero_le_two, one_div]

/-- A rational multiple is rounded down by one division. -/
theorem floor_cast_mul {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorSemiring K] {σ : ℚ}
    (nonneg : 0 ≤ σ) (n : ℕ) : ⌊(σ * n : K)⌋₊ = σ.num.toNat * n / σ.den := by
  obtain ⟨k, numerator⟩ := Int.eq_ofNat_of_zero_le (Rat.num_nonneg.2 nonneg)
  rw [← Nat.floor_div_eq_div (K := K), Rat.cast_def, numerator]
  simp [div_mul_eq_mul_div]

theorem floor_rat_mul {σ : ℚ} (nonneg : 0 ≤ σ) (n : ℕ) : ⌊σ * n⌋₊ = σ.num.toNat * n / σ.den :=
  floor_cast_mul (K := ℚ) nonneg n

/-- Rounding the exponent down loses at most a factor of two. -/
theorem two_pow_floor_near {σ : ℚ} (nonneg : 0 ≤ σ) (n : ℕ) :
    ((2 ^ ⌊σ * n⌋₊ : ℕ) : ℝ) ≤ exponential σ n ∧ exponential σ n ≤ 2 * ((2 ^ ⌊σ * n⌋₊ : ℕ) : ℝ) := by
  have lower : (⌊σ * n⌋₊ : ℝ) ≤ σ * n := by exact_mod_cast Nat.floor_le (mul_nonneg nonneg n.cast_nonneg)
  have upper : (σ : ℝ) * n ≤ (⌊σ * n⌋₊ + 1 : ℕ) := by exact_mod_cast (Nat.lt_floor_add_one (σ * n)).le
  rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_succ', ← Real.rpow_natCast, ← Real.rpow_natCast]
  exact ⟨Real.rpow_le_rpow_of_exponent_le one_le_two lower, Real.rpow_le_rpow_of_exponent_le one_le_two upper⟩

theorem param_floor_mul [Scale] [Model] {σ : ℚ} (nonneg : 0 ≤ σ) (m : ℕ → ℕ) [Param m] : Param fun N => ⌊σ * m N⌋₊ :=
  .of_eq (fun N => σ.num.toNat * m N / σ.den) fun N => (floor_rat_mul nonneg (m N)).symm

namespace Exponential
attribute [scoped instance] Scale.exponential

theorem logScale_eq (N : ℕ) : logScale N = N + 1 := congrArg (· + 1) (Nat.log_pow one_lt_two N)

theorem scale_rpow (a : ℝ) (N : ℕ) : (scale N : ℝ) ^ a = exponential a N := by
  rw [exponential, mul_comm, Real.rpow_mul zero_le_two, Real.rpow_natCast, show scale N = 2 ^ N from rfl,
    Nat.cast_pow, Nat.cast_ofNat]

scoped instance small_length : Small fun N => N := .of_le logScale fun N => (logScale_eq N).ge.trans' N.le_succ

theorem grows_two_pow : Grows (fun N => 2 ^ N) 1 := Grows.scale

end Exponential
end MaxCutOneWay
