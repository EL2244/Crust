import OneWayActions.Vectors.Translations
import OneWayActions.OneOracle.Games

/-!
# The exponent 1/300

A circuit of size `2 ^ (n / 300)` sees about `n / 3` parities of a vector, still considerably fewer than the `n / 2` bits of
the secret. The paper calculates this exponent for a sparse set of lengths (Theorem 5.1). Our towers have a level for every
number of bits, and so it holds at all large lengths.
-/

noncomputable section
namespace OneWayActions.Vectors
open Filter

/-- The hardness in Theorems 1.1 and 5.1. -/
def hardness (n : ℕ) : ℝ := 2 ^ (n / 300 : ℝ)

theorem hardness_pos (n : ℕ) : 0 < hardness n := Real.rpow_pos_of_pos two_pos _

theorem hardness_le (n : ℕ) : hardness n ≤ 2 ^ (n / 300 + 1) := by
  rw [← Real.rpow_natCast]
  refine Real.rpow_le_rpow_of_exponent_le one_le_two ((div_le_iff₀ (by norm_num)).2 ?_)
  exact_mod_cast show n ≤ (n / 300 + 1) * 300 by omega

theorem resists : towers.Resists hardness where
  superpolynomial c := by unfold hardness; growth
  high := (eventually_ge_atTop 2000).mono fun n large =>
    calc hardness n ^ 101 ≤ (2 ^ (n / 300 + 1)) ^ 101 := pow_le_pow_left₀ (hardness_pos n).le (hardness_le n) _
      _ ≤ 2 ^ (2 * n / 5) := by rw [← pow_mul]; exact pow_le_pow_right₀ one_le_two (by omega)

theorem eventually_two_mul_hardness_le : ∀ᶠ n in atTop, 2 * hardness n ≤ 2 ^ (n / 10) :=
  (eventually_ge_atTop 100).mono fun n large =>
    calc 2 * hardness n ≤ 2 ^ (n / 300 + 1 + 1) := by rw [pow_succ]; linarith [hardness_le n]
      _ ≤ _ := pow_le_pow_right₀ one_le_two (by omega)

end OneWayActions.Vectors
