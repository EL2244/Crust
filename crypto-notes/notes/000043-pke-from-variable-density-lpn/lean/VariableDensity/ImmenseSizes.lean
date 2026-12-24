import Shared.LinearAlgebra.Numerical
import VariableDensity.Statements

/-! # How large `N` has to be (end of Section 3.3)

Security beyond the running time needs `s / log³ s > 40000`, and this forces `s > 2 ^ 30`. -/

noncomputable section
namespace VariableDensity

theorem le_mul_lg_cube {s : ℝ} (above : 3 / 2 ≤ s) (below : s ≤ 2 ^ 30) : s ≤ 40000 * lg s ^ 3 := by
  have pos : 0 < s := by linarith
  have between : lg s ∈ Set.Icc (1 / 2) 30 :=
    ⟨le_trans (by numerical) (Real.logb_two_le_logb_two (by norm_num) above),
      by exact_mod_cast (Real.logb_le_iff_le_pow one_lt_two pos).2 below⟩
  have bound (u : ℝ) (between : u ∈ Set.Icc (1 / 2) 30) : (2 : ℝ) ^ u ≤ 40000 * u ^ 3 := by numerical [between]
  exact (Real.two_rpow_logb pos).ge.trans (bound _ between)

theorem only_at_immense_sizes : OnlyAtImmenseSizes := by
  intro N w D L admissible security beyond
  have needed : 8 * lg N < (1 / 5) ^ 2 * lg N ^ 2 / (200 * lg (lg N) ^ 3) :=
    lt_of_lt_of_le (by linarith) admissible.width.2
  have three : 3 ≤ N := by
    by_contra! tiny
    interval_cases N <;> norm_num [lg] at needed
  have above : 3 / 2 ≤ lg N := le_trans (by numerical) (Real.logb_two_le_logb_two three_pos (by exact_mod_cast three))
  have lg_pos : 0 < lg (lg N) := Real.logb_pos one_lt_two (by linarith)
  rw [lt_div_iff₀ (by positivity)] at needed
  by_contra! below
  nlinarith only [needed, above, le_mul_lg_cube above below]

end VariableDensity
