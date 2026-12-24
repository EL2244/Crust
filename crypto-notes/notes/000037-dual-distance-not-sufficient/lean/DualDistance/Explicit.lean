import DualDistance.Explicit.Algorithm
import DualDistance.Explicit.Family
import DualDistance.Explicit.ShortCheck
import DualDistance.Explicit.Test

/-!
# The explicit system

Theorem 1.1. The addition table of a fixed field is unrolled into the system of cosets of a group of matrices.

* `Cosets` and `Group` build the system.
* `Girth` shows that it has no short cycle. Then `Moore` and `IncidenceGraph` give its dual distance and expansion, and
  `Family` states these in terms of `N`. `ShortCheck` shows that the dual distance is not linear.
* `Plane` finds the multipliers of the table, `Multipliers` lifts them, and `Test` shows that they form a good rank
  test.
* `Algorithm` computes the system and the test in polynomial time.
-/

namespace DualDistance
open Explicit

/-- **Theorem 1.1.** -/
theorem easy_with_large_dual_distance : EasyWithLargeDualDistance := by
  intro η hη
  -- Fix a power of two `r ≥ 32` with `η < 3/16 - 4/r`, and the field with `r²` elements.
  obtain ⟨r₀, hr₀⟩ := exists_nat_gt (4 / (3 / 16 - η))
  obtain ⟨r, hr, F, _, _, _⟩ := exists_squareField (max r₀ 32)
  obtain ⟨large, hr⟩ := max_le_iff.1 hr
  have room : η < 3 / 16 - 4 / r :=
    lt_sub_comm.1 ((div_lt_comm₀ (sub_pos.2 hη) (by positivity)).1 (hr₀.trans_le (Nat.cast_le.2 large)))
  -- Unroll its addition table.
  obtain ⟨S, explicit, without_advice⟩ := exists_explicit F r
  -- The functions of low weight are a rank test, and a uniform word has nearly full rank.
  have test (n) := isRankTest (S n) hr
  have separates {τ : ℝ} (hτ : τ ≤ 3 / 16 - 4 / r) :=
    separates_of_isRankTest test (by positivity) fun n => pr_syndromeRank_le (S n) hr hτ
  have byRank := (separates room.le).easyByRank test
  exact ⟨_, explicit, sparse S, polynomialDualDistance S, byRank.easy, byRank,
    without_advice _ _ test (separates le_rfl) η room, N_lt_M S, fun _ => polynomiallyExpanding S⟩

end DualDistance
