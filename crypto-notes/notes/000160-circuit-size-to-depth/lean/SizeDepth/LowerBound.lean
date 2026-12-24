import SizeDepth.Speedup
import SizeDepth.LowerBound.Reduction
import Shared.Complexity.Timed.Hierarchy
import Shared.LinearAlgebra.Logb

/-!
# The lower bound for multitape machines

Section 9. By the speedup, any computation of somewhat fewer than `n^(4/3)` steps is a game of `n` steps, and so an instance of
QBF of length about `n`. A fast algorithm for QBF would speed up all these computations, against the time hierarchy theorem.
-/

namespace SizeDepth

open Complexity Shared

/-- Every deterministic time below `n^(4/3)` by a power is contained in alternating linear time. -/
theorem DTIME_subset_ATIME_linear {a : ℝ} (pos : 0 ≤ a) (lt : a < 4 / 3) : DTIME (power a) ⊆ ATIME fun n => n := by
  obtain ⟨b, ab, lt⟩ := exists_between lt
  obtain ⟨t, quick, above, below⟩ := exists_between_powers pos ab
  have two (n) : 2 ≤ t n := (Nat.le_add_left ..).trans (above n)
  have game : ExponentAtMost (fun n => ⌈(t n : ℝ) ^ (3 / 4 : ℝ) * Real.logb 2 (t n) ^ 4⌉₊) (3 / 4 * b) := by
    refine ((below.ceil_rpow (by linarith) (by norm_num)).mul_small ((below.log.add_const le_rfl 1).pow_small 4)).of_le
      fun n => Nat.ceil_le.2 ?_
    have : 0 ≤ Real.logb 2 (t n) := Real.logb_nonneg one_lt_two (Nat.one_le_cast.2 (Nat.le_of_succ_le (two n)))
    push_cast
    gcongr
    exacts [Nat.le_ceil _, (Real.logb_lt_natLog_two_add_one _).le]
  exact ((DTIME_subset_of_bigO (.of_le fun n => (Nat.le_add_right ..).trans (above n))).trans
    (alternating_speedup t two (constructibleIn_of_btime quick fun _ => Nat.le_add_right ..))).trans
    (ATIME_subset_of_bigO (BigO.rfl.add (by simpa using game.bigO (b := 1) (by linarith))))

/-- **Theorem 1.3 (a).** -/
theorem alternating_linear_time : AlternatingLinearTime := fun ε pos small =>
  ssubset_of_ssubset_of_subset (time_hierarchy_rpow (b := 4 / 3 - ε / 2) (by linarith) (by linarith))
    (DTIME_subset_ATIME_linear (by linarith) (by linarith))

/-- The lower bound, for every language that is right on closed formulas. -/
theorem AgreesWithQBF.not_mem_DTIME {Q : Lang} (hQ : AgreesWithQBF Q) {ε : ℝ} (pos : 0 < ε) (small : ε < 1 / 3) :
    Q ∉ DTIME (power (4 / 3 - ε)) := fun fast => by
  refine (alternating_linear_time (ε / 2) (by linarith) (by linarith)).2 fun L hL => ?_
  obtain ⟨f, reduces, prints⟩ := hQ.reduces (b := 1 + ε / 4)
    (ATIME_subset_of_bigO (.of_le (le_power le_rfl)) hL) le_rfl (by linarith)
  obtain ⟨c, short⟩ := prints.bigO_length
  rw [← Set.ext (a := f ⁻¹' Q) reduces]
  exact (prints.mono (.of_le fun _ => power_le_power (by linarith) (by linarith) _)).preimage_mem_DTIME
    (S := fun n => c * power (1 + ε / 4) n + c) short
    (((exponentAtMost_power (by linarith)).const_mul c).add_const (by linarith) c) (by linarith) fast (by linarith)
    (by nlinarith)

/-- **Theorem 1.3 (b).** -/
theorem qbf_lower_bound : QBFLowerBound := fun _ => AgreesWithQBF.not_mem_DTIME fun _ _ => .rfl

end SizeDepth
