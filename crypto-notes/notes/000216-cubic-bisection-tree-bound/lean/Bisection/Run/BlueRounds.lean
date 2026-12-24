import Bisection.Run.Checks

/-! # The kernel runs the first 52 rounds for blue -/

namespace Bisection.Certificate

set_option maxHeartbeats 0 in
theorem blue_rounds : ∀ n < 52, checkRound false n := by
  simp only [Nat.forall_lt_succ_right]
  and_intros <;> decide +kernel

end Bisection.Certificate
