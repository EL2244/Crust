import Bisection.Run.Checks

/-! # The kernel runs the first 52 rounds for red -/

namespace Bisection.Certificate

set_option maxHeartbeats 0 in
theorem red_rounds : ∀ n < 52, checkRound true n := by
  simp only [Nat.forall_lt_succ_right]
  and_intros <;> decide +kernel

end Bisection.Certificate
