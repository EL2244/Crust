import Bisection.Run.Segments

/-! # The kernel checks the segments for red -/

namespace Bisection.Certificate

-- One computation at a time, to save memory.
set_option Elab.async false
set_option maxHeartbeats 0

theorem red_corners : ∀ i < 10, checkCorner true i := by
  simp only [Nat.forall_lt_succ_right]
  and_intros <;> decide +kernel

theorem red_middles : ∀ i < 9, checkMiddle true i := by
  simp only [Nat.forall_lt_succ_right]
  and_intros <;> decide +kernel

end Bisection.Certificate
