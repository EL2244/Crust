import RingLPN.Few.Attempt

/-! # Theorem 7.1: search to decision with few samples -/

namespace RingLPN
open Complexity Filter Few

/-- **Theorem 7.1.** -/
theorem few_samples : FewSamples := fun c => by
  refine ⟨(4000 * c + 8001) * (4 * c + 11), Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _),
    searchToDecision_of_attempt (attempt_succeeds c) (attempt_implementable c) (by unfold Guess parts; ptime) (by ptime)
      (by ptime) (.of_forall fun n ℓ _ => ⟨Nat.le_add_left .., by simp⟩) (by unfold parts lg; growth) ?_⟩
  filter_upwards [show ∀ᶠ n : ℕ in atTop, 1 ≤ lg n by unfold lg; growth] with n log
  push_cast
  linarith [parts_le c log, mul_le_mul_of_nonneg_right (parts_le c log) (Nat.cast_nonneg c)]

end RingLPN
