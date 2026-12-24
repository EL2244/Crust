import CircuitFiles.Programs
/-! The test of keyed BLAKE3 calls reads at most 2,048 words, and the height 4 of its tree holds them. -/
namespace StepInputs.StepBounds
theorem tree_height {lo z k m a x n f} (u : n ≤ 2 ^ a) : ∀ h, a ≤ h → trN lo z k m h x n f = trN lo z k m a x n f := fun h l => by
  induction l with
  | refl => rfl
  | step l ih => have := Nat.pow_le_pow_right (show 0 < 2 by decide) l; rw [trN, if_pos (by omega), ih]
theorem xof_height (lo z k) (l : List ℕ) {h} (u : 4 ≤ h) : let m := l.take 2048
    trN lo z k m h 0 ((m.length + 127) / 128) true = trN lo z k m 4 0 ((m.length + 127) / 128) true :=
  tree_height (by simp; omega) h u
end StepInputs.StepBounds
