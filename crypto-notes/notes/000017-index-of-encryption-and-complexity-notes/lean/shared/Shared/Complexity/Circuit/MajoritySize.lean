import Shared.Complexity.Circuit.Majority
import Shared.Complexity.Math.Log2

/-! A number of votes, of a prescribed order, for which the majority has a small circuit. -/

noncomputable section

namespace Complexity

theorem exists_hasCirc_majority {x : ℕ} (pos : 0 < x) :
    ∃ K, x ≤ K ∧ K ≤ 2 * x ∧ HasCirc (majority (ι := Fin K)) (2 * x * (2 * x + 2) ^ 2) := by
  obtain ⟨j, lower, upper⟩ := exists_lt_two_pow_le pos
  have short : j ≤ 2 * x := Nat.lt_two_pow_self.le.trans upper
  exact ⟨2 ^ j - 1, by omega, by omega,
    (hasCirc_majority j).mono (Nat.mul_le_mul upper (Nat.pow_le_pow_left (by omega) 2))⟩

end Complexity
