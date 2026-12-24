import Vrf.Qrom.Witness.Hide
/-! # Witness and control for points hidden given a view -/
noncomputable section
namespace Vrf.Qrom.Witness
open Classical Common
open scoped ENNReal

/-- One table marks a drawn point among eight, and the other marks none. With an empty view the premise of HideTables
holds at 1/8, and one call gains 1/8. With the draw as view it needs ε at least 1. -/
def Viewed : Prop := let ω := unif (Fin 8); let tab (w x : Fin 8) := decide (x = w)
  (∀ (k : Unit) z, mean ω (fun w => ind (() = k ∧ tab w z ≠ false)) ≤ .ofReal (1 / 8) * mean ω fun _ => ind (() = k)) ∧
  wins (V := fun _ => Bool) ω tab (call 0) (fun _ y => y) = 1 / 8 ∧
  wins (V := fun _ => Bool) ω (fun _ (_ : Fin 8) => false) (call 0) (fun _ y => y) = 0 ∧
  ∀ ε : ℝ≥0∞, (∀ k z, mean ω (fun w => ind (w = k ∧ tab w z ≠ false)) ≤ ε * mean ω fun w => ind (w = k)) → 1 ≤ ε
theorem viewed : Viewed := by
  refine ⟨fun k z => ?_, ?_, ?_, fun ε h => ?_⟩
  · simpa using (eighth' z).le
  · simp only [wins, call, fixed, mean_pure, decide_eq_true_eq, eighth']; norm_num
  · simp [wins, call, fixed]
  · have := h 0 0
    simp only [ne_eq, decide_eq_false_iff_not, not_not, eq_comm (a := (0 : Fin 8)), and_self, eighth] at this
    exact (ENNReal.mul_le_mul_iff_left (by simp) ENNReal.ofReal_ne_top).1 ((one_mul _).trans_le this)
end Vrf.Qrom.Witness
