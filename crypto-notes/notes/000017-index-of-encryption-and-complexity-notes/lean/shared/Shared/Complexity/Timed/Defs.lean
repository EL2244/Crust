import Shared.Complexity.Timed.BigO
import Shared.Complexity.Machines.Basic

/-! Running times of Turing machines up to a constant factor, for arguments in which the exponent matters. -/

namespace Complexity

variable {α β : Type*} {i o o' : α → List Bool} {T T' : α → ℕ}

/-- One Turing machine turns the string `i a` into the string `o a` in time `O(T a)`. -/
def InTime (i o : α → List Bool) (T : α → ℕ) : Prop :=
  ∃ (M : TuringMachine) (c : ℕ), ∀ a, M.Outputs (i a) (o a) (c * T a + c)

theorem InTime.mono (h : InTime i o T) (le : BigO T T') : InTime i o T' :=
  let ⟨M, c, out⟩ := h
  let ⟨c', le'⟩ := (le.const_mul c).add (.const c)
  ⟨M, c', fun a => (out a).mono (le' a)⟩

theorem InTime.pull (h : InTime i o T) (φ : β → α) : InTime (fun b => i (φ b)) (fun b => o (φ b)) fun b => T (φ b) :=
  let ⟨M, c, out⟩ := h
  ⟨M, c, fun b => out (φ b)⟩

theorem InTime.congr (h : InTime i o T) (eq : ∀ a, o' a = o a) : InTime i o' T := (funext eq : o' = o) ▸ h

/-- A machine prints at most one bit in a step. -/
theorem InTime.bigO_length (h : InTime i o T) : BigO (fun a => (o a).length) T :=
  let ⟨_, c, out⟩ := h
  ⟨c, fun a => (out a).length_le⟩

end Complexity
