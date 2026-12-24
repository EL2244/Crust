import RamLinearTime.Definitions
import Shared.Complexity.WordRAM.Basic

/-! # A program that gives a verdict accepts or rejects -/

namespace RamLinearTime

open Complexity.WordRAM

variable {p : Program} {w t : ℕ} {x r : List ℕ} {P : Prop}

theorem outputs_one_iff (h : p.Outputs w x r (verdict P) t) : p.Outputs w x r [1] t ↔ P :=
  ⟨fun one => by simpa [verdict] using h.unique one, fun yes => by rwa [verdict, ite_eq_left yes] at h⟩

theorem outputs_one_or_zero (h : p.Outputs w x r (verdict P) t) : p.Outputs w x r [1] t ∨ p.Outputs w x r [0] t := by
  unfold verdict at h
  split_ifs at h
  exacts [.inl h, .inr h]

end RamLinearTime
