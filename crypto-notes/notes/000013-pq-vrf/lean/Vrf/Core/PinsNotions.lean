import Vrf.Core.Proof.PinsNotions
/-! # Pins on the notions that the laws name: the theorems -/
namespace Vrf.Core
open Pins
theorem pinsNotions : Agrees ∧ Meanings ∧ Spending ∧ Costing ∧ Routines ∧ Requests ∧ Refuses ∧ Values ∧ Passing ∧ Rounding :=
  ⟨agrees, meanings, spending, costing, routines, requests, refuses, values, passing, rounding⟩
theorem controlsMore : NeedsMore ∧ NeedsPremises ∧ NeedsWork := ⟨needsMore, needsPremises, needsWork⟩
end Vrf.Core
