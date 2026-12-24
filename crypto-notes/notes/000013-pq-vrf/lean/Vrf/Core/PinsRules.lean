import Vrf.Core.Proof.PinsRules
/-! # Pins at every scheme: the theorems -/
namespace Vrf.Core
open Pins
theorem pinsTagSteps : TagForm ∧ OwnerSteps ∧ DeskSteps ∧ DeskGoals ∧ TagGaps := ⟨tagForm, ownerSteps, deskSteps, deskGoals, tagGaps⟩
theorem pinsRingSteps : RingSteps ∧ RingGoals ∧ Messages ∧ BlindSteps ∧ BlindStill :=
  ⟨ringSteps, ringGoals, messages, blindSteps, blindStill⟩
theorem pinsMemberSteps : MemberSteps ∧ Budgets ∧ MemberGoals := ⟨memberSteps, budgets, memberGoals⟩
theorem pinsOnce : Once := once
end Vrf.Core
