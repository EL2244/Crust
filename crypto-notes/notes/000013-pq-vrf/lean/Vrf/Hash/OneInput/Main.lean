import Vrf.Hash.OneInput.Proof.Correct
import Vrf.Hash.OneInput.Proof.Bias
import Vrf.Hash.OneInput.Proof.Messages
/-! # The one-input VRF: the theorems -/
namespace Vrf.Hash.OneInput
theorem correct : Sound ∧ Gap ∧ Gaps ∧ Numbers ∧ Encoded := ⟨sound, gap, gaps, numbers, encoded⟩
theorem anyKey : Extract ∧ Unique ∧ Unbiased := ⟨extract, unique, unbiased⟩
theorem secrecy : Secret ∧ Pseudorandom ∧ Unpredictable ∧ Level ∧ Drawn ∧ NeedsCounter :=
  ⟨secret, pseudorandom, unpredictable, level, drawn, needsCounter⟩
theorem onSlots : Messages ∧ SlotLevel ∧ MessagesBind := ⟨messages, slotLevel, messagesBind⟩
end Vrf.Hash.OneInput
