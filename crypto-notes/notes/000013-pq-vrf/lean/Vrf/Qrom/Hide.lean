import Vrf.Qrom.Proof.Hide.Given
import Vrf.Qrom.Proof.Hide.Cells
import Vrf.Qrom.Counted
/-! # The hiding lemma and close samples hold -/
namespace Vrf.Qrom
theorem hides : Hide ∧ HideTables ∧ StillTabled := ⟨hide, hideTables, stillTabled⟩
theorem hidden : Unread ∧ Given ∧ Cells := ⟨unread, given, cells⟩
theorem closeSamples : CloseSamples := closeSamples_of hide cells
end Vrf.Qrom
