import Vrf.Qrom.Statement.Modes
import Vrf.Qrom.Proof.Counted.Reads
import Vrf.Select.Proof.TieTop
import Vrf.Select.Proof.Tuples
/-! # The selection lemma in the form that the modes use -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Vrf.Qrom.Modes
open Classical Common Quantum Vrf.Core Function
open scoped ENNReal
theorem select : Select := fun Z G Hv RG _ _ _ t X B q d h hB =>
  Vrf.Select.tuplesPlain_of (Vrf.Select.tuplesAfter_of Vrf.Select.coreTuples) Z Hv G RG _ t X B q d h (fun _ => rfl)
    ⟨hB.1, fun i => (caps_mark (hB.2 i) fun _ _ => rfl).mono (fun _ u => .of_plain u fun _ _ => rfl) le_rfl le_rfl le_rfl⟩

end Vrf.Qrom.Modes
