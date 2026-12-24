import Vrf.Transparency.Proof.Histories.Pointers
/-! # The prefix tree, agreement under rotatable permutations, and pointers -/
namespace Vrf.Transparency
theorem Merkle.one_root : Merkle.OneRoot := Merkle.one_root_proof
theorem Merkle.complete : Merkle.Complete := Merkle.complete_proof
theorem Merkle.binds : Merkle.Binds := Merkle.binds_proof
theorem Agreement.one_answer : Agreement.OneAnswer := Agreement.one_answer_proof
theorem Agreement.stays : Agreement.Stays := Agreement.stays_proof
theorem Agreement.one_to_one : Agreement.OneToOne := Agreement.one_to_one_proof
theorem Pointers.snapshot : Pointers.Snapshot := Pointers.snapshot_proof
theorem Pointers.labelled : Pointers.Labelled := Pointers.labelled_proof
end Vrf.Transparency
