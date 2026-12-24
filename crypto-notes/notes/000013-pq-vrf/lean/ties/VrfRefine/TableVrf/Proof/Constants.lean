import VrfRefine.TableVrf.Statement.Constants
/-! The values of the constants. -/
namespace VrfRefine.TableVrf
open Aeneas Aeneas.Std Result table_vrf
theorem constants : Constants := by
  refine ⟨?_, ?_, ?_, by simp [global_simps], ?_, by simp [global_simps]⟩
  · unfold types.SLOTS; step*
  · unfold table.PublicKey.BYTES table.HALF_BYTES node.NodeU32.BYTES; step*
  · unfold table.Proof.BYTES table.HEIGHT table.HALF_BYTES node.NodeU32.BYTES; step*
  · unfold chain_tree.Proof.BYTES chains.Opening.size chain_tree.HEIGHT node.NodeU32.BYTES; step*
end VrfRefine.TableVrf
