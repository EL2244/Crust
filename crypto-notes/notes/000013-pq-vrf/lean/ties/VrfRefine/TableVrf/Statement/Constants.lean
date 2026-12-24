import VrfRust.TableVrf.Funs
/-! # The crate's public constants -/
namespace VrfRefine.TableVrf
open Aeneas Aeneas.Std Result table_vrf
/-- The number of slots, and the lengths in bytes of keys and proofs. -/
def Constants : Prop :=
  types.SLOTS ⦃ n => n.val = 2 ^ 20 ⦄ ∧
  table.PublicKey.BYTES ⦃ n => n.val = 48 ⦄ ∧ table.Proof.BYTES ⦃ n => n.val = 656 ⦄ ∧
  chain_tree.PublicKey.BYTES.val = 32 ∧ chain_tree.Proof.BYTES ⦃ n => n.val = 352 ⦄ ∧
  lottery.verifier.PublicKey.BYTES.val = 32
end VrfRefine.TableVrf
