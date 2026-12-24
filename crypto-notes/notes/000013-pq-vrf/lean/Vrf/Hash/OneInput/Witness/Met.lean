import Vrf.Hash.OneInput.Main
import Vrf.Hash.ChainTree.Witness.Met
/-! # Two accepted proofs exist under a hash with collisions -/
noncomputable section
namespace Vrf.Hash.OneInput.Witness
open Classical Common Vrf.Hash.ChainTree.Witness
/-- Under the constant hash each list of values is accepted, for ten-bit inputs at each height, slot and input. -/
theorem twice (h c m) (x : Fin 2 → Node) : verify (ten h) (M := Id) (fun _ => 0) 0 c m (0, x, List.replicate h 0) ≠ none :=
  fun n => nomatch n.symm.trans ((verify_some (ten h) (fun _ => 0) (pk := 0) (c := c) (m := m) (π := (0, x, List.replicate h 0)) (y := 0)).2
    ⟨List.length_replicate, (0, ![m, m.rev]), rfl, climb_zero (fun _ _ _ _ => rfl) .., rfl⟩)
/-- Under each hash, each ten-bit input has a proof. -/
theorem tenProves (h g seed pk c m) : ∃ π, prove (ten h) (M := Id) g seed pk c m = some π := ⟨_, rfl⟩
end Vrf.Hash.OneInput.Witness
