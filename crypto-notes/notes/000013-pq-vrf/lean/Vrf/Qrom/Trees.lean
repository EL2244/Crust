import Vrf.Qrom.Proof.Normal.TreesTop
import Vrf.Qrom.Proof.Normal.Relays
import Vrf.Vole.QuantumHide.Main
/-! # Requests in superposition, with proofs on a hash tree -/
namespace Vrf.Qrom.Normal
theorem trees : Trees.Nearby ∧ Trees.Ideal ∧ Trees.Simulated ∧ Trees.Page :=
  ⟨Trees.nearby_holds, Trees.ideal, Trees.simulated Vole.wholeRuns, Trees.page Vole.wholeRuns⟩
theorem relays : SuperposedCounts ∧ NarrowLifts ∧ LoweredLifts := ⟨superposedCounts, narrowLifts, loweredLifts⟩
end Vrf.Qrom.Normal
