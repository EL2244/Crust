import Vrf.Qrom.Proof.Damp.Top
import Vrf.Qrom.Proof.Damp.WitMoving
/-! # Damping: the theorems -/
namespace Vrf.Qrom.Damp
theorem main : Claim := ⟨grid_holds, counts, damping, differs, sound, hits, functions, anyGroup, sizes, messages⟩
theorem witnesses : Witness.Claim := Witness.witnesses
end Vrf.Qrom.Damp
