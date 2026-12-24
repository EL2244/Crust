import Vrf.Qrom.Proof.Samples.Forms
import Vrf.Qrom.Proof.Samples.Top
import Vrf.Qrom.Proof.Samples.Cached
import Vrf.Qrom.Proof.Samples.WitnessPins
/-! # Quadratically many samples: the theorems -/
namespace Vrf.Qrom.Samples
theorem main : Claim := claim_of forms
theorem cached : Cached := cached_holds
theorem witnesses : Witness.Claim := Witness.claim
theorem pins : Witness.Pinned := Witness.pinned
end Vrf.Qrom.Samples
