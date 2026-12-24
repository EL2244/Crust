import CostOfPrivacy.TwoParties
import CostOfPrivacy.ManyParties
import CostOfPrivacy.ThreeParties
import CostOfPrivacy.TwoMessages
import CostOfPrivacy.ManyMessages
import CostOfPrivacy.Protocols.RandomOTs
import CostOfPrivacy.Protocols.InnerProduct
import CostOfPrivacy.Protocols.Beaver
import CostOfPrivacy.Protocols.Circuits
import CostOfPrivacy.Protocols.OneTimeTable
import CostOfPrivacy.Protocols.ThreeParties
import CostOfPrivacy.Protocols.Threshold
import CostOfPrivacy.Protocols.WeakPrivacy

/-!
# A cheap private protocol would compress its function

The first five imports prove the five lower bounds, and the rest construct protocols. One statement needs both.
-/

namespace CostOfPrivacy

/-- Calls to an ideal OT can be run on random OTs, so the bound for random OTs holds for them too. -/
theorem ot_calls_bound : OTCallsBound :=
  AlmostAll₂.mono ot_bound <| .of_forall fun _ _ bound m calls => bound m calls.twoPartyComputable

end CostOfPrivacy
