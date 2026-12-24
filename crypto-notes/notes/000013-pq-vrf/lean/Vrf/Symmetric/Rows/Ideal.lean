import Vrf.Symmetric.Rows.Proof.Ideal
import Vrf.Symmetric.Rows.Proof.Owners
/-! # From the real primitive to an ideal one -/
namespace Vrf.Symmetric.Rows
theorem idealBridges : ModeBridge ∧ ShortBridge ∧ SumAesSecret := ⟨modeBridge, shortBridge, sumAesSecret⟩
theorem namedOwners : Owners := owners
end Vrf.Symmetric.Rows
