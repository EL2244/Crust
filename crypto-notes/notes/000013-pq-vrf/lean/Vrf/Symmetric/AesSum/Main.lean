import Vrf.Symmetric.AesSum.Proof.Close
import Vrf.Symmetric.AesSum.Witness.Controls
import Vrf.Select.Proof.TieTop
import Vrf.Select.Proof.Tuples
/-! # The AES-sum function -/
namespace Vrf.Symmetric.AesSum
theorem classical : Listing ∧ Listing128 ∧ ListerCalls := ⟨listing, listing128, listerCalls⟩
theorem pseudorandom : Pseudorandom := pseudorandom_of (Select.tuples_of (Select.tuplesAfter_of Select.coreTuples))
theorem quantum : Pseudorandom ∧ Pseudorandom128 ∧ TellerLifts := ⟨pseudorandom, pseudorandom128_of pseudorandom, tellerLifts⟩
namespace Witness
theorem met : IdealPrp ∧ IdealListing ∧ QuantumMet ∧ ClassicalMet := ⟨idealPrp, idealListing, quantumMet, classicalMet⟩
theorem controls : Keyless ∧ Late ∧ AllKeys ∧ Counts ∧ Told := ⟨keyless_wins, late, allKeys, counts, told⟩
end Witness
end Vrf.Symmetric.AesSum
