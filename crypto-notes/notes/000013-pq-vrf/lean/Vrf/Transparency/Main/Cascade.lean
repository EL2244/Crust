import Vrf.Transparency.Proof.Cascade.Stays
import Vrf.Transparency.Proof.Cascade.Simulated
import Vrf.Transparency.Proof.Cascade.SimCounts
/-! # The cascade -/
namespace Vrf.Transparency.Cascade
theorem stays : Stays := stays_proof
theorem privacy : Privacy := privacy_proof
theorem counts : Counts := counts_proof
theorem simulation : Simulated := simulated_proof
theorem simulatorCounts : SimulatorCounts := simulatorCounts_proof
theorem foretellerCounts : ForetellerCounts := foretellerCounts_proof
end Vrf.Transparency.Cascade
