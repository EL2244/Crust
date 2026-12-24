import Vrf.Ring.Quantum.Proof.Headline
import Vrf.Ring.Quantum.Proof.HeadlineIdeal
import Vrf.Ring.Quantum.MainSound
/-! # The headline on hashed trees -/
namespace Vrf.Ring
theorem calledQuantum : CalledQuantum := QHonest.calledQuantum_of Top.calledSimSound
theorem calledQuantumAt : CalledQuantumAt := QHonest.calledQuantumAt_of Top.calledSimSound codeBinds
theorem landsIdeal : LandsIdeal := QHonest.landsIdeal
theorem landsSplit : LandsSplit := QHonest.landsSplit
end Vrf.Ring
