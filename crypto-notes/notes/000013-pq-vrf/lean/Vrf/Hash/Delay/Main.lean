import Vrf.Hash.Delay.Proof.Simulated
import Vrf.Hash.Delay.Proof.Bounds
import Vrf.Qrom.Hide
/-! # Delayed programming: the theorems -/
namespace Vrf.Hash.Delay
theorem delays : Delays := delays_of Qrom.hide
theorem delaysOn : DelaysOn := delaysOn_of Qrom.hide
theorem delay : Claim := ⟨delays, delaysOn, unseen, computes, ties⟩
theorem simulates : PlaysAll ∧ Simulated ∧ SimulatedOn := ⟨playsAll, simulated_of delays, simulatedOn_of delaysOn⟩
end Vrf.Hash.Delay
