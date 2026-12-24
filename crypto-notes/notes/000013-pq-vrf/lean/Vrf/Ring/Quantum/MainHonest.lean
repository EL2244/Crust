import Vrf.Ring.Quantum.Proof.HonestForge
/-! # Parts 3 and 4 against quantum queries hold -/
namespace Vrf.Ring
theorem qBlinds : QBlinds := QHonest.qBlinds
theorem qForge : QForge := QHonest.qForge
theorem honestLifts : HonestLifts ∧ HonestMarks := ⟨QHonest.honestLifts, QHonest.honestMarks⟩
theorem honestBound : HonestBound := QHonest.honestBound
end Vrf.Ring
