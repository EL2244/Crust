import Vrf.Qrom.Proof.Normal.BothHashes
/-! # Part (a) of the normal form with (d), and (d) for requests in superposition -/
namespace Vrf.Qrom.Normal
theorem joins : Sinks ∧ SinksChecks ∧ BothHashes ∧ WeakOutside := ⟨sinks, sinksChecks, bothHashes, weakOutside⟩
end Vrf.Qrom.Normal
