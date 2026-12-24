import Vrf.Qrom.Proof.Rerand.Page
/-! # Rerandomisation holds -/
namespace Vrf.Qrom.Rerand
theorem main : Claim := ⟨fun _ _ _ _ _ => loss_le_work, classical, superposed, lifted, usual, module, pageClaim⟩
end Vrf.Qrom.Rerand
