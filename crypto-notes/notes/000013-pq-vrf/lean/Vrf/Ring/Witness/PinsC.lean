import Vrf.Ring.Proof.FiguresCode
import Vrf.Ring.Proof.Called
import Vrf.Ring.Proof.SharedAscon
noncomputable section
namespace Vrf.Ring.Witness
open Common Classical Vrf.Ideal Vrf.Vole
/-- Pin: the tag of a proof is the answer at `grind`. -/
theorem tag_pin (S : Setup) (ℓ : S.Lanes) (X M : Type) [Fintype X] (W₀ s π) :
    S.tag ℓ X M W₀ s π = (S.ground X M s π).via (S.digests ℓ X M).run := rfl
end Vrf.Ring.Witness
