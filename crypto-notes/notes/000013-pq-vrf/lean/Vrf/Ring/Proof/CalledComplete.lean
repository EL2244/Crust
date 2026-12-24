import Vrf.Ring.Proof.Called
import Vrf.Ring.Proof.BlocksComplete
import Vrf.Ring.Proof.SharedComplete
/-! # Completeness of the Ascon ring VRF on the code's calls -/
namespace Vrf.Ring
theorem calledComplete : CalledComplete := fun S ℓ X M _ W₀ u hG hβ =>
  recutComplete _ _ _ _ _ _ (S.coded ℓ X M W₀) _ _ S.stall (S.blocks_exact ℓ X M u) (S.tag_plain ℓ X M W₀)
    ((asconComplete S X M hG hβ).2 ℓ)
end Vrf.Ring
