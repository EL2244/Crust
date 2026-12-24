import VrfRefine.AsconRingRaw.Proof.Owner
import VrfRefine.AsconRing.Proof.Games
/-! # The games of ascon-ring-vrf with one random oracle: top theorems -/
namespace VrfRefine.AsconRingRaw
theorem raw_carries : Carries := carries_of AsconRing.single
theorem raw_counts : Counts := counts
theorem raw_anyKey : AnyKey := anyKey_of AsconRing.single
theorem raw_unbiased : Unbiased := unbiased_of AsconRing.single
theorem raw_honest : Honest := honest_of AsconRing.single
theorem raw_secret : Secret := secret_of AsconRing.single
end VrfRefine.AsconRingRaw
