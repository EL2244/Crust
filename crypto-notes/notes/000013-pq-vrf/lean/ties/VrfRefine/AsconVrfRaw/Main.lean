import VrfRefine.AsconVrfRaw.Proof.Carry
import VrfRefine.AsconVrf.Main
/-! # The games of ascon-vrf on strings: top theorems -/
namespace VrfRefine.AsconVrfRaw.Main
open AsconVrf
theorem standard : Standard := AsconVrfRaw.standard
theorem counts : Counts := AsconVrfRaw.counts
theorem carries : Carries := carries_of (@AsconVrf.Main.fits.1)
theorem unique : Unique := unique_of carries
theorem allSets : AllSets := allSets_of (@AsconVrf.Main.fits.1)
theorem complete : Complete := complete_of carries
theorem hides : Hides := hides_of carries
theorem carriesAll : CarriesAll := carriesAll_of (@AsconVrf.Main.fits.1)
theorem hidesAll : HidesAll := hidesAll_of carriesAll
end VrfRefine.AsconVrfRaw.Main
