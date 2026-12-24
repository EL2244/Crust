import VrfRefine.AsconVrf.Proof.GamesCarry
import VrfRefine.AsconVrf.Proof.GamesSets
import VrfRefine.AsconVrf.Proof.GamesUsers
import VrfRefine.AsconVrf.Proof.GamesRight
import VrfRefine.AsconVrf.Proof.Check
import VrfRefine.AsconVrf.Proof.Prove
/-! # The games with the crate's calls -/
namespace VrfRefine.AsconVrf
theorem reaches : Reaches := @reaches_of @generates
theorem fits : Fits := @fits_of @verifies @generates @evaluates @proves
theorem carries : Carries := carries_of @fits
theorem unique : Unique := unique_of carries
theorem accepts : Accepts := @accepts_of @verifies @generates @evaluates @proves
theorem complete : Complete := complete_of carries
theorem hides : Hides := hides_of carries
theorem fitsAll : FitsAll := fitsAll_of @fits @reaches
theorem carriesAll : CarriesAll := carriesAll_of fitsAll
theorem hidesAll : HidesAll := hidesAll_of carriesAll
theorem sameCalls : SameCalls := sameCalls_of @generates @evaluates
end VrfRefine.AsconVrf
