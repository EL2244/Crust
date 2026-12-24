import Vrf.Hash.SelfSalt.Proof.Top
import Vrf.Hash.SelfSalt.Proof.Correct
import Vrf.Hash.SelfSalt.Proof.Alone
import Vrf.Hash.SelfSalt.Witness.Served
import Vrf.Hash.SelfSalt.Witness.Broken
/-! # The self-salting chain: Theorem 4 and section 4 of the proofs of d-hash -/
namespace Vrf.Hash.SelfSalt.Main
theorem histories : Histories := SelfSalt.histories
theorem forks : Forks := forks_hold
theorem mean : Mean := mean_holds
theorem correct : Correct := SelfSalt.correct
theorem sizes : Sizes := SelfSalt.sizes
theorem loadFigures : LoadFigures := SelfSalt.loadFigures
theorem figures : Figures := SelfSalt.figures
theorem noPair : NoPair := SelfSalt.noPair
theorem unique : Unique := SelfSalt.unique
theorem unique17 : Unique17 := SelfSalt.unique17
theorem outsiders : Outsiders := SelfSalt.outsiders
theorem outsidersAlone : OutsidersAlone := SelfSalt.outsidersAlone
theorem secret : Secret := SelfSalt.secret
theorem unbiased : Unbiased := SelfSalt.unbiased
theorem lastForks : Catch := catch_holds
theorem plainBreaks : PlainBreaks := SelfSalt.plainBreaks
theorem pins : Pins := SelfSalt.pins
theorem wired : Wired := SelfSalt.wired
theorem vectors : Vectors := SelfSalt.vectors
theorem noBeacon : NoBeacon := SelfSalt.noBeacon
theorem noAccount : NoAccount := SelfSalt.noAccount
theorem laxLoses : LaxLoses := SelfSalt.laxLoses
theorem bareLoses : BareLoses := SelfSalt.bareLoses
theorem opens : Opens := SelfSalt.opens
theorem gives : Gives := SelfSalt.gives
theorem menu : Menu := SelfSalt.menu
theorem inhabited : Inhabited := SelfSalt.inhabited
end Vrf.Hash.SelfSalt.Main
