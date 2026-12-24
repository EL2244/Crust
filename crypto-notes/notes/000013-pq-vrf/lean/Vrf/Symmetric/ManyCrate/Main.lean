import Vrf.Symmetric.ManyCrate.Witness.Pins
import Vrf.Symmetric.ManyCrate.Witness.Joined
import Vrf.Symmetric.ManyCrate.Witness.Read
/-! # The VRF of the crate against quantum queries, for many owners (designs/d-symmetric/proofs.md, section 8) -/
namespace Vrf.Symmetric.ManyCrate.Main
open AsconVrf
theorem crateQuantum : Owners.CrateQuantum := Owners.crateQuantum
theorem crateTester : Owners.CrateTester := Owners.crateTester
theorem predictorLifts : Owners.PredictorLifts := Owners.predictorLifts
theorem crateLands : Owners.CrateLands := Owners.crateLands
theorem crateJoined : Owners.CrateJoined := Owners.crateJoined
theorem testerJoined : Owners.TesterJoined := Owners.testerJoined
theorem joinedApplied : Owners.JoinedApplied := Owners.joinedApplied
theorem testerApplied : Owners.TesterApplied := Owners.testerApplied
theorem applied : Owners.Applied := Owners.applied
theorem sums : Owners.Sums := Owners.sums
theorem probedPins : Owners.ProbedPins := Owners.probedPins
theorem branches : Owners.Branches := Owners.branches
theorem written : Owners.Written := Owners.written
theorem wrappers : Owners.Wrappers := Owners.wrappers
end Vrf.Symmetric.ManyCrate.Main
