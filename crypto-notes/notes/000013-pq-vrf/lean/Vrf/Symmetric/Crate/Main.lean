import Vrf.Symmetric.Crate.Witness.Pins
import Vrf.Symmetric.Crate.Proof.Tester
/-! # The VRF of the crate against quantum queries (designs/d-symmetric/proofs.md, section 8) -/
namespace Vrf.Symmetric.Crate.Main
theorem crateQuantum : AsconVrf.CrateQuantum := AsconVrf.crateQuantum
theorem crateTester : AsconVrf.CrateTester := AsconVrf.crateTester
theorem predictorLifts : AsconVrf.PredictorLifts := AsconVrf.predictorLifts
theorem premises : AsconVrf.CratePremises := AsconVrf.cratePremises
theorem probedPins : AsconVrf.ProbedPins := AsconVrf.probedPins
end Vrf.Symmetric.Crate.Main
