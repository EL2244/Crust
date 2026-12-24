import Vrf.Symmetric.ManyPredict.Proof.Ascon
import Vrf.Symmetric.ManyPredict.Witness.Games
/-! # Prediction for many owners on an ideal permutation (designs/d-symmetric/proofs.md, section 8) -/
namespace Vrf.Symmetric.ManyPredict.Main
theorem predicting : Ideal.PredictingAny := Ideal.Many.Predict.predicting
theorem predicting128 : AsconVrf.PredictingAny128 := AsconVrf.predictingAny128 predicting
theorem pins : Ideal.Many.Predict.Pins := Ideal.Many.Predict.pins
end Vrf.Symmetric.ManyPredict.Main
