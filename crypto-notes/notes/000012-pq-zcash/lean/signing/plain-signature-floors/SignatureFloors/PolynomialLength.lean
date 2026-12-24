-- Part of the proof of the length bounds (definitions in ExperimentDefinitions).
import SignatureFloors.HonestLengthFloor
import SignatureFloors.PolynomialCost
namespace PlainSigFloors
theorem polyLength : PolyLength := polyLength_of honestLengthFloor
end PlainSigFloors
#print axioms PlainSigFloors.polyLength
