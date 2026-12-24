-- Part of the proof of the query bounds (definitions in ExperimentDefs).
import SignatureFloors.CoinCallFloors
import SignatureFloors.PolynomialCost
namespace PlainSigFloors
theorem polyQueries : PolyQueries := polyQueries_of forger_level_calls
end PlainSigFloors
#print axioms PlainSigFloors.polyQueries
