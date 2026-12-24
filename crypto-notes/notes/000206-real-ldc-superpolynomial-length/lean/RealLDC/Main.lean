import RealLDC.Codes.Correctable
import RealLDC.Codes.MatchingVectors
import RealLDC.Remarks
import RealLDC.Sanity

/-!
# Linear locally decodable codes over the reals have superpolynomial length

Every proposition of `Statements`, with its proof. The argument itself is in `Hypergraph`.
-/

namespace RealLDC

example : LengthBound := length_bound
example : ExponentBound := exponent_bound
example : SuperpolynomialLength := superpolynomial_length
example : MatchingVectorBound := matching_vector_bound

example : CorrectableDimensionBound := correctable_dimension_bound
example : NoNearlyExponentialFamilies := no_nearly_exponential_families

example : HypergraphBound := hypergraph_bound
example : DecoderGivesMatchings := decoder_gives_matchings
example : MatchingsBound := matchings_bound
example : FewValuesBound := few_values_bound

example : MatchingsGiveDecoder := matchings_give_decoder
example : HadamardCode := hadamard_code
example : MatchingVectorCode := matching_vector_code

end RealLDC
