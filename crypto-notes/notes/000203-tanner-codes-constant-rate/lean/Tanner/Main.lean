import Tanner.Rate
import Tanner.Distance
import Tanner.Line
import Tanner.Products
import Tanner.Girth
import Tanner.CosetComplex
import Tanner.Twists
import Tanner.Examples

/-! # Every statement of `Statements.lean`, and the file that proves it -/

namespace Tanner

-- Line.lean
example : CodeOnProjectiveLine := code_on_projective_line
example : CodeOnRegularGraph := code_on_regular_graph
example : ArbitrarilyLarge := arbitrarily_large

-- Products.lean
example : CodewordsMultiply := codewords_multiply
example : ShortParityChecks := short_parity_checks
example : ProductsOnProjectiveLine := products_on_projective_line
example : GoodProducts := good_products

-- Rate.lean and Rate/Offsets.lean
example : OffsetBounds := offset_bounds
example : RateBound := rate_bound
example : RateBoundEqualFactors := rate_bound_equal_factors
example : CodewordsOnCover := codewords_on_cover

-- Distance.lean
example : GraphsExpand := graphs_expand
example : DistanceBound := distance_bound

-- Girth.lean
example : HereditaryRate := hereditary_rate
example : LogarithmicGirth := logarithmic_girth
example : RateUpperBound := rate_upper_bound

-- CosetComplex.lean
example : RateOnCosetComplex := rate_on_coset_complex

-- Twists.lean
example : ProductsOfTwists := products_of_twists

end Tanner
