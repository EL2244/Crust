import TriangleKeys.Appendix
import TriangleKeys.FourCliques
import TriangleKeys.FourCliques.Detection
import TriangleKeys.Sanity
import TriangleKeys.Triangles
import TriangleKeys.Triangles.Limits
import TriangleKeys.Triangles.UnequalBlocks

/-! # Key agreement from finding a triangle: every statement, with the name of its proof -/

namespace TriangleKeys

-- Triangles.lean
example : Trichotomy := trichotomy
example : MainTheorem := main_theorem
example : ExplicitParties := explicit_parties
example : ExplicitTrichotomy := explicit_trichotomy
example : PublicKey := public_key
example : OneWayFunction := one_way_function
example : FixedHardness := fixed_hardness
example : Threshold := threshold
example : ExponentFromHardness := exponent_from_hardness

-- Triangles/
example : CostOfTheParties := cost_of_the_parties
example : TrianglesFromProducts := triangles_from_products
example : Attacks := attacks
example : GapIsSmall := gap_is_small
example : UnequalBlocks := unequal_blocks

-- Reduction.lean
example : Reduction := reduction
example : AnyPattern := any_pattern

-- FourCliques.lean, FourCliques/Detection.lean, Products.lean and Appendix.lean
example : FourCliques := four_cliques
example : FourCliquesFromProducts := four_cliques_from_products
example : ExponentsOfProducts := exponents_of_products
example : RectangularProducts := rectangular_products

end TriangleKeys
