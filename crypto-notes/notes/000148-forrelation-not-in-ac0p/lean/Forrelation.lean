import Forrelation.LowerBounds
import Forrelation.Oracle
import Forrelation.Pairs.UnorderedOverlaps
import Forrelation.Projections
import Forrelation.Quantum
import Forrelation.Sanity.Hierarchy
import Forrelation.Sanity.Problem
import Forrelation.Score.OneBit

/-!
# Forrelation is not in AC⁰[p]

Every proposition of `Statements`, with the theorem that proves it.
-/

namespace Forrelation

example : OneQuery := one_query
example : ConstantQueries := constant_queries
example : CircuitLowerBound := circuit_lower_bound
example : ExponentialSize := exponential_size
example : OracleSeparation := oracle_separation
example : OracleSeparationRandomized := oracle_separation_randomized
example : OracleSeparationStacked := oracle_separation_stacked
example : DegreeOverEveryField := degree_over_every_field
example : DegreeModuloPrime := degree_modulo_prime
example : ForrelatedDistribution := forrelated_distribution
example : SurplusIsSmall := surplus_is_small
example : FixingABitCosts := fixing_a_bit_costs
example : LevelOneBound := level_one_bound
example : LevelTwoBound := level_two_bound
example : LevelTwoBoundForProjections := level_two_bound_for_projections

end Forrelation
