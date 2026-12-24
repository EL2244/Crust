import GroupDiameter.AffineGroup
import GroupDiameter.Collisions
import GroupDiameter.Sanity

/-! # The symmetric group has diameter exp(O(log³ n / log log n))

Each claim of `Statements.lean`, with the name of its proof and the file that holds it. -/

namespace GroupDiameter

/-! The diameter (`Diameter.lean`). -/
example : DiameterBound := diameter_bound
example : CayleyDiameterBound := cayley_diameter_bound
example : DiameterFromMixing := diameter_from_mixing
example : DiameterIfLogarithmicThreshold := diameter_if_logarithmic_threshold

/-! The first stage of the walk: a few points, up to the threshold (`FewPoints.lean`, `Threshold.lean`). -/
example : FewPointsMix := few_points_mix
example : SomeWalkMixesFewPoints := some_walk_mixes_few_points
example : ThresholdOrder := threshold_order

/-! The second stage: doubling, up to a third of the points (`Doubling.lean`, `Third.lean`). -/
example : DoublingTheorem := doubling_theorem
example : DoublingMixesMore := doubling_mixes_more
example : ThirdOfThePoints := third_of_the_points

/-! The third stage: the whole group (`WholeGroup.lean`). -/
example : ThirdToWholeGroup := third_to_whole_group
example : WholeGroup := whole_group

/-! What mixing means, and the case of a subgroup (`Collisions.lean`, `Subgroups.lean`, `AffineGroup.lean`). -/
example : CollisionsMeasureUniformity := collisions_measure_uniformity
example : CollisionsCountOrbits := collisions_count_orbits
example : JordanBound := jordan_bound
example : AffineExample := affine_example
example : ThresholdIsNeeded := threshold_is_needed

end GroupDiameter
