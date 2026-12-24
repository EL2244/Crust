import ConcreteGap.Cut.Field.Coefficients
import ConcreteGap.Cut.Runs.Depth8
import ConcreteGap.Cut.Runs.Depth9
import ConcreteGap.Cut.Runs.Depth14
import ConcreteGap.Cut.Runs.Depth16
import ConcreteGap.Cut.Transfer

/-!
# Four random cuts

Each cut comes from a Gaussian field on the cubic tree and a monotone rule that turns the field into a coloring. The kernel
computes how often the rule leaves a vertex with both colors (`hasRule`), and checks that a moving average reproduces the field
with a small constant `Λ` (`hasMovingAverage_depth8` and so on). Together these give a random cut of every cubic graph
(`randomCuts_of_rule`). A deeper rule cuts fewer edges but fluctuates more, so it serves only for larger graphs.

The fields are those of rows 1, 2, 4 and 5 in the paper's Table 4, whose constants `c` and `Λ` are rounded up here.
-/

namespace ConcreteGap
open Certificate

theorem randomCuts_depth8 : RandomCuts 0.13 2.48e7 := randomCuts_of_rule Depth8.hasRule hasMovingAverage_depth8

theorem randomCuts_depth9 : RandomCuts 0.128 4.9e8 := randomCuts_of_rule Depth9.hasRule hasMovingAverage_depth9

theorem randomCuts_depth14 : RandomCuts 0.1242 5.61e13 := randomCuts_of_rule Depth14.hasRule hasMovingAverage_depth14

theorem randomCuts_depth16 : RandomCuts 0.123 1.04e18 := randomCuts_of_rule Depth16.hasRule hasMovingAverage_depth16

end ConcreteGap
