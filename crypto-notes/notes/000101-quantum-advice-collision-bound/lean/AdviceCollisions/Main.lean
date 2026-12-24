import AdviceCollisions.Attacks.TwoBlocks
import AdviceCollisions.ClassicalBounds.LongMessages
import AdviceCollisions.ClassicalBounds.TwoBlocks
import AdviceCollisions.Conclusions
import AdviceCollisions.Limits
import AdviceCollisions.Mean.Marks
import AdviceCollisions.Sanity

/-! # Every statement, with the theorem that proves it -/

namespace AdviceCollisions

/-! ## The upper bound -/

example : GainsOnlyAdd := gains_only_add
example : ExplicitBound := explicit_bound
example : SubpolynomialLoss := subpolynomial_loss

/-! ## The rest of Table 1 -/

example : QuantumAttack := quantum_attack
example : ClassicalAttack := classical_attack
example : ClassicalBound := classical_bound

/-! ## With two blocks the gains do multiply -/

example : ClassicalTwoBlockAttack := classical_two_block_attack
example : ClassicalTwoBlockBound := classical_two_block_bound

/-! ## The conclusions of Section 1 -/

example : OneResourceIsEnough := one_resource_is_enough
example : TwoBlocksAndClassicalAdviceAreEnough := two_blocks_and_classical_advice_are_enough
example : LongMessagesHaveAHigherThreshold := long_messages_have_a_higher_threshold
example : CubeRootIsNeeded := cube_root_is_needed
example : CubeRootIsEnough := cube_root_is_enough

/-! ## The limits of the theorem -/

example : LongMessagesCollide := long_messages_collide
example : NothingNewAtRealSizes := nothing_new_at_real_sizes

/-! ## Tests of the model -/

example : SuccessIsProbability := success_is_probability
example : QuantumCoversClassical := quantum_covers_classical

end AdviceCollisions
