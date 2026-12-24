import CollisionMemory.OneCollision
import CollisionMemory.BestLevels
import CollisionMemory.Distinctness
import CollisionMemory.ManyCollisions
import CollisionMemory.DistinctCollisions
import CollisionMemory.Claws
import CollisionMemory.DoubleEncryption
import CollisionMemory.Permutations
import CollisionMemory.Parallel
import CollisionMemory.Explicit.RealSizes
import CollisionMemory.Attained.TableAndSearch
import CollisionMemory.Attained.ManyCollisions
import CollisionMemory.Attained.Distinctness
import CollisionMemory.Attained.Switching
import CollisionMemory.Tests.Channels
import CollisionMemory.Tests.Probabilities
import CollisionMemory.Tests.Sanity

/-! # Every statement, with the theorem that proves it -/

namespace CollisionMemory

/-! ## The trade-offs -/

example : CollisionTradeoff := collision_tradeoff
example : NoSpeedupWithoutMemory := no_speedup_without_memory
example : FastestNeedsTable := fastest_needs_table
example : ManyCollisionsTradeoff := many_collisions_tradeoff
example : DistinctCollisionsTradeoff := distinct_collisions_tradeoff
example : DistinctnessTradeoff := distinctness_tradeoff
example : DoubleEncryptionTradeoff := double_encryption_tradeoff
example : SwitchingTradeoff := switching_tradeoff
example : CollisionProblemTradeoff := collision_problem_tradeoff
example : ParallelTradeoff := parallel_tradeoff

/-! ## Real sizes -/

example : MillionBits := million_bits
example : RealSizes := real_sizes
example : AboveCubeRoot := above_cube_root
example : ClosedFormula := closed_formula

/-! ## The bounds behind the trade-offs -/

example : SizeOfLoss := size_of_loss
example : CollisionBound := collision_bound
example : PlantedBound := planted_bound
example : LargeDomains := large_domains
example : ManyCollisionsBound := many_collisions_bound
example : ClawBound := claw_bound
example : DoubleEncryptionBound := double_encryption_bound
example : SwitchingBound := switching_bound

/-! ## The known algorithms -/

example : TableAndSearch := table_and_search
example : ManyCollisionsAttained := many_collisions_attained
example : DistinctnessAttained := distinctness_attained
example : DoubleEncryptionAttained := double_encryption_attained
example : SwitchingAttained := switching_attained

/-! ## Tests of the model -/

example : CoversUnitaries := covers_unitaries
example : TradeoffForUnitaries := tradeoff_for_unitaries
example : CoversParallel := covers_parallel
example : CoversChannels := covers_channels
example : CoversPrinting := covers_printing

end CollisionMemory
