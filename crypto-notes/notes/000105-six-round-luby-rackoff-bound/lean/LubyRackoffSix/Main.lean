import LubyRackoffSix.Abelian
import LubyRackoffSix.ByCounting
import LubyRackoffSix.Distinguishers.Cascade
import LubyRackoffSix.Fewer.FiveAndFour
import LubyRackoffSix.Limits.CountingPairs
import LubyRackoffSix.Limits.ImpossiblePatterns
import LubyRackoffSix.Limits.KeySearch
import LubyRackoffSix.Sanity

/-! # Every statement, with its proof -/

namespace LubyRackoffSix

example : SixRounds := six_rounds
example : SixRoundsAbelian := six_rounds_abelian
example : EarlierBound := earlier_bound
example : SixRoundsMultiUser := six_rounds_multi_user
example : EveryTranscriptSix := every_transcript_six
example : EveryTranscriptSeven := every_transcript_seven
example : FiveRounds := five_rounds
example : FourRounds := four_rounds
example : MultiplesOfSixRounds := multiples_of_six_rounds
example : QueriesAreOptimal := queries_are_optimal
example : FiveRoundsAreTight := five_rounds_are_tight
example : ImpossiblePatterns := impossible_patterns

end LubyRackoffSix
