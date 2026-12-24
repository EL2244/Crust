import ModThree.Frequencies.OneRemainder
import ModThree.Circuits
import ModThree.Blocks.OddPrimes
import ModThree.Parity.AnyField
import ModThree.Parity.Reals
import ModThree.Sanity

/-! # Every statement of `Statements.lean`, with its proof -/

namespace ModThree

-- Section 1, in Frequencies/Three
example : CountingModThree := counting_mod_three
example : CountingIsNearlyOptimal := counting_is_nearly_optimal
example : BestCorrelationClimbsInSteps := best_correlation_climbs_in_steps
example : BestCorrelationJumps := best_correlation_jumps
example : OrderOfBestCorrelation := order_of_best_correlation
example : MillionBits := million_bits
example : NearlyUselessAtLowDegree := nearly_useless_at_low_degree
example : EquallyOftenOnEachRemainder := equally_often_on_each_remainder
example : NearlyPerfectAtHighDegree := nearly_perfect_at_high_degree

-- Section 2, in Digit/OneDigit
example : CountingInBinary := counting_in_binary
example : OneDigit := one_digit
example : CountingErrsOnBlue := counting_errs_on_blue

-- Section 3, in Frequencies/EveryFrequency and Frequencies/OneRemainder
example : EveryFrequency := every_frequency
example : SymmetricIsNearlyOptimal := symmetric_is_nearly_optimal
example : OneRemainder := one_remainder
example : OneRemainderAtDegreeOne := one_remainder_at_degree_one

-- Section 4, in Circuits
example : CircuitsWithXor := circuits_with_xor
example : ConstantDepth := constant_depth

-- Section 5, in Blocks/Sums, Blocks/Majority and Blocks/OddPrimes
example : SumsOnBlocks := sums_on_blocks
example : XorOfMajorities := xor_of_majorities
example : CorrelationModuloPrime := correlation_modulo_prime
example : AdvantageForParity := advantage_for_parity

-- Section 6, in Parity/AnyField and Parity/Reals
example : EquallingParity := equalling_parity
example : NoRealAdvantage := no_real_advantage

end ModThree
