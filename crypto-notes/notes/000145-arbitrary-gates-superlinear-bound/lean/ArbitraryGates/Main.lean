import ArbitraryGates.Bets
import ArbitraryGates.Recursion
import ArbitraryGates.Function.Networks
import ArbitraryGates.Function.PolynomialTime
import ArbitraryGates.Sanity

/-! # The theorems

The argument has two halves, which meet in the correlation bound (Theorem 6.3).

1. `Recursion` proves `correlation_bound`: at some block length, a small ordinary circuit has almost no luck in
   predicting the sorted words. For otherwise signed sums could use the predictors, one level at a time (`Level`), to
   move data more cheaply than the companion note 000139 allows.
2. `Bets` shows that a circuit with few wires, a data structure with few probes, or a few CNFs would each be that lucky,
   after a bet on εn bits.

The upper bounds are `explicit`, in `Function/PolynomialTime`, and `sorting_network_bound` and
`block_sorting_network_bound`, in `Function/Networks`. -/

namespace ArbitraryGates

/-- **Theorem 1.1:** Φₙ needs n (log n)ᶜ wires, whatever the gates and whatever the depth. -/
theorem wire_bound : WireBound := correlation_bound.wireBound

/-- **Corollary 1.2:** so does sorting numbers, at infinitely many lengths. -/
theorem number_sorting_bound : NumberSortingBound := correlation_bound.numberSortingBound

/-- **Theorem 5.1:** with εn common bits, Φₙ needs (log n)ᶜ probes. -/
theorem common_bits_bound : CommonBitsBound := correlation_bound.commonBitsBound

/-- **Theorem 5.2:** fₙ is not a disjunction of 2^(εn) narrow CNFs. -/
theorem cnf_bound : CNFBound := correlation_bound.cnfBound

/-- One ε serves for every constant width. -/
theorem one_exponent_for_all_widths : OneExponentForAllWidths := correlation_bound.oneExponentForAllWidths

/-- All three bounds hold for plain sorting, at one block length. -/
theorem some_block_length_is_hard : SomeBlockLengthIsHard := correlation_bound.someBlockLengthIsHard

/-- Small circuits are not lucky, with one ε for every size. -/
theorem no_lucky_circuits : NoLuckyCircuits := correlation_bound.noLuckyCircuits

end ArbitraryGates
