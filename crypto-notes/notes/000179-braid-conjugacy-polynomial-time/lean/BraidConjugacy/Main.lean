import BraidConjugacy.Outer.Algorithm
import BraidConjugacy.Tubes.Theorems
import BraidConjugacy.LowerBound.LongConjugators
import BraidConjugacy.Length.Landau
import BraidConjugacy.Length.Output

/-!
# The theorems

The algorithm has two halves, which meet in `Outer/Spec`. The first, `outerAlgorithm`, stirs a loop to find canonical
tubes and the ways in which a conjugator can act outside them. The second, the recursion of the folder `Tubes`, compares
the contents of the tubes, and so turns any such algorithm into a solution of the whole problem.

Two theorems are proved without an algorithm: `pairs_with_only_long_conjugators`, in `LowerBound/LongConjugators`, and
`landau_bound`, in `Length/Landau`.
-/

noncomputable section

namespace BraidConjugacy

/-- **Theorem 1.1.** -/
theorem conjugacy_in_polynomial_time : ConjugacyInPolynomialTime := outerAlgorithm.conjugacy

/-- A machine writes at most one bit in each step. -/
theorem short_conjugators : ShortConjugators := conjugacy_in_polynomial_time.shortConjugators

/-- **Theorem 6.1.** -/
theorem simultaneous_conjugacy_in_polynomial_time : SimultaneousConjugacyInPolynomialTime :=
  outerAlgorithm.simultaneousConjugacy

/-- By Proposition 6.2, the straight-line program of Theorem 6.1 cannot be replaced by a word. -/
theorem compression_is_necessary : ¬ WordsInTimePolynomialIn fun _ => 0 :=
  pairs_with_only_long_conjugators.not_wordsInPolynomialTime

/-- **Theorem 6.3(a).** -/
theorem time_polynomial_in_shortest_conjugator : TimePolynomialInShortestConjugator :=
  outerAlgorithm.timeInShortestConjugator

/-- **Theorem 6.3(b).** -/
theorem time_polynomial_in_largest_order : TimePolynomialInLargestOrder := outerAlgorithm.timeInLargestOrder

/-- Theorem 6.3(b) and Landau's bound match Proposition 6.2. -/
theorem no_longer_conjugators : NoLongerConjugators := time_polynomial_in_largest_order.noLongerConjugators landau_bound

end BraidConjugacy
