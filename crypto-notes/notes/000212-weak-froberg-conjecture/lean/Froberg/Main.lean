import Froberg.Examples
import Froberg.SquareRoots
import Froberg.Sanity
/-!
# Fröberg's series is a lower bound in every degree

This file imports the whole development. What is proved is in `Definitions` and `Statements`, and `Sanity` tests
the definitions. Like the paper, the proof has two independent halves. In each, a file holds the argument of one
section, and the folder of the same name holds its details.

**Differentiate the best system** (Sections 5 to 7).
* `Elementary.Comparison` is the idea by itself: if systems can be mixed, and a construction on them imitates an
  averaging operator that fixes the prediction, then no system leaves less than predicted.
* `Quadrics` applies it to the derivative of a tuple of commuting matrices, and `SquareRoots` deduces Theorem 1.1
  for n or more quadrics.
* `CharacteristicTwo` applies it to a round trip that adds a variable and a matrix and removes them again. This gives
  Theorem 1.3.

**A defect that shrinks** (Sections 8 to 10).
* `NoncommutativeRank` and the folder `GrowthOfQuotients` prove the marriage theorem and define the defect β.
* `TwoConstructions` shows that the least defect is smaller than itself unless it is zero.
* `Induction` concludes that the infimum over matrices is Fröberg's series.
* These files work with dual spaces, as `Dual.Subspaces` explains. `Duality` translates back, and `MainTheorems` states
  the outcome, Theorems 1.1 and 1.2.

`PolynomialSystems` draws the consequences for solving equations (Section 4), and `Examples` puts in the numbers.
-/
