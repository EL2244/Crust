import AC0OfParities.SizeBounds
import AC0OfParities.SmallAdvantage
import AC0OfParities.Classes
import AC0OfParities.Corollaries.Preprocessing
import AC0OfParities.Corollaries.Quadratics
import AC0OfParities.Corollaries.Layers
import AC0OfParities.Limits
import AC0OfParities.Examples

/-!
# Inner product is not in AC⁰ of parities

The argument of Razborov and Smolensky, with denominators in place of degree. The results are in `Statements`.

* `Approximation`: a small circuit is close to an integer polynomial of low degree in its inputs.
* `Granularity`: a polynomial in parities has a small denominator.
* `Coefficients`: the ring `ℤ[2 ^ (1 / D)]`, in which denominators are measured, and Nakayama's lemma for it.
* `Blocks`: the sign of the hard function acts on a suitable basis by powers of 2, whose exponents form a `RandomWalk`.
* `Mask`: so a function with a small denominator differs from it on almost half of the points.
* `Matching`: in fact on almost exactly half.
* `Weights`, `Hardness` and `ExplicitBounds` put these together, and the other files draw the consequences.
-/
