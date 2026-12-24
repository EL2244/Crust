import MappingClasses.Closed.Singular.Coordinates
import MappingClasses.Closed.Singular.Thurston

/-!
# Where to puncture a closed surface (Theorem 4.1)

As in the paper, we look for a lift of a small power of the class that keeps the puncture on an invariant curve or at a
singular point, and hand it to the algorithms for punctured surfaces. We find it in another way, which replaces
everything from Lemma 8.6 to Proposition 8.12, and needs neither a flat metric nor the bound of Gadre and Tsai.

Call a lift *principal* if three disjoint arcs of the circle at infinity each contain the forward orbit of an interval.
Both kinds of place give such a lift. Now tile the surface by ideal triangles, so that any three points of the circle
have a *median* tile, whose corners alternate with them. Iterate a principal lift on the corners of a suitable tile.
Within linearly many steps their median stands still once. This singles out the principal lift among all lifts of its
class, and we can try all tiles and all steps.

The language is that of `Closed/Pushing/Defs`. A *push* is a point-pushing map, which is a deck transformation of the
closed surface, and a *wall* is an oriented lift of a curve to its universal cover. Read the files in this order.

1. `Tiling`, `Basins`, `Levels`, `Stabilization`: the median stands still. These files speak only of a cyclic order, and
   the heart of the matter is the pigeonhole argument in `Levels`.
2. `Spinning`, `Sperner`, `Spun`: spinning the triangulation about a curve gives a tiling.
3. `Powers`, `Search`: a list that contains all principal lifts. The medians are computed in `Closed/Words/Median`.
4. `Reducible` and the folder `Thurston`: reducible and pseudo-Anosov classes have small powers with principal lifts.
5. `Main`, `Coordinates`: Theorem 4.1.
-/
