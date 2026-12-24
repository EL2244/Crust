import MappingClasses.Closed.Words.Britton
import MappingClasses.Closed.Words.Crossings
import MappingClasses.Closed.Words.Homotopy
import MappingClasses.Closed.Words.Median

/-!
# Computing on a closed surface (Section 8.1)

In polynomial time one can decide whether two curves or two classes of a closed surface are equal, compute intersection
numbers, and find a push that takes one arc to another (Lemma 8.5(a), (b)). The paper gets there by moving the puncture
along a path in the curve graph (Lemmas 8.3 and 8.4). We search the universal cover by bisection.

Fix an edge `ℓ`. Its lifts are *doors*, which line up to form the *walls* of `Closed/Pushing` and cut the plane into a
tree of *rooms*. Two tools let us move in that tree, although the distances are exponential. We can push the puncture to
any cusp beside a ray that repeats a simple arc. And we can put a compressed path into Britton's normal form, which
tells us behind which wall of a room its end lies.

* `Rooms` sets out these notions. `Routes` and `Strips` are two bisections in the Farey tessellation.
* `Powers`, `Tame` and `Rays` make the first tool. With it alone, `Homotopy` compares curves and classes.
* `Passages`, `Normal` and `Product` define the normal form and prove it unique. `Stock` and `Straighten` compute it,
  and `Britton` uses it to move a loop into a piece, for Lemma 8.5(d).
* `Shades` and `Views` combine the two tools, and find the median of three rooms.
* `Crossings` pushes a crossing of two curves to the puncture, which by `Minimal` puts them in minimal position.
* `Tiles`, `Before`, `Colours` and `Median` find the ideal triangle of a fixed tiling that lies amid three points at
  infinity. `Closed/Singular` needs this to locate singular points.
-/
