import MappingClasses.Cutting.Main

/-!
# Computing the pieces of a class

For a class of a punctured surface, we compute its type, its canonical reduction system, its pieces with their maps, and
its screw numbers. The paper proves the last part (Lemma 7.5), and takes the rest from Theorem 8.10(a) and Proposition
9.2 of note 000179 on braids. We follow that note. The language of pieces and collapse maps is that of `Pieces/Defs`.

The curves leave one central region in each triangle. These become the triangles of the pieces, and the exponentially
long strips between them become the edges. In this triangulation the norm of a restriction does not depend on the
curves. So we can cut again and again, until each piece is periodic or pseudo-Anosov, and the bit length only grows by a
fixed polynomial each time.

* `Gaps`: the normal coordinates say how a piece passes through each triangle.
* `Sieve` and `Collapse` take a compressed path from the surface to a piece. `Strips` and `Expand` take it back.
* `Component`, `Piece` and `Cut` triangulate and list the pieces, and `Restrict` restricts a class to them.
* `Refine` is one round of cutting, along the curves that `Growth` finds. `Repeat` bounds the cost of all rounds, and
  `Canonical` discards the cuts that were not needed.
* `Screws` computes the screw numbers, and `Dissect` collects all the data. `Search` has two small utilities.
* `Main` states the results. A reader who takes cutting for granted can begin at `Refine`.
-/
