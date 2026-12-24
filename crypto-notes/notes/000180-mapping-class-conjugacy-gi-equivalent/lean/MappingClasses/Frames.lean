import MappingClasses.Frames.Twists

/-!
# Changing the triangulation

A *frame* is another triangulation of the same surface. Given an arc system, however long, one can find in polynomial
time a frame in which its arcs are edges (`canFind_frame`). The paper takes this from note 000179 on braids (Section 6.4).
It turns questions about long arcs and curves into questions about edges. In this way we find the crossings of arcs,
compare curves, and convert words in Dehn twists to coordinates (`canFind_twistWord`).

The frame is found by combing. The arcs cut the old edges into segments, and we slide the ends of each segment along the
arcs to the punctures. The arcs and the slid segments form a triangulation. There are exponentially many segments, but
only a few up to isotopy, and binary search finds them. A curve is treated as an arc that is pushed off its puncture.

The files, in order:
* `Intervals`, `Combing`: the slid segments complete the arcs to a triangulation. There is no algorithm yet.
* `Segments`, `Order`, `Complete`: finding the few segments that matter.
* `Retriangulate`: how the new edges are glued, and the class that changes the triangulation.
* `Crossings`: intersection numbers of arcs, the `k`-th crossing, and tests for being simple and disjoint.
* `Curves`: the arc beside a curve, and comparing curves.
* `Twists`: powers of Dehn twists with binary exponents, and words in them.
-/
