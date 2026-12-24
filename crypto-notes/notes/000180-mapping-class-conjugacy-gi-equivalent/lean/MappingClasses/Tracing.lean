import MappingClasses.Tracing.Classes
import MappingClasses.Tracing.FirstAxis
import MappingClasses.Tracing.Strands

/-!
# From normal coordinates to arcs, curves and classes, and back

Inputs and outputs are normal coordinates, while the algorithms work with cusps and lifts. This folder converts between
them in polynomial time, for simple arcs (`traceArc`), curve systems (`traceCurves`) and classes (`traceClass`). It
rests on the tracing of Section 6.4, which the paper takes from note 000179 on braids. We follow one strand at a time,
where the paper collects all strands into parallel families.

Number the strands that cross each edge. Passing through a triangle changes these numbers by an interval exchange, which
can be read off the coordinates. An orbit may be exponentially long, but a Euclidean algorithm finds its turns as a
compressed word. The turns lead to the cusp at which an arc ends, or along one period of a curve. In the other direction
we count the letters of a cutting sequence.

Converting there and back *tidies* an object. Its code is then bounded in terms of its weight or its norm, however it
was computed, so the paper's estimates of weights and norms bound the running times of loops.

The files, in order:
* `Rauzy`, `Orbit`, `Exchange`: the Euclidean algorithm for interval exchanges (`canFind_itinerary`).
* `Positions`, `Follow`: the interval exchange of disjoint arcs or curves, and following a strand.
* `Count`, `Small`: counting crossings, and why tidied objects have short codes.
* `Sides`, `Ends`, `Arcs`, `Strands`: arcs. Then `Classes`, which are given by the images of the edges.
* `Axes`, `Curves`, `FirstAxis`: curves.
-/
