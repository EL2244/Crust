import MappingClasses.Closed.Pushing.Bridge

/-!
# The circle at infinity of a closed surface

Section 8 begins from facts about the universal cover of a closed surface, chiefly Birman's Fact 8.1(a) and the
uniqueness of preimages (8.1). This folder proves them from the punctured surface, with no hyperbolic metric, and
provides the language of the rest of `Closed`. It contains no algorithms.

The idea is that the oriented simple arcs, in the order in which they leave the puncture, already form a circle on which
all classes act. Pushing the puncture along an arc moves this circle as a hyperbolic isometry would, from the reversed
arc towards the arc. The chord between these two points is a *wall*, and serves as a lifted closed geodesic.

* `Defs` has the definitions that all the other folders of `Closed` use. It should be read first.
* `Circle` shows that classes act faithfully on the circle.
* `Flags`, `Chains` and `PushOffs` describe the regions between the lifts of an arc, their boundary lines, and the two
  curves beside the arc.
* `Slides` defines the push along an arc by two twists. `Triangles` shows that pushing around a triangle is trivial, so
  that `Birman` obtains an action of the fundamental group. `Walls` describes its dynamics.
* `Facing` and `Regions` show that a region keeps its shape when the puncture is filled in. `Tree` joins the regions
  into the tree of a curve, and deduces that the action is faithful.
* `Embedded` and `Curves` prove (8.1).
* `Bridge` translates the notions of `Definitions` into this language.
-/
