import MappingClasses.Closed.Singular.Thurston.Main

/-!
# A pseudo-Anosov class has a singular point

We have defined a class to be pseudo-Anosov if it has infinite order and no curve has a finite orbit. This folder shows
that a small power of such a class has a lift with six fixed points at infinity, as it would have at a singular point
with three or more prongs. So the lift is principal (`exists_principal_of_pseudoAnosov`). That is all we need of Fact
8.7. The argument is that of Casson and Bleiler, with a tiling by ideal triangles in the place of a hyperbolic metric.
Nothing is computed here.

1. `Limits`, `Completion`: the circle of simple arcs lies densely in a compact circle.
2. `Lamination`: limits of the images of a curve give a geodesic that crosses none of its own images.
3. `CommonEnd`: a deck transformation that shares a fixed point with a lift commutes with it.
4. `Gaps`: a lift of a small power fixes three sides of a complementary region, and a point beyond each.
5. `Main`: the closed surface meets the hypotheses of these files.
-/
