import FourSphere.Triangulation.Knots

/-!
# Between semilinear sets and simplicial complexes

The constructions produce compact semilinear sets, and the statements speak of simplicial complexes.

* `PiecewiseLinear` and `Bridge`: PL maps and charts, and why continuous semilinear maps are PL.
* `Realization`: a complex is a compact semilinear set (`TriangulatedManifold.exists_model`).
* `Sphere` and `Cube`: the standard sphere is a PL manifold, and the surface of a cube is the standard 2-sphere.
* `Barycentric` and `Algorithm`: an algorithm triangulates a compact semilinear set (`exists_computable_triangulation`).
* `Knots`: an algorithm writes a framed sphere as a subcomplex of a subdivision of `S⁴` (`exists_computable_twoKnots`).
-/
