import ThresholdCircuits.Geometry.Dichotomy
import ThresholdCircuits.Geometry.InnerNodes
import ThresholdCircuits.Geometry.Thin
import ThresholdCircuits.Geometry.Trees

/-!
# Shortening is all or nothing

A reduction exists unless an obstruction forbids it (`System.duality`). By the crossing identity, obstructions have
nonpositive curvature (`IsObstruction.curvature`), and so either the Euclidean plane is one or they are all tree metrics
(`Geometry.fourPoint`). A system that shortens any load in the plane therefore has every reduction that no tree forbids.

The other two statements of `Geometry/Statements.lean` are `System.removesInnerNodes` and `uncrossingMakesThin`.
-/

namespace ThresholdCircuits.System.ShortensPlane

variable {S : System}

/-- If the plane is not an obstruction, then only trees are. -/
theorem onlyTrees (short : S.ShortensPlane) : S.OnlyTrees := fun _ _ => Geometry.fourPoint short

/-- No tree forbids uncrossing two wires. -/
theorem uncrosses (short : S.ShortensPlane) : S.Uncrosses := short.onlyTrees.uncrosses

/-- No tree forbids rerouting along a graph with a Poincaré inequality. -/
theorem reroutes (short : S.ShortensPlane) : S.Reroutes := short.onlyTrees.reroutes

end ThresholdCircuits.System.ShortensPlane
