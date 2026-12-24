import Bisection.Run.Leaves

/-! # Lower bounds for the patterns of free blue stars and pairs

Blue stars are always free. For a blue pair, the patterns show that no red star or pair lies next to it.
The results are in millionths. -/

namespace Bisection.Certificate

set_option Elab.async false

tabulate redBoundary := .mixed true redLeaf blueLeaf keeping redEdge [0]
tabulate redInterior := .node true redLeaf redLeaf keeping redEdge [1, 2, 3, 4, 5]
tabulate redDeep := .deep true redInterior redBoundary keeping redEdge [2, 3, 4, 5]
tabulate redClusterless := .node true redDeep redDeep keeping blueEdge [4, 5] ++ redEdge [5]

theorem blue_stars : 751 ≤ edgeBound false
    (.node false blueBoundary blueBoundary) [-5, -3, -2, -1, 0, 1]
    (.mixed false blueLeaf redLeaf) [-5, -1, 0, 1, 2, 3] := by decide +kernel

theorem blue_pairs : 2000 ≤ edgeBound false
    (.mixed false blueLeaf redClusterless) [-1, 0]
    (.mixed false blueLeaf redClusterless) [-1, 0] := by decide +kernel

end Bisection.Certificate
