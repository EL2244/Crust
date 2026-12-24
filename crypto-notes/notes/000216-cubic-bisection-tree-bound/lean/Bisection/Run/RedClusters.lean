import Bisection.Run.Leaves

/-! # Lower bounds for the patterns of free red stars and pairs

The patterns show that no blue star lies next to them. The results are in millionths. -/

namespace Bisection.Certificate

set_option Elab.async false

tabulate blueInterior := .node false blueLeaf blueLeaf keeping blueEdge [-5, -4, -3, -2, -1, 0, 1, 2, 3]
tabulate blueNotCenter :=
  .or (.deep false blueInterior blueBoundary) (.mixed false blueLeaf redLeaf) keeping blueEdge [-5, -4, -3, -2, -1, 0]
tabulate blueStarless := .node false blueNotCenter blueNotCenter keeping blueEdge [-5] ++ redEdge [-4]
tabulate redEnd := .mixed true redLeaf blueStarless keeping redEdge [-1, 0, 1]

theorem red_stars : 1000 ≤ edgeBound true
    (.node true redEnd redEnd) [0, 1, 2, 3]
    (.mixed true redLeaf blueStarless) [-1, 0, 1] := by decide +kernel

theorem red_pairs : 3000 ≤ edgeBound true
    (.mixed true redLeaf blueStarless) [0, 1]
    (.mixed true redLeaf blueStarless) [0, 1] := by decide +kernel

end Bisection.Certificate
