/-! Selects the radius. rung(a, b) stands for a at the Johnson radius and for b at the cube-root radius. This file selects a. The cube-root folder does not use it, and is built with the Radius.lean of shared/unseeded-recursion, which selects b. -/
/-- rung(a, b) expands to a, the value at the Johnson radius. -/
macro "rung(" a:term ", " _b:term ")" : term => pure a
