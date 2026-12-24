/-! The choice of decoding radius: rung(a, b) stands for a at the Johnson radius and for b at the cube-root radius. This file picks b; a folder that replaces it can pick a. -/
/-- rung(a, b) expands to b, the value at the cube-root radius. -/
macro "rung(" _a:term ", " b:term ")" : term => pure b
