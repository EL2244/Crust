import MappingClasses.Compute.Lifts

/-!
# Computing on the circle at infinity

The proofs speak of cusps and of lifts, which permute them. This folder lets the algorithms speak of the same things. It
gives cusps and lifts codes with which one can decide the cyclic order, find cutting sequences, and apply, multiply,
invert and compare lifts, all in polynomial time. The paper computes with normal coordinates instead (Section 6.4), and
`Tracing` converts between the two. The codes defined here are used only inside the algorithms, so the meaning of the
theorems does not depend on them.

A cusp is stored as the compressed word of the turns, left or right, that lead to it through the Farey tessellation. A
lift takes the Farey triangles to triangles of only finitely many shapes, up to the modular group, and a finite
automaton tells from the path to a triangle which shape it gets. We store the smallest such automaton. To apply the lift
to a cusp, we run the automaton along the word of the cusp, and lay the shapes side by side.

The files, in order:
* `Promise`: how "one can find in polynomial time" is stated (`CanFind`), loops, and binary search. Read this first.
* `Triangulations`: the number of vertices and the genus.
* `Spelling`, `CuspCode`, `Chords`: pulling paths tight, the code of a cusp, and the geometry of the tessellation.
* `Transversal`, `Cusps`, `Sequences`, `Searching`: the covering map, cutting sequences, and turning about a cusp.
* `Presented`, `Tables`, `LiftCode`, `ValidTables`: comparing maps of the cusps, and the code of a lift.
* `Generators`, `Lifts`: building a lift from the images of triangles or of loops, and long products and powers.
-/
