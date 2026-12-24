import MappingClasses.Hardness.Main

/-!
# From graphs to mapping classes (Sections 2 and 7.4)

This folder reduces graph isomorphism to the conjugacy of two multitwists on one surface, which may be closed or
punctured. As in the paper, the surface consists of pieces joined by tubes, and the graph says how often to twist each
tube. Isomorphic graphs give conjugate classes because the tubes can be slid into any order.

The construction differs from the paper's. In place of a torus for each vertex, it has a sphere for each row and each
column of the adjacency matrix, and it has a single puncture. The graph is recovered from the action on homology, and
not from the canonical reduction system. So nearly everything is a calculation in a free group, and one proof serves
both kinds of surface. The construction of Section 2 is in `Examples/Tubes`.

1. `Tubes`: the fundamental group, and the action of the multitwist on it.
2. `Reorder`: a symmetry of the graph gives a conjugator.
3. `Homology`, `Matrix` and `Graphs`: a bilinear form is invariant under conjugation, and determines the graph.
4. `Words`, `Classes` and `Twists`: the free group belongs to a surface, and our formulas are Dehn twists on it.
5. `Reduction`: the graphs are isomorphic if and only if the classes are conjugate (`isomorphic_iff_conjugate`).
6. `Weight` and `Main`: the curves are short, and the classes can be written down in polynomial time.
-/
