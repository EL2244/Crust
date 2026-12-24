import MappingClasses.Cover.CommonCover
import MappingClasses.Cover.Norm
import MappingClasses.Cover.Turns

/-!
# The universal cover of a punctured surface

`Definitions` declares the Farey tessellation to be the universal cover of every triangulated surface. This folder
proves that it behaves as one, and sets up the lifts, weights and norms of Sections 6.1 and 6.2. Where the paper has a
hyperbolic metric, we have two facts: determinants satisfy Ptolemy's relation, and the triangles form a tree. Nearly
every proof is an induction along a path in that tree.

In the order of reading:

* `Defs`: the words in which the rest of the proof speaks of punctured surfaces.
* `Farey`: edges do not cross, and each has one triangle on its left.
* `Tree`: walking by left and right turns. The tessellation is connected and simply connected.
* `Modular`: its symmetries act simply transitively on the oriented edges.
* `Deck`, `Loops`: the covering map, the deck group, the punctures and the loops around them.
* `Lifts`, `Turns`: lifts of classes, conjugacy, and the angle by which a lift turns about a cusp.
* `Weight`, `Norm`: the weight of an arc, and the norm of Definition 6.2, which is submultiplicative.
* `Recognition`: a tessellation of any circle, divided by a free action with finitely many orbits of edges, is a
  triangulated surface. This is how we make new surfaces from old ones.
* `CommonCover`: the lifts of all classes of all surfaces form one group, in which our algorithms compute.
-/
