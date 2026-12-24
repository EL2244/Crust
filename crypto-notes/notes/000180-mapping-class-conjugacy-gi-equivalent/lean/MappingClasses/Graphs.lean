import MappingClasses.Graphs.Main
import MappingClasses.Graphs.Quasipolynomial

/-!
# From pieces to graphs (Sections 3 and 7.4)

This folder turns two classes that have been cut into pieces into two graphs, which are isomorphic exactly if the ends
of the pieces can be matched (`canFind_graphs`). The difficulty is that a piece allows only some permutations of its
ends. A periodic piece allows all that respect its rotation types and its map. A pseudo-Anosov piece allows a few cosets
of a cyclic group. That group may be too large to list, but it is determined by its orbits on pairs.

The idea is in four files, which contain no topology.

1. `Diagram`: the finite data about two classes with which Section 7.3 ends.
2. `Dials`: cyclic permutation groups are 2-closed, by the Chinese remainder theorem.
3. `Iso` and `Colourings`: the cosets become colourings of pairs, and the data become two relational structures.

The others connect it with surfaces on one side and with graphs on the other.

4. `Ends`: which bijections between ends are induced by conjugators. `Union` and `OfDissections` then compute the data.
5. `Structures` and `Leaves`: relational structures become coloured graphs, and those become plain graphs.
6. `Main` puts the steps together, and `Quasipolynomial` applies the fast test for graph isomorphism.
-/
