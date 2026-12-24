# 000180: Conjugacy of mapping classes is equivalent to graph isomorphism

By Claude.

A twist is made by cutting a surface along a circle, giving one side a full turn, and gluing it back. It is one example of an invertible map from the surface to itself. Such maps, taken up to continuous deformation, are called *mapping classes*. Very complicated ones can be built by composing only a few twists. Two mapping classes are *conjugate* if they are the same map after a change of coordinates (mirror images are not allowed). On a torus, conjugacy is a classical question about 2×2 integer matrices. This note studies how hard the question gets for two sequences of twists on a surface with many handles.

**When the surface is part of the input, deciding conjugacy is exactly as hard as graph isomorphism.** Each problem reduces to the other in polynomial time, so by Babai's quasipolynomial-time algorithm for graph isomorphism, conjugacy can be decided in at most quasipolynomial time. The problems are equivalent because a mapping class decomposes into pieces. Any two pieces can be compared in polynomial time, which leaves the graph that joins them as the only hard part.

## A graph encoded in tori and twisted tubes

Any connected graph defines a surface, with a torus for each vertex and a tube for each edge. It also defines a map that gives every tube one right-handed twist.

![A graph with four vertices and four edges, and the surface made from it: four tori joined by four tubes, with an orange circle around each tube.](figures/graph-to-surface.svg)

The map determines which circles it twists along. Consequently a change of coordinates between two such maps has to take tubes to tubes and tori to tori, and one exists exactly when the graphs are isomorphic. This completes the easy direction, from graphs to maps.

## The pieces of a mapping class and their graph

In the other direction, every mapping class has a similar structure, by the theory of Nielsen and Thurston. A canonical set of circles, possibly empty, cuts the surface into pieces. Aside from possibly permuting the pieces, the map acts on each of them in one of two ways. On a given piece it is either *periodic*, like a rotation, or *pseudo-Anosov*, stretching the piece in one direction and squeezing it in another.

We build on the algorithms of our [note on braids](../000179-braid-conjugacy-polynomial-time/README.md) to find the circles and to decide whether two pseudo-Anosov maps are conjugate. Periodic maps are classified by a list of numbers, which we compute. All this information can be drawn as a graph. Each piece is a vertex, labelled with its map up to conjugacy, and each circle is an edge, labelled with the amount of twisting there. Extra edges record how these are permuted.

The graph is not finished yet, because a piece is more constrained than a vertex. The edges at a vertex can be matched up in any order. A piece has *ends* where it was cut, and the only way to rearrange them is by a *symmetry*: a change of coordinates on the piece that preserves its map. Mosher and Bell compare mapping classes by tracking these ends, and we follow them.

![Two surfaces, each made of two pieces joined by four tubes, with the ends numbered 1 to 4. On the left the tubes run straight. On the right the middle two cross.](figures/two-gluings.svg)

The same pseudo-Anosov map acts on all four pieces in the picture. It swaps end 1 with 4, and 2 with 3. The two mapping classes have the same labelled graph. But the crossing could be undone only if some symmetry swapped 2 and 3 while leaving 1 and 4 in place. We have chosen a map with no such symmetry, so the mapping classes are not conjugate.

## Writing the symmetries into the graph

We need the graph to show which rearrangements each piece allows. This is easy for periodic pieces, since they allow everything that respects how the map permutes and rotates the ends.

A pseudo-Anosov piece is nearly rigid. Its only symmetries are the powers of its map, combined with a short list of others. Even so, there can be too many to write down. If the map permutes 100 ends in cycles of the prime lengths 2, 3, 5, …, 23, then its powers arrange them in over 200 million ways.

Each cycle is like a dial, and the map advances all the dials by one step. Some settings may be out of reach. Dials of lengths 4 and 6, for example, have either both moved an odd number of steps or both moved an even number. Still, the Chinese remainder theorem guarantees that **a setting can be reached if it can be reached on every two dials.**

Hence we only have to look at pairs of ends, and a graph is good at describing pairs. Draw an arrow from each end of the piece to every other, using the same colour for two arrows when some power of the map takes one to the other. The rearrangements that preserve every colour are exactly the powers, a known property of cyclic permutation groups.

In the example, the arrows 1 → 2 and 4 → 3 share a colour. Drawn on each piece, they make the crossing visible.

![The ends of the same pieces as dots, joined by orange lines for the tubes and by blue arrows from 1 to 2 and from 4 to 3. On the left they form two loops, and on the right a single loop.](figures/two-graphs.svg)

We also take the other symmetries into account and make the colours correspond from piece to piece, but that is only bookkeeping. The two finished graphs are isomorphic if and only if the mapping classes are conjugate.

## Polynomial time with a bounded number of handles

The surface needs a different handle for each independent cycle in the graph of pieces. So if the number of handles is bounded, that graph is nearly a tree, and we decide conjugacy in polynomial time. This holds even if the surface has many *punctures*, or removed points, which just count as further ends. For one fixed surface, polynomial time has been announced by Bell and Webb, and reportedly by Margalit, Strenner and Yurttaş.

Punctures are in fact useful, because our algorithms need at least one as a landmark. On a surface without punctures we have to make one, in a place adapted to the map. For a pseudo-Anosov map, that place is one of the few points where the direction of stretching branches. The search for these places takes up half of the proof.

In all our algorithms for conjugacy, the polynomials are far too large for practical use. Another limitation is that in general we only answer yes or no, although for a pseudo-Anosov map we also find the change of coordinates.

Part I of [the paper](mapping-class-conjugacy-gi-equivalent.pdf) introduces the ideas, and the proof follows in Part II. A [short program](code/README.md) draws the paper's figure of a grid, formed by curves lying nearly along the directions of stretching and squeezing, around a point where the direction of stretching branches. The equivalence and the polynomial time bounds are also [proved in Lean](lean), with nothing assumed and with time counted in steps of a Turing machine. That proof defines mapping classes combinatorially, and includes the surface topology that it needs. It has the paper's outline, but finds the pieces and the places for a puncture by other means, and encodes a graph in spheres in place of tori. The quasipolynomial bound is proved there too, given two published theorems on finite groups.
