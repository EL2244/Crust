# Lower bounds for stateless wallets: Lean

Theorem 20 of [Lower bounds for stateless wallets](../../../notes/wallets/memoryless-wallet-barriers.md) counts the commitments that a joint payment needs when pairs of parties hide their amounts under shared pads. Two files prove the steps of its proof that are about graphs.

Parties are vertices, and the pairs whose pads one check covers are edges, given as a symmetric, irreflexive relation. `single c d` says that the end `c` of the edge `cd` has a commitment to that edge's pad alone.

- `one_bad`, in `OneBadEdge.lean`, is the last step of Theorem 20(a). Suppose that every edge with an end `c` outside `{a, b}` has a single commitment at `c`. Then `ab` is the only edge that can have no single commitment at either end.
- `star`, in `StarStep.lean`, is the graph step of Theorem 20(c). Let `a` have a neighbor. Suppose that, for each neighbor `b` of `a`, every other vertex that has a neighbor is joined only to `a` or only to `b`. Then all edges share one vertex.

`GraphWitness.lean` builds instances of both (`star_member`, `one_bad_member`, a triangle in which the edge `ab` is the exception). It also builds three graphs in which no vertex lies on every edge. They show why `star` lets no other vertex be joined to both `a` and `b` (`star_needs_one_neighbor`), why `a` needs a neighbor (`star_needs_neighbor`), and why the rule is asked for every neighbor of `a` (`star_needs_every_neighbor`).

The statements are pure combinatorics, and the files import no library. The replay argument that supplies their hypotheses, with its probabilities and its random oracle, is proved in the text.
