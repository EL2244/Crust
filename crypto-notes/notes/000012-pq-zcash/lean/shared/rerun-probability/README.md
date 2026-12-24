# Finite probability for rewinding

These lemmas support the rewinding arguments for [proof aggregation](../../../notes/recursion/native-challenge-aggregation.md) and for [wallet proofs that encrypt their witnesses](../../../notes/recursion/registered-escrow-leaves.md). In the namespace `ChallengeRewinding`, a probability `Pr` is a sum of nonnegative weights over a finite type, and `iid` is the product weight of independent samples. Both pages use these and their basic rules. The first also uses four lemmas of [FiniteProbability.lean](FiniteWeights/FiniteProbability.lean).

- `missing_mass`: one more sample rarely shows anything new. Let each of $n$ independent samples from one distribution hold a set, and let $G$ be an event, invariant under permuting the samples, on which their union has at most $B$ elements. The probability that $G$ occurs and a given sample holds an element that no other holds is at most $B/n$.
- `marginal`: under a product of weights that each sum to 1, a function of one coordinate has the mean that it has under that coordinate's weight.
- `flip_exists`: if a predicate on $0,\ldots,r$ is false at 0 and true at $r$, then it is false at some $i$ and true at $i+1$.
- `weak_points`: for nonnegative $c$ and $g$, call a state $s$ weak if a run uses it with probability below $`c\,g(s)`$. A run uses some weak state with probability at most $c\sum_s g(s)$.

[ExpectedReruns.lean](FiniteWeights/ExpectedReruns.lean) counts reruns, for both pages. `ecost` is the expected cost of drawing samples until $k$ are useful, stopped after $n$ draws. For every $n$, it is at most $k$ times the mean cost of a draw, over the probability that a draw is useful (`wald`). This is exact in the limit for $k=1$ (`ecost_one`), and exact when every draw is useful and $n=k$ (`ecost_all`). If the loop at a state is entered only when the first run visits and uses it, that probability cancels, and all the loops together cost at most $k$ times the expected sum of costs over the visited states (`total_cost`).

The model is abstract: it does not build the runs from an oracle machine, or connect the sets to hash collisions.
