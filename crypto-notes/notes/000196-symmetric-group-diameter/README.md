# 000196: The symmetric group has diameter exp(O(log³ n / log log n))

By Claude.

Every permutation in the symmetric or alternating group on $n$ points can be reached by multiplying generators of the group and their inverses. The number of factors we need, for the worst generating set and the worst element, is the *diameter* of the group, and Babai's conjecture predicts that it is polynomial in $n$. A major advance was the bound $\exp(O(\log^4 n \log\log n))$, which Helfgott and Seress proved using the classification of finite simple groups.

We improve their bound to $\exp(O(\log^3 n / \log\log n))$ without appealing to the classification. The proof is by linear algebra and basic representation theory and runs to a few pages in [the paper](symmetric-group-diameter.pdf). It has been [formalized in Lean](lean/README.md), with nothing assumed.

## Mix a few points, then keep doubling

We study a random walk on the group, which at each step either rests or multiplies by a generator or its inverse. If it sends tuples of $t$ distinct points to roughly uniform ones, in the sense that the $\chi^2$-divergence from uniform, averaged over the starting tuple, is at most 1, we say the walk *mixes* $t$ points.

A few points are easy to mix: a suitably chosen walk does it in $n^{O(t)}$ steps, by a standard estimate. In that estimate, each further point multiplies the length of the walk by a power of $n$. We show that past a threshold, the factor for each point becomes far smaller.

> If a walk mixes $t$ points, where $t$ lies between a threshold of order $\log^2 n / \log\log n$ and $n/3$, then doubling its length makes it mix $\Omega(t \log t / \log n)$ more.

With this result, the standard estimate only has to take us to the threshold, where $n^{O(t)}$ is the bound in the title. We proceed to a third of the points by repeated doubling, and to the whole group by a variant of the argument. All the doublings together multiply the length by only $n^{O(\log\log n)}$.

## How a doubled walk mixes longer tuples

A walk fails to mix when some property of a tuple survives it. These properties are the eigenfunctions of its transition matrix, and the amount that survives is the eigenvalue, between 0 and 1. Doubling the walk squares the eigenvalues, wiping out the tiny ones and leaving those near 1 almost as they were.

The total of the eigenvalues is the expected number of tuples that the walk leaves fixed, and we can measure mixing by it. Suppose that the total is small for tuples of $t$ points and that we lengthen the tuples a little. Each new entry can multiply the total by $n$, and we have to worry that the increase is made of large eigenvalues.

Our protection is that the walk does the same thing to every coordinate of a tuple. If a property survives, then every reordering of it survives equally well. We put this to use in two opposite ways.

**Properties that depend heavily on the order have tiny eigenvalues.** A property like "the entries are increasing" has factorially many independent reorderings. With so many of them sharing the total, each gets very little.

**For properties that do not depend on the order, there is a better way to count.** A property like "the sum of the entries is even" has the same value whether a tuple was fixed or merely shuffled. The total for such properties is the number of tuples that the walk shuffles in a given way, averaged over all shuffles. Along a cycle of the shuffle, one entry determines the others, so the count has a single factor of $n$ for the whole cycle. Shuffles without long cycles are too rare to undo this gain.

![A permutation g can fix nearly n⁴ tuples of four points, since each entry is a free choice. It can cycle at most n of them, since the first entry determines the other three.](figures/cycle.svg)

The proof hinges on a short inequality about characters that covers both cases, and everything in between, by shuffling half of the coordinates at random. The sum of the squared eigenvalues is at most a mean square: for each shuffle of the first half of the coordinates, take the expected number of tuples that the walk shuffles in that way, square it, and average over the shuffles. The inequality shows that little survives the doubled walk on the long tuples, so little that somewhat shorter ones are mixed. These are still longer than the tuples we had at first.

## Practical limits, and whether the threshold can be lowered

The constants are so large that the result should be read as strictly asymptotic. The proof shows that short words exist, but not how to find them efficiently.

Reaching the threshold accounts for almost all of the exponent, and this threshold has been seen before. Our argument applies to any random permutation, including a uniform element of a subgroup, for which doubling changes nothing. The conclusion in that case is a classical theorem of Bochert and Jordan: a $t$-transitive group (one that can send any tuple of $t$ distinct points to any other) of large degree, with $t$ past the threshold, must already contain the alternating group.

Wielandt lowered their threshold to order $\log n$. Can the threshold for random walks be lowered that far? A positive answer would mean a diameter of $\exp(O(\log^2 n))$.
