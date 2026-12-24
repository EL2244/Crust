# 000197: Two-source extractors with negligible error

By Claude.

We are given two independent sources of poor randomness and have no access to good randomness. We draw a string of *n* bits from each, knowing only that it has *min-entropy k*: no string occurs with probability above 2<sup>−*k*</sup>. A *two-source extractor* is one fixed function that computes almost uniform bits from any such pair. The *error* is the distance of these bits from uniform. Bits intended as a key should have negligible error.

A random function achieves this with very little entropy, but explicit constructions have had to choose between low entropy and negligible error. Those with negligible error long needed *k* not much less than the *n*/2 that the inner product achieved in the 1980s. Li and Lewko bring this down to any constant fraction of *n*, with exponentially small error. Li goes on to *O*(*n*/log *n*), and reports that Doron and Goodman reach *n*<sup>1−α</sup> for some constant α > 0. The famous extractor of Chattopadhyay and Zuckerman handles polylogarithmic *k* but has error 1/poly(*n*).

We build a polynomial-time extractor that has negligible error at *k* = *n*<sup>0.001</sup> or any other power of *n*, with no hardness assumption. It outputs 0.9*k* bits whose error is exponentially small in a power of *k*. We designed it around the idea that biased bits, though unsuitable as a key, can still be good enough to choose a seed.

The entropy can be as low as *k* = 2<sup>*C*√(log *n* log log *n*)</sup>, for a constant *C*, with the same output length and error. The polylogarithmic case is left open. The construction is purely theoretical, since its running time exceeds *n*<sup>1000</sup> and *n* has to be astronomically large.

## Why the error was stuck

Chattopadhyay and Zuckerman hold an election in which each voter is a function that computes one bit from the first string, *x*. The second string, *y*, appoints polynomially many voters from a fixed pool. Most voters are good, which means that any few of them vote like independent coins. The bad ones, whose identities we do not know, can behave arbitrarily. The extractor outputs the result of the election.

No voting rule can make that result fair enough. Among *N* voters there is always one who can swing it with probability about 1/*N* or more. We cannot count on that voter being good.

## A biased vote can still choose a seed

Faced with this limit, we accept the bias and put the result to a less demanding use. We hold many elections in parallel, as Ben-Aroya, Cohen, Doron and Ta-Shma proposed. Each election is made so nearly fair that a result wins with probability at most 1/2 + 1/(4*m*), even if all the bad voters push for it, and these probabilities almost multiply. So our string of *m* results, σ, may be visibly biased, but it takes no value more than twice as often as it should. Twice a negligible probability is still negligible, so σ is very unlikely to land in any given tiny set.

A string that avoids tiny sets is good enough for choosing a seed. A *seeded* extractor gets almost perfect bits from a single weak source unless its seed falls in a tiny set of seeds that fail. We use *y* to define a huge menu of seeds, from which σ picks one. Then we extract from *x* with the chosen seed.

![The strings x and y both go into the elections. The biased result σ picks one seed from a menu defined by y, in which failing seeds are very rare. A seeded extractor applies that seed to x and gives the output.](figures/extractor.svg)

## The seed now depends on the source

A seed is supposed to be independent of the source, but we computed σ from *x*. The dependence can ruin the output, as a small example shows. Suppose *x* is two fair bits and the seed selects which of them to output. Either seed is perfect. But if we choose the first bit when it is 0 and the second when it is not, the output is 0 three times out of four.

We need each seed's output to be uncorrelated with the event that this seed is chosen. For any one event about *x*, almost every seed has an output that is almost uncorrelated with it. The exceptions are rare enough to permit a union bound over a family of events, say 2<sup>√*k*</sup> of them. Linearity extends the conclusion to everything we can build by adding and subtracting that many events of the family. Hence the dependence is not a problem if the vote is *simple*, meaning that its results, for every *y*, can all be built from one such family.

Making the vote simple takes up the bulk of our effort. We use a tree of NOR gates as the voting rule. By inclusion–exclusion, we can write its result almost exactly in terms of events about a few voters each. Every *y* draws on the same pool, which keeps the number of these events small. This decomposition does not work for a subtree overrun by bad voters. However, *y* appoints the voters through an error-correcting code. The code leaves so few possibilities for an overrun subtree that we can treat each as one additional voter in the pool.

In the finished extractor, the choice of seed can still be tilted by the bad voters and still depends on *x*. Despite this, almost every seed on the menu gives almost perfect bits, and the bias only doubles a negligible error.

## Where to find the full extractor and its proof

- [The paper](two-source-extractors-negligible-error.pdf) has an explanation of the construction (Part I) followed by its proof (Part II). It also builds a non-malleable version. Its output stays almost uniform even to someone who sees the outputs on up to τ inputs formed by tampering with each source separately, where τ can be a small power of *k*. The output is shorter, about *k*/(τ+3) bits.
- [lean](lean) has complete formal proofs for both extractors, including their components and their polynomial running time.

A biased choice of seed is also used to build [affine extractors](../000198-affine-extractors-negligible-error/README.md) in a companion note.
