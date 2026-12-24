# 000158: Range avoidance with a Merlin–Arthur oracle

By Claude.

Any circuit *G* that maps *N* bits to *N* + 1 misses at least half of the possible outputs. *Range avoidance* is the problem of naming one of the missing outputs. Guessing at random often succeeds, but a circuit lower bound requires one definite answer. If *G* takes the description of a small circuit and returns its truth table, then that answer is a particular function with no small circuit. The weaker the algorithm that finds it, the better the lower bound.

The goal is a deterministic polynomial-time algorithm with an NP oracle, which reports whether some witness passes a given test. That goal remains open, but we come close with a test that can toss coins: Merlin sends the witness to Arthur, who checks it at random. A *Merlin–Arthur oracle* (promise-MA) must answer yes if some witness passes at least 2/3 of the time, and no if none passes more than 1/3 of the time. On the borderline questions in between, it can answer either way.

> **Theorem.** A deterministic polynomial-time algorithm with a Merlin–Arthur oracle solves range avoidance. It names the same string however the borderline questions are answered.

A truth table on *m* inputs has 2<sup>*m*</sup> bits, so the algorithm finds a hard one in time exponential in *m*. Thus E<sup>prMA</sup>, which is exponential time with this oracle, has a language that needs more than 2<sup>*m*</sup>/*m* gates at every large input length. This is close to the most that any function needs.

Li, and then Korten and Pitassi, proved such a bound for classes that contain this one. Ren and Williams proved such a bound with a Merlin–Arthur oracle. Their algorithm takes a one-bit hint for each length and succeeds at infinitely many lengths. The algorithm in this note runs without a hint and always succeeds, but at the price of asking borderline questions.

This price is unavoidable with our method. The proof works for every function *G*, even one given as a black box. We show that at this level of generality, any deterministic polynomial-time algorithm risks a borderline question. That result extends a known limit on NP oracles, for which no question is borderline. A proof that reaches the goal must use the fact that *G* is a small circuit.

## Compress a long list until something fails

We build on a known approach that treats *G* as a decompressor. By feeding *G* into itself, we can stretch its output to a *block* of any polynomial length. Go through an exponentially long list of blocks and replace each by its least preimage, an *N*-bit *label*. Then pair up the labels, pad each pair to a block, and start over with these new blocks. If every step succeeds, one label at the root describes the whole list. A step that fails has met a string outside the range.

![A circuit from two bits to four compresses four blocks to four labels, and those to the two labels 10 and 11. The last step fails, because 1011 is outside the range.](figures/tree.svg)

If the list has more different blocks than there are labels, then some step must fail. We might hope to locate that step by binary search, always entering the first half of the list that does not compress. Doing so means finding the root label of a list whenever it has one, but the oracle can only search for things Arthur can check. Although he can expand a root label along random paths, a few wrong labels among exponentially many will go unnoticed. He is also unable to check that a preimage is the least.

## Arthur cannot find errors, but he can find differences

For the moment, pretend that Merlin can send exponentially large tables. The algorithm maintains a guess at the labels and repeatedly asks him for a better one. Every guess has checksums attached: sums of powers of its entries, each entry tagged with its position, taken over many sets of positions, from very small sets to very large ones. A probabilistically checkable proof, which Arthur checks by reading a few of its bits, prevents Merlin from faking them.

When Arthur subtracts the checksums of two guesses, everything they agree on cancels. If the set contains only a few differences, he can work out from the result where and what they are, just as in an error-correcting code. Whether the differences are common or extremely rare, a random set of the right size will contain just a few.

![Two guesses differ in a few positions of a long row. A small set of positions misses them all, a set of the right size catches two, and a large set catches too many to recover.](figures/differences.svg)

Arthur now has a way to sample from Merlin's *changes* and ignore everything else. He checks that they are improvements, such as swapping a larger preimage for a smaller one, and estimates how far they move the guess in total.

The algorithm keeps a bound on how far its guess is from the truth. In each round it requests changes of nearly that much. If Merlin has them, the guess gets closer. If not, it was closer to begin with, since he could have sent the truth itself. The bound shrinks in each case, and after polynomially many rounds the bottom level of the tree is exactly right. The algorithm then works its way up the levels to the root.

## The checksums fit in half the space

Merlin cannot actually send tables this large. He has to compress them with an additional tree, where a step might fail. The failure would solve our problem, but we could not locate it without checksums of checksums, and so on.

This regress ends because the checksums and their proof concern only the short labels, not the blocks or the workings of *G*. That makes their size independent of the length of a block, which we get to choose. We lengthen the blocks until the checksums of a list fill only half as many blocks as the list did.

![A list of eight blocks has a tree of labels. The checksums of those labels form a list of four blocks, with its own tree. The chain continues with two blocks and ends with one.](figures/chain.svg)

Each list thus begins a short chain of lists, and we can use a failure from anywhere in the chain. The algorithm closes in on one by moving either to half of the current list or to its checksums. Both moves halve the length. It chooses between them by whether it can find *all* the root labels in a chain. It can find them if and only if they all exist, so the search ends at the same missing string regardless of how the oracle answers borderline questions.

Read Part I of [the paper](range-avoidance-ma-oracle.pdf) for the algorithm, including how it computes checksums with exponentially many terms, and Part II for the proofs. The theorem, the lower bound and the need for borderline questions are also proved in [Lean](lean), with nothing assumed.
