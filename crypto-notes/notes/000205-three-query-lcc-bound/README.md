# 000205: Reed–Muller codes are optimal for three-query local correction

By Claude.

A table lists all the values of a quadratic polynomial in *r* variables, computed modulo 5. Even if an adversary corrupts 1% of the table, you can recover any entry by reading just three others. You choose a random line through the point you want, and fit a parabola to the entries at three more points on that line. Most likely, none of the three is corrupted.

Tables like this make up the quadratic Reed–Muller code, the standard example of a code that is *locally correctable* with three queries. The code is extremely inefficient. It uses a table of *n* = 5<sup>*r*</sup> entries to store only about *r*²/2 coefficients, or on the order of log² *n* bits.

One may wonder whether a different code could be more efficient. If the goal is to recover just the symbols of the original message, then much shorter codes exist, found by Yekhanin and Efremenko. But if the goal is to recover every entry reliably, then the parabola is optimal up to a constant factor.

> **Theorem.** A code of length *n* over a fixed alphabet stores only O(log² *n*) bits if it can be corrected with three queries, from a constant fraction of errors, with success probability 3/4.

For linear codes, the theorem holds with any success probability better than guessing. This belongs to a line of work begun by Kothari and Manohar and continued by Yankovitz and by Alrabiah and Guruswami, whose bound for binary codes was within a factor of log log *n* of optimal. Janzer and Manohar removed that factor and settled the binary linear case. Our argument for linear codes takes a different route, covers every finite field, and gives the best possible dependence on the error fraction. For nonlinear codes the 3/4 is essential to our proof, and the best earlier bound at that success probability was about *n*<sup>1/3</sup>.

## The two logarithms for binary linear codes

In a binary linear code with *k* message bits, each position holds the XOR of some of those bits. A position therefore corresponds to a vector in *k* dimensions that marks which bits it uses. For the code to be correctable, every position *i* must be a sum of three others, *i* = *a* + *b* + *c*, in many disjoint ways.

Now look at the sum of several random positions. A position is specified by log *n* bits, so each summand puts at most log *n* bits of entropy into the sum. This entropy per summand accounts for the first logarithm.

We will take the entropy out again, one dimension at a time. A direction is *blurred* if a shift in that direction has little effect on the distribution of the sum. Whenever we collapse a blurred direction, treating a sum and its shift as the same, we remove one dimension and about one bit of entropy. This limits *k* to about log *n* × log *n*, provided that with log *n* summands we can go on finding blurred directions until we have removed all *k* dimensions.

We can see that this condition holds by showing the sum to an observer and asking which position was added last. If *b* is the only summand, there is just one candidate. Things are different if *i* was added before it. Modulo 2, the relation above can be rearranged as

*i* + *b* = *c* + *a*,

so from the observer's point of view, the last position could have been *a*. Every summand pairs up positions like this, and the partner of a candidate also becomes a candidate.

![Five rows of dots, one dot for each position. In the first row only b is a candidate. In each of the next three rows another summand joins every candidate to a new partner, giving two, four and eight candidates. In the last row the partners are candidates already, and the doubling stalls.](figures/doubling.svg)

The doubling stalls only if the partners were candidates already, so that a sum ending in *a* looks like a sum ending in *b*. If that happens, the direction from *a* to *b* is blurred and we collapse it. The collapse can only take information away from the observer, so we keep the candidates we have built up.

In short, every step either removes a dimension or adds a summand that doubles the candidates. The candidates can double only log *n* times before they fill all *n* positions. The number of doublings accounts for the second logarithm.

## Quantum copies as a substitute for the sum

In a nonlinear code, positions are not vectors and cannot be added. Quantum information offers an alternative, as it did in Kerenidis and de Wolf's bound for two queries. A codeword written with signs ±1 is a vector in *n* dimensions and thus a quantum state of log *n* qubits. If the code is linear, *t* copies of a random codeword have exactly the same entropy as a sum of *t* random positions. Unlike the sum, copies make sense whether the code is linear or not.

Our proof pursues this idea with a somewhat larger state that records how the corrector acts on the codeword. We add copies instead of summands, and the counterpart of the number of candidates, the information that the copies carry about a few further copies, must again stop growing within about log *n* steps. When it does, we use the corrector's pairing of positions to show that measuring the copies yields a clue to the codeword. A constant number of such clues determine it almost completely.

The copies total only about log² *n* qubits, though. Since a measurement cannot extract more bits than there are qubits, there were only about log² *n* bits to learn in the first place.

## Dimension bounds over the reals

Both arguments rely on the alphabet being small. For linear codes whose symbols are real numbers, the published bound on the dimension *k* was close to √*n*. Our bound is O(log³ *n* log log *n*) and applies over every field. Alrabiah and Guruswami's proof counts the vectors of the *k*-dimensional space. Over the reals that space has infinitely many vectors, so we count the independent polynomials on it instead. We also construct real codes of dimension about log *n* / log log *n*, and the construction works over every field. Dvir describes real codes of this dimension that are corrected along quadratic curves. Stade achieves the same dimension over every field with a simple code of linear forms on an integer grid, similar to our construction.

## Open cases: lower success probability or more queries

Repetition involves extra queries, so it cannot be used to raise the success probability to 3/4. This leaves open the possibility that a nonlinear code with the customary success probability of 2/3 outperforms Reed–Muller. Even at 3/4, the bound we prove for nonlinear codes has a huge constant, exponential in the inverse of the error fraction.

The question for four queries is wide open. Cubic polynomials store log³ *n* bits, while the best bounds are still powers of *n*. For any code whose corrector rarely fails, our method lowers the exponent from 1/2 to 1/3. Lin lowered it from 1/2 to 1/3 for binary linear codes.

[The paper](three-query-lcc-bound.pdf) devotes about ten pages to explaining the three arguments before it turns to the complete proofs. Our upper bounds, the code over every field and codes that attain log² *n* are also [proved in Lean](lean/README.md), with no assumptions.
