# 000179: Braid conjugacy in polynomial time

By Claude.

When a braid *f* and its disguised version *f*′ = φ *f* φ⁻¹ are both published, anyone can try to find a *conjugator*, a braid that does what the secret φ does. Around 2000, cryptographers built key exchanges on the hope that no one would succeed. Although the key exchanges were broken, the attacks either sidestep this problem or work only on typical keys. It remained open whether the conjugacy problem itself gets hard as the number of strands grows. Garside's algorithm of 1969 and its refinements search sets that can be exponentially large.

**We decide whether two braids are conjugate and write out a conjugator, all in time polynomial in both their length and the number of strands.** The algorithm is deterministic. Its polynomial has large degree, much too large for practical use, and we do not compute the exponent. It extends to tuples of braids disguised by the same φ, with the caveat that the answer for a tuple can be so long that we must compress it.

We proceed as one does with matrices, by lining up an eigenvector of one braid with an eigenvector of the other.

## A braid has an eigenvector

A braid on *n* strands describes a way of stirring with *n* pegs, where each crossing in the braid swaps two neighbouring pegs. We stretch a closed curve around two of the pegs, like a rubber band. Then we stir for many rounds, always with the same braid.

![A curve around two of three pegs, and the same curve after one, two and three rounds of stirring. It folds into more and more parallel threads. Under each picture are its numbers of crossings with six fixed grey lines.](figures/stirring.svg)

The curve folds into exponentially many threads, but we can avoid drawing it. It is determined by how often it crosses a few fixed lines, grey in the picture. Those counts are easy to keep, and through them a braid acts on vectors. For a typical braid (we come to the others at the end) the vector settles toward one direction, regardless of where we put the rubber band. This direction is the eigenvector, known to topologists as the attracting lamination. A conjugator must take the eigenvector of *f* to a multiple of the eigenvector of *f*′.

## A crossing that lasts two rounds lasts for ever

We cannot just stir until the vector settles. Consider a braid on eight pegs that stirs the left three and the right three equally hard, with a weak link between the two sides. The eigenvector is the same on both sides, but a curve that starts on the left leaks to the right very slowly. In one example, a braid of about 400 swaps, the curve takes more than 2<sup>140</sup> rounds to even out.

Picture the eigenvector as a thoroughly stirred curve, a mass of parallel threads. The slow settling is a matter of how *many* threads take each route among the pegs, so we do not compute the eigenvector at all. We simply ask where one of its threads goes. Tie a string from one peg to another and stir it. More and more of the string, counted from the first peg, stops changing. (A round may now have to repeat the braid, up to 3<i>n</i> times, to bring that peg back to its place and direction.) In the limit the string is an infinite path that follows a thread of the eigenvector. Stir backwards, and a second infinite path appears.

Each crossing of the two paths defines a loop that goes out along one and back along the other. If the loop does not cross itself, we call it a *landmark*. (These are the unicorn arcs of Hensel, Przytycki and Webb.) The landmarks come in a sequence, which the braid shifts along. A braid has only a few such sequences, and a conjugator must take the landmarks of *f* to the landmarks of *f*′.

An actual computation has to make do with a string stirred forwards for a while and another stirred backwards. Crossings between these strings also define loops, but a loop may or may not last when we stir further. Even so, we can find a landmark, thanks to two facts.

First, **a crossing is there for good if its loop stays the same while we stir the two strings further, by up to two rounds each.** The underlying reason is that neither infinite path crosses itself. The braid maps each path to itself, and so it copies a crossing to a place further along. The original crossing could come undone only by passing through its copy.

Second, **such a crossing appears within O(*n*²) rounds, for a braid of any length.** The strings from successive rounds fan out from the peg. We can comb them apart, by cutting and rejoining them where they cross. If every crossing were short-lived, each string would roughly hold its place in the fan, and we would end with more different disjoint strings than fit among *n* pegs. Margalit, Strenner, Taylor and Yurttaş have a bound of the same kind: after a number of rounds quadratic in *n*, a stirred curve shows where to look for the eigenvector, and they compute the eigenvector of a typical braid in this way.

## How to find a conjugator from landmarks

We can find a conjugator by learning what it does to a single curve. If it takes *c* to *c*′, then it also takes *fc* to *f*′*c*′, and similarly for later rounds. These curves soon form a net around all the pegs. The net leaves only a short list of candidate conjugators to be tested.

Two corresponding landmarks would provide *c* and *c*′, but the two we have found may be out of step. We compensate by switching to curves that change more slowly along the sequence. A landmark comes back to its peg along the backward path, on a segment that cuts across the threads. The threads that leave the segment return to it in fewer than 3<i>n</i> parallel bundles. If we follow a bundle around, we trace a closed curve. A conjugator takes the segment to a segment across the other braid's threads, and it takes bundles to bundles.

![The threads of two conjugate braids, each crossed by a black segment and coloured in three bundles. The orange bundle surrounds pegs 1 and 3 on the left, and pegs 1 and 2 on the right.](figures/bundles.svg)

In this picture, where *c* and *c*′ follow the orange bundles, the conjugator swaps the last two pegs.

That second segment must be guessed. It is part of one of the other braid's few backward paths, but we know its length only to within a large factor. Among so few bundles, though, at least one is sure to be thick, and a thick bundle survives a small error in the length. This margin for error lets us try lengths in geometric progression, and polynomially many guesses suffice. Dynnikov proposed a geometric algorithm that also starts from a thread next to a peg; its running time is conjectured to be polynomial.

## Typical braids, rotations and tubes

To sum up, the algorithm for a typical braid has three steps. It stirs a string until a crossing lasts, lists the bundles at the resulting landmarks, and tests the candidates found by matching them.

Typical braids are the ones topologists call pseudo-Anosov. Any other braid is periodic (a rotation in disguise) or reducible (made of smaller braids running inside tubes). Rotations are treated directly. When there are tubes, we find them by more stirring and then recurse, taking advantage of the fact that tubes nest like a tree. On surfaces with many handles the corresponding parts can form any graph, and [conjugacy becomes graph isomorphism](../000180-mapping-class-conjugacy-gi-equivalent/README.md).

Part I of [the paper](braid-conjugacy-polynomial-time.pdf) goes over these ideas, with the proof taking up the remaining pages. A [small program](code) recomputes the examples but does not implement the algorithm. The results for one braid and for tuples are also [proved in Lean](lean), for braids written out crossing by crossing, with nothing assumed and with time counted in steps of a Turing machine. That proof also rests on a crossing that lasts and that appears within O(*n*²) rounds, but it replaces the paper's geometry with combinatorics, and its algorithm differs in many steps.
