# 000079: A one-way function from worst-case Max-Cut

By Claude.

Very little of cryptography works without a one-way function, one that is easy to compute but hard to invert on *random* inputs. Cryptographers have long hoped to build one from an NP-hard problem, assuming only that *some* of its instances are hard. This note does so, with the caveat that we have to assume they are very hard.

We work with weighted Max-Cut. An instance is a graph on *N* vertices with *N*-bit weights on its edges, and the vertices are to be split into two sides so that the edges between them weigh as much as possible. Trying every cut takes time 2<sup>*N*</sup>. **If the worst case needs time 2<sup>0.906*N*</sup> for all large *N*, then one-way functions exist.** The function in our proof is explicit and subexponentially hard to invert: for some small constant ε, no algorithm running in time 2<sup>ε*N*</sup> inverts it with probability 2<sup>−ε*N*</sup>.

The theorem is a long way from cryptography based on P ≠ NP. But it makes no assumption about random graphs, and it comes, unexpectedly, from the barrier that usually stands in the way of such results.

## Run the barrier backwards

Suppose we could solve a problem by calling an *inverter*, an algorithm that breaks our function. Usually an all-powerful prover could then play the inverter to convince us, in a few messages, that an instance has *no* solution. The barrier is that nobody expects this to be possible in polynomial time for an NP-hard problem.

We may take exponential time to solve Max-Cut, though, and on that scale such proofs do exist. The problem can be reduced to deciding whether any cut has a given target weight. Ryan Williams found a way to *count* the cuts of that weight in time about 2<sup>0.8*N*</sup>, provided the weights are short. Our weights are too long for that and have to be shortened, say by reducing them modulo a prime. Some cuts hit the target only after shortening, and these *false positives* get into the count. Following Carmosino et al., we ask the prover for a list of them and check each one. A list as long as the count proves that there is no solution.

Our idea is to begin with this proof and have the inverter do the prover's job. Any algorithm that breaks the function can then be made into a fast algorithm for Max-Cut.

## Make the prover's job random

Fix the sides of about nine tenths of the vertices. The small cut problem that remains is a *piece*. There are about 2<sup>0.9*N*</sup> pieces, few enough for a fast inverter to search each one for false positives. Unfortunately, the inverter works only on random puzzles, and the pieces are anything but random. We do have a choice in how the weights are shortened, and that choice decides which cuts are false positives.

A standard trick makes the weights into vectors over a finite field and moves the target to zero. Now draw one piece *R* with random weights. This piece is a *mask*, and it sets the rule for shortening the weight of each cut. A cut might weigh (3, 1) in the mask and (*x*, *y*) in one of our pieces, *W*. Its shortened weight is then the single number *x* − 3*y*. That number is zero for a solution, but also for (3, 1), (6, 2), (9, 3) and so on, and these are the false positives. The rule varies with the cut but not with the piece, so Williams's algorithm can still count in all the pieces at once.

If our cut is a false positive with weight (6, 2), then it weighs zero in *W* − 2*R*. The difference *W* − 2*R* is perfectly random for every *W*, so it is a puzzle the inverter can search. All the multiples of the mask except zero behave this way. Going through these multiples, the inverter can find everything we counted *except* the solutions, exactly as we asked the prover to do.

![The weight of one cut in each of many pieces, drawn as points in a plane. The count shows that four points lie on the line x = 3y. The inverter lists the three at (3, 1), (6, 2) and (9, 3). So the fourth is at zero, and is a solution.](figures/mask.svg)

## The inverter's puzzle as a function

The example used one mask to shorten two numbers to one. Long weights take many masks, and the function is simply the puzzle that these masks set for the inverter. In outline:

> Take a random weighted graph, some random masks and a secret cut. Output the graph, the masks and the shortened weight of the cut.

Trying every secret cut is the best classical attack we know.

Where the outline has a graph and masks, the exact function has much larger random tables. With tables we can disguise a puzzle and ask again, so that even an unreliable inverter eventually lists every false positive. The tables also take the function far past any usable size. It has about *N*<sup>650</sup> input bits, or *N*<sup>17</sup> if we assume the exponent 0.95.

## Is Max-Cut that hard?

Possibly not. The assumption is not known to follow from any standard conjecture, and the only evidence for it is that no algorithm we know refutes it. The recent subexponential algorithms for 3-SAT leave it standing, because these long sums take far more than *N* variables when written as a formula in the usual way. But faster algorithms have also been announced for shortest paths and for cliques in hypergraphs. Max-Cut reduces to both, and through those reductions a large enough speedup for either would refute the assumption. These speedups are much too small for that. Quantum search is already faster than the bound, so the only attackers the theorem considers are classical.

## The paper and a related key exchange

[The paper](owf-from-worst-case-max-cut.pdf) spends about eight pages on the reduction and the attacks before it comes to the exact function and the proof. The theorem is also [proved in Lean](lean/README.md) with Mathlib, for that exact function and at the level of individual circuit gates and program steps. The formal proof assumes one published result, a bound on matrix multiplication, and uses it only to obtain the numerical exponents.

The work builds on [our note on Merkle's puzzles](../000076-merkle-puzzles-from-3sum-apsp/README.md). That note makes a key exchange out of worst-case 3SUM by letting the attacker list false positives.
