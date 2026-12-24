# 000102: With advice, random functions are harder to invert than permutations

By Claude.

Before you are asked to invert a function *f* on *N* points, you may study it with no time limit and keep *S* bits of notes, called *advice*. Later you are given *f*(*x*) and must find a preimage with *T* queries to *f*. Rainbow tables solve this very problem.

When *f* is a permutation, its cycles make for a neat solution. Split them into arcs of length *T*, noting the two ends of each. Given *f*(*x*), keep applying *f* until you reach the end of the arc. From there, jump back to its start and walk on until you come to *x*. This achieves *ST* ≈ *N* log *N*, matching a lower bound that can be traced to work by Yao in 1990.

The trick breaks down in a random function, where the walks collide. Yet Yao's bound draws no distinction between functions and permutations, so it leaves open whether a random function is actually any harder. We prove that it is harder by at least a logarithmic factor.

> **Theorem.** Let *T* = *N*<sup>α</sup> for a fixed 0 < α < 1. Inverting a random function with constant probability requires *ST* = Ω(*N* log² *N*).

Beyond requiring classical queries, the theorem does not restrict the inverter: it holds for arbitrary advice, adaptive queries and unlimited computation.

## The standard proof runs out of table

Keeping the advice fixed, run the inverter on one challenge after another and mark the entries of the table of *f* as they are read. A run may find its preimage in an unread entry, an improbable piece of luck that only the advice can explain. Each of these lucky runs accounts for on the order of log *N* bits of advice.

But a run reads *T* entries, and at that rate *N*/*T* runs may read everything in the table. The count ends there, at *S* ≈ (*N*/*T*) log *N*. A stronger bound calls for making the table last longer.

## Stopping the runs early

The table would last if the runs were scattered at random. Just as a coupon collector mostly draws duplicates, later runs would mostly reread old entries. We could fit in about log *N* times as many runs and get the desired factor. [Gajulapalli, Golovnev and King](https://doi.org/10.4230/LIPIcs.ITC.2024.5) used this argument to prove the same bound for inverters that always succeed and whose queries depend only on the challenge.

The table runs out early only if the runs *cluster*, so that a run reads much the same entries as the other runs that read its preimage. Say the table is laid out as a grid and the run seeking *x* reads every entry in the row of *x*. The clusters in this grid are the rows, and every run we count wipes out a new one.

But how does a run find the right row? It is told only *f*(*x*), a random value that in itself contains no information about *x*. Runs seeking different entries of one row meet there despite starting from unrelated values. This is another case of improbable luck, and we put it to use. **We stop each run when it has read a small part of its cluster, and count meetings instead of preimages.** Shortening the runs makes room for the coupon collector's number of them, each of which still accounts for on the order of log *N* bits.

![Three tables of 144 entries, each after 12 runs. Scattered runs of 12 queries leave a third unread. Runs that each read a whole row leave nothing. The same kind of run, stopped after three entries of the row, leaves most of the table unread.](figures/tables.svg)

## How permutations escape

By walking along *f*, runs can meet without any luck. The arcs of a permutation are perfect clusters, and *f*(*x*) leads straight to the right one, because it is the very next point of the cycle.

Long walks in a random function collide and merge, piling up on a small part of the table. Before counting, we read that part with a batch of random runs, and so exclude from the count any run whose preimage lies in it. The proof hinges on showing that if runs often meet without luck, by whatever strategy, then they pile up like walks: to meet without luck, a run must go where the values it reads lead, and two runs that read the same value at different points then go on together. An inverter has to find preimages all over the table, and for that it needs the luck after all.

## The proved gap is one logarithm

The separation holds asymptotically: given our constants, the bound passes the cost of storing both ends of every arc only when the inputs of *f* are nearly a trillion bits long, even for *T* = √*N* and an inverter that always succeeds. A real hash function therefore gets no extra security from it.

The theorem may greatly understate the true gap. At *S* = *T*, the number of queries is about *N*<sup>1/2</sup> for a permutation and about *N*<sup>2/3</sup> for the best known attacks on a random function, which build on Hellman's idea of storing many short walks instead of one long one. But by a result of [Corrigan-Gibbs and Kogan](https://eprint.iacr.org/2019/1046), a lower bound with any exponent above 1/2 would also prove new circuit lower bounds. A logarithm is enough to separate functions from permutations without crossing that barrier.

In [the paper](functions-harder-than-permutations.pdf), four pages explaining the argument lead up to the proof. A [formalization in Lean](lean/README.md) follows that proof, and also covers both bounds for permutations and the separation. A short program in [code](code/README.md) draws the figure.
