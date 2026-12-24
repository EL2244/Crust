# Lean for the barriers to rerandomizing proofs

These files prove Lemmas 1 and 2, the general case of Lemma 3, and Theorem 1 of [the barriers to rerandomizing proofs in the random-oracle model](../../../notes/zero-knowledge/rerandomising-proof-barriers.md): if the scheme is complete, inputs can be simulated with no trapdoor by programming the oracle, even after the distinguisher has queried it, and outputs cannot be linked to valid inputs even by whoever made them, then a prover with no witness is accepted. Names are in the namespace `RerandBarriers`.

## The model

In [Oracles.lean](CheatingProver/Oracles.lean), an algorithm (`Alg`) is a tree that returns a value, queries the oracle at a point, or draws from a distribution. `Alg.run` gives its output and the set of points queried, and `Alg.Asks` bounds its queries on every path, repeats included. Tables are partial functions, and `atop t G` is $t\triangleright G$. `resample` is Lemma 2, for any run whose distribution depends on the oracle only at the points that it lists, and `loc_run` shows that the runs of algorithms are of that kind.

[Games.lean](CheatingProver/Games.lean) has the page's definitions. A `Scheme` is the setup, the sampler of statements, the four algorithms and the simulator. `Scheme.gamma`, `Scheme.Unlinkable` and `Scheme.ZeroKnowledge` are Definitions 2, 4 and 11. `cheat` is the cheater of Section C, and `Scheme.cheatS` is the prover of Theorem 1, whose arguments are the string and the statement. `Scheme.linker` is the adversary of Claim 3, and `Scheme.tester` the distinguisher for one session. The bound $T$ is assumed for a public run, and for $\mathsf{Rerand}$ and $`\mathsf{Check}_{out}`$ on any input. The cheater looks up all the points of a session, old ones included, within the same bound on queries.

Queries are counted and time is not. A private oracle is drawn whole, where an efficient program would draw it lazily. The prover of Theorem 1 calls the simulator and the public algorithms, and is as efficient as they are. When the simulator is efficient and witnesses are hard to find, the theorem says something about forgery; this is the step to Corollary 1 on the page.

## The theorems

They are in [Barrier.lean](CheatingProver/Barrier.lean), with $\eta$ and $`q^{*}`$ as on the page.

- `acceptance` is Lemma 3. Its one hypothesis on privacy is a bound on the advantage of `Scheme.linker`.
- `no_witness_of_reductions` is the bound of Theorem 1, given bounds on the advantages of `Scheme.linker` and of the $M$ testers. This form applies to computational security, once the running time of those programs is read off their text, with private oracles drawn lazily.
- `no_witness` takes the errors against all adversaries with $`q^{*}`$ queries and unbounded time, and adds that the prover makes at most $M(N-1)T$ queries. `asks_linker` and `asks_tester` show that the reductions keep to $`q^{*}`$.
- `first_row` puts in the sizes and errors of the first row of the table in Section I. The prover is then accepted with probability at least $3/8$.

The proofs are in [Sessions.lean](CheatingProver/Sessions.lean), [Acceptance.lean](CheatingProver/Acceptance.lean) and [Linking.lean](CheatingProver/Linking.lean). Where the page applies Lemma 1, they track the expected number of points of $Z$ seen so far. This number rises by at least the probability of a new point at each step, and is at most $|Z|$ at the end.

## A scheme that meets the hypotheses, and two that do not

[Schnorr.lean](CheatingProver/Schnorr.lean) takes as inputs Fiat–Shamir proofs of a preimage under an injective linear map from $W$, with challenges in a finite field $K$. They meet Definition 11 with error $q/|W|$, by a simulator that programs one point (`schnorr_zk`).

- Let the rerandomizer check its input and output the oracle's value at the statement, a point that all proofs of it share. The scheme is complete and perfectly unlinkable (`vouch_gamma`, `vouch_unlinkable`), and Theorem 1 applies (`vouch_cheated`). A prover that does not query the oracle is accepted with probability at most $1/|K|$ (`vouch_needs_oracle`), so the cheater has to learn that value. With $|W|=2^{256}$ the scheme meets the hypotheses of `first_row` (`vouch_first_row`).
- If the rerandomizer passes the input on, and witnesses are nonzero, the prover of Theorem 1 is accepted with probability at most $1/|K|$ (`passOn_resists`), and the scheme loses the unlinkability game within $`q^{*}`$ queries (`passOn_linkable`).
- If the simulator's inputs fail the check, that prover is always rejected, and a tester with no queries wins the zero-knowledge game (`blunt_fails`).

## Lemma 1

[Disjointness.lean](RerandBarrierCounting/Disjointness.lean) has Lemma 1, in the namespace `RerandBarriers.FreshIndex`. An index $j$ is `Fresh` if $P_j\cap Z$ is not contained in the union of the earlier $P_i$. At most $|Z|$ indices are fresh (`fresh_card_le`), and that many can be (`all_fresh`). `indexGuess` is the lemma, with $N$ for its $n$, for any joint distribution of $Z$ and the $P_j$ on a finite sample space: if $|Z|\le q$ at every outcome, a uniform and independent index is fresh with probability at most $q/N$. The independence of the index is built into the statement, which gives every index weight $1/N$ at every outcome.
