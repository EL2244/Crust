# Hidden proof layers that add no random-oracle heuristic

A hash-based proof consists mostly of Merkle openings and long messages. A familiar way to shrink it is to keep these back, and to show in a second, smaller proof that they exist and would pass. We call the first proof a *hidden layer*. The saving has a price in the security argument, which treats the hidden layer's hash as a random oracle although the next layer's circuit computes it. Each hidden layer thus costs one more use of the random-oracle heuristic. Can we have the small proof without paying that?

For soundness against classical attackers, we can. Our hidden layers commit with SHAKE256, and ask of it only a quantitative form of collision resistance. The layers draw all their challenges from one oracle, which no circuit computes. The prover is forced to feed that oracle a Reed–Solomon encoding of the proofs that it claims to have verified, so an extractor can read them from the log of queries. Rewinding appears only in the argument that this extractor rarely fails.

We try this on the [tower design](../systems/tower-specification.md), which stacks four fixed levels of proof and ends in one *block proof* for all the payments of a block. In our prototype, the block proof for up to 512 payments falls from 95 kB to 21.6 kB, and the design still uses the heuristic four times. That proof takes about 12 times as much work to make, and 23 times as long to check. The theorems need hypotheses on the circuits that we test but do not prove, and the proof that it hides its witness is also classical, programs the oracle and assumes a pseudorandom function.

## 1. The idea

### Why a hidden layer costs a heuristic

A block proof claims that certain other proofs, its *children*, are valid. A security argument must extract the children, and then go on to extract from them. With a single layer this is easy. The prover builds its Merkle tree by querying the oracle, so the log of queries holds what it committed to. The extractor reads it there *straight-line*, without rerunning the prover.

Now hide that layer under another. The last layer's extractor gives only the last layer's witness, which is the few openings of the hidden tree that a verifier would have read. To see the rest, one usually treats the hidden tree's hash as code in one stage of the argument and as an oracle in the next. For the outermost hash the heuristic has a justification, since an attack that uses the hash as a black box can have its calls rerouted to an oracle (Section 5 of [the short tower of proofs](../recursion/short-proof-tower.md)). We have none for a hidden layer's hash, whose code even the honest prover uses.

The extractor could instead rewind the prover and collect openings until it has enough, as in the analysis of Kilian's protocol by [Chiesa, Dall'Agnol, Guan and Spooner](https://eprint.iacr.org/2023/1737). But it would then run the adversary many times over, and the children would have to withstand an adversary that much larger. Appendix B follows that route. Here we keep the extractor straight-line.

### Making the prover show its work

We make the prover put the children into the log of the last layer's oracle, G. Suppose that the children are the 1,024 coefficients of a polynomial $P$, so that any 1,024 values of $P$ determine them. The prover evaluates $P$ at $2^{20}$ points, and hashes each pair $(y,P(y))$ with G to a 20-bit *tag*. It then hashes a nonce to 13 *targets*, also of 20 bits, and must show 13 pairs whose tags are the targets.

An honest prover's tags cover about 63% of the 20-bit values, so about one nonce in 400 works. A prover that has hashed fewer than 1,024 values of $P$ covers less than $2^{-10}$ of them, and a nonce puts all 13 targets there with probability below $2^{-130}$. Thirteen true pairs are therefore evidence that the log holds enough to recover $P$.

Forcing a witness through an oracle goes back to Pass (CRYPTO 2003) and to [Fischlin](https://doi.org/10.1007/11535218_10), and [Ganesh et al.](https://eprint.iacr.org/2022/1618) keep the proof short by doing it with a polynomial encoding. Our *matched tags* are close to the approximate lower bound arguments of [Chaidos, Kiayias, Reyzin and Zinovyev](https://eprint.iacr.org/2023/1655). To use them in a hidden layer, we have three problems to solve.

*The pairs shown must be true.* A value of $P$ is a linear function of the table that the hidden layer commits to. That layer already proves a linear claim about its table, so we add the shown values to the claim, with random weights.

*The log may be full of junk.* A prover can hash any number of false pairs beside the true ones. So we cut the data into a few polynomials, say four, and tag their four values at $y$ together. Only afterwards does G choose a random combination of the four. True values agree with the combination and false ones almost never do, so whoever knows the combination can filter the log. It is about a quarter as long as the data, and the prover hands it over in the same way, with tags of its own. After a few such *levels* it is short enough to sit in the last layer's witness. Our extractor, the *reader*, starts there and works back. In the 21.6 kB proof, four levels take about 41,000 field elements down to 417.

*"True" must mean something.* Nobody extracts the hidden table, and a collision-resistant root does not by itself define one. The analysis defines it by a thought experiment, as [Chiesa, Guan, Wang and Wu](https://eprint.iacr.org/2026/2209) do for interactive arguments: rerun the adversary from the moment of commitment, and take each entry from the first successful rerun that opens it. This table is independent of the challenges that follow in the real run. If the real run's openings agree with it, the usual soundness argument applies. If one of them disagrees, we hold two openings of one commitment, and hence a collision.

### The result

Let all parties together make $Q$ classical queries to G and run in time $T$. Assume that the reduction that we build from the adversary finds a SHAKE256 collision with probability at most its expected time divided by a *work factor* $\mathsf{W}$. For one hidden layer, under the hypotheses of Section 3, Theorem 6 says that the reader misses the children of an accepted proof with probability at most

```math
Q^2 2^{-257}+2Q\varepsilon+\mathsf{J}+\frac{T\,(1+Q\max_j l_j2^{-g_j})}{\mathsf{W}}.
```

The first two terms are the usual ones, for collisions in G and for lucky challenges, and our parameters are chosen for $\varepsilon\le 2^{-132}$. The term $\mathsf{J}$ is for junk that survives the filter, and is below $2^{-4}$ even at $Q=2^{126}$. The last term pays for the rewinding. Round $j$ of the hidden layer commits to $l_j$ values, and the prover must do $g_j$ bits of proof of work to get its challenge. We ask for enough that $l_j2^{-g_j}\le 2^{2.5}$, which leaves a small multiple of $TQ/\mathsf{W}$. Since this is quadratic in the adversary's effort, the hidden digests have 64 bytes where 32 are usual, and we take $\mathsf{W}=2^{254.6}$, as for an ideal sponge.

Theorem 8 covers more hidden layers. With two, as in the 21.6 kB proof, the last term is about $`1.39\cdot 2^{3.2}\,TQ/\mathsf{W}`$. That proof also sorts the siblings in its last Merkle tree to save bytes, which multiplies the first term by 5/3. Section 6 adds the terms for the tower's lower proofs, and for $T$ between $Q$ and $2Q$ the sum reaches 1 at about $2^{125}$ queries. That is what "125 bits" means on this page. The sum takes every hash as ideal and charges nothing for a use of the heuristic, so it serves as a check on parameters.

## 2. Sizes and costs

In the tower design, a payment is proved by *wallet proofs* under SHAKE128, one of which verifies a further proof, the history proof. A miner verifies wallet proofs in the *slots* of *batch proofs*, under BLAKE3. [The tower's block proof](../short-proofs/short-tower-block.md) verifies the batches under BLAKE2b, which is our G. Each of these four levels uses the heuristic once, and all four uses stay. The three lower ones are for hashes that the next level's circuit computes, so like a hidden layer's they have no justification by rerouting. A use of the heuristic only carries a bound on attacks over to the real hash, and makes no claim of knowledge there.

[The untagged proof](../short-proofs/recursive-backend-block-proof.md), or *terminal*, replaces that block proof by two or three layers. Layer 0 verifies the batches, which are its children. The last layer, and an optional hidden layer before it, each prove the Keccak computations that open the layer below. There each hidden layer adds a heuristic. The *tagged proof* of this page takes those layers, gives the hidden ones SHAKE256 commitments, and adds matched tags.

A payment has four *actions* (spends or outputs), and a batch has 1,024 slots. [Our prototype](../../code/zero-knowledge/hidden-proof-layers) lets the block prover drop any slots, and has fast, middle and slow parameters, which trade proving time for bytes. A further parameter set is for blocks that take all the slots of a batch in their order. It keeps to the plain description of Sections 3 to 5, without the three refinements of Section 6.

| Proof | Hidden layers | Heuristics | Size, kB | Proving, core-seconds | Verifying, ms |
| --- | --- | --- | --- | --- | --- |
| *Up to 512 payments* | | | | | |
| The tower's block proof | 0 | 4 | 95 | 0.9 | 3.4 |
| Untagged, fast | 1 | 5 | 17.7 | 11 | 71 |
| Untagged, middle | 1 | 5 | 16.5 | 35 | 74 |
| Untagged, slow | 1 | 5 | 16.1 | 106 | 70 |
| **Tagged, fast** | 2 | 4 | **21.6** | 11 | 77 |
| Tagged, middle | 2 | 4 | 19.9 | 42 | 80 |
| Tagged, slow | 2 | 4 | 19.2 | 115 | 74 |
| Tagged, one hidden layer | 1 | 4 | 25.0 | 15 | 71 |
| *1,024 payments, slots in their order* | | | | | |
| The tower's block proof | 0 | 4 | 93 | 0.9 | 3.5 |
| Untagged, fast | 1 | 5 | 17.7 | 11 | 72 |
| Tagged, plain | 2 | 4 | 22.0 | 16 | 94 |

The table gives measurements of [the tagged proofs](../../code/zero-knowledge/hidden-proof-layers/blocks-times.out) and of [the others](../../code/short-proofs/recursive-backend-block-proof/blocks-times.out) on a Xeon Platinum 8375C. All the proofs are masked, to hide their witnesses. The layered provers run on twelve cores, with waits counted, and the tower's prover and all checks run on one. The figures assume that the circuit files are already loaded. They are means over five proofs, except the row of 93 kB, which comes from one run. At 512 payments, the five take different choices from one batch of distinct payments. Proving starts from finished batches, with the layered provers' slots already matched to the payments, and a full batch takes [4.9 s](../../code/shared/wallet-proof/batch/times.out) on one core. The last layer of the proof with one hidden layer is not tuned for size.

Doing without the fifth heuristic thus costs 3.1 to 3.9 kB at 512 payments. In the 21.6 kB proof [we compute](../../code/zero-knowledge/hidden-proof-layers/bounds/tag_levels.out) that the tags take 2.3 kB, and cost the prover about $2^{25}$ queries. The proof is about 1.2 times the [17.7 kB](../../code/shared/tachyon-sizes/tachyon_sizes.out) of Tachyon's block proof, and grows slowly with the block. With the fast parameters, 1,536 payments from two batches take 23.2 kB and 3,072 from four take 23.8 kB, against 101 and 108 kB for the tower's block proof.

The main cost is time. Against the tower's block proof, the 21.6 kB proof takes 12 times as much work to make, and 23 times as long to verify. With both provers on twelve cores, it takes 1.2 s of elapsed time against 0.14 s, and uses 0.9 GB of memory. On AVX2 in place of AVX-512, a check takes 0.22 s with 256-bit GFNI and carry-less multiplication, and 1.2 s without them. If a rival block arrives, the proof has to be made again.

The security argument has its own price. The heuristic is granted only case by case (Section 5 of [the short tower of proofs](../recursion/short-proof-tower.md)), and we extend it from the tower's own circuits to those of our layers, none of which computes G. The count of its uses is unchanged, but the one for G now carries more, because our reduction resamples G and rewinds the ledger. Our reader recovers less than the tower's extractor does (Section 6). The tower's theorems about the whole ledger, its Lean proof and its weak bound against quantum attackers do not carry over.

Hiding also rests on more. Our simulator programs G, and we assume that a keyed mode of SHAKE256 is a pseudorandom function (Theorem 11). The tower's block proof, with a prover that tests its challenges early, is witness indistinguishable for every hash, given true randomness and some assumptions on its layout (Theorem 10 of [what two masked proofs hide](masked-proof-hiding.md)).

## 3. The model

Write $K=\text{GF}(2^{128})$, $\mathsf{q}=|K|$ and $p=2^{-256}$. P is the prover and V the verifier, which may accept several parameter sets. Most other letters are local to a section.

### Hashes and layers

G is a random function on 128-byte inputs, each made of a domain label, a 32-byte chain value and 88 bytes of data. Its outputs have 64 bytes. For a longer answer, a query is repeated with output numbers $0,1,\ldots$, and the queries that differ only in this number form a *family*. A longer input enters 88 bytes at a time through *absorb queries*, which are counted in the label and return only a new state. Chain states, and the digests of the last layer, have 32 bytes.

The hash $h$ is SHAKE256 with 64 bytes of output. It and every other hash are ordinary code. Neither $h$ nor any relation being proved queries G, and all checks are deterministic.

A proof has hidden layers $0,\ldots,L$ and a last layer F. Each is a public-coin interactive oracle proof, which gets its challenges from a *chain* of *round queries* in its own part of G's domain. A chain starts from the *circuit files* (the verifier's fixed data), the statement, all bits sent so far and the last state of the chain below. Everything sent is absorbed before the next challenge.

Output 0 of a round query gives the next state, and its family gives the challenge. In round $j$, other bytes of output 0 give $g_j$ test bits that V requires to be zero. P searches for a nonce that passes, which is called *grinding*. A round's *error after grinding* is $2^{-g_j}$ times the density of its bad challenges.

F hashes its Merkle tree with G and sends its openings, as usual. A hidden layer sends its short messages in the clear, and only the $h$-digest of each *long message*. It commits to a tree by listing the tree's roots in a long message, the *cap* (the untagged proof's *crown*). The *cells* of a round are its long message and any columns (Merkle leaves) under it. An *opening* of a cell consists of the long message and, for a column, the path and the column itself. It is *valid* if it hashes to the digest that was sent. All lengths are fixed, so two valid openings that give one cell different values yield a collision of $h$.

The *body* of layer $d$ is the set of openings that its verifier $V_d$ reads. The next layer proves that a body exists whose calls of $h$ are all computed correctly, padding and capacity included, and which $V_d$ accepts. Layer 0 proves constraints on a table that holds the children. We write Chk for the check that the children must pass, run outside the circuit.

### Hypotheses on the layers

We need round-by-round soundness: each prefix of a transcript fixes a small set of *bad* challenges, and a cheater must hit one. A prefix may have erased cells.

- **(R)** F is round-by-round knowledge sound. An efficient extractor finds a witness in every accepted run with no bad challenge.
- **(R′)** In a hidden layer, the prefix before a certain challenge $c_2$ fixes a table $`W^{*}`$, or none. In an accepted run with no bad challenge, $`W^{*}`$ is a witness. It need not be efficiently computable.
- **(R″)** A hidden layer can take on further linear claims about $`W^{*}`$, in a *merge round* after $c_2$. The precise form follows this list.
- **(C)** A witness of the layer above layer $d$ decodes to a valid body that $V_d$ accepts, and a witness of layer 0 decodes to children that pass Chk. With several hidden layers, the decoding has the form given in Section 5.
- **(G)** The circuit files list a vector $f_1$ of $K$-linear forms in the table of layer 0, from which the children can be rebuilt. That is, they give an acyclic program Reb which, on a witness, computes from $f_1$, the statement, constants and earlier words each 128-bit word that Chk reads.

For (R″), recall that a layer keeps a running claim about its table, as sumcheck does. Let $\text{err}$ be the *error* of this claim just before the merge round's own message: the claimed value minus the true one, in the round's field. We may add to the claim any linear weights on $`W^{*}`$ and any value. These may depend on further challenges, which the round draws for them and uses nowhere else. The error after the round must then have the form

```math
\omega\,(e_0+\text{error of the added claim})+\partial.
```

Here $e_0$ is an affine function of the round's own challenges, which is fixed before them and is nonzero if $\text{err}\ne 0$. Either $\omega=1$ and $\partial=0$, or $\omega$ is another challenge of the round and $\partial$ is fixed before the challenges. The later rounds keep their soundness errors, though their bad challenges may depend on what was added. In an accepted run with no bad challenge, $`W^{*}`$ exists, the new error is 0, and $`W^{*}`$ is a witness if $\text{err}=0$. From now on $V_d$ includes the added claims.

A merge round may also draw a random linear map into another field, and apply it to this error. What is added must not depend on this map. The probability that the map cancels the error, together with any masking term added after it, counts in the round's own soundness error.

Circuit files are *conforming* if all five hypotheses hold. The first three come from [the untagged proof](../short-proofs/recursive-backend-block-proof.md): (R) and (R′) are its Theorems 3, 3′ and 6, the soundness parts of 7 and 7′, and Lemma 9, and (R″) follows from its Lemma 2 and the remark after its Theorem 3.

In layer 0, the merge round is the round $\mathsf{T}$ over $K$ that ends the front, since we keep to adders of two operands. By the proof of that lemma its error is $`e_0=\text{err}+\langle\delta,\rho+B\rangle`$, which is affine in the challenge $\rho$ and is the zero function only if $\text{err}=0$, and added terms pass through with coefficient 1. With one level, $\omega=1$, the round draws the map into the layer's field, and the mask's term joins after it (Theorem 7 there). The remark then makes the new claim true of $`W^{*}`$ in an accepted run with no bad challenge. The other hidden layers take on only the claim of Section 5, which is linear in the table's symbols over the layer's own field. Their merge round is the last round $\mathsf{S}$, whose error is affine in the same way. Section 6 treats two levels.

The layers use the [projected-quotient test](../short-proofs/projected-quotient-testing.md), in which the prover's answer to one early random sample singles out at most one rational function close to the committed rows. The table $`W^{*}`$ is read off that function, and $c_2$ is the first challenge after the answer (Section 6 adapts this to a two-level layer). Only F may take the staggered form in Section 3.3 of the untagged proof. An erased column counts as an absent point and an erased long message as 0, and an accepting run reads neither. Hypotheses (C) and (G) are claims about particular files, to which Sections 6 and 8 return.

### The collision assumption

- **(W)** Each theorem builds from the adversary one or more reductions that look for a collision of $h$. We assume of each that its probability of success is at most its expected time divided by $\mathsf{W}$. Memory is free.

This cannot hold of every program, since some program has a collision written into it. We assume it of the explicit reductions, and count the adversary's code and precomputation in its time.

The assumption follows from one about strict time. Take the program that picks $n\le\Lambda$ uniformly, repeats the reduction with fresh randomness for $n$ steps, and then starts afresh for $\Lambda-n$ steps. If it succeeds with probability at most 1/2, then (W) holds with $\mathsf{W}=\Lambda/\sqrt{2}$, by Lemma 4(ii) of [the ledger theorem with no oracle in any circuit](../systems/ledger-theorem-no-oracle.md). For an ideal sponge we count the collision probability as $\Lambda^2(2^{-513}+2^{-512})$, following Appendix C there. This is 0.43 at $\Lambda=2^{255.1}$, so we take $\mathsf{W}=2^{254.6}$.

### The game

An adversary, which may run wallets, interacts with a ledger that reaches G only by making and checking proofs. Both have bounded running time, honest grinding included, and both can be reset. The count $Q$ includes everyone's queries. The time $T$ is a strict bound on one run, in the same unit as $\mathsf{W}$. It includes sampling G, running V, running F's extractor and the reader once for each statement, and the decoders and arithmetic of Lemma 7.

A *failure* is an accepted proof for which the reader does not return children that pass Chk. This is the event that matters to the tower. A simulator can run the adversary, answer its queries, and hand the reader's children to an ideal verifier that accepts only passing children. If there is no failure, it reproduces every event of the real game (the classical part of Theorem 1 of [the short tower of proofs](../recursion/short-proof-tower.md)). This simulator is straight-line. Only the reduction rewinds, and it holds everyone's seeds.

The last layer is handled in the standard way. Sort the queries into classes by their labels, and say that a query *names* the digests and states in its input.

**Lemma 1 (logs).** Suppose that in the chains and in F's tree, a query names at most one value of each class, and none of its own class. Let $\varepsilon_F$ be F's largest error after grinding. Then, except with probability $Q^2p/2+Q\varepsilon_F$, each round query has one history, no query that names a state is older than that state, and F's extractor returns a witness for each accepted proof. The witness holds a valid body that $V_L$ accepts, and the long message $f$ of Section 4 (for $L\ge 1$, by the form of (C) in Section 5).

*Proof.* Say that a new answer *clashes* if it equals a value of its class that an older query returned or named. Each older query offers at most one such value, so clashes have probability at most $Q^2p/2$. Without them, a new query changes no existing history. So the prefix behind a round query of F, with the columns that are missing from the log erased, is fixed when the query is made, and its challenge is fresh. Now use (R) and (C). ∎

## 4. Matched tags

### The protocol

The tags sit in layer 0, after $c_2$ has fixed the table and before the merge round. They come in levels $i=1,\ldots,\ell$, and level $i$ turns a vector $f_i$ into a shorter one, $`f_{i+1}`$. The first is the $f_1$ of (G). A level's *key* $\kappa_i$ is the chain's state when the level begins. Each level has its own parameters.

| Parameter | Meaning | First level of the 21.6 kB proof |
| --- | --- | --- |
| $A\le 5$ | Rows into which $f_i$ is cut | 4 |
| $k$ | Coefficients in a row | 10,291 |
| $N$ | Size of the domain, a set of nonzero points of $K$ | 6,963,200 |
| $B$ | Possible values of a tag | 21,262,214 |
| $t$ | Targets | 12 |
| $e$ | Points at which junk is allowed to survive | 29 |
| $j\le e+1$ | Coefficients in each multiplier of the combination | 17 |

1. **Tag.** P cuts $f_i$ into consecutive rows $`P_0,\ldots,P_{A-1}\in K[X]_{<k}`$, filling empty places with the constant 0. The *symbol* at a point $y$ is $`(P_0(y),\ldots,P_{A-1}(y))`$. For each point of the domain, P makes the *tag query* $G(i;\kappa_i;y,\text{symbol})$, with $y$ given as an index in the label. The answer holds a nearly uniform tag in $[B]$ and a 32-byte digest.
2. **Match.** A *nonce query* $G(i;\kappa_i;\text{nonce})$ gives $t$ independent targets in $[B]$, each taking any one value with probability at most $\beta\approx 1/B$. P sends a nonce and $t$ distinct points of the domain, with symbols whose tags are these targets, in the same order. V checks all this.
3. **Fold.** A round query absorbs what P sent, the XOR of the $t$ digests, and nothing else that P can vary. In particular it has no nonce of its own. It gives uniform multipliers $`u_1,\ldots,u_{A-1}\in K[X]_{<j}`$. The next vector is $`f_{i+1}=P_0+\sum_{a\ge 1}u_aP_a`$, which has $k+j-1$ coefficients.

A level costs P $N$ tag queries and about $(1-\exp(-N/B))^{-t}$ nonces, which is $2^{22.1}$ for the level in the table.

Each detail of step 3 closes a gap. The digests force P to hash the symbols that it shows before it learns $u$, so it cannot guess first and look afterwards. The lack of a nonce gives P only one $u$ for each match. And the multipliers are polynomials so that junk needs separate luck at different points. With constants, an error that cancels at one point would cancel at all of them.

The last vector $`f=f_{\ell+1}`$ has $K_e$ coefficients. It is a long message, which is absorbed before the merge round and which F opens.

**The join** ties all this to the table. Let $s_m$ run over the field elements of all the symbols sent. The merge round, whose claim is over $K$, also draws $\nu$, $\xi$ and one $\zeta_m$ for each $s_m$, all uniform in $K$, and adds

```math
\sum_m\zeta_ms_m+\nu\sum_I\xi^If[I]
```

to the claimed value. Once the multipliers are known, the true value of each $s_m$ and $f[I]$ is linear in $f_1$, and so in the table. V works down the levels to express the same sum in true values as a linear form in $f_1$, and adds that form to the claim's weights.

### The reader

The reader takes $f$ from F's extractor. Then, for $i=\ell,\ldots,1$, it recovers $f_i$ from $`f_{i+1}`$.

1. It takes the well-formed tag queries under $\kappa_i$ that were logged before any query in the family that gave $u$.
2. It keeps those whose symbol $s$ satisfies $`s_0+\sum_{a\ge 1}u_a(y)s_a=f_{i+1}(y)`$, and drops any point at which two symbols remain.
3. From any $k+2e$ of the remaining points, or all of them if there are fewer, it decodes each row to a polynomial of degree below $k$.

Finally it runs Reb on $f_1$. The filter is cheap, since $`f_{i+1}`$ and $u$ are encoded once on the whole domain. The reader stores passing children under their circuit files and statement, which are all that Chk reads besides, and neither it nor F's extractor runs again on that pair. So until the first failure, each logged query is scanned once.

### Why the reader succeeds

Lemmas 2 to 5 suppose that "true" already has a meaning. Each key comes with a table $`W^{*}`$, or with none, in which case no symbol is true. The table is a function of the key's history and of randomness independent of G's later answers. We also suppose that no query under a key is older than the key. A binding commitment alone would not supply such a table, and Section 5 constructs one. A star marks a true value, computed from $`W^{*}`$.

**Lemma 2 (join).** If $\text{err}\ne 0$, or a sent element or $f$ is false, then the new error vanishes with probability at most $K_e/\mathsf{q}$ more than the merge round's own soundness error. If $\omega$ is a challenge, read $K_e+1$ for $K_e$.

*Proof.* Let $\delta_m$ and $`\delta'_I`$ be the errors in $s_m$ and $f[I]$. They are fixed before the challenges, as is $e_0$. In $`e_0+\sum\zeta_m\delta_m+\nu\sum\xi^I\delta'_I`$ the monomials are distinct, since $e_0$ does not involve $\nu$, $\xi$ or the $\zeta_m$. So this is a nonzero polynomial in the challenges, of degree at most $K_e$. A challenge $\omega$ raises the degree by one. ∎

For the next two lemmas, call a query for step 3 *proper* if it is made on $t$ true symbols that match the nonce's targets, with the correct XOR. Its time is that of the first query in its family, and "logged" means logged before then. We number the nonces by their first use, whether in a nonce query or in step 3, and draw their targets at that moment.

**Lemma 3 (matching).** The probability that a proper query is made while fewer than $k+e$ true symbols of its level are logged is at most $Q(((k+e-1)\beta)^t+p)$.

*Proof.* For each key, draw in advance the answers to the first true symbol that will be queried, the second, and so on. A new nonce's targets are fresh. So whatever the order of the queries, they all lie among the first $k+e-1$ tags with probability at most $((k+e-1)\beta)^t$. Otherwise one of the symbols sent is not yet in the log, and the XOR was guessed. ∎

For the level in the table, $((k+e-1)\beta)^t$ is $2^{-132.1}$. So the log holds enough true symbols, and it remains to see that few false ones pass the filter.

**Lemma 4 (junk).** Call a logged false symbol at $y$ a *survivor* if it folds to $`f_{i+1}^{*}(y)`$. The probability that a proper query leaves survivors at more than $e$ points is at most $\mathsf{J}$, defined as follows. Give each level the term

```math
(N\beta)^t\,\frac{Q}{j+1}\left(\frac{Q}{\mathsf{q}}\right)^j\frac{(e+1-j)!}{(e+1)!}.
```

For each value of $j$ in use, take the largest term among the levels of all parameter sets with that $j$. Then $\mathsf{J}$ is the sum of these.

*Proof.* A symbol that is wrong by $\delta\ne 0$ survives if $\delta_0+\sum u_a(y)\delta_a=0$. The log precedes $u$, so this has probability at most $1/\mathsf{q}$, independently at any $j$ points. With $n'$ tag queries logged, the expected number of sets of $j$ survivors at distinct points is at most $(n'/\mathsf{q})^j/j!$. Survivors at $e+1$ points would give $\binom{e+1}{j}$ such sets, and Markov's inequality bounds the probability of this for one $u$.

A nonce has at most $(N\beta)^t$ matching tuples of true symbols in expectation. Each gives one proper query, and so one $u$. Number the nonces across all keys. A nonce's first use is a query that is not a tag query, so $n'\le Q-n$ for the $n$-th. Sum over $n$, using $\sum_n(Q-n)^j\le Q^{j+1}/(j+1)$. ∎

**Lemma 5 (reading).** Outside the events of Lemmas 3 and 4, if all the symbols sent and $f$ are true, then the reader recovers $`f_1^{*}`$.

*Proof.* Suppose that the reader has $`f_{i+1}^{*}`$. At least $k+e$ true symbols pass its filter. A point with a survivor is either dropped or false, and there are at most $e$ such points. So at most $e$ of the remaining points are false, and the true ones outnumber them by at least $k$. Unique decoding gives each $`P_a^{*}`$, and hence $`f_i^{*}`$. ∎

## 5. Bounding the reader's failures

### One hidden layer

We now supply the table that Section 4 took for granted. Stop the game at its first failure. At the first query in the family of a round query, whatever its output number, draw the test bits before the rest. A *fork* $s$ is such a moment at which these bits are zero, and nothing else is known of the family's answers. Formally it is the history up to then: the seeds of all parties, the whole of each family already touched, and the zero test bits of the new family. A *rerun* from $s$ continues all parties from there, with fresh answers from G.

A run is *live* through $s$ if it has a failure on a proof whose chain passes through $s$, no query clashes, and F's extractor returns a witness. All this can be tested in time $T$.

Let round $j$ have at most $l_j$ cells. A new family for that round passes its test with probability $2^{-g_j}$, so a query yields at most $2^{-g_j}$ forks in expectation. Let $\varepsilon$ be the largest of $\varepsilon_F$, the bound of Lemma 3 divided by $Q$, and the hidden rounds' errors after grinding, with the added claims included. Errors that belong to one round add, and maxima run over all parameter sets.

**Theorem 6 (one hidden layer).** Let $L=0$, let the circuit files be conforming, and assume (W) and the hypothesis of Lemma 1. Then in the game of Section 3,

```math
\Pr[\text{failure}]\le Q^2p/2+2Q\varepsilon+\mathsf{J}+\frac{T\,(1+Q\max_jl_j2^{-g_j})}{\mathsf{W}}.
```

*Proof.* By Lemma 1 it is enough to bound the probability of a live run.

*The references.* Let $x$ be a cell of the round at a fork $s$. Make independent reruns from $s$ until one is live through $s$ and reads $x$. The *reference* $\text{ref}(s,x)$ is the value of $x$ in the body that F's extractor returns in that rerun. If no such rerun is possible, the cell is erased.

The references at $s$ and at its ancestors, with the bits sent in the clear, form a *candidate* prefix for the hidden layer. (To define it at every fork, follow each state back to the first query that returned it.) The candidate is independent of the challenge at $s$ in the real run, and of all later answers. So a round query draws a bad challenge for its candidate with probability at most its error after grinding. And the candidate's table $`W^{*}`$ is one to which Lemmas 2 to 5 apply. The bound of Lemma 3 has one term for each nonce query of step 2 and each query of step 3. These queries have no bad challenges of their own, so each query is charged $\varepsilon$ only once. Bad challenges and the events of those lemmas therefore have probability at most $Q\varepsilon+\mathsf{J}$ together.

*A failure gives a collision.* Take a live run outside these events, and suppose that its body agrees with the references. Then $V_0$ accepts the candidate, with no bad challenge. By (R′), (R″) and Lemma 2, $`W^{*}`$ is a witness, and the symbols and $f$ are true. By Lemma 5, (G) and (C), the reader returns passing children, which contradicts the failure. So some valid opening differs from its reference. The reduction plays the game and, if the run is live, makes reruns until it has the reference of each cell that was read. It then holds a collision.

*The reduction's time.* Given $s$, let $M$ be the probability that a run from $s$ is live through $s$ and reads $x$. The search for $\text{ref}(s,x)$ takes $1/M$ reruns in expectation, which may be enormous. But the real run calls for that search only with probability $M$. So each pair $(s,x)$ costs at most one rerun in expectation, and the expected number of pairs is at most $Q\max_jl_j2^{-g_j}$. Add the real run, and apply (W). ∎

### More hidden layers

With two hidden layers, F's extractor returns the body of layer 1 only. The body of layer 0 lies in the table of layer 1, which nothing extracts, so the reduction has no openings of layer 0 to compare. But the reduction, unlike the reader, is allowed to rewind. We make each run reveal one field element of information about that table, and the reduction assembles an opening from many runs.

For each layer $d\ge 1$, write its table as a matrix $\Omega$ over a field of $\mathsf{q}'$ elements. The layout is fixed before $c_2$, in such a way that (C) decodes each opening of the layer below from a rectangle of $\Omega$. The family of $c_2$ also gives uniform vectors $a_1$ and $a_2$, and P at once sends $y=a_1\Omega a_2$ in the clear. This claim is added, with a fresh challenge, in a merge round (R″) over that field, at $1/\mathsf{q}'$ more soundness error. As in Lemma 2, the challenges under which a false $y$ leaves no error count as bad, so $y$ is true in an accepted run with no bad challenge.

The reader still needs $f$ straight-line, so $f$ skips the layers in between. After layer 0's merge round P sends the sum $\nu\sum\xi^If[I]$, and F checks it. Thus (C) gives, from F's witness, a valid $f$ with that sum. It is a cell of layer 0 whose value comes from F.

To read a rectangle, move $(a_1,a_2)$ along a line. The true $y$ is then a quadratic in the position on the line, and its leading coefficient depends only on the direction. For example, if only the first entries of $a_1$ and $a_2$ move, at unit speed, that coefficient is the corner entry of $\Omega$. Three true answers determine it. Since the adversary may sometimes lie, we check each quadratic against a fourth answer, and choose the directions so that the leading coefficients form a Reed–Solomon codeword.

**Lemma 7 (Get).** Fix a fork $s$ at $c_2$, a matrix $`\Omega^{*}`$, a rectangle $U$ of $k_1k_2=k\le\mathsf{q}'/2$ entries, and $4\le m\le 64$. Let *junk* be any event that contains $`y\ne a_1\Omega^{*}a_2`$, and let "live" mean live through $s$. There is a procedure Get, applied to a run from $s$, that makes at most $2mk$ reruns in expectation and satisfies

```math
\Pr[\text{live, not junk, Get}\ne\Omega^{*}|_U]\le\alpha\Pr[\text{live, junk}]+\zeta,\qquad\alpha=\frac{2.75}{m-3},\qquad\zeta=\frac{8\binom{m}{3}+12}{\mathsf{q}'}.
```

*Proof.* Index the rows and columns of $U$ from 0. For each of $2k$ distinct field elements $b$, put $u_i=b^i$ and $v_j=b^{k_1j}$ on $U$, and 0 elsewhere, and take the line $(a_1+\tau u,a_2+\tau v)$. On it the true $y$ is a quadratic in $\tau$, with leading coefficient $`\sum_{i,j}\Omega^{*}_{ij}b^{i+k_1j}`$. This is the value at $b$ of the polynomial whose coefficients are $`\Omega^{*}|_U`$, so the $2k$ leading coefficients form a codeword of rate 1/2.

If its run is live, Get does the following for each $b$. It makes reruns from $s$ with $(a_1,a_2)$ uniform on the line, until $m$ of them are live. If exactly one quadratic passes through its own run's answer and three of these, at distinct $\tau$, it records the leading coefficient. Otherwise it records an erasure. Then it decodes the $2k$ records.

The lines of one direction partition the space. On a line where a run is live with probability $\mu$, Get starts with probability $\mu$ and then needs $m/\mu$ reruns in expectation. That makes at most $m$ for each direction.

Let $\phi$ be the share of the line's live runs that are not junk. The probability that the run is live and not junk, while fewer than three of the $m$ reruns are free of junk, is

```math
\mu\phi\Pr[\text{Bin}(m,\phi)<3]\le\frac{1.375\,\mu(1-\phi)}{m-3}.
```

We [check this inequality numerically](../../code/zero-knowledge/hidden-proof-layers/bounds/tag_levels.py) for $4\le m\le 64$. The next two bounds are for events jointly with "live and not junk". Fix a line and count positions from a fixed point of it. Let $\pi(\tau)$ be the probability of that event for a run at position $\tau$. A rerun that is free of junk lies at $\tau$ with probability $\pi(\tau)/\sum\pi$. So the run shares its position with such a rerun, or two of them share theirs, with probability $\sum\pi^2/(\mathsf{q}'\sum\pi)\le 1/\mathsf{q}'$, which makes $6/\mathsf{q}'$ for the four positions. A false quadratic through three reruns meets the true one at most twice, and the run's own position is uniform and independent of the reruns. So the run lies on a false quadratic with probability at most $2\binom{m}{3}/\mathsf{q}'$, and only this case can give a wrong record. Decoding fails only if the erasures plus twice the wrong records exceed $k$. Sum over the $2k$ directions and use Markov's inequality. ∎

What matters is that Get's failures are a small multiple of the runs in which $y$ is false, and the soundness of the upper layer already bounds those. So besides the reruns, each further hidden layer costs a factor $1+\alpha$, which is 1.39 at $m=10$.

**Theorem 8 (several hidden layers).** Let there be $L+1$ hidden layers as just described, under the other hypotheses of Theorem 6. Let $w=(1+\alpha)^L$, let $g'$ be the grinding at $c_2$ in the layers $d\ge 1$, and let $n$ be the sum of $2mk$ over the openings of one body. Then

```math
\Pr[\text{failure}]\le Q^2p/2+Q\varepsilon+wQ\max(\varepsilon,\zeta 2^{-g'})^{+}+\mathsf{J}+\frac{wT\,[L+1+Q\max(l_j2^{-g_j},2n2^{-g'})^{+}]}{\mathsf{W}}.
```

The maxima run over the rounds, and the superscript $+$ means that terms which belong to the same round are added first.

*Proof.* For an opening of layer $d$, let Out be its value from F's extractor if $d=L$, and otherwise its value from Get at layer $d+1$. Define references as before, from the first live rerun that reads the cell and whose Out is valid. Each chain absorbs the last state of the one below, so the forks of all layers lie on one history. For each layer, name three events.

- $`\text{Bad}_d`$: the candidate for layer $d$ meets a bad challenge. $`\text{Bad}_0`$ also includes the events of Lemmas 3 and 4.
- $`\text{Dev}_d`$: a valid Out of layer $d$ differs from its reference.
- $`\text{Jk}_d`$, for $d\ge 1$: the candidate's table is not a witness, or $y$ is false. We let $`\text{Jk}_0`$ always hold.

Put $`P_d=\Pr[\text{live},\text{Jk}_d]`$. We want $P_0$, and work down from $P_L$. At $d=L$, outside $`\text{Dev}_L`$ the verifier accepts the candidate, so $`\text{Jk}_L`$ implies $`\text{Bad}_L`$.

At $`d<L`$, outside $`\text{Jk}_{d+1}`$, the table of layer $d+1$ gives by (C) a valid body that $V_d$ accepts. Let $U$ be the first of its openings whose reference is different or erased. This $U$ depends only on the fork at $c_2$ and the references, so Lemma 7 applies to it, with $`\text{Jk}_{d+1}`$ as junk. Outside that lemma's event, Out returns this valid opening, and $`\text{Dev}_d`$ holds.

If there is no such $U$, then $V_d$ accepts the candidate, and we argue as at $d=L$. At $d=0$ we argue as in Theorem 6, and count it as $`\text{Dev}_0`$ if the $f$ from F differs from its reference. Thus

```math
P_d\le\Pr[\text{Bad}_d]+\Pr[\text{Dev}_d]+(1+\alpha)P_{d+1}+\zeta\cdot\mathbb{E}[\text{forks at }c_2\text{ of layer }d+1].
```

Unrolling multiplies each term by at most $w$, and leaves $\mathsf{J}$ alone, since it occurs only at $d=0$. A query belongs to only one round or tag level of one layer, so the sums over layers become $Q$ times a maximum.

For $`\text{Dev}_d`$, a reduction plays the game, computes Out for the openings of layer $d$ that were read, and then finds the references of those whose Out is valid. As in Theorem 6, the searches for references cost one rerun for each fork and cell.

It remains to count the reruns that Get makes. Let $s'$ be a fork at $c_2$ of layer $d+1$. Its history fixes which cells of layer $d$ a proof through it reads. By Lemma 7, a Get at $s'$ costs at most $2mk$ reruns in expectation, however likely a run is to be live through $s'$. So the Gets of the real run cost at most $n$ reruns for each such fork. A rerun for the cell $x$ at a fork $s$ applies Get only if it is live through $s$ and reads $x$, and then only to the opening of $x$, at the fork $s'$ on its proof's chain. This $s'$ has $s$ as an ancestor, and it has only one ancestor in each round. A rerun from $s$ is distributed as the real run is, and the search for $(s,x)$ makes one in expectation. By Wald's identity, summing over the pairs $(s,x)$ charges each $s'$ once for each opening that it reads, which is $n$ reruns again. Get reads only values sent in the clear, so one Get never needs another. Apply (W) to each of the $L+1$ reductions. ∎

## 6. Applying the theorems to the prototype

To use the theorems, we must choose a vector $f_1$ from which the children can be rebuilt, and grind enough to keep every term of the bound small.

### What is tagged

Layer 0 proves a *program*, an ordered list of hash calls and constraints that runs the batch verifier. Its table holds the intermediate values too, but we need only tag the inputs, since the reader can run the program again. So $f_1$ has one entry for each word of a batch's own statement, which lists what its slots hold, and for each word of its proof's messages, nonces, states, roots and columns, with short inputs packed together. It also holds the bits that say which slots are used, and the index bits with which the program looks up entries of the statement. V computes a weight for each entry of $f_1$, so its work is linear in the size of the children.

Merkle paths need a small trick. The table holds the left and right inputs of each hash call on a path, and a hidden bit says which of them is the sibling. But the other one equals the current node, so in characteristic 2 the sibling is always left + right + current. That is a linear form, and it goes into $f_1$.

**Lemma 9 (rebuilding).** Take an ordered set of words that holds all those that Chk reads. Suppose that each word of the set is either given by $f_1$, the statement or a constant, or defined once from earlier words of the set: by a constraint that equates it with a polynomial in them, as a quotient whose divisor or numerator is forced to be nonzero, by selection on a word that is forced to be a bit, or by a hash call. A word may also be defined only when some such bit is 1, if Chk and later definitions read it only in that case. Suppose also that constraints fix the unused bytes of short inputs. Then (G) holds.

*Proof.* On a witness all constraints and hash calls are correct, so each definition determines its word wherever it is read. Reb evaluates them in order. ∎

[A compiled program](../../code/zero-knowledge/hidden-proof-layers/terminal/cheats.h), which we trust, checks this hypothesis on the circuit files (Section 8).

The statement is that of Theorem 13 of [the untagged proof](../short-proofs/recursive-backend-block-proof.md). It has a list with a pair $(D,S)$ for each payment, standing for its value and its signatures, and a table of *anchors*, the ledger states against which payments may be proved. For each pair, some used slot must hold $(H(D,A'),S)$, where $H$ is a fixed hash and $A'$ is in the table. This implies what the tower's block proof claims, and is a little stricter, since $D$ and $S$ must come from one slot. Our parameter sets also stop at 3,072 payments, against 49,152.

We leave $(D,A')$ out of $f_1$. In a used slot, the look-ups force them to equal the entries of the statement that the index bits select (Lemma 10(a) there). Their constraints equate each word with a polynomial in earlier words that come from the index bits, if the slot's bit is 1. That is a definition under a bit in the sense of Lemma 9, and Reb evaluates it. In an unused slot they are free, and the mechanical check tests that they enter only the call of $H$, its comparison with the slot, and constraints that vanish when the slot is unused. So the value of that call is defined under the same bit, while the contents of every slot come from $f_1$. Chk tests that the used slots cover the list, and reads $(D,A')$ and $H(D,A')$ in no other slot. This is where our reader recovers less than the tower's extractor, which returns $(D,A')$ for every slot. With several batches under one program, $f_1$ strings their entries together. The running claim already scales each batch by a weight, so the join divides by that weight, and V refuses a weight of 0.

### Hashing

Hidden trees are binary, and a node is $h$ of two digests and 7 label bytes, which makes 135 bytes. Every other input has 8 label bytes, then a 32-byte salt if it is a column or the cap of a masked layer, and then its data. None of these has 135 bytes, so none can pass for a node. A label holds the parameter set, the layer, the kind of input and its place: the number of a long message, or the height and index of a node or column, counted across all the trees under one cap, with a mark for which cap. Each $h$-digest that is sent is absorbed whole, with its label, by a query of its own. V limits the number of nodes on the opened paths and pads up to the limit, so that the next layer's circuit has a fixed size. That circuit fixes the labels, the padding, all 512 capacity bits of each call and the links between blocks. That the chains meet the hypothesis of Lemma 1 we take from the untagged proof and Section 3 of [the short tower of proofs](../recursion/short-proof-tower.md). Tag and nonce queries have classes of their own and name only their key, and a query of step 3 names only the state before it. The XOR that it absorbs is data, and serves only in Lemma 3.

### Grinding

*Round errors.* Our parameter sets have $K_e\le 677$, so the join adds about $2^{-118.6}$ at most to the error of the merge round (Lemma 2), and [13.5 bits of grinding](../../code/zero-knowledge/hidden-proof-layers/bounds/reruns.out) bring the sum to $2^{-132}$. We hold the layers' other rounds to the same error. The claim on $y$ is added in a round whose claim error is affine in its challenges. It stays affine, so if nonzero it still vanishes with probability at most $1/\mathsf{q}'$, and the extra term of Section 5 is not needed. A target is cut from 32 bits of the answer. Each of its values comes from $\lfloor 2^{32}/B\rfloor$ of the 32-bit words, and V refuses a nonce that gives any other word, so that $\beta\le 1/B$. With this [we compute](../../code/zero-knowledge/hidden-proof-layers/bounds/round_errors.out) $\varepsilon\le 2^{-132}$.

*References.* A hidden tree has up to about $2^{25}$ columns, and the bound charges one rerun for each of them at each fork. So the round that takes a tree's cap is [ground by 20 to 23 bits](../../code/zero-knowledge/hidden-proof-layers/bounds/reruns.out), and V tests that $l_j2^{-g_j}\le 2^{2.5}$.

*Get.* With two hidden layers, we have $\mathsf{q}'\ge 2^{120}$ and $g'=23$ or 24. At $m=10$ this gives $w=1.39$ and $w\zeta 2^{-g'}\le 2^{-132.6}$. The challenge $c_2$ of layer 1 has a round to itself, so the first maximum in Theorem 8 is $\varepsilon$. The rectangle of an opening is the set of whole rows of $\Omega$ that hold its calls of $h$, which for a column are those on the column, its path and the cap. A row that several openings share counts in $n$ once for each of them. V tests that $n2^{-g'}\le 2^{2.2}$, so that $2n2^{-g'}\le 2^{3.2}$.

### Three refinements

All our parameter sets but the plain one depart from the description so far in three ways.

*Layer 0 is a two-level layer* (Theorems 3′ and 7′ of the untagged proof). It commits to its table in a first tree, folds the table to one row, and commits to that row in a second tree. The table is fixed by P's answers to a few random *probes*, and (R′) holds with $c_2$ the first challenge after those answers. The merge round is again the round $\mathsf{T}$ that ends the front (Section 4.2 there). The added claims enter before the multiplication by $\omega$, which is a further challenge, and $\partial$ is the mask's term. The rounds after it treat the claim as any other: by Lemma 2 there, and the descent in the proof of Theorem 3′, an accepted run with no bad challenge makes it true of the table. This gives (R″). Both trees have cells. Only the first is salted, since the mask makes the folded row safe to reveal whole.

*The last layer is staggered and sorted.* Its test uses two random projections, and draws them in turn (Theorem 5 of [the staggered test](../short-proofs/projected-quotient-staggered.md)), so (R) rests on the staggered form in Section 3.3 of the untagged proof. Its tree orders siblings by their whole digests and grinds the upper nodes (Section 2 of [the terminal's options](../short-proofs/terminal-proof-dials.md)). A node then names two values of one class, against the hypothesis of Lemma 1. The term $Q^2p/2$ becomes $5Q^2p/6$ if a query names at most two roots, and $3Q^2p/4$ if at most one (the lemma on sorted trees there). This costs under 0.01 bit.

*Digests are ground.* Each long message other than a cap carries, in three bytes after its data, the least nonce that makes the last 16 to 18 bits of its digest zero. Those bits are not sent, and V restores them. These bytes count in the input's length. The next layer still checks all 512 bits, and a cell's value is its data without the nonce, so Theorems 6 and 8 stand.

### Counting bits

The bound mixes two units, since $Q$ counts BLAKE2b calls and $\mathsf{W}$ counts Keccak calls. We put $T=uQ$ and leave $u$ as a parameter. For the tower's lower proofs we add $`(23/3)\,Q^22^{-257}+4Q2^{-132}+Q2^{-140}`$. This is the sum of the terms that Section 2 of [the untagged proof](../short-proofs/recursive-backend-block-proof.md) lists for the whole tower, its own block proof included. That count assumes that the batch proofs' [keyed BLAKE3 calls](../systems/hash-modes.md) act as a random oracle, and gives them the larger of the two collision terms named there. With a sorted last tree, [we compute](../../code/zero-knowledge/hidden-proof-layers/bounds/security_bits.out):

| Block proof | $u=1$ | $u=2$ |
| --- | --- | --- |
| The tower's | 126.9 | 126.9 |
| One tagged hidden layer (Theorem 6, with the factor $2^{2.5}$) | 125.8 | 125.4 |
| Two hidden layers (Theorem 8, with the factor $2^{3.2}$) | 125.3 | 124.9 |

The rewinding term dominates, so a factor of 4 in $u$ or $\mathsf{W}$ moves the count by about one bit. For example, the bound of [Jaeger and Tessaro](https://eprint.iacr.org/2020/1213) on expected-time collisions in a random function (their Section 3.3) corresponds to $\mathsf{W}=2^{253.2}$, which would cost 0.6 to 0.7 bit. Asking for probability 1/2 in place of 1 costs half a bit.

The time $T$ also includes the ledger's checks and the reader. The columns of the table assume that the checks of relayed proofs are limited as in Section 6 of [the short tower of proofs](../recursion/short-proof-tower.md). Checking and decoding are then a negligible part of $T$ at $2^{125}$, and $u$ is the time that the adversary and the reader's filter spend on each query. No rule enforces those limits, and without them most of $T$ can go into checks. By the counts there, the check of a wallet proof takes $2^{22.2}$ gates for each of its calls, against $2^{17.2}$ for a Keccak call. With those calls counted in $Q$, this lets $u$ reach about $2^5$, where the last two rows fall to 123.5 and 122.9 bits.

## 7. Hiding

A block proof should hide its witness, which includes the anchor that each payment used. The untagged proof masks layer 0 for this. P tests the challenges, and aborts if they do not suit the mask. Otherwise the messages and columns that $V_0$ reads, its *view*, are uniform among those that it accepts (Theorem 7 there, whose proof allows any claim). The layers above need no masks, since they see only that view, salts and digests.

Tags could leak in two more ways. The symbols shown and the vector $f$ are linear functions of the children. And P's choice of nonce depends on the tags of symbols that it does not show, so someone who could guess those symbols could test the guess. Random *pads*, committed in the table, stop both leaks.

Give each row at each level $t+1$ pads as its top coefficients: $t$ for the symbols shown, and one to keep any single other symbol unguessable. To hide $f$, let $P_0$ at the last level consist wholly of pads, and let the other rows there have degree at most $k-j$, so that $K_e=k$. Every row but that $P_0$ is a *data row*, and we keep at least three at each level.

**Lemma 10 (pads).** Fix the challenges, and any $t+1$ points at each level. Then $f$ and the values of the data rows at these points are jointly uniform, and the values of the last $P_0$ are a function of them. Lemmas 2 to 5 still hold.

*Proof.* Take the levels in order. Whatever $f_i$ is, the pads add to a row a fixed power of $X$ times a uniform polynomial of degree at most $t$, and this is uniform at any $t+1$ nonzero points. Then the last $P_0$ makes $f$ uniform, and $`P_0(y)=f(y)+\sum_{a\ge 1}u_a(y)P_a(y)`$. Lemmas 2 to 5 use only that each row has degree below $k$ and coefficients that are linear forms in the table. Both still hold, as the pads are entries of the table. V includes them in the weights of the join, and the reader drops them from the rows that it decodes. ∎

A symbol that is not shown thus keeps at least 384 bits of entropy. The prototype needs fewer pads. It puts the pads for $f$ at the start of $f_1$, where they stay in row 0 through all the levels.

**Lemma 10′ (fewer pads).** Let the levels have disjoint domains, decreasing $k_i$ and $A\ge 3$. Row 0 holds the first $k_i$ words of $f_i$, with no pads on top. Each other row has $t_i+1$ pads on top and degree at most $k_i-j$, and row 1 of the last level has $`\sum_{i<\ell}t_i`$ more pads. The first $`k_\ell`$ words of $f_1$ are pads $R$. Suppose that the last level's $u_1$ is nonzero at all the points shown at earlier levels. Then the symbols shown and $f$ are uniform, subject to the last level's symbols folding to $f$, and a symbol that is not shown keeps at least 256 bits of entropy. Lemmas 2 to 5 still hold.

*Proof.* Fix the challenges. Since $R$ stays in row 0 with weight 1, the other rows do not depend on it, and their own pads make them uniform at $t_i+1$ points as before. Write the pads of the last row 1 as $X^d\tau(X)$. What remains free is $R$, and the values of $\tau$ at the points shown at earlier levels. Now $f$ is $R$ plus a term affine in $\tau$, so $R$ makes $f$ uniform. At an earlier point $y$, row 0 has the value $f(y)+u_1(y)y^d\tau(y)$ plus fixed terms, and $\tau(y)$ makes that uniform. ∎

P aborts if the condition on $u_1$ fails. Those points are absorbed before $u_1$ is drawn, so this has probability at most $`\sum_{i<\ell}t_i/\mathsf{q}`$, which is below $2^{-122}$ since the sum is at most 39 in [our parameter sets](../../code/zero-knowledge/hidden-proof-layers/bounds/tag_levels.out).

### The simulator

An *attempt* is one run of P through layer 0, to its end or to an abort. We assume the following of honest provers.

- **(H1)** P takes the least nonce that works, caps every search, and breaks ties between points by the least digest. Nothing of an aborted attempt is shown, beyond the fact that it aborted. The provers of the upper layers read only the statement, the body of layer 0, $f$, what was sent in the clear and G.
- **(H2)** P derives all masks, pads and salts from G, by a chain of *key queries* in their own part of G's domain. The first holds a uniform 32-byte secret key, and each later one a state of the chain. The key and these states are used nowhere else, no two attempts under one key absorb the same inputs, and the values are read only from queries after all the inputs are absorbed.
- **(H3)** Each column of layer 0 and its cap have their own salts of 32 bytes, placed as in Section 6. No challenge precedes the cap's digest, which is not ground and which one query holds whole. $V_0$ reads every long message, except that $f$ goes to F when $L\ge 1$. In a two-level layer this concerns the first tree.

The prototype's prover follows these rules. It draws a fresh key from the operating system for each attempt, and absorbs a digest of its inputs.

An unopened column is hidden only by its salt, and $h$ is not an oracle here, so we need an assumption about it. Let $`\text{Adv}_c`$ be the advantage against SHAKE256 as a pseudorandom function, keyed at bytes 8 to 39 of its input, for $c$ keys with one input each, in time about $T$.

The simulator Sim answers each honest attempt from the statement alone.

1. It draws whole answers for the round, absorb and nonce queries of layer 0's chain from the cap's digest on, and one answer for each point of each tag level. It applies P's rules to them, which fixes the nonces, the challenges, the points shown and the columns opened, or else an abort.
2. It samples the symbols and $f$ as in Lemma 10 or 10′, and then a uniform view among those that $V_0$ accepts.
3. It draws salts for the opened columns and the cap, and uniform digests for the other columns. With $h$ it computes the tree, the second tree of a two-level layer, and the digests of the long messages. If these are ground it runs P's searches, and aborts if one fails.
4. It writes the answers into G, at the queries of the chain, at all the nonces tried and at the tag queries of the symbols shown. Then it runs the provers of the upper layers.

In *Ideal*, Sim takes the place of the honest provers. In both games the reader ignores the tag queries of honest attempts, and a failure counts only for a statement on which no honest attempt has yet succeeded.

**Theorem 11 (hiding).** Mask layer 0 as above, with the pads of Lemma 10, and assume (H1)–(H3) and the hypotheses of Theorem 6 or 8. Let honest provers hold true witnesses and make $n_m$ attempts in all, each with $n_0$ salted columns and at most $r$ steps in its chains of key, round and absorb queries. Then for every event $E$ that can be tested in time $T$, the probability of $E$ in the real game exceeds that of "$E$ and no failure" in Ideal by at most the bound of Theorem 6 or 8, plus

```math
\text{Adv}_{n_mn_0}+n_m\text{Adv}_1+Qn_m\big((r+1)p+2^{-384}\big).
```

With the pads and hypotheses of Lemma 10′, read $p$ for $2^{-384}$.

*Proof.* Let $\text{Hit}$ be the event, defined below, until which games 1 and 2 agree with the real game. Outside it, no verifier reaches a key of an honest attempt before that attempt has succeeded. After that, barring a clash, only a chain on the same statement reaches it. So outside $\text{Hit}$ the reader acts as that of Theorem 6 or 8 does, and the theorem bounds the failures in the real game. It remains to bound $\text{Hit}$, and to follow the event $E'$, "$E$ and no failure", which can be tested in time about $T$, through four games. A uniform 32-byte value that only honest attempts hold is met by another query, earlier or later, with probability at most $Qp$.

*Game 1: true randomness.* Answer the key queries from a private random function in place of G. This changes nothing until a query outside these chains holds a key, or one of their states, or two of these states agree. In game 1 no one else reads these values, and each attempt has fresh masks, pads and salts.

*Game 2: answers first.* In each attempt, answer the queries of step 1 privately, from values drawn in advance: one family for each step and nonce, and one answer for each level and point. If the attempt succeeds, write them all into G at its end, at the inputs that P used, and otherwise write and log nothing. This changes nothing until one of these inputs has been queried before the end of the attempt, or is queried at any time if it aborts. This event and that of game 1 make up $\text{Hit}$. We bound it in game 2, where the answers do not depend on the inputs.

Every input but the first holds a state or a key $\kappa_i$ from an earlier private answer, which nothing shows before the end. With the values of game 1, these are at most $r$ for each attempt. The first input holds the cap's digest $d$. In game 2 nothing else in the attempt depends on $d$ or on the cap's salt, and the salt is first used when the attempt is shown. So a distinguisher can ask its function for $d$, run the game until that moment, or to the end if the attempt aborts, and test whether another query holds $d$. For a random function this has probability at most $Q2^{-512}$. So $\text{Hit}$ has probability at most $n_m\text{Adv}_1+Qn_m(r+1)p$.

*Game 3: unopened columns.* The answers now fix the opened positions before any salt is used, and the salt of an unopened column enters only its digest. Replace these digests by uniform values, at the cost of $`\text{Adv}_{n_mn_0}`$.

*Game 4: symbols not shown.* Do not write the tag queries of the symbols that are not shown. This changes nothing until some query holds a key $\kappa_i$, a point $y$ that was not shown, and the true symbol at $y$. In game 4, fix an attempt's answers, and let them pass P's tests. By Lemma 10, $f$ and the data rows at $y$ and at the points shown are jointly uniform. Given the witness and these pads, the layer's own masks, which are independent of them, make the view uniform among those that $V_0$ accepts, by Theorem 7 of the untagged proof, or Theorem 7′ for two levels. That set depends only on the statement, the challenges, the symbols shown and $f$. All else that the attempt shows or writes is a function of these, the view, the answers, the uniform digests, fresh salts and G. So the data rows at $y$ stay uniform given everything that the other parties see, and a query guesses them with probability at most $2^{-384}$. Under Lemma 10′ the same holds of the rows other than row 0, of which there are at least two, because each has a pad to spare at $y$.

In game 4 an attempt has the distribution that Sim samples. An abort comes from a test on the answers, or from a capped search that reads only the view, so Sim aborts as P does. ∎

The bound of Theorem 6 or 8 pays only for "no failure". The four games apply equally to $E$ itself and to its complement. So the probabilities of $E$ in the real game and in Ideal differ by at most the sum displayed in the theorem, without (W). Of the five hypotheses of Section 3 this uses only that $f_1$ is linear in the table, as in (G). For an ideal sponge we count $`\text{Adv}_c`$ as about $cT2^{-256}$, the chance of guessing one of the keys. With $n_m=2^{30}$ attempts, $n_0=2^{25}$ as in our largest trees and $Q=T=2^{125}$, the first term is then $2^{-76}$, and it dominates while $r\ll n_0$.

Our simulator programs only G, so the upper provers still have real Keccak calls to prove. The untagged proof's simulator programs Keccak, and covers only the view of layer 0. Our theorem has its own limits. It is classical. Once a statement has an honest proof we read no other proof of it, so proofs may be malleable. Faults, timing and repeated randomness are outside the model.

## 8. Limits, tests and related work

### Do the circuit files conform?

Hypothesis (G) has a mechanical check, a compiled program with no proof of its own. [It passes](../../code/zero-knowledge/hidden-proof-layers/blocks-tests.out) on the four programs that our parameter sets use. In the program for 512 payments, $f_1$ has 40,655 entries besides pads, and the check fails if one of them is dropped or replaced by another.

Hypothesis (C) has only tests. They compare [the hash $h$](../../code/zero-knowledge/hidden-proof-layers/terminal/hash_vectors.py) with a library's SHAKE256. On real blocks, V refuses proofs made with a changed long message, a flipped bit in the state or the capacity of a Keccak call, or a changed byte of a batch. These tests try single faults, and do not show that an upper layer's equations contain every check of the verifier below. The program of layer 0 comes from the compiler of the untagged proof's program, which Section 7 there compares with that of the tower's block proof.

A file that does not conform can allow forgeries, so a ledger must fix its circuit files and check them beforehand. The loader recomputes the errors of the rounds, takes only staggered layers for which [we evaluated](../../code/zero-knowledge/hidden-proof-layers/bounds/staggered.out) Theorem 5 of the staggered test, and tests that all trees under one cap have one depth, since two valid openings give a collision only if all lengths are fixed. Of [57 parameter files](../../code/zero-knowledge/hidden-proof-layers/terminal/hostile_files.py) that we changed to the prover's advantage, it refuses 49. Five of the others accept a proof, and in each of them every round keeps its 132 bits. But the loader cannot see what a program leaves out. With one check of the look-ups deleted, a program loads and accepts a false anchor.

### Other tests

The prototype's reader rebuilds a real batch from an honest prover's log of G, thinned and with planted junk, survivors and doubled points, in about half a minute. It returns nothing when one level has only $k+e-1$ true symbols beside $e$ survivors, one fewer than Lemma 5 needs. It interpolates F's table without correcting errors, and spends $k$ multiplications on each logged query.

None of our cheating provers is accepted, [on real blocks](../../code/zero-knowledge/hidden-proof-layers/blocks-tests.out) or [on a toy program](../../code/zero-knowledge/hidden-proof-layers/toy.out) of four hash calls, and most of them get through when one rule is removed. If $\nu$ is fixed to 1, a prover cancels a false constraint against an error in $f$. A prover also gets through if it may send $y$ after the challenge that adds it to the claim. A reader that keeps queries made after $u$ was drawn can be made to fail. And in [a small simulation](../../code/zero-knowledge/hidden-proof-layers/toys/matched_tags.py), leaving the digests out of the fold lets a cheater win 65 times as often as Lemma 3 allows. No test shows a need for the link from one chain to the last state of the chain below.

With digests shortened to 8 bits, a prover can reopen a long message and so pass a false block. On the real program with one hidden layer, the reader then fails, and the reduction of Theorem 6 finds the collision in both of two such runs and none in honest runs. On the toy it does so at 16 bits, Get reads its rectangle correctly, the reduction of Theorem 8 finds a collision on one cell, and the masks have full rank, which is the only part of Section 7 that we test.

### Quantum attackers

The theorems here rewind the adversary or count a classical log, and so say nothing about [quantum queries](../../12-quantum-proofs.md). One can still ignore the tags and analyze the proof as the untagged one is analyzed, at the price of a fifth heuristic.

**Proposition 12 (ignoring the tags).** Let there be one hidden layer, with conforming circuit files, an efficient extractor and the labels of Section 6, and let each round or absorb query hold at most one $h$-digest, whole. If digests are ground as in Section 6, let their zero bits lie outside the first 32 bytes. Let every round of layer 0 have error at most $2^{-132}$ after grinding, with the added claims included. Treat $h$ as a random function of whole messages, which neither Chk nor layer 0's circuit, extractor and decoder compute. Then the tagged proof is sound with five heuristics, and the new one contributes $Q2^{-132}+Q^22^{-257}$, where $Q$ also counts the calls of $h$. This reaches 1 at $2^{128.4}$ classical queries.

*Proof.* Apply Theorem 1 of the short tower of proofs twice, as in Theorem 5 of the untagged proof. First idealize F's part of G, with Lemma 11′ there if F's tree is sorted. The hash $h$ and layer 0's part of G are then background, F's chain holds all on which its statement depends, and F's extractor gives a valid body that $V_0$ accepts.

Then idealize $h$ together with layer 0's part of G. We need a layout in the sense of Section 3 of the short tower. The labels and the rule on 135 bytes give each input of $h$ one class, a place in one of the layer's trees or a long message, and we take the first 32 bytes of its value as its digest. The nonce of a ground message is part of the input. A node names its two children, a cap names its roots, a query of the chain names the state before it and the $h$-digest that it holds, and tag and nonce queries name their key. The labels fix the place of each child and root, so the names in one input have different classes, of lower rank in the order of the transcript, and the walks from the caps reach each class once. Since $V_0$ makes the calls on every cell that it reads, the walk from a round query gives its prefix. The queries of step 3 have no bad challenges, the tests on tags and on zero bits only remove accepting runs, and the merge round gains the term of Lemma 2. So the layer's extractor finds a witness in every accepted run with no bad challenge, and (C) decodes it. ∎

The short tower's Lemma 4(b) asks no more of a layout than this. It is open whether the rest of its Theorem 1 carries over from a slice of one primitive to this pair of hashes under quantum queries. If it does, then for $\mathsf{T}$ quantum queries beside $Q$ classical ones, the square root of this one error is at most about $(2\mathsf{T}+\sqrt{Q})2^{-66}$, plus terms for clashes. With those terms it [reaches 1](../../code/recursion/short-proof-tower/level_bits.py) at $\mathsf{T}=2^{64.9}$ when $Q\le 2^{80}$, and it is not a bound for the whole tower. Of the proofs in the table of Section 2, the proposition covers only the one of 25.0 kB, whose extractor is that of Theorem 3′ of the untagged proof. Unlike the untagged proof's theorem, it also leaves out attackers that use the sponge's structure.

### Related work

*Straight-line extraction.* Extracting a witness from the oracle's log goes back to Pass and to Fischlin. [Kondi and shelat](https://eprint.iacr.org/2022/393) make it cheaper, [Ganesh et al.](https://eprint.iacr.org/2022/1618) apply it to a polynomial encoding of a SNARK's witness, [Badertscher et al.](https://eprint.iacr.org/2024/1549) make such a SNARK transparent, with a non-programmable oracle as its only setup, and [Rotem and Tessaro](https://eprint.iacr.org/2024/1724) extend the technique to protocols of many rounds. Matched tags are closest to the prehashed approximate lower bound argument of [Chaidos, Kiayias, Reyzin and Zinovyev](https://eprint.iacr.org/2023/1655), in which a few elements show that the prover knows many that satisfy a predicate. These authors also propose such an argument in place of the proof of work of Ganesh et al., where each evaluation is hashed with its opening proof (their Section 1.3). Our symbols carry no such proof, and our predicate is a polynomial fold that is chosen afterwards. Our simulation of the tags follows the analysis of the randomized Fischlin transform by [Klooß, Reichle and Wagner](https://eprint.iacr.org/2024/1378). [Chiesa and Fenzi](https://eprint.iacr.org/2024/724) show that ordinary hash-based proofs, of the kind that the tower uses, are universally composable in the random-oracle model.

*Rewinding.* [Chiesa, Dall'Agnol, Guan and Spooner](https://eprint.iacr.org/2023/1737) recover a committed string by rewinding and pooling its openings, which is Appendix B for one interactive layer. [Jaeger and Tessaro](https://eprint.iacr.org/2020/1213) develop concrete security for expected-time reductions, and such reductions give sharp bounds for succinct arguments in work of [Chiesa et al.](https://eprint.iacr.org/2024/1434) and of [Chiesa, Guan, Wang and Wu](https://eprint.iacr.org/2026/2209). The first of these two works defines a committed string that need not be efficiently computable, from the most frequent answer at each position. The second takes the first accepted rerun that opens the position, round by round, and charges one rerun for each position (its Section 2.3.1). The references of Section 5 are of this second kind. We take them at every fork of a chain, which costs the factor $Q$, and grind to offset the number of cells. [Chiesa, Guan, Knabenhans and Yu](https://eprint.iacr.org/2025/902) prove Fiat–Shamir secure for such arguments, through state restoration. In these works the openings are sent, while ours come from F's extractor or from Get.

Nested rewinding at a cost linear in $Q$, which Appendix B does across layers, is done across the rounds of one proof by [Attema, Fehr and Klooß](https://eprint.iacr.org/2021/1377) and by [Attema, Fehr, Klooß and Resch](https://eprint.iacr.org/2023/1945). [Attema, Klooß, Lai and Yatsyna](https://eprint.iacr.org/2024/2038) rewind interactive proofs in which the useful challenges depend on the transcripts already seen. Our [ledger theorem with no oracle in any circuit](../systems/ledger-theorem-no-oracle.md) also rewinds, and has linear verification.

*Proofs inside circuits.* A layer is opened inside the next circuit, under a concrete hash, in [HyperPlonk, by Chen, Bünz, Boneh and Zhang](https://eprint.iacr.org/2022/1355), and in [the Linea prover](https://eprint.iacr.org/2022/1633). In their repair of Orion, [den Hollander and Slamanig](https://eprint.iacr.org/2024/1164) prove the linear checks in an outer SNARK and keep the Merkle openings outside the circuit. [Belling, Soleimanian and Bégassat](https://eprint.iacr.org/2022/1072) and [Chen](https://eprint.iacr.org/2025/1905) derive an inner proof's challenges partly or wholly outside the circuit. [Chen, Chiesa and Spooner](https://eprint.iacr.org/2022/383) prove calls of a low-degree oracle succinctly, while [Barbara, Chiesa and Guan](https://eprint.iacr.org/2024/728) show that this cannot be done for a plain random oracle. [Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118) attack Fiat–Shamir for a protocol with uncommitted wires, using circuits that compute the challenge hash. Our layers have uncommitted wires too, and our model requires that no relation queries G.

### Open problems

The main one is a bound against quantum attackers with four heuristics. [Chiesa, Ma, Spooner and Zhandry](https://eprint.iacr.org/2021/334) and [Chiesa et al.](https://eprint.iacr.org/2025/947) rewind quantum provers of interactive arguments, but our argument also reads a log of the queries.

The classical bounds may have slack. Can $l_j$ be replaced by a small multiple of $\sqrt{l_j}$, at the loss of a constant factor? It can for soundness when the openings are sent and the rounds are few (Theorem 1(d) of [our page on Kilian's protocol](../recursion/kilian-rewinds.md)). Can one Get serve all the openings of a run, and can Appendix B count only the cells that are read?

## Appendix A. Parameters

We give the fast proof of 21.6 kB and the plain one of 22.0 kB. The proof of 25.0 kB has the tags and layer 0 of the first, under another F. The code has [the tag levels](../../code/zero-knowledge/hidden-proof-layers/bounds/tag_levels.out) and [the layers](../../code/zero-knowledge/hidden-proof-layers/bounds/shape_table.out) of the other parameter sets.

The first table lists the tag levels. "Bits" is $-\log_2((k+e-1)/B)^t$, and is at least 132.10 in every set. The column for $\mathsf{J}$ is the level's term in Lemma 4 at $Q=2^{126}$. No level of any set has a term above $2^{-6}$, and three values of $j$ are in use, so $`\mathsf{J}<2^{-4}`$.

| Proof | $A$ | $k$ | $t$ | $j$ | $e$ | $N$ | $B$ | Bits | $\log_2\mathsf{J}$ | $\log_2$ of nonces tried |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 21.6 kB | 4 | 10,291 | 12 | 17 | 29 | 6,963,200 | 21,262,214 | 132.11 | −6.7 | 22.1 |
| | 3 | 3,449 | 11 | 17 | 29 | 4,317,184 | 14,364,439 | 132.14 | −6.4 | 21.4 |
| | 3 | 1,167 | 9 | 17 | 29 | 7,294,976 | 31,350,126 | 132.11 | −6.3 | 20.4 |
| | 3 | 417 | 9 | 17 | 29 | 2,742,784 | 11,671,106 | 132.11 | −6.1 | 20.3 |
| 22.0 kB | 4 | 10,215 | 11 | 17 | 29 | 12,550,144 | 42,220,538 | 132.10 | −6.6 | 21.6 |
| | 4 | 2,574 | 9 | 17 | 29 | 14,336,000 | 68,195,965 | 132.10 | −7.6 | 21.6 |
| | 4 | 663 | 8 | 17 | 29 | 11,419,648 | 64,600,497 | 132.10 | −7.3 | 21.0 |
| | 4 | 248 | 7 | 18 | 25 | 16,305,920 | 130,447,262 | 132.10 | −8.3 | 21.6 |

The second table lists the layers, in the letters of Appendix A of [the untagged proof](../short-proofs/recursive-backend-block-proof.md). A layer's code has dimension $k$ and length $n$ over $\text{GF}(2^L)$. V tests for agreement on $a$ columns by opening $q$ of them, after $g_q$ bits of grinding. For a hidden layer, the last column is V's limit on the number of nodes on the opened paths. For F the limit is P's own: it tries another nonce if the paths take more than that many units of 256 bits, a figure that the table rounds down.

| Layer | $L$, $D$ | $s$ | $k$ | $\kappa$ | $n$ | $t$ | $t_0$ | $a$ | $q$ | $g_q$ | Limit |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 21.6 kB: layer 0, second tree | 20, 6 | 128 | 858 | 13 | $33\cdot 2^{14}$ | 858 | 301 | 1,175 | 13 | 17.1 | 174 |
| Layer 1 | 20, 6 | 120 | 1,392 | 29 | $16\cdot 2^{16}$ | 1,398 | 502 | 1,907 | 12 | 22.9 | 188 |
| F | 24, 5 | 118 | 375 | 15 | $6\cdot 2^{20}$ | 269 | staggered | 575 | 8 | 24.7 | 147 |
| 25.0 kB: F | 24, 5 | 115 | 525 | 15 | $4\cdot 2^{21}$ | 365 | staggered | 816 | 8 | 25.4 | 144 |
| 22.0 kB: layer 0 | 20, 6 | 128 | 6,335 | 39 | $29\cdot 2^{15}$ | 4,854 | 1,649 | 8,299 | 16 | 22.7 | 234 |
| Layer 1 | 21, 6 | 126 | 1,440 | 24 | $31\cdot 2^{16}$ | 1,482 | 541 | 2,015 | 11 | 22.3 | 172 |
| F | 23, 5 | 118 | 350 | 14 | $3\cdot 2^{21}$ | 444 | 173 | 525 | 8 | 23.6 | 150 |

The programs of the two proofs have 14,214 and 14,213 hash calls. [The first tree](../../code/zero-knowledge/hidden-proof-layers/shapes/four-actions-fast-512.txt) of the 21.6 kB proof has arities 6 and 6, $k=42{,}818$, $n=24\cdot 2^{17}$, 10 probes, $a_0=367{,}741$, $\delta=735$, $\Delta=3{,}149$, $q=36$ and $g_q=20.8$. That proof's caps are ground by 20 bits, and those of the 22.0 kB proof by 21.

The following figures are after grinding, counted as about 17 bits on the sample and on each projection (22 on one projection of the slow tagged proof of 19.2 kB). In the layers that are not staggered, the projected-quotient test [gives at least 133.38 bits](../../code/zero-knowledge/hidden-proof-layers/bounds/list_test_bits.out) for the sample and the projection. In the staggered ones, Theorem 5 of the staggered test gives at least 132, from [these bits before grinding](../../code/zero-knowledge/hidden-proof-layers/bounds/staggered.out). The rounds that choose columns have at least 132.09.

*Variants.* If $h$ is the twelve-round TurboSHAKE256 of [Bertoni et al.](https://eprint.iacr.org/2023/342), the proof for 512 payments takes [18.2 kB and 10 core-seconds](../../code/zero-knowledge/hidden-proof-layers/blocks-times.out), against 21.6 kB and 11. The proofs of the layers do not read the number of rounds (Section 8 of [the terminal's options](../short-proofs/terminal-proof-dials.md)), and neither do ours. So Theorems 6, 8 and 11 hold for conforming files with that hash, given (W) and the assumption of Theorem 11 for it, with time counted in its calls. It is open whether tags placed in trees, with linked levels, would let the layers sit directly on the wallet proofs, and so save one more heuristic.

## Appendix B. Pooling, without tags

Forks and references can also remove the hidden layers' heuristics from the untagged proof, if we let the simulator rewind. It returns to a hidden layer's last round, where V chooses columns, and pools the columns of many reruns until it can decode the table. This saves the 3.1 to 3.9 kB that separate the tagged proofs of Section 2 from the untagged ones at 512 payments, but the bound falls from about 125 bits to under 58.

Keep the model of Section 3, without (G), (R″) and the rule that a chain absorbs the last state of the one below. An unmasked hidden layer may also take the staggered form, with $c_2$ the first challenge after the prover's response to the first projection. Now $h$ is any code with 32 bytes of output. We assume (W) with $\mathsf{W}=2^{126.6}$, which is the ideal-sponge count of Section 3 for SHAKE128, at $\Lambda=2^{127.1}$.

The game is narrower. It leaves out mining, and it never reads extracted children, which avoids the cost of adaptive extraction that [Bernhard, Fischlin and Warinschi](https://eprint.iacr.org/2015/648) study. Wallets and signing devices are rewound as part of the adversary, so the result covers supply integrity (no value is created) but not theft. A statement that an honest block prover has begun to prove has known children, and we do not extract it. At most $n_s$ other statements are extracted. No rerun starts on an honest prover's chain, so $Q$ can leave out such provers' queries in the terms with $x_0$, $y_d$ and $\Gamma_d$ below.

Layer $d$ has one tree of $n_d$ columns, whose cap is ground by $r_d$ bits, and $w_d$ long messages, in rounds ground by at least 4, so that $\sum_jl_j=n_d+w_d$. Its last round is ground by $g_d$ bits and draws only $q_d$ distinct uniform positions, which the chain above absorbs. We need one more hypothesis, which Theorem 2 of [the projected-quotient test](../short-proofs/projected-quotient-testing.md) provides, or Theorem 6 of [the staggered test](../short-proofs/projected-quotient-staggered.md) for a staggered layer.

- **(P)** If a prefix has met no bad challenge and passes V's other checks, then a decoder finds a witness from its long messages and any $a_d$ columns that pass V's tests. The decoder's time counts in $T$.

We will pool $m_d$ reruns, most of which should bring at least $j_d$ new columns. Let $\Gamma_d$ be the probability that fewer than $j_d$ of the positions fall outside a given set of $a_d-1$. Choose $\theta$, $j_d$ and $m_d$ with $`\Pr[\text{Bin}(m_d,1-1/\theta)<a_d/j_d]\le 2^{-100}`$. To count reruns per query, put $`x_{L+1}=0`$ and

```math
x_d=m_d2^{-g_d}+(m_d+1)x_{d+1},\qquad y_d=x_d+(m_d+1)\big(\max_jl_j2^{-g_j}+(n_d+w_d)x_{d+1}\big).
```

**Theorem 13 (pooling).** In this setting there is a simulator of expected time $T(1+x_0Q)$ that finds passing children for every accepted statement, except with probability

```math
Q^2p/2+2Q\varepsilon+\sum_d\left[Q\theta\Gamma_d2^{-g_d}+\frac{Q^2}{\binom{n_d}{q_d}}+n_s2^{-100}+\frac{T(1+y_dQ)}{\mathsf{W}}\right].
```

*Proof.* Only the first accepted proof of a statement counts. A fork lies on one statement's chain, unless positions are guessed as below, so at most one proof through it counts in each run. A query that gives no challenge is not a round, and its long messages are cells of the next round. A rerun continues the real game, and extracts only the proof that passes through its fork.

*The extractors.* Call a proof $L$-*live* if no query up to its acceptance clashes and F's extractor returns a witness. On a $d$-live proof, $E_d$ takes the fork $s$ of layer $d$'s last round, and makes reruns until $m_d$ of them are $d$-live through $s$. It pools their columns and decodes by (P) and (C), which at $d=0$ gives children that pass Chk. The proof is $(d-1)$-live if this gives a valid body that $`V_{d-1}`$ accepts or, at $d=0$, passing children. The simulator runs $E_L,\ldots,E_0$. A chain of layer $d+1$ that is older than $s$ has guessed the positions, which gives the second term in the brackets. Otherwise its forks come after $s$, so its reruns and bad sets keep layer $d$ fixed.

*A failure gives a collision.* Take the references of layer $d$ from $d$-live reruns. Bad challenges for the candidates cost $Q\varepsilon$, as in Theorem 6, where $\varepsilon$ is now the largest error after grinding of any round. There are no tags, so Lemmas 2 to 5 play no part. Let $\mu$ be the probability that a run from $s$ is $d$-live through it. Forks with $`\mu<\theta\Gamma_d`$ cost the first term in the brackets. At any other fork, while fewer than $a_d$ columns are pooled, a live rerun brings fewer than $j_d$ new ones with probability at most $\Gamma_d/\mu\le 1/\theta$. So the pool fills, except with probability $2^{-100}$. All the reruns share the challenges before $s$. If every opening read equals its reference, then (P) applies to the candidate and $E_d$ succeeds. So if $E_d$ fails, a valid opening differs from its reference. The reduction for layer $d$ runs $E_L,\ldots,E_d$, and then finds the references of all the cells read.

*Time.* For a fork $s$ of layer $d$, let $c(s)$ be the expected number of runs that $`E_L,\ldots,E_{d+1}`$ spend on the proof through $s$, in a rerun from $s$. A rerun is distributed as the real run is, and a proof passes one fork in each round. So by induction, $\sum c(s)$ over the forks of one round is at most $`x_{d+1}Q`$ in expectation. At a last fork, $E_d$ starts with probability $\mu$, and then makes $m_d/\mu$ reruns that cost $1+c(s)$ each, by Wald's identity. With the real run's own share this is $x_dQ$.

Let $M$ be the probability that a rerun from $s$ is live and reads the cell $x$. Each pooled rerun, weighted by the probability that pooling starts, is distributed as a live real run is. So the reference of $(s,x)$ is needed at most $(m_d+1)M$ times in expectation, and costs $1/M$ reruns. Summing $(m_d+1)l_j(1+c(s))$ over the forks, and adding $x_dQ$, gives $y_dQ$. ∎

**Theorem 13′ (two levels).** Let some layers have two levels, with $k$, $R$ and $\delta$ as in Theorem 3′ of the untagged proof, in place of (P). For such a layer, put $a_d=k+2R\delta$, take $\Gamma_d$ and $g_d$ from the round that draws the first tree's positions, and the binomial coefficient from the last round. Let $n_d$ in $y_d$ count the columns of both trees. Then Theorem 13 holds with $(m+2)Q\varepsilon$ in place of $2Q\varepsilon$, where $m$ is the sum of $m_d$ over these layers.

*Proof.* Now $E_d$ pools the first tree's columns, at the fork $s$ that draws their positions. Every cell has its reference at the fork of its own round, as in Theorem 6. So the first tree's references form an oracle that is fixed before the probes. The second tree's, with P's answer to the second level's sample (step 4 of the two levels there), fix a row $`g^{*}`$ before $s$, the same for all reruns from $s$. The cells of later rounds have their references at forks inside each rerun.

Take a pooled rerun that agrees with the references and meets no bad challenge. V accepts its candidate, so the proof of Theorem 3′ applies. The table $W_1$ is a witness, the opened columns fold to $`g^{*}`$, and all but $R\delta$ of the reference columns that fold to $`g^{*}`$ agree with $W_1$. If all the pooled reruns are of this kind, then $a_d$ pooled columns have at most $R\delta$ errors, and unique decoding gives $W_1$.

The pool fills as before. A pooled rerun is live, so none of its queries clashes. Each pooled rerun, weighted by the probability that pooling starts, is distributed as a live real run is. So one of them meets a bad challenge with probability at most $m_dQ\varepsilon$, and the references that they need, at forks before $s$ or inside them, cost what $y_d$ counts. The chain above starts after the last round, and so after $s$, unless it has guessed the last positions. ∎

*The lower proofs* now face a simulator that makes a random number $C$ of queries, so their bounds and assumptions must hold in expected time. If a query offers $i$ values to clash with, the $n$-th query clashes with probability at most $nip$. Since $\Pr[C\ge n]$ falls with $n$, for any $s$ the probability of a clash is at most

```math
\sum_{n\le s}\Pr[C\ge n]\,nip+\Pr[C>s]\le\mathbb{E}[C]\left(\frac{(s+1)ip}{2}+\frac{1}{s}\right).
```

At $s=\sqrt{2/(ip)}$, each lower heuristic thus contributes about $`\mathbb{E}[C](2^{-132}+\sqrt{2ip})`$.

Over all the untagged proof's parameter sets, with $\theta=64$, $T=Q$ and $w_d$ replaced by 256, which exceeds the number of rounds in any set, [the bound reaches 1](../../code/zero-knowledge/hidden-proof-layers/bounds/pooling.out) at $2^{51.8}$ to $2^{57.6}$ queries, and $2^{-20}$ at $2^{41.7}$ to $2^{47.5}$. The low ends come from sets with a two-level layer, as do the untagged proofs of Section 2. Honest work is rerun too. A load of 100 payments per second for 50 years adds $2^{61.8}$ to $T$, and the bound [then reaches 1](../../code/short-proofs/terminal-proof-dials/bounds.out) at $2^{42.1}$ to $2^{53.4}$ queries. Theorem B′ in Section 7 of [the terminal's options](../short-proofs/terminal-proof-dials.md) gains a few bits by decoding the pool with errors.
