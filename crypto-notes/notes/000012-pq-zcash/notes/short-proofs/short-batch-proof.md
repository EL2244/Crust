# Shrinking a batch proof to 62 kB with no random oracle in a circuit

[Tachyon](../../01-tachyon.md) uses curves to merge the proofs of many wallets into one short proof. With hashes, the usual route is [recursion](../../07-recursion.md), but a circuit that computes a verifier's Fiat–Shamir hash leaves the random-oracle model. Our [batching of proofs from many wallets](../recursion/cross-prover-batching.md) stays inside the model, and pays in size: its proof for 1,024 wallets has about 609 kB. How much of that can we remove and still have a theorem?

We leave most of that *long proof* unsent, and add a second proof that the aggregator knows the missing parts. Validators still derive every challenge themselves, so the second proof has a small job: 6,409 Keccak calls and one inner product. The result, the *short proof*, has 62 kB. Wallets do not change, and in our prototype the aggregator's time per wallet grows from 0.80 to 1.01 ms. These figures are for 12-round Keccak and a small demonstration statement, a Merkle path.

The price is in the security proof, whose extractor has to rewind the attacker at two levels. Against classical attackers in the random-oracle model, it guarantees 106.7 bits under an assumption about multicollisions, and 52 bits from collision resistance alone. By the same count, the long proof has 107.5 and 57.

## The idea

In the batching scheme, a wallet proof has two parts. Its *stub* is four 32-byte digests, which stay on chain and from which validators derive the wallet's challenges. Its *body* is all the rest, and goes only to the aggregator. Given the challenges, checking a body takes 438 Keccak calls and some algebra. The aggregator commits to a table of the inputs of these calls, for all the wallets, and proves by sumchecks that every check passes.

For 1,024 wallets this table has about 90 MB. It is encoded with a Reed–Solomon code of rate 1/2, which is quick, but for which we count less than half a bit of security per opened column. So the long proof opens hundreds of columns, and with their Merkle paths they take about 400 kB. Most of the rest is long messages, such as the coefficients of polynomials.

Take one of those messages. The prover sends 254 coefficients $h_k$, about 4 kB, receives a challenge $\theta$, and continues with the polynomial's value $v'$ at $\theta$. Let it instead send a 64-byte digest of the coefficients. The validator derives $\theta$ from a transcript that holds the digest, and the prover simply announces $v'$, in 16 bytes. The protocol goes on as before, but the prover now has a debt. It must show that it knows coefficients that hash to the digest and satisfy

```math
\sum_kh_k\theta^k=v'.
```

This debt is cheap to pay. The hash is 30 Keccak calls, and it need only be binding. And since the validator knows $\theta$, the equation is *linear* in the unknowns, with public weights. A Merkle opening can be owed in the same way. Its position is a challenge, so everyone knows which half of each node on the path holds the child's digest. The opened column enters the protocol only through a sum, again with public weights.

So we run a version of the long proof that sends no long messages and no openings. This *inner proof* takes 16 kB. An *outer proof* of 46 kB then pays all the debts at once: it proves the Keccak calls, and sums the linear equations with random weights into one inner product. Its own table has only 1.2 MB, so it can afford a code of rate 1/64. There a test with polynomial multipliers (Lemma 3) gets about five bits from each column, and it opens just 18.

One thing is lost. The outer proof computes the hash of the inner Merkle trees, so that hash must now be a concrete function, where the long proof used the random oracle. An extractor can no longer read the big table from a log of oracle queries. It has to rewind the aggregator, and collect the columns 224 at a time. It was already rewinding the wallets for the same reason, and now each successful rerun of a wallet needs a whole loop of reruns of the aggregator.

## What it gives and costs

Even if the wallets and the aggregator collude, the extractor finds a witness for every wallet proof in an accepted batch, unless its statement and first digest come from the zero-knowledge simulator (Theorem E). The wallet proofs stay zero-knowledge (Proposition 8).

For an attacker with time $T$ and $Q$ oracle queries, the rewinding shows in the extractor's failure probability mainly as the term

```math
\frac{(608K+50)\,c\,QT}{W_K}.
```

Here $T$ also counts verifying and decoding each batch, which can add up to about ten bits to the attacker's own time. Measured in that time, the short proof's figures below would be up to five bits lower (Section F). The factor $c$ carries the nested loop. It is about $2^{12}$ for 1,024 wallets, against 4 for the long proof. $K$ is the number of inputs that we allow the attacker to know for one 32-byte digest of a stub, and $W_K$ is the work needed to find $K+1$ of them.

With $K=1$ this is collision resistance, at $W_1=2^{126.5}$. At $Q=T$ the term then reaches 1/2 when $T=2^{52}$, and we say that the bound gives 52 bits. That is what the proof guarantees, and not the cost of an attack. With $K=15$ we assume that a 16-way collision takes the generic work, $`W_{15}=2^{241.5}`$, and the whole bound gives 106.7 bits.

In the table, the proofs hash either with SHAKE256, on 24 Keccak rounds, or with TurboSHAKE256, which [Bertoni et al.](https://eprint.iacr.org/2023/342) define on 12. [We compute](../../code/short-proofs/short-batch-proof/security_bits.py) the bits. The sizes and times are [measured](../../code/short-proofs/short-batch-proof/prover/timings.out), on one core (Section G).

| | Long proof | Short proof | Short proof | Short proof |
|-|-|-|-|-|
| Wallet proofs in the batch | 1,024 | 1,024 | 1,024 | 4,096 |
| Keccak rounds in the proofs' hash | 12 | 12 | 24 | 12 |
| **Batch proof, kB** | **609** | **61.9** | **87.8** | **67.0** |
| Stub + share of the batch proof, bytes | 128 + 595 | 128 + 60 | 128 + 86 | 128 + 16 |
| Aggregator's time per wallet, ms | 0.80 | 1.01 | 1.57 | 0.87 |
| Validator's time per wallet, µs | 43 | 44 | 45 | 42 |
| Bits, with the multicollision assumption | 107.5 | 106.7 | 106.7 | 105.3 |
| Bits, from collision resistance | 57 | 52 | 52 | 50 |

A wallet uploads 43 kB and takes 41 ms, or 55 ms at 24 rounds, with either batch proof. Checking its proof directly would take a validator 128 or 141 µs.

Each round of the long proof has error $2^{-128}$, against about $2^{-113}$ for the short one. With the columns that 113 bits need, the long proof [takes](../../code/short-proofs/short-batch-proof/prover/run.out) 559 kB, so at equal error the gain is ninefold. We count the long proof's bits by our Lemma 7, which improves on the 107.2 and 52.7 of its own theorem. By that count, the nested rewinding costs 5 bits under collision resistance.

## Where it stops

**The statement is a demonstration.** It is a Merkle path of 52 calls of 12-round Keccak, with no values, no nullifiers and no check that an owner approved a spend. The on-chain bytes in the table include neither the statement nor a signature.

**There is one level.** Batches cannot be merged, and a proof cannot be *lifted*, that is, moved to a newer state of the ledger. Validators read every stub, and the stubs are now two thirds of the 188 bytes per wallet. By [our count](../../code/shared/tachyon-sizes/), the proof of a Tachyon block has 17.7 kB, or about 20 bytes per payment in a full block of 910, and it covers whole spends.

**The 106.7 bits do not carry over to a statement with 256-bit hashes.** To find a collision in such a hash, a reduction must first extract the witness, so it pays for all the rewinding. That leaves 45–47 bits (Section F).

**Honest parties are rewound with the attacker.** So the theorem does not cover a signer outside the proof whose keys are one-time, stateful or limited in their number of uses. The honest parties' work also counts in $T$ and $Q$, as on [the batching page](../recursion/cross-prover-batching.md#where-it-stops). It weighs more here, even if we count fork states as that page does. Counted that way, each honest batch of 1,024 adds $2^{32.1}$ to $cQ$ in the term above. It adds $2^{31.4}$ to $T$, mostly for the outer decoder, if we count only hashing and that decoder's products, at one step each, and take the small multiple in Section F as 1. At $K=1$, ten years at ten proofs per second [bring](../../code/short-proofs/short-batch-proof/security_bits.py) the term to about $2^{-10.5}$ before the attacker does anything, and thirty years at 100 per second bring it past 1/2. The 106.7 bits are not affected.

**The bounds are classical.** At the quantum collision costs on the batching page, a bound with the same term [could give](../../code/short-proofs/short-batch-proof/security_bits.py) at most about 51 bits at $K=15$ and 31 at $K=1$. A quantum search for a lucky challenge takes about $2^{56.5}$ queries at the short proof's round error.

Recursion gives proofs as short or shorter, more slowly, and is heuristic, since it puts the oracle in a circuit. On whole payments, [our wide prover](wide-aggregation-level.md) ends in a proof of 67 kB at 10 to 14 ms per wallet. A [tower](../recursion/keccak-layer-tower.md), a fixed stack of ever smaller proofs, takes a proof of that shape to about 15 kB for 12 to 19 core-seconds more per batch, under Assumption 1 of that page.

## Related work

[Belling, Soleimanian and Bégassat](https://eprint.iacr.org/2022/1072) run a public-coin verifier inside a SNARK with short inputs to its Fiat–Shamir hashes, and derive the first challenge from a commitment that is checked outside the circuit. The [Linea prover](https://eprint.iacr.org/2022/1633) and [Chen's](https://eprint.iacr.org/2025/1905) Symphony also derive challenges outside the circuit while proving what lies under the commitments. Orion, by [Xie, Zhang and Song](https://eprint.iacr.org/2022/1010), shrinks a code-based commitment with an outer proof, and [den Hollander and Slamanig](https://eprint.iacr.org/2024/1164) show how to make that composition sound.

That the checks on hidden sumcheck messages are almost all linear is familiar from zero knowledge, in the work of [Wahby et al.](https://eprint.iacr.org/2017/1132), [Frigo and shelat](https://eprint.iacr.org/2024/2010), and [Dalal, Hemo, Rabinovich and Rothblum](https://eprint.iacr.org/2026/683). We use it for size, and [the tower](../recursion/keccak-layer-tower.md) does the same with hidden openings. [Chiesa, Guan, Knabenhans and Yu](https://eprint.iacr.org/2025/902) analyze Fiat–Shamir over concrete commitments by rewinding.

The inner Keccak layers are those of our [batch Keccak prover](batch-keccak-prover.md), and [Kostrzewa et al.](https://eprint.iacr.org/2025/1764) also prove Keccak by layers of sumchecks. [The batching page](../recursion/cross-prover-batching.md) discusses other routes to aggregation.

## A. Model and transcript

We use the model, algorithms and games of Section A of [the batching page](../recursion/cross-prover-batching.md). It has two wallet proofs, and we take the one that it calls the *row proof*.

There are two hashes. The first, $G$, is a random oracle, which parties evaluate on bytes that they hold. No proved relation evaluates it. The second, $h$, is TurboSHAKE256 or SHAKE256, a concrete sponge on a Keccak permutation $p$ of $R=12$ or 24 rounds. It has 64-byte outputs, 136-byte blocks and a domain byte for each role. A *query* is a use of $G$, and a *call* is one evaluation of $p$.

A problem has *work factor* $W$ if the algorithms that we build below, running in expected time $t$, solve it with probability at most $t/W$. We write $W_h$ for that of finding a collision of $h$, and $W_K$ for that of finding $K+1$ distinct one-call inputs whose outputs share their first 32 bytes.

The field $F$ has $q=2^{128}$ elements, written as binary polynomials in $X$. We put $\mathrm{eq}(r,e)=\prod_i(1+r_i+e_i)$, and a tilde marks a multilinear extension. To *fold* a table is to sum it along an index, with weights made from challenges. A section may give other letters a local meaning.

**Wallet proofs.** A wallet proof for a statement $x$ is a stub $(d_1,\ldots,d_4)$ and a body. The algorithm $\mathrm{Coins}(x,\mathrm{stub})$ makes four queries and returns the challenges $\rho$. The rest of the verifier, $\mathrm{Check}(x,\mathrm{stub},\rho,\mathrm{body})$, never queries $G$. The answer in round $i$ also has $b_i$ *grinding bits*, which must be zero, as a small proof of work.

The first digest commits to $\ell$ columns, of which a body opens a few, and the other three commit to messages that a body shows in full. By Theorem D1 of the batching page, the four rounds have round-by-round knowledge errors $\varepsilon_1,\ldots,\varepsilon_4$ before grinding, for a decoder that reads the first two messages.

**The knowledge game.** An attacker plays all wallets and aggregators, and outputs any number of batches. Honest parties and the simulator count as part of it. The *main line* is the attacker followed, on each output, by the batch verifier Ver and the extractor of Theorem D. Its time is at most $T$. Its queries total at most $Q$, counted in 64-byte blocks of input, and answers may have any length. An extractor outputs a correctly distributed run. It fails if it has no witness for some accepted wallet proof whose first query was not programmed by the simulator.

**The transcript.** One chain of queries, with 256-bit states, carries the inner proof and then the outer one. Its first input holds a tag, the wallet proof's identifier, all parameters of both proofs (which fix all lengths), the batch size $n$, the number of real wallets before padding to a power of 2, all the $`(x_i,\mathrm{stub}_i)`$, and the first root. Later messages are absorbed as $`\mathrm{st}:=G(\mathrm{tag}_1,\mathrm{st},\text{messages})`$. A challenge is requested by the query $`(\mathrm{tag}_2,\mathrm{st},\text{nonce},b)`$, whose answer holds $b$ grinding bits, the next state and the challenge. The batch's *first query* is the one for the challenge after the first input. To *hide* a message $m$ is to send $h(m)$ in its place.

**Round errors.** A partial transcript is *doomed* if a running claim or a sent value is false, or if a check on the messages so far fails. Such a check stays failed. A round of the batch proof has *error* $\varepsilon$ if, for every message, the probability that the answer has zero grinding bits and a challenge that ends doom is at most $\varepsilon$. So unlike the $\varepsilon_i$, this error includes grinding.

**Compressed rounds.** A sumcheck round has a claim $g(0)+g(1)=v$, for $`g=\sum_{i\le d}g_iZ^i`$. The prover sends every coefficient except $g_1$, which is defined as $`v+\sum_{i\ge 2}g_i`$. A false $v$ makes $g$ differ from the true polynomial, so the error is $d/q$. The new claim is

```math
g(\rho)=\rho v+(\text{terms in sent values}).
```

This saves more than a coefficient. The round has no check, so the verifier can run it without knowing $v$. If $v$ is an affine function of hidden data, then so is the new claim.

## B. Three tools

Whatever the inner proof hides becomes work for the outer proof, and the outer proof can hide nothing. So both need short messages, and the outer one needs few openings. The first two tools serve both proofs, and the third serves the outer one.

### Ending a Keccak round with an inner product

A Keccak round applies a linear map $L$ to the 1,600 bits of the state, then a quadratic map $\chi$ to each row of five bits, and then adds a constant. A sumcheck over many calls leaves a claim about $\chi$ of one folded state, which has 1,600 entries in $F$. We want to turn it into a linear claim without sending that state.

In one row, $\chi$ multiplies each pair of neighbors around a cycle of five. Every such pair contains entry 0, 2 or 4. So any weighted sum of the five products can be regrouped into three, and the whole state fits in an inner product of length below 1,024.

**Lemma 1 (ending).** Let $\hat{S}\in F^{1600}$ and $\mathsf{B}=L\hat{S}$, let $`\chi_x(\mathsf{B})=\mathsf{B}_x+\mathsf{B}_{x+2}+\mathsf{B}_{x+1}\mathsf{B}_{x+2}`$ along rows of 5, and let $U$ be any public table of weights. Then $\langle U,\chi(\mathsf{B})\rangle=\langle a,b\rangle$ for two vectors of 961 forms that are affine in $\hat{S}$.

Given a claimed value $v$, pad the vectors to 1,024 and run 10 quadratic rounds. The prover sends the folded values $\tilde{a},\tilde{b}$, and the verifier checks that $\tilde{a}\tilde{b}$ is the running claim and draws $\alpha$. The new claim is $\tilde{a}+\alpha\tilde{b}+\mathrm{const}=\langle U',\hat{S}\rangle$, with public $U'$. The errors are $2/q$ per round and then $1/q$.

*Proof.* In one row put $`l_x=U_x+U_{x+3}`$, with indices modulo 5. The row's sum expands to

```math
\mathsf{B}_2(U_0\mathsf{B}_1+U_1\mathsf{B}_3+l_2)+\mathsf{B}_0(U_4\mathsf{B}_1+U_3\mathsf{B}_4+l_0)+\mathsf{B}_4(U_2\mathsf{B}_3+l_4)+l_1\mathsf{B}_1+l_3\mathsf{B}_3.
```

The 320 rows give 960 products. In the last entry, $a$ is 1 and $b$ is the sum of the remaining linear terms. If the product of the sent values is a false claim, then their errors $\delta_a,\delta_b$ are not both zero, and $\delta_a+\alpha\delta_b$ has at most one root. The true values are eq-weighted sums of the entries, and so are affine in $\hat{S}$. ∎

When the running claim $v$ is public, $\tilde{b}:=v/\tilde{a}$ is not sent, and $\tilde{a}=0$ is rejected. Since $a$ has an entry 1, an honest $\tilde{a}$ vanishes with probability at most $10/q$.

### From bits to symbols

Our claims are about bits, but a commitment packs $e$ bits into each code symbol, and can answer only claims that are linear in the symbols. This is the job of ring switching, which [Diamond and Posen](https://eprint.iacr.org/2024/504) introduced. Our version follows Soukhanov's [Hashcaster](https://github.com/morgana-proofs/hashcaster) in using the Frobenius map: a bit of a symbol is a linear combination of the symbol's conjugates. With $e=2$, for instance, each bit of $x\in\mathrm{GF}(4)$ is $tx+(tx)^2$ for some constant $t$. So a claim on bits splits into $e$ parts, one for each conjugate, and repeated squaring makes each part linear in the symbols themselves.

Below, $I$ runs over calls and $s$ over the symbols of a call. The index $`k\in\{1,2\}`$ lets us treat two claims at once.

**Lemma 2 (switch by conjugates).** Let $E=\mathrm{GF}(2^e)\subset F$ have the basis $`\mathsf{t}_b`$ and the trace-dual basis $`\mathsf{t}_b^{*}`$. Let symbols $x(I,s)\in E$ have bits $`x(I,s)_b`$, and let the claim be $`v=\sum_{k\le 2}\sum_{I,s,b}\mathsf{w}_k(I)U_k(s,b)x(I,s)_b`$, with public weights. For $`j<e`$ put

```math
a_{kj}(s)=\sum_bU_k(s,b)^{2^j}\mathsf{t}_b^{*},\qquad b_{kj}(s)=\sum_I\mathsf{w}_k(I)^{2^j}x(I,s),\qquad\mathsf{Q}_j=\sum_{k,s}a_{kj}(s)b_{kj}(s).
```

The prover sends $`\mathsf{Q}_0,\ldots,\mathsf{Q}_{e-2}`$, and $`\mathsf{Q}_{e-1}`$ is defined by $`v^{2^{e-1}}=\sum_j\mathsf{Q}_j^{2^{e-1-j}}`$. Challenges $\lambda_j$ follow, and then quadratic rounds on $`\sum\lambda_ja_{kj}b_{kj}`$ that bind $s$, padded by zero rows, to a point $r$. The new claim is about $\langle A,D\rangle$, where

```math
D=\sum_s\mathrm{eq}(r,s)\,x(\cdot,s),\qquad A=\sum_{k,j}\lambda_j\tilde{a}_{kj}(r)\,\mathsf{w}_k^{2^j}.
```

True claims stay true. The error is $1/q$ for independent $\lambda_j$, or $(e-1)/q$ if they are powers of one challenge, and then $2/q$ per round.

*Proof.* A bit is a trace: $`x_b=\mathrm{Tr}(\mathsf{t}_b^{*}x)=\sum_{j<e}(\mathsf{t}_b^{*}x)^{2^{-j}}`$, where the exponent $2^{-j}$ undoes $j$ squarings in $F$. So if $`\mathsf{Q}_j^{*}`$ are the true parts, the true value is $`\sum_j(\mathsf{Q}_j^{*})^{2^{-j}}`$, and raising it to the power $2^{e-1}$ gives the identity. A false $v$ therefore makes some $`\mathsf{Q}_j`$ false, and $`\sum\lambda_j(\mathsf{Q}_j+\mathsf{Q}_j^{*})`$ is a nonzero polynomial in the challenges. Finally, $`\tilde{b}_{kj}(r)=\langle\mathsf{w}_k^{2^j},D\rangle`$. ∎

The prover needs no pass over the table for these messages. It already holds the folded bits $`S_k=\sum_I\mathsf{w}_k(I)\,\mathrm{bits}(I)`$, and $`b_{kj}(s)=\sum_b\mathsf{t}_bS_k(s,b)^{2^j}`$.

### A pin with polynomial multipliers

To get five bits from an opened column, we must learn something from a prover whose answers fit only 3% of its columns. That is far [beyond unique decoding](../../06-short-proofs.md), so several tables may fit equally well. We therefore ask early for a *pin*, an answer that singles out one of them. It consists of a few random combinations of the committed rows, in which the multipliers are polynomials. A polynomial carries far more randomness than a scalar, so the test can be strong even over a 16-bit field.

The conclusion is a little weaker than low degree. If a row holds the values of $1/Z$ and its multiplier happens to be divisible by $Z$, the product is a polynomial, and over a small field this is not rare. The lemma says that such rows are all that we need to allow for: where the answers fit, the rows are fractions with one common denominator. It is one of a family of [tests with polynomial multipliers](reed-solomon-polynomial-multipliers.md), and has [a seeded relative](seeded-polynomial-pin.md).

**Lemma 3 (uniform pin).** Fix words $U_i$ on $N$ points of a finite field $B$. Let $r\ge 1$ and $`A_0=k+2r+1\le A^{*}`$, and let the $`z_{ai}`$, for $`a<\sigma`$, be uniform polynomials in $B[Z]$ of degree at most $r$. A *solution* on a set $S$ of points is a polynomial $\Delta\ne 0$ of degree at most $r$, with polynomials $P_i$ of degree below $k+r$, such that $\Delta U_i=P_i$ on $S$ for all $i$. Except with probability

```math
\varepsilon_{\mathrm{pin}}=|B|^{-\sigma(r+1)}\binom{N}{A_0}\Big/\binom{A^{*}-r-1}{k+r},
```

the following holds. Whenever polynomials $g_a$ of degree below $k+r$ equal $`\sum_iz_{ai}U_i`$, for all $a$, on a set $S$ with $`|S|\ge A^{*}`$, there is a solution on $S$, and all solutions on $S$ have the same fractions $P_i/\Delta$.

*Proof.* Call a set *rigid* if it has no solution, and say that it *passes* if all $\sigma$ combinations have degree below $k+r$ on it. We show that a small rigid set rarely passes, and that a large one contains many small ones.

On a set of $A_0$ points, put $`\langle u,V\rangle=\sum_xu(x)V(x)/\prod_{x'\ne x}(x-x')`$. A word $V$ has degree below $k+r$ there exactly when $\langle Z^l,V\rangle=0$ for all $l\le r$. The linear map $`z\mapsto(\langle Z^l,\sum_iz_iU_i\rangle)_l`$ is onto $B^{r+1}$, unless some $\Delta\ne 0$ of degree at most $r$ has $\langle Z^j,\Delta U_i\rangle=0$ for all $i$ and all $j\le r$. Such a $\Delta$ gives a solution. So a rigid $A_0$-set passes with probability $|B|^{-\sigma(r+1)}$.

Now let $S$ be rigid, of size $m\ge A_0$. Any $k+r$ of its points extend to a rigid subset by at most $r+1$ more. Indeed, the $\Delta$ that work on the points so far form a space of dimension at most $r+1$. Each fixes its $P_i$ by interpolation, and adding a point of $S$ where one of them fails lowers the dimension.

A point whose removal makes $S$ non-rigid lies in every rigid subset. For $m>A_0$ there are at most $r+1$ such points, since the $k+r$ starting points could avoid any $r+2$ of them. So at least $m-r-1$ removals leave a rigid set, and each $A_0$-subset survives at most $m-A_0$ of those. The least possible number $\mathcal{N}(m)$ of rigid $A_0$-subsets therefore obeys

```math
\mathcal{N}(m)\ge\frac{m-r-1}{m-A_0}\,\mathcal{N}(m-1),\qquad\mathcal{N}(A_0)=1,
```

which gives $\mathcal{N}(m)\ge\binom{m-r-1}{k+r}$. If the $g_a$ fit on a rigid $S$, then all these subsets pass, and Markov's inequality gives $`\varepsilon_{\mathrm{pin}}`$. For two solutions, $`P_i\Delta'-P'_i\Delta`$ has degree below $A_0$ and vanishes on $S$, so it is zero. ∎

## C. The inner proof

The inner proof adapts the long proof, which is in Section E of [the batching page](../recursion/cross-prover-batching.md), and we keep most of its notation. The committed table $\mathrm{In}(i,c)$ holds the input of call $c$ in the check of wallet $i$. The outputs $\mathrm{Out}=p(\mathrm{In})$ are not committed. All $n$ checks pass exactly when a set of constraints on In and Out holds, and the long proof shows this in four stages.

First a *front end* sums the constraints with random weights, and binds the wallet index by sumchecks. Then a sumcheck binds the call index, which leaves a linear claim on a fold of In and a fold of Out.

Next, the claim on Out is carried back through the $R$ rounds of $p$, with one *layer* of sumchecks for each, until it too concerns In. A layer takes weights of a special product form, and a *Laurent step* before it puts them in that form. As in Sonic, by [Maller, Bowe, Kohlweiss and Meiklejohn](https://eprint.iacr.org/2019/099), the claim is the constant term $h_0$ of a Laurent polynomial. The prover gives the other coefficients $h_k$, and the value at a challenge $\theta$ is the new claim. Its weight on bit $\beta$ of group $o$ of the state has the form $\kappa_o\theta^{\beta}$.

Last, an *opening* checks the two claims on In against the commitment, following Ligerito, by [Novakovic and Angeris](https://eprint.iacr.org/2025/1187). It works in levels. Each level folds its encoded rows, commits to the result, and opens columns to check that the two agree.

We make six changes.

1. *The trees use $h$.* A leaf is the sponge of a column, and a node is one call on two 64-byte values. The $n_l$ leaves of level $l$ form $t_l$ equal *strata*, each with its own tree, and one column is opened in each. The root is the sponge of the $t_l$ subroots, and is sent. The first challenge has $b_0$ grinding bits.
2. *The front end stays in the clear,* and is unchanged. After the sumcheck over calls, the prover does not send the fold $S_1$ of In, but only its part $v_1=\langle U_1,S_1\rangle$ of the claim $v$. The part on the folded Out is then $h_0=v+v_1$.
3. *A Laurent step hides its 254 coefficients.* After $\theta$ the prover sends the value $v'$. The deferred check is $v'=\sum_kh_k\theta^k$.
4. *A layer hides its long polynomial.* A layer takes the calls in tiles, indexed by $e$, and its first two messages bind the position within a tile. The first, $y_0,\ldots,y_6$, is in the clear and gets the challenge $\gamma$. The second is a polynomial $H$, whose 381 free coefficients are hidden, and gets the challenge $\mathsf{y}$. So the verifier knows the claim $H(\mathsf{y})$ only as an affine form in $H$. Cubic rounds then bind the bits of $e$, and no others, to $\rho_e$. This leaves $v=\langle\Omega,\chi(L\hat{S})\rangle$ for the folded state $\hat{S}$, with the public weights $\Omega(o,\beta)=\sum_jg_j(\kappa_o\theta^{\beta})^{2^j}$, where $`g_j=\gamma^jc_j\omega^{(j)}(\mathsf{y})\,\mathrm{eq}(r^{2^j},\rho_e)`$ and $c_j$, $\omega^{(j)}$ and $r$ come from the weights of the incoming claim. Lemma 1 ends the layer, with both values sent and their check deferred. It gives $(U',h_0)$ for the next Laurent step or, after the last layer, a second claim $v_2=\langle U_2,S_2\rangle$ on In.
5. *The opening has two levels, and hides its last vector.*
   - A challenge $\mu$ merges the claims into $v_1+\mu v_2$. Lemma 2, with 50 symbols of 32 bits per call, has 6 rounds, and 2 more bind the 4 calls of a leaf. All 8 also fold the interleaved rows of level 0, which has rate 1/2.
   - The folded vector is committed as level 1, with rate 1/8 and 32 rows. One challenge gives a position in each stratum of level 0, and weights $\beta_i$. Each position makes an *evaluation claim*, that the encoding of the committed vector there equals the folded column. These join the running claim with the weights $\beta_i$.
   - Five rounds fold level 1, and the last vector is hidden. (At $n=4{,}096$ there are 64 rows and six rounds.) One challenge gives positions and weights for level 1. The deferred check is that the running claim, plus the weighted evaluation claims, holds on the last vector.
6. *Columns, paths and subroots are not sent.*

The inner proof thus has the shape of a wallet proof. Its *inner stub* is all that is sent: clear values, digests, roots and nonces. Its *inner body* is the $r_h$ hidden messages, the opened columns, the paths and the subroots. Ver runs the checks on clear values. We write $\mathrm{Check}'$ for the rest, which is all the hashes and the deferred checks of steps 3 to 5.

**Lemma 4 (the deferred checks are linear).** Given the inner stub and the challenges, the deferred checks are $r_h=2R+1$ equations over $F$. Each is affine in the bits of the hidden messages and the opened columns, with weights that Ver computes.

*Proof.* Step 3 is linear in the $h_k$, and $h_0$ and $v'$ are public. In step 4, the sum of $H$ over its domain is a linear form with a public value, which fixes one coefficient. A compressed round multiplies the hidden part of the claim by its challenge $\rho$. So the last claim is a public value plus $\prod\rho$ times a linear form in $H$, and it is compared with the public $\tilde{a}\tilde{b}$.

In step 5, a folded column is an eq-weighted sum of symbols $`\sum_b\mathsf{t}_bx_b`$, which is linear in their bits. Those of level 0 are carried through the rounds of level 1 in the same way as $H$. The weights on the last vector depend only on challenges. There are two checks and two hidden messages for each round of $p$, and one of each for the opening. ∎

**Theorem C (soundness of the inner proof).** Treat the hidden messages as messages that are read in full, and the trees as oracles. Let $E'$ be the unique decoder of level 0, with time $t_E$. If $E'$ yields no table on which all the constraints of all $n$ checks hold, then before grinding the rounds have the following errors, where $d_0$ and $d_1$ are the degrees of the front end's random weights.

| Stage | Errors, times $q$ |
|-|-|
| Front end | $d_0$; 3 per round; 2; 2 per round; $d_1$ |
| Sumcheck over calls | 2 per round |
| Laurent step | 254 |
| Layer | 7; 381; 3 per cubic round; 2 per quadratic round; 1 |
| The challenges $\mu$ and $\lambda$ | 1 each |
| Folds of level $l$ | $n_l+2$ per round |

The positions of level $l$ have error $((1+\mathrm{rate})/2+1/n_l)^{t_l}+1/q$. A doomed full transcript is rejected. We write $\varepsilon'$ for the largest of these errors after grinding.

*Proof.* An extractor's oracle may lack some columns. We read them as zero, since rejecting on them only helps. As on the batching page, two more states count as doomed: a word far from the code, and a nonzero partial fold of the errors in the constraints with fixed coefficients. If level 0 is outside the decoding radius, the state stays doomed, with no error, until the folds. Otherwise the claims refer to the decoded table.

Lemma 5 of the batching page takes a failed constraint to a false claim, so $v_1$ or $h_0$ is false. A false $v_1$ stays false. A false $h_0$ makes $\sum h_k\theta^k$ false except at 254 roots, and then the deferred check fails or $v'$ is false. Lemma 6 there covers $\gamma$, $\mathsf{y}$ and the rounds on $e$. Each conjugate $\mathsf{W}^{2^j}$ of the layer's weights is a tensor over the bits of $e$, so the last weight is $\Omega$. Our Lemma 1 ends the layer, and the next Laurent step accepts any $U'$.

If $v_1$ or $v_2$ is false, so is $v_1+\mu v_2$ for all but one $\mu$. Our Lemma 2 replaces the first step of the opening, which is Lemma 7 there. Each of its rounds folds the interleaved word along a line, and that case is proved there, from the proximity gaps of [Ben-Sasson et al.](https://eprint.iacr.org/2020/654) and [Diamond and Gruen](https://eprint.iacr.org/2024/1351). A far word stays far, except for $n_l$ challenges. For a close word, the fold of its codeword is the only candidate, and its claim stays false except for 2 challenges. The zero rows of the padding are codewords.

The rounds that draw positions go as they do there, with Lemma 2 of that page for the strata. In the last round, the vector is fixed before the challenge. If its claim is false, or some drawn position disagrees with it, the check is a nonzero affine form in the $\beta_i$. If its claim is true, then it is not the candidate, so its encoding lies outside the decoding radius of the folded word, and all positions agree with at most the stated probability. ∎

## D. The outer proof

The outer statement is the inner stub with its challenges, as bit strings. The witness is an inner body that $\mathrm{Check}'$ accepts, laid out as Keccak calls.

### The relation

The outer table $\mathrm{In}(c)$, for $`c<J=2^{13}`$, holds the input of each call as Keccak's 25 *lanes* of 64 bits. Again $\mathrm{Out}(c)=p(\mathrm{In}(c))$ by definition. We read a lane as an element of $F$ in the basis $X^z$, $`z<64`$, so two lanes hold one element of a hidden message.

A public layout gives each hashed string a run of consecutive calls. The lanes that a call absorbs are $\mathrm{In}(c)+\mathrm{Out}(c-1)$, or $\mathrm{In}(c)$ in the first call of a run. So the hidden data needs no place of its own, being linear in In and Out. The table is cut into *segments* of $k$ calls. In a segment of tree nodes, lanes 16 to 24 are constants and are not committed, and empty segments are zero.

There are three kinds of constraint.

- An *own constraint* $(c,l)$ fixes lane $l$ of call $c$ as the sponge's capacity, its padding or a node's constant requires.
- A *link constraint* $(c,l)$, for $`l<8`$, says where a digest goes. It sets $`\mathrm{Out}(c)_l`$ equal to a lane of the parent node, in the half that the public position names, or to a lane of the string of subroots, or to a lane of a public digest. Each call has at most one set of these.
- The $r_h$ equations of Lemma 4 are the deferred checks.

All of these hold exactly when the table spells an inner body that $\mathrm{Check}'$ accepts, since own constraints make each run a sponge and link constraints make the paths. Sibling digests and unused calls are free. Every constraint is affine in the bits of In and Out, so the only nonlinear thing to prove is $p$ itself.

### The commitment

We commit to rows $f_i$, which are polynomials of degree below $k$ over $B=\mathrm{GF}(2^{16})$, through their values $U_i$ on all $N=2^{16}$ points. Row $i$ holds the same 16 bits of every call in one segment.

The sumchecks will end in a claim about $\sum_iw_if_i$, with weights $w_i\in F$. To send that combination would take 16 bytes per coefficient. We send two smaller things instead: a short fold $y$ of it, and a combination $\mathsf{z}$ over $B$, at 2 bytes per coefficient, that ties $y$ to the columns.

For the fold, we split each row into *components*. Fix a monic polynomial $Y=\mathsf{s}'(Z)$ of degree $\mu'$, where $k=\mu'H'$. Fix bases $`\mathsf{X}_u(Z)`$ of degree $`u<\mu'`$ and $`\mathsf{Y}_j(Y)`$ of degree $j$. Every polynomial is then uniquely

```math
f=\sum_u\mathsf{X}_u\,f_{(u)}(Y),
```

and $`\deg f<\mu'm`$ exactly when all $`\deg f_{(u)}<m`$. With $Y=Z^2$ and $`\mathsf{X}_u=Z^u`$, for example, the components are the even and odd parts of $f$. Call $(j,u)$ of a segment supplies the coefficient of $`\mathsf{X}_u\mathsf{Y}_j`$ in $f_i$.

For the combination, take $\zeta\in F$ of degree 8 over $B$, and write $[w]\in B[Y]$ for the polynomial of degree below 8 whose value at $\zeta$ is $w$. Then $`\sum_i[w_i]\,f_i`$ has its coefficients in $B$. The multipliers are polynomials in $Y$, so they act on each component separately, and evaluating a component at $\zeta$ brings the weights back.

### The protocol

1. *Commit and pin.* The prover sends the root of a tree under $G$ on the columns $`(U_i(x))_i`$. The challenges are the multipliers $`z_{ai}`$ of Lemma 3, and the prover sends $`g_a=\sum_iz_{ai}f_i`$.
2. *Sum the constraints.* Challenges give the weights $\kappa_c\lambda_l$ to own constraints, $`\kappa_c\lambda'_l`$ to link constraints and $`\kappa''_i`$ to the equations. The sum is the inner product $v=\sum_c\langle A(c),\mathsf{D}(c)\rangle$, with $v$ and $A$ public. The 61 entries of $\mathsf{D}(c)$ are linear maps of the bits of call $c$, and the maps do not depend on $c$. Fifty read the lanes of In and Out, and 11 fold the six sponge blocks of a level-0 column.
3. *Bind the call index.* Thirteen quadratic rounds give $v=\langle U_1,\widetilde{\mathrm{In}}(r_1)\rangle+\langle U,\widetilde{\mathrm{Out}}(r_1)\rangle$. Here and in the next step, $U_1$ and $U$ are public tables of weights, as in Section C, and not committed rows. The prover sends the second part.
4. *Run a plain layer for each of the $R$ rounds.* The claim is $v=\sum_c\mathrm{eq}(r,c)\langle U,\chi(LS(c))+\mathrm{RC}\rangle$, where $S(c)$ is the state before the round. The verifier removes the round constant by adding $\langle U,\mathrm{RC}\rangle$. For each bit $i$ of $c$, the prover sends the coefficients $`\mathsf{q}_1,\mathsf{q}_2`$ of a quadratic $\mathsf{q}$, which leaves out that bit's eq factor as [Gruen](https://eprint.iacr.org/2024/108) suggests. The verifier puts $`\mathsf{q}_0=v+r_i(\mathsf{q}_1+\mathsf{q}_2)`$, draws $\rho$ and puts $v=\mathsf{q}(\rho)$. Lemma 1 ends the layer, which takes 47 field elements in all.
5. *Switch to symbols.* A challenge merges the two claims on In. Ver removes the constant lanes, and moves the eq factor of the segment into the weights of the two claims. Lemma 2, with 16-bit symbols, powers of one challenge and rounds over the rows, gives the weights $w_i$. Quadratic rounds over $u$ then give weights $e_u$, and a claim $\langle\bar{A},y\rangle=v$ about the coefficients of $`y=\sum_{i,u}w_ie_uf_{i(u)}`$.
6. *Send the fold.* The prover sends $y\in F[Y]$, of degree below $H'$, and the verifier checks the claim. The challenge is $\zeta$, which is rejected unless it has degree 8.
7. *Tie the fold to the columns.* The prover sends $`\mathsf{z}=\sum_i[w_i]\,f_i`$, a polynomial in $Z$ of degree below $k+7\mu'$. The verifier checks that $`\sum_ue_u\mathsf{z}_{(u)}(\zeta)=y(\zeta)`$. The last challenge is one point in each of $t$ strata, of sizes $N_j$. The prover opens those columns, and the verifier checks the $g_a$ and $\mathsf{z}$ against them.

Entries of $y$ and $\mathsf{z}$ that the checks determine are not sent. An honest prover passes step 7 because $`\mathsf{z}_{(u)}=\sum_i[w_i]\,f_{i(u)}`$, and $[w_i]$ has the value $w_i$ at $\zeta$.

**Lemma 5 (errors of the outer rounds).** Let $r$ and $`A^{*}`$ be the parameters of the pin, and $`\Theta=\max(A^{*},k+7\mu'+r)-1`$. There is a decoder that reads the committed columns and the $g_a$, such that if it yields no valid table, the errors before grinding are as follows.

| Step | Errors |
|-|-|
| 1 | $`\varepsilon_{\mathrm{pin}}`$ |
| 2 and 3 | $2/q$; $2/q$ per round |
| 4 | $2/q$ per round, both over calls and in Lemma 1; $1/q$ |
| 5 | $1/q$; $15/q$; $2/q$ per round |
| 6 | $(H'+r)/q$ |
| 7 | $(\Theta/t)^t/\prod_jN_j$ |

*Proof.* A set of at most $\Theta$ points, with $a_j$ of them in stratum $j$, contains all $t$ drawn points with probability $\prod a_j/N_j$. The inequality of arithmetic and geometric means bounds this by the last error. So it is enough to show that, unless an earlier challenge is exceptional, at most $\Theta$ points pass.

Let $S$ be the set where all the $g_a$ fit. If $`|S|<A^{*}`$ we are done. Otherwise Lemma 3 gives $\Delta$ and $P_i$, which the decoder can find from any $A_0$ points of $S$, since by the last step of its proof the solutions on those points have the same fractions.

To take components of the fractions $P_i/\Delta$, we make their denominator a polynomial in $Y$. Let $\bar{\Delta}\in B[Y]$ be the characteristic polynomial of multiplication by $Y$ on $B[Z]/(\Delta)$. Then $\deg\bar{\Delta}\le r$, and $\bar{\Delta}(Y)=\Delta\Delta'$ for some polynomial $\Delta'$. The new numerators $M_i=\Delta'P_i$ have degree below $\mu'(H'+r)$. Call $m\in F[Y]$ *legal* if $m=\bar{\Delta}y'$ with $`\deg y'<H'`$. All the $`M_{i(u)}`$ are legal exactly when all the $P_i/\Delta$ are polynomials of degree below $k$.

Suppose that some $`M_{i(u)}`$ is illegal. Then the state is doomed, with no error, until the folds of step 5. The legal polynomials form a subspace, so a line with an illegal end has at most one legal point, and each fold keeps an illegal polynomial for all but one challenge.

Otherwise the table is defined, and it fails a constraint. An error in a lane is nonzero in $F$, and the weights of step 2 are distinct monomials, so the error of the sum is a nonzero polynomial of degree at most 2. Step 3 is a sumcheck on products of multilinear tables, and the maps $\mathsf{D}$ commute with the fold, so one of the two parts is false. In step 4 the true $`\mathsf{q}^{*}`$ is the sum over the other bits, with their eq factors, and has degree 2. The true claim is

```math
(1+r_i)\mathsf{q}^{*}(0)+r_i\mathsf{q}^{*}(1)=\mathsf{q}_0^{*}+r_i(\mathsf{q}_1^{*}+\mathsf{q}_2^{*}),
```

so a false one forces $`\mathsf{q}\ne\mathsf{q}^{*}`$. Lemmas 1 and 2 carry the false claim on to step 6.

In both cases $`m=\sum w_ie_uM_{i(u)}`$ differs from $\bar{\Delta}y$, since $m$ is illegal or its quotient fails the claim that $y$ passes. The two agree at fewer than $H'+r$ values of $\zeta$, which we exclude. Now suppose that $`\Delta\mathsf{z}=\sum[w_i]\,P_i`$. Multiplying by $\Delta'$, taking components and evaluating at $\zeta$ would give $\bar{\Delta}(\zeta)y(\zeta)=m(\zeta)$. So the two sides differ. Their difference has degree below $k+7\mu'+r$ and vanishes at every passing point of $S$, so at most $\Theta$ points pass. ∎

The outer tree is under the random oracle, so here an extractor needs no rewinding.

**Theorem D (extracting the inner body).** Let every outer round have error at most $\varepsilon''$, and let the outer tree have 224-bit values. An extractor that reads the log of queries returns, for every accepted batch, an inner body that $\mathrm{Check}'$ accepts, except with probability

```math
Q\varepsilon''+\frac{1.5Q^2}{2^{224}}+\frac{2Q^2}{2^{256}}.
```

*Proof.* A *slot* is a place in a query's input that holds a tree value or a state of the chain. Exclude a *clash*, in which a fresh tree or chain value equals an earlier value or a slot of an earlier query. A query of $\beta$ blocks supplies one fresh value and at most $3\beta$ targets of each kind (the top node has 18 slots in 8 blocks), which gives the last two terms.

Every query of the chain after the first input has one slot for a state, and yields one fresh state. So in an accepted transcript, each slot's value was output by exactly one earlier query. By induction, each transcript and tree was asked in order, and each state names one prefix with its nonces. For an outer round, that prefix contains the inner stub and comes after its challenges.

So the statement, the committed columns and all the messages are fixed before each answer, which is exceptional with probability at most $\varepsilon''$. Columns that are not in the log count as erased, and Lemma 3 has a smaller bound on fewer points. The relation does not depend on $G$. ∎

## E. Two nested forks

Theorem D gives one inner body, which opens only some columns of the big table. The *inner fork* rewinds the attacker to the batch's first query, and collects inner bodies until the table can be decoded. That gives one body for each wallet, which in turn opens only a few of the wallet's columns. So the *wallet fork* rewinds to a wallet's first query, and collects bodies until the witness can be decoded, running the inner fork to get each one.

We use the terms of Section B of [the batching page](../recursion/cross-prover-batching.md). A *fork state* $s$ is a history that ends at a fresh query for a challenge, with zero grinding bits, and $V(s)$ is the event of passing through it. It is a *first state* if the query is a first query. Each full history *designates* at most one accepted stub for each first query, with a body or with none. A run from $s$ is *useful* if the designated stub contains the query at $s$ and has a body, and $P(s)$ is the probability of this. A first state is *used* if the main run is useful for it. A *sample* at $s$ is drawn by rerunning from $s$ until a run is useful.

A sample's *tuple* at a round is the list of its 64-byte roots and message hashes so far, with their nonces. For a wallet proof these lie under the stub's 32-byte digests, together with a key. For the inner proof they are in the stub itself. A *pair* is a tuple with a position of that round's message that the body opens, and a message shown in full counts as one symbol at one position. Coll is the event that the samples at one state show more than $K$ tuples, or two symbols at one pair.

**Normalization.** The weights of the inner statement depend on the wallets' challenges, so those must be fixed before the first inner challenge. We therefore make the main line ask its queries in order. Before a wallet's query for round $i$, it asks those for the earlier rounds. Before a first input of the chain, it asks the four queries of every listed $`(x_i,\mathrm{stub}_i)`$. A listed wallet proof fills at least two blocks, so each of the four rounds still has at most $Q$ queries.

An added query only reserves its answer. The bits are drawn when first read, and are shared by all runs through that history, which keeps the distribution. The added queries are prefixes of one string, so each costs one block, and the time is at most $4T$.

The chain needs no added queries. A run, main or repeated, whose log shows a clash in the chain designates nothing. Otherwise the chain's queries come in order, and their numbers $Q_i$ in the inner rounds satisfy $\sum Q_i\le Q$. This is Lemma 7 of [our general treatment of rewinding](../recursion/native-challenge-aggregation.md), with the absorbing queries as links that have no challenge.

**Lemma 6 (inner fork).** For each first query, designate one accepted inner stub, with the body from Theorem D or with none. Let $M=4n_0$ and $t_E\le T$, and let $n_12^{-b}\le r_h$, where $b$ is the number of grinding bits after the root of level 1. Then a loop of at most $M$ samples at each used first state returns bodies that Check accepts for all $n$ wallet proofs, except with probability

```math
4Q\varepsilon'+Qe^{-M/8}+\frac{t'_1+8t'_2}{W_h},
```

where $`t'_1=4T(1+MQ2^{-b_0})`$ and $`t'_2=4T(1+Q2^{-b_0}+16r_hQ)`$. All the loops together cost at most $5MQT2^{-b_0}$ in expectation, and the output of a loop depends only on its state and fresh randomness.

*Proof.* Apply Proposition 5 of [the general treatment](../recursion/native-challenge-aggregation.md), with $K=1$ and the errors of Theorem C. Roots, digests and clear values lie in the query in full, so each state has one tuple. Two symbols at one position give a collision of $h$, found by walking down from the string of subroots and along the path. So do two messages under one digest.

That proposition draws $M_i$ samples in each later round $i$. Its condition on $M_i$ serves only to bound by $1/8$ the probability that a run shows a new pair in some later round, and we can meet that bound more cheaply. Rounds in the clear have no pairs, and need no samples. Take $M_i+1=16n_1$ for the tree of level 1, and $M_i+1=16r_h$ for each hidden message. Claim 1 there then gives $1/16+r_h/(16r_h)=1/8$. With these choices $\sum M_iQ_i2^{-b_i}\le 16r_hQ$, and also $\sum Q_i\varepsilon'\le Q\varepsilon'$.

In expectation there are at most $Q2^{-b_0}$ first states. Each sample costs runs of time $4T$, and one decoding. A table on which all the constraints hold spells the bodies. ∎

For the wallet fork, this loop is a costly way of getting a body out of a finished run. For a designated wallet proof, let $\mathsf{Body}$ be its body from the loop at the first inner state of its batch, or none. $\mathsf{Body}$ uses fresh randomness, and does not extend the history. Sampling it for one wallet costs a whole loop, so the expected cost, summed over wallet proofs, is at most

```math
C=5nMQT2^{-b_0}.
```

The $b_0$ grinding bits on the first challenge are what keep this cost down.

The next lemma adds this cost to Theorem B of the batching page, and sharpens that theorem in one place. There, the algorithm that finds a $(K+1)$-way collision draws as many samples as the extractor, a few times $K\ell$. But rare tuples hardly disturb the extractor, and if the tuples are spread widely enough to disturb it, then $16(K+1)$ samples are likely to show $K+1$ of them. So the extractor's own loop is charged only to collisions of the full 64-byte hash.

**Lemma 7 (wallet fork with costly bodies).** Let $K\ge 1$ and $M_1=6(K\ell+1)$. The extractor Ext draws up to $M_1$ samples at each used first state of a wallet proof. It keeps the opened columns for every first-round tuple that it sees, and stops on a witness or on two symbols at one pair. It fails with probability at most

```math
4KQ\sum_i\varepsilon_i2^{-b_i}+Qe^{-M_1/12}+\frac{t_1}{W_h}+\frac{2t_0}{W_K}+8t_2\Big(\frac{1}{W_h}+\frac{1}{W_K}\Big),
```

where

```math
\begin{aligned}t_0&=4T+C+16(K+1)(4QT+C),\\t_1&=4T+C+M_1(4QT+C),\\t_2&=4T+2C+4QT+24K\Big(4QT\sum_{i\ge 2}2^{-b_i}+3C\Big).\end{aligned}
```

Its expected time is at most $t_1+M_1QT$, if the wallet proof's decoder runs in time $T$.

*Proof.* A run now includes sampling $\mathsf{Body}$. The bounds on probabilities in the proof of Theorem B use only that the samples are independent given $s$, and that earlier samples are fixed before each challenge, so they stand. We recall its terms. $Z$ is the event that a run is useful, shows nothing new at any of its four states, and still gives no witness. This needs a lucky challenge, and has probability at most $\gamma(s)$. And $\beta(s)$ is the probability that a run is useful and gives Coll at a later state.

At a first state, *list* the $K$ likeliest tuples of a sample. The list depends only on $s$. Call $s$ *wide* if a sample's tuple is unlisted with probability above $1/8$. At a wide state any $K$ tuples miss more than $1/8$ of the samples. So $K+1$ distinct tuples take at most $8(K+1)$ samples on average, and $16(K+1)$ suffice with probability at least $1/2$. First-round tuples are one-call inputs whose hashes all begin with the stub's first digest. So some used state is wide with probability at most $2t_0/W_K$.

At the other states, limit the first-round candidates in that proof to listed tuples, and add "listed" to the event $Z$. The bound $\gamma(s)$ is unchanged. Suppose that $\gamma\le P/4$ and $\beta\le P/8$. A sample stops Ext or adds a pair at a listed tuple, unless it lies in $Z$, gives Coll at a later state, shows a new pair at a later state, or is unlisted. These have probability at most $1/4+1/8+1/8+1/8$ in all. There are at most $`K\ell<M_1/6`$ pairs at listed tuples, so by Hoeffding's inequality the loop survives with probability at most $e^{-2(3/8-1/6)^2M_1}\le e^{-M_1/12}$.

Used states with $\gamma>P/4$ or $\beta>P/8$ give the first and last terms, as in Theorem B. Two symbols at one pair are a collision of $h$, which gives $t_1/W_h$.

For the times, $M$ samples at $s$ cost $M/P(s)$ runs of time $4T$, plus the cost of $\mathsf{Body}$, and are begun with probability $`\Pr[V(s)]\,P(s)`$. Each designated stub has one query per round, so round $i$ contributes at most $M(4QT2^{-b_i}+C)$. ∎

**Theorem E (knowledge soundness).** Fix one parameter set, which meets the condition of Lemma 6 on grinding, and let $\varepsilon=\max(\varepsilon',\varepsilon'')$. Assume the work factors $W_h$ and $W_K$, for some $K\ge 1$. Let the main line make $Q$ classical queries in time $T$, where $T$ is also at least $t_E$ and the time of the wallet proof's decoder. Then in the knowledge game of Section A, the extractor fails with probability at most

```math
5Q\varepsilon+\frac{1.5Q^2}{2^{224}}+\frac{4Q^2}{2^{256}}+Qe^{-M/8}+\frac{t'_1+8t'_2}{W_h}+(\text{the bound of Lemma 7}).
```

With $n_s$ simulated proofs, made from uniform fresh bytes, add $n_s(\delta+Q2^{-256})$, where $\delta$ is the advantage against keyed $h$ as a pseudorandom function.

*Proof.* In the main run, Theorem D gives every designated inner stub a body, Lemma 6 gives every designated wallet proof a body, and Lemma 7 gives it a witness. Batches that share a first query share their statement, so one for each query is enough. A failure in a rerun only makes that run not useful. At each level, the answers under other tags count as randomness of the main line.

A further $2Q^2/2^{256}$ lets a wallet's queries hold a 256-bit hash in place of the statement. This and the programmed points are handled as in Theorem F1 of the batching page. Normalization changes the run only if an added query holds a first digest before the simulator makes it, and Lemma 8 there bounds that event. Take the union. ∎

**Corollary (closed form).** If also $b_0\ge 3$, and $c=4+20nn_02^{-b_0}$, then the displayed bound of Theorem E is at most

```math
\begin{aligned}&5Q\varepsilon+4KQ\sum_i\frac{\varepsilon_i}{2^{b_i}}+\frac{1.5Q^2}{2^{224}}+\frac{4Q^2}{2^{256}}+Q\big(e^{-n_0/2}+e^{-M_1/12}\big)\\&\qquad+QT\Big(\frac{(M_1+576K+18)c+512r_h+40}{W_h}+\frac{(608K+50)c}{W_K}\Big).\end{aligned}
```

*Proof.* We have $c=4+C/(QT)$, $T\le QT$ and $`\sum_{i\ge 2}2^{-b_i}\le 3`$. So $t_1\le(M_1+1)cQT$, $8t_2\le(576K+16)cQT$ and $2t_0+8t_2\le(608K+50)cQT$. For $b_0\ge 3$ we also have $`t'_1+8t'_2\le(40+4M2^{-b_0}+512r_h)QT`$, and $4M2^{-b_0}\le c$. ∎

If validators accept several parameter sets for the batch proof, each meeting the conditions on grinding, the attacker chooses among them. The first input names the set, so the chain's queries divide among the sets, and the closed form holds with the largest $\varepsilon$, $c$, $r_h$ and $t_E$ and the smallest $n_0$. Validators that accept batches of 4,096 as well as 1,024 therefore have the figures for 4,096.

**Proposition 8 (privacy and robustness).** The bound on zero knowledge in Theorem F2 of the batching page holds, with $T$ and $Q$ counting also the work that makes the batch proofs which the distinguisher sees. Suppose that the aggregator admits a wallet proof by running Coins and then Check, as in Theorem F3 there, and let $T$ and $Q$ count its work. Then every batch of admitted proofs that is attempted can be aggregated from its bodies within three attempts, except with probability $Q2^{-173}+2Q^2/2^{256}+2(1+Q)T/W_h$.

*Proof.* The batch proof is a function of the wallet proofs and $G$, so a distinguisher can compute it from them, at the cost of the aggregator's work. All its steps are complete unless Ver refuses a challenge, because it lies in a subfield or makes a divisor zero. The aggregator then restarts from the next valid first nonce. A refusal needs one of at most 50 challenges to lie in $\mathrm{GF}(2^{64})$, or fresh challenges to hit a root of one of at most 100 nonzero polynomials of degree below $2^{20}$.

Exclude a clash in the chain, at $2Q^2/2^{256}$ as in Theorem D. Let $s$ be a history that ends at a fresh first input. For any one table, the aggregator's challenges after $s$ are then fresh, so an attempt fails with probability below $2^{-58}$, and three fail with probability below $2^{-174}$. But the attacker may choose the table later, since only $h$ binds it. Let $\phi(s)$ be the probability that a run from $s$ has no clash and three failed attempts at that input. Histories with $\phi(s)\le 2^{-173}$ give the first term. For the others, a collision finder reruns from each $s$ at which this event happens until it happens again, in expected time at most $QT$ in all. If $\phi(s)>2^{-173}$, no table accounts for half of $\phi(s)$. So with probability at least $1/2$ the second table is a different one under the same root, which gives a collision of $h$. ∎

## F. Parameters

### Round errors and bytes

We aim at 113 bits per round, counting grinding. For $n=1{,}024$, [we compute](../../code/short-proofs/short-batch-proof/security_bits.py) the following errors for the rounds that draw positions.

| Commitment | Length | Rate | Columns opened | Grinding bits | Error |
|-|-|-|-|-|-|
| Inner, level 0 | 229,376 | 1/2 | 224 | 20 | $2^{-112.97}$ |
| Inner, level 1 | 28,672 | 1/8 | 112 | 20 | $2^{-112.96}$ |
| Outer | 65,536 | 1/64 | 18 | 22 | $2^{-113.05}$ |

The inner proof has $b_0=20$, and $r_h=25$ at 12 Keccak rounds or 49 at 24. Its front end has $d_0=12$ and $d_1=1$. The folds of its two levels have 3 and 0 grinding bits (5 and 1 at $n=4{,}096$), for an error of $2^{-113.19}$.

The outer commitment has 592 rows (696 at 24 rounds, or at $n=4{,}096$), with $k=1{,}024$ and $\mu'=32$. Its pin has $\sigma=2$, $r=325$ and $`A^{*}=1{,}898`$, for an error of $2^{-113.4}$. Fourteen of its strata have 4,096 points, and four have 2,048.

So we may take $\varepsilon=2^{-112.95}$, and $c=2^{12.1}$. The 224-bit values of the outer tree would by themselves cap the bound at 111 bits, and 256-bit values would cost 852 bytes more.

At 12 rounds the bytes [divide](../../code/short-proofs/short-batch-proof/prover/run.out) as follows. Half of them are the outer opening.

| Part | Bytes |
|-|-|
| Inner: first root, front end, sumcheck over calls, and layers (1,088 each) | 15,028 |
| Inner: opening | 1,080 |
| Outer: root and pin (step 1) | 5,424 |
| Outer: inner product (step 3) | 432 |
| Outer: plain layers (step 4) | 9,024 |
| Outer: opening (steps 5 to 7) | 30,948 |
| Total | 61,936 |

Of the 6,409 calls in the outer table, 3,295 hash paths and subroots, 1,792 hash opened columns and 1,322 hash hidden messages. There are 7,309 calls at 24 rounds, and 7,839 at $n=4{,}096$.

### Bits

Bits are $\log_2T$ where the bound of Theorem E reaches 1/2, at $Q=T$. The wallet proof has $\ell=2^{16}$ and grinding bits 0, 0, 0 and 16, and its four $\varepsilon_i2^{-b_i}$ come to [201, 117.3, 115.3 and 116.0 bits](../recursion/cross-prover-batching.md#the-wallet-proofs).

We take the work factors from Section G of [the batching page](../recursion/cross-prover-batching.md). The values $W_h=2^{254.5}$ and $W_1=2^{126.5}$ follow from the published security claims for the sponge. The values $`W_{11}=2^{235.7}`$ and $`W_{15}=2^{241.5}`$ are that page's multicollision assumption, which it derives from the same claims.

Each cell below gives the figure for $K=15$, and then that for $K=1$. The last column is for a statement whose own hashes have 256 bits, where a reduction must run the whole extractor before it can find a collision.

| | Bits | Extractor's time over $QT$ | Bits with 256-bit hashes in the statement |
|-|-|-|-|
| $n=1{,}024$ | 106.7; 52.0 | $2^{34.6}$; $2^{30.7}$ | 45; 47 |
| $n=4{,}096$ | 105.3; 50.0 | $2^{38.6}$; $2^{34.7}$ | 43; 45 |
| $n=1{,}024$, if $b_0$ were 24 | 107.1; 54.0 | $2^{30.6}$; $2^{26.7}$ | 47; 49 |
| Long proof, by Lemma 7 with $C=0$ | 107.5; 57.3 | $2^{24.8}$; $2^{20.9}$ | 50; 52 |

The long proof does best at $K=11$, with 107.9 bits, where the short proof has 104.8. Grinding the wallet's first challenge would not help the short proof, since $C$ dominates its times. Can the factor 5 in $C$ be removed? The first line would then read 107.0 and about 53.

These bits measure the time of the main line, which includes running the outer decoder on every accepted batch. The decoder evaluates the 1,184 multipliers of the pin at all points to find $S$, which takes $2^{29.2}$ products in $B$ by fast transforms. If the fractions are polynomials, then on $S$ each row differs from its polynomial only at roots of $\Delta$. So it is enough to decode the 592 rows from $A_0=1{,}675$ points of $S$ with at most $r$ errors, which takes a small multiple of $592A_0^2=2^{30.6}$ products. Making a batch takes about $2^{23}$ queries. Counting a product and a query alike, $T$ can therefore exceed the attacker's own time by up to about ten bits, while $Q$ does not grow. With the full ten bits, and measured in the attacker's own time, the first two lines of the table [give](../../code/short-proofs/short-batch-proof/security_bits.py) 102.5; 47.0 and 100.5; 45.0 bits, and their last column loses five. The decoders of level 0 and of a wallet proof only set a floor on $T$, far below these levels.

## G. The prototype, its variants and Lean

### Measurements

[The prototype](../../code/short-proofs/short-batch-proof/) runs Sections C and D from wallet proof to validator. It takes the wallets, admission and the front end from [the batching page's prototype](../../code/recursion/cross-prover-batching/row/), so the long and the short proof run on the same distinct wallet proofs. The short proof has a fixed length: 61,936 bytes at 12 rounds, 87,760 at 24, and 67,048 at $n=4{,}096$. The long one varies by a few kB with its challenges.

The [times](../../code/short-proofs/short-batch-proof/prover/timings.out) are medians on one core of a Xeon 8488C. The aggregator's include admission, and count grinding at its mean, which is about 50 ms per batch. At 24 rounds the long proof takes 1.28 ms per wallet, against 1.57 for the short one.

About 160 ms of the aggregator's time is a fixed cost per batch, so small batches lose: with 256 wallets it takes 1.48 ms for each, against 0.87 for the long proof. Padding $n$ to a power of 2 can double the costs. Rejected wallet proofs are dropped, and one bad submission in nine adds 0.03 ms per wallet. The aggregator needs 1.0 GB of memory, or 3.3 GB at $n=4{,}096$. A validator takes about 41 µs per wallet, plus 3 to 4 ms per batch.

### Where the prototype departs from the theorem

- It aborts on a refused challenge, where Proposition 8 starts again.
- It skips the few bits of grinding in the long proof's sumchecks and layers. A target of 113 bits does not need them, but one of 120 would.

That the prototype's outer constraints equal $\mathrm{Check}'$ is [tested](../../code/short-proofs/short-batch-proof/prover/run.out), and not proved. At $n=1{,}024$ we change one bit in each of the 151,552 committed lanes of the outer table, hash the change up to the public digest and update that digest, so that at most one constraint fails. The weighted sum of the constraints then vanishes exactly when a direct $\mathrm{Check}'$, which reads the inner body and hashes it with a plain sponge, accepts. Both accept only changes to siblings and unused calls. Removing the own constraints, the link constraints or the equations lets through just the changes that they guard against.

The direct check takes the weights of the deferred checks from the verifier. Those are tested by cheating provers, who carry a false claim through the front end and the layers, or move it into the vector of level 1 or the last vector. The plain layers and the outer commitment are also tested on their own. Prover and verifier share code.

### Choosing the oracle's hash

For $G$, the prototype uses BLAKE3 for the wallets' challenges, and [BLAKE3 under public keys](../systems/hash-modes.md) for the batch proof's transcript and outer tree. We assume that these calls act as a random oracle. This heuristic step deserves care here, because the Keccak layers are uncommitted in both proofs. That is the setting in which [Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118) attack Fiat–Shamir. So $G$ must be built from a primitive other than $p$. A statement that computed BLAKE3 would put the prototype's $G$ inside a relation.

Section E of [the batch Keccak prover](batch-keccak-prover.md) discusses this heuristic. One of its precautions is that a tree under the oracle commits to all the inputs. Here that holds only for the outer proof, since the inner table is committed under $h$, whose permutation is the one that the layers prove.

### Shorter variants

The code goes further in three ways, none of which Theorem E covers. The table gives [sizes](../../code/short-proofs/short-batch-proof/prover/run.out) and [times](../../code/short-proofs/short-batch-proof/prover/timings.out).

| Variant, at 12 rounds and $n=1{,}024$ | Batch proof, kB | Aggregator's time per wallet, ms |
|-|-|-|
| Sections C and D | 61.9 | 1.01 |
| More messages hidden, and level 1 pinned | 55.5 | 1.02 |
| Also a third proof | 42.0 | 1.07 |

The second line hides more of each layer: the last cubic rounds as trivariate polynomials, and Lemma 1 as two levels of Laurent polynomials. It also pins level 1, so as to open fewer columns there. Part B of [the short block proof](short-block-proof.md) specifies this as SP2, with challenges drawn so as to avoid aborts, and bounds its round errors under an assumption on the form of the constraints.

The last line does to the outer opening what we did to the inner one. The outer tree goes under $h$, and the $g_a$, $y$, $\mathsf{z}$, the columns and the paths are hidden in a third table of at most 512 calls. The checks of steps 6 and 7 become three linear claims on the bytes of that table: one on $y$, one at $\zeta$, and a random combination of the checks on the columns. The last is drawn with the positions, and adds $1/q$ to their error. A proof as in Section D, with $k=320$ and 14 columns, proves the third table. The second table is then no longer in the log, so an extractor would need a third fork, and we expect fewer bits.

### Lean

Lemma 3 is proved in Lean, as `rigid_line_bound` and `rigid_line_unique` in [the development for hidden hash calls](../../lean/short-proofs/hidden-hash-call-proof/), and `pin_short_batch` there shows that $`\varepsilon_{\mathrm{pin}}\le 2^{-113}`$ at the parameters of Section F. The same file has the algebraic core of Lemma 5, for a variant of our commitment (`gadget_class`, `gadget_sound`). [The batching page's development](../../lean/recursion/cross-prover-batching/) has the identity of Lemma 2 and its false case (`switch_id`, `sq_chain_false`), the count for strata (`eps4`), and, one step at a time and given Fact 2 of that page, the error counts 254, 7, 381 and 3 that the inner layers share with the long proof's.

[This page's folder](../../lean/short-proofs/short-batch-proof/) has the two counts in Lemma 7, for wide states and for the loop (`progress_wide`, `progress_long_loop`). Its model is a sampling process with finitely many answers, without oracles or running times, and it has instances that meet the hypotheses for every $K$. The other steps, and their composition, are argued on paper.
