# Batching fast wallet proofs with no random oracle in the circuit

Tachyon, Zcash's proposed next protocol, merges the proofs of many payments by folding curve commitments. With hashes, the usual substitute is recursion: someone proves that they have verified the wallets' proofs. But a verifier computes Fiat–Shamir challenges, and once a circuit computes the challenge hash, theorems in the random-oracle model no longer apply ([Chapter 7](../../07-recursion.md)). Can we batch hash-based proofs and keep a theorem?

We can, for one level of batching, if each payment leaves 1.5 kB on chain from which validators compute its challenges themselves. This also makes batching fast, because little remains of a verifier once its challenges are public. On a benchmark shaped like a payment, a wallet proves in 0.3 ms and uploads 43 kB. A *block prover* then *absorbs* many uploads into one *block proof*, at 1.7 ms per wallet. Against classical attackers, and given correct circuits, we prove that the wallets' witnesses can be extracted and that the uploads hide them.

The price is paid in bytes and in tightness. In our largest batch, a wallet's proof still takes 4.5 kB on chain, counting its share of the block proof. And our extractor rewinds, so it needs 512-bit digests. With these and some grinding, as in the figures above, the bound for the proof system reaches 1/2 at $2^{118}$ work and $2^{-20}$ at $2^{100}$. With 256-bit digests the block prover takes 1.1 ms per wallet, but the bound gives only 55 bits.

## The idea

A hash-based proof uses its hash for two jobs: to commit to messages, and to draw challenges. We give the jobs to different functions. Commitments use a concrete hash $h$, which a circuit may compute. Challenges come from a random oracle $G$, which no circuit ever calls. The inputs to $G$ are the statement, the Merkle roots, the short messages and some nonces. All but the statement make up the *stub*, the part of a wallet's proof that stays on chain, as in [the logged design](../systems/logged-design.md).

To see what this leaves for the circuit, take a proof in the style of Ligero. The wallet arranges its witness as a matrix, encodes each row with a Reed–Solomon code, and hashes the columns into a Merkle tree. A challenge picks coefficients $\omega_1,\omega_2,\ldots$, and the wallet answers with that combination $y$ of the rows. Since $y$ is long, it too is hashed with $h$, and only its digest goes into the stub. Another challenge picks columns to open. For an opened column $c$, at the point $\alpha$, the verifier checks a Merkle path and the equation

```math
y(\alpha)=\omega_1c_1+\omega_2c_2+\cdots.
```

In a circuit that derived its own challenges, $\omega$ and $\alpha$ would be variables, and this equation would be full of products. When they are public, it is linear in $c$ and $y$. Both are already inputs to $h$. The Merkle path is linear too, apart from the hashing: with the position public, it says that the output of one call equals a known part of the input of the next.

So the whole verifier becomes a list of hash calls, with linear equations between their inputs and outputs. The block prover commits to the inputs of the calls and to nothing else. Sumchecks carry any linear claim about the outputs backward through the rounds of the hash, until it is a claim about the inputs (Section D).

The cost is now counted in calls, so the wallet's proof should need few. We take a fast protocol from [the page on inversion gates](../short-proofs/inversion-gates.md) and replace its commitment, which is built from seeds, with hashed columns (Section E). The original takes 236 µs and 49 kB, and its verifier computes about 20,900 AES blocks and 2,200 hash calls. Ours takes 306 µs and 43 kB, and is checked in at most 505 calls of the Keccak permutation. Section F gives a lower bound for commitments of this kind, whose openings must hide the data.

What we lose is the usual way to extract. Were $h$ an oracle, the extractor could read the whole matrix from its query log. Ours sees only the 52 columns, out of 512, that one proof opens. So it reruns the adversary from the proof's first challenge, and collects columns until it can decode (Section C). Any of the adversary's $Q$ queries might be the place to rerun from, and a rerun takes up to its whole time $T$. The work therefore grows as $QT$, and $h$ must resist collisions at that work. This is why our bound needs digests twice as wide as usual.

## Where it stops

The block proof is large, at 1.01 MB for 64 wallets and 1.50 MB for 512, and it cannot be merged again. With the stub, that comes to 17.4 kB or 4.5 kB per wallet, plus a statement of 288 bytes, which is [224 bytes of fields](../../code/shared/gate-statement/kernels.h) and the digest of a table. By [our count](../../conventions.md#tachyons-sizes), a whole merged payment in a full Tachyon block takes 0.77 kB. Validators save bytes by batching, but no time: they spend 171 µs per wallet in our largest batch, while checking the upload itself takes 145 µs.

All the bounds are classical. The bound on hiding grows with the number of uploads. Per attempt, it gives 119 bits for one upload and about 90 for a year of full blocks (Section G).

The statement of our prototypes uses a non-standard hash, and we have not absorbed a spend on a standard one. Section G lists where the prototypes differ from the specification.

## A. Definitions

Let $K=\mathrm{GF}(2^{128})$, with the basis $`\beta_0,\ldots,\beta_{127}`$ over $`\mathbb{F}_2`$. A *word* has 128 bits, and is the element $`z=\sum_u\beta_u\,\mathrm{bit}_u(z)`$ of $K$. The multilinear extension of equality is $\mathrm{eq}(\tau,j)=\prod_i(\tau_ij_i+(1+\tau_i)(1+j_i))$. We often use that a nonzero polynomial of total degree $d$ vanishes at a uniform point of $K^n$ with probability at most $d/|K|$.

**Statements and tables.** The relation is $R(x,\mathsf{Tab},w)$. Here $\mathsf{Tab}$ is a public table, which a proof can read at hidden positions, and the statement $x$ contains its digest $\mathsf{dg}=h(\mathsf{Tab})$. A wallet keeps a cached copy of the table.

**Primitives.** $G$ is a programmable random oracle, queried classically. $h$ is a sponge hash on a permutation $p$, which is a different primitive. The relation, and whatever makes statements, may call $h$ but never $G$. Our bounds use three quantities.

- $W$ is the *work factor* of $h$ for collisions. We assume that each explicit algorithm below, of expected time $\theta$, outputs a collision with probability at most $\theta/W$. The bound is linear because the time is only expected: an algorithm can run a full birthday search with small probability.
- $\delta_h$ bounds the advantage in telling $h(\langle\sigma,m\rangle)$ from a uniform digest, for one chosen $m$ and a hidden uniform 16-byte salt $\sigma$. Here $\langle\sigma,m\rangle$ is the fixed injective encoding that the wallet uses for its leaves.
- $`\varepsilon_{\mathrm{prg}}`$ bounds the advantage against the generator that expands a fresh seed into the randomness for one attempt at a proof.

The next three definitions say what we need of a wallet's proof. Section E builds one that meets them.

**Linear-decision proof.** This is a public-coin interactive oracle proof with $r$ rounds, messages $\Pi_i$ and challenges $\rho_i$, each a uniform string of bits. The first message has $M$ symbols, the columns of our example, and the verifier reads it on a set chosen by the challenges. Each later message is read in full. It is either *kept*, and goes into the stub, or *long*, and only its digest does. Each round may also have a predicate, which reads only $x$ and that round's challenge. (It can reject the strings that encode no set of positions, for example.) The verifier accepts if the predicates hold and $Az=b$. Here $z$ lists the bits read from $\Pi_1$ and from the long messages, while $A$ and $b$, over $K$, depend only on $x$, $\mathsf{Tab}$, the challenges and the kept messages.

**Two-message round-by-round knowledge.** Informally, a prover whose first two messages yield no witness can succeed only through one lucky challenge. Since our extractor will know just part of $\Pi_1$, we allow its symbols to be erased, and the verifier rejects on reading an erased one.

Formally, each prefix of a transcript that ends in a challenge is *doomed* or *alive*. The empty prefix is doomed, and a doomed full transcript is rejected. There is a deterministic decoder $E(x,\mathsf{Tab},\Pi_1,\rho_1,\Pi_2)$, which runs in time $t_E$, and there are *round errors* $\varepsilon_i$ with two properties.

- For every $x$, $\mathsf{Tab}$ and $\Pi_1$, the challenge $\rho_1$ gives an alive prefix with probability at most $\varepsilon_1$.
- For $i\ge 2$, every doomed prefix and every $\Pi_i$ such that $E$ outputs no witness, $\rho_i$ gives an alive prefix with probability at most $\varepsilon_i$.

**Special zero knowledge.** The verifier reads $t$ symbols of $\Pi_1$. A public test of the challenges and the kept messages may mark an attempt as *degenerate*, and such an attempt counts as $\bot$. An efficient $`\mathrm{Sim}_0(x,\mathsf{Tab})`$ outputs either $\bot$ or the challenges, the symbols read and the later messages. Its output is distributed exactly as an honest attempt on any true $(x,\mathsf{Tab},w)$, with challenges uniform among those that pass the predicates.

**Knowledge game.** The *main run* consists of the adversary, all honest parties and the validator, with $G$ sampled lazily. It makes at most $Q$ queries and takes time at most $T$, including the extraction from block proofs in Theorem 4. The extractor may rerun it from any of its states with fresh randomness. The extractor fails if the validator accepts a block proof with an active statement $x$ (Section D) and a table $\mathsf{Tab}$, and the extractor has no $w$ with $R(x,\mathsf{Tab},w)$.

Honest parties are rerun too, and they prove with real witnesses, so no upload in this game is simulated. Theorems 4 and 5 therefore do not by themselves give extraction from an adversary that has seen simulated uploads. A reduction that uses the extractor must also be able to rerun any challenger that answers queries in the main run. In particular, the game does not give non-malleability against a user who cannot be reset, and whether the construction has that property is an open question.

**Hiding game.** The adversary chooses a true $(x,\mathsf{Tab},w)$ and the wallet's cached table, and sees the upload or a refusal. The simulator gets $x$, $\mathsf{Tab}$ and the cache, and may program $G$. Here $Q$ counts all queries, and the wallet refuses after $S$ attempts.

## B. The wallet's message

The wallet runs a linear-decision proof under Fiat–Shamir. Round $i$ may ask for $g_i$ bits of *grinding*, a proof of work that divides the round's error per query by $2^{g_i}$.

1. Read the cached table once into private memory, and use this copy in every later pass. Refuse unless $h(\text{cache})=\mathsf{dg}$ and $R$ holds. Draw a fresh seed and, independently, a fresh 128-bit salt. All other randomness of the attempt is expanded from the seed.
2. Let leaf $j$ be $`h(\langle\sigma_j,\text{symbol}_j\Vert\text{tag}\Vert j\rangle)`$, with a 16-byte salt $\sigma_j$ that is used nowhere else, and let $d_1$ be the root of an $h$-tree of fixed shape over the leaves. For $i\ge 2$, let $d_i$ be $\Pi_i$ itself if it is kept, and otherwise the full-width root of an $h$-tree of fixed shape over $\Pi_i$.
3. The query of round $i$ is $q_i=(\text{code id},\text{parameters},x,(d_1,\nu_1),\ldots,(d_i,\nu_i))$, where the *code id* names the protocol, the $\nu_i$ are nonces, and $\nu_1$ contains the salt of step 1. The answer $G(q_i)$ must be $g_i$ zero bits followed by $\rho_i$. Try the values of a counter in $\nu_i$, in order, until it is and the round's predicate holds. If the attempt is degenerate, discard it and draw a new seed and salt, or refuse if it was attempt number $S$.
4. Upload the *stub* $`(d_i,\nu_i)_i`$ and the *body*, which holds the long messages and the opened symbols with their salts and paths, padded to one length.

Queries to $G$ for wallets, block proofs and tables carry distinct tags. A proof's *record* is $(x,\text{stub},\text{challenges})$.

The rest of the verifier is $\mathrm{Check}(\text{record},\mathsf{Tab},\text{body})$, which verifies the roots, the paths and $Az=b$, and calls only $h$. An upload may omit values that these checks determine, and the block prover restores them outside the circuit. An *opened proof* is a record whose challenges come from $G$ after the required zero bits and pass the predicates, together with a table of digest $\mathsf{dg}$ and a body that passes $\mathrm{Check}$.

## C. Extraction by one fork

Suppose for now that the adversary hands over opened proofs. Section D will obtain them from the block proof.

Only the first message is partly hidden, so the extractor needs to fork at only one round. It reruns from the first challenge and saves the symbols that each successful run opens. A run that opens nothing new is an accepting transcript for the symbols already saved, with the others erased. By round-by-round knowledge, such runs are rare unless $E$ can decode a witness. And new symbols soon run out.

Let the main run define, for each string $q_1$, either $\bot$ or an opened proof $\mathrm{Proof}(q_1)$ whose first query is $q_1$. Let $n\le Q$ bound the number that are not $\bot$, in every run. The main run is *ordered* if, for all its randomness, each $q_i$ is asked after $`q_1,\ldots,q_{i-1}`$. Reruns are then ordered too.

A *fork point* $s$ of round $i$ is a state of the main run at a new query $q_i$, after its $g_i$ bits have come out zero and before $\rho_i$ is drawn. A continuation of $s$ is *useful* if $\mathrm{Proof}(q_1)$ has $q_i$ as its $i$-th query, and $P(s)$ is the probability of that. The point $s$ is *used* if the main run itself is useful for it. A *sample* of $s$ is a useful continuation, found by repeated trials.

We treat $\mathsf{Tab}$ as symbol 0 of $\Pi_1$, which is always read. If it is erased, every prefix is doomed and $E$ outputs nothing. So round-by-round knowledge still holds, with $M+1$ symbols. The time $t_E$ includes checking $R$.

**The extractor.** At each used fork point $s$ of round 1, start from a string $\Pi$ that is all erased, and repeat these steps up to $J$ times.

1. Draw a sample of $s$. If it opens a known position of $\Pi$ to another symbol, output the collision.
2. Run $E$ on $x$, $\Pi$ and the sample's $\rho_1$ and $\Pi_2$. Stop if it gives a witness.
3. Add the opened symbols to $\Pi$.

At the end, if the table in $\Pi$ differs from a table that the main run accepted for $x$, output that collision.

**Lemma 1 (one fork).** Let the wallets' proof have two-message round-by-round knowledge, put $\varepsilon=\max_i\varepsilon_i2^{-g_i}$, and let $h$ have work factor $W$. For an ordered main run and $J\ge 4(M+2)$, the probability that some opened proof gets no witness is at most

```math
4Q\varepsilon+ne^{-J/8}+(J+9)(Q+1)(T+t_E)/W.
```

The extractor's expected time is at most $T+JQ(T+t_E)$.

*Proof.* All samples of $s$ share $x$, $\mathsf{dg}$ and $d_1$, which lie in $q_1$. Two accepted openings of one position of a fixed-shape tree to different values contain a collision, at the highest node where the hashed inputs differ.

*Fixing the later messages.* A round error applies to a message that is fixed before its challenge, but at that moment the adversary has given only a digest. So, for the analysis, we let an independent run say what the digest stands for. Whenever a run visits a fork point $s'$ of a round $i\ge 2$ with $P(s')>0$, attach a sample of $s'$ to that visit. It is independent of everything else, samples for other visits included, and the extractor never sees it. Let $`F(s')=(\Pi'_2,\ldots,\Pi'_i)`$ be its messages.

A sample of $s$ passes fork points $s_2,\ldots,s_r$ at its own queries, all after $s$ because the run is ordered. Call it *split* if some $F(s_i)$ differs from its own $(\Pi_2,\ldots,\Pi_i)$. Both match the digests in $q_i$, so a split gives a collision. Let $y(s)$ be the probability that a continuation of $s$ is useful and split.

*Runs that show nothing new.* Let $N_i$ count the fork points of round $i$ that extend $q_1$ in a continuation, and put $`z(s)=\varepsilon_1+\sum_{i\ge 2}\varepsilon_i\,\mathbb{E}[N_i\mid s]`$. Fix any string $\Pi$. Let $Z$ be the event that a continuation is useful, is not split, opens only known positions of $\Pi$ and to equal symbols, and gives no witness under $E$. We claim that $\Pr[Z]\le z(s)$.

On $Z$, the transcript with $\Pi$ as its first message agrees with all the symbols read. So it is accepted, and some round $i$ turns it from doomed to alive. For $i=1$ this has probability at most $\varepsilon_1$, since $\Pi$ is fixed before $\rho_1$. For $i\ge 2$, give each fork point $s'$ the candidate prefix $`(\Pi,\rho_1,\Pi'_2,\ldots,\rho_{i-1},\Pi'_i)`$. It depends on $F(s')$ and on $s'$, which fixes $`\rho_1,\ldots,\rho_{i-1}`$ in an ordered run, and it is independent of $\rho_i$. If it is doomed and $E$ fails on it, it turns alive with probability at most $\varepsilon_i$. On $Z$ the candidate at $s_i$ is the real prefix. Summing over the visited $s'$ proves the claim.

*Strong points.* Call $s$ *strong* if $z(s)\le P(s)/4$ and $y(s)\le P(s)/8$. Whatever $\Pi$ and the earlier samples are, a sample of a strong point avoids both $Z$ and splitting with probability above $1/2$. It then yields a witness, a collision or a new symbol. After $M+2\le J/4$ such steps the loop has stopped. By comparison with fair coin tosses and Hoeffding's bound, fewer than $J/4$ occur with probability at most $e^{-J/8}$. The total probability of stopping on a collision is at most $t_1/W$, where $t_1$ is the extractor's expected time.

*Weak points.* The other points are seldom used. Let $v(s)$ be the probability of visiting $s$, so that $s$ is used with probability $v(s)P(s)$. Some point with $z>P/4$ is used with probability at most $4\sum_sv(s)z(s)$. This is four times the expected sum of $\varepsilon_i$ over all visited fork points. A query of round $i$ becomes a fork point with probability $2^{-g_i}$, so it is at most $4Q\varepsilon$.

For the points with $y>P/8$, let an algorithm $\mathcal{B}$ carry out the main run, draw one sample for each used $s$, compute $F$ at that sample's points $s_2,\ldots,s_r$, and output any collision. If such a point is used, $\mathcal{B}$ succeeds with probability above $1/8$. So that event has probability at most $8t_2/W$, where $t_2$ is the expected time of $\mathcal{B}$.

*Time.* A sample of $s$ costs $T/P(s)$ in expectation, and it is needed with probability $v(s)P(s)$. Since $\sum v(s)\le Q$, we get $t_1\le T+JQ(T+t_E)$. In $\mathcal{B}$, a point $s'$ is one of the $s_i$ of the sample drawn for its ancestor with probability at most $v(s')P(s')$, because a used point followed by a sample is distributed as a useful main run. Hence $t_2\le T+QT$, and $t_1+8t_2\le(J+9)(Q+1)(T+t_E)$. ∎

**Queries in any order.** An adversary need not ask its queries in order. We can make any run ordered by asking the prefixes of each query first, which adds at most one query per round. The first term of the bound becomes $4Q\sum_i\varepsilon_i2^{-g_i}$, and the time becomes $T'\le T+rQ$, if a query costs one unit. The last term is $(t_1+8t_2)/W$, now with $t_1\le T'+JQ(T'+t_E)$ and $t_2\le T'(1+rQ)$.

## D. The block proof

The block proof shows knowledge of bodies that pass $\mathrm{Check}$ for $B$ public records. The prover commits to the inputs of the permutation calls, and a random combination turns all the linear equations into one. That equation involves the input words, their individual bits, and the outputs. The rest of the protocol reduces it to a linear claim on the input words alone, which the commitment can prove.

### Layout and commitment

List the inputs to $p$ in all $B$ checks as $`\mathrm{In}_j`$, for $`j\in\{0,1\}^{\ell}`$. Our $p$ is a Keccak permutation, so an input takes 13 words. Of their 1,664 bits, $p$ reads 1,600 *live* bits, and the other 64 are *dead*. The output $`\mathrm{Out}_j=p(\mathrm{In}_j)`$ is packed in the same way, with zero dead bits. A *constraint* is an equation over $K$,

```math
\langle L,\mathrm{In}\rangle+\langle L',\mathrm{Out}\rangle+\langle\gamma,\mathrm{bits}(\mathrm{In})\rangle=b,
```

where $L$ and $L'$ are weights on words and $\gamma$ holds weights on bits. The constraints say the following.

- The first block of each hash has zero capacity, and a later block continues the capacity of the previous output.
- Padding, tags and indices are right.
- Each digest equals its place in its parent's message, or in the stub.
- $Az=b$.

The message in a later block is $\mathrm{In}$ plus the previous $\mathrm{Out}$. Since $\gamma$ reaches only $\mathrm{In}$, strings that need weights on their bits are placed in first blocks. The wallets' challenges fix the shapes of the opened paths, and unused calls have zero weights. Each constraint $e$ gets its own monomial $\mu_e$, of degree at most 3 in independent challenges.

The layout is *correct* if, whenever the dead bits are zero and a wallet's constraints hold, the body read off $\mathrm{In}$ passes $\mathrm{Check}$. It is enough that the constraints imply every equality listed above, for then, by induction along the blocks, each $\mathrm{Out}$ is the sponge's state on the message read. We take a correct layout with distinct monomials as a hypothesis. [Tests of the prototype's layouts](../../code/recursion/light-wallet-batch-absorber/tests.out), for both widths of digest, flip a bit in each word of each call, and the weighted sum of the constraints then fails unless the call is unused.

For $\mathrm{In}$ we use a standard commitment, compiled with 256-bit digests from $G$. Its first message must fix at most one $\mathrm{In}$, which can be decoded efficiently. Its proof of one $K$-linear claim on words must have round errors at most $\varepsilon_c$ when the claim is false or nothing is fixed. An interleaved Reed–Solomon code at the unique-decoding radius does this, by the proximity gaps of [Diamond and Gruen](https://eprint.iacr.org/2024/1351). All of the block proof's challenges come from a chain of $G$-queries over all earlier messages.

### Four ways to reduce a claim

A *claim* is a public value $v$ for a quantity that is fixed by $\mathrm{In}$ and the earlier challenges. Each of these steps exchanges one claim for another. Vectors are padded with zeros to a power of two.

**Lemma 2 (steps).** Each step below is complete, and turns a false claim into a true one with probability at most $c/|K|$ per challenge.

(a) *Sumcheck, $c=2$.* The claim is $\sum_af(a)u(a)=v$, over a Boolean cube, with $f$ public. In each round, send a polynomial $\varphi$ of degree 2 with $\varphi(0)+\varphi(1)=v$, and replace $v$ by the value of $\varphi$ at the challenge. Finally send $v'$ with $\tilde{f}(\tau)v'=v$, where $\tau$ lists the challenges and a tilde marks a multilinear extension. The new claim is $\tilde{u}(\tau)=v'$.

(b) *Copy round, $c=2$.* The claim is $\sum_j\mathrm{eq}(\tau,j)\Phi(b_j)=v$, with one quadratic $\Phi$ applied to many copies $b_j$. Send $\varphi$ of degree 2 with $(1+\tau_1)\varphi(0)+\tau_1\varphi(1)=v$. For the challenge $\xi$, and with $\tau'=(\tau_2,\ldots)$, the new claim has half as many copies:

```math
\sum_{j'}\mathrm{eq}(\tau',j')\Phi((1+\xi)b_{0j'}+\xi b_{1j'})=\varphi(\xi).
```

(c) *Halving, $c=2$.* The claim is $\langle A,B\rangle=v$. Cut both vectors into halves, and send $`c_0=\langle A_{\mathrm{lo}},B_{\mathrm{hi}}\rangle`$ and $`c_2=\langle A_{\mathrm{hi}},B_{\mathrm{lo}}\rangle`$. The new claim is

```math
\langle A_{\mathrm{lo}}+\xi A_{\mathrm{hi}},\xi B_{\mathrm{lo}}+B_{\mathrm{hi}}\rangle=c_0+\xi v+\xi^2c_2.
```

At length one, send values $a$ and $b$ with $ab=v$. The new claim is then $A+\xi B=a+\xi b$, and $c=1$.

(d) *Conversion, $c=2(\lambda-1)$, for $\lambda=64$ or 128.* The claim is $`\sum_l\sum_{z<\lambda}U(l,z)s(l,z)=v`$. Put $S_l=\sum_zs(l,z)Z^z$ and $`\bar{U}_l=\sum_zU(l,z)Z^{\lambda-1-z}`$. Send $`\varphi=\sum_lS_l\bar{U}_l`$, of degree at most $2(\lambda-1)$, with its coefficient of $Z^{\lambda-1}$ set to $v$. For the challenge $\zeta$, the new claim is $`\sum_{l,z}\bar{U}_l(\zeta)\zeta^zs(l,z)=\varphi(\zeta)`$.

*Proof.* In (a), (b) and (d), the true polynomial meets the stated condition with the true value. In (d), for instance, its coefficient of $Z^{\lambda-1}$ is $\sum U(l,z)s(l,z)$. So if $v$ is false, the sent and true polynomials differ. The verifier enforces the degree, so they agree on at most $c$ points. The last check of (a) makes $v'$ false if $v$ is.

In (c), let the sent values be wrong by $\delta_0$ and $\delta_2$, and the claim by $\mathrm{err}$. Expanding the product shows that the new claim is wrong by $`\delta_0+\xi\,\mathrm{err}+\xi^2\delta_2`$. At length one, if $ab\ne AB$ then $(a+A)+\xi(b+B)$ is a nonzero polynomial. ∎

Step (d) is there only to speed up the prover. It replaces arbitrary weights by powers of $\zeta$ along each string of $\lambda$ bits, which suits carry-less multiplication.

### The protocol

**Step 0: bind everything.** The first query to $G$ holds a tag, the block proof's code id and parameters (of the commitment and the grinding), the commitment, $B$, $\ell$, the layout's id, $\mathsf{dg}$, the 256-bit table tag $\mathsf{tg}=G(\text{tag}',\mathsf{Tab})$, and every full record with a flag that says whether it is *active*. An inactive record keeps its constraints, but it claims nothing, and validators do not derive its challenges. The answer to the query gives the challenges for the monomials.

**Step 1: combine.** Sum the constraints with the weights $\mu_e$. From now on $L$, $L'$ and $\gamma$ are the summed weights. Send the values $`v_{\mathrm{in}}`$, $`v_{\mathrm{out}}`$ and $`v_{\mathrm{bit}}`$ of the three inner products. The verifier checks their sum.

**Step 2: make the weights regular.** Apply (a) to the bit part, over the indices of the call, the word and the bit, with zero words filling each call to 16. It ends in the claim

```math
\sum_u\psi_u\,s''_u=v'',\qquad s''_u=\sum_{j,w}\omega(j,w)\,\mathrm{bit}_u(\mathrm{In}_{j,w}),
```

where $\psi$ and $\omega$ are $\mathrm{eq}$ weights. Then apply (a) to the output part, over the call and the word. With words expanded into bits, it ends in $`\sum_j\mathrm{eq}(\tau,j)\langle U,\mathrm{bits}(\mathrm{Out}_j)\rangle=v`$, where all calls share the weights $U$.

**Step 3: go backward through the permutation.** A round of $p$ is $a\mapsto\chi(\Lambda a)+\text{const}$, with $\Lambda$ linear over $`\mathbb{F}_2`$ and $\chi$ quadratic. Take the rounds from last to first. In call $j$, let $b_j$ be the input to the round's $\chi$ and $a_j$ the round's output.

- Apply (d) to $s=\sum_j\mathrm{eq}(\tau,j)a_j$.
- Apply (b) $\ell$ times to $\Phi(b)=\langle U,\chi(b)+\text{const}\rangle$. This leaves $\Phi(\bar{b})=v$ for the one state $\bar{b}=\sum_j\mathrm{eq}(\xi,j)b_j$.
- Write $\Phi(\bar{b})=\langle A,B\rangle$, with entries affine in $\bar{b}$, and apply (c). This leaves a linear claim $\langle U',\bar{b}\rangle=v$.
- Set $U=\Lambda^{\top}U'$ and $\tau=\xi$. The claim has its old form, one round earlier.

**Step 4: return from bits to words.** Two of the three claims are now about bits of $\mathrm{In}$, while the commitment speaks of words. We bridge the gap in the manner of the ring switching of [Diamond and Posen](https://eprint.iacr.org/2024/504). Send $s''$, and send $`s_{w,u}=\sum_j\mathrm{eq}(\tau,j)\,\mathrm{bit}_u(\mathrm{In}_{j,w})`$ for the live bits. The verifier checks $\langle U,s\rangle=v$ and $\langle\psi,s''\rangle=v''$, and sets the 64 dead entries of $s$ to zero. Draw $`\upsilon_0,\ldots,\upsilon_{13}`$, and put

```math
\sigma_u=\sum_w\upsilon_ws_{w,u}+\upsilon_{13}s''_u,\qquad\Omega(j,w)=\upsilon_w\mathrm{eq}(\tau,j)+\upsilon_{13}\omega(j,w).
```

Draw $\phi\in K$ and $\theta\in K^7$, and put $`\phi_e=\phi\,\mathrm{eq}(\theta,e)`$. Finally, use the commitment to prove

```math
\sum_{j,w}\Big(L(j,w)+\sum_{e<128}\phi_e\,\mathrm{bit}_e(\Omega(j,w))\Big)\mathrm{In}_{j,w}=v_{\mathrm{in}}+\sum_e\phi_e\sum_u\beta_u\,\mathrm{bit}_e(\sigma_u).
```

**The validator** takes $\mathsf{Tab}$ from its own state, checks $h(\mathsf{Tab})=\mathsf{dg}$ in every $x$, and computes $\mathsf{tg}$ itself, once for each table. For each active record it takes the challenges from $G$, and tests the zero bits and the predicates. Then it evaluates the weights and checks the block proof, the zero bits of its grinding included. The code ids, the parameters and the layout for each $B$ and $\ell$ are the validator's own, and it never takes them from a proof.

The weights can depend on the whole table, yet one pass over it can serve a batch. Suppose that $\gamma$ for wallet $i$ is $c_i^{\top}\mathsf{Tab}$, and that step 2 binds the table's column index to $\tau$. The validator then needs $`\langle c_i,\mathsf{Tab}\,\mathrm{eq}(\tau,\cdot)\rangle`$, and the second vector is the same for every wallet.

### Knowledge

**Lemma 3 (round errors of the block proof).** Take the constraints for the table that $G$'s log shows, before step 0, as the preimage of $\mathsf{tg}$. If a constraint is false or a dead bit is nonzero, the block proof's round errors are $3/|K|$ at step 0, those of Lemma 2, $1/|K|$ at $\upsilon$, $8/|K|$ at $(\phi,\theta)$, and $\varepsilon_c$.

*Proof.* Step 0 fixes $\mathrm{In}$, $\mathrm{Out}$ and, given that table, all the constraints before any challenge, since the records hold the wallets' challenges.

Suppose that a constraint is false. The weighted sum of the constraints' errors is a nonzero polynomial of degree at most 3, and a false sum has a false part. Call a prefix doomed if some current claim is false. Lemma 2 carries this to step 4. There, either $`v_{\mathrm{in}}`$ is false, or the checks force an entry of $s$ or $s''$ to differ from its true value.

Suppose instead that some call has a nonzero dead bit $(w,u)$. The true $`s_{w,u}`$ is a nonzero multilinear polynomial in the challenges of the last $\ell$ copy rounds. Call a prefix doomed if this polynomial is still nonzero after the challenges drawn so far. Some coefficient in the remaining variables is a nonzero affine function of the next challenge, so the error is $1/|K|$ per challenge. In the end the true entry differs from the verifier's zero.

If an entry with index $u$ is false, the error of $\sigma_u$ is a nonzero linear form in $\upsilon$. The true value is $`\sigma_u^{*}=\sum_{j,w}\Omega(j,w)\,\mathrm{bit}_u(\mathrm{In}_{j,w})`$. So $`\mathrm{bit}_e(\sigma_u^{*})=\sum_{j,w}\mathrm{bit}_e(\Omega(j,w))\,\mathrm{bit}_u(\mathrm{In}_{j,w})`$, and summing over $u$ reassembles the words:

```math
\sum_u\beta_u\mathrm{bit}_e(\sigma_u^{*})=\sum_{j,w}\mathrm{bit}_e(\Omega(j,w))\mathrm{In}_{j,w}.
```

The final claim is therefore wrong by $`e_{\mathrm{in}}+\phi\sum_e\mathrm{eq}(\theta,e)\delta_e`$, where $`e_{\mathrm{in}}`$ is the error of $`v_{\mathrm{in}}`$ and $`\delta_e=\sum_u\beta_u\mathrm{bit}_e(\sigma_u+\sigma_u^{*})`$. Since $\delta=0$ only if $`\sigma=\sigma^{*}`$, this is a nonzero polynomial of degree at most 8. ∎

The block proof's relation never calls $G$, so the usual theory applies to it, and $\mathrm{In}$ can be read from $G$'s log. Let $\kappa$ bound the probability that a block proof is accepted while that $\mathrm{In}$ is missing, fails a constraint for the validator's table or has a nonzero dead bit.

**Theorem 4 (knowledge).** Let the wallets use a linear-decision proof with two-message round-by-round knowledge, let $h$ have work factor $W$, and let the layout be correct, with distinct monomials. Then the extractor fails in the knowledge game with probability at most $\kappa$ plus the bound of Lemma 1, for any $J\ge 4(M+2)$, taken in its form for any order unless the main run is ordered. Moreover, if $\varepsilon_S$ is the largest error of Lemma 3 after grinding,

```math
\kappa\le Q\varepsilon_S+O(Q^2/2^{256}).
```

*Proof.* Let the main run end by reading $\mathrm{In}$ from the log for each accepted block proof. Let $\mathrm{Proof}(q_1)$ be the first active record of an accepted block proof that begins with $q_1$ and whose extracted body passes $\mathrm{Check}$, together with that body and the validator's table. Outside an event of probability $\kappa$, every active record has an opened proof for its $x$, and Lemma 1 applies. In a continuation, a failure to read $\mathrm{In}$ only makes the run not useful, so $\kappa$ is paid once.

To bound $\kappa$, we first deal with the table tag. A new table query returns a value that an earlier table query returned, or that an earlier query of step 0 held, with probability at most $2Q/2^{256}$. These events have total probability at most $2Q^2/2^{256}$. Outside them, the validator's table for an accepted block proof is the only logged preimage of $\mathsf{tg}$ and was asked before step 0, since a tag with no logged preimage at step 0 never gets one. So Lemma 3 applies to the constraints for that table. The rest is the standard bound for the compiler of [Ben-Sasson, Chiesa and Spooner](https://eprint.iacr.org/2016/116), in the round-by-round form of [Chiesa, Manohar and Spooner](https://eprint.iacr.org/2019/834). ∎

Three details of our protocol are easy to leave out, and each omission lets a prover cheat.

- **Step 0 comes before the weights.** A prover that knows the weights before it commits can cancel any error. Flipping an input bit of a call moves the weighted sum by a known element of $K$, so some subset of 128 such flips in different calls matches the error. [On the prototype](../../code/recursion/light-wallet-batch-absorber/tests.out), this passes a false statement in 10 of 10 trials if the weights are kept, and in none with step 0. The same holds for a field of a record that is not hashed first, since the field enters $b$ linearly. So the challenges cannot come from the commitment alone.
- **Dead bits are forced to zero.** Word weights see them, but $p$ does not, so no digest binds them. If they were free, a value split across two half-used words could be changed after all the wallet's challenges.
- **Validators hold the table themselves.** A table taken from the block proof would let any claim of membership pass.

The tag $\mathsf{tg}$ is there for the proof. The digest $\mathsf{dg}$ fixes the table only up to collisions of $h$, while our bound on $\kappa$ needs the constraints to be fixed outright at step 0.

### Hiding

A block proof is computed from the uploads, so it reveals no more than they do.

**Theorem 5 (hiding).** Let the wallets' proof have special zero knowledge. Then the adversary's advantage in the hiding game is at most

```math
S\big(Q2^{-128}+(M-t)\delta_h+\varepsilon_{\mathrm{prg}}\big),
```

plus the probability that it supplies a second table with the digest $\mathsf{dg}$.

*Proof.* Barring such a collision, either the wallet refuses in step 1, which the simulator can tell from the cache and $x$, or the cache is $\mathsf{Tab}$. Treat the attempts one by one. Every query of an attempt contains its fresh salt, which is hidden until the upload is sent, and forever if the attempt is discarded. Except with probability $Q2^{-128}$, no other party asks such a query while the salt is hidden. So we may draw all the answers first, those for failed values of the counters included, and program them when the upload is sent. Since each predicate reads a single challenge, retrying nonces round by round leaves the sequence of challenges uniform among those that pass.

Replace the generator's output by uniform bits, at a cost of $`\varepsilon_{\mathrm{prg}}`$. The set to be read is now fixed before the leaves' salts, so we can replace the $M-t$ unread leaves one by one with uniform digests, at $\delta_h$ each. What remains is a function of the challenges, the symbols read, the later messages and fresh randomness. Take these from $`\mathrm{Sim}_0`$, which also decides with the right probability whether the attempt is degenerate, and so whether the wallet restarts or refuses. ∎

The game has one upload. If the adversary asks for $N$ of them, each chosen after the earlier ones, the displayed term is multiplied by $N$ and the collision term is paid once, with $Q$ counting the queries and programmed points of all the uploads. To see this, repeat the proof for each upload in turn. The adversary supplies every witness, so the reductions to $h$ and to the generator can make the other uploads themselves.

The wallet's check of its cache is essential here. With a poisoned table, whether the proved statement is true can depend on the hidden position that the wallet reads. The same danger returns if the wallet checks one copy and then proves from a second read of an untrusted cache.

The game also takes the statement to be true. If an attacker may choose $\mathsf{dg}$ or other inputs, the statement can be false, and a refusal shows it one bit. So the wallet must authenticate these from consensus. We also assume that all wallets use one shape of proof. Timing and faults are outside the game.

## E. The wallet proof: hashed columns

The wallet's proof has two layers. An inner protocol reduces the relation to one linear claim about a committed vector. A commitment by hashed columns, in the style of [Ligero](https://eprint.iacr.org/2022/1608) by Ames, Hazay, Ishai and Venkitasubramaniam, then proves that claim.

**The inner protocol** works on committed *cells* in $K$, which hold the witness and uniform pads. We use the one in Theorem 6 of [the page on inversion gates](../short-proofs/inversion-gates.md), at the parameters of its Section G. Any protocol with these properties will do.

- It starts by sending a value $m$ for a committed mask $`\pi_{*}`$, and ends in one claim $\langle\text{weights},\text{cells}\rangle=v$.
- If the cells hold no witness, that claim is false except for round errors $c/|K|$ with $`c\in\{5,63,2,1\}`$, whatever the value of $`m+\pi_{*}`$. The round with $c=63$ has 4 bits of grinding.
- The weights depend only on $x$, $\mathsf{Tab}$, the challenges and one message $A'\in K^8$, which must therefore be kept. The value $v$ is linear in the bits of the other messages, with coefficients that depend on the same things.
- For a valid witness, and provided that one challenge $\eta_0$ is nonzero, the pads map bijectively to the messages after $m$. These messages do not depend on $`\pi_{*}`$.

**The commitment.** Take $M$ distinct points $\alpha_i$ in the subfield $\mathrm{GF}(2^{16})$, and a basis of polynomials in which $X_j$ has degree $j$. Put $D=k+t$. A *row* is a polynomial over $K$ of degree below $D$,

```math
\varrho(X)+\sum_{j<k}\text{cell}_jX_{t+j}.
```

Its *top* is its $k$ cells. Its low part $\varrho$ is uniform of degree below $t$, which makes its values at any $t$ points uniform.

There are $n_0$ *main rows*: a uniform mask row $M_0$, the rows that hold the inner protocol's cells, and a uniform mask row $M_1$. They sit in $2^{\varphi}$ slots, with $M_0$ first, $M_1$ last, and zero rows filling the gap before $M_1$. There are also $\mu$ uniform *test rows*. Symbol $i$ of $\Pi_1$ is the column $c_i$ of the rows' values at $\alpha_i$. The proof goes on as follows.

1. The challenge $\rho_1$ is a uniform matrix $\mathsf{R}\in K^{\mu\times n_0}$. The message $\Pi_2$ holds $U=[I\mid\mathsf{R}]\cdot\text{rows}$, which is $\mu$ random combinations of the main rows, each masked by a test row. It also holds $`m=\pi_{*}=M_0[0]+M_1[1]`$.
2. Run the inner protocol. Then halve its last claim over the slots $\varphi$ times, by Lemma 2(c), with the weights as $B$. This takes $2\varphi$ *row messages* and leaves $\langle\mathrm{top}(\omega\cdot\text{rows}),\mathbf{B}\rangle=v$, where $\omega$ and $\mathbf{B}$ are public. Send the *folded row* $y=\omega\cdot\text{rows}$. The rows of $U$ and $y$ are given by $D$ coefficients each.
3. The last challenge is a uniform set of $t$ columns, subject to a predicate on its shape. (Ours caps the number of digests in the Merkle paths.) The verifier checks $\langle\mathrm{top}(y),\mathbf{B}\rangle=v$, and on each of these columns it checks $U(\alpha_i)=[I\mid\mathsf{R}]c_i$ and $y(\alpha_i)=\omega c_i$.

Every check is linear in the bits read, with public coefficients, so this is a linear-decision proof.

An attempt is degenerate when its masks might not cover everything. That is, $\eta_0=0$, or $m$ has coefficient zero in the check on $\mathrm{top}(y)$, or the public linear map from the tops of $M_0$ and $M_1$ to the row messages and $\mathrm{top}(y)$ is not onto $K^{2\varphi+k}$.

The purpose of $U$ is to catch columns that do not come from rows of low degree. Call the columns *on-code* on a set if they agree there with rows of degree below $D$, and *off-code* otherwise. Any $D$ columns are on-code, so the smallest off-code sets have $D+1$ points, and a union bound over these already shows that the test works. We gain a little by noticing that a larger off-code set contains many small ones. For instance, with $D=2$, among four points that are not on one line, at least three of the four triples are not on a line.

**Lemma 6 (counting off-code sets).** If the columns are off-code on a set $\mathcal{T}$ of size $\nu>D$, they are off-code on at least $\binom{\nu-1}{D}$ of its subsets of size $D+1$.

*Proof.* Suppose first that some $`\mathcal{T}\setminus\{a\}`$ is on-code, as it must be when $\nu=D+1$. Any $D$ of its points fix the rows, and these rows miss $c_a$. So all $\binom{\nu-1}{D}$ subsets through $a$ are off-code. Otherwise, by induction, each of the $\nu$ sets $`\mathcal{T}\setminus\{a\}`$ has at least $\binom{\nu-2}{D}$ off-code subsets, and each subset lies in $\nu-D-1$ of them. The number of off-code subsets is then at least

```math
\frac{\nu}{\nu-D-1}\binom{\nu-2}{D}\ge\frac{\nu-1}{\nu-D-1}\binom{\nu-2}{D}=\binom{\nu-1}{D},
```

as required. ∎

**Lemma 7 (the wallet proof).** For any threshold $a_0\ge D-1$, the wallet proof has two-message round-by-round knowledge. Its round errors are those of the inner protocol, $2/|K|$ for each halving over the slots, and in the first and last rounds

```math
\varepsilon_1=\binom{M}{D+1}|K|^{-\mu}\Big/\binom{\max(a_0,D)}{D},\qquad\varepsilon_r=\binom{a_0}{t}\Big/\binom{M}{t}.
```

It also has special zero knowledge.

*Proof.* After $\mathsf{R}$, call the prefix alive if some set of more than $a_0$ unerased columns is off-code while its fold $[I\mid\mathsf{R}]c_i$ is on-code. An off-code set of size $D+1$ has a nonzero syndrome $(e,d)$, with $e$ from the test rows and $d$ from the main rows. Its fold is on-code only if $e+\mathsf{R}d=0$. That is impossible for $d=0$, and otherwise has probability $|K|^{-\mu}$. A set that makes the prefix alive has more than $\max(a_0,D)$ points, so by Lemma 6 at least $\binom{\max(a_0,D)}{D}$ of these events occur at once. Markov's inequality on their number gives $\varepsilon_1$. A prefix that is alive stays so until the last challenge, after which alive means accepted.

Now suppose that the prefix is doomed after $\mathsf{R}$. Let $\mathcal{A}$ be the set of unerased $i$ with $U(\alpha_i)=[I\mid\mathsf{R}]c_i$. If $|\mathcal{A}|\le a_0$, then $E$ outputs nothing, and prefixes stay doomed until the last challenge, which must fall inside $\mathcal{A}$. Otherwise the columns on $\mathcal{A}$ are on-code, with rows $`W^{*}`$ that are unique because $|\mathcal{A}|\ge D$. The decoder $E$ interpolates them and outputs their cells.

Since $`W^{*}`$ is fixed before the inner challenges, we can use the inner protocol's doomed states, and then Lemma 2(c). If the last claim is false for $`W^{*}`$ and $y$ satisfies it, then $`y\ne\omega W^{*}`$. The opened columns must then lie among the at most $D-1\le a_0$ points where the two agree. The predicate on the shape only removes challenges.

For zero knowledge, fix the challenges, with $\eta_0\ne 0$. The low parts $\varrho$ map bijectively to the $t$ opened columns, whatever the tops are. The tops of the test rows make $\mathrm{top}(U)$ uniform. The pads make the inner messages uniform, $A'$ among them, so the test for degeneracy has the same distribution for every witness. If the attempt passes it, the tops of the masks make the row messages and $\mathrm{top}(y)$ uniform, given all of the above. Completeness then fixes $m$, and their tops and $t$ values fix $U$ and $y$. So $`\mathrm{Sim}_0`$ draws these uniform values and solves for the rest. ∎

At $a_0=D-1$, the first and last errors are the ones that [Feneuil and Rivain](https://eprint.iacr.org/2025/1085) obtain in SmallWood. The threshold lets us trade one against the other. At our parameters, raising it by three gains almost 13 bits in the first round and loses 2.6 in the last.

We have no bound on how often an attempt is degenerate. The prototype tests for full rank, 74 at our parameters, by a chain of minors, and none of its proofs had to restart, among them the 512 and 799 of our largest batches. The number of rows matters, though. With $n_0=2^a+1$ rows in $2^{a+1}$ slots, for $a\ge 1$, every attempt is degenerate: the first halving pairs $M_0$ with an empty slot, whose weights are zero, so neither mask enters the first row message.

## F. A lower bound for private openings

Could a cleverer code open as few columns and err less? For a given number of columns and a given width of the folded row, privacy sets a limit. The $t$ opened values must say nothing about the row's $k$ data symbols. So $k-1$ further values cannot determine the data, and a cheating prover can change the data while leaving $t+k-1$ values as they were. It wins if the opened set falls among those, provided that its change moves the claimed value.

**The model.** We consider commitments with one root, whose last test checks one folded row, linearly, against opened leaves. Some leaves may be expanded from seeds. The folded row is a vector in $E_0=K^k\oplus K^m\oplus K^{m'}$, whose parts are the data, the seeded values and other masks. A *leaf* is a linear functional on $E_0$. There are $N=m+n_h$ of them: the $m$ *seeded* coordinates, and $n_h$ *hashed* leaves. Let $`W_0^{*}`$ be the space of functionals of the data alone. The prover answers one claim $\omega_0(\text{row})=v$ with $`\omega_0\in W_0^{*}`$, and the last challenge opens a set $\mathcal{T}$ of leaves. We assume four things.

- (h1) $\omega_0$ lies in any fixed proper subspace of $`W_0^{*}`$ with probability at most $\eta$.
- (h2) $\mathcal{T}$ is independent of $\omega_0$, the prover's randomness and its messages, taken jointly.
- (h3) The last test accepts whenever the messages sent after $\omega_0$ are honest for some row $f'\in E_0$ with $\omega_0(f')=v$, and the opened leaves agree with $f'$.
- (h4) Openings are perfectly private: $`\mathrm{span}(\mathcal{T})\cap W_0^{*}=0`$ always.

The *error* is the best probability, without grinding, of passing a false $v$ about a committed row. Schemes with many roots, last checks of higher degree or statistical privacy are outside the model.

**Theorem 8 (lower bound).** Assume (h1) to (h4).

(a) If $|\mathcal{T}|=t$, the error is at least

```math
(1-\eta)\binom{\min(N,t+k-1)}{t}\Big/\binom{N}{t}.
```

(b) If $\mathcal{T}$ has $t_s$ seeded and $t_h$ hashed leaves, put $u=\min(m-t_s,t_h)$ and $a_x=\min(n_h,k-1+x+t_h-u)$. The error is at least

```math
(1-\eta)\max_{0\le x\le u}\frac{\binom{u}{x}\binom{a_x}{t_h}}{\binom{m}{x}\binom{n_h}{t_h}}.
```

*Proof.* Let $\mathcal{T}'\supseteq\mathcal{T}$ be a function of $\mathcal{T}$ that still obeys (h4). The prover independently draws a set $\mathcal{S}$ of leaves, in such a way that $\mathcal{T}'\subseteq\mathcal{S}$ implies $|\mathcal{S}\setminus\mathcal{T}'|\le k-1$. If $\mathcal{S}$ contains some possible $\mathcal{T}'$, then $`\mathrm{span}(\mathcal{S})\cap W_0^{*}`$ embeds in $\mathrm{span}(\mathcal{S})/\mathrm{span}(\mathcal{T}')$, and so is a proper subspace of $`W_0^{*}`$.

Condition on such an $\mathcal{S}$. The events $\omega_0\notin\mathrm{span}(\mathcal{S})$ and $\mathcal{T}'\subseteq\mathcal{S}$ are then independent by (h2), and the first has probability at least $1-\eta$. Averaging over $\mathcal{S}$, both occur with probability at least $(1-\eta)\Pr[\mathcal{T}'\subseteq\mathcal{S}]$. When both occur, some $\delta\in E_0$ vanishes on $\mathcal{S}$ and moves $\omega_0$ to the false value. The prover continues honestly for the row plus $\delta$, and passes by (h3). It remains to choose $\mathcal{T}'$ and $\mathcal{S}$.

For (a), take $\mathcal{T}'=\mathcal{T}$, and $\mathcal{S}$ uniform of size $\min(N,t+k-1)$.

For (b), work modulo the opened seeds. The opened hashed leaves are $\mathsf{A}w+\mathsf{B}s+\mathsf{C}r$, in terms of the data $w$, the hidden seeded values $s$ and the masks $r$. By (h4), the columns of $\mathsf{A}$ lie in the column space of $[\mathsf{B}\mid\mathsf{C}]$. A basis of that space uses at most $t_h$ columns, and hence at most $u$ columns of $\mathsf{B}$. Keep exactly $u$ seeded leaves hidden, these among them, and let $\mathcal{T}'$ open the others. Let $\mathcal{S}$ hold all the seeded leaves except a uniform set of $x$, and a uniform set of $a_x$ hashed leaves. Then $\Pr[\mathcal{T}'\subseteq\mathcal{S}]$ is the stated fraction, and $|\mathcal{S}\setminus\mathcal{T}'|=u-x+a_x-t_h\le k-1$. ∎

At $\eta=0$, part (a) says that an error of $2^{-128}$ needs at least 132, 165, 236 or 310 leaves for $k=1$, 8, 32 or 64, however many are opened. Here $k$ is the width of the folded row, and not the number of committed cells. Without its predicate on the shape, the last challenge of Section E meets this bound exactly at $a_0=D-1$, and comes within 2.6 bits of it at our threshold. But we have not bounded $\eta$ for the inner protocol's weights. If one position in the row always had zero weight, $\eta$ would be 1 and the bound would be vacuous.

**A seeded variant** comes close to part (b). Seeds are attractive because a column that is expanded from a seed can be opened by sending the seed. Let the rows have degree below $D'=m+k$, over $F=\mathrm{GF}(2^{16})$. Their values on $m$ points are expanded from seeds, and their top $k$ coefficients are data. The test has $\mu'$ rows over $F$, and a matrix $\mathsf{R}$ such that $\mathsf{R}d$ is uniform for each $d\ne 0$. The set $\mathcal{T}$ is uniform among those with $t_s$ seeded and $t_h$ hashed leaves, where $t_s+t_h=m-1$. Then (h4) holds, since polynomials of degree below $m$ take any values on $\mathcal{T}$.

**Lemma 9 (errors of the seeded variant).** With the columns as the oracle's symbols, the test errs with probability at most $\binom{N}{D'+1}|F|^{-\mu'}$, and the last challenge with probability at most

```math
\max_x\frac{\binom{t_h+1}{x}\binom{\min(n_h,k-1+x)}{t_h}}{\binom{m}{x}\binom{n_h}{t_h}}.
```

*Proof.* Follow Lemma 7 with $a_0=D'-1$. The set $\mathcal{T}$ must lie within at most $D'-1$ positions. If these miss $x$ seeded points, they hold at most $k-1+x$ hashed ones. The seeded openings avoid those $x$ points with probability $\binom{m-x}{t_s}/\binom{m}{t_s}=\binom{m-t_s}{x}/\binom{m}{x}$. ∎

Here are three choices with $m=k=64$, in bits, beside the lower bounds at $\eta=0$.

| $(n_h,t_s,t_h)$ | Last challenge, by Lemma 9 | Most that (b) allows | Most that (a) allows, for any 63 openings |
|-|-|-|-|
| $(320,11,52)$ | 119.5 | 121.7 | 120.9 |
| $(384,22,41)$ | 120.0 | 120.9 | 136.1 |
| $(448,25,38)$ | 121.9 | 122.5 | 149.1 |

Each is within 0.6 to 2.2 bits of the bound for its own mix of seeded and hashed openings. For other mixes, part (a) leaves much more room in the last two lines.

We have not proved that this variant hides, and our block proof cannot absorb it. If the verifier expands the seeds, its decision is not linear. If instead the block prover expands them outside $\mathrm{Check}$, no root binds the seeded columns, so they can be chosen after the last challenge to solve the linear checks. Section D applies only if every symbol read is itself hashed into a leaf. [The proof for Keccak payments](../short-proofs/keccak-payment-proof.md) uses seeds in that way.

## G. Parameters and measurements

The errors and bounds here, and those of Section F, are computed by [params.py](../../code/recursion/light-wallet-batch-absorber/params.py).

### The wallet proof

We take $(M,k,t,\mu)=(512,64,52,4)$, with $n_0=26$, $\varphi=5$ and $a_0=118$. There are $r=25$ rounds. The first has $\varepsilon_1=2^{-132.3}$. The last has $2^{-125.5}$, against $2^{-128.06}$ in Theorem 8(a), and 4 bits of grinding bring it to $2^{-129.5}$. The largest error is then the inner protocol's $`\varepsilon=5/2^{128}<2^{-125.6}`$, and the errors sum to about $2^{-122.4}$. That falls a little short of [our profile P1](../../conventions.md#security-bounds), which asks for $2^{-128}$ in every round.

These parameters hold about 1,500 cells, and the design suits small statements. With 512 columns, up to 64 of them expanded from seeds, and 256-bit digests, [we compute](../../code/recursion/light-wallet-batch-absorber/shapes.py) uploads of 43, 86 and 443 kB for 2,000, 6,300 and 45,000 cells. Our block proof cannot absorb such columns (Section F). With none, and with test rows over $K$ as in Section E, [the same formula](../../code/recursion/light-wallet-batch-absorber/shapes.out) gives 46, 96 and 503 kB, or 49, 99 and 507 kB with 512-bit digests in a binary tree. At 1,512 cells it gives 39 and 42 kB, where we measure 40.5 and 43.2.

### What the bounds give

In Theorem 4, put $T=Q$ and $J=2056$, neglect $t_E$, and find the work at which the bound reaches $1/2$. We take the generic work factor for $h$. The term $O(Q^2/2^{256})$ does not affect these figures as long as its constant is below 256.

| Digests | $W$ | Block proof's round error $\varepsilon_S$ | Bits, queries in any order | Bits, ordered queries |
|-|-|-|-|-|
| 512 bits | $2^{255}$ | $2^{-125}$, with grinding | 118 | 121 |
| 512 bits | $2^{255}$ | $2^{-112}$, without grinding | 111 | 111 |
| 256 bits | $2^{127}$ | $2^{-112}$ or $2^{-125}$ | 55.1 | 57.5 |

In the first row, the bound reaches $2^{-20}$ at $2^{100}$ work, or $2^{103}$ for ordered queries. With 256-bit digests it is weak even for modest work, since it is quadratic and $Q$ and $T$ include honest traffic. At $Q=T=2^{40}$ it is $2^{-31}$, or $2^{-36}$ for ordered queries.

Wide digests need a 512-bit capacity too, so longer outputs of TurboSHAKE128 would not help. We take TurboSHAKE256 for all leaves, tree nodes and digests, $\mathsf{dg}$ included. The block proof's own errors then matter, and the largest come from the 7 folding rounds of its commitment. Each is $2^{\ell-2}/|K|$, which grows with the batch, and $2^{-112}$ is for our largest batch, at $\ell=18$. Grinding $\ell-2$ bits at each of these rounds, and 7 or 8 bits at each $\zeta$, brings $\varepsilon_S$ to $2^{-125}$. The commitment opens 310 columns, for an error of $0.75^{310}=2^{-128.7}$.

These bits are for the proof system alone. A reduction that goes on to use the witnesses has spent about $JQT$ to get them, so every assumption in the relation is used at that work. For queries in any order and $T=Q$, the work is $(r+1)JQ^2=2^{15.7}Q^2$. A problem that expected time $\theta$ solves with probability $\theta/2^{s}$ then gives at most $(s-16.7)/2$ bits: 119 for a 256-bit preimage, and 55 for a 128-bit key. If the relation relies on collision resistance of a 256-bit hash, the overall bound stays near 55 to 57 bits. The inner Merkle digests of our benchmark have 168 bits, which gives at most 75 bits if only preimages of fixed targets matter, and 33 if collisions do.

For hiding, we set $\delta_h$ and $`\varepsilon_{\mathrm{prg}}`$ at the cost of guessing a 128-bit key. Theorem 5 then gives about $460\cdot 2^{-128}$ per attempt and unit of work, so its bound reaches 1 at $119-\log_2S$ bits for one upload, and at $119-\log_2(NS)$ for $N$. A year of [full blocks](../../conventions.md#working-values) has $N=2^{28.5}$, which leaves about $90-\log_2S$ bits for hiding all of them. Counter mode never repeats a block, so for the prototype's 2,684 blocks of AES, $`\varepsilon_{\mathrm{prg}}`$ also has a term of $2^{-106}$ per attempt, whatever the work. Profile P1 asks for 256-bit keys, twice the width of this key and of the leaves' salts.

All of these figures are classical. That matters most for hiding, since a body can be kept until quantum search is possible. Valued at the cost of such a search, $\delta_h$ and $`\varepsilon_{\mathrm{prg}}`$ are of order $Q^22^{-128}$, and the 460 such terms of one attempt reach 1 near $Q=2^{60}$, or near $2^{45}$ when summed over a year of uploads. That is an estimate, since Theorem 5 does not cover quantum queries. For knowledge, [extraction by filling a table](../quantum-proofs/table-filling-extraction.md) treats quantum provers with the same division of hashes, and fills a table for every round.

### Measurements

[The prototypes](../../code/recursion/light-wallet-batch-absorber/) prove the benchmark statement of [the page on inversion gates](../short-proofs/inversion-gates.md): 31 calls of a function built on Grøstl's permutation, and reads of a public table at hidden positions. The commitment hash $h$ is TurboSHAKE256 or TurboSHAKE128, the twelve-round Keccak sponges of [Bertoni et al.](https://eprint.iacr.org/2023/342), or SHAKE128. All wallets of a batch have different witnesses and share one table of 374 kB. [The sizes](../../code/recursion/light-wallet-batch-absorber/tests.out) are counted from the fields of the proofs, and [the times](../../code/recursion/light-wallet-batch-absorber/times.out) are medians on one core of a Xeon 8375C.

| | TurboSHAKE256 | TurboSHAKE128 | SHAKE128 |
|-|-|-|-|
| Digests | 512 bits | 256 bits | 256 bits |
| Arity of the wallet's tree | 2 | 4 | 4 |
| Wallet's time, warm | 306 µs | 267 µs | 363 µs |
| The part of it that checks the table | 88 µs | 74 µs | 124 µs |
| Upload | 43,204 bytes | 40,516 bytes | 40,516 bytes |
| Stub | 1,540 bytes | 1,412 bytes | 1,412 bytes |
| Calls to check an upload, padded to a fixed number | 505 | 325 | 325 |
| Wallets in a block proof of $2^{17}$ calls | 256 | 399 | 399 |
| Block prover, per wallet | 1.72 ms | 1.14 ms | 1.93 ms |
| Validator, per wallet | 175 µs | 132 µs | 136 µs |

The wallet's time includes copying the table and hashing it, as step 1 of Section B asks. Its first proof after setup takes 0.5–0.7 ms.

The block prover is timed from the uploads to the finished proof. With TurboSHAKE256 it spends about 145 µs on checking an upload and listing its calls, 65 µs on the weights, and the rest, about 3 µs per call, on the commitment and the sumchecks. Its time per wallet changes little between 64 and 512 wallets, and the largest batch needs 1.1 GB of memory.

The validator is timed from the records and the block proof. Its work stays linear in the size of the relation: about 45 µs per wallet to derive the challenges and the coefficients of the wallet's last claim, and 110 µs to build the weights of the calls and fold them. Hashing a new table takes another 0.15 ms, once. Sharing one pass over the table (Section D), which we timed on the wallet's verifier alone, saves 12 µs per wallet for 20 µs per batch.

Each wallet is given 512 places in the list of calls, or 328 with 256-bit digests, so a block proof holds up to $2^{\ell}/512$ or $\lfloor 2^{\ell}/328\rfloor$ wallets. Our figures are for full batches, and one wallet more doubles the list. With twelve rounds, the block proofs for $\ell=15$, 17 and 18 take 1.01, 1.23 and 1.50 MB. With the stub, that is 17.4, 6.3 and 4.5 kB per wallet, or 11.6, 4.5 and 3.3 kB with 256-bit digests.

### How the prototypes differ from the specification

The block proof has step 0, the grinding and the validator's checks of the table. Three of its steps are simpler variants, with errors of the same kind as in Lemma 3.

- In step 2 it uses Lemma 2(c) in place of (a). Each wallet has 128 words with weights on their bits, and bit $u$ of word $o$ has weight $`\beta_o\psi_u`$, for a vector $\psi$ of that wallet. So halving over the wallets leaves one $\psi$ and the 128 values $`s''_u`$, with $\omega$ equal to $`\beta_o`$ times the weight of the wallet. The output part is halved over all words and calls. A halving challenge $\xi\ne 1$ gives the weights $(1,\xi)$, which are a multiple of $(1+\tau,\tau)$ for $\tau=\xi/(1+\xi)$, and the value $\xi=1$ adds $1/|K|$ to the round's error.
- In step 3 it uses neither (c) nor (d). After the copy rounds it sends the folded state, 1,600 elements of $K$, on which the verifier evaluates $\Phi$. The next weights $U$ are monomials $\upsilon_w\zeta^z$ with $z\le 127$. A false state survives them with probability at most $128/|K|$, before 7 bits of grinding. With twelve rounds there are 13 such states, counting the fold of the outputs, and they make up 0.33 MB of the block proof.
- In step 4 it draws 128 independent $\phi_e$.

After grinding, none of its round errors exceeds $3/|K|$. All of its records are active. Step 0 hashes each statement and stub and, in place of the challenges, the last state of the wallet's chain of queries and the opened positions.

Both prototypes evaluate $G$ by iterating a raw compression function along the transcript, with 32-byte states, while our theorems put the whole transcript into each query. We treat this as a way to instantiate $G$, and do not analyze it.

The wallet derives its salt and its seed from one 256-bit value, which it hashes with the witness, the statement and the shape. If that hash is an oracle and the value is fresh, this adds a term of order $Q2^{-256}$ per attempt to Theorem 5. The generator is AES-128 in counter mode, with a constant IV and a fresh key for each attempt. An opened leaf's salt is then an output block at a fixed counter, so one evaluation tests a guessed key against every upload that opens that leaf, about a tenth of them. Among a year's uploads, about $2^{103}$ evaluations find one key, and with it that upload's masks. Taking the IV from the salt in the stub would prevent this.

The wallet checks $R$ by evaluating its own last claim before it uploads. A leaf's salt is split between the first two blocks of the sponge. Neither prototype runs in constant time.

### Two cautions about privacy

**Our block proof is not masked.** Its opened columns are linear equations in the bodies. Each row of the committed matrix has 64 entries per wallet, or 41 with 256-bit digests, and the proof shows 310 values of the row's codeword. So someone who knows all but 4 of the bodies (or all but 7), which is anyone in a batch that small, has more equations than unknowns. We have not proved that any larger number is safe. So the bodies should be treated as public. The chain hides the witnesses only as the uploads do, by Theorem 5.

**Our wallet must never answer two sets of challenges with the same rows.** Two sets of 52 openings show about 99 different columns, which give about 47 linear equations on each row's 64 cells. Section B avoids this by drawing fresh values. A wallet that derives them from a stored secret instead, and that may be cloned, has to derive its seed, salt and nonces from everything that the proof depends on. That means the secret, the witness, the code id, a digest of the prover's program, the parameters and shape, $x$, $\mathsf{dg}$, and an attempt counter that lives in the session and is never stored. We have not proved that this is enough here, although Lemma 11 of [the page on inversion gates](../short-proofs/inversion-gates.md) treats the same problem. The prototype hashes its seed only with the witness, the statement and the shape.

## What is proved in Lean

[The Lean files](../../lean/recursion/light-wallet-batch-absorber/) prove separate steps, in finite models with no running times, no oracle and no hiding game. They cover the errors of Lemma 2(b) and (d); Lemma 6; the first and last errors of Lemma 7, and the bijection that makes the opened columns and $\mathrm{top}(U)$ uniform; Theorem 8; and the two counts of Lemma 9, the first for a Toeplitz matrix $\mathsf{R}$.

They also prove a form of the probability bound of Lemma 1, in which collisions appear as events and each later fork point gets $8(r-1)-1$ samples in place of one. They apply it to an interactive model of Section E, with ideal Merkle roots, monomials for the basis $X_j$, and the gate protocol of Theorem 6 of [the page on inversion gates](../short-proofs/inversion-gates.md) as the inner protocol. The model has the mask rows, $m$, the inner messages and the row messages. It draws the challenges between $\mathsf{R}$ and the last one in a single step, and the prover sends with $U$ a rule that computes each message from the challenges before it. The error of that step is proved to be at most the sum of the errors that it replaces, which is $`(5+63+17\cdot 2+4\cdot 1)/2^{128}=106/2^{128}`$ at the parameters of Section G, without grinding.

The extractor then fails with probability at most $2^{-119}$ (`wallet_extract`), and honest rows are accepted whenever the last challenge passes its predicate and its grinding (`wallet_complete`). The relation is any one with a good layout (distinct nodes and weights, and $d_0\le 5$); the benchmark's is not written out. Its rule with 32 terms for step 4 of the gate protocol is a hypothesis: Lemma 5(d) of the page on inversion gates gives 20 terms for the gates, and the prototype uses 12 more for the glue. With the rule of 128 terms, which always exists, the sum is $110/2^{128}$ and the bound is the same.

Lemma 3, Theorems 4 and 5, the time bounds, the round-by-round form of Lemma 7 (needed for Fiat–Shamir), and the rest of its zero knowledge are argued on paper.

## Related work

Our extractor belongs with the rewinding analyses of arguments built on vector commitments. [Chiesa, Dall'Agnol, Guan and Spooner](https://eprint.iacr.org/2023/1737) bound the security of Kilian's protocol and of its extension to interactive oracle proofs, and [Chiesa et al.](https://eprint.iacr.org/2024/1434) give upper and lower bounds for Kilian's protocol, in strict and in expected time. Both build on the analysis of [Barak and Goldreich](https://eprint.iacr.org/2001/105). Their protocols are interactive. For a proof of $M$ symbols and an added error $\epsilon$, their knowledge extractors rewind on the order of $M/\epsilon$ times, and oracle proofs multiply this by the number of rounds. [Chiesa, Guan, Knabenhans and Yu](https://eprint.iacr.org/2025/902) treat the Fiat–Shamir case. Lemma 1 forks at the first challenge only, reruns until a sample succeeds, and pays a factor of $Q$ for the choice of fork. [Bünz, Chiesa, Fenzi and Wang](https://eprint.iacr.org/2025/753) extract by correcting erasures, as our decoder does.

The wallet's commitment is closest to the work of Feneuil and Rivain, which runs from [threshold sharing in the head](https://eprint.iacr.org/2022/1407) and [its improved framework](https://eprint.iacr.org/2023/1573) to SmallWood. Their [CAPSS](https://eprint.iacr.org/2025/061) signatures are likewise designed to be cheap to verify in a circuit.

[Belling, Soleimanian and Bégassat](https://eprint.iacr.org/2022/1072) verify a public-coin proof inside a SNARK while keeping its longest Fiat–Shamir hash out of the circuit. [Kostrzewa et al.](https://eprint.iacr.org/2025/1764) prove batches of Keccak permutations by sumcheck, and the copy round of Lemma 2 leaves the $\mathrm{eq}$ factor out of its polynomial, as [Gruen](https://eprint.iacr.org/2024/108) does.

Other pages make the trade differently, for other wallet proofs. Plain recursion, which is heuristic, leaves only 51–178 bytes of proof per wallet on chain in batches of 1,024, but takes 126 ms per wallet on the same processor, as measured on [the page on encrypted witnesses](registered-escrow-leaves.md). That page also draws challenges outside the circuit, and has each wallet encrypt its witness under a registered key of its own, which the extractor reads from the oracle's log. It computes 334–450 bytes on chain at 100–120 classical bits, for a round trip and an upload of 2.45–2.5 MB. [The wide batch prover](verifier-trace-batch-prover.md) speeds up plain recursion, to 4.0–5.2 ms per wallet for the first tier at a round error of $2^{-128}$, or 5.0–6.7 ms with witness generation, on one core of a Xeon 8488C with GFNI.
