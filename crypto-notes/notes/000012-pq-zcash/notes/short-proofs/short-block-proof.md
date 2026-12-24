# A short block proof whose data can be read without rewinding

A block proof convinces validators that many wallet proofs were valid, so that the bulk of those proofs can be thrown away. A security reduction needs them back. That is easy if the block proof builds its Merkle trees with the random oracle, since the data can then be read from the prover's queries. But for [our ledger with an end-to-end theorem](../systems/end-to-end-theorem.md), such a *long block proof* takes 0.66 MB. We can shrink it by checking its openings inside a second proof. Its trees then need a concrete hash, whose inputs the reduction does not see. Can a block proof be both short and readable?

This page adds a gadget, the *keel*, that makes the prover show its data to the oracle anyway. A second gadget lets anyone *cut* a transaction out of a finished proof, with no proving. Transactions are made of *cells*, each with two spends and two outputs, and a cut leaves 48 bytes per cell. The proof does not hide what was cut.

With both gadgets and a twelve-round Keccak hash, the *short block proof* for 1,024 cells takes 98 to 118 kB in [our prototype](../../code/short-proofs/short-block-proof/), depending on the security target. With the strongest parameters, our bound on the failure to read it gives 125 bits (Theorem S), against 126 for the long proof.

Our proofs are on paper, and cover classical attackers and an ideal random oracle. They assume that the concrete hash resists collisions, and that the circuit expresses the check of a wallet proof correctly and in a particular shape, which is Assumption (row form) of Section B.2.

## The idea

The usual way to see under a concrete tree is to rewind the prover until it has opened enough leaves. For an attacker of time $T$ that takes time about $T^2$, and the ledger's 32-byte values, such as its nullifiers, would have to resist collisions for that long. We [estimate](../../code/systems/end-to-end-theorem/plain_wrap.py) that only 59 to 69 bits would remain. So we want a *reader* that works from one run, using just the proof and the *log* of oracle queries.

**Tags put the data in the log.** Say that the data is a million symbols, and encode it as a Reed–Solomon codeword of two million. The prover asks the oracle for a one-byte *tag* of each symbol, and commits to all the tags. The verifier then names random positions. The prover sends those symbols and proves that they belong to the codeword, and the verifier computes their tags, which must be the committed ones.

Suppose that the prover showed the oracle fewer than a million of the true symbols. It had to guess the other tags, and only about one guess in 256 is right. Each position therefore catches it with probability nearly 1/2, and a hundred or so positions are enough. So the log of a successful prover almost surely holds a million true symbols, which determine the data.

**A fingerprint finds them there.** The log may also hold a great deal of junk, with many candidates at every position. So once the tags are committed, the verifier draws a random linear map $u$ that takes each symbol to a much shorter *fingerprint*. A junk symbol logged before $u$ was drawn almost never has the same fingerprint as the true one. A reader that knew the true fingerprints could discard the junk and decode.

By linearity, the true fingerprints are the encoding of the fingerprinted data. Reading that is the same problem again on less data, so we repeat. After a few levels the data is small enough to go into the second proof, whose own tree is built with the oracle and can be read directly. The reader then works back up, with each level filtering the one before.

The Merkle paths of the tags are checked inside the second proof too, so no paths go on chain. The analysis does still rewind, to show that a concrete tree binds the prover to one string. But it does so only to find a collision in a 64-byte hash, which can afford the squared time.

Forcing a witness through the oracle goes back to Pass (CRYPTO 2003) and to [Fischlin](https://doi.org/10.1007/11535218_10), whose transforms [Rotem and Tessaro](https://eprint.iacr.org/2024/1724) extend to many rounds. Like us, [Ganesh et al.](https://eprint.iacr.org/2022/1618) and [Chaidos, Kiayias, Reyzin and Zinovyev](https://eprint.iacr.org/2023/1655) force an encoded witness through it, in their case to make SNARKs universally composable. The prover of Ganesh et al. shows the oracle each evaluation together with a proof that it is correct, and searches for rare answers. Our tags carry no such proof, and the fingerprints sort the log instead.

[Chiesa, Dall'Agnol, Guan and Spooner](https://eprint.iacr.org/2023/1737) analyze, by rewinding, interactive arguments whose oracles lie under vector commitments, such as our trees under the concrete hash. The rest of our construction builds on [the short batch proof](short-batch-proof.md), where its sources are credited.

## The setting

**Hashes.** $G$ is the random oracle, and no circuit evaluates it. The prototype uses SHA-256 for the wallets' challenges and keyed BLAKE3 for the block's, and we [assume](../systems/hash-modes.md) that these act as random oracles. The concrete hash $h$ is SHAKE256 or its twelve-round relative [TurboSHAKE256](https://eprint.iacr.org/2023/342) of Bertoni et al., with 64-byte outputs. A *call* is one evaluation of its permutation. Sizes and times are for TurboSHAKE256.

We assume that our collision finders, with expected time $t$, succeed against $h$ with probability at most $t/W$. We take the *work factor* $W=2^{254.6}$, a [generic value](../zero-knowledge/hidden-proof-layers.md) that holds for any ideal sponge with 512 bits of capacity and of output. A bound gives "125 bits" if it reaches 1/2 at time $2^{125}$.

**The ledger.** A *version* is one proved instance of a transaction, and consists of one or more cells. Each cell has three wallet proofs: a cell proof, and two key proofs for spend authority. Together they make a *package* of about 0.1 MB.

A wallet proof leaves a *stub* of digests on chain, from which validators derive its challenges. The rest of it is the *body*. Given the challenges, the predicate Check tests the body with no oracle (Definition 2 of [the ledger's companion page](../systems/ledger-theorem-no-oracle.md)). It tests hashes, linear identities and one closing quadratic equation, (V0) in Section D of [the batching of wallet proofs](../recursion/cross-prover-batching.md). A cell proof's statement names $\mathrm{tab}$, a public table of roots of the note tree.

Bodies share some values off chain, called *ports*, and three *ties* relate them:

- T1: each nullifier on chain is the hash of a 64-byte wide nullifier in the cell proof.
- T2: the cell proof and its key proofs name the same blinded keys.
- T3: a cell's outgoing *link* $`lk_{\mathrm{out}}`$ is the next cell's incoming link $`lk_{\mathrm{in}}`$, and the links at the two ends of a version are public constants.

A block may also need *facts*, which are the public statements of the tries that hold old nullifiers (Section 5 of [the cell specification](../systems/cell-specification.md)). One example is that a given nullifier is absent. The prototype has no facts, so our sizes and times are for validators that keep the full set of nullifiers.

**Batch proofs.** A *batch proof* has $n$ *slots*. The *real* slots hold packages, and the rest are *pads*. The public part of slot $i$ is its *record* $`\mathrm{rec}_i`$: the statements, the stubs, and 32 bytes of each wallet proof's last oracle answer. Those bytes ensure that the wallet challenges are drawn before the record is written. A slot is *live* until it is cut, and *dead* afterwards. A *cover* is a batch proof whose slots hold other batch proofs, its *children*, and a block's *evidence* is a forest of batch proofs (Section A.3).

Each batch proof is the two-level proof SP2 of Part B, with the two gadgets added. Its challenges lie in $K=\mathrm{GF}(2^{128})$ and its data in the subfield $E=\mathrm{GF}(2^{32})$.

- The *inner proof* commits to a table $\mathrm{In}$ with the inputs of all $N$ calls that check the slots, 1,031 to 1,189 per package. Sumchecks reduce all the constraints to two linear claims on this table.
- The inner proof's *opening* proves those claims, as in [Novakovic and Angeris's Ligerito](https://eprint.iacr.org/2025/1187). Its *level 0* is an interleaved Reed–Solomon encoding of the table, of length $n_0$, dimension $k_0$ and rate $\rho$, with a column in each leaf of a tree under $h$. Each level is folded into a shorter vector, which the next level commits to. Level 0 is then tested at one random position in each of $t_0$ equal ranges, called *strata*.
- The inner proof sends no columns or paths, and it replaces its long messages, the *hidden words*, by their digests. The *outer proof* shows that all of these exist and pass their checks. Its own *outer table* of calls is committed under $G$, so it can be read from the log.

We argue round by round. A partial transcript is *doomed* if the prover is committed to something false, and the *error* of a challenge is the probability that it ends the doom. To *grind* a challenge by $b$ bits is to require $b$ zero bits in the oracle's answer, which divides its error per query by $2^b$. A tilde marks a multilinear extension, and $\mathrm{eq}$ is that of equality.

## Part A. The keel and the cuts

### A.1 The keel

The input of a call is 50 elements of $E$. Of these, 34 make up the sponge's rate, and the capacity is either zero or comes from the previous call. So it is enough to read the $34\times N$ matrix $B_1$ of rate elements.

The keel has levels of its own, $i=1,\ldots,\ell$. Level $i$ encodes the rows of a matrix $B_i$ with a Reed–Solomon code of length $N_i$ and dimension $k_i$. The column $c_i[y]$ of the result is the *symbol* at position $y$. For $i\ge 2$ we first stack the columns of $B_i$ in groups, so that the symbols are again longer than a fingerprint.

The keel's level 1 borrows the encoding of the opening's level 0. That deals the calls into four classes $`a<4`$, and encodes class $a$ as a vector $P_a$ of polynomials of degree below $k_0=N/4$. Leaf $p$ holds their values at a point $w_p$. Keeping only the 34 rate entries, we join the four classes as an FFT would:

```math
c_1[y]=\sum_{a<4}X_a(w'_y)\,P_a(w_p),\qquad y=4p,\ldots,4p+3.
```

Here $X_a$ has degree $a$, and the $`w'_y`$ are the four points that a fixed quartic maps to $w_p$. This is a Reed–Solomon code with $N_1=4n_0$ and $k_1=N$, and each of its 136-byte symbols is a linear function of a single leaf.

#### The protocol and its reader

A batch proof's *first query* $q_1$ is the challenge query that follows its header (its depth and all parameters), its records and the root of level 0. Let $`\mathrm{id}_0`$ be the answer.

1. *Tags and fingerprints,* for $i=1,\ldots,\ell$. Let $`\mathrm{tag}_i(y,s)`$ be $\tau=8$ bits of $`G(\mathrm{tag},\mathrm{id}_{i-1},i,y,s)`$. The prover puts the tags of all the $c_i[y]$ in a tree under $h$, 128 to a leaf, and sends the root. It receives a uniform matrix $u_i$ over $E$ with $J$ rows, so a fingerprint has $f=32J$ bits. Then $`B_{i+1}=u_iB_i`$, and $`\mathrm{id}_i`$ is the 32-byte state of the Fiat–Shamir chain after $u_i$.
2. *Spot checks.* The prover sends $`B_{\ell+1}`$ as a hidden word. It receives $t_i$ uniform positions for each level $i\ge 2$, ground by $g$ bits, and sends those symbols in the clear. The verifier $V$ computes their tags. The outer proof opens the tag trees there and checks equality, under challenges drawn after the symbols.
3. *The tie to the table.* The prover receives vectors $\Psi$ and $\lambda$ over $K$, and independent challenges whose products, two at a time, weight the entries of the sent symbols. It sends $`v=\Psi^{\top}B_{\ell+1}\lambda`$, which the outer proof checks against the hidden word, and receives $\nu$. The weighted sum of the symbols, plus $\nu v$, is linear in $\mathrm{In}$. One quadratic sumcheck over the calls reduces it to a claim that enters the opening beside SP2's two, under its own challenge (Lemma S of Part B).
4. *Spot checks of level 1.* The challenge that names the opening's positions at level 0 also names a uniform set of $t_1$ of the $t_0$ strata, and for each of them one of the four positions $y$ above the opened leaf. The prover sends these $c_1[y]$ before the outer proof starts. The outer proof checks each against its leaf, and opens its tag.

The tags are keyed by $`\mathrm{id}_{i-1}`$, which depends on the first query, so batch proofs with different first queries share no tag queries. One pass through the log therefore serves all batch proofs at once.

The reader $\mathrm{Rd}$ reads the outer table from the log and takes $`B_{\ell+1}`$ from it. Then, for $i=\ell,\ldots,1$:

1. It collects the distinct tag queries $`(\mathrm{id}_{i-1},i,y,s)`$ that were logged before the query that drew $u_i$.
2. A pair $(y,s)$ *survives* if $u_is$ is the entry at $y$ of the encoding of $`B_{i+1}`$ in the code of level $i$. A position is erased unless it has exactly one survivor.
3. It decodes $B_i$ from errors and erasures, in time $O(N\log^2N)$.

From $B_1$ it rebuilds the calls in order, and parses the bodies. In [our tests](../../code/short-proofs/short-block-proof/prover/run.out) it reads the outer table, and recovers all the bodies of 1,024 packages, from a log that holds $1.01k_i$ true symbols at each level and junk at every position.

#### When the trees are fixed strings

We first pretend that every root and digest stands for a definite string. Let the words $\Pi_0,\Pi_1,\ldots$ of the opening, the tag strings $\Sigma_i$ and the hidden words be functions of the history, each fixed before the challenge that follows it. Let $`D^{*}`$ be the unique decoding of $\Pi_0$; if there is none, the transcript is doomed as in SP2. The matrices $`B_i^{*}`$ and symbols $`c_i^{*}[y]`$ computed from $`D^{*}`$ are the *true* ones.

A prover can be lucky with junk, or with guessed tags. For thresholds $e_i$ and $x_i$, these are the bad events:

- $`\mathsf{J}_i`$: more than $e_i$ pairs $(y,s)$ logged before $u_i$ have $`s\ne c_i^{*}[y]`$ and $`u_is=u_ic_i^{*}[y]`$.
- $`\mathsf{L}_i`$: at more than $x_i$ positions, the true symbol was not logged before $u_i$ and yet has the tag $\Sigma_i[y]$.

**Lemma TK (the keel on fixed strings).** Put $\alpha_i=(k_i+e_i-1+x_i)/N_i$. If $V$ accepts, then all the constraints hold on $`D^{*}`$ and $\mathrm{Rd}$ returns $`B_1^{*}`$, unless some $`\mathsf{J}_i`$ or $`\mathsf{L}_i`$ occurs or a challenge falls in a bad set. The bad sets have these densities:

- for the challenges of SP2, its errors, with $(n_0+2)/\vert K\vert$ at the folds of level 0;
- for the positions of keel level $i$, $\alpha_i^{t_i}$;
- for the keel's challenges over $K$, at most $2/\vert K\vert$.

A bad set may depend on the tags of true or sent symbols, at points that depend on neither its challenge nor a later one. For each query that draws $u_i$, after $`Q_{\mathrm{tag}}`$ tag queries,

```math
\Pr[\mathsf{J}_i]\le\frac{Q_{\mathrm{tag}}\,2^{-f}}{e_i+1},\qquad\Pr[\mathsf{L}_i]\le\Pr\big[\mathrm{Bin}(N_i,2^{-\tau})>x_i\big].
```

*Proof.* The true symbols and the log precede $u_i$, so a wrong pair has the true fingerprint with probability $2^{-f}$, and Markov's inequality bounds $`\mathsf{J}_i`$. Unlogged points have fresh tags, independent of $\Sigma_i$, which bounds $`\mathsf{L}_i`$.

*Enough true symbols are logged.* Let $A_i$ be the set of positions whose true symbol was logged before $u_i$, and suppose that $`\vert A_i\vert<k_i+e_i`$. Call a position *matching* if its true symbol has the committed tag. At most $\alpha_iN_i$ positions match. For $i\ge 2$, all $t_i$ drawn positions do so with probability at most $\alpha_i^{t_i}$. Otherwise a tag check fails, or a sent symbol is not the true one. Then a false linear claim on $`D^{*}`$ enters a sum with independent weights, and stays false.

Level 1 is checked against opened leaves, so we need those to be true. Add to the doomed state that no column where $\Pi_0$ differs from the encoding of $`D^{*}`$ has had its difference folded to zero. There are at most $(1-\rho)n_0/2$ such columns, and each vanishes with probability at most $1/\vert K\vert$ per fold, which fits within the error of the fold. If the opening's next level is not the true fold, SP2's error at the positions applies. If it is, opening such a column makes the opening's claim false. So the opened leaves are true, and so are the sent symbols. Let $\sigma_j$ be the share of matching positions in stratum $j$. The check passes with probability at most the average of $\prod\sigma_j$ over all sets of $t_1$ strata. The $\sigma_j$ have mean at most $\alpha_1$, so Maclaurin's inequality bounds this by $\alpha_1^{t_1}$.

*The reader decodes.* If the hidden word is not $`B_{\ell+1}^{*}`$, then except with probability $2/\vert K\vert$ the value $v$ is false for the hidden word or for $`D^{*}`$. So the reader starts from the true matrix. By induction, it filters level $i$ with the true fingerprints. Wrong survivors erase $e'$ positions of $A_i$ and cause $e''$ errors elsewhere, with $e'+e''\le e_i$. The true symbols that remain outnumber the errors by $\vert A_i\vert-e'-e''\ge k_i$, which is what decoding needs. Finally, the constraints fix every capacity that a body reads, so the rebuilt calls spell the bodies of $`D^{*}`$. ∎

#### From fixed strings to concrete trees

A root under $h$ does not name a string that anyone can see. But the analysis needs only that a string exist, since the reader never uses it. So we define one: each leaf gets the value to which a successful attacker is likeliest to open it. If the attacker keeps to that string, Lemma TK applies. If it often strays, we can rerun it until two runs open one leaf differently. By a birthday argument, Lemma P of Part C, the number of reruns grows only with the square root of the number of leaves.

Let an attacker run in time $T$ and output evidence. Let $Q$ count its queries and the verifier's, in 64-byte blocks. Several batch proofs may share a first query $q_1$, and the data of all of them is taken to be $\mathrm{Rd}'(q_1)$, the output of $\mathrm{Rd}$ on the first live one. The attack, the verification and the reading of all live batch proofs then take time $T_1$, which is $T+Q$ plus the times for verifying and decoding.

The bound depends on the parameters through these quantities:

- The first query is ground by $b_1$ bits, $u_i$ by $\beta_i$ bits, and the first challenge after any hidden word by at least $b_h$ bits.
- Tree $j$ under $h$ has $n_j$ leaves, of which $w_j$ are opened; level 0 counts with $w_0=2t_0$. The first challenge after its root is ground by $`b'_j`$ bits. Put $m_j=4\sqrt{n_j}+4w_j+4$ and $`S=\sum_j2^{-b'_j}m_j`$, where the opening's upper trees, those above level 0, count twice.
- $\varepsilon$ is the largest density in Lemma TK after grinding. The challenges of Lemma S, the upper folds and the opening's positions count double, and the folds of level 0 count as $(n_0+6)/\vert K\vert$. The positions of level 0 and of the keel's level 1 come from one challenge, so their densities add.
- $`A_c=Q\varepsilon+\max_i2^{-\beta_i}\big(Q^22^{-f-2}/(e_i+1)+Q\Pr[\mathsf{L}_i]\big)`$.
- $`\kappa_{\mathrm{out}}`$ is the error in reading the outer table from the log. Lemma 2 of Part B bounds it, and so does Lemma (shapes)(b) when the outer tree is binary up to its root.

A long answer, such as $u_1$, which fills 15 blocks at $J=7$, can be asked for block by block in any order. For the reader and for the forks below, it is drawn at the first query for any of its blocks. This changes no bound, since we may give the attacker the whole answer then. A reader that waited for the block with the grinding bits could be made to fail with about $2^{\beta_i}N_i$ queries: an attacker could read $u_i$ first, log junk that survives it, and only then test the grinding.

**Theorem S (reading the bodies).** Suppose that Assumption (row form) holds, and that collisions of $h$ have work factor $W$. Let $\mathrm{err}$ be the probability that the evidence is accepted, and that for some live version or fact $\mathrm{Rd}'$ does not return valid bodies with their ties, or a valid witness. For every $\theta\in(0,1)$,

```math
\mathrm{err}\le\kappa_{\mathrm{out}}+\frac{4Q^2}{2^{256}}+\frac{A_c}{1-\theta}+\frac{16\,SQT_1}{\theta^2W}+\frac{4T_1}{\theta W}\Big(1+Q\big(2^{-b_1}+2^{1-b_h}\big)\Big).
```

So the short block proof is an aggregate argument with this error, in the sense of Definition 3 of [the ledger's companion page](../systems/ledger-theorem-no-oracle.md), with one change: the reader is shown all the evidence at once, since $\mathrm{Rd}'$ must know which live batch proof came first. The theorems there run the reader at the end of the game, on the whole ledger, so they allow this. The proof takes SP2's errors from Lemma 1 and Lemma (shapes) of Part B, and the steps for cuts and covers from Theorems FC and E.

*Proof.* The second term excludes collisions and guessed answers of $G$, so that the queries of every Fiat–Shamir chain come in order. Say that a first query *fails* if a live batch proof that uses it has a live *item* (a version, fact or child) that is invalid in $\mathrm{Rd}'(q_1)$. Two batch proofs then matter: the first live one, $\pi_0$, which was read, and the first with an invalid item, $\pi'$. For the failing query that was asked last, both have valid outer tables. Each table comes either from the log, at the cost of $`\kappa_{\mathrm{out}}`$, or from a parent whose first query came later.

*Forks.* A *fork* $s$ is a history that ends inside a fresh challenge query, after its grinding bits have come out zero and before the challenge is drawn. So $Q'$ queries that are ground by $b$ bits make $Q'2^{-b}$ forks on average. A *first fork* $s_0$ is one at a first query, and a run from it is *useful* if that query fails and both outer tables are valid. At a later fork, the batch proof in question must also use that fork's query. Let $P(s)$ be the probability that a run from $s$ is useful. It remains to bound the probability that the attacker's run is useful for some first fork.

*Likeliest strings.* At the fork after a root, give each leaf its likeliest value among the useful runs that open it. At the fork after a hidden word, take the likeliest preimage. These strings are functions of the fork, and are never computed. Level 0 gets one string for both batch proofs, which is why $w_0=2t_0$. A later fork gets one for each role that needs it: we follow $\pi_0$ through the keel and the opening, and $\pi'$ through the other rounds and the opening. A run *deviates* if it opens some other value. Roots and digests are sent in full, so two values at one place give a collision of $h$.

*Bad challenges.* Take a run with no deviation, no bad challenge and no $`\mathsf{J}_i`$ or $`\mathsf{L}_i`$. Lemma TK on $\pi_0$ gives $`\mathrm{Rd}'(q_1)=B_1^{*}`$, and on $\pi'$ it shows that the live constraints hold on $`D^{*}`$. So the run is not useful. Consider the forks $s_0$ where bad challenges and bad events have probability at least $(1-\theta)P(s_0)$. The attacker's run is useful for one of them with probability at most $\mathbb{E}\sum P(s_0)\le A_c/(1-\theta)$. Here the term of $`\mathsf{J}_i`$ counts pairs of a tag query and a fork of $u_i$, of which there are at most $Q^22^{-\beta_i}/4$ on average. If $Q_i$ queries are tag queries of level $i$ or draw $u_i$, then level $i$ contributes at most $Q_i/Q$ times its two terms. A tag query names its level and each $u_i$ has a round of its own, so the $Q_i$ sum to at most $Q$, and the maximum over $i$ bounds all the levels together.

*Collisions.* At every other $s_0$, a useful run deviates with probability at least $\theta$. Put $`\delta_j=\theta m_j2^{-b'_j}/(2S)`$, and call a fork of tree $j$ *loose* if at least a share $\delta_j$ of its useful runs deviate in that tree. Over both roles, the $\delta_j$ sum to $\theta/2$. So with probability at least $\theta/2$, a useful run deviates at a hidden word or passes a loose fork.

The collision finder runs the attacker once. From each first fork for which that run is useful, it draws a fresh useful run. At each hidden word of the fresh run it draws one more useful run, which differs from a deviating word with probability at least 1/2. At each tree it draws $m_j/\delta_j$ more. If the fork is loose, then by Lemma P two of these open a leaf differently with probability at least 1/2. So the finder succeeds with at least $\theta/4$ times the probability that remains.

*Time.* A useful run from $s$ takes $1/P(s)$ tries on average, but the finder draws there only with probability $P(s)$. By Wald's identity, each draw therefore costs one run, of time $T_1$, per fork. The first run and the draws at first queries and hidden words take $T_1\big(1+Q(2^{-b_1}+2^{1-b_h})\big)$. If $Q_j$ queries follow roots of tree $j$, with $\sum Q_j\le Q$, the trees take at most $`2\sum_jQ_j2^{-b'_j}(m_j/\delta_j)T_1\le 4SQT_1/\theta`$ for the two roles. Multiplying the total by $4/(\theta W)$ gives the last two terms. ∎

#### Bits and bytes

Take round errors of $2^{-128}$, and grind $b=22$ bits after each root and $b_h=8$ after each hidden word. The sum of the $m_j$ is about $2^{13.4}$ at $n=1{,}024$ with cuts and $2^{15.5}$ at $n=32{,}768$ without them, so the grinding keeps $S$ well below 1. We [compute](../../code/short-proofs/short-block-proof/bound.py) 125.1 and 124.9 bits at these two sizes; the end of Section B.2 has the exact conditions. The long block proof has 126.0 bits at the same round error. With the wallet proofs' terms added, the strongest of the four parameter sets of [the ledger](../systems/end-to-end-theorem.md) gives 123.8 bits with the short proof and 124.5 with the long one, under the hypotheses of Theorem 7 and Appendix C there.

The keel's messages have the following sizes, for the shapes that [we compute](../../code/short-proofs/short-block-proof/keel_sizes.py) to be shortest. The targets take round errors of $2^{-106}$, $2^{-118}$ and $2^{-128}$, and at $n=64$ level 0 has rate 1/4. [The prototype](../../code/short-proofs/short-block-proof/) confirms the first two columns of sizes.

| Target bits | $J$ | $g$ | $b$ | $n=64$ | $n=1{,}024$ | $n=8{,}192$ |
|-|-|-|-|-|-|-|
| 100 | 6 | 20 | 16 | 9.9 kB | 23.9 kB | 27.4 kB |
| 112 | 7 | 20 | 18 | 11.7 kB | 29.0 kB | 33.6 kB |
| 128 | 7 | 22 | 22 | 13.4 kB | 32.1 kB | 37.1 kB |

Nearly all of this is symbols. At $n=1{,}024$ and target 128 there are five levels, with rates 1/2, 1/4, 1/8, 1/16 and 1/64, and columns are stacked four at a time. The first level sends 108 symbols of 136 bytes, and the others send 55, 38, 30 and 23 symbols of 112 bytes, which makes 31 kB.

The keel also makes the outer proof longer. In this example it adds 3,049 calls to the outer table, 900 of them for the first tag tree, and these cost 6 kB. In all, the keel [costs](../../code/short-proofs/short-block-proof/prover/run.out) 28 to 38 kB at $n=1{,}024$, depending on the target.

#### The length of a fingerprint

Our fingerprints, which come from one map $u$ per level, need 24 to 28 bytes because an attacker on our reader can make junk survive in bulk. Let $e$ be about the number of wrong survivors that the decoder tolerates. The attacker picks a direction $\delta$ and logs $`c^{*}[y]+\delta`$ at $e$ positions, and if $u\delta=0$ all of them survive together. It can try $Q/e$ directions against $Q2^{-b}$ fingerprints. So, roughly, $f$ must be at least $2\log_2Q-b-\log_2e$, as the bound on $`\mathsf{J}_i`$ requires.

### A.2 Cuts

A miner may want to use a batch proof although one of its transactions has been mined already. The simple way is to show whatever the verifier reads for the dead slot, and ignore its transaction (Lemma 3 of [aggregation with native challenges](../recursion/native-challenge-aggregation.md)). With the prototype's parameters for the 112-bit target, a cell's stubs take [649 bytes](../../code/short-proofs/short-block-proof/prover/run.out), and its statements bring that to about 0.9 kB. Validators still have to process all those bytes.

We can do better, because a record affects the inner proof only through public weights. Apart from a few products, the constraints that depend on $`\mathrm{rec}_i`$ combine into one equation $\langle W_i,V_i\rangle=0$. The weights $W_i$ come from the record. The entries of $V_i$ are the constant 1 and *views*, which are linear functions of the slot's bits with the same coefficients in every slot.

Ordinarily we would sum these equations over the slots at once. Instead we run a separate sumcheck for each slot, with shared challenges, and send the messages as hidden words. Slot $i$ ends with a claim $v_i=a_ib_i$, where $a_i$ is the folded weight and $b_i$ the folded view. The whole record has now shrunk to $a_i$, a single field element. The verifier computes it for a live slot, and for a dead slot takes it on trust. A false value there cannot help any other slot, because the $a_i$ are committed before the slots are combined.

#### Slot-local rounds

1. *Records.* Each record has a 32-byte name $\eta_i$ and a mask $r_i$, with $`(\eta_i,r_i)=G(\mathrm{salt},i,G(\mathrm{rec}_i))`$. The names form a tree under $G$, whose root stands for the records in the first query. The prover derives the 32-byte salt with $G$ from fresh bytes, the header, all the $`G(\mathrm{rec}_i)`$, the root of level 0 and the name of its program. It sends the salt before the first query. It grinds with the least nonce, so that equal salts give one transcript and no mask meets two sets of challenges.
2. *Constraints.* Slot $i$ holds a copy $cp_i$ of $`lk_{\mathrm{out}}(i-1)`$, with $cp_0=0$, so that T3 can be checked within a slot. The constraints that depend on the record are those for the opened columns, (V0), the sides of paths, indices, the stub's digests, T1 and T3. Each gets its own nonconstant monomial in the challenges. The mask $r_i$ is one more weight, on a view that is zero. T2 and the wiring of the calls remain *fixed* constraints, which bind dead slots too.
3. *Rounds.* The messages of round $k$ form one hidden word $O_k$, with an entry for each slot that fixes that slot's next claim. The entries are never summed. A round may be binary, with error $2/\vert K\vert$, or fold $R$ entries at once by a Laurent polynomial, with error $(2R-2)/\vert K\vert$. The products of (V0) get slot-local rounds of their own, or are checked against committed hints. Slot $i$ ends with $v_i=a_ib_i$ and with up to eight equations $`A_{ik}B_{ik}=C_{ik}`$. Here $v_i$, $`A_{ik}`$, $`B_{ik}`$ and $`C_{ik}`$ are linear in the views and the words $O_k$, with coefficients that do not depend on the record.
4. *Weights.* The vector $a$ is committed in a tree under $h$, eight entries to a leaf. The verifier computes $a_i$ for the live slots, rebuilds the root and absorbs it.
5. *Combining the slots.* Challenges $z$, $\mu$, $\nu$ and $m\in K^4$ follow, and a link is read as four elements of $K$. Cubic sumcheck rounds show that the sum below is zero, and the outer proof vouches for the values of $\tilde a$ and $\tilde v$ at their end.

```math
\sum_{i\ \mathrm{real}}\mathrm{eq}(z,i)\Big(v_i+a_ib_i+\sum_{k\ge 1}\mu^k(A_{ik}B_{ik}+C_{ik})+\nu\langle m,cp_i\rangle\Big)+\nu\sum_{i+1\ \mathrm{real}}\mathrm{eq}(z,i+1)\,\langle m,lk_{\mathrm{out}}(i)\rangle
```

A *live version* is given by its identifier (wtxid) and its first slot $j$, and its cell $i$ must be in slot $j+i$. These ranges must be disjoint, and no other slot for a cell is live. Every live cell, fact or child must be in a real slot, since the sum above skips the pads.

A dead cell shows $(\eta_i,a_i)$, which is 48 bytes. A dead subtree of eight or more slots shows one node of each tree, which is 96 bytes. Pads come last and have the name and the weight 0. The header gives the number of real slots, so pads show nothing. In the prototype, hashing the hidden words and the vector $a$ takes [5.8 outer calls](../../code/short-proofs/short-block-proof/counts.out) per slot. At $n=1{,}024$ and the 112-bit target, allowing for cuts adds [11 kB](../../code/short-proofs/short-block-proof/prover/run.out) to a batch proof of 99 kB. For larger batches the $O_k$ could be committed in trees instead, each opened like a pinned level of Part B.

**Theorem FC (cuts).** Take the hypotheses of Theorem S, with the clause of Assumption (row form) for slot-local rounds.

(a) Theorem S holds for every union of live ranges, even one chosen after the proof. The errors of the slot-local rounds are multiplied by $n$. The challenges that weight the constraints in step 2 have error $dn/\vert K\vert$, for monomials of degree at most $d$, and our figures allow for $d\le 4$. The challenges $z,\mu,\nu,m$ have error $(\log_2n+8)/\vert K\vert$, and each cubic round has $3/\vert K\vert$. The commitments to the $O_k$ and to $a$ count among the hidden words and trees, and the tree of $a$ counts with all its $n/8$ leaves opened.

(b) For an honest prover with 32 uniform fresh bytes, the pairs $(\eta_i,a_i)$ of the real slots are jointly uniform, and independent of the records, the salt and the batch challenges. This holds up to statistical distance $4Q^2/2^{256}$, where $Q$ includes the prover's queries. The claim is about the pairs by themselves: the salt is sent, so whoever holds a slot's record can recompute its name.

*Proof.* (a) At the first fork, let $P$ be the set of slots whose name has a logged path and a valid logged preimage, $\mathrm{tab}$ included. Every live slot lies in $P$, unless an answer of $G$ was guessed or collides. Call a slot of $P$ *false* if one of its record's constraints fails on $`D^{*}`$. A state is doomed if a fixed constraint is false, or if every false slot still has a false claim. We do not know which slots will stay live, so the second case takes a union bound over $n$ slots at each challenge.

Now let a false slot $i$ be live. The committed $a_i$ is the true one. A different value in the outer table would give a collision of $h$ in time $T_1$, and a leaf other than the likeliest at the fork is a deviation in the tree of $a$. Theorem S charges such a deviation through that tree's term in $S$, which we take with all $n/8$ leaves opened. So one of the slot's final equations is false, by an amount that is fixed before $z$. A dead slot's $a_j$ touches only the coefficient of $\mathrm{eq}(z,j)$, so the sum is a nonzero polynomial in the challenges, of degree at most $\log_2n+8$.

For T3, take a live version that starts at slot $j$. For $i\ge 1$, a constraint of the live slot gives $`lk_{\mathrm{in}}(j+i)=cp_{j+i}`$. The terms in $\nu$ give $`cp_{j+i}=lk_{\mathrm{out}}(j+i-1)`$, and that slot holds the previous cell of the same version. The links at the two ends are constants among the weights.

(b) Exclude that the fresh bytes, the salt or a state of the chain occurs in an earlier query, or that all four candidates for a challenge fail, which together cost the stated distance. Then every name and mask is the answer to a new query, and so is every challenge from the first query on. The words $O_k$ depend on the masks, but an answer to a new query is uniform whatever the query holds, and so is the challenge in the first answer that passes the grinding. Names, masks and challenges are therefore independent. Given the challenges, $a_i=a'_i+cr_i$, where $a'_i$ depends only on the record and the challenges. The factor $c$ is a product of terms $\rho$, $1+\rho$ and powers of $\rho$ for challenges $\rho$, and it is nonzero by the challenge rule of Section B.1. ∎

The factor $n$ is attained. An attacker on our scheme can fill every slot with a false package, and keep whichever one gets lucky. In [a scaled-down test](../../code/short-proofs/short-block-proof/prover/run.out) this wins 121 of 300 trials, against 112.5 predicted. Two rules are also essential. If the slots are summed before $a$ is absorbed, or if a foreign slot may lie inside a version, our test forgeries pass.

#### What a cut reveals

A dead cell's 48 bytes say nothing by themselves to someone who does not know its stubs, but the rest of the batch proof does. The keel's symbols and the folded views are sent in the clear, and they are linear in the data of all the slots. Someone who knows the other bodies can subtract them, and can then identify a mined version of the same transaction.

So we cut only versions that are on chain anyway. Under the **reseal rule**, an honest party cuts only pads, versions that were mined with the same records in this block or one of its ancestors, and children all of whose versions are of that kind. After a conflict or an expiry, or when the block is full, it drops the batch proof or *reseals* it, which is to prove it again from the bodies that remain. A miner chooses its block before proving.

The rule is policy, and consensus does not enforce it. It has a price: for one fee, an attacker can delay rival miners by a reseal. That takes [3.9 ms per cell](../../code/short-proofs/short-block-proof/prover/times.out) on one core of a Xeon 8488C, at $n=1{,}024$ and the 112-bit target.

With the rule, the honest batch proofs in a published block reveal no more than the bodies of mined transactions and the way in which they were batched. To make that precise, let an honest block prover run a fixed program on $G$, 32 fresh bytes and its *inputs*. These are the header, the records, the tables of roots, the bodies of its real slots, and its children in *open* form, with their outer tables. Pads and unconstrained entries are functions of the inputs. A fact counts with the body of the cell that it serves, or is a function of the chain.

The *layout* of a block's evidence, or of one batch proof, gives:

- the forest, dead children included, with each header and the live slots;
- the record or child in each real slot;
- the name of the string used as each body, or as the open form of a child that was not honestly made;
- which batch proofs appeared in earlier layouts.

Let $\Gamma$ be a ledger game against an attacker $A$, in which:

1. honest block provers and miners keep the reseal rule;
2. $A$ sees bytes of an honest batch proof only in a published block, or once every body used under it was sent by $A$ or shown to $A$;
3. layouts and times depend on the bytes or randomness of an honest batch proof only where these were shown to $A$ before, and all other outputs only where they were shown before or in the same step.

Let $\Gamma^{\circ}$ be the same game with *open bodies* and no honest block prover. Where bytes of honest batch proofs would be shown, the attacker gets the layout. For a block, it also gets every body honestly released so far, that is, sent to anyone or put in a batch proof by an honest party, for a record mined in that block or earlier in its chain. The attacker then supplies the bytes, and the step goes on with them.

**Lemma (reseal rule).** For every $A$ in $\Gamma$ there is a $B$ in $\Gamma^{\circ}$ with the same joint distribution of $A$'s view and the challenger's output. $B$ runs $A$ once, and does the work of the block provers.

*Proof.* We use induction over the showings, with $B$ keeping the inputs of every batch proof in an earlier layout. Take an honest batch proof that is first named by a block. $A$ has not seen it, so only honest parties have cut it. By the reseal rule, each real slot holds a record mined in this block or one of its ancestors, a live child, or a dead child all of whose versions are so mined. An honest child belongs to an earlier layout or is treated in turn, and a child made by $A$ is a string that $B$ has seen. A body either came from $A$, or was honestly released and is handed to $B$ with this block. The tables of roots are functions of the chain. So $B$ holds all the inputs of every honest batch proof in the forest. In the second case of condition 2, it holds them by hypothesis.

When a layout first names a batch proof, $B$ draws its fresh bytes and keeps them. It runs the program, children first, and cuts as the layout says. By condition 3, nothing earlier depends on the fresh bytes, and later steps depend on them only through shown bytes, which $B$ supplies. $G$ is one table, whenever it is read. So drawing the bytes late does not change the distribution. ∎

**Question (privacy with open bodies).** Is [the ledger](../systems/end-to-end-theorem.md) private in $\Gamma^{\circ}$, in the left-or-right sense of Section 8 of [the cell specification](../systems/cell-specification.md)? The leakage would have to include the layouts, which ports and wallet proofs are equal, and, to a member of a shared account, where its own key proof lies. The lemma would carry such a bound over to $\Gamma$, with the block provers' time and queries added.

### A.3 Merging batch proofs

A batch proof's outer table is itself a list of hash calls with linear constraints, much like the check of a package. So instead of proving that table, its prover can hand it to someone else, who batches it with others.

An *open* batch proof consists of the inner proof's transcript, the keel's messages and the outer table itself. A *closed* one has the outer proof in place of the table. At $n=1{,}024$ with cuts, [we count](../../code/short-proofs/short-block-proof/counts.py) 14 kB for the transcript. The table has 15,500 to 16,900 calls, whose absorbed words take 2.1 to 2.3 MB.

A cover takes its children in open form, and its table $\mathrm{In}$ has their outer calls. A child's record $`\mathrm{rec}_c`$ consists of its challenges, the values that $V$ handles outside the circuit, and its last chain state, which has absorbed everything that it sent. It gets a name and a mask like any other record. A cover uses binary slot-local rounds, so a whole child can be cut for 48 bytes.

A block's evidence is a forest of depth at most 3, with a closed batch proof at the top of each tree. Every live batch proof in it shows its transcript and its keel, so merging saves only the children's outer proofs. For a child with $n=1{,}024$, what remains is 38 to 46 kB by our counts; the prototype makes no covers.

The reader works downward. It takes the top's outer table from the log, and each cover's keel gives it the outer tables of the children.

**Theorem E (any evidence).** Theorem S holds for any evidence, even if a version is live in several batch proofs or a batch proof is reused. It is enough that a validator has checked some evidence for each version. If validators accept several sizes or shapes of batch proof, each quantity in the bound takes its worst value over them. The time $T_1$ includes verifying and decoding every live batch proof. To bound it, validators accept only $n\le 2^{15}$ and codes of rate at least 1/64.

*Proof.* Take all the evidence that was checked as one forest. A parent's first query depends on its children's names, and these on their last chain states, so it follows their first queries. If we read the batch proofs in the reverse order of their first queries, each parent therefore comes before its children. In the proof of Theorem S, a live child's outer table counts as a live item of its parent. All the ports of a version are read from the first batch proof in which its range is live.

For the time, let the reader give up on level $i$ if the log holds fewer than $k_i$ tag queries under $`\mathrm{id}_{i-1}`$, since it could not decode from them. A decoded level then has at most 64 positions for each of its queries. One keel is read for each first query, and different first queries share no tag queries, so decoding all the keels takes time $O(Q\log^2Q)$. Each closed batch proof adds one decoding of its outer table. ∎

## Part B. The two-level proof

It remains to specify SP2, and to bound the errors that Part A took from it. SP2 is [the short batch proof](short-batch-proof.md) with more of its messages hidden and, as an option, a *pinned* last level in its opening. For 1,024 wallet proofs of that page's test statement, these changes take the proof from 61.9 kB to 55.5 kB. The sizes in Section B.1 are those of [that prototype](../../code/short-proofs/short-batch-proof), which has no keel and has round errors of about $2^{-113}$. Section B.2 extends the analysis to other shapes.

We write $q=\vert K\vert=2^{128}$, and $p$ for the permutation of $h$. Each role of $h$ at each level has its own domain byte. (The prototype shares one among inner nodes, one among hidden words and one between the opening's two tops.) In this part, $J$, $N$, $g$ and $r$ name sizes and messages of the commitments below, and not those of the keel.

### B.1 The protocol

The verifier derives every challenge itself. So when a check on a long message is linear, its weights are public. The prover can *hide* the message by sending its digest, and *defer* the check to the outer proof, which then has only hash calls and linear equations to prove.

One Fiat–Shamir chain of $G$ carries both proofs. Its first state absorbs a format tag, the lengths and all the inner parameters, then the statements and stubs, and then the root of level 0. The parameters of the outer commitment are absorbed with its own root. Some steps need a challenge outside the subfield $\mathrm{GF}(2^{64})$. So by our *challenge rule*, a challenge that is a single element of $K$ is the first such value among four candidates from one oracle answer, and it is never redrawn. All four fail with probability $2^{-256}$. We state errors for uniform challenges; the rule multiplies each by less than $1+2^{-63}$, and adds $2^{-256}$.

#### The inner proof

The inner proof follows Section E of [the batching of wallet proofs](../recursion/cross-prover-batching.md). Only $\mathrm{In}$ is committed, and the outputs are defined by $\mathrm{Out}=p(\mathrm{In})$. A *front end* (Section B.2) and a sumcheck over the calls reduce all the constraints to two linear claims, $v_1$ on $\mathrm{In}$ and $h_0$ on $\mathrm{Out}$. One *layer* for each round of $p$ carries the second claim backward, until it is a claim $v_2$ on $\mathrm{In}$. The opening then proves $v_1$ and $v_2$. We change five things.

- (I1) The trees are under $h$. A leaf is the sponge of a column, each stratum is a binary tree of 64-byte values, and the root is the sponge of the strata's subroots. The first challenge is ground by 20 bits.
- (I2) A layer hides its long messages, as in the table below. It takes [736 bytes](../../code/short-proofs/short-block-proof/counts.out), against 11.5 kB in the long proof.
- (I3) The prover sends $v_1$ in the clear, a challenge $\mu$ merges the claims into $v_1+\mu v_2$, and Lemma S, with $e=32$ and independent $\lambda_j$, passes this to the opening. The lemma takes 43 elements of $K$, where sending two folded states took 3,200.
- (I4) Level 0 has 800-byte leaves of four calls each, and is decoded uniquely. At rate 1/2 it has 224 positions. A *plain* level 1 is decoded in the same way, and has 112 positions at rate 1/8; a pinned one is described below. Positions are ground by 20 bits, and the last folded vector is hidden.
- (I5) Columns and paths are not sent.

| Messages of a layer, in order | Sent | Error of the next challenge, times $q$ |
|-|-|-|
| The 254 coefficients of the Laurent step | hidden | 254 |
| That polynomial's value, and $y_0,\ldots,y_6$ | clear | 7 |
| The polynomial $H$ | hidden | 381 |
| All but the last six cubic rounds | clear | 3 each |
| The last six cubic rounds, three at a time | hidden | 9 each |
| $H_1$ and then $H_2$, of Lemma E | hidden | 58, then 64 |
| $\tilde a$ and $\tilde b$, of Lemma E | clear | 1 |

The *Laurent step* sends a polynomial whose constant term is the claimed inner product, and tests it at a random point. The $y_j$ and $H$ fold 512 calls at once, and the cubic rounds fold the rest. A digest is longer than the message of a cubic round, so those rounds are worth hiding only in groups. Three of them make one trivariate polynomial of total degree at most 9. In characteristic 2, its sum over the cube is the sum of the coefficients whose exponents are all positive.

Lemmas S and E adapt Lemmas 2 and 1 of the short batch proof. The first is needed because a claim weights each bit separately, while the code is linear only in whole symbols. But a bit is a trace, which is a sum of conjugates, and we can move the conjugation from the symbols to the weights.

**Lemma S (from bits to symbols).** Let the symbols $x(I,s)$ lie in $\mathrm{GF}(2^e)\subset K$, with bits $`x(I,s)_b`$ in a basis whose trace dual is $`T_b^{*}`$. For a claim $`v=\sum_{k,I,s,b}w_k(I)U_k(s,b)x(I,s)_b`$ and for $`j<e`$, put

```math
a_{kj}(s)=\sum_bU_k(s,b)^{2^j}T_b^{*},\qquad b_{kj}(s)=\sum_Iw_k(I)^{2^j}x(I,s),\qquad\mathsf{Q}_j=\sum_{k,s}a_{kj}(s)b_{kj}(s).
```

The true value has $`v^{2^{e-1}}=\sum_j\mathsf{Q}_j^{2^{e-1-j}}`$. Let the prover send $`\mathsf{Q}_0,\ldots,\mathsf{Q}_{e-2}`$, with this identity defining the last. Challenges $\lambda_j$ combine them, and quadratic rounds bind $s$ to $r$. This leaves a claim on $`\sum_IA(I)\,\tilde x(I,r)`$, where $`A=\sum_{k,j}\lambda_j\tilde a_{kj}(r)w_k^{2^j}`$. The errors are $1/q$ for independent $\lambda_j$, or $(e-1)/q$ for powers of one challenge, and then $2/q$ per round.

*Proof.* Bit $b$ of $x$ is $`\sum_{j<e}(T_b^{*}x)^{2^{-j}}`$, so the true value is $`\sum_j\mathsf{Q}_j^{2^{-j}}`$. A false $v$ therefore makes some $`\mathsf{Q}_j`$ false, and the rest is a sumcheck. ∎

A layer ends with a claim on the nonlinear step of Keccak, $`\chi_x=B_x+B_{x+2}+B_{x+1}B_{x+2}`$ along rows of five. Here $B=L\hat S$ is the linear step applied to the folded state $\hat S\in K^{1600}$. Each of a row's five products contains $B_0$, $B_2$ or $B_4$, so a weighted sum of them needs only three multiplications.

**Lemma E (ending a layer with an inner product).** For any public $U$, we have $\langle U,\chi(L\hat S)\rangle=\langle a,b\rangle$ for two vectors of 961 affine forms in $\hat S$. A claim $v$ on it reduces to a linear claim on $\hat S$. In the clear this takes 21 elements, with errors at most $2/q$. With two hidden words it takes two elements, with errors $58/q$, $64/q$ and $1/q$.

*Proof.* Put $`l_x=U_x+U_{x+3}`$. In one row,

```math
\sum_xU_x\chi_x=B_2(U_0B_1+U_1B_3+l_2)+B_0(U_4B_1+U_3B_4+l_0)+B_4(U_2B_3+l_4)+l_1B_1+l_3B_3.
```

The 320 rows give 960 products, and one more entry holds the linear terms. The clear form is ten quadratic rounds, as in the short batch proof. For the hidden form, pad with zeros and put $`A_k(T)=\sum_{j<30}a_{33j+k}T^j`$ and $`A'_k(T)=\sum_{j<30}b_{33j+k}T^{29-j}`$. The prover hides $H_1$, receives $\xi_1$, hides $H_2$ and receives $\xi_2$, where

```math
H_1=\sum_{k<33}A_kA'_k,\qquad H_2=\Big(\sum_{k<33}A_k(\xi_1)T^k\Big)\Big(\sum_{k<33}A'_k(\xi_1)T^{32-k}\Big).
```

It then sends the values $\tilde a$ and $\tilde b$ of the two factors at $\xi_2$. The deferred checks are that $H_1$ has coefficient $v$ at $T^{29}$, that $H_2$ has coefficient $H_1(\xi_1)$ at $T^{32}$, and that $H_2(\xi_2)=\tilde a\tilde b$. The two polynomials have degrees at most 58 and 64. A last challenge $\alpha$ gives the claim $\tilde a+\alpha\tilde b$, whose true value is affine in $\hat S$. ∎

#### Pins

Unique decoding gets less than one bit of security from each opened column. We can get several with a *pin*, an early answer that singles out one candidate for the committed data.

Let rows $U_i$ be committed on $N$ points of a field $F$. An honest prover's rows are polynomials $f_i$ of degree below $k$. The verifier draws uniform polynomials $z_i$ of degree at most $r$, and the prover answers with $g=\sum_iz_if_i$, of degree below $k+r$. This is done $s$ times in parallel, and $S$ is the set of points whose column fits all the answers. Fix a threshold $`A^{*}\ge k+2r+1`$, and put

```math
\varepsilon_{\mathrm{pin}}=\vert F\vert^{-s(r+1)}\binom{N}{k+2r+1}\Big/\binom{A^{*}-r-1}{k+r}.
```

We use [the polynomial-multiplier test](reed-solomon-polynomial-multipliers.md), which is Theorem 1(b) there and, with repetitions, Lemma 3 of the short batch proof. Except with probability $`\varepsilon_{\mathrm{pin}}`$, any answers with $`\vert S\vert\ge A^{*}`$ determine unique fractions $\phi_i=P_i/D$ with $DU_i=P_i$ on $S$, $\deg D\le r$ and $`\deg P_i<k+r`$. Call a fraction *legal* if it is a polynomial within the honest degree bound. The legal fractions form a subspace, so folding an illegal one with any other gives a legal result for at most one challenge.

A *pinned level* of the opening takes $F=K$ and $s=1$. Its answer $g$ is a hidden word, which must be sent before the positions of the previous level are drawn. Each opened column is checked against $g$ as well as the last vector, so a cheating prover passes at fewer than $`A^{*}`$ of the $N$ points. With $k=896$, $r=45$ and $`A^{*}=987`$ on $N=21{,}504$ points, which is rate 1/24, a column is worth 4.4 bits. Then 21 positions replace the plain level's 112.

#### The outer proof

The outer proof follows Section D of [the short batch proof](short-batch-proof.md). Its table has room for $J=2^{13}$ calls, which hash the hidden words, the opened columns and their paths. Its constraints are equations between 64-bit lanes, each read as an element of $K$. *Input constraints* fix capacities and padding, so that each run of calls is a sponge. *Output constraints* equate a digest with the half of its parent that the public position bit names, with a subroot in the input of the root, or with a public digest. (That page calls them own and link constraints.)

Once the table is pinned, challenges give these two kinds of constraint at call $c$ and lane $l$ the weights $\kappa_c\lambda_l$ and $`\kappa_c\lambda'_l`$. Each deferred check gets a challenge of its own. The weighted sum is $\sum_c\langle A(c),M(c)\rangle$, where $A$ is public and $M(c)$ consists of 61 linear maps of the bits of call $c$, the same for every call. They are its 50 input and output lanes, and 11 maps that fold an opened column.

A quadratic sumcheck over the calls leaves one claim on the inputs and one on the outputs. The second is sent, and carried back through $p$ by *plain layers*. Each is a sumcheck over the calls, which is quadratic once the public $\mathrm{eq}$ factor is taken out of each round, followed by the clear form of Lemma E. That makes $2\log_2J+21$ elements. A challenge merges the two claims on the inputs, and the commitment proves the result.

That commitment, **PP**, is a single pinned tree under $G$. It lays the table out as rows $f_i$ of degree below $k$ over $F=\mathrm{GF}(2^{16})$, evaluated at all $N=2^{16}$ points. Folding the rows with weights from $K$ would give coefficients of 16 bytes. PP keeps them at two bytes by replacing each weight with a short polynomial over $F$.

We use the polynomial basis of [Lin, Chung and Han](https://arxiv.org/abs/1404.3458), in which $X_j$ has degree $j$. Let $\mu$ be a power of 2 that divides $k$, and put $`Y=X_\mu`$. Every polynomial or fraction then splits uniquely as $`f=\sum_{j<\mu}X_jf^{(j)}(Y)`$.

1. The prover sends the root, and answers a pin with $s=2$ by $g_0$ and $g_1$. The rounds above follow, and leave a linear claim on the bits of the table.
2. Lemma S, with $e=16$ and powers of one challenge, folds the rows with weights $u_i$. More quadratic rounds fold the components with weights $`u'_j`$.
3. The prover sends $`y=\sum_{i,j}u_iu'_jf_i^{(j)}`$, which has only $k/\mu$ coefficients in $K$. The verifier checks the claim on $y$, and draws $\zeta$ outside $\mathrm{GF}(2^{64})$.
4. Each $u\in K$ is the value at $\zeta$ of one polynomial $[u]$ over $F$ of degree below 8. The prover sends $\mathsf{z}=\sum_i[u_i]\big(Y\big)f_i$, of degree below $k+7\mu$. The verifier checks that $`y(\zeta)=\sum_ju'_j\mathsf{z}^{(j)}(\zeta)`$.
5. The verifier draws one position in each of $t$ strata, of sizes $N_1,\ldots,N_t$, and checks $g_0$, $g_1$ and $\mathsf{z}$ against the columns there.

**Theorem PP (the outer commitment).** Put $`a=\max(A^{*},k+r+7\mu)-1`$. An extractor reads the committed columns, $g_0$ and $g_1$. If it finds no table, or the claim is false on its table, then the verifier rejects unless a challenge is bad. The errors are $`\varepsilon_{\mathrm{pin}}`$ in step 1, $15/q$ and then $2/q$ per round in step 2, $(k/\mu+r)/q$ for $\zeta$, and $(a/t)^t/\prod_jN_j$ for the positions.

*Proof.* By the inequality of means, the last error bounds the probability that all the positions fall in a given set of at most $a$ points. This settles the case $`\vert S\vert<A^{*}`$. Otherwise the extractor finds the fractions $\phi_i$ by rational interpolation on $S$, and they are its table if all are legal.

An illegal fraction leaves an illegal fold at each round of step 2, except for one challenge. This includes the rounds over components, since the splitting is unique. So the true fold $\psi$ is illegal or has a false claim, and either way $\psi\ne y$. Let $\nu(Y)$ be the norm of $D$ from $F(X)$ to $F(Y)$, which has degree at most $r$. Then $\nu\cdot(y+\psi)$ is a nonzero polynomial of degree below $k/\mu+r$, and we exclude its roots for $\zeta$. If $\mathsf{z}$ fits more than $a$ points of $S$, then $D\mathsf{z}=\sum_i[u_i]P_i$ identically. The check of step 4 then makes $\zeta$ one of those roots. ∎

### B.2 Constraints and soundness

#### Row form

The front end can treat all the slots at once because they differ only in public weights. Take one step of a Merkle path, where a digest must be the left or the right half of its parent's input, according to a position bit $s$. The verifier knows $s$, since it derived the wallet's challenges. So the step is

```math
\mathrm{Out}+(1+s)\,\mathrm{left}+s\,\mathrm{right}=0,
```

which reads the same bits in every slot. *Row form* says that all of Check can be written in this way, with a few products.

Let the number $n$ of slots be a power of 2, with the same calls in each. The real slots hold whole versions in order or, in a cover, children, which have no links. Pads repeat slot 0. The *instance* consists of the records, the wallet challenges and $\mathrm{tab}$. A value is *public* if $V$ computes it from the instance and the batch challenges drawn so far.

- A *view* is a map $`\sum_bu_b\,\mathrm{bit}_b`$ on the bits of $\mathrm{In}$ and $\mathrm{Out}$ in one slot. The $u_b\in K$ are the same for all slots, and do not depend on the instance.
- A *form* of slot $i$ is a sum of its views with public weights, plus a public constant.
- A *fixed constraint* says that a view equals a public constant. Each slot has $R$ of them.
- A *weighted constraint* $j$ says that $`\Lambda_j(i)+\sum_{g\in j}\omega_g(i)A_g(i)B_g(i)=0`$, with forms $\Lambda_j,A_g,B_g$ and public $\omega_g$.

The *residual* of a constraint or claim is the difference of its two sides. No constraint depends on a batch challenge.

A type of item, such as a key proof, has *row form* if it has a list of constraints with two properties. First, the list includes fixed constraints, with constant 0, that make each capacity that the item reads either zero or that of the previous output. Second, for every instance that passes $V$'s tests on the challenges, a table meets the list exactly when these capacities hold and the absorbed words spell a body, or for a fact a witness, that passes its test.

**Lemma (row form).** A wallet proof has row form if its Check consists of:

- tests on the challenges, which $V$ runs;
- tests under $h$ of leaves, paths at public positions, words, chained hashes and truncated digests, in a layout fixed by the type;
- the algebraic tests of the row proof in Section D of [the batching of wallet proofs](../recursion/cross-prover-batching.md). These are four linear identities at each opened point, and (V0), whose constant may be affine in the bits of ports with public weights.

T1 and T2 are fixed constraints, and the outer table of a child has row form with no products.

*Proof.* An absorbed word is $\mathrm{In}(c)+\mathrm{Out}(c-1)$, or $\mathrm{In}(c)$ in a first call. Any 128 of its bits, read in a basis of $K$, make a view that vanishes only when they all do. So fixed constraints can set bits to public values and copy them between fixed places. That makes each run of calls a sponge, and covers all the hash tests but the steps of paths, which are as above. T1 is one such call on a copy of the port, and T2 equates two words.

The four identities at a point are forms, one with values in $\mathrm{GF}(2^{64})$ and three in $\mathrm{GF}(2^{16})$. Take a basis of $K$ over $\mathrm{GF}(2^{16})$ that extends one of $\mathrm{GF}(2^{64})$. Seven of its elements pack the four into one form, which is zero only if they all are. In (V0), a component of a sent word evaluated at a public $\theta$ is the form $`\sum_j\theta^j\,\mathrm{bit}_j`$, so (V0) is one weighted constraint. The constraints and deferred checks of an outer table are affine, with weights computed from $`\mathrm{rec}_c`$. ∎

**Assumption (row form).** The cell proof, the key proofs and the facts have row form, and the batch proof uses these lists of constraints. With slot-local rounds, each constraint that binds only a live slot belongs to that slot, and is a weighted constraint or a fixed one read with its public constant. Every other fixed constraint has a constant that does not depend on the record.

For the wallet proofs it is enough that Check has the shape in the lemma. The algebraic tests of the cell and key proofs, in Appendix E of [the ledger](../systems/end-to-end-theorem.md), do have it.

#### The front end

The front end reduces each type's weighted constraints to one product per slot. It then adds the links of T3 and folds the slots together, and the fixed constraints join last.

1. *Weighted constraints,* for each type $k$ in turn, with its own challenges. Constraint $j$ of slot $i$ gets the weight $\mathrm{eq}(r_0,i)\vartheta(j)$, where the $\vartheta(j)$ are distinct monomials of degree at most 2. Put $w(i,g)=\mathrm{eq}(r_0,i)\vartheta(j)\omega_g(i)$ for $g\in j$. The prover sends $v$, claimed to be both $`\sum_{i,g}wAB`$ and the weighted sum $\Lambda$ of the $\Lambda_j(i)$. Cubic rounds on $\tilde w\tilde A\tilde B$ bind $(i,g)$ to $\sigma$. The prover sends $\alpha$ and $\beta$, and $V$ checks $\tilde w(\sigma)\alpha\beta$ against the claim.

   A challenge $\mu$ gives the claim $v+\mu\alpha+\mu^2\beta$ on $\Lambda+\mu\tilde A(\sigma)+\mu^2\tilde B(\sigma)$. Up to a public constant this is $`\sum_{i,e}\mathrm{Wt}(i,e)\mathrm{Dt}(i,e)`$, where $\mathrm{Wt}$ is public and each $\mathrm{Dt}(\cdot,e)$ is a view, which may now depend on the batch challenges. Quadratic rounds bind $e$, and leave a claim $c_k$ on $\sum_ia_k(i)b_k(i)$, with $a_k$ public and $b_k$ a view.

2. *Links and slots.* Read a link as four elements of $K$, and draw $\lambda_k$, $r$, $\nu$ and $m\in K^4$. On real slots put $`W_{\mathrm{out}}(i)=\mathrm{eq}(r,i)`$, and let $`W_{\mathrm{in}}(i)`$ be $`\nu\,\mathrm{eq}(r,i)`$ at a version's first cell and $\mathrm{eq}(r,i-1)$ elsewhere. Both are 0 on pads. Matching links then cancel in

   ```math
   \sum_i\Big(\sum_k\lambda_ka_kb_k+W_{\mathrm{in}}\langle m,lk_{\mathrm{in}}\rangle+W_{\mathrm{out}}\langle m,lk_{\mathrm{out}}\rangle\Big).
   ```

   The claim on this sum is $\sum_k\lambda_kc_k$ plus the terms of the constant links at the ends of versions. Quadratic rounds bind $i$ to $z$. The prover sends the folded views, or *ends*, and $V$ checks them against the claim with its own folded weights.

3. *Fixed constraints.* End $l$ gets a challenge $\gamma_l$, and fixed constraint $s=1,\ldots,R$, folded at $z$, gets the weight $\kappa^s$. Their sum is one claim on $`\langle U_{\mathrm{in}},S_{\mathrm{in}}\rangle+\langle U_{\mathrm{out}},S_{\mathrm{out}}\rangle`$, where $`S=\sum_i\mathrm{eq}(z,i)\,\mathrm{bits}(i)`$.

**Lemma (front end and layers).** Fix the instance and a table $\mathrm{In}$.

(a) If a constraint or T3 fails then, barring a bad challenge, a check fails or the claim of step 3 is false. The errors are $(\log_2n+2)/q$ at the start of steps 1 and 2, $3/q$ per cubic round, $2/q$ for $\mu$ and per quadratic round, and $R/q$ in step 3. If nothing fails, honest messages pass and the claim is true. $`U_{\mathrm{in}}`$ and $`U_{\mathrm{out}}`$ depend only on batch challenges.

(b) For any public $`U_{\mathrm{in}}`$ and $`U_{\mathrm{out}}`$, the sumcheck over the calls and the layers take a false claim to a failed check or a false $v_1$ or $v_2$. The errors are $2/q$ per round over the calls, and those in the table of Section B.1.

*Proof.* (a) Call a state doomed if one of the following holds:

- (i) step 3 has not come, and the residuals of some fixed constraint, folded over the slots at the coordinates of $z$ drawn so far, are not all zero;
- (ii) a type that has not started has a false weighted constraint;
- (iii) step 2 has not come, and T3 fails;
- (iv) a claim or sent value still to be used is false, or a check has failed.

A challenge that leaves one of these standing costs nothing, so we take the maximum of their errors and not the sum. A sumcheck round of degree $d$ keeps a false claim false except at $d$ roots, and a false claim that passes its closing check makes a sent value false.

Under (ii), the coefficient of $\vartheta(j)$ in the weighted sum is the multilinear extension at $r_0$ of the residuals of constraint $j$. So the sum is a nonzero polynomial of degree at most $\log_2n+2$. Away from its roots $\Lambda\ne\sum wAB$, and $v$ is false for one of them. The residual at $\mu$ is then a nonzero polynomial of degree at most 2. The rounds of one type do not touch (i), (iii), another type or a finished $c_k$.

In step 2, let $o_i$ be $`lk_{\mathrm{out}}(i)`$ plus $`lk_{\mathrm{in}}(i+1)`$, or plus the end constant at a last cell. Let $f_i$ be $`lk_{\mathrm{in}}(i)`$ plus the start constant at a first cell, and 0 elsewhere. T3 says that all of these vanish on real slots. If $c_k$ has residual $\delta_k$, the new claim has residual

```math
\sum_k\lambda_k\delta_k+\sum_{i\ \mathrm{real}}\mathrm{eq}(r,i)\,\langle m,o_i+\nu f_i\rangle.
```

The monomials in $\lambda$, $m$ and $\nu$ are distinct, so under (iii) or a false $c_k$ this is a nonzero polynomial of degree at most $\log_2n+2$. Under (i), a round over a bit of $i$ zeroes a nonzero table for at most one challenge. In step 3, a false end or (i) gives a nonzero polynomial of degree at most $R$. Views have the same $u_b$ in all slots, so they commute with the fold over $i$, and these $u_b$ with $\gamma$ and $\kappa$ make up $U$. With true constraints and honest messages, every residual is 0.

(b) No step here reads a constraint. After the sumcheck over the calls, $v_1$ or $h_0$ is false, and a false $v_1$ stays false. The Laurent step of [the batching of wallet proofs](../recursion/cross-prover-batching.md) takes any $U$; with hidden coefficients, either its deferred check fails or its clear value is false. The proof of Lemma 6 there holds for any number of calls. It gives the errors 7 and 381, and a summand of degree 3 in each variable of the cubic rounds. These end in a claim on $\langle\Omega,\chi(L\hat S)\rangle$ with $\Omega$ public, as in Section C of [the short batch proof](short-batch-proof.md). Lemma E turns that into a false $h_0$ for the next layer, or a false $v_2$ after the last. ∎

A package has $`R<2^{14}`$: the prototype has 5,122 to 5,908 fixed constraints, of up to 128 bits each. Without cuts, steps 1 to 3 are steps (A) to (C) of the long block proof in Appendix E of [the ledger](../systems/end-to-end-theorem.md).

With cuts, the rounds of Section A.2 replace steps 1 and 2, with the errors of Theorem FC. Their terms in $\nu$ carry the one constraint that reads two slots, $`cp_i=lk_{\mathrm{out}}(i-1)`$. Step 3 keeps the fixed constraints whose constants do not depend on the record, folded at the end point of the cubic rounds. The arguments for (i), step 3 and (b) still apply. They use only that the bits of $i$ are bound one by one, and that each end is a folded view that does not depend on the record, plus a linear function of the words $O_k$ that is left to the outer proof.

#### The two proofs

**Lemma 1 (the inner proof).** Suppose that Assumption (row form) holds. Read the trees as oracles and the hidden words as messages sent in full. If the unique decoder of level 0 gives no table that meets the constraints and T3, then the transcript is doomed. Before grinding, the errors are those of Lemma (front end and layers), $1/q$ for $\mu$ and for the $\lambda_j$ in (I3), and the following, for a level with length $n_l$, rate $\rho_l$ and $t_l$ positions.

| Level | Pin | Each fold | Positions |
|-|-|-|-|
| Plain | none | $(n_l+2)/q$ | $\big((1+\rho_l)/2+1/n_l\big)^{t_l}+1/q$ |
| Pinned | $`\varepsilon_{\mathrm{pin}}`$ | $3/q$ | $`(A^{*}/n_l)^{t_l}+1/q`$ |

*Proof.* A deferred check is a check of $V$, and once failed it stays failed. It is affine in the hidden words, because the nonlinear steps read only clear values. They compute a layer's value $y_7$ from $y_0,\ldots,y_6$, $`\mathsf{Q}_{31}`$, $\tilde a\tilde b$ and the products that close the front end's sumchecks, whose factors are sent in the clear. A sumcheck round omits the coefficient that its claim determines, so a hidden term of the claim is simply multiplied by the round's challenge.

Lemma (front end and layers) and Lemma S bring a false claim to the opening. Level 0 is folded by the six rounds of Lemma S, and by two more over the calls in a leaf. We treat plain levels in the proof of Lemma (shapes)(a) below.

At a pinned level, a set $S$ of fewer than $`A^{*}`$ points dooms the transcript. So does an illegal fraction, which stays illegal under each fold except for one challenge. Otherwise the fractions are polynomials, fixed before the positions of the previous level, and they play the part of the decoded word. A last vector that is not the fold of the fractions meets it at fewer than $k+r$ points of $S$. So a doomed prover passes at fewer than $`A^{*}`$ points, and the inequality of means bounds the error of the positions. ∎

At $n=1{,}024$, the parameters of (I4) give a largest error of $\varepsilon'\le 2^{-112.95}$, with a few bits of grinding at the folds and $`\varepsilon_{\mathrm{pin}}\le 2^{-113}`$. The layers need no grinding until the target reaches 120 bits.

**Lemma 2 (the outer proof).** Let the outer proof's errors be at most $2^{-113}$ after grinding, and let PP's tree have 224-bit values. From the log, an extractor finds for every accepted proof openings and hidden words that make the inner verifier accept, except with probability

```math
\kappa_{\mathrm{out}}\le Q\,2^{-113}+\frac{(t+1/2)\,Q^2}{2^{224}}+\frac{4Q^2}{2^{256}}.
```

Here $Q$ may count whole queries or 64-byte blocks. If it counts blocks, $t+1/2$ can be replaced by 1.5.

*Proof.* The table is pinned before the weights are drawn. Each digest is constrained once, so the weights are distinct monomials, and a false lane has a nonzero residual in $K$. If a constraint or a deferred check fails, the residual of the weighted sum is therefore a nonzero polynomial of degree at most 2. That challenge and the later ones have errors at most $2/q$, until Theorem PP takes over. If nothing fails, the table spells valid openings and preimages. The proof of Theorem D of [the short batch proof](short-batch-proof.md) turns these errors into the bound. The factor $t+1/2$ allows for PP's top node, which takes its $t$ subroots in one query. ∎

For Theorem S we want round errors of $2^{-128}$, and that changes the shape. PP's tree becomes binary up to its root, and from $n=2{,}048$ the inner proof's opening gets a level 2.

**Lemma (shapes).** (a) Lemma 1 holds for an opening with levels $0,\ldots,L$, for any $L\ge 1$. Each level below $L$ is plain, and commits its folded vector at the next. Level $L$ is plain, or pinned with $g$ hidden before the positions of level $L-1$.

(b) Lemma 2 holds for such an inner proof, and for any $J$ that is a power of 2. Now let PP's tree be binary up to the root, with $\sigma$-bit values, separate tags for leaves and nodes, and the root at a fixed place in the query that absorbs it. Let $Q$ include $V$'s queries, and let $\varepsilon''$ bound the outer errors after grinding. Then, apart from a *chain clash*, in which a fresh state of the chain equals one that was output or asked about earlier,

```math
\kappa_{\mathrm{out}}\le Q\varepsilon''+\frac{1.5\,Q^2}{2^{\sigma}}.
```

The term $4Q^2/2^{256}$ of Theorem S already pays for chain clashes.

*Proof.* (a) At a plain level of dimension $k_l$, call a word *far* if its distance from the interleaved code is above $e_l=\lfloor(n_l-k_l)/2\rfloor$. The state is doomed if the current word is far, or if its one close codeword has a false claim.

*Folds.* A far word stays far except for $n_l$ challenges. This is the proximity gap of [Ben-Sasson et al.](https://eprint.iacr.org/2020/654) (Theorem 4.1), which [Diamond and Gruen](https://eprint.iacr.org/2024/1351) (Theorem 3.1) extend to interleaved codes. For a close word, the fold of the codeword is the one codeword close to the fold, and its claim stays false except at 2 roots.

*Positions.* Let $f$ be the fully folded word. The next level is committed before the positions $x_s$ are drawn. If it is far, or pinned and doomed as in Lemma 1, the doom continues. Otherwise it names one vector $u$; at level $L$, let $u$ be the last vector. The new claim has residual $\delta_0+\sum_s\beta_s\delta_s$, where $\delta_0$ is the residual of the old claim on $u$, $\delta_s=f(x_s)+\mathrm{Enc}(u)(x_s)$, and the $\beta_s$ are uniform. Unless every $\delta$ is 0, this vanishes with probability at most $1/q$. If $\delta_0=0$, doom makes $\mathrm{Enc}(u)$ differ from $f$ at more than $e_l$ points, so they agree on a share below $(1+\rho_l)/2$. The inequality of means bounds the probability that every stratum's position falls there.

A nonzero residual is a false claim at the next level, or a failed check at level $L$, and we continue by induction. The folded columns are hidden terms of the claim, as in Lemma 1, so the last check is still affine with public weights.

(b) A further tree adds calls with constraints of the same kinds, and its symbols are two lanes each. A further deferred check that is affine with public weights, like those of the keel and the cuts, gets its own challenge and extends $M(c)$ in the same way for all calls. So the weighted sum keeps degree 2. The size $J$ affects only the number of rounds and PP's dimensions, for which Theorem PP is general.

Exclude a fresh tree value that equals an earlier tree value, or a value in a child's or the root's place in an earlier query. A query has at most one tree value as its answer and two as inputs. So query $j$ has at most $3(j-1)$ targets, and the total is below $1.5Q^2/2^{\sigma}$. Without this event or a chain clash, the argument of Theorem D of the short batch proof applies. Transcripts and opened paths were asked in order, and the columns reached from the root in the log, like the messages, are fixed before each challenge. Each challenge query is then bad with probability at most $\varepsilon''$. ∎

#### The 128-bit shape

We can now give the conditions behind the figures of Section A.1. In a *128-bit shape*:

- PP's tree is binary up to the root with $\sigma=256$, and $4n_0\le\vert E\vert$.
- Every error of Lemmas 1, 2 and TK and Theorems PP and FC, counted as in $A_c$, is at most $2^{-128}$ after grinding, up to the factor of the challenge rule. An error $d/q$ takes $\lceil\log_2d\rceil$ bits of grinding, and one more where $A_c$ doubles it.
- The terms of $`\mathsf{J}_i`$ and $`\mathsf{L}_i`$ sum to at most $`0.06\,Q\,2^{-128}`$, at the $Q$ in question.

Take $Q=T$ and $T_1=2T$, neglecting verification and decoding. Put $b=22$, $b_h=8$ and $\varepsilon''=2^{-128}$, and take the best $\theta$. Without the terms of $`\mathsf{J}_i`$ and $`\mathsf{L}_i`$, we [compute](../../code/short-proofs/short-block-proof/bound.py) that Theorem S gives 125.15, 125.05 and 124.96 bits for $\sum m_j=2^{13.4}$, $2^{14.7}$ and $2^{15.5}$. These are the sums at $n=1{,}024$ with cuts, and at $8{,}192$ and $32{,}768$ without. With those terms, each figure is about 0.03 lower. At these times the collision finder runs for expected time about $2^{247}$ to $2^{248}$, so that is the size at which we assume the work factor $W$.

To neglect verification and decoding we need a bounded amount of evidence, as on a chain of bounded length; otherwise Theorem E gives only $T_1=O(T\log^2T)$. At $n=1{,}024$ the bound gives about 123 bits if $T_1=2^{10}T$, and 118.6 if $T_1=2^{20}T$. The reader's filter grows with $Q$ in any case, at up to 238 products in $E$ for each tag query. If these cost as much as the query, then $T_1=3T$, which loses less than 0.1 bit.

Appendix C of [the ledger](../systems/end-to-end-theorem.md) and [its script](../../code/systems/end-to-end-theorem/short_block.py) give parameters for this shape and for round errors of $2^{-106}$ and $2^{-118}$.

## Part C. The sampling lemma

Theorem S needs two runs of an attacker that open one leaf differently. Suppose that each run opens one random leaf out of $N$, to a random bit. Two given runs disagree with probability only $1/(2N)$, but by the birthday effect a few times $\sqrt N$ runs are likely to contain such a pair. The lemma says that the same holds for any distribution that opens few leaves and often strays from their likeliest values.

Let samples be independent and identically distributed. A sample opens at most $w$ of $N$ ordered leaves, and gives each a value. Fix a likeliest value for each leaf, and say that a sample *deviates* where it gives another. Let $\mu_v$ be the probability that its first deviation is at leaf $v$, and suppose that $\delta=\sum_v\mu_v$ is positive. Two samples *clash* at a leaf if they give it different values.

**Lemma P (deviations give clashes).** (a) For two samples $X$ and $Y$, the probability that $X$ first deviates at $v$ and $Y$ clashes with it there is at least $\mu_v^2$.

(b) If $M\ge(2\sqrt N+2w+2)/\delta$, then $2M$ samples contain such a pair, at some leaf, with probability at least 1/2.

*Proof.* (a) Let the values at $v$ have probabilities $p_1\ge p_2\ge\cdots$. Whichever value $i$ is given by $X$, the others have total probability $\sum_jp_j-p_i\ge\sum_jp_j-p_1\ge\mu_v$.

(b) We thin the clashes until they are evenly spread, and then use the second moment. Put $\beta=\delta/(2N)$, $n_v=\lfloor\mu_v/\beta\rfloor$ and $\alpha=\beta\sum_vn_v\ge\delta/2$. With extra randomness, keep a sample that first deviates at $v$ with probability $n_v\beta/\mu_v$, and give it a uniform index from 1 to $n_v$. For each leaf $v$ and value $i$, cut $n_v$ disjoint pieces of probability $\beta$ from the event that a sample gives $v$ a value other than $i$. There is room by the proof of (a). A kept sample's leaf, value and index then name one piece.

Split the samples into $X_1,\ldots,X_M$ and $Y_1,\ldots,Y_M$. Let $`I_{ab}`$ indicate that $X_a$ is kept and $Y_b$ lies in the piece that it names, which is a clash. A sample is kept with probability $\alpha$, and given a kept $X_a$, the mean of $`I_{ab}`$ is $\beta$. Given $Y_b$, each leaf that it opens contributes at most $\beta$, so the mean is at most $w\beta$. Hence $`Z=\sum I_{ab}`$ has mean $M^2\alpha\beta$ and variance at most $M^2\alpha\beta+M^3(1+w)\alpha\beta^2$. This gives

```math
\frac{\mathrm{Var}\,Z}{(\mathbb{E}Z)^2}\le\frac{4N}{(M\delta)^2}+\frac{2(1+w)}{M\delta}\le 1,
```

and so $\Pr[Z>0]\ge(\mathbb{E}Z)^2/\mathbb{E}Z^2\ge 1/2$. ∎
