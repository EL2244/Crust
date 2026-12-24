# Shorter recursive proofs by tighter encodings and a split merge

Our [recursive design](../systems/recursive-design.md) is a shielded ledger that checks sums and signatures inside hash-based proofs that anyone can merge. Its price is size. In its 128 kB variant a wallet uploads a *mergeable proof* of 128 kB, and a block carries a final *block proof* of 107 kB. Nearly nine tenths of each is Merkle openings. How much can we take off while keeping the same proximity tests at the same strength?

We try two ideas.

- **Send less than the verifier reads.** A circuit needs a proof in a fixed layout, but the network can carry anything from which that layout can be rebuilt. With three small changes of format and retuned parameters, this gives 123 and 101 kB at nearly the same proving time (Lemmas L1 to L4).
- **Ask less of the proof that travels.** Only the last proof that a machine makes has to be short, or to hide its witness. A *split merge*, done in a quick inner proof, gives 114 and 99 kB, and makes merges slower (section 2).

Our soundness bounds are for one proof and classical attackers, with the verifier's keyed BLAKE3 calls [modeled as a random function](../systems/hash-modes.md). Extraction through the recursion remains [an assumption](../../07-recursion.md).

## The proof that we start from

The prover lays its witness out as a table of 64-bit words, encodes each row with a Reed–Solomon code, and commits to the columns in a Merkle tree. A *front* of sumcheck rounds reduces the circuit to one linear claim. Challenges then *fold* the rows into one, which is rearranged as a smaller table and committed at the next *level*. Each level is *tested* by opening $t$ of its $n$ columns and combining the resulting equations with powers of a challenge $\gamma$. Challenges come from a chain of hashes, the *transcript steps*, and before each test the prover *grinds*, searching for a nonce that makes some bits zero. A *shape* is a choice of all these sizes.

The 128 kB variant sends its last folded row in the clear. The design also has an 81 kB variant, which ends instead in the [polynomial-multiplier test](reed-solomon-polynomial-multipliers.md).

A circuit may verify other proofs, its *children*. It defers their claims about circuit matrices, reducing them by a sumcheck to one claim, the *accumulator*. The design's sixteen circuits form its *registry*. Twelve are *masked*: their proofs carry random masks and salted columns, so that they can be *released* to strangers.

We lean on three pages, and keep their notation.

- [The format page](../recursion/self-verifying-proof-format.md) proves soundness round by round. In each round the *bad* challenges, which could rescue a cheater, have density at most $\epsilon=2^{-132}$ (Theorem 1). Theorem 2 treats the accumulator, Theorem 3 replaces challenges by hashes, and Theorem 4 treats a graph of proofs under hypothesis (F), that the circuits are correct.
- [The coding page](self-verifying-proof-coding.md) has Theorem A, which is Theorem 1 for a clear last row. The 128 kB variant counts its bad folds by the cube-root bound, Lemma 4(i) there.
- [The hiding page](../zero-knowledge/proof-cycle-node-hiding.md) proves that masked proofs are witness indistinguishable (Theorem 9) and releases unlinkable unless an earlier step fails (Corollary 10), for any hash and true randomness. It assumes (Z) that no constraint reads a mask, (S) that the prover's program has the structure described there, and (C) that provers compute as stated and honest values satisfy the constraints. For a clear last row, these results are Proposition B of the coding page.

## 1. Changing the format

### Leaving out what can be recomputed

Write Check for the design's verifier. A decoder placed in front of it cannot hurt soundness, since a cheater could have run the decoder itself.

**Lemma L1 (codec).** Let Dec be deterministic, and accept a string $w$ if and only if Check accepts $\mathrm{Dec}(w)$. The soundness theorems for Check hold for this verifier, with Dec's queries counted.

*Proof.* A prover that outputs $w$ becomes a prover for Check by running Dec on it. The new prover makes the queries of both, and Check accepts its output exactly when the new verifier accepts $w$. ∎

Our encoder drops each Merkle sibling that another path computes, or that lies past the last position. It also drops values that an equation determines. At a clear last level, an opened column must fold to a value of the clear row, so the decoder solves for one of its entries. That entry's weight is the product of the fold challenges, which are never zero. The polynomial-multiplier test has two equations over the field of words at each column, which give the words of rows 0 and 1. The decoder refuses a column whose equations do not determine the dropped words. It finds the challenges from the messages that precede them, and these fix where each word of $w$ goes in the decoded proof. So it is injective, and a proof has only one encoding.

The length now depends on the positions drawn. It carries a few bits, which would help an observer to match an upload with the proof that later appears in the mempool. So we pad with zeros to a length that is fixed for each shape, and the decoder checks both the length and the zeros. About 99% of proofs fit. The others are made again. So are the rare proofs in which the two equations at some column do not determine its two words. Their determinant is $z_0b_1+z_1b_0$, where the $z_i$ are the values of the multipliers and the $b_i$ come from later challenges. It is linear in the seed $\xi_0$, with coefficient $b_1+\alpha_0b_0$. For independent uniform challenges, $b_0=b_1=0$ has probability about $2^{-128}$, and otherwise each of the seeds $\alpha_0$ and $\xi_0$ has at most one bad value. So this has probability about $t2^{-63}$. Both events depend only on the challenges.

Only the last proof made for an upload or a block is tested in this way, so no earlier step gains a way to fail. Proofs that change hands in other ways travel decoded, at 129.4 and 82.4 kB in the two variants, a little over the original 127.9 and 80.9. An upload that overflows counts as a stopped attempt of its step in Theorem 9. A block proof is retried, and remains a function of its child and of independent salts. For one proof and independent uniform challenges, eight tries all overflow with probability [at most $2^{-48}$](../../code/short-proofs/proof-codecs-split-merge/wire.out) for the first two columns of sizes in section 3, and [at most $2^{-55}$](../../code/short-proofs/folded-row-per-level/wire.out) for the third.

These figures are far above those of [the page on honest provers' failures](../systems/honest-prover-completeness.md), whose Statement 2 does not cover encoded proofs. Its Theorem 2(c) holds on every input for almost every random function, and doubles the probability for each try. [That gives](../../code/short-proofs/proof-codecs-split-merge/limits.out) at most $2^{-44}$ for one upload and $2^{-4}$ over $2^{40}$ uploads, where that page's sums stay below $2^{-130}$. An upload that runs out of tries can be run again. With 33 tries, even $2^{48}$ uploads stay below $2^{-133}$, at a cost of about one bit in Theorem 9's bound for one step.

A block proof's first try is unsalted, so whoever picks its child can make that try overflow, unless the block prover first takes a fresh masked step. For the other seven, Theorem 2(c) would give $2^{-35}$, once their salt has a tag that survives Lemma L3. For seeded provers with salted retries, such as ours, Theorem 11(d) of the hiding page counts a stop of the first try as a failure, if the secret string behind the seeds may repeat. That adds about 1% for each block proof to each of its terms $P_0$ and $P_1$. On the same circuits, where that theorem applies, their sum reaches 1 after [about 85 to 140](../../code/short-proofs/proof-codecs-split-merge/limits.out) block proofs, depending on the shape, and the bound then says nothing. Retries that change only the range of nonces avoid this term, and still draw all the positions anew, since these come after the first nonce. For them, Theorem 2(d) of the page on honest provers' failures gives about $c2^{-48}$ for all eight tries, with $c$ classical queries.

### Letting paths overlap

The original format gives the encoder no siblings to drop. It divides the positions into $t$ subtrees, or *strata*, and opens one position in each, which keeps the paths as far apart as possible. In a tree of eight leaves, two leaves in opposite halves need four siblings, while two that share a parent need only two. At the first level of the 128 kB proof, 63 strata take 882 siblings, and 63 independent positions in one tree would take 827 on average.

So the block proof uses one tree. A mergeable proof is read by circuits, which hash every path in full, and there we draw positions freely within small groups of strata. Either way the number of strata no longer has to equal $t$, which gives the search for parameters more room.

**Lemma L2 (grouped positions).** Let a level have $s$ strata of height $d$, so that $n=s2^d$, in $G\le t$ groups of $2^e$ strata. From the challenge after the nonce, draw $q_g=\lfloor(g+1)t/G\rfloor-\lfloor gt/G\rfloor$ independent uniform positions in group $g$, for $`g<G`$. Then Theorems 1 and 3 of the format page and Theorem A hold, with the test's term $(a/n)^t$ multiplied by $\prod_g(Gq_g/t)^{q_g}$. This factor is 1 when $G$ divides $t$, as in all our shapes. Theorem 6 and Proposition 7(a) of the hiding page, on the verifier's view and the prover's stops, hold too if $t\le 63$ at the first level, with a repeated column counted once.

The same is true of a single tree, verified outside circuits, with each position drawn as $\lfloor un/2^{64}\rfloor$ from a uniform 64-bit $u$. The factor is then $(1+n2^{-64})^t$, which is [below $1+2^{-37}$](../../code/short-proofs/proof-codecs-split-merge/limits.out) in our shapes.

*Proof.* Take a set of $a$ positions, $a_g$ of them in group $g$. All $t$ draws land in it with probability $\prod_g(a_gG/n)^{q_g}$. By the weighted inequality of means, $\prod_g(a_g/q_g)^{q_g/t}\le a/t$, which gives the first factor. In a single tree, each position is the image of at most $2^{64}/n+1$ values of $u$, so one draw lands in the set with probability at most $(a/n)(1+n2^{-64})$. Theorems 1 and A use the positions only through this bound and the degree in $\gamma$, which stays $t$ if a position repeats.

The trees are those of the format page with $s$ in place of $t$. A single tree is one stratum of height $\lceil\log_2n\rceil$, in which the nodes past the last position are zero. Theorem 3 reads each tree from its root through the windows of its nodes, and does not count openings. It needs counters below 32, and node heights below the root's offset 31. In [our shapes](../../code/short-proofs/proof-codecs-split-merge/limits.out) the highest counters are 7 for the challenges of a test, 15 for the chunks of a root and 27 for the seeds, or 30 in the form HL of section 3, and a tree has height at most 21. Its constant $\mathsf{u}$ is 3 if a root covers more than 64 strata, and 2 otherwise. In a circuit, a path ends below the group's top nodes, and the constraint $`\sum_i\mathrm{eq}(b,i)\,\mathrm{top}_i=\mathrm{node}`$ compares it with the one that the position's high bits $b$ select.

The proof of Theorem 6 masks the opened columns by as many positions of the mask zone as there are distinct columns, and its first 64 positions serve nothing else. A repeated position repeats a column. Proposition 7(a) holds against any way of choosing challenges. ∎

Lean proves the bound for groups, as [`grouped_points_bound`](../../lean/short-proofs/folded-row-per-level/RowLevels/GroupedPoints.lean).

### Trimming hashes and challenges

A hash call saved in the verifier shrinks every circuit that has a child, and so can shorten the proofs too. A leaf originally hashes a column and a word that holds its level and index. When the column fills whole blocks, that one extra word costs a call, and the analysis never uses it.

**Lemma L3 (no index word).** Theorem 3 of the format page, and Theorem 9 of the hiding page, hold for leaves $H(\text{column})$.

*Proof.* The proof of Theorem 3 *places* each query in the format as it arrives, sorts queries into *classes*, and watches the *windows*, the input fields that hold another query's digest. A leaf starts under the key for leaves, so it is placed if its lengths and flags fit a column of some level. All leaves already share their classes, and the dropped word is no window. So the count of barred values is unchanged, and until the first hit each window of a tree matches at most one leaf, fixed before the next challenge. Read that leaf as the column at the window's position if it has the level's length, and as missing otherwise. The verifier's own leaf has that length, so it sees the column that was read.

Theorem 9 applies its Lemma 3 to each leaf hash as an arbitrary function, and uses that the digests are independent given the salt key and the masks. Both hold when the functions coincide, since the salts are independent. ∎

A way to salt unmasked proofs, sketched in [the page on honest provers' failures](../systems/honest-prover-completeness.md), uses the index as a tag and would need another.

Next, a mergeable proof's accumulator is a value and a point with 54 coordinates of 192 bits. Each coordinate is the challenge of a sumcheck round with only two bad values, so 136 bits are enough. That takes the accumulator from 1,320 bytes to 942.

**Lemma L4 (short accumulator challenges).** Let $\mathrm{pr}$ keep words 0 and 1 of a field element and the low eight bits of word 2. In circuits with at most two children, let coordinate $e$ be $`\mathsf{p}_e=\mathrm{pr}(\text{challenge}+\pi_e)`$, where $\pi_e$ is the prover's pad. Then Theorem 2 of the format page holds with density $2^{-135}$ in the sum rounds. Theorem 3(b) holds with $\epsilon=2^{-134}$, counting the bad values that Lemma 4(a) adds. Lemma 8(b) of the hiding page, that the point is nearly uniform, holds on the image of $\mathrm{pr}$, and Theorem 9 holds with it.

*Proof.* The map $\mathrm{pr}$ is additive and onto a set $S$ of $2^{136}$ elements. The pad is fixed before the challenge, so $`\mathsf{p}_e`$ is uniform on $S$. If the claim before round $e$ is false, the prover's quadratic differs from the true one, and they agree on at most two elements of $S$. Lemma 4(a) adds one element for each child, so the first round has at most four, a density of $2^{-134}$. The round that merges the claims keeps its 192-bit challenge. Theorem 3(b) uses the rounds only through their densities.

For hiding, the proof of Lemma 8(b) passes to a distribution in which the pads are uniform and independent of the rest. There each challenge is fixed by the earlier coordinates, so adding $\pi_e$ and projecting makes $`\mathsf{p}_e`$ uniform on $S$. Theorem 9 needs only that the point is close to one fixed distribution. ∎

A narrow circuit computes $\mathrm{pr}$ with the AND in its adder, word 192 of a block (Appendix B of the format page). The *wide* circuits, which serve to merge many proofs at once, keep 192 bits.

In the 81 kB variant we also analyze the last level by Theorem 1 of [the test on short agreement sets](small-field-agreement-sets.md), which concedes fewer positions to a cheater. That theorem's hypothesis (P) asks for weights that are a product of row and column folds, with the row folds first. The format's last level has this form: the response is hashed first, then come the row folds of step O and the column folds of step P1, and each row over the large field is committed as three rows of words. The row folds reject the challenge 0, and the column folds 0 and 1, which raises each density by a factor of at most $q/(q-2)$ for $q=2^{192}$.

### A short salt key

A masked proof sends a *salt key* of about 500 bytes, which mixes a 64-byte salt into each column of the first level. The hiding page hashes a column $u$ with its salt $s$ as $h(s,u+Ts)$, where the salt key is a random Hankel matrix $T$. Its Lemma 3 shows that, for any function $h$ with 256 output bits and a uniform column, the digest says almost nothing about $T$ and $u$. Writing $`P_{T,u}`$ for the digest's distribution over $s$, and $P$ for its mean, the relative entropy $`\mathrm{KL}(P_{T,u}\Vert P)`$ averages at most $2^{-256}$. The powers of one field element do nearly as well as the matrix.

**Lemma L5 (short salt key).** In that lemma, let columns have $n\le 56$ words in $K=\mathrm{GF}(2^{64})$. Read the eight words of $s$, in a basis over $K$, as an element of the extension $R$ of degree 8. Draw $\alpha\in R$ uniformly, and let $Ts$ be the first $n$ words of $(\alpha s,\ldots,\alpha^7s)$. Then $`\mathbb{E}\,\mathrm{KL}(P_{T,u}\Vert P)\le 7\cdot 2^{-256}`$.

*Proof.* Fix a digest $d$, and let $c(b,a)$ be the Fourier coefficients of the indicator of $h=d$ under the trace form, with $b\in R$ for the salt and $a$ for the column. Then $P(d)=c(0,0)=\sum c^2$. Averaging over $s$,

```math
P_{T,u}(d)-P(d)=\sum_{a\ne 0}c(b_a,a)\,\chi_a(u),\qquad b_a=\sum_{i=1}^7a_i\alpha^i,
```

where $(a_i)\in R^7$ is the nonzero tuple that represents the character $\chi_a$ of the first $n$ words. So $b_a$ equals a given $b$ for at most 7 values of $\alpha$, and by Parseval's identity the mean square is at most $7\cdot 2^{-512}P(d)$. Divide by $P(d)$, sum over $d$, and use $\mathrm{KL}\le\chi^2$. ∎

The key then takes 64 bytes in place of 496, or of [480 and 488](../../code/short-proofs/proof-codecs-split-merge/limits.out) in our retuned shapes. Theorem 9 has $7n_0+1$ in place of $n_0+1$, for $n_0$ columns, which loses at most $\log_2\sqrt7\approx 1.4$ bits. The sizes in section 3 keep the long key. Lean checks the lemma, for any finite field and any number of powers, as [`keyed_hash_divergence`](../../lean/short-proofs/random-modulus-rows/LayoutProtocol/MeanEntropyBound.lean).

## 2. Changing the circuits

After section 1, a circuit of the 128 kB variant takes [about 3,000 hash calls](../../code/short-proofs/proof-codecs-split-merge/proofs/child_costs.out) to verify a child. The twelve masked circuits share one shape, and two of them have two children: mg, which merges payments, and up, which merges a wallet's *caches* of proved *history*, that its coins were not spent earlier. So every mergeable proof has a table with room for about 6,300 calls. With a smaller table, the same proving time would buy a code of lower rate, and fewer columns would have to be opened.

We therefore add a shape M for proofs that never leave the machine that made them. It is unmasked, has a tag of its own in the hash keys, and is tuned for speed at the expense of length. Every circuit still commits to all its wires before the first challenge, although the history proofs that some of them verify do not (section 6 of the format page).

An unmasked prover without a salt is deterministic. Its retries share every challenge before the first nonce, so with probability [about $2^{-183}$](../systems/honest-prover-completeness.md) they all fail together. It also grinds for the same time whenever it has the same input, so timing can show which input was used. A proof in M therefore absorbs a 16-byte salt in its second transcript step, which costs its parent one call.

An attacker with $c$ classical queries, before or after the proof, hits a given uniform salt with probability at most $c2^{-128}$, and one of $m$ salts with probability at most $mc2^{-128}$. For $c$ quantum queries, Lemma K1 of [the toolkit for quantum oracles](../quantum-proofs/quantum-oracle-kit.md) bounds the attacker's advantage by $2c\sqrt{m2^{-128}}$, which says nothing from $c=2^{63}$ on, even for one salt. The salt is derived like the masks' seed $mk_i$ in section 7 of the hiding page, which adds a PRF term. A stuck generator then still leaves it secret if the host's stored secret or the caller's string is hidden. Equal inputs under the same strings repeat the salt, and with it the grinding time.

### The split merge

Do each merge in two steps. A new circuit in shape M verifies the two children, and a masked circuit verifies that one proof and repeats its output. This makes 18 circuits. The new m2 and u2 (ids 12 and 6) have the slots and relations of the old mg and up. The new mg and up (ids 13 and 2) each have one slot, for m2 and for u2, and stand wherever the old ones stood. So 13 replaces 6 in every slot that allowed mg.

No masked circuit now has more than one child, and the masked table shrinks to about 5,000 calls. The inner proof is [186 kB](../../code/short-proofs/proof-codecs-split-merge/merge_shape.out) long, but [takes](../../code/short-proofs/proof-codecs-split-merge/proofs/times.out) 0.27 s where a masked one takes 0.72. It stays on the machine, as the unmasked proofs of wide merges already do. The cost is a slower merge and little room to grow: the three fullest masked circuits have [18 to 31 spare calls](../../code/short-proofs/proof-codecs-split-merge/proofs/circuits.out), against [about 1,330](../../code/shared/recursive-proof/circuits-cube-root.out) originally. They are rl, which adds approvals and *lifts* a proof to a newer ledger state; mv, which edits a proof's list of payments; and bd, which ties a wallet's keys to history proved by a *sync service*, a helper that lacks them.

### Masking only the release

The same idea goes further, at a higher price. The *thin registry* moves all twelve masked circuits to M. What is left to mask is a *release circuit* rz, which verifies one proof in M other than a cache, repeats its output, and has the [trapdoor branch](../../08-zero-knowledge.md) of the circuits that it replaces. Clause (B4) of the format page then allows the branch in the release's shape, Z, in place of the old masked shape. In the 128 kB variant, Z needs room for only about 3,250 calls, little more than its child's. Circuits in M now verify two proofs in M, so M is retuned: a proof takes [136 kB and 2,990 calls](../../code/short-proofs/proof-codecs-split-merge/merge_shape.out) to verify, in a table with room for about 6,300.

The ids in a slot share one shape, so the circuits that take proofs from strangers need second versions in M, with slots for rz: one each for mv, rl and sgx (which adds a signature), and three for mg. Like rz, all six have rank 2, and they join the slots of the rank-2 circuits in M and of rz. The wide merge wr and the block proof take rz as their child. A cache leaves a machine through a circuit rc in Z, whose slot holds only a wallet's up or a sync service's proof of history, hv. It enters through a circuit ic in M, whose slot holds rc. Both have rank 0 and repeat their child's output, and ic is allowed wherever a cache is. That makes 25 circuits. The six that output caches need ids below 8, so rc and ic take 6 and 7, and mg and mv move to 12 and 15. The other new ids lie below 32. Only rz, rc and the block proof may leave a machine, and the mempool accepts only rz.

**Proposition (both registries).** Suppose that the circuits of either registry are correct, as in (F), and that Theorem 1 or Theorem A holds for its shapes, as section 3 computes. Then Theorems 2 to 4 of the format page hold for it, and so do the Claim and the cache lemma of [the circuits' relations](../recursion/self-verifying-proof-relations.md), with every circuit that outputs a cache counted as a cache circuit. Suppose also that Theorem 9 holds for the masked shapes, that (Z), (S) and (C) hold for the masked circuits, and that only the last masked proof of an operation and the block proof leave the machine. Then Corollary 10 holds, with the steps in M among its inner steps.

*Proof.* Theorems 1 to 3 ask three things of a registry (section 6 of the format page): each slot's claims lie inside the master table, a circuit has at most 64 slots, and the hash keys are distinct. The first holds because the ids of children are below 32, or below 8 for caches, and because M and Z have no more blocks than the masked shape that they replace: at most $2^{13}$ in the 128 kB variant, and $2^{12}$ in the 81 kB variant. For the second, a new circuit has one slot or as many as the circuit that it copies. For the third, the new tags give distinct inputs to the key derivation, and we take the keys to be distinct, as the format page does. This is not tested for the registry keys of this page. There are [fewer than $2^{13}$](../../code/short-proofs/proof-codecs-split-merge/limits.out) keys, so for random outputs two agree with probability below $2^{-231}$. The salt is two more words in the message of a transcript step, which Theorem 3 reads like any others. Lemma 3 and Theorem 4 use only clauses (B1) to (B4), and a circuit without the trapdoor branch meets (B4) in its first form.

The Claim and the cache lemma go up the graph of proofs, and each step uses the circuit's relation and what is known of its children's outputs. Each new circuit either has the relation of an original one or repeats its child's output. The slots that held caches still hold only circuits that output caches, and the other slots hold none. So every step of the induction is an old step or is trivial. The Claim covers the output of every circuit that is not a cache circuit, and so the proof that the validator demands, whether it comes from rl, mv or rz.

A circuit that repeats an output has the structure (S), with that as its application. The proof of Corollary 10 treats the inner objects as part of the input of the last masked step. It uses only that this input is valid unless an inner step fails, and never that an inner step is masked. In both registries the list of payments and the anchor still fix the released id and root, and the block proof is a function of its child and of independent salts. ∎

Theorem 9 is stated for the masked shape of the 81 kB variant, and Proposition B(i) of the coding page carries it to three levels with a clear last row. Both take $R=52$ rows, and our masked shapes have $R=50$ or 51, some with two levels. The proofs go through unchanged. Every such shape folds 64 rows at the first level, opens at most 63 columns there and has at most $2^{13}$ blocks, so the mask zone is laid out as before. The proofs use rows 0 to 15 and row 42, and a column of at most 55 words. The test that the masks' weights span the field now ranges over the first $4R$ words of a block, and its bound uses only the first 128. Everything after the first fold is a function of the masked row and the challenges, however many levels follow. So Theorem 9 holds for every masked shape in section 3.

We compute 102 and 93 kB for the thin registry in the 128 kB variant, and 69 and 56 kB in the 81 kB variant, assuming that its circuits, which are not laid out here, fit their tables. Its validator reads the matrices of 24 possible children in place of 15, at a cost that is not measured.

The release is an extra step just when the user is waiting. For the 128 kB variant, [our model](../../code/short-proofs/proof-codecs-split-merge/release_times.out) puts the proving before a user approves a payment at 0.6 of the original time, and the proving after it at 1.6 times. If the split merge is allowed the same wait after approval, the thin registry's lead over it falls to about 4 kB. Every hand-off costs a release as well, so [hired proving](../../goals.md#r4), [shared custody](../../goals.md#r12), and [outsourced](../../goals.md#r23) or [keyless](../../goals.md#r15) sync all pay for one, and a chain of proofs that are released and then lifted becomes twice as deep.

A proof in M reveals columns of its witness, so a stored one must be protected as carefully as the wallet's nullifier key. Under the proposition's hypotheses and with true randomness, the released bytes hide the witness for every hash. The inner steps' running time and failures, by contrast, are controlled only for an ideal hash, and a bound on their failures needs (C) for the circuits in M too. With (C) and a fresh uniform salt for each try, Theorem 2(c) of [the page on honest provers' failures](../systems/honest-prover-completeness.md) applies: the second transcript step is named by its key, every challenge of the proof follows from it, and the fold bars no challenge. A try stops with probability at most $2^{-63.9}$ on uniform challenges, so eight tries all stop with probability [below $2^{-503}$](../../code/short-proofs/proof-codecs-split-merge/limits.out) on every input, for almost every random function.

As [Tramèr, Boneh and Paterson](https://eprint.iacr.org/2020/220) demonstrate, proving time can leak secret data such as the amount of a payment. A wallet here should therefore release its proof at a fixed deadline.

Theorems 11 to 13 of the hiding page fall outside the proposition. Their assumption (D) requires that unmasked steps read none of the strings behind the seed, and M derives its salt from them. For the thin registry, the proposition also excludes the results on simulated proofs in [the page on twin circuits](../recursion/proof-cycle-twins.md), because the circuits without children are no longer masked.

## 3. Sizes and times

The table gives the mergeable proof and the block proof in kB. Apart from the two original variants, each figure is a padded length that about 99% of proofs fit, [computed](../../code/short-proofs/proof-codecs-split-merge/wire.out) from the exact distribution of the length. Means are 0.5 to 0.9 kB less. [Our prover](../../code/short-proofs/proof-codecs-split-merge/proofs) makes all these proofs but those of the thin registry, and [its lengths](../../code/short-proofs/proof-codecs-split-merge/proofs/lengths.out) follow the computed distributions. The column marked HL combines our changes with [committing one word per symbol](folded-row-per-level.md), in the form called HL there, and comes from that page's scripts. [Another page](plain-hash-calls.md) has sizes for unkeyed hash calls.

| | 128 kB variant | 81 kB variant | 81 kB variant with HL |
|-|-|-|-|
| Original | 127.9 / 107.5 | 80.9 / 59.8 | |
| Lemmas L1 to L4, same circuits | **122.95 / 100.75** | 79.5 / 57.4 | **70.0 / 48.8** |
| Split merge | **114.45 / 99.1** | | |
| Thin registry | 102.05 / 93.35 | 69.25 / 56.05 | 60.45 / 47.45 |

All rows model the hash as the original variants do, but the last two add inner steps in M, whose running time and failures are controlled only for an ideal hash (section 2). The 81 kB variant's new rows also use the test on short agreement sets or, with HL, Theorems H and L of the page on one word per symbol.

Every shape keeps 132 bits in each round, as [we compute](../../code/short-proofs/proof-codecs-split-merge/rounds.out). The bound for one proof is then about $Q\epsilon+\mathsf{u}Q^22^{-257}$, where $\mathsf{u}$ counts the values that each older query forbids a new digest to take. At $\mathsf{u}=2$ it [reaches $1/2$](../../code/short-proofs/folded-row-per-level/checks/word_coins.out) just above $2^{127.4}$ queries. A root over more than 64 strata needs $\mathsf{u}=3$, and the figure is then just above $2^{127.1}$. That is the case for wide merges and for shape M of the 128 kB variant. Both bounds reach $2^{-20}$ at $2^{112.0}$ queries. Theorem 9's bound on hiding, $\sqrt{16(n_0+1)2^{-256}}$ for one step of eight attempts, lies between $2^{-115.8}$ and $2^{-116.9}$ at the $n_0$ of [our shapes](../../code/short-proofs/proof-codecs-split-merge/shapes.txt).

[The prover's times](../../code/short-proofs/proof-codecs-split-merge/proofs/times.out) on one core of a Xeon Platinum 8488C come next, each as a ratio to the original variant's. Each figure is the mean of two series of medians, accurate to about 0.03, and counts encoding, decoding and retries. A wallet proves once before the user approves a payment and again after approval, and in the two original variants these two proofs take 1.36 s and 0.60 s combined.

| | Before approval | After approval | Together | Merge of two | Rerandomize and make a block proof | Verify |
|-|-|-|-|-|-|-|
| 128 kB, same circuits | 1.01 | 1.01 | 1.01 | 1.02 | 1.03 | 1.06 |
| 128 kB, split merge | 1.03 | 1.04 | 1.04 | 1.24 | 1.05 | 1.12 |
| 81 kB, same circuits | 1.00 | 1.01 | 1.00 | 1.01 | 0.98 | 1.06 |
| HL, same circuits | 1.01 | 1.02 | 1.02 | 1.02 | 1.03 | 1.08 |

**Time buys bytes too.** A slower prover can use a longer code and grind more, so a fair comparison holds the time fixed. In [a linear model of proving time](../../code/short-proofs/proof-codecs-split-merge/pairs.py), 1.25 and 1.5 times the time take the mean upload on the same circuits from 122.3 kB to 116.3 and 111.2, or from 79.0 kB to 73.9 and 71.3.

Settling for 128 bits per round in place of 132 would save 5.2 and 3.5 kB on the two proofs of the 128 kB variant, in the same model, and 2.0 and 1.4 kB in the 81 kB variant.

All these changes alter the circuits or their shapes, and so the digest that fixes them. On a running chain, cached and mergeable proofs would become invalid. The hypotheses (F), (Z), (S), (C) and, for seeded provers, (D) are about the new circuits and provers, and the Lean results on the original circuits do not cover them: Lean's model of the verifier has no groups, codec, or messages over 2,048 words.

## Related work

Most of the savings adapt known techniques. [Aumasson and Endignoux](https://eprint.iacr.org/2017/933) remove redundant siblings from the paths of a hash-based signature. [Chiesa, Ojha and Spooner](https://eprint.iacr.org/2019/1076) weigh such pruning, which saves bytes, against a tree cap, which saves constraints in a recursive verifier. Short challenges like those of Lemma L4 appear in Halo, by [Bowe, Grigg and Hopwood](https://eprint.iacr.org/2019/1021), which samples them as the low 128 bits of a field element. [Bünz, Chiesa, Mishra and Spooner](https://eprint.iacr.org/2020/499) obtain zero knowledge for a recursive proof from its last step, and Nova, by [Kothapalli, Setty and Tzialla](https://eprint.iacr.org/2021/370), adds it in a final proof.

The scripts and the runs are in [code/short-proofs/proof-codecs-split-merge](../../code/short-proofs/proof-codecs-split-merge).
