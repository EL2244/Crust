# An encrypted witness in the log shortens commitments

This page continues [closing a log of merged proofs](closing-merged-logs.md). There, anyone can merge hash-based proofs of payments off chain. Each proof leaves a few digests in a *log*, from which all challenges are derived, and a block carries one succinct *block proof* that some log passes. To prove supply integrity, meaning that no value is created, we rewind the attacker until every payment has a witness.

Rewinding has two costs. It is slow, so note commitments take 64 bytes to keep collisions beyond the extractor's reach. And its errors add up over a tree, so every merge declares the size of its subtree, up to a cap. A longer log can ease both, and it never reaches the chain: relays carry it and the block prover hashes it.

We let each spend carry its notes as an *encrypted witness*. The one-time key is known to the wallet alone, but the extractor in the proof can read it from the wallet's hash queries, which leaves only one payment to rewind. For about 1 kB more per payment, commitments shrink to 32 bytes and no sizes are declared. The bound on supply integrity is 116.7 bits at the same depth, where it was 116.2 (Theorem S1), under the assumptions of Section 4. The added fields hide the notes if the spend proof can be simulated, the hash and the keystream are pseudorandom, and the salt, key, slopes and search orders are independent, uniform and used for one search only (Proposition S2).

The results are for classical attackers and ideal oracles. The notation is that of [the closed log](closing-merged-logs.md) and of [merging and cutting proofs](../recursion/merging-cutting-proofs.md), which we call the merging page.

## 1. The construction

An extractor that could read witnesses from the attacker's oracle queries would be as fast as the attacker. [Fischlin](https://doi.org/10.1007/11535218_10)'s transform (CRYPTO 2005) suggests how to put them there.

The wallet encrypts its notes under a one-time key, and makes that key the value at 0 of a line with a random slope. One other point of the line says nothing about the key, and two reveal it. Now require the wallet to publish a point whose hash begins with 12 zero bits. It has to *grind*, trying about 4,096 points. The world sees only the winner, but the extractor sees the losers too. To deny it a second point, a prover must win at the first try, which has probability $2^{-12}$. With ten lines through the same key, that becomes $2^{-120}$.

**The construction.** Let $h$ be the fixed hash that circuits compute, and $\mathbb{F}=\mathrm{GF}(2^{256})$. The statement of the spend proof for a transaction $tx$ gains $C$, $kv$, $ct$ and points $`(j_i,\mathsf{v}_i)`$ with $j_i\ne 0$, for $i=1,\ldots,\tau$. The witness gains a salt, a key $\mathsf{k}\in\mathbb{F}$ and slopes $`\mathsf{m}=(\mathsf{m}_1,\ldots,\mathsf{m}_{\tau})\in\mathbb{F}^{\tau}`$, with

```math
C=h(\text{salt},\mathsf{k},\mathsf{m}),\qquad kv=h(\mathsf{k}),\qquad\mathsf{v}_i=\mathsf{k}+j_i\mathsf{m}_i,\qquad ct=\mathsf{e}+\mathrm{str}(\mathsf{k}).
```

Here $\mathsf{e}$ lists the input notes and the preimages of the output commitments, without Merkle paths. For supply integrity, the keystream $\mathrm{str}$ may be any function whose time is counted below.

Chk, the test that a log must pass, now also checks that each *ground query* $`(tx,C,i,j_i,\mathsf{v}_i)`$ to the log's hash has an answer with $b_0$ leading zeros. These queries carry their own tag, and an $id$ that names $b_0$, $\tau$ and the ledger. An uncut slot still holds one merge proof, one whole payment or nothing. The verifier reads no declared size or height, and allows at most $\Delta$ merge proofs on any uncut path. Note commitments $cm$ and the empty leaf of their tree are truncated to the *short* length of nullifiers, while inner nodes keep their full length.

**The key reader** takes each query $(tx,C,i,j,\mathsf{v})$ of the run with $j\ne j_i$, and draws the line through $(j,\mathsf{v})$ and $`(j_i,\mathsf{v}_i)`$. It returns the first value at 0 that hashes to $kv$. Each $tx$ occurs once in the ledger, so in a run of $Q$ queries the readers test at most $Q$ values in all. The run's time $T$ includes them. It also includes, for each $tx$, one evaluation of $\mathrm{str}$ and one test of the decrypted notes against the relation and the note tree.

## 2. Supply integrity

In the game $\mathsf{O}[G]$, the validator checks logs directly, with a random oracle $G$ as their hash. Sup is the event that the attacker shows unspent notes worth more than the pool. The *work factor* $W$ of $h$ says that our collision finders succeed with probability at most their mean time over $W$, and $W_0$ does the same for short collisions, across all tags. Extraction along one path of the log has error $`\mathcal{E}_{\mathrm{path}}`$, which includes full-length collisions in what it extracts. It spends mean times $T_N$ on merge proofs and $T_L$ on wallet proofs.

**Theorem S1 (supply integrity with short commitments).** Take the assumptions of Theorem 2 of the closed log, and let the extended spend proof meet (L), the hypothesis that witnesses decode from opened columns. In $\mathsf{O}[G]$,

```math
\Pr[\mathrm{Sup}]\le\frac{T}{W_0}+Q\,2^{-b_0\tau}+\mathcal{E}_{\mathrm{path}}+\frac{T+QT+2T_N+2T_L}{W}.
```

The terms in $T_N$ and $T_L$ may join the per-query charge $\Lambda$ inside $`\mathcal{E}_{\mathrm{path}}`$, before its maximum is taken. The bound on theft, Theorem 2(b) there, still holds.

The short hash now faces only the time $T$. All the time spent on rewinding is set against the full-length hash.

*Proof.* Call $tx$ *sound* if the key reader returns some $\mathsf{k}'$ and $ct-\mathrm{str}(\mathsf{k}')$ meets the spend relation, where in place of a Merkle path we ask that each input's commitment be the entry at its index in the true tree of the spend's root $`rt^{*}`$. If all transactions are sound, the proof of Lemma 6 of [the ledger theorem](ledger-theorem-no-oracle.md) turns Sup into a short collision inside the run. That is the first term.

Otherwise, cut the log down to the path above the first unsound $tx$, and extract its spend witness. If the reader returned $\mathsf{k}'\ne\mathsf{k}$, the two collide at $kv$. If it returned $\mathsf{k}$, then only the condition on the tree can have failed, and the witness's Merkle path collides with the true tree at a full-length node. These cases, and failed extraction, cost $`\mathcal{E}_{\mathrm{path}}`$. So suppose that the reader returned nothing.

We need the lines to be fixed before the prover starts to grind. Let $s$ range over the moments at which the first ground query with some pair $(tx,C)$ awaits its answer. Give $s$ a *tape* of independent reruns from there. If a rerun's first unsound spend has this pair, follow it by extraction, and if that gives a valid witness, call its preimage of $C$ the rerun's *value*. The entries are distributed as the main run with its extraction, given $s$, wherever the spend proof's own queries lie.

A finder whose main run has a value reads the tape at the corresponding $s$ up to the first value. If the two differ, they collide at $C$. A run passes at most $Q$ such moments and extracts for only one pair. So by Lemma 3 of the merging page, the tapes add $QT+T_N+T_L$ to the finder's mean time of $T+T_N+T_L$. That is the last term.

If the values agree, $(\mathsf{k},\mathsf{m})$ is fixed by $s$ and the tape. Call a query with this pair *true* if $`\mathsf{v}=\mathsf{k}+j\mathsf{m}_i`$. The published points give true queries, and no $i$ has a second one, or the reader would have returned a key. So for every $i$, the first true query had $b_0$ leading zeros. These answers are uniform given $s$ and the tape, so this has probability at most $2^{-b_0\tau}$. Summing over $s$ gives the second term.

In the proof for theft, the object cut down to one path has its paths inside those of an accepted object, so the verifier's cap gives the bound $\Delta$ that declared heights gave before. The proof also gains one case. Two notes shown in the run may collide at $cm$, and its term $T/W_0$ covers that short collision too. ∎

**Why some rewinding stays (sketch).** Suppose that in some round, a prover who knew the challenge in advance could pass without a witness. Proposition 1 of [the ledger theorem](ledger-theorem-no-oracle.md) describes a hypothetical prover, handed the inverse of an ideal digest, that picks its message after seeing the challenge and then opens its digest to it. While the oracle's answers stay fixed, it shows only one opening of each digest. So a black-box reduction to collisions has to redraw them.

## 3. Hiding

For each line, the wallet tries the nonzero $j$ in a random order of its own, and it gives up if some line has no winner. Consider an observer that chooses, for one payment, a statement $`(tx,rt^{*})`$ with notes $\mathsf{e}$ and paths that fit it, and then sees the stub and body of the spend proof and the fields $C$, $kv$, $ct$ and points made from them. Two lists of notes that fit one $tx$ would collide at a nullifier or a commitment, so we compare this view with a simulated one, in which $G$ is programmed. We use the hypotheses (Z1) to (Z3) of [the ledger theorem](ledger-theorem-no-oracle.md), now for the spend proof. To fit Lemma 7 there, that proof salts its columns and hashes a fresh nonce into $d_1$ at each grinding try, like the closed log's approvals. Its salts and later nonces are independent of the witness and of all other randomness, and (Z1) must cover its clear parts too. We add two hypotheses for programs of time $T$.

- **(H1)** For a uniform secret salt and a chosen string $x$, the value $h(\text{salt},x)$ can be told from uniform with advantage at most $\gamma_C$.
- **(H2)** For a uniform secret $\mathsf{k}$, the pair $(h(\mathsf{k}),\mathrm{str}(\mathsf{k}))$ can be told from uniform with advantage at most $\gamma_{\mathsf{k}}$.

With a salt of 32 bytes, both have the generic value $T2^{-256}$, or $2^{-128}$ if that is larger.

**Proposition S2 (hiding).** Let $h$ have 512 output bits, let links have 256 bits and the spend proof at most $\tau$ rounds, let the salt, $\mathsf{k}$, $\mathsf{m}$ and the orders of the $j$ be independent, uniform and used once, let $G$ be a random oracle with $Q$ queries, and let $T$ cover the whole run, wallet included, and one key reader. The observer has advantage at most $\zeta+\gamma_C+2\gamma_{\mathsf{k}}+(\tau Q+1)2^{-256}$ in telling its view from one that is made from $`(tx,rt^{*})`$ and the length of $\mathsf{e}$ alone. Here $\zeta$ is the loss of Lemma 7 there, for one spend proof.

*Proof.* Simulate the spend proof, at a cost of $\zeta$. In a log, the queries after the first hold a link and not $d_1$. So the simulator also stops if a link that it draws for a passing answer occurs in an earlier query, which costs at most $(\tau-1)Q2^{-256}$. The salt is now used only in $C$, so by (H1) we may replace $C$ by a uniform string.

Next change how the points are made. For each $i$, the published index is the first in a random order whose answer has $b_0$ leading zeros. If no ground query on a line was asked before the wallet's search, then given success this index is uniform among the nonzero ones, and $`\mathsf{v}_i=\mathsf{k}+j_i\mathsf{m}_i`$ is uniform and independent of $\mathsf{k}$ and $j_i$. So draw whether the search succeeds, then uniform $`(j_i,\mathsf{v}_i)`$, program the $\tau$ winning answers, and ask nothing else. Put $`\mathsf{m}_i=(\mathsf{v}_i-\mathsf{k})/j_i`$. The two games agree until the observer asks a query $(tx,C,i,j,\mathsf{k}+j\mathsf{m}_i)$ that is not a published one, or had asked a query with this $C$ before the search. The uniform $C$ has 512 bits, so the second event has probability below $Q2^{-256}$.

In the new game, an unpublished query on a line makes the key reader return a preimage of $kv$. This is an event that a program of time $T$ can test, given only $kv$ and $\mathrm{str}(\mathsf{k})$. For a uniform $kv$ of 512 bits, a preimage among the $2^{256}$ keys exists with probability at most $2^{-256}$. So by (H2) the event has probability at most $\gamma_{\mathsf{k}}+2^{-256}$. A second use of (H2) makes $kv$ and $ct$ uniform. ∎

The spend proof in Appendix A of the merging page has 65,536 columns. With 32-byte salts and nonces, the term of $\zeta$ for its salted columns has the generic value $(2^{16}2^{-256})^{1/2}=2^{-120}$ up to $T=2^{120}$, and each grinding try of the first round adds about $T2^{-256}$. With at most $2^{20}$ such tries, the whole bound is about $2^{-119}$ at $T=2^{116}$. For $N$ payments the losses add up. Relays can store $ct$ forever, so the notes in it stay private only as long as the 256-bit key does.

A spend is proved again when its root ages, and a second point on any line would give everyone the key. So the wallet must either reuse $C$, $kv$, $ct$ and the points byte for byte, or take a fresh salt, key and slopes for each search. It should derive these, and the orders of the $j$, from a secret together with $id$, its program, $tx$, $\mathsf{e}$, a count of failed searches and any fresh random bits.

Proposition S2 extends to reused fields and to derived values. For several proofs over the same fields, each on fresh randomness, we simulate them all. Then $\zeta$ is the loss for that many proofs, and each pays the term for links. If the derivation is pseudorandom, under a secret that stays hidden and has no other use, we first replace its outputs by uniform ones. That adds its advantage, with the generic value above for a 32-byte secret. Equal inputs then repeat the same search, and the count lets a new search follow a failed one.

## 4. What the bytes buy

**The price.** Take $b_0=12$, $\tau=10$ and 2-byte $j_i$, for which a search fails with probability about $10^{-6}$. Two 64-byte hashes and ten 34-byte points add 468 bytes to the log, and $ct$ adds 492 bytes for the closed log's example ledger. The wallet makes about 41,000 queries, beside the 1.2 million that its spend proof already grinds. Chk makes 10 more queries.

The spend circuit grows from 108 to 116 calls of $h$, and gains the products $`j_i\mathsf{m}_i`$. These are 16 conditional additions per line, or 40,960 AND gates in all, about as many as in two calls. [We count](../../code/systems/closing-merged-logs/relation_sizes.py) all this against the 304 calls that the spend proof's parameters allow.

**The bits.** The table gives $\log_2T$, rounded down, at which the bound on supply integrity reaches 1/2, for $Q=T$, $W=2^{255}$ and $W_0=2^{127.5}$. The bound is for the closed ledger, which we reach as in the main theorem of the closed log. That adds the block proof's error $`\kappa^{*}`$ at $T$ queries, and needs the *hand-off*, the heuristic step from the log's real hash to $G$, for each row's Chk and spend circuit. The queries that the key reader sees are then those of the machine that the hand-off supplies. The table also rests on the two inputs in Section 5 of [the closed log](closing-merged-logs.md): a block proof with round error $2^{-132}$ and a reader as fast as stated there, for that row's Chk and caps, and constraints for the spend, here the extended one, within the sizes stated there.

| | Commitments, bytes | Bits |
| --- | --- | --- |
| Declared sizes, up to 8,190 slots and 64 levels | 64 | 116.2 |
| The same | 32 | 55.5 |
| Nothing declared, $\Delta=2^{26}$ slots | 64 | 85.9 |
| Encrypted witness, depth $\Delta=65$ | 32 | 116.7 |
| Encrypted witness, depth $\Delta=4{,}096$ | 32 | 112.6 |

We compute [the first three rows](../../code/systems/closing-merged-logs/supply_theft_bits.py) from Theorem 2 of the closed log. With nothing declared, $\Delta$ must bound all the uncut merge slots at or below any one slot, over the whole ledger. From $\Delta=2^{13}$ to $2^{46}$, the bound then loses about two bits each time $\Delta$ doubles. With the encrypted witness, $\Delta$ bounds only a depth. [The last two rows](../../code/systems/closing-merged-logs-bytes/escrow_bits.py) evaluate Theorem S1, and let the key reader double the time of a run.

The bits for theft also fall as $\Delta$ grows. At the depths of the last two rows, with the values in Section 5 of the closed log, Theorem 2(b) there [gives](../../code/systems/closing-merged-logs/supply_theft_bits.py) 117.3 and 112.3 bits. Supply integrity and theft [together](../../code/systems/closing-merged-logs-bytes/escrow_bits.out) have 116.3 and 111.6, where the closed log's joint bound gives 115.9.

[A simulation](../../code/systems/closing-merged-logs-bytes/README.md) over a small field runs the key reader against cheating provers, and agrees with the bound.

**Related work.** [Kondi and shelat](https://eprint.iacr.org/2022/393) speed up Fischlin's transform and randomize its search. Closest to this page, [Ganesh et al.](https://eprint.iacr.org/2022/1618) extract from SNARKs without rewinding by forcing evaluations of a committed polynomial, with their opening proofs, through the oracle. Within that framework, [Badertscher et al.](https://eprint.iacr.org/2024/1549) (Section 5.2) encrypt the witness under a fresh key and put shares of the key in the polynomial. [Kosba et al.](https://eprint.iacr.org/2015/1093) follow an older route, and encrypt the witness under a public key in the reference string. [Another of our extractors](../recursion/keeled-escrow-nodes.md) reads a one-time key from hashed shares. [The ladder extractor](../recursion/uncapped-merge-ladder.md) drops declared sizes with no encryption, and keeps long commitments. For merges of two, its bound for the proof system gives 112.9 bits at $\Delta=2^{26}$ and 110.6 at $2^{64}$.
