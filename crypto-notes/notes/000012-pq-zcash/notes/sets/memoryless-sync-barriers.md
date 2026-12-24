# What a stateless wallet must read and reveal to sync

A wallet that comes back online must learn which of its notes have been spent. If validators [prune old nullifiers](../../05-sets.md), a spend also needs evidence that its note is absent from the pruned history. The natural way to get both is to ask a server about each note. What does that give away, and what does it cost to give away nothing?

We ask this for a *stateless wallet*, whose files are only a cache and may be lost, rolled back or copied. Such a wallet cannot know what its other copies have shown. Suppose that a copy on a phone broadcasts a payment from notes 1 and 2, while a copy on a laptop broadcasts one from notes 1 and 3. The laptop's payment is mined and the phone's is dropped. Note 2 is still unspent, so the laptop later asks a server about its nullifier. But the server saw that value in the dropped payment, which shared the nullifier of note 1 with the mined one. It has linked its client to a payment on the chain.

We explore two ways out, which are to ask nothing and to hide the question.

- **Part I** shows, in a general model of lookups, that this link arises whenever the reads of routine sync name a value that a payment can show, even if nullifiers change with time (Theorem S). In a statistical model, the mere volume of short reads leaks too (Proposition F). We then design, on paper, a scheme in which the wallet downloads whole lists of short fingerprints. If it also scans for incoming notes by itself, its routine traffic is independent of its secrets (Theorem W). The lists cost about 12 bytes for each two-input payment on the chain, against the 1,784 that our wallet reads anyway for that scan. Spending an old note takes a recursive proof, whose security we assume. Every payment has room to verify such proofs, whatever the age of its notes, and this makes its circuit about five times as large.
- **Part II** hides the question. A wallet that hides it statistically from colluding servers, and rarely errs, must download about a bit or more for each of the other entries in the table (Theorem 1). We sketch how to read less with private information retrieval (PIR), from servers that do not collude or under LWE, without leaking through failures (Theorem 2).
- **Part III** counts the reads that it costs to *heal*, that is, to let a retry show nullifiers that cannot be linked to the exposed ones.
- **Part IV** sketches the leaks that the format of a transaction forces, and **Part V** lists those that our security games allow.

The security arguments for our constructions treat classical attackers. [Our programs](../../code/sets/memoryless-sync-barriers) compute the figures.

## Part I: sync under pruning

### 1. Sessions, and what their volume reveals

Our ledger is [the cell design](../systems/cell-design.md), which builds a transaction from $m$ identical *cells* and some *transparent* (public) inputs and outputs $X$. A cell holds two *actions*, and an action spends one note and makes one. Rules with names such as C2 and S1 are those of [the cell specification](../systems/cell-specification.md). A wallet's *host* is the computer that syncs and lays out payments, with the algorithm Build. Its *device* holds the seed and approves them.

A *version* is one proved instance of a payment. It names an *anchor*, the height $h$ whose note tree its proof uses; the context $\mathrm{ctx}(h)$ holds that tree's root and the price that sets fees. By rule C2, $h$ is a multiple of 8 and the version can be mined from 11 to 64 blocks later. Consensus then *files* its nullifiers, which means that it stores them as spent. An *epoch* is $E = 4{,}096$ blocks, and a block is final at depth $\mathrm{fin} = 128$.

A *session* of sync runs on the wallet's keys, fresh randomness and a chain with tip $b$. The cache is computed from the keys and the chain up to some height $a$, and **the adversary chooses $a$**. This models the oracles of the game $G^+$ in Section 8 of the specification. Rollback lowers $a$, Restore resets it to the *birthday* from which the wallet scans, and Clone runs copies at any heights side by side. The adversary may also Feed a host any valid chain, Drop released versions and Reveal keys.

We aim for the leakage that this game allows, which we call **L0**. In short, it is $(m, X, h)$ and the time for each version; which shown values are equal; whether operations succeed on the chain that was fed; and the time, $a$, $b$, read level and *setting* (the wallet's fixed options) of each session. A stateless wallet that asks about its notes in the clear has the larger leakage **L1**. This adds the number of notes, the range read for each, links to unmined versions, and spends inside a range that is read.

The *read level* says how much of every cell the wallet reads to find its incoming notes. It may read whole bodies, or the *stream* of nullifiers, commitments and ciphertexts, or the stream with digests in place of ciphertexts. Each of these already tells it a great deal.

**Lemma I (status and paths ride on the stream).** Assume collision resistance. Let a wallet read the blocks in $(a, b]$ at any level, with the note tree's frontier at $a$ and $\mathrm{ctx}(h)$ for $h \in (a - 64, b]$. Let it request these as a function of $(a, b)$, and check them against $\mathrm{root}(a)$ and the headers. Then, with no further message, it learns exactly which of its notes were spent in $(a, b]$, and the path of every detected note born there. Whether it accepts the data depends on public data alone.

*Proof.* Every level holds each transaction's size, anchor, nullifiers and commitments, and each shielded coinbase output, all bound to the header by the digest $\mathrm{cs}$ of rule C0. The note tree's leaves depend on these and on the fee, which follows from the size and the price at the anchor. Hashing a block's leaves gives its root and the paths inside it, and the rest of the tree is a function of the frontier and the block roots. An omitted or changed field fails the check of $\mathrm{cs}$, whatever the keys are. ∎

The lemma does not cover rows fetched privately, since a server can corrupt chosen rows and watch for a failure (Part II, Section 3, and Proposition 18 of [the barriers for stateless wallets](../wallets/memoryless-wallet-barriers.md)).

#### Floods

What the lemma does not supply is evidence of absence from pruned history. Suppose that the wallet fetches it with one perfectly private query per note. A payer can send *dust*, a thousand tiny payments, to an address, and watch for the session that grows by a thousand queries. The obvious defense is to pad. In a statistical model with small errors, some padding is unavoidable: a volume that is the same for no notes as for $M$ is at least $M$ bits, or of the order of the number of entries in the table.

**The flood model** is the game of Section 2 of [the barriers on healing](healing-exposed-nullifiers.md), for one period. Its letters are local. Fix $(a, b)$, the read level, the setting, and one committed table of $n$ entries filed above $a$. A payer makes $M$ payments below $a$. In world $X(m)$, $m \le M$ of them go to the wallet and the rest go to another.

- The *key side* is the wallet, with every party that holds its keys. The *data side* is all the servers, pooled, with the table. Given the public context, it holds nothing that depends on the wallet's secrets, so the payer is not part of it.
- Given the public context, the $n$ entries are drawn independently from one distribution, independently of the wallet's secrets. The wallet's notes are independent too, and the entry that each would file has that same distribution. So PRFs are modeled as random tables; Lemma 2 of that page gives the error terms for seeds and for real chains.
- In a session, the transcript so far fixes who sends the next bit and when the session ends, and timing carries nothing. Its *volume* $(U, D)$ is the number of bits sent up and down, counting headers, digests and hints on the table.
- The session ends with a verdict on each of the $m$ notes, and *clears* those that it finds unspent. In $X(m)$, a note fails to be cleared with probability at most $\varepsilon$. A note whose entry is planted at a uniform place in the table is cleared with probability at most $\eta$.

For integers $u \ge 0$ and $d \ge 1$, let $\pi_m$ be the probability in $X(m)$ that $U \le u$ and $D \le d$.

**Proposition F (floods).** In the flood model, let $`0 < \theta < 1`$ and $c = (\theta \ln \theta - \theta + 1)/\ln 2$.

(a) If $r = \pi_M - \varepsilon - \eta/\theta > 0$, then $`u \ge M\,(r \log_2(c r n/d) - 2)`$.

(b) If the distributions of the volume in $X(0)$ and $X(M)$ are $\delta$-close, then (a) holds with $r = \pi_0 - \delta - \varepsilon - \eta/\theta$. If moreover $\pi_0 - \delta - \varepsilon - 2\eta \ge 1/2$, then $u \ge M$ or $d > n/579$.

(c) If $`u < M`$ and $d \le n/579$, a payer who sees the volume of one of the wallet's sessions tells $X(0)$ from $X(M)$ with advantage greater than $\pi_0 - 1/2 - \varepsilon - 2\eta$. That is, it tests whether the address that it paid is the wallet's.

*Proof.* (a) Stop the session for $M$ notes where a side would send bit $u + 1$ or $d + 1$, and in that case clear nothing. Both sides see the stop. The new protocol sends at most $u$ and $d$ bits and clears each note in $X(M)$ with probability at least $\pi_M - \varepsilon$, and $\eta$ does not grow. Apply Corollary 1(b) of [the barriers on healing](healing-exposed-nullifiers.md) to $M$ notes, with $N = n$ and $T = 1$, where its hypothesis of healing is trivial. It gives $`u + M \ge M\,(r \log_2(c r n/d) - 1)`$.

(b) We have $\pi_M \ge \pi_0 - \delta$, and the corollary needs only a lower bound on the probability of clearing. At $\theta = 1/2$ we have $c > 0.2213$. Then $r \ge 1/2$ and $d \le n/579$ give $c r n/d \ge 64$, so $r \log_2(c r n/d) \ge 3$.

(c) By the same count, $`\pi_M - \varepsilon - 2\eta < 1/2`$. The payer tests whether $U \le u$ and $D \le d$. ∎

The payer chooses $M$. Once $M \ge n/579$, the last claim of (b) gives $u + d \ge n/579$, so volume that hides every count is of order $n$. Theorem 10 of [keyless message detection](../delivery/keyless-message-detection.md) is the analogous bound for finding incoming notes.

The constants confine the proposition to very short sessions. Since $`c < 1/\ln 2`$ and $r \le 1$, part (a) is void once $d \ge 0.37\,n$, and so for any wallet that reads the stream, with its 256 bits per nullifier. At 100 two-input transactions per second a block of 75 seconds files 15,000 entries, so [headers of 1.5 kB alone](../../code/sets/memoryless-sync-barriers/forward_tags.py) are 0.8 bits per entry, and $n/579$ is 26 bits per block. At 50,000 per second, $n/579$ is 1.6 kB per block, just over a header.

Nothing is asked of the contents of the messages, so the model covers reads by bucket, and PIR with any number of servers. It does not cover a seed that reaches the data side, even encrypted, or notes whose entries are dependent, as when one entry stands for a whole account. Nor does it cover sessions that cannot be attributed, or wallets that leave some notes unchecked, as rule P3 of Part II does.

### 2. Reads in the clear link sessions to payments

Could a cleverer schedule of nullifiers make reads in the clear safe? A wallet might, say, ask about a value only once no version that shows it can still be mined. That avoids one link, but not the race of our opening example, where the value was shown by a payment that this copy of the wallet never knew of. To cover every schedule, we keep only which values a payment shows, which are filed and which are read.

**The lookup model.** The model and the theorem are those of Section 8.1 of [static nullifiers with public exclusion](static-nullifier-exclusion.md), which states them in full. Fix a note, and count heights in steps of the anchor grid. A *point* is a pair of a note's key and a PRF input, and the values at distinct points are independent and uniform. A version anchored at $h$ can be mined in $(h, h + \mathrm{lf}]$, where $\mathrm{lf}$ is its life. It *shows* the set $\mathrm{Sh}(h)$ of points whose values can be derived from it, for each note that it spends. If it is mined at $t$, consensus files a finite set $\mathrm{Fl}(h, t) \subseteq \mathrm{Sh}(h)$. Evidence for anchor $h$ is any of the scheme's *admissible* sets $R$ of points looked up since the note's birth. A checkpoint, a child proof or a server's proof counts as the reads under it. All these sets depend only on heights. We make three hypotheses.

- *Soundness.* If a version anchored at $h_1$ is mined at $t_1 \le h_2 + \mathrm{lf}$, then $\mathrm{Fl}(h_1, t_1)$ meets $R \cup \mathrm{Sh}(h_2)$ for every $R$ admissible at $h_2$. So a second spend must either look up or show something that the first one filed.
- *Background reads in the clear.* The wallet is stateless, and reads for every note that is unspent on the chain fed to it. Which points it reads, and whether it releases a version on request, depend only on heights, the adversary's schedule of sessions and fresh randomness. It makes these reads during sync, with no request to spend, and they supply all of its evidence; reads made at the time of a spend are outside the model. To read a point it sends the input and a public function of the value. Apart from the versions that it releases, nothing that it sends depends on a value before it reads that point.
- *No pause.* Fix a delay $`\mathrm{dl} < \mathrm{lf}`$. For every $h$, under some schedule and with positive probability, the points read by tip $h + \mathrm{dl}$ contain a set admissible at $h$, and the wallet then releases a version with anchor $h$ on request.

For a shown point $x$, let $\omega(x)$ be the last anchor that shows it. A *read of $x$ by $g$* is a schedule under which a host reads $x$ by tip $g + \mathrm{dl}$ with some probability $p > 0$. Given that read, an independent value matches what was sent with some probability $\varepsilon$. Let $\rho(x)$ be the least $g$ for which there is a read of $x$ by $g$. Both $\omega(x)$ and $\rho(x)$ may be infinite. Let $f$ be the depth to which the adversary can show a host a valid fork of its own: 0 for a miner with a server, and up to $\mathrm{fin}$ under Feed. Put $\Lambda = \mathrm{lf} - \mathrm{dl} + f$, which we take to be at least 2 steps. In the cell design a version is released 10 to 17 blocks above its anchor. That leaves 47 to 54 blocks plus $f$, so at least 5 whole steps of 8.

To *link* a session is to win the game of that section. Two accounts hold notes of equal births and get the same requests. The adversary serves one host of the first account, which is restored from the seed, gets no request and shares no randomness with other hosts. Other hosts release the versions, which are handed over in a hidden order, and the adversary must tell which account's came first. Advantages are conditioned on the releases. A *delaying* adversary also chooses the legal height at which the versions are mined, and forks to depth $f$.

**Theorem S (background reads link).** In the lookup model:

(a) Take a shown $x$ and a read of $x$ by some $`g < \omega(x) + \Lambda`$. A delaying adversary links a session to a mined version with advantage $p(1 - \varepsilon)$, with no drop and no retry.

(b) If there is no such read, every mined version files either a point that is never read and is shown at unboundedly late anchors, or two points $x^{\ast} \ne x'$ with $\rho(x^{\ast})$ finite, $\rho(x^{\ast}) - 1 \ge \omega(x^{\ast}) + \Lambda - 1$ and $x' \in \mathrm{Sh}(\rho(x^{\ast}) - 1)$.

(c) Let each account release versions $V_1$ and $V_2$ at anchor $h$, where $V_1$ spends notes $n_1$ and $n_2$, and $V_2$ spends $n_1$ but not $n_2$. Take a point $x \in \mathrm{Sh}(h)$ of $n_2$, and a read of $x$ by any $g$. Let $V_2$ be mined, let $n_2$ stay unspent up to tip $g + \mathrm{dl}$, and let the chain be independent of the hidden order and of the values of $n_2$ and its counterpart in the other account. Then a server and an observer of the mempool link a session to $V_2$ with advantage $p(1 - \varepsilon)$. This needs no help from miners, however deep the wallet waits before it trusts a note's status.

(d) If no shown point has finite $\rho$, every mined version is in the first case of (b).

(e) Let each account release $V_1$ at anchor $h_1$, which is dropped, and $V_2$ on the same note, which is mined, at an anchor $h_2$ with $\mathrm{Sh}(h_1) \cap \mathrm{Sh}(h_2) \ne \emptyset$. Take $x \in \mathrm{Sh}(h_1)$ and a read of $x$ by some $`g < h_2 + \Lambda`$. A delaying adversary links a session to $V_2$ with advantage $p(1 - \varepsilon)$. Under the hypothesis of (b), such $h_2$, $x$ and $g$ exist for every $h_1$ that shows a point with finite $\rho$.

This is Theorem 5 of that page, where it is proved; it writes $\ell$, $\theta$, $\phi$, $o$ and $r$ for our $\mathrm{lf}$, $\mathrm{dl}$, $f$, $\omega$ and $\rho$. Parts (a), (c) and (e) use one test. A restored host does not know what another copy has shown, so on a chain where the note is unspent it reads $x$, and the server compares what it sent with the shown value.

So a wallet that reads early is linked by (a). A scheme that reads late must, by (b), file a second value that is still shown at the end of the wait, or else one that keeps recurring. Reading late does not help after a drop (e), or in the race (c) if a version can spend two notes. A scheme escapes all three only if it never reads a shown point, and then by (d) the note has a static nullifier, in the weak sense that a filed value recurs at unboundedly late anchors.

Case (a) occurs in one of our own schemes. Run [flat evolving tags](flat-evolving-tags.md), with one table per epoch, and take away the wallet state on which it relies. [We compute](../../code/sets/static-nullifier-exclusion/lookup_barriers.py) that at its default grid and margins, a version mined 145 blocks after its anchor can show a tag that has already been read. With a grid of 1 and no margins, 2 blocks suffice, which is the legal minimum.

A retry that spends all the unspent inputs again avoids (c), as under rule Y2 when they fit and nothing is waived, but only while the wallet's log of payments survives. A restore, a clone with another request, or a co-payer who aborts brings the race back. A scheme can also give up the hypothesis of no pause, and let no host release a version at the $\Lambda$ anchors between a point's last showing and its first read. Then no read is early enough for (a), and no anchor in the wait needs the second value of (b). The race (c) remains, and so does (e) if an anchor that shows the point also shows one in common with an anchor after the pause.

The theorem concerns stateless wallets, in designs that want [reads independent of secrets](../../goals.md#z24) and [safe after a restore or a clone](../../goals.md#r44). Three routes lie outside its model. A wallet can leave the reads until it spends; in Section 5 of the cell specification, they are made only once it has handed over the whole transaction. It can use PIR, and react to failures independently of the index (Part II, Section 3). Or it can read nothing that depends on a note, which is the route that we take now.

### 3. Forward tags

The scheme FT is a design on paper, with a [toy model of its rules and an implementation of its lists](../../code/sets/memoryless-sync-barriers/epoch-filter). A note has one *tag* $\tau_y$ for each epoch $y$. A version anchored in epoch $e$ shows $\tau_e$ and the *forward tag* $`\tau_{e+1}`$, like the pairs of evolving nullifiers that [Bowe and Miers](https://eprint.iacr.org/2025/2031) propose. Anchors two epochs apart share no tag, so a retry that waits that long heals.

When an epoch closes, validators sort short fingerprints of its tags into a Merkle tree, keep a digest called its *record*, and forget the tags. The record $U(y)$ covers the versions anchored in epoch $y$. For even $y$, the record $P(y)$ covers those anchored in $y - 1$ or $y$. All of them show $\tau_y$, so one lookup clears two epochs.

Take a note born in epoch 3 and spent in epoch 9, where it shows $\tau_9$ and $`\tau_{10}`$. Another spend anchored in epoch 8, 9 or 10 would share one of these tags, and validators still hold them. For epochs 3 to 7, the spender proves in zero knowledge that $\tau_4$ is absent from $P(4)$, $\tau_6$ from $P(6)$ and $\tau_7$ from $U(7)$. A few such reads fit *inline*, in the cell's own circuit. An older note *imports* a hidden child proof of the rest.

Fingerprints can be short because a collision never lets a spent note through: it only stops an unspent one. To keep anyone from aiming such a collision, fingerprints are salted with the hash of the block that closes the record.

#### Schedule and parameters

From here on, heights count blocks, $\mathrm{lf} = 64$, and $e(h)$ is the epoch of $h$. The records of epoch $y$ close at height $\mathrm{cl}(y)$, are added to a tree $Y$ of all records at $\mathrm{ad}(y)$, and are read from $\mathrm{rd}(y)$ on:

```math
\mathrm{cl}(y) = (y+1)E + \mathrm{lf} - 1, \qquad \mathrm{ad}(y) = (y+1)E + 1{,}535, \qquad \mathrm{rd}(y) = (y+1)E + 3{,}072.
```

A schedule must have $\mathrm{lf} \le E$, $\mathrm{cl}(y) + \mathrm{fin} \le \mathrm{ad}(y)$ and $\mathrm{ad}(y) + \mathrm{fin} \le \mathrm{rd}(y) \le (y+2)E$. A record's tree is ternary, of depth $D_p$, and each leaf adds seven fingerprints. With at most $B_c$ cells per block, the *capacity rule* is $`2 B_c (2E + \mathrm{lf}) < 7 \cdot 3^{D_p}`$. Depth 16 allows $B_c \le 18{,}248$, which is 2.4 times the load at 100 cells per second.

From Section 2 of [the registry specification](../systems/registry-specification.md) we take the hashes $\mathrm{B2}$ and $G$, computed outside the circuit, and $`\mathsf{h}_t(k; m)`$, one compression of 96 bytes to 32 under a tweak $t$. Each epoch has a *parameter digest*

```math
\mathrm{wd}(y) = \mathrm{B2}(\texttt{wd};\ \mathrm{net}, y, E, \mathrm{lf}, \mathrm{ad}, \mathrm{rd}, w, D_p, \mathrm{subtags}, \mathrm{ty}).
```

Here $2^{-w}$ is the target rate of false matches, with $w = 48$ by default. The epoch's *type* $\mathrm{ty}(y)$ fixes the fingerprint as a function of the tag, the salt and the length alone. It also fixes the subtags of the tweaks and $D_p$. In every type, a leaf lists eight consecutive fingerprints and trees are built from $\mathsf{h}$.

#### Rules

These rules amend Sections 2 to 7 of the cell specification, and replace its set of nullifiers, XB. The hashes $`H_{\mathrm{tau}}`$, $`H_{\mathrm{rec}}`$, $`H_{\mathrm{yr}}`$ and $`H_{\mathrm{ch}}`$ are new domains, $x_i$ is the statement of cell $i$, and brackets list 64-bit words.

**Tags.** The specification's nullifier becomes a secret $\mathrm{mk}$ in the witness, and $`\tau_y = H_{\mathrm{tau}}(\mathrm{mk} \Vert \mathrm{wd}(y))`$. With $e = e(h)$, an action shows $\mathrm{nf} = \tau_e$ and $`\mathrm{fw} = \tau_{e+1}`$. The first takes the nullifier's place: it is signed, and rule O commits the new note to it. The second goes in the mutable section, at 64 bytes per cell. The context $\mathrm{ctx}(h)$ gains $\mathrm{wd}(e)$, $\mathrm{wd}(e+1)$ and the root of $Y$ after block $h$, and $x_i$ gains these and the cell's two forward tags.

**Filing** (in place of C4's test). Validators keep sets $`\mathrm{Base}_y`$ and $`\mathrm{Fwd}_y`$ up to block $\mathrm{ad}(y)$, with undo data for $\mathrm{fin}$ blocks. Taking actions in chain order, they reject if $`\mathrm{fw} \in \mathrm{Fwd}_{e+1}`$, $`\mathrm{nf} \in \mathrm{Fwd}_e`$ or $`\mathrm{fw} \in \mathrm{Base}_{e+1}`$. Otherwise they put $\mathrm{fw}$ in $`\mathrm{Fwd}_{e+1}`$ and $\mathrm{nf}$ in $`\mathrm{Base}_e`$. The mempool finds conflicts by the same three tests.

**Records** are computed outside the circuit. $Y$ is an append-only ternary tree of depth 9, enough for 7,873 epochs, with empty leaves $`H_{\mathrm{empty}}()`$. After block $\mathrm{ad}(y)$ it receives $U(y)$, over $`\mathrm{Base}_y`$, with $\mathrm{kind} = 0$. For even $y$ it also receives $P(y)$, over $`\mathrm{Fwd}_y`$ and $`\mathrm{Base}_y`$, with $\mathrm{kind} = 1$. Last comes the leaf $`H_{\mathrm{yr}}(\text{root of } Y \text{ so far})`$. A record over $n$ tags is built as follows.

1. Its salt is $`\mathrm{sl} = G(\texttt{sl};\ \mathrm{wd}(y), \mathrm{kind}, \text{hash of header } \mathrm{cl}(y))`$, and $l = \lceil \log_2 \max(n, 1) \rceil + w$.
2. The fingerprint $\mathrm{key}(\tau)$ is 1 plus the top $l$ of the first 96 bits of $`\mathsf{h}_{\mathrm{fp}}(\mathrm{sl}; \tau)`$. Sort the fingerprints as $k_1 \le \dots \le k_n$, and put $k_0 = 0$ and $k_j = 2^{96} - 1$ for $j > n$.
3. For $`0 \le i < 3^{D_p}`$, leaf $i$ is $`\mathsf{h}_{(\mathrm{leaf}, \mathrm{kind}, y)}(k_{7i}, \dots, k_{7i+7})`$. Neighbors overlap in one entry, so every gap lies within a leaf. Nodes are tweaked by kind and level.
4. The record is $`H_{\mathrm{rec}}(\mathrm{root} \Vert \mathrm{sl} \Vert \mathrm{wd}(y) \Vert [\mathrm{kind}, \mathrm{ty}(y), y, l, n])`$.

**S1′.** Follow rule S1 as far as $\mathrm{mk}$. Then compute $\mathrm{nf}$ and $\mathrm{fw}$ from $\mathrm{mk}$ and the two parameter digests in $x_i$, for dummy inputs too. The cell's rules O, A1 to A4 and B are unchanged.

**S2′.** Either the input has value 0 (its $\mathrm{val}$, as in rule S2), or both of the following hold. Its leaf is under $\mathrm{root}(h)$, on a path whose top digits name the epoch $s_0$. And a run for $\mathrm{mk}$, under the root of $Y$ in $x_i$, leads from $s_0$ to some $z$ with $z + 1 \ge e$.

A *run* moves a pointer $z$ past the epochs in which the note is shown to be unspent. A run under $Y$ from $s$ sets $z := s$ and passes through a fixed number of slots. Each is idle, a read or an import, and all epoch numbers are below $2^{32}$.

- A *read* opens a leaf of $Y$ as a record, and takes $\mathrm{wd}$, $\mathrm{sl}$, $\mathrm{kind}$, $\mathrm{ty}$, $y$ and $l$ from that record alone. It checks $1 \le l \le 95$ and $y \le z + \mathrm{kind}$. It opens a leaf on a path of $D_p$ levels to the record's root, and checks that $`\mathrm{key}(H_{\mathrm{tau}}(\mathrm{mk} \Vert \mathrm{wd}))`$ lies strictly between two adjacent entries. Then $z := \max(z, y + 1)$.
- An *import* computes $`\psi = H_{\mathrm{ch}}(\mathrm{mk} \Vert \mathrm{salt} \Vert [s', z'] \Vert Y')`$. It checks that $s' \le z$, that $`H_{\mathrm{yr}}(Y')`$ is a leaf of $Y$, and that a child proof of $\psi$ verifies. Then $z := \max(z, z')$.

The *child relation* opens $\psi$, and holds a run for its $\mathrm{mk}$ under $Y'$ from $s'$ to some $z \ge z'$. Every circuit has a fixed *level* in the stack of recursive proofs. An importing circuit fixes its child's circuit, which must be at a lower level and in the block's *registry* of allowed circuits. The values $\psi$ and $Y'$ and the child proof stay in the witness. Wallets set $`\mathrm{salt} = G(\texttt{ch};\ \text{fresh bytes}, \mathrm{hk}, \text{registry}, \mathrm{mk}, s', z', Y')`$, where $\mathrm{hk}$ is a secret that hedges the host's randomness. A change of registry invalidates child proofs.

**Wallet and device.** A held note is spent if an action anchored at $h$ shows its $`\tau_{e(h)}`$ as $\mathrm{nf}$, a test that costs one hash per note and epoch. The device (rule D2 of the specification's Section 7) recomputes $\tau_e$ for the $e$ that the host names, from its own table of all parameter digests. It displays the signed deadline $D$ as $\min(D, \mathrm{cl}(e))$, since crossing into a new epoch means building again. That cuts short 1.2% of approvals at the default deadline. Build's intent $V$, its digest of the request, and the prover's randomness also absorb both parameter digests and $Y$. The specification's *shadow cells*, which prove off chain who paid or who holds an address, take $Y = 0$. The first kind takes the mined version's two parameter digests, and the second derives them from $G(\mathrm{sh}')$, where $\mathrm{sh}'$ is the digest being attested.

**Upgrades.** The table of parameter digests is append-only, and an upgrade at height $A$ sets only entries $y > e(A - 1) + 1$. So $\mathrm{wd}(y)$ is fixed before any anchor of epoch $y - 1$. The list of types only grows, and every later circuit reads them all. At genesis, and after an upgrade at $A$, the capacity rule and $l \le 95$ must hold for the new branch's $B_c$ under the entry $\mathrm{wd}(y)$ of every $y \ge e(A)$. Epoch numbers never restart, $\mathrm{cl}$ and $\mathrm{ad}$ stay increasing, and epoch $y$ keeps slot $y$ in the top tier of the note tree, even if that is rebuilt. Nothing may change $E$, $\mathrm{lf}$, the derivation of $\mathrm{mk}$, the four new domains, $`H_{\mathrm{empty}}`$ or the nodes $`\mathsf{h}_{(Y, \mathrm{level})}`$ of $Y$. The circuit computes $e = \lfloor h/E \rfloor$ from $x_i$.

#### No note is spent twice

A *derivation* of a cell is a witness that meets the cell's rules. For each import it also has a witness of the child relation on that $\psi$, and so on down. (The circuit also accepts a [simulation trapdoor](../../08-zero-knowledge.md), which does not count as a derivation. This is a hash preimage of a public constant, so nobody generates it, and whoever found it could forge proofs.) Below, each conclusion holds or else we find a hash collision, within or across domains. Since $\mathsf{h}$ takes data in its key slot, its collisions are free-start ones (assumption CR2 in Section 13 of the registry specification).

**Theorem FT (given witnesses).** Take a chain of at most 7,873 epochs that meets the schedule and the rules checked outside the circuit, with a derivation for every cell.

(i) No $\mathrm{nf}$ is filed twice. So Lemma N of the cell specification holds with $\mathrm{mk}$ as the nullifier: the leaves of the note tree are distinct, and a leaf and its $\mathrm{mk}$ determine each other and the value. Also, a transaction with $m > 0$ executes only once.

(ii) No leaf of positive value is spent twice.

(iii) After block $h$, the tree $Y$ holds $U(y)$ for every $y \le e(h) - 2$, and reads of $U(s_0), \dots, U(e - 2)$ meet the pointer rules of S2′.

(iv) Put $`\mathrm{Sh}(h) = \mathrm{Fl}(h, t) = \lbrace \tau_e, \tau_{e+1} \rbrace`$. Call $R$ admissible at $h$ if it is the set of tags read, inline or under imports, in a run from the birth epoch $s_0$ that meets the pointer rules of S2′ at $h$. Then the lookup model's soundness holds. If no $\tau_y$ is read below tip $\mathrm{rd}(y)$, case (a) of Theorem S does not occur.

*Proof.* We use three facts about the schedule. First, all anchors on the chain that show a tag for $y$ use the same $\mathrm{wd}(y)$. Indeed, an upgrade at $A$ sets only $y > e(A - 1) + 1$, and anchors below $A$ show no such $y$. Second, a version anchored in an epoch up to $y$ is mined by $(y+1)E - 1 + \mathrm{lf} = \mathrm{cl}(y)$, and $`\mathrm{cl}(y) < \mathrm{ad}(y) < \mathrm{ad}(y+1)`$. So when an action is mined, the three sets that test it are still whole. Third, every record has $`n < 7 \cdot 3^{D_p}`$, so its leaves hold all of $`k_0, \dots, k_{n+1}`$. Indeed, each action adds at most one tag to a record of epoch $y$, and does so in one of the fewer than $2E + \mathrm{lf}$ blocks in $((y-1)E, \mathrm{cl}(y)]$. Its anchor $h$ is at least the first height $A$ of that block's branch (rule C2), so $y \ge e(h) \ge e(A)$. The branch's $B_c$ therefore met the capacity rule under the entry for $y$ as it stood at $A$, and no later upgrade changes that entry, since $y \le e(h) + 1$.

(i) Equal $\mathrm{nf}$ have equal $\mathrm{mk}$ and $\mathrm{wd}$, and so equal $e$, because $y$ is an input of $\mathrm{wd}(y)$. By the first fact they come with equal $\mathrm{fw}$, and the first test rejects the later action. The proof of Lemma N(a) is unchanged, and N(b) uses only that a new note commits to an $\mathrm{nf}$ that is filed once.

(ii) Fix $\mathrm{mk}$. Call epoch $y$ *clear* if no action on the chain, at any height, has this $\mathrm{mk}$ in its witness and its anchor in $y$. We claim that in a run from $s$, under a root that $Y$ had on this chain, the epochs in $[s, z)$ are always clear.

Take a read. The kinds of leaves of $Y$ differ in domain, so the read opens a true record with its true fields. By the first two facts, that record's list holds $\mathrm{key}(\tau_y)$ if an action with $\mathrm{mk}$ is anchored in $y$ or, for kind 1, in $y - 1$. The record fixes $\mathrm{wd}$, $\mathrm{sl}$, $l$ and, through $\mathrm{ty}$, the fingerprint function and $D_p$. So the circuit computes that same fingerprint and opens a true leaf. By the third fact the leaves hold the whole sorted list, and no entry of it lies strictly between two adjacent ones. Hence $[y - \mathrm{kind}, y]$ is clear, and $y - \mathrm{kind} \le z$ leaves no gap.

Take an import. Then $Y'$ is a root that $Y$ had, and the two openings of $\psi$ agree. Levels fall, so by induction $[s', z')$ is clear for this $\mathrm{mk}$, and $s' \le z$. This proves the claim.

Now let actions 1 and 2, in that order, spend one leaf of positive value. By Lemma N they have the same $\mathrm{mk}$, and the leaf occurs once, so both paths name the same $s_0$. The leaf is under $\mathrm{root}(h_1)$, so $e_1 \ge s_0$. Epoch $e_1$ is not clear, so $e_1 \ge z_2 \ge e_2 - 1$. From $`h_1 < t_1 \le t_2 \le h_2 + \mathrm{lf}`$ and $\mathrm{lf} \le E$, we also get $e_1 \le e_2 + 1$. Filing rejects each of the three cases:

- If $e_1 = e_2 - 1$, then $`\mathrm{nf}_2 = \mathrm{fw}_1`$ is in $`\mathrm{Fwd}_{e_2}`$.
- If $e_1 = e_2$, then $`\mathrm{fw}_2 = \mathrm{fw}_1`$ is in $`\mathrm{Fwd}_{e_2+1}`$.
- If $e_1 = e_2 + 1$, then $`\mathrm{fw}_2 = \mathrm{nf}_1`$ is in $`\mathrm{Base}_{e_2+1}`$.

(iii) We have $`\mathrm{ad}(y) < \mathrm{rd}(y) \le (y+2)E \le h`$, and these reads end at $z \ge e - 1$.

(iv) As in (ii), $s_0 \le e_1 \le e_2 + 1$. If $e_1 \ge e_2 - 1$, then $\mathrm{Fl}$ meets $\mathrm{Sh}(h_2)$. Otherwise $e_1 \in [s_0, z)$, so the pointer passed it by a read with $y - \mathrm{kind} \le e_1 \le y$, and $\tau_y$ is in both $R$ and $\mathrm{Fl}$. Last, count $\omega$, $\rho$, $\mathrm{lf}$, $\mathrm{dl}$ and $f$ in blocks, which multiplies each by 8. Then $\omega(\tau_y) \le \mathrm{cl}(y) - \mathrm{lf}$ and $`\rho(\tau_y) + \mathrm{dl} \ge \mathrm{rd}(y) \ge \mathrm{cl}(y) + 2\,\mathrm{fin}`$. So $`\rho - \omega \ge \mathrm{lf} - \mathrm{dl} + 2\,\mathrm{fin} \ge \Lambda`$. ∎

The proof uses nothing about $w$ or the salt, but it does need the type to be in the record. Otherwise, if two types differed only in their fingerprint function, a spender could read a record under the wrong one and clear a spent tag.

With $P$ as well as $U$, at most $(e - s_0 + 1)/2$ reads lead from $s_0$ to $e - 1$. That is within 2 reads of the lower bound for healing in two epochs (Theorem R of Part III). A circuit with $k$ inline reads reaches notes $k + 1$ epochs old on $U$, and $2k$ or $2k + 1$ on $P$. Beyond that, it needs a child proof.

**Assumption (child).** The cell proof with imports is knowledge sound for derivations, and witness indistinguishable across idle slots, reads and imports.

The first half is [the usual assumption for recursion](../../07-recursion.md), here at new levels below the cell proof, so the specification's levels move up to make room. Its proof system has no hidden child; [the hidden child proof](../zero-knowledge/hidden-selector-child-proof.md) and Appendix D of [unlinkable re-proofs](../zero-knowledge/unlinkable-reproofs.md) treat one. FT with imports rests on this assumption.

#### What carries over from the cell design

The events I1 to I8 of the specification's Section 8 speak of nullifiers, and we read them as follows. A value *opens* under an account if it is $`H_{\mathrm{tau}}(\mathrm{mk} \Vert \mathrm{wd})`$ for some $\mathrm{wd}$ and an $\mathrm{mk}$ that opens under the account by rule S1. A leaf is *spent* by an action with anchor $h$ that shows its $`\tau_{e(h)}`$ as $\mathrm{nf}$, and "has an unfiled nullifier" means unspent. Two versions *share a nullifier* if they show tags of one $\mathrm{mk}$. In I2, the first clause is that two actions spend one leaf of positive value. In I3, the value shown may be $\mathrm{nf}$ or $\mathrm{fw}$. An entry of the wallet's log lists its real inputs by $\mathrm{mk}$. Besides its deadline and the end of its branch, what makes it dead at $h$ is that one of its inputs is spent, or the $\mathrm{nf}$ of one of its *pairs* is filed, at or below $h$. As in the specification, these are the $(\mathrm{nf}, \mathrm{cm})$ of all the actions approved, those with dummy inputs included.

**Proposition FI (integrity, given witnesses).** Take the chains of Theorem FT, give every version a derivation, and assume the hypotheses of each result named.

(a) Theorem 1 of the specification, on supply integrity, holds.

(b) Its Theorem 2, on spend authority, holds for theft, loss and burn (I3, I4, I5). Freedom from freezing (I5′) holds for a note if the device's table has $\mathrm{wd}(e(h))$, and there is a sequence of records that meets the pointer rules of S2′, fits in the inline reads, has its lists available, and has no list that holds the note's fingerprint.

(c) Its Lemma U, on labels, and Theorem 3, on delivery, hold. Like Lemma Y in (d), Theorem 3 is for wallets that scan whole bodies themselves, from a birthday that is not set too late.

(d) Its Lemma Y, on retries, holds apart from the last clause of (b), which rests on simulation extraction for the unchanged circuit.

*Proof.* By S1′ and collision resistance, an action that shows $`H_{\mathrm{tau}}(\mathrm{mk} \Vert \mathrm{wd})`$ as $\mathrm{nf}$ or $\mathrm{fw}$ has that $\mathrm{mk}$ in its witness. Conversely, a mined action with anchor $h$, whose parameter digests come from $\mathrm{ctx}(h)$, and $\mathrm{mk}$ in its witness shows $`\tau_{e(h)}`$ as $\mathrm{nf}$. So a mined action spends a leaf exactly when its witness has the leaf's $\mathrm{mk}$, and by Theorem FT(i) that $\mathrm{mk}$ fixes the leaf, its value and its policy. Call this (N). Lemma T of the specification, by which approvals tile a transaction, uses only the links and the rules A1 to A4 and C3, so it stands.

(a) An input of positive value is a leaf under $\mathrm{root}(h)$, with the value that it was created with by (N), and was unspent until then by Theorem FT(ii). An input of value 0 spends a leaf of value 0 or no leaf, again by (N). Rules B and C5 are unchanged, so the sums telescope as before.

(b) *Theft.* If $\mathrm{nf}$ or $\mathrm{fw}$ opens under an honest policy, the witness has that policy by (N), and Lemma T gives the signatures. They cover $\mathrm{nf}$, which each honest signer recomputed from $\mathrm{mk}$ under its own account. *Loss.* The values that the device saw are those of the witness by (N), and a transaction executes once by Theorem FT(i). *Burn.* A test of Filing rejects only if the action's $\mathrm{nf}$ or $\mathrm{fw}$ equals a tag that an earlier action showed, and by (N) that action has the same $\mathrm{mk}$. It is not in the same version, whose distinct $\mathrm{nf}$ come from distinct $\mathrm{mk}$. So it is on the chain, it has a cover by the case of theft, and it shares a nullifier with the version. Rule C5 holds by (a). *Freeze.* A fingerprint lies in $`[1, 2^{95}]`$. If it is not on a list, it lies strictly between some $k_j$ and $`k_{j+1}`$ with $j \le n$, and by the third fact above these are in one leaf. So each read has a witness, and the rest is as before.

(c) The label of an action fixes its $\mathrm{nf}$, so (b) gives the approval that Lemma U needs. Distinct leaves have distinct $\mathrm{mk}$, and so distinct tags, which rules out faerie gold. The fields on which a scan's verdict depends are signed and recomputed as before. In a shadow cell that shows a mined action's $\mathrm{nf}$, the first half of (N) gives that action's $\mathrm{mk}$ and policy, and Lemma T the attestation. Honest shadow cells have $h = 0$, so $e = 0$ and a run of idle slots meets S2′.

(d) A host logs an entry only after running device rule D2, which accepts the value 0 only for dummies, and a seen entry's inputs of value 0 are dummies too, since honest devices approved it by (b). So real inputs have positive value. Where the proof of Lemma Y says that a shared nullifier is used once, Theorem FT(ii) says that a shared input is spent once. The argument on heirs uses rule O, Lemma N, Theorem 2 and Lemmas H and U, and ends at a spender of an input of the first entry, other than that entry. A chain that executed both would spend this input twice. An entry that is dead by a spent input cannot execute, by Theorem FT(ii), and one that is dead by a filed $\mathrm{nf}$ cannot, by Theorem FT(i). ∎

Under Assumption (child), a child proof extends the reach in (b). The next section bounds the chance of a false match.

**Sketch: privacy.** The design's Theorem 5 should carry over if we add Assumption (child), with tags in place of nullifiers in the leakage. In its step 6, a hidden $\mathrm{mk}$ makes the tags of distinct epochs independent, if $`H_{\mathrm{tau}}`$ is a PRF keyed through its message. Its Lemma ML, that copies of the cache give an attacker nothing, should carry over if the proofs reach every note on $U$ alone and no note is marked unknown (Section 4). The invariant would be that cached leaves and paths are valid for the chain up to $a$.

Three limits remain. A delegated prover learns $\mathrm{mk}$ for its inputs, and so all their tags. Only the proofs stop a double spend at anchors two or more epochs apart, as there is no public check. And a retry heals only if it is anchored two or more epochs after the attempt before it, a wait of up to about a week. A sooner one shares a tag with that attempt, so a run of such retries links from end to end.

#### Costs

[We compute](../../code/sets/memoryless-sync-barriers/forward_tags.py) hash calls from the rules, and add them to those of [the cell prototype's circuits](../../code/shared/cell-prototype/counts.out). Paired figures refer to 100 and 50,000 two-input transactions per second, the two rates at which we take $D_p = 16$ and 22.

Each cell puts 64 extra bytes on the chain. Validators' tag sets are largest just before a record is added, at 7.4 GB or 3.7 TB.

A read takes 31 or 37 calls, most of them for the paths in the record's tree and in $Y$. Tags and the longer statement add 7 calls to every cell. With two inline reads for each input, the circuit grows from 826 calls to 957, or from 844 to 999. With four it has 1,081 or 1,147.

An import takes 12 calls, and a verifier of the child proof. For a child with room for 3,328 calls, which holds 107 or 89 reads, about a year on $U$ alone, the verifier takes 1,563. All cells have one shape, so each carries an import for both inputs, and comes to about 4,100 calls, five times the cell design's. That is the main price of healing by this route.

With this one level of child and two inline reads, a wallet that has read only $U$ can spend notes up to 110 or 92 epochs old. Older notes need more levels, whose number is fixed in advance. A child of the same size with two imports has room for at most 5 or 4 reads, so each such level about doubles the reach, and all 7,873 epochs take eight levels on $U$. The cell imports the top level alone, so reads at the bottom pass through a proof at every level, and Assumption (child) is taken at that depth.

These counts leave out the gate that hides a child, and the folding of the children's accumulators: the prototype merges two such proofs in 3,305 calls, of which the two verifiers take 3,126. The other 179 calls are one more than two imports leave free, so a level with two imports needs slightly more room even with no reads of its own. Eight levels are still enough without such reads. The cell's own proof grows too. The prototype's cell proofs have room for at most 928 calls, take 59 kB and are verified in about 1,400 calls. Its proof with room for 3,328 calls already takes 67 kB and 1,563 calls, past the 65.5 kB and 1,536 calls for which the design is sized (Section J of [the hidden child proof](../zero-knowledge/hidden-selector-child-proof.md)).

### 4. Reading whole lists

Parts (c) and (e) of Theorem S still link a wallet that looks up forward tags in the clear. So in *profile W*, the wallet downloads a record's whole *list* of fingerprints, and finds its own gaps there. Some of Bitcoin's light clients download a Golomb-coded filter of each block in the same way. They then fetch the block on a match, and [Kotzer and Rottenstreich](https://eprint.iacr.org/2024/1415) study what that reveals.

A list is sent as the Rice code of its gaps with parameter $w$, which takes at most $n(w + 3)$ bits. At $w = 48$ and 100 two-input transactions per second, it [takes 49.7 bits per entry](../../code/sets/memoryless-sync-barriers/epoch-filter/filter.out). That is about 12 bytes per cell, against 1,784 bytes of stream with ML-KEM-1024. [We compute](../../code/sets/memoryless-sync-barriers/forward_tags.py) that a list then has 0.4 GB for $U$ and 0.8 GB for $P$. At 50,000 transactions per second, they have 191 and 382 GB. A restore reads the lists of $P$ back to the birthday, so servers keep them all, at 39 GB or 20 TB a year. The cures below need as much again for $U$.

Which lists a session reads is a public function $\mathrm{Plan}(a, b)$. It goes through the $y$ with $`a < \mathrm{rd}(y) \le b`$.

- For odd $y$, it takes $U(y)$, unless $\mathrm{rd}(y+1) \le b$, in which case $P(y+1)$ will cover it.
- For even $y$, it takes $P(y)$ if $\mathrm{rd}(y-1) > a$ or $\mathrm{rd}(y+4) \le b$, and otherwise $U(y)$.

This covers every epoch in the range, and reads no $U$ that has been available for 4 epochs.

Only a wallet that is catching up gets the longer reach of $P$, since one that syncs at least once every $E$ blocks reads nothing but $U$. Our note born in epoch 3 and spent in epoch 9 takes three reads if the wallet caught up in one session, and five if it synced daily. So the cache depends on the earlier sessions as well as on $a$. The adversary picks those too, and we can count on $k$ inline reads only for notes up to $k + 1$ epochs old.

A wallet's reactions can leak too. If it slowed down under dust, fetched more after a false match, or spent young notes while a server withheld an old list, the server would learn something. The rules below close these channels.

- **Traffic.** A session fetches the headers, the stream of $(a, b]$, all records, and then the lists of Plan, whole and in order, with a buffer of one list. It fetches no memo. It rebuilds $Y$ and checks it against $\mathrm{ctx}(\mathrm{ad}(y))$ in header $\mathrm{ad}(y) + 1$. One pass over a list recomputes its root, and keeps a leaf and a path, the *absence witness*, for each note that it tracks on that list.
- **Tracking.** The setting fixes a number $\nu$. Take the notes that were born by epoch $y$, are unspent at $b - \mathrm{fin}$ and are not marked *unknown*. On a list of epoch $y$ the wallet tracks the $\nu$ most valuable of them, and marks the others unknown. An unknown note is neither counted nor spent until a *refetch*, which starts again from the birthday, and only at the user's request.
- **Pace** is a function of $(a, b)$, the read level and the setting. It allows for the work that needs no key, for a detected note in every cell, and for $\nu$ notes on every list. Root checks, the rule Strict and the cache height never wait for work on notes. A host that falls behind abandons such work when it misses the buffer, and marks the note unknown. The stream must be complete first, so a note that is found late, through a *detection server* that scans for the wallet, is unknown too.
- **Cache.** The cache height passes $\mathrm{rd}(y)$ only after the root check of a list that covers $y$. A rewind below $\mathrm{rd}(y)$ puts $y$ back in Plan, but the absence witnesses survive it. Whether to reread after a change of registry is a fixed setting, followed whether or not the wallet holds child proofs.
- **Hits.** A *hit* is an unspent note's fingerprint in a list. On a valid chain the wallet knows it to be false, since status is exact (Lemma I). The note waits, and nothing is fetched. Only at the user's request does the wallet fetch a *cure*: the covering $P$ for a hit in a $U$, or $U(y-1)$ and $U(y)$ for a hit in $P(y)$.
- **Strict.** The wallet builds at epoch $e$ only if it has verified every list of Plan that covers an epoch up to $e - 2$. This gives up [quick spends of fresh notes](../../goals.md#r25).

To bound false hits, we assume **RO-g**: $G$, $\mathrm{B2}$ and the header hash are random oracles, and at most $g$ valid headers are found at each height $\mathrm{cl}(y)$, on all forks together. So miners get at most $g$ tries at each salt, and each try costs the adversary, who runs the miners, only the work of one block. RO-g also asks that none of the wallet's notes born by epoch $y$ have a key that the adversary picks after such a header is hashed. Let $q$ count the queries to these oracles by 32-byte words of input. A *clash* is a fresh output of $\mathrm{B2}$ or the header hash that equals an earlier output or a word of an earlier input, and has probability at most $q^2 2^{-255}$.

Write $\mathrm{Adv}$ for the PRF advantage against $\mathsf{h}$, for non-uniform distinguishers, so that it bounds a test on any fixed list of inputs. For each record that the wallet may read, fix in advance a bound on the number of its notes that are unspent when the record closes, and let $M$ be the sum of these bounds.

**Theorem W (whole lists).**

(i) Apart from cures, refetches and any exchange with a detection server, the traffic of sync is a function of $(a, b)$, the read level, the setting and the servers' answers. This needs no assumption, and holds for every adversary, on forged chains too, and for any number of notes.

(ii) Assume RO-g and collision resistance, and take valid chains with a derivation for every cell, as in Theorem FT. Then some unspent note has a hit with probability at most $g M (2^{-w} + \mathrm{Adv}) + q^2 2^{-255}$, even if the adversary knows every tag. Suppose further that the wallet uses no detection server, no note is marked unknown, absence witnesses are kept, and the time of release is independent of the work of catching up. Whenever the wallet passes Strict, let the lists that it has read put its notes within reach of the inline reads or, under Assumption (child), of its child proof. Then, barring a hit, Build is either refused by Strict, which depends only on the schedule of sessions and copies, their ranges and the answers, or succeeds as it would with an ideal set of nullifiers. So the adversary's view can be simulated from L0, up to that probability and the privacy error of the versions themselves.

(iii) Assume RO-g and collision resistance, on the same chains. Let $y$ be even, and let the lists of $P(y)$, $U(y-1)$ and $U(y)$ be available. A given unspent note is blocked forever at epoch $y - 1$ or at epoch $y$ with probability at most $(g + g^2)(2^{-w} + \mathrm{Adv})^2 + q^2 2^{-255}$.

*Proof.* (i) Names come from Plan, lengths from the records, acceptance from public data, and times from the pace. Neither a hit nor an unknown note leads to a read unless the user asks for a cure or a refetch, so beyond the three exceptions there is no other message.

(ii) Header $\mathrm{cl}(y)$ fixes all the entries and every note born by epoch $y$. Barring a clash, the wallet's keys and the queries made before that header is first hashed already determine them, and its hash is a point at which $G$ has not been queried. So the value of $G$ there is uniform, and independent of them and of the proof of work. If an entry equals a note's tag, then by S1′ and collision resistance the action's witness has the note's $\mathrm{mk}$, so its $\mathrm{nf}$ is the note's tag for the anchor's epoch. The action was mined by $\mathrm{cl}(y) \le b - \mathrm{fin}$, so the wallet sees the spend and does not test the note. Otherwise the tag differs from all $n$ entries, and all were fixed before the uniform key $\mathrm{sl}$. A match in the top $l$ bits is then an event on $n + 1$ PRF queries, and for a random function its probability is at most $`n\,2^{-l} \le 2^{-w}`$. It does not matter that $\mathrm{sl}$ is published later. Take a union bound over headers, records and notes. Finally, barring a hit, a wallet that passes Strict holds absence witnesses from each note's birth through epoch $e - 2$, and by hypothesis they fit in its proofs. So Build's success is a function of that schedule, the answers and the balance.

(iii) Again we bar a clash. The note needs a hit in $P(y)$ and a second one. Put $p = 2^{-w} + \mathrm{Adv}$. The bound in (ii) for one salt is pointwise. For every list of entries and every tag outside it, at most a share $p$ of all salts give a match, because a non-uniform distinguisher can take that list and tag as its advice. So no reduction has to be run under a condition, and a bound for a fresh salt holds given any past.

If the second hit is in $U(y)$, the $i$-th valid header at $\mathrm{cl}(y)$ fixes the entries of both lists. The two salts are values of $G$ at two points, independent of each other and of the entries, so both hits occur with probability at most $p^2$, for each of $g$ headers. If the second hit is in $U(y-1)$, take the $i$-th valid header at $\mathrm{cl}(y-1)$ and the $j$-th at $\mathrm{cl}(y)$, and draw each salt when its header is found. On a chain with both, the later header commits to the earlier and so is found after it. The earlier header fixes the note, which was born by epoch $y - 1$, and the entries of $U(y-1)$. So the hit there has probability at most $p$, and it is decided, with the entries of $P(y)$, before the second salt is drawn. Given all this, the hit in $P(y)$ has probability at most $p$. So each of the $g^2$ pairs contributes at most $p^2$. ∎

The error in (ii) is far from $2^{-128}$. A year closes about 154 records, 103 of them $U$ and the rest $P$, so a wallet that holds 100 notes throughout has $M \approx 15{,}400$. At $w = 48$, the term $gM2^{-w}$ [is then about](../../code/sets/memoryless-sync-barriers/forward_tags.py) $g\,2^{-34}$. Each bit added to $w$ halves it, for one more bit per entry. But the rule $l \le 95$ stops $w$ at 66 when $B_c$ is at the capacity of depth 16, and at 57 for depth 22.

Two of the further hypotheses of (ii), that no note is marked unknown and that the notes are within reach, are conditions on the wallet's secrets: how many notes it holds, and how old they are. Where these fail and the others hold, (i) still holds, but the leakage gains whether the notes that are tracked and within reach can pay for each request. Dust changes no read, and cannot displace a more valuable note. It can leave notes beyond the first $\nu$ unknown, and a user who asks for a refetch to spend them shows that to the servers.

A wallet that reads digests in place of ciphertexts needs a detection server, and does send it a secret: the account's *detection key*, with which the server sees each payment arrive. Against a malicious server, the leakage gains the detection keys, and which network endpoint sends them in each session. Such a server can also hide payments from the wallet, and so make Build fail. Proposition D of [the light clients](cell-light-clients.md) treats this exchange for the cell design.

## Part II: hiding the question

Whole lists grow with everyone's traffic. To read less, a wallet must make a *keyed read*, one that depends on a note's secrets, and hide what it asks. Letters in this part and the later ones are local to each.

### 1. Two kinds of privacy

A wallet asks whether one note was spent in a period that filed $n$ entries, $M = (M_1, \dots, M_n)$. The note's own *entry* $v$ is all that a spend of it would file, including any data that it leaves for its own wallet. It is drawn from the note's keys $K$ and fresh randomness, and has distribution $\nu$. The $M_j$ are independent draws from $\nu$. In *world 0* the note is unspent and $K$ is independent of $M$, while in *world* $j \ge 1$ we have $M_j = v$.

The wallet has $K$ and fresh randomness. The *server side*, which pools servers, miners and payers, has $M$ and randomness $R$. Their session leaves a transcript $\pi$, of which the wallet downloads $D$ bits. It fails to clear the note in world 0 with probability at most $\varepsilon$, and clears it in any other world with probability at most $\eta$. There are two things to hide.

- *Hit privacy* $\delta$ hides which entry is the wallet's. The distributions of $(M, R, \pi)$ in any two worlds $j, j' \ge 1$ are $\delta$-close.
- *Shown-key privacy* $\delta'$ hides an unspent note from someone who has seen $v$. In world 0, $(M, R, \pi, v)$ is $\delta'$-close to $(M, R, \pi, x)$, for a fresh $x$ from $\nu$.

A stateless wallet needs both. Unknown to it, a clone may have spent the note, or shown $v$ in a dropped version that can be tied to a mined one.

To cover any number of copies, it is enough to simulate one session, from every state into which servers can steer the cache. This excludes a cache that holds something safe to use only once, such as a ticket or a private PIR hint. Let $a$ summarize the cache, say by the chain that was fed to the copy that wrote it, its height, and which of its lookups have cleared. The game's oracle Crash ends a session midway.

**Lemma CP (copies).** Let the cache be a function of the keys and $a$. Let a session compute its messages and the new $a$ from these, the request, the servers' replies and fresh randomness, and let it write the cache once, atomically, at its end. Suppose that, for all keys and every reachable $a$, a straight-line simulator produces the session's view and the new $a$ from its leakage and $a$, with an error that holds against distinguishers who are given the keys. Then any run with Restore, Clone, Rollback and Crash can be simulated from the sessions' leakages and the tree of copies, and the errors add.

*Proof.* Restore, Clone and Rollback only copy or erase $a$, which the simulator can do too. Crash cuts a view short and leaves the old $a$. Replace the sessions one at a time, the last to start first. The session being replaced starts from an $a$ that an earlier, real session wrote, so that $a$ is reachable. A distinguisher who has the keys can run the rest of the game: the real sessions from the keys and their $a$, and the simulated ones from their leakages. The simulators never rewind, so they interleave. ∎

Drops and reorganizations are not copies, and they add the values that were shown to the leakage. The lemma does not cover reused addresses or revealed keys.

### 2. Statistical privacy costs a whole filter

In the *statistical model*, closeness is total variation distance, PRFs are random tables inside $K$, and entries are taken without their proofs.

Suppose that shown-key privacy is perfect and $\eta = 0$. Then a transcript says nothing about $v$, so it could as well have come from a wallet with any other entry $x$. With unlimited computation, we can work out for each $x$ whether that wallet would have cleared its note. The answer is no for every filed entry, and yes for a random one except with probability $\varepsilon$. So the transcript is a filter for the whole table, like a Bloom filter, and by the bound of [Carter et al.](https://doi.org/10.1145/800133.804332) (1978) a filter takes about $\log_2(1/\varepsilon)$ bits per entry.

The theorem allows for errors and leaks. It uses the binary divergence $d(x \Vert y) = x \log_2 \frac{x}{y} + (1 - x) \log_2 \frac{1 - x}{1 - y}$, for which $d(1 \Vert \varepsilon) = \log_2(1/\varepsilon)$. A subscript names the world.

**Theorem 1 (download).** In the statistical model:

(a) Under hit privacy with $1 - \eta - \delta > \varepsilon$, every $j \ge 1$ has $`\mathrm{E}_j[D] \ge (n - 1)\, d(1 - \eta - \delta \Vert \varepsilon)`$.

(b) Under hit privacy, every integer $b \ge 0$ has $`b \ge (n - 1)\, d(1 - \eta - \delta \Vert \varepsilon + \Pr_0[D > b])`$, whenever the second argument is the smaller. If $\eta = \delta = 0$, then $`\mathrm{E}_0[D] \ge (n - 1)(1 - \varepsilon - \varepsilon \ln(1/\varepsilon)) \log_2 e`$.

(c) If entries fall into public classes of size $A$, and the hypotheses hold within each class, then the bounds hold with $A$ in place of $n$.

(d) Under shown-key privacy alone, with $1 - \eta > \varepsilon + \delta'$, we have $`\mathrm{E}_0[D] \ge n\, d(1 - \eta \Vert \varepsilon + \delta')`$.

This is Theorem 13 of [the barriers for stateless wallets](../wallets/memoryless-wallet-barriers.md), where it is proved. If the keys determine the entry and entries rarely collide, as with nullifiers, then by Proposition 14 there, random filters from an honest server nearly meet the bounds when $\eta = \delta = \delta' = 0$ and $\varepsilon$ is small, though the upload is enormous. One filter serves for (a) and (d). For (b), the wallet reads coarse filters until one clears its note, which averages 1.45 bits per entry if each clears 1/64 of unspent notes. But the moment at which it stops depends on $v$, so it gives up shown-key privacy.

Take one epoch, with two independent entries per transaction. [We compute](../../code/sets/memoryless-sync-barriers/keyed_reads.py) that (b) then forces 11 MB at 100 transactions per second and 5.5 GB at 50,000, for $\eta = \delta = 0$ and small $\varepsilon$. At $\eta = 0$ and $\varepsilon + \delta' = 2^{-40}$, part (d) forces 0.31 GB and 154 GB. That is close to the 0.4 GB and 191 GB of an epoch's list in profile W, whose rate of false matches is $2^{-48}$. The bounds halve if one owner files both entries of a transaction.

The theorem is about one period. For $T$ periods read together, Theorem 2(b) of [the barriers on healing](healing-exposed-nullifiers.md) puts $nT$ in place of $n$, under shown-key privacy in every period. We do not know whether hit privacy alone does so. The argument is not efficient, so it says nothing about computational privacy or the random-oracle model. Section C.3 of the barriers for stateless wallets has computational bounds.

### 3. Short reads that fail safely

PIR escapes Theorem 1, since its privacy is computational or rests on servers that do not collude. But hiding the query is not enough. A server can corrupt one row of its table and watch: if the wallet retries or changes servers, that was its row. Whether a read visibly fails must not depend on the row. We sketch two designs that arrange this, each with one honest server.

- **XOR** uses two servers that do not collude. A *distributed point function* (DPF), such as [Boyle, Gilboa and Ishai](https://eprint.iacr.org/2018/707) build from a PRG, gives each a short *share* that names a set of rows. The sets differ in the wanted row alone, so if each server returns the XOR of its set, the two replies XOR to that row. A cheat can only add an offset. The wallet checks every byte against a Merkle tree, so the read fails just when the offset is nonzero, which the cheat knew already. [Colombo et al.](https://eprint.iacr.org/2023/297) build *authenticated PIR* in this way.
- **REP** sends a separate one-server PIR query to each of $r$ servers, which may pool what they see. The wallet takes any reply that verifies. The honest one does, so there is no failure to show, provided that the wallet never reacts to the others.

These reads are for a light wallet of the cell design, whose nullifiers are static. The wallet skips the stream and has a detection server report its payments, in a reply with room for a fixed number of them, as at level P of [the light clients](cell-light-clients.md). What remains is to learn whether a clone has spent a note, and where the change went. A wallet at any read level of Part I sees every nullifier anyway, and gains nothing here.

#### Tables

The chain is cut into *ranges* of $P$ blocks, and the servers build two tables for each.

- **Loc** locates a spend. For each nullifier it holds a fingerprint with a false-match rate of $2^{-40}$, the position of its transaction's first cell, the number $m$ of cells, and the index $i$ of its own. Entries are sorted within rows of 4 kB, and we take enough rows that each has room for 8 standard deviations above its mean load.
- **Cel** shows the spend and its change. A row holds 13 cells, at 200 bytes each with digests in place of ciphertexts. It adds their $i$, $m$ and fee, and the nodes of the note tree up to their block root. The detection server attaches the Cel row of each payment that it reports, and the wallet verifies it like any other.

A nullifier hashes to its row of Loc, and a match there names the rows of Cel to fetch. A row has a fixed length, and carries a Merkle path to the *cap*, a layer of the tree that every wallet fetches. Its leaf hashes the table's name, the bucket (see below), the index and the whole body. A *pass* is one exchange with all the servers on one table. In it the wallet wants at most $u$ rows, its *needs*. It always sends each server the same number of queries, which we call the pass's *slots*.

In XOR we batch the needs, in the manner of [Angel, Chen, Laine and Setty](https://eprint.iacr.org/2017/1142). Each item is copied into 4 of 64 *buckets*; in Cel, each group of 16 rows fills one index of all the buckets, by a salted permutation. The wallet assigns its $u = 32$ needs to distinct buckets and sends one query to every bucket. For distinct needs in a large table, the assignment fails with probability at most $`\varepsilon_{\mathrm{ck}}`$, which [we compute](../../code/sets/memoryless-sync-barriers/keyed_reads.py) as about $2^{-57.4}$.

REP is not batched. Its scheme **PL** is the SimplePIR of [Henzinger et al.](https://eprint.iacr.org/2022/949), and we assume LWE at the parameters of their Section 4.2: dimension $2^{10}$, modulus $2^{32}$, error deviation 6.4, a uniform secret and up to $2^{21}$ samples. PL lays a table out as an array of centered bytes, of which a query fetches one column. The public LWE matrix comes from a hash, modeled as a random oracle, and its product with the array is a *hint* that every wallet fetches. We allow at most $2^{20}$ columns, which leaves $2^{23}/(6.4 \cdot 2^7 \cdot 2^{10}) = 10$ standard deviations for decoding. So by their equation (2), whatever the table holds, 32 honest rows of 4 kB all decode except with probability $`\varepsilon_{\mathrm{dec}} \le 2^{-54}`$.

By [the core-SVP estimate](../../conventions.md#block-sizes) of the primal attack, this LWE instance [has block size 325](../../code/sets/memoryless-sync-barriers/keyed_reads.py), or $2^{95}$ classical and $2^{86}$ quantum operations. That is below the 423 of ML-DSA-44, even before Theorem 2(a) multiplies the advantage by the number of queries. Dimension 1,670 would reach the 624 of ML-DSA-65, with a hint 1.6 times as long.

#### Rules

The rules are optional and do not touch consensus. A pass that visibly fails is *void*. Below, $C$ is the host's chain, $z$ its random bytes, $Z$ an account's full viewing key, and $F$ a PRF; $\mathrm{B2}$, $G$ and $\mathrm{hk}$ are as in Part I. The *text* is the protocol's fixed statement of parameters, including the mode and the rule for the tables' dimensions.

**P1 (setting).** The setting fixes the mode (XOR with $r = 2$, or REP), $r$ distinct server keys, $u$, a number of rounds $g$, a $P$ divisible by 8, and the period at which ranges are reread. Software never redraws, scores or blames servers. PL takes one key for each server and slot, with at most $2^{20}$ samples, and its matrix is the first rows of $\mathrm{XOF}(\mathrm{net}, \mathrm{text})$. The text allows 64 buckets and bounds the number and length of rows; for PL it allows $2^{20}$ columns and the column length for which $`\varepsilon_{\mathrm{dec}}`$ was computed. Dimensions beyond these void the pass before any upload.

**P2 (record).** Range $y$ is the blocks in $[yP, (y+1)P)$, and $\mathrm{bh}$ is the last one's hash. The salt is $`\mathrm{sg} = \mathrm{B2}(\texttt{prs};\ \mathrm{text}, y, \mathrm{bh}, \mathrm{ctr})`$, for the least $\mathrm{ctr}$ that fills no row, and an item's indices are hashes of $\mathrm{sg}$, the table's name and the item. The record is

```math
\mathrm{rec} = \mathrm{B2}(\texttt{prr};\ \text{branch id}, \mathrm{text}, P, y, \mathrm{bh}, \mathrm{ctr}, \text{tables}),
```

where each table gives its counts of items, buckets and rows, its row length, its cap's height and digest, and its hint's digest. A pass starts only if all $r$ servers send the same $\mathrm{rec}$, with its preimage, and $\mathrm{bh}$ is in $C$. It is void if they have not agreed by the deadline.

**P3 (needs).** Every range gets $g$ rounds, each a pass on Loc and then one on Cel, once the detection server has answered for it. Rereads fall at multiples of their period. Coinbase outputs, transactions with transparent items, and block roots are streamed.

- A note is *checked in* $y$ if $y$ was streamed, or if a pass that was kept shows no fingerprint of its nullifier, or shows one whose Cel rows are all held and show other nullifiers. Build skips a note unless it is checked in every range from 11 blocks after its birth.
- Needs are sets, and depend on no key but the $Z$. On Loc they are the rows of the $u$ most valuable notes unchecked in $y$, among those that up to $y$ are credited and not known to be spent. On Cel they are the rows not yet held, nearest the match first.
- Unused buckets get uniform indices, and their rows are dropped. If the assignment fails, all buckets get uniform indices and nothing is kept, but the pass is not void.

**P4 (randomness).** Each cache keeps a *name* $\mathrm{nm}$, a digest of its history. It covers the cache's own $Z$, birthday and level, the setting, every $Z$ on the host, the names of the caches read with it, and the ordered list of all reads so far, up to the tip. For each read it has the range, its last block hash, how it was read, which passes were void, and the detection server's answers. A pass draws its keys, errors, shares, padding, order and encryption randomness as $`F(e;\ \text{tag}, \text{server}, \text{slot})`$, where

```math
e = G(\texttt{read};\ z, \text{every } \mathrm{hk}, \text{every } Z, \text{setting}, \mathrm{rec}, \text{table}, \text{pass}, \mathrm{nm}, \text{needs}).
```

So even if $z$ repeats, no pair of a key and a matrix is used for two different queries.

**P5 (verdict).** The cap and the hint are checked whole before any upload. Uploads carry $\mathrm{rec}$ as a label in the clear, and a server answers only under its own $\mathrm{rec}$. It signs $\mathrm{rec}$, the table, the pass, and digests of the upload received and of its reply.

- In XOR, each server has a secret *link*. The shares and a key for the reply go by public-key encryption with label $\mathrm{rec}$, to a fixed key independent of the signing key. A tag under the reply key may replace the signature.
- Nothing is decoded until all $r$ replies have arrived, on time, at full length and with valid signatures or tags. Any mismatch or missing reply voids the pass, and its keys are erased.
- In XOR, every byte of every bucket's row is verified, and one failure voids the pass.
- In REP, the wallet decodes all $r$ replies, takes any row that verifies, and keeps no trace of whose it was. If some slot has no such row, nothing is kept.

**P6 (voids).** After a void, the wallet repeats the pass with a fresh $z$ or streams the range, deciding by the count of voids alone. Handling time is constant.

**P7 (state).** A pass marks a note spent only if a verified Cel row shows its whole nullifier, so a false match in Loc merely wastes a read. A credit also needs the note's leaf under $\mathrm{root}(h)$ of $C$. The last range is fixed by height, and later blocks are streamed. The setting may ignore them instead, since a note that was spent there can only show its nullifier again (allowance AL1 of Part V). Then Build's anchor is at most the end of the last range read, and the specification's rules for retries, Y1 to Y4, read $C$ up to that end. Relays take only the two newest anchors that C2 allows, so Build and Prove wait unless the tip is at most 18 blocks above that end. If the last range is the last whole one, the tip passes that mark at no height for $P \le 16$, and otherwise at $P - 19$ heights out of every $P$.

#### What the servers learn

For these reads, L0 amounts to times, ranges and the setting's fixed counts. Write $\mathrm{CR}$, $\mathrm{EUF}$ and $\mathrm{CCA}$ for the advantages, over all passes, against collision resistance, the signatures or tags, and the honest server's link. Write $\mathrm{RND}$ for the advantage against the derivation in P4. And let $\mathrm{IND}$ and $\mathrm{DPF}$ be the advantages in telling one PL query, or one share, from one for a fixed index.

**Theorem 2 (keyed reads; sketch).** Take $Q$ passes under P1 to P7, in any history of $G^+$ in which $\mathrm{hk}$ is hidden or $z$ is fresh. Let the needs be functions of the keys, the setting, $\mathrm{rec}$ and the preimage of $\mathrm{nm}$, and never of the mempool or the wallet's log of pending payments. Then a straight-line simulator produces the adversary's view of the passes from L0, the list of void passes, and the equalities of $(z, \mathrm{nm})$ among passes with the same $\mathrm{hk}$ and $Z$. After a pass that is not void, the host holds the true rows or nothing. The errors are as follows.

(a) In REP, let one server be honest in its records and answers, and let the adversary see that server's whole view except for its signing key. With $k$ PL keys per pass, the error is at most

```math
\mathrm{CR} + \mathrm{EUF} + \mathrm{RND} + kQ \cdot \mathrm{IND} + Q\,\varepsilon_{\mathrm{dec}}.
```

(b) In XOR, let one server be honest and its view hidden. Model $\mathrm{B2}$, the header hash and the hashes that give an item's indices as random oracles, with $q$ queries counted by 32-byte words of input. Let the items needed be fixed, up to false matches in Loc, by the contents of the blocks up to $\mathrm{bh}$ and by data older than its header, and let miners discard at most $w$ blocks to move a salt. The error is at most

```math
\mathrm{CR} + \mathrm{EUF} + \mathrm{CCA} + \mathrm{RND} + 64\,Q \cdot \mathrm{DPF} + Q\,(1 + w)\,\varepsilon_{\mathrm{ck}} + q^2 2^{-255}.
```

*Proof sketch.* Lemma ML of the specification takes the place of Lemma CP for copies of the cache, since Lemma CP assumes fresh randomness in every session, while here $z$ may repeat as long as $\mathrm{hk}$ is hidden. As in its Lemma H, at the cost $\mathrm{RND}$, passes have independent uniform randomness unless the input of $e$ repeats. Under one $\mathrm{rec}$, equal names give equal needs, since a name covers all that was read, the rows of unused buckets are dropped, and needs depend on no key but the $Z$. So the simulator knows when to repeat an upload.

Suppose that the wallet is given a forged $\mathrm{rec}$. The honest server signs nothing under it, so at the cost $\mathrm{EUF}$ the pass is void and nothing is decoded. The queries have already left, but P1 bounds their size and fixes their matrix, so they are as well hidden as any others. In XOR, the honest server refuses the label without decrypting, and CCA security protects its shares and reply key under every other label. Now let $\mathrm{rec}$ be true. Then so are the caps, dimensions and hints, and the honest reply answers the upload that was sent.

(a) A pass is void for a mismatch or for a missing, late or short reply. All of these are functions of the adversary's view, fixed before anything is decoded. Otherwise the honest reply decodes to the true rows, and any other row that verifies is the true one or gives a collision. So the wallet's state can be computed from the chain, and the PL keys occur only in the uploads. Replace the queries one by one.

(b) The cheat's reply is its honest reply XOR an offset, which it can compute. All 64 rows are checked whole, at a fixed length and index, so barring a collision they verify exactly when the offset is zero. Replace the plaintext on the honest link, and then each of the cheat's shares. The last term bars a clash, as in Theorem W. Then each header gives a fresh salt, so the bucket sets are uniform and independent of the items needed, and false matches depend on Loc's hashes alone. Take a union bound on failed assignments over passes and headers.

No step asks that a need be unknown to the adversary, so drops, reorganizations and later spends leave the reads simulatable. ∎

The hypothesis on needs in (b) fails against a dishonest detection server. It answers after $\mathrm{bh}$, so it can pick the needs knowing the salt, and the term in $`\varepsilon_{\mathrm{ck}}`$ no longer bounds a failure of the assignment. Then the leakage gains each pass's *assignment bit*, which says whether it failed. Or XOR can send one query per need, as in Section 3 of [the light clients](cell-light-clients.md), at 8 times the servers' work. Section 0 there has a server's time for such queries.

#### Budgets and limits

A clone may spend a note's change again within the range, and each of the $g$ rounds follows one step of such a chain. Short ranges keep the chains short.

**Lemma G (generations).** A range of 8 blocks holds no note of positive value (its worth after any fee written beside it, as in rule S2) that is both made and spent in it. In a range of $P$ blocks, a chain of transactions, each spending a note of positive value made by the one before, has length at most $P/16 + 1$.

*Proof.* By C2, a note made at height $t$ is spent at $h + 11$ or later, where $h \ge t$ is a multiple of 8. So the second transaction lies at least 11 blocks into the range, and each later anchor is at least 16 above the one before. For length $j \ge 2$ this gives $`16j - 21 < P`$, and 8 divides $P$. ∎

A chain too deep for $g$ rounds waits for a reread, as does a receipt that dust has crowded out of the detection server's reply. A large transaction can span more than $u$ rows, and memos need longer rows or a fetch in the clear. Above all, a range's rounds check at most $gu$ notes, and the setting $(u, g, P)$ is visible. Less valuable notes can be spent only just after a reread, by streaming, or once better ones are gone. What such a wallet can pay depends on its disk and its voids, so beyond the budget it is [no longer stateless](../../goals.md#r39).

REP's traffic still grows with the chain. A query takes 4 bytes per column, so at $r = 2$ and $u = 32$ each pass on Cel [uploads](../../code/sets/memoryless-sync-barriers/keyed_reads.py) about 20 bytes for every cell of the range, against 200 for streaming it. Each range also has two hints of 17 MB, as much as streaming 22 blocks at 100 transactions per second. And $2^{20}$ columns of Cel hold 13.6 million cells, which is 1,817 blocks at that rate. At 50,000 per second it is under 4 blocks, less than the shortest range, so P1 voids every pass on Cel.

One server, or the network, can void every pass and send the wallet back to the stream. If the two XOR servers collude, even long afterward, they learn the needs, and the wallet cannot tell. Cheating in REP is never noticed either. If all $r$ servers cheat, they can fake a note's status, though not a credit, and they can learn a bit for each need and pass.

#### Opening only what is unspent

A third scheme, **LC**, is for nullifiers that change with the epoch, like the tags of Part I. The wallet asks only about tags of past epochs, which no version can still show, and settles for hit privacy. The server can open a request only if the tag in it has not been filed. In *laconic encryption*, a short digest commits to a table of public keys, and anyone who has the digest can encrypt to an index of the table. If no key is registered at that index, nobody can decrypt. So we register keys at the empty places of a Bloom filter.

There are $k$ bitmaps of $2n$ places, and a filed tag $t$ marks place $h_s(t)$ of bitmap $s$. Each unmarked place registers a key whose secret is public. The digests $`\mathrm{dg}_s`$ are bound to $\mathrm{rec}$ and proved correct once, for all wallets. To ask about $t$, the wallet encrypts $t$ and a reply key to the index $h_s(t)$ under $`\mathrm{dg}_s`$, for each $s$. A server that opens one of these ciphertexts can answer under the reply key.

**Theorem 3 (LC; sketch).** Assume that the proof of the digests is sound. Assume that, with public parameters from $\mathrm{XOF}(\mathrm{net}, \mathrm{text})$, ciphertexts to unregistered indices are pseudorandom even to whoever computed the digests. If $t$ is filed, then the request is pseudorandom. If it is not, and the $h_s$ are random functions independent of each other and of the tags, then the server opens the request except with probability $\beta^k$, where $\beta = 1 - (1 - \frac{1}{2n})^n \approx 0.39$.

*Proof sketch.* A filed tag has marked all $k$ of its places, so none of its indices is registered. For any other tag, each place is marked with probability $\beta$, and one unmarked place suffices. ∎

We have in mind the LWE scheme that [Döttling et al.](https://eprint.iacr.org/2023/404) give in their Figure 2. The index $h_s(t)$ is named after the parameters are fixed, which [our own laconic encryption](../delivery/monomial-tree-laconic-encryption.md) allows only at a loss that its sizes leave out. Even at those sizes a request is long. Our messages have 191 bits, so a ciphertext would carry a key under which $t$ and the reply key are sent. For one epoch's tags at 100 transactions per second, $\beta^k \le 2^{-40}$ [takes](../../code/sets/memoryless-sync-barriers/keyed_reads.py) $k = 30$ ciphertexts of 32.6 kB, or 1 MB for each note and epoch, and the proof of the digests covers 2.2 billion keys.

Beyond L0, the server learns the unfiled tags, grouped by note, and the number of false matches. It therefore sees births and repeat visits, and the periods in which notes stop being cleared give the age and number of a spend's inputs. An opened tag also links the session to any dropped version that showed it.

## Part III: the price of healing

Versions that share no nullifier cannot be linked by one, but any of them might have been mined. A later spend that relies on lookups must rule out each separately, so the faster a scheme heals, the more it must read.

**Theorem R (reads).** In the lookup model of Part I, Section 2, suppose that versions anchored at least $\Delta$ apart show no common point. Then evidence for a note of age $T$ looks up at least $T/\Delta - 1$ distinct points.

*Proof.* Take anchors at $\Delta, 2\Delta, \dots$ before the spend's, back to the note's birth. Versions at these anchors would file disjoint sets, all of which miss what the spend shows. Soundness puts a point of each in the evidence. ∎

To heal in two epochs, a note that is 103 epochs old, about a year, needs at least 51 reads. Forward tags take at most 52 with the records $P$, or 102 on $U$ alone. Slow healing is far cheaper. [Routed nullifiers](routed-nullifiers.md) heal in 129 epochs, and take about 5 reads plus less than one per year of age. By Sections 5 and 9 there, each 8.6 years past the first 2.45 adds one input to the circuit, of 221 hash calls at 100 transactions per second or 269 at 50,000. That is 26 or 31 per year, on tables of many epochs that third parties certify. On tables of one epoch it is 3,240 or 3,950.

Theorem 5(b) of that page and Theorem 2 of [non-spend over pruned epochs](pruned-epoch-nonspend.md) are similar bounds in other lookup models. [The barriers on healing](healing-exposed-nullifiers.md) give statistical forms, and [the random-oracle lower bounds](absence-oracle-floors.md) count hash calls.

## Part IV: leaks that the format forces

Some leaks owe nothing to sync. Anyone can run the validity check, so an observer who holds a transaction can try it on a chain that dropped it, one that has grown longer, or a fork. Zero knowledge cannot hide what the answers reveal.

A *format* has a public test $\mathrm{Valid}(y, C)$ of a version $y$ on a chain $C$, and a public update of the ledger's state from the body of $y$. It also has operations that need no secret. These merge proofs, *cut* part of a merge away, or *lift* a proof to a newer anchor. We sketch six consequences.

**F1 (life).** Whoever drops $y$ learns the last height at which some operation can make it valid. So if a version is certain to be dead after height $G$, strangers cannot lift it past $G$. Proving it again up to a later deadline $D$, without the signer, takes a secret that lives until $D$, and against that secret's holder the expiry is $D$. A censor sees whether a holder has extended it. None of this fixes the value of $G$.

**F2 (fee).** If a miner can compute the fee from $(y, C)$, so can anyone. Acceptance at fee $f$ shows that the signed cap on the fee is at least $f$, and a choice among levels of bid shows the level. Allowance AL3 of Part V admits this leak, so the cell design's posted price is a choice. Even under it, a payer can bid through a transparent output, a cell that pays the miner, or a side payment.

**F3 (count).** Let each of $M$ notes have a pending one-input version, and let a transaction spend a uniform set $S$ of $s$ of them. Afterward version $i$ is refused exactly when $i \in S$, since a note is spent once and [nobody else can block it](../../goals.md#z14). So the body encodes $S$, and its mean length is at least $(1 - \mathrm{negl}) \log_2 \binom{M}{s} - 2$ bits. At $M = 2^{40}$ and $s \le 128$, that [comes to](../../code/sets/memoryless-sync-barriers/keyed_reads.py) only about 4.3 to 4.8 bytes per input, against 1,189 per action in the cell design, half of [a cell's 2,378 bytes](../../code/systems/cell-design/traffic.out) with ML-KEM-1024.

Padding can blur the count. If $m$ cells need $m$ units and a fixed rule pads to at most $2m$, a size $z$ serves only $z/2 \le m \le z$. So $K$ sizes reach at most $m = 2^{K+1} - 2$, and $m \le 64$ needs 6 sizes. Showing $m$ exactly is allowed, but not forced.

**F4 (cuts).** If transactions are atomic and [strangers can cut merges](../../goals.md#r26), the valid cuts reveal how a merge divides into transactions.

**F5 (flow).** A public balance for the shielded pool (rule C5) shows the net flow into it. It does so for each transaction only because each has its own transparent items.

**F6 (anchor).** Forks test the anchor $h$, which is no earlier than the birth of any real input. It adds nothing to the time of release exactly when its distribution, given that time, is the same for all requests. Then all young notes must wait alike, which in the cell design takes 11 to 18 blocks.

A wallet's response to a drop leaks as well. If it still has the payment's openings and signatures, it can *renew*, by proving the same transaction id at a new anchor. If it has crashed and been restored, it cannot. The id covers a 192-bit nonce $N$, which Build derives from fresh randomness and which we take to be uniform.

**Proposition R (renewal).** Let a wallet whose state has survived renew a dropped version, in the censor's sight and before it decides, with probability $p$. Let a restored wallet run Build at most $q$ times by then. Then, barring a collision in the hashes of the id, a censor tells survival from Crash followed by Restore with advantage at least $p - q\,2^{-192}$.

*Proof.* The censor withholds the version, and watches for another with the same id, and so the same $N$. After Restore, Build reads only the keys, the chain, the request and fresh randomness, so each run repeats $N$ with probability $2^{-192}$. ∎

A renewal also puts lower bounds on the hidden deadline and fee cap. Never renewing is not enough to hide survival. A plain rebroadcast shows it, and so does a retry that keeps its old inputs where a restored wallet would pick others.

## Part V: what our games allow

### 1. Ten allowances

When we ask whether one of our designs suits a stateless wallet, its games may take the hypotheses below. Each gives the adversary some leakage, removes an event from its wins, or grants an assumption. The cited results show, each in its own model, how far the allowance is forced. For example, the leakage in Section 8 of [the cell specification](../systems/cell-specification.md) has items of AL1, AL3, AL5, AL6 and AL10, and its integrity games allow AL2.

- **AL1 (equal nullifiers).** The adversary learns which nullifiers are equal across the versions that it saw, dropped ones included, with their positions and all that follows from this. Such links may span any length of time, which is familiar from Zerocash, where a note has one nullifier for life. Theorem R prices a bound on the span, and Theorem 6 of [static nullifiers with public exclusion](static-nullifier-exclusion.md) bars one if spends are cleared without a key.
- **AL2 (uncoordinated copies).** It is no win that clones or retries on disjoint notes [pay twice](../wallets/paying-once.md), settling one debt with two valid payments. Nor is it a win that clones issue one address twice and its payers compare it.
- **AL3 (shape).** The adversary learns the number of actions, the public value, the fee, the policy for anchors and expiry, the timing and the network address (F1 to F3, F5 and F6).
- **AL4 (scanning).** A scan may take work linear in the chain for each account, whoever fills the blocks (Section B of [the barriers for stateless wallets](../wallets/memoryless-wallet-barriers.md)). Settings such as the birthday and the number of accounts come from the user, and need not follow from the seed.
- **AL5 (servers).** The adversary runs the servers that feed a host which does not validate. In every session it learns what they are asked or sent, and from where. It may lie or withhold.
- **AL6 (revealed keys).** A revealed key may open the account, and so may a payment's plan, once handed out. Keys are static, so what a key opens is given for all times.
- **AL7 (shared accounts).** These may need memory during a session, and a backup of the members' data, so that seeds alone do not recover them (Section D of the same barriers). Joint transactions may need one agreed digest to sign.
- **AL8 (delivery).** [Validity ignores ciphertexts](../../goals.md#z33), so delivery to payees and viewers may rest on whoever builds the output.
- **AL9 (randomness).** Fresh randomness may be assumed.
- **AL10 (public amounts).** Public amounts, in or out, are given with the links that they make (F5).

### 2. What we still ask of a wallet

Within these allowances we ask for [nine properties](../../goals.md#r39) of a wallet. They are goals of our own, and the first is that the wallet keeps no memory that matters. They pull against two savings of Tachyon, Zcash's proposed next protocol: [finding payments without a scan](../../goals.md#r28) and [sending a ciphertext only on first contact](../../goals.md#r35).

To see why, suppose that each output carries one public tag by which its payee looks it up, that sending does not read the chain, and that no payment is missed. The payee lists $q$ candidate tags without reading what senders have posted, and someone else's output matches with probability $p$. A stateless payer needs only the address. So anyone who holds the address can prepare $J$ payments to it, send none of them, and look for their tags on the chain. By Theorem 7(b) of [the barriers for stateless wallets](../wallets/memoryless-wallet-barriers.md), this recognizes the address's payments with advantage at least $1 - p - q/J$. If $q$ is polynomial and $p$ is small, such tags cannot go with both [stateless sending](../../goals.md#z19) and [harmless reuse of addresses](../../goals.md#z20).

Theorems 7(c), 8 and 9 there treat public placements in tables, exact linear tests and fixed probes. The general case is open for schemes that use public preprocessing, a router with its own key, payments that are costly to prepare, or some work for each payee on each transaction, like oblivious message retrieval, whose server holds no secret.
