# A wider hash-based signer, with quorums of up to sixteen

This page continues [the stateless hash-based signer](stateless-hash-signer.md), a variant of SPHINCS+C whose signatures are never published. A *device* holds a seed and signs when its user approves. The *host*, the untrusted computer that drives it, then proves that it has a valid signature under the key that owns the *note*, or coin, being spent. That signer has 128-bit hash values and 17 kB signatures, and an account can require at most two of its members to sign.

[The recursive design](../systems/recursive-design-specification.md) checks sums and signatures inside hash-based proofs that anyone can merge. Its signer has 192-bit values and 29 kB signatures, and an account can require up to sixteen members. The structure changes too, enough that the proofs do not apply as they stand. Here we carry them over, and ask what the wider parameters buy.

With the hash modeled as a random function, they buy 25 classical bits. For $2^{30}$ keys that each sign $2^{64}$ messages, the bound on forgery rises from 126.99 to 151.98 bits against classical attackers, and from 62.49 to 74.99 against quantum ones (Theorem B′). On this page, *bits* are $\log_2$ of the work at which a bound reaches 1, rounded down; at 1/2, the new figures would be 150.98 and 74.49. The reduction to properties of BLAKE3 itself (Theorem A′) gains only if those properties hold beyond BLAKE3's target of 128 bits. And since the messages are 256-bit hashes of payments, generic collisions limit any use in the ledger to about 128 classical bits. The quantum figure is also the signer's alone: the 79 kB proof that checks two signatures guarantees 66.9 bits (Section 6).

Both theorems cover quantum attackers whose signing queries are classical. But Theorem A′ counts honest signing as the attacker's work, so with the generic quantum values of its games it is vacuous at $2^{64}$ signatures, even for one key (Section 3). The step from signatures to spends (Proposition 1′) covers classical attackers, and assumes that witnesses can be extracted from proofs.

## 1. The idea

As in the 17 kB signer, a key is twelve layers of Merkle trees whose leaves are one-time keys. A one-time key is a bundle of short hash chains. It signs a digest by revealing one value on each chain, at a position given by one digit of the digest, and the signer searches for a digest whose digits have a fixed sum. Each one-time key signs for one tree of the layer below. Those of the last layer sign for $2^{64}$ *FORS keys*, each a group of small Merkle trees over secrets. A message's digest picks a FORS key and opens one secret in each of its trees.

Besides the wider values, there are three changes.

- **Pairs in place of roots.** A tree stops at the two nodes below its root, and the one-time key above signs that pair. The pair, its address and the search counter fill exactly one block of BLAKE3, so there is no need to compute the root first.
- **A slack digit.** A digest gives 76 digits, each from 0 to 3, and a 77th tops their sum up to 84. The search can then stop at any of four sums, 81 to 84, while the verifier still makes exactly 84 chain steps.
- **Test bits.** The signer also searches for a message digest in which 11 extra bits are zero, and the verifier accepts no other. A forger who is hunting for a digest whose secrets are all open must pass the same test, so each of its tries is $2^{11}$ times less likely to work. The signer pays 2,048 tries on average, about 1% of its work.

The test bits are what complicate the proof. In the standard game for message digests, the reduction names a message, and only then does the game draw the randomizer $R$ that is hashed with it. Our signer works the other way around. It draws $R$, and then tries counters $\gamma=0,1,\dots,255$ beside the message until a digest passes the test, moving to a new $R$ if none does. So the reduction would have to name the right counter before it sees $R$.

We renumber the counters so that the right one is always 0. Suppose that for some $R$ and message, counter 3 is the first to pass. Then 0 and 3 trade places:

| Counter | 0 | 1 | 2 | 3 |
|-|-|-|-|-|
| The real map gives | $\Delta_0$ | $\Delta_1$ | $\Delta_2$ | $\Delta_3$, which passes |
| The swapped map gives | $\Delta_3$, which passes | $\Delta_1$ | $\Delta_2$ | $\Delta_0$ |

Now the reduction always names counter 0, and each of its queries does the signer's whole search under one $R$. The game is the standard one, but it is played on a map of our own, which has the search inside it. With a random hash, matters are simpler still: the search reads only the test bits, so the rest of the digest that it picks is uniform.

### What it costs and where it stops

Signatures grow by three quarters, but they go only from the device to the host. The verifier's hashing, which is what the host must prove, grows by less than a quarter. A *call* is one compression of BLAKE3.

| | 17 kB signer | This signer |
|-|-|-|
| Bytes in a signature | 16,736 | 29,436 |
| Calls to verify | 1,348 | 1,663 |
| Calls to sign, on average | $2^{17.2}$ | $2^{17.5}$ |
| Million cycles to sign twice and compare | 223 | 301 |
| A proof of two signatures (Section 6) | 72 kB | 79 kB, at a lower soundness error |

The cycles are means for [the signer alone](../../code/shared/hash-tree-device), on an emulated Cortex-M4. With its self-tests, checks and display, [the whole wallet firmware](../../code/systems/recursive-design-specification/firmware.out) takes 317 million for a default payment, or 468 million if it signs three times.

The theorems need every one-time key to open just one digest. A fault can break this, and so can two builds of the firmware that search for that digest differently under one seed. If two such builds of our signer sign even one common message, the attack of [Castelnovi, Martinelli and Prest](https://eprint.iacr.org/2018/102) can forge at an expected cost of $2^{57.7}$ calls for the median key. Our message digest also omits the public key, so anyone who sees a signed message can make a second key, and convert honest signatures to it. Section 7 describes both problems.

## 2. The scheme

We keep the notation and games of [the 17 kB signer](stateless-hash-signer.md). A result without a prime, such as Lemma 2, is on that page, and Lemma 2′ is its counterpart here.

In brief, $H(P,w)$ is BLAKE3 of a key's public parameter $P$, a constant $\mathsf{id}$ and some 64-bit words $w$. The pseudorandom function $\Lambda$ is keyed BLAKE3, and it expands a seed into $P$, a subkey $K_1$ for secrets and a subkey $K_2$ for randomizers. Each hash in a key has an address $T$, whose second word is $\mathsf{ad}(s,l,r)=s+16l+2^{14}r$. The *type* $s$ is 1 for a chain step, 2 for the leaf of a one-time key, 3 for a tree node, 4 for the digest $y$ that a one-time key signs, 5 and 6 for FORS leaves and nodes, and 7 for a FORS key. The message digest $\Delta$ has type 8. A key's *table* lists the honest input and output at every address.

The scheme is that of Section 2 there, with the following changes.

1. *Parameters.* A *value* has $n=192$ bits. A one-time key has $v=77$ chains, and signs a digest of $n'=152$ bits with digit sum $d=84$. The layers have heights 5, 5, 6, repeated four times. A FORS key has $k=26$ trees, still of 256 leaves each. The function $H$ gives 64 bytes of output.
2. *The constant.* $\mathsf{id}$ is the hash of these, in order: the text "pq-sig192", padded to 16 bytes; the 32-byte ledger identifier; the bytes 77, 15, 84, 8, 26, 12 and the heights, with zeros up to byte 70; the bytes 11, 24, 39, 13, 4, 1, with zeros up to byte 80; and the bytes $b_j=\min(\max(\lfloor 77(2j+1)/168\rfloor-7,0),62)$ for $`j<84`$.
3. *Keys.* The account word $\mathsf{acct}$ and the optional randomness $o$ are fixed at 0 and are no longer inputs, so the limit $Q$ on a key counts messages. FORS tree $i$ uses $1024i$ in its addresses, in place of $512i$.
4. *Long inputs.* Type 1 appends $2^i$ in two words, low word first. Type 2 splits the chain ends into 0 to 38 and 39 to 76. Type 7 has two hashes, with $r=0$ and $r=1$, on the pairs of FORS trees 0 to 12 and 13 to 25.
5. *Pairs.* A *pair* is two values, left first. Every tree ends in the pair below its root. Only the top tree's pair is hashed to a root, which is the 32-byte public key $\mathsf{vk}$. A one-time key signs the pair $M$ below it, which in the last layer, $l=11$, is the two values of type 7.
6. *Counters.* A counter $`\gamma<2^{32}`$ enters as the word $2^{32}\gamma$, and addresses are held to $`r<2^{15}`$. A signature carries each counter in 4 bytes. Circuits take whole words, so the verifier $\mathsf{Vf}$ refuses a counter word whose low half is not 0.
7. *Digits.* The digest $y$ is cut from $H(P,\alpha\Vert(\mathsf{ad}(4,l,0)+2^{32}\gamma)\Vert M)$. Its words $y_0,y_1$ give the digits $a_i=y_0[i]+2y_1[i]$ for $`i<64`$, as before. The next 24 bits give $`a_{64+i}=y_2[i]+2y_2[12+i]`$ for $`i<12`$, and the slack digit is $`a_{76}=84-\sum_{i<76}a_i`$. The verifier accepts the set $\mathcal D$ of digests with $`0\le a_{76}\le 3`$. The signer searches for one in the subset $\mathcal W$ whose 77 digits fit the circuit's windows (Section 6), which has density $\pi=2^{-10.63}$.
8. *The message digest.* For a randomizer $R$ with words $\rho_0,\rho_1,\rho_2$, we put $\Delta=H(P,\rho_0\Vert(8+2^{32}\gamma)\Vert\rho_1\Vert\rho_2\Vert m)$, without $\mathsf{vk}$. It gives the index $I$ of a FORS key, then 26 bytes $J_i$ that select its leaves, and then 11 test bits, lowest first. We say that $\Delta$ *passes* if these are all 0. The verifier requires this, and allows any $\gamma$.
9. *The search.* The randomizer $R_j(m)$ is bytes $64j$ to $64j+23$ of $\Lambda(K_2;0,12,0,0,m)$. $\mathsf{Sign}$ takes the least $256j+\gamma$, with $`\gamma<256`$, for which the digest under $R_j(m)$ and $\gamma$ passes. Like the search at type 4, this one gives up after $2^{24}$ tries, and it then opens nothing.
10. *The signature* is $P$, $R$ and $\gamma$, followed by the same fields as before, for 29,436 bytes in all. A path lists its siblings lowest first, and the last one completes the pair. If bit $j$ of the leaf's number is set, the climbing value goes on the right at height $j$.

The verifier makes 1,308 evaluations of $H$, which come to 1,663 calls. To catch faults, the device computes each signature two or three times, at $2^{17.5}$ calls each. For random $H$, a search at type 4 gives up with probability $2^{-15270}$, and one at type 8 with probability $2^{-11821}$ if its randomizers are distinct. These figures and those of Sections 3 and 4 come from [one script](../../code/signing/recursive-hash-signer/figures.py).

Counters now share a word with addresses, so we first check that they cannot be mistaken for one another.

**Lemma 1′ (encodings).** The map from $(T,M)$ or $(R,\gamma,m)$ to the input of $H$ is injective, and $\mathsf{Vf}$ evaluates $H$ only on such inputs. The rest of Lemma 1 holds, and distinct pairs $(m,j)$ read disjoint output of $\Lambda$. Fact 1 holds too: if $y,y'\in\mathcal D$ have digits with $`a'_i\le a_i`$ for all $`i<77`$, then $y'=y$.

*Proof.* Since $`r<2^{15}`$, the low half of the second word determines $(s,l,r)$, and the verifier's test keeps counters out of it. The high half is $\gamma$ at types 4 and 8, and 0 at the others. In a FORS tree $`J<1024`$, so $r$ determines $i$. On $\mathcal D$ the digits sum to 84, so the inequalities force equal digits, and the first 76 digits determine $y$. ∎

Both security proofs start by following a forgery down from $\mathsf{vk}$. Lemma 2 finds one of four cases. The forgery reaches $\mathsf{vk}$ under another parameter $P'$ (Top), or holds a second preimage of a value whose honest input is public (Inner), or holds a preimage of a value whose honest input is secret (Edge), or has a digest $\Delta'$ that selects only opened leaves (Cover).

**Lemma 2′ (descent).** Lemma 2 holds for this scheme, with pairs in place of roots and the counter read as part of the message at type 4. In the case Cover, $\Delta'$ passes.

*Proof.* Let $P'=P$, and suppose that we meet no Inner. By the verifier's last test, its pair in layer 0 is the table's.

Now let its pair in layer $l$ be the table's. One member of the pair is the verifier's own output at that node's address, so types 3 and 2 lead down to the table's 77 chain ends. If the pair $M'$ that the verifier has from below is the table's $M$, we go on to layer $l+1$. Otherwise Fact 1 gives a digit above the honest one (or the honest search failed, and its digits are all 0), and that chain leads to an Edge, as in Lemma 2.

Below layer 11, type 7 gives the table's 26 pairs and type 6 its leaf values, so we end in Cover or in an Edge at an unopened leaf. The verifier has checked that $\Delta'$ passes. ∎

## 3. Fixed functions

Theorem A leaves BLAKE3 as it is, and charges each kind of forgery to a game. Top is a collision (CR). Second preimages go to a game on target collisions, $`\mathsf{TCR}^{*}`$, in which the counter of type 4 is already swapped with 0. Finding a secret goes to four games on the function $\mathsf F$ that hashes a single value. All of this carries over. The tweakable hash $\mathsf{Th}$ now has five members, on messages of 24, 48, 52, 624 and 936 bytes. The first is $\mathsf F$, and the third is type 4, with $y$ padded by zeros to a full value.

That leaves Cover, whose game is *interleaved target subset resilience* (ITSR). A keyed map sends a message to a set of FORS leaves at one index. For each message that the attacker names, an oracle draws a key and returns it. The attacker wins with a new pair of key and message whose leaves all lie among those of its queries.

For each $P$, we read $\Delta$ as such a map. Its key is $R$, its message is $(\gamma,m)$, and its index has 75 bits: $I$ together with the test bits. A digest that fails the test thus lands on an index that no signature uses. Given $(R,m)$, let $\tau$ swap 0 with the least $`\gamma<256`$ that passes, or be the identity if there is none. The swapped map $`\mathsf{Map}^{*}`$ applies $\tau$ to the counter first. We write $`\mathsf{ITSR}^{*}`$ for the advantage against it, with $P$ uniform and given first, and with at most $q_0$ queries, in which messages may repeat. Since the search is inside the map, this assumes no less than the security of the searched digest itself.

The number $q_0$ needs care. The reduction spends one query on each randomizer, and $\mathsf{Sign}$ may try $2^{16}$ of them for one message. But at $Q=2^{64}$, allowing $2^{16}Q$ queries would open so many leaves that anyone wins. A message should need only about 8.51 randomizers on average, so we allow slightly more than that, and pay a term $\delta$ for running out.

**Theorem A′ (fixed functions).** Take $N$ keys with independent uniform 256-bit seeds, each signing at most $Q$ messages, and any $q_0$. Let $G_2$ be the game of Theorem A in which one key has uniform $K_1$, $K_2$, $P$ and randomizers. Let $\delta$ bound the probability that in $G_2$, $\mathsf{Sign}$ tries more than $q_0$ randomizers under that key, over all its distinct messages. Then, with the conventions of Theorem A,

```math
\mathsf{Adv}\le\mathsf{CR}+N(3\mathsf{PRF}+\mathsf{ITSR}^{*}+\delta+\mathsf{TCR}^{*}+2\mathsf{UD}_{\mathsf F}+\mathsf{PRE}_{\mathsf F}+\mathsf{DSPR}_{\mathsf F}+2\mathsf{TCR}_{\mathsf F}).
```

Suppose further that for every $P$ and $m$, a fraction of at least 0.1175 of all randomizers have a passing $`\gamma<256`$. Then $`\delta<2^{-2^{43}}`$ at $Q=2^{64}$ and $q_0=8.52Q$.

*Proof.* In the hop to $G_2$, the PRF oracle takes $(m,j)$, so that all $R_j(m)$ become uniform. By Lemmas 1′ and 2′, the steps Top, Hit, Leaf and Chain of Theorem A stand. Their reductions can still build the table from the bottom up, because a pair is two earlier answers, and all 77 digits depend only on lower layers.

*Cover.* To sign a new message $m$, the reduction asks its oracle for $(0,m)$ until the answer passes, at most $2^{16}$ times. The keys that it gets serve as $R_0(m),R_1(m),\dots$. An answer passes exactly if some $`\gamma<256`$ does, and it is then the digest that $\mathsf{Sign}$ would choose. At most 256 calls find $\tau$, and with it the real counter. So the reduction runs $G_2$ until it has used $q_0$ queries.

Given a forgery on $m'$ with randomizer $R'$ and counter $\gamma'$, it outputs $(R',(\tau(\gamma'),m'))$. This is new, because $m'$ is. Since $\tau$ is its own inverse, $`\mathsf{Map}^{*}`$ sends it to the leaves of $\Delta'$, which are all opened.

*Running out.* Each randomizer has a passing counter with probability at least 0.1175, whatever came before. To run out, $\mathsf{Sign}$ must see fewer than $Q$ successes in $q_0$ tries, and a Chernoff bound gives the figure. ∎

For a random function, the expected fraction is $1-(1-2^{-11})^{256}=0.11753$. For BLAKE3 the condition is an assumption of a different kind from the games: it is a count over all randomizers, for every $P$ and $m$, which no test can confirm. We do not know whether it can be dropped.

If the signer drew a new $R$ on each try, no swap would be needed, but $\delta$ would still be there. The tries that fail give nothing away, yet the game would count every one of them as a query that opens leaves. Close to $2^{11}Q$ queries would then be spread over the $2^{75}$ indices, which puts as many on each index as the $Q$ passing queries put on each of the $2^{64}$ indices in use. In that game a digest can win without passing, which throws away the 11 bits that the test adds.

### What the bound gives

To turn the theorem into bits, we must assume a value for each game at time $\xi$, counted in calls. The simplest choice takes them all at BLAKE3's 128-bit target. That gives the same figures as for the 17 kB signer.

The other choice takes each game on $H$ at the generic value for its width. Then $`\mathsf{TCR}^{*}`$ is $\xi2^{-152}$, set by the length of $y$, and the games on $\mathsf F$ sum to $7\xi2^{-192}$, with PRE counted twice. After $2^{64}$ signatures, a uniform digest selects only opened leaves with probability $X=2^{-143.29}$, so we take $`\mathsf{ITSR}^{*}`$ as $\xi2^{-154.2}$, about $2^{-11}X$ per call. The published formulas are stated for uniform maps, which the two swapped maps are not. So we count per call of $H$, and only for the reductions built here. For a uniform $H$ and a classical attacker, the proof of Fact 2 in Section 5 of [the 17 kB signer](stateless-hash-signer.md) then gives these values. For $`\mathsf{ITSR}^{*}`$, a search reads only test bits, so the passing digests are otherwise uniform, and the forger's digest must pass and be covered. An evaluation names its message, which has at most $2^{16}$ randomizers, so meeting one before it is drawn adds $\xi2^{-176}$.

At these widths, a 128-bit PRF term would dominate. So the last row also supposes that keyed BLAKE3 is a PRF to 165 bits against the proof's distinguishers, which ask only the signer's inputs, fewer than $2^{69}$ per key. That is a hypothesis of the calculation, enough to put the term out of the way. The limit on inputs matters, because $\Lambda$ first compresses each to a 256-bit chaining value, where two of about $2^{128}$ inputs would collide. Within the limit, a generic search for any one of these values costs at least 187 bits, against 256 for the key.

| Classical bits from Theorem A′ | One key | $2^{30}$ keys |
|-|-|-|
| All games at 128 bits | 124.4 (124.0) | 94.4 (94.0) |
| Games at their widths, PRF at 128 | 126.3 (125.3) | 96.4 (95.4) |
| Games at their widths, PRF at 165 | 128.4 (128.4) | 121.7 (121.7) |

The figures in parentheses are for the derived seeds of Section 5, with the three further PRF terms at the row's strength. For the last row, we also limit the attacker to $2^{69}$ inputs under each secret of that derivation. The 128.4 is set by collisions, and the drop from left to right is the proof's factor $N$.

The time $\xi$ includes honest signing, so an entry of $b$ bits is vacuous past $2^{b-17.5}$ signatures in all. For 94.4 that is about $2^{77}$, short of the $2^{94}$ that $2^{30}$ keys may make. The last row survives that load, with a bound of about $2^{-10}$. The figures leave out the time that the reductions spend in advance, building a key's table ($2^{78.1}$ calls, and under $2^{83}$ bytes). Counting it would add $2^{-46}$ per key to the bound with all games at 128 bits, and $2^{-73}$ at their widths.

Against quantum attackers, we can carry over the values in Section 5 of the 17 kB signer at our widths, with the same reservations, counting calls of $H$ and neglecting $\mathsf{CR}$. The terms that matter are $32q^22^{-152}$ for $`\mathsf{TCR}^{*}`$, $q^22^{-154.2}$ for $`\mathsf{ITSR}^{*}`$, $24q2^{-96}$ for $2\mathsf{UD}_{\mathsf F}$ and $36q2^{-93.5}$ for the three PRF terms, taken at the 187 bits above. They give 73.4 bits for one key and 57.6 for $2^{30}$ keys. Honest calls count in $q$, so these figures are vacuous past about $2^{56}$ and $2^{40}$ signatures in all.

## 4. Random functions

Now let $H$ and $\Lambda$ be independent random functions. For BLAKE3, with its keyed mode and a 64-byte output, [the page on hash modes](../systems/hash-modes.md) assumes this only up to 128 bits, so higher figures describe the model. The attacker makes $q$ quantum queries and $c$ classical evaluations. Here $c$ includes the 1,308 that verify the forgery, and omits those that only verify an honest signature. Let $f_u$ be the fraction of all choices $`(I,J_0,\dots,J_{25})`$ whose leaves are opened by $Q_u$ uniform digests.

**Theorem B′ (random functions).** Take $N$ keys with independent uniform 256-bit seeds, and fix $\mathsf{id}$ and a limit $Q_u$ for each key $u$ in advance. A forgery under key $u$ counts if that key signed at most $Q_u$ messages, whatever the other keys did. Put

```math
\varepsilon_1=\max(2^{-176},N2^{-256}),\qquad\varepsilon_2=\mathbb E\max(2^{-152},N2^{-256},2^{-11}\max_uf_u),\qquad\varphi=5N^22^{-257}.
```

Then, with classical signing queries and adaptive corruption of seeds,

```math
\sqrt{\mathsf{Adv}}\le 2q(\sqrt{\varepsilon_1}+\sqrt{\varepsilon_2})+\sqrt{c(\varepsilon_1+\varepsilon_2)+\varphi}.
```

The term $\varepsilon_1$ is for guessing a seed, a subkey or a randomizer that the signer has not yet used. It relies on $o$ being fixed: if the attacker could choose that word, our proof would give only $2^{-112}$. The term $\varepsilon_2$ is for hitting a public value or a covered digest, or guessing a secret of the table, and $\varphi$ is for a tie between two keys.

*Proof.* We give the changes to the proof of Theorem B, which hides the honest points of the two functions in two hops, from world 0 to world 2. Each 64-byte block of the output of $\Lambda$ is now a point of its own, and all outputs have 512 bits.

*World 0.* The honest points of type 8 are all that the search might try: $(P_u,R_j(m),\gamma,m)$ for $`j<2^{16}`$ and $`\gamma<256`$.

*World 1* releases the points of $(u,m)$ when key $u$ is asked to sign $m$, or is corrupted. Until then, no $R_j(m)$ is read. A point determines $m$, and through $P$ it determines $u$. To be hidden it must therefore meet one of $2^{16}$ values of 192 bits, which has probability at most $2^{-176}$.

*Lists.* Split the function $H'$, which gives the outputs at honest points of type 8, into the test bits and the rest. While $u$ is uncorrupted, nothing has read $H'$ under $P_u$ at a new $m$. The search reads only test bits, so the rest is uniform at the point that it chooses. We may therefore take it from a list of $Q_u$ digests drawn in advance, or draw it afresh once the list has run out.

*World 2.* At type 8, the target set $Y$ holds the outputs that pass and that list $u$ covers, a fraction $2^{-11}f_u$ of all. The probability that a point is hidden is at most $2^{-152}$ at type 4, $N2^{-256}$ at the top, and $2^{-191}$ at any other address.

*No forgery is left.* Apply Lemma 2′ in place of Lemma 2. In Cover, $m'$ was never signed and $\Delta'$ passes, so its point is unreleased and marked. ∎

The attacker can pick whichever key has been unluckiest in its digests, and Lemma 4 bounds that maximum through a second moment, here $X_2=2^{-253.07}$. For $N=2^{30}$ and $Q=2^{64}$, its threshold $\vartheta=2^{-141}$ gives $\varepsilon_2\le 2^{-152}+2^{-158.7}$. So it is the 152-bit digest $y$ that sets the bound.

A stateless device cannot enforce $Q$, so the table shows how the bound decays past it, with the best $\vartheta$ for each row. Entries are classical / quantum bits, the latter for $c\le 2^{20}$. The last two rows are for $Q=2^{64}$ and users' seeds of min-entropy $\kappa$, by Lemma 7′(b) below.

| Bits from Theorem B′ | One key | $2^{30}$ keys |
|-|-|-|
| $Q=2^{64}$ | 151.99 / 74.99 | 151.98 / 74.99 |
| $Q=2^{65}$ | 143.6 / 70.8 | 143.3 / 70.6 |
| $Q=2^{66}$ | 131.2 / 64.6 | 131.1 / 64.5 |
| $Q=2^{68}$ | 100.5 / 49.2 | 100.5 / 49.2 |
| $Q=2^{70}$ | 63.0 / 30.5 | 63.0 / 30.5 |
| $\kappa=192$ | 151.99 / 74.99 | 151.98 / 74.94 |
| $\kappa=128$ | 127.99 / 62.99 | 97.99 / 47.99 |

The last entry is the generic cost of guessing any one of $2^{30}$ seeds of 128 bits. There $\varphi$ also rises, to about $2^{-68}$.

Unequal limits are useful because hosts make many keys that sign very little (Section 5). Say that such a key signs at most 32 messages, of which $g_I$ land on index $I$. Then $f_u\le 2^{-64}\sum_I(g_I/256)^{26}\le 2^{-142}$, which is always below $\vartheta$. The proof of Lemma 4 adds up, key by key, the mean excess of $f_u$ over $\vartheta$, and such a key adds nothing. So adding $2^{46}$ such keys only raises $\varphi$, which stays below $2^{-162}$.

A random function on whole inputs hides the 256-bit chaining values between blocks. Appendix E of [the page on the design's block proofs](../short-proofs/graded-tower-seal.md) gives a form of the theorem in which the cipher inside BLAKE3 is ideal on the signer's kinds of call, and the attacker may call it directly. That form needs every key to keep its limit, and does not cover derived keys. For $2^{30}$ keys that sign $2^{64}$ messages each, it gives 151.99 classical bits, and 74.95 quantum bits beside $2^{72}$ classical calls. But honest chaining values may coincide, which raises the term that needs no attacker from $`\varphi<2^{-194}`$ to $2^{-57.3}$.

## 5. From one seed to many keys

Up to this point, no two keys have shared a seed. In the design, a user holds one seed $\hat s$, and one function, $\Phi$, reads it. It is SHA-256 under numbered tags. Each tag is used with inputs of one length only, so no input can extend another (Appendix A of [the specification](../systems/recursive-design-specification.md)). A master secret $s_0$ comes from one tag, and the *siblings* are the values at all other tags and arguments. They key other parts of the wallet, for example its coins in the transparent pool.

The rest of the derivation uses the ledger's hashes $\Psi_j$, which are BLAKE3 under distinct names. An account with label $\ell$ has the secret $\mathsf{sk}=\Psi_3(s_0,0,\ell)$ if it belongs to one device, and $\mathsf{sk}=\Psi_3(s_0,1,\ell)$ if it is shared among several. Its signing seed is $\Psi_4(\mathsf{sk},5,1)$. With 2 or 3 as its second argument, $\Psi_3$ gives shares of view keys, and the key of a MAC by which the device recognizes the accounts that it has joined.

In the *derived game*, there are $N_0$ devices with independent seeds $\hat s$, and the attacker opens up to $N_1$ accounts on each by naming their kinds (0 or 1) and labels. Each secret enters only its own step of the derivation. The attacker may see the siblings, $\Psi_3(s_0,\cdot)$ at arguments that name no account, and $\Psi_4(\mathsf{sk},\cdot)$ away from $(5,1)$. These include the view and MAC keys. It may corrupt a device, which returns $\hat s$, or take an account's $\mathsf{sk}$. It wins by a forgery for an account where it has done neither.

**Lemma 7′ (derived seeds).** In the derived game:

- (a) For uniform 256-bit $\hat s$, Theorem A′ holds with $N=N_0N_1$ and three more PRF terms per key, for $\Phi$, $\Psi_3$ and $\Psi_4$ under a secret argument.
- (b) Let those three functions be random too. Let the seeds $\hat s$ have min-entropy $\kappa\le 256$, and be independent of each other, of the attacker and of the functions. Let $N$ bound both the number of devices and the number of accounts. Number the accounts in the order in which they are opened, and fix a limit $Q_u$ for each number. Then Theorem B′ holds with a third term $\varepsilon_0=N2^{-\kappa}$ beside $\varepsilon_1$ and $\varepsilon_2$ in both sums, and with $\varphi$ raised by $N^2(2^{-\kappa}+2^{-256})$.
- (c) Both hold even if the attacker sees $\Lambda$ under a signing seed at the inputs that derive keys (type 11) for another $\mathsf{id}$.

*Proof.* (a) Replace $\Phi$ on $\hat s$ by a uniform function, and then follow Lemma 7(a).

(b) In the first hop of Lemma 7(b), hide the points of $\Phi$ at $\hat s$ as well as the slices $\Psi_3(s_0,\cdot)$. Neither $\hat s$ nor $s_0$ is then read before corruption, so a point is hidden with probability at most $N2^{-\kappa}$. The raised $\varphi$ covers ties among the $\hat s$, the $s_0$ and the $\mathsf{sk}$. The attacker has the MAC keys, and so makes MACs itself.

(c) These inputs hold another $\mathsf{id}$, so they differ from all that the scheme uses. In (a), the first PRF hop takes their outputs from its oracle. In (b), we add them to the honest points of $\Lambda$, which world 1 hides until the key is corrupted. A query meets one only by naming the seed, which $\varepsilon_1$ already covers. ∎

By (c), running the 17 kB signer on the same signing seed does this signer no harm. But any use of $\hat s$ beyond deriving $s_0$ and the siblings is outside the lemma.

Hosts have keys too. A payment that spends no note is signed by the host, under a key that it derives from secrets of its own and the request to pay. That derivation is covered, for random functions, by the lemma on hosts' keys in Appendix E of [the page on the design's block proofs](../short-proofs/graded-tower-seal.md). The request does not fix the final transaction, so it is only policy that such a key signs one message. By Theorem B′, a key that exceeds its limit harms no other.

### What a key is bound to

- **The ledger.** An account's $\mathsf{sk}$ and signing seed depend on the network and the ledger identifier, through $\Psi_3$, but $s_0$ depends only on the network. To cover several ledgers on one seed, read these two as further arguments of $\Psi_3$. Each network then has an $s_0$ of its own, and none of these counts as a sibling. No $\mathsf{id}$ may equal any ledger identifier, or else $H$ and the $\Psi_j$ could share inputs.
- **The parameters.** $K_1$, $K_2$ and $P$ depend on $\mathsf{id}$, which now also holds the number of test bits, the width and both splits. Only its text binds the limits of the searches, the use of pairs and the layouts, so a change to those needs a new text. Circuits contain $\mathsf{id}$ as a constant.
- **Not the rules or the members.** No key depends on the *branch*, the set of consensus rules in force, or on an account's other members. The signed message does, through the transaction. So $Q$ counts a key's messages over all branches and all accounts with its label.

Secrets and randomizers do not depend on $P$, so the device must derive $P$ itself and never take it from a host.

## 6. Inside the proof: routing and quorums

The design has two ways to prove. In the *recursive* one, each step verifies its children's proofs and hands a hash of its result to its parent. The *bounded-depth variant* has a fixed number of levels (Section 8 of [the end-to-end analysis](../systems/recursive-design-end-to-end.md)). In both, a signature is checked by the same constraints, which we call a *slot*.

The bounded-depth variant's proof of two slots has [79,326 bytes](../../code/short-proofs/graded-tower-seal/proofs/files.out) (Section 5 of [the design's inner proofs](../short-proofs/recursive-inner-proofs.md)). By [the polynomial-multiplier test](../short-proofs/reed-solomon-polynomial-multipliers.md), its soundness error is at most $2^{-136}$ per round, against $2^{-132}$ for the 17 kB signer's proof of 72 kB. Against a quantum search for a lucky challenge, beside $2^{80}$ classical calls, $2^{-136}$ gives [66.9 bits](../short-proofs/graded-tower-seal.md), below the signer's own 74.99. With published Reed–Solomon bounds in place of Theorem 1(b) of the multiplier test, the 79 kB proof has a weaker guarantee, of 39 bits per round. Further arguments of ours raise it to 46 (S′ in Section 6 of [the page on folded openings](../short-proofs/folded-tower-openings.md)), or to 54.8 with an extractor that list-decodes (Appendix F of [the page on the graded tower](../short-proofs/graded-tower-seal.md)).

### Routing

A layer's verifier makes 84 chain steps, but on chains that depend on $y$. So the circuit has 84 fixed hash calls, or *rows*, and the prover routes the steps into them. Row $j$ either feeds the next row or ends one of the 15 chains in its *window*, $b_j$ to $b_j+14\le 76$. A tag $2^i$ travels with each value and names its chain. Values now have three words, and tags two.

The one new point is that no hash outputs the slack digit. The prover supplies its two bits, which extend the digits' low and high bits to 77-bit strings $\bar y_0$ and $\bar y_1$. Constraints (1) and (2) of Lemma 5, which link the rows, are unchanged. Constraint (3), which matches the tags to the digits, reads $\bar y_0$ and $\bar y_1$. The others are:

- (4′) The Hamming weights satisfy $\lvert\bar y_0\rvert+2\lvert\bar y_1\rvert=84$.
- (5) The 13 counter words have low half 0, $\Delta$ passes, and the top hash gives $\mathsf{vk}$.

**Lemma 5′ (routing).** A solution of a slot's constraints gives a signature that $\mathsf{Vf}$ accepts. An accepted signature with $y\in\mathcal W$ in every layer gives a solution.

*Proof.* The sum in (4′) is below 232, so the circuit's addition cannot wrap around. Hence the prover's two bits spell the slack digit, and $y\in\mathcal D$. The proof of Lemma 5 now applies to 77 chains, and (5) makes the verifier's other tests. ∎

### Accounts and payments

An account has up to 16 *seats*, each holding a key. Its account key $\mathsf{avk}$ is a hash of a threshold $\mathsf{thr}$ and the root of a Merkle tree over the seats, among other fields. It is *honestly made* if an honest party computed it from all the leaves. A slot is *seated* if it shows a path from its key to that root. For an honestly made $\mathsf{avk}$ it then holds that seat's key, short of a collision or a preimage of 0 (Lemma 6).

A payment has $`n_c<2^{16}`$ *groups* of four actions, where an action spends or creates a note. Each of a group's four positions carries an *owner*, a blinded hash of the paying account's key. For a spend it is the owner of the note spent, and elsewhere it is a filler. Group $`e<n_c`$ publishes

```math
A_e=\Psi(\Psi(\mathsf{bl}_e,\text{four owners}),\text{rest}),
```

where $`\mathsf{bl}_e`$ is a blind and each $\Psi$ has its own name. The payment's identifier $\mathsf{tx}$ hashes all the $A_e$. The statement $\mathsf S$ for group $e$ opens its owners to a single $\mathsf{avk}$, and asks for that account's signatures on $\mathsf{msg}=\Psi(\mathsf{tx},\mathit{lo},\mathit{hi})$, for a range of groups $`\mathit{lo}\le e<\mathit{hi}`$.

No proof has more than two slots. A larger quorum must therefore be spread over several proofs, and the danger is that one member is counted in two of them. The two ways to prove solve this differently.

### A running tally, with recursion

Recursive steps pass along a *tally*, the hash of four things: the number $\mathsf{need}$ of signatures still owed, a 64-bit word $\mathsf{set}$ that marks the seats already counted, $\mathsf{msg}$ and $\mathsf{avk}$. With threshold 3, say, one step might count seats 7 and 2, and output $\mathsf{need}=1$ and $`\mathsf{set}=\{2,7\}`$. Any other member can then finish. The rules are these.

- A step either opens $\mathsf{avk}$ and starts from $(\mathsf{thr},\emptyset)$ with $\mathsf{thr}\ge 1$, or *continues* a string taken from a child's output, which it opens as a tally.
- Every slot verifies a signature on some $m$ under some $\mathsf{vk}$ and outputs a hash of both, which the step opens. A slot is *active* or *idle*.
- The slots of a step act in turn, each on the tally that the one before it left. An active slot opens $\mathsf{avk}$ and is seated outside $\mathsf{set}$. It needs $m=\mathsf{msg}$, $\mathsf{need}\ge 1$ and $`\mathsf{set}<2^{16}`$. It adds its seat to $\mathsf{set}$ and lowers $\mathsf{need}$ by 1.
- A step that only counts has one or two slots, and *exports* its tally. It may first set all 64 bits of $\mathsf{set}$, which forgets who signed and bars any further active slot.
- A *release step* has one slot and handles up to 16 groups. For each, it opens the owners to $\mathsf{avk}$ and checks the range, as $\mathsf S$ asks. It accepts the group if $\mathsf{need}=0$ in a tally on that $\mathsf{msg}$ and $\mathsf{avk}$.

**Lemma 6′ (tallies).** Take witnesses for a sequence of steps, in which each continued string is 0, an earlier export, or a hash under another name. For any tally on an honestly made $\mathsf{avk}$, the steps that lead to it hold valid signatures on $\mathsf{msg}$ at $\mathsf{thr}-\mathsf{need}$ distinct seats in $\mathsf{set}$, or else the witnesses give a collision or a preimage of 0. Conversely, if $\mathsf{thr}\ge 1$, signatures returned by $\mathsf{Sign}$ at any $\mathsf{thr}$ distinct seats reach $\mathsf{need}=0$, in any order.

*Proof.* Use induction on the slots. A continued string opens as a tally. If it were 0, that opening would be a preimage of 0, and if it were a hash under another name, a collision. So it is an earlier export, with the same entries. Likewise $\mathsf{avk}$ and the slots' outputs open in only one way. An active slot lowers $\mathsf{need}$ and adds a seat that was outside $\mathsf{set}$. It is seated, so it holds that seat's key, and its signature is valid by Lemma 5′. Every other move keeps $\mathsf{need}$ and can only enlarge $\mathsf{set}$. For the converse, let idle slots repeat a signature. ∎

### A ring of bounds, without recursion

In the bounded-depth variant, each group has its own proof of $\mathsf S$, with two seated slots that hold signatures on $\mathsf{msg}$, at seats $p_0$ and $p_1$. For $\mathsf{thr}\le 2$ this is the statement of Lemma 6, with $`p_0<p_1`$ in every group if $\mathsf{thr}=2$. For more, the proofs cannot pass anything to each other, and they must not publish their seats. But each can open its neighbor's $A_e$, so we hide a boundary there.

Say that seats 1, 4, 6 and 9 are to sign, over two groups. Group 0 commits in $A_0$ to the bound 4, and its proof shows that $`1<4\le 4`$. The proof for group 1 opens $A_0$ too, finds the bound, and shows that $`4<6<9`$. The four seats rise, so they are distinct.

In general, the *spread rule* for $\mathsf{thr}>2$ gives the slots of group $e$ the numbers $2e$ and $2e+1$. For a hidden bound $\beta$ and a blind $z$, put $\Gamma(z,e,\beta)=\Psi(\Psi(z,e,\beta,2),\mathit{lo},\mathit{hi})$. Then $\mathsf S$ also asks for the following, on 64-bit words.

- The group's blind is $`\mathsf{bl}_e=\Gamma(z,e,\beta)`$, and $`\mathsf{thr}\le 2\,\mathit{hi}`$.
- The previous group's $`A_{e-1}`$ opens to a blind $\Gamma(z',e-1,\beta')$ and a first owner under $\mathsf{avk}$. The groups form a ring, so at $e=0$ it is $`A_{n_c-1}`$ that opens, with $\mathit{hi}-1$ in place of $e-1$.
- Seats rise over the slots numbered below $\mathsf{thr}$. That is, $`\beta'<p_0`$ if $`0<2e<\mathsf{thr}`$; $`p_0<p_1`$ if $`2e+1<\mathsf{thr}`$; and $p_1\le\beta$ if $`2e+2<\mathsf{thr}`$.

**Lemma 6″ (spread rule).** Suppose that *all* groups of a payment have witnesses for this $\mathsf S$. Then for each group with an honestly made $\mathsf{avk}$, they hold valid signatures on its $\mathsf{msg}$ at $\max(1,\mathsf{thr})$ distinct seats, or give a collision or a preimage of 0. Conversely, let $\mathsf{avk}$ own all groups, with $\mathsf{thr}\le 2n_c$. Any $\max(1,\mathsf{thr})$ members, chosen before $\mathsf{tx}$ is fixed, can supply witnesses from the signatures that $\mathsf{Sign}$ returns, with range $(0,n_c)$ and $\beta=p_1$.

*Proof.* For $\mathsf{thr}\le 2$ this is Lemma 6. Let group $e$ have $\mathsf{thr}>2$. The two openings of $`A_{e-1}`$, by groups $e$ and $e-1$, agree, so group $e-1$ has the same $\mathsf{avk}$. It therefore opens its blind as a $\Gamma$ too, so it has the same range, and its bound is $\beta'$. Go on around the ring. At group 0 the range gives $\mathit{lo}=0$, and its opening of the last group gives $\mathit{hi}-1=n_c-1$ as words, so $\mathit{hi}=n_c$. So all groups have one $\mathsf{msg}$, no number wraps around, and all slots numbered below $\mathsf{thr}$ exist. Their seats rise within each group, and from one group to the next by $`p_1\le\beta<p_0`$. For the converse, sort the members, and repeat a signature in the spare slots. ∎

The ring is less flexible than the tally. Sixteen signers need eight groups, and so eight proofs of $\mathsf S$, 635 kB in all, beside eight proofs of 79 kB about the groups' actions. As the proof shows, an account with $\mathsf{thr}>2$ must own every group of the payment, so it cannot [pay jointly](../wallets/co-funded-bundles.md) with another account. And the bounds are hashed into $\mathsf{tx}$, although devices do not see them, so if a member drops out, everyone may have to sign again. [Our prover](../../code/short-proofs/graded-tower-seal/proofs/quorums.out) makes payments under this rule with 3 to 16 signers, and its witness fails the constraints when the same two sign in every group.

### From signatures to spends

To rule out the theft of a note, two things are needed: the witnesses of an accepted payment, and a link between its signed message and what the devices displayed. For the first we rely on an assumption. A circuit that evaluates its own challenge hash puts us outside the random-oracle model, and extraction becomes an assumption, as it generally is for [recursive proofs](../../07-recursion.md).

It also has to allow for the *simulation trapdoor*. Following [Feige, Lapidot and Shamir](https://doi.org/10.1137/s0097539792230010), twelve of the 16 recursive circuits accept a hash preimage of a fixed constant in place of a witness. The constant is public and nobody generates a secret, but whoever found a preimage could forge proofs.

Beside $\mathsf S$, each group has a statement $\mathsf V$ about its actions. We take its rules V1 to V7, the format of notes and the device's check D1 from [the design's ledger](../systems/recursive-pruned-ledger.md) and [the base ledger](../systems/hash-signature-ledger.md) under it.

**(I1′) Extraction.** For every feasible classical attacker there is a feasible classical extractor $\mathcal B$, which runs after the attacker stops. It reads the attacker's view, all provers' randomness and the devices' past replies, but makes no requests and holds only stolen seeds. Let a feasible rule pick one accepted payment at the end of the run. Then $\mathcal B$ outputs witnesses of V1 to V7 and of $\mathsf S$ for all that payment's groups, except with probability $\varepsilon_x$. They are witnesses under the circuits of the payment's branch, which use this signer. In the recursive case, those of $\mathsf S$ form a sequence of steps that meets the hypothesis of Lemma 6′, in which a release step accepts each group. There $\mathcal B$ may output, in place of the witnesses, a collision, or a preimage of 0 or of the trapdoor constant.

The link can be proved. Call a note *honest* if an honest party recorded it, with its keys, under an honestly made $\mathsf{avk}$. A payment *shows* two words for each action, which for a spend are *nullifiers*, the values that mark the note as spent. A *run* is a request that a device checks and displays and that its user approves. By D1, the device recomputes $A_e$ for every group in the range from the notes that it displays.

**Lemma (I2) (signers saw the note).** Let honest keys sign only in runs, and there only the run's $\mathsf{msg}$. Let a payment with witnesses show a nullifier of an honest note. From the witnesses, the runs and the honest records, a fixed program finds a collision or a preimage of 0, or else two things hold. The $\mathsf S$ of the group that shows the nullifier opens that note's $\mathsf{avk}$. And each honest key that signed its $\mathsf{msg}$ did so in a run that displayed this payment and the spend of this note, at some value.

*Proof.* List the hash calls of the witnesses, the runs and the records, with those that give $\mathsf{tx}$ and the nullifier. If two different calls have one value, or one has the value 0, the program outputs them. Otherwise a value fixes the name and the arguments of its call.

Let position $p$ of group $e$ show the nullifier. By V6, the words of an output are values under other names, so the action is a spend, and the word is a nullifier of the note in the witness of $\mathsf V$. A nullifier fixes all of a note but its value, the owner included (Lemma 2(b) of the base ledger). By V3 that owner is the one at position $p$ under $A_e$. The witness of $\mathsf S$ opens the same $A_e$, so it opens this owner, and an owner fixes its account key.

Now let an honest key have signed this $\mathsf{msg}$, in some run. The message fixes $\mathsf{tx}$, $\mathit{lo}$ and $\mathit{hi}$, and $\mathsf{tx}$ fixes the signed data with every $A_j$. So the run displayed this payment. Since $`\mathit{lo}\le e<\mathit{hi}`$, it computed $A_e$ from displayed notes, and its opening agrees with that of $\mathsf V$ down to the kind and the commitment at position $p$ (Lemma 2(c)). The commitment fixes the displayed note as the one in the witness (Lemma 2(a)), which is the honest note up to its value. ∎

**Proposition 1′ (theft).** Assume (I1′). Let devices be keyed and corrupted as in the derived game, and let honest ones compute $\mathsf{Sign}$ exactly and sign as in Lemma (I2). Let their checks and their other replies use only public keys and values that the derived game shows. Call a seat *corrupt* unless its key is one that an uncorrupted device gave out, as this signer's key under this $\mathsf{id}$, for one of its accounts, and the attacker has not taken that account's $\mathsf{sk}$. A seat has *approved* if its key signed in a run that displayed this payment and the spend of this note. A *theft* occurs if a payment that shows an honest note's nullifier has been accepted and, when the attacker stops, fewer than $\max(1,\mathsf{thr})$ seats of that note's $\mathsf{avk}$ are corrupt or have approved. For a feasible classical attacker that never has a key of a device sign more than $Q$ messages, the probability of theft is at most $\varepsilon_x$, plus $\mathsf{Adv}$ in the derived game, plus the probability that the reduction finds a collision, or a preimage of 0 or of the trapdoor constant.

*Proof.* A forger in the derived game runs the attacker, the validators, the hosts and the users. It opens an account when a request first names its device, kind and label, and passes on corruptions and thefts of $\mathsf{sk}$. It makes the devices' checks and other replies from the values that the game shows, among them the siblings and the view and MAC keys. In a run it asks the game for the signature. It can also make the honest proofs, whose witnesses hold signatures but no $\hat s$, $s_0$, $\mathsf{sk}$ or signing seed. So the attacker's view is exact, the forger holds all that $\mathcal B$ reads, and each key is asked for just the messages that it signs in runs.

When the attacker stops, the forger looks for a theft, which it can recognize from the chain, the records and the runs. It runs $\mathcal B$ on the first such payment. Suppose that $\mathcal B$ succeeds and that none of the listed collisions and preimages appears. By Lemma (I2), the $\mathsf S$ of some group $e$ opens the note's $\mathsf{avk}$, which is honestly made. With recursion, a release step accepted group $e$ on a tally for that $\mathsf{msg}$ and $\mathsf{avk}$ with $\mathsf{need}=0$. The tally began at $\mathsf{thr}\ge1$, so Lemma 6′ gives $\mathsf{thr}$ distinct seats. Without recursion, all groups have witnesses, and Lemma 6″ gives $\max(1,\mathsf{thr})$. In both cases each of these seats has a seated slot, which holds that seat's key, and by Lemma 5′ a signature on $\mathsf{msg}$ that $\mathsf{Vf}$ accepts under it.

There are more such seats than corrupt or approving ones, so one of them is neither. Its key was given out, so it belongs to an account that the forger opened, on an uncorrupted device and with $\mathsf{sk}$ not taken. Had that key signed $\mathsf{msg}$, it would have approved, by Lemma (I2). The extractor makes no requests, so it adds no signed messages and no corrupt seats. The forger tests the signatures in the witnesses against its lists of accounts, corruptions and signed messages, and outputs one that wins. ∎

The forger, with $\mathcal B$ inside it, is an ordinary classical attacker on the derived game, so the later games of the security proof do not need (I1′). Since (I1′) is about circuits that contain BLAKE3, the bound on $\mathsf{Adv}$ that applies is Theorem A′, in the form of Lemma 7′(a), with the time of the extractor and of all honest parties, provers and validators among them, counted in $\xi$. Using Theorem B′ would be a further heuristic, except in a model whose circuits call the hash as an oracle (Corollary 3 of [the cycle's twins](../recursion/proof-cycle-twins.md)). We have no value for $\varepsilon_x$, and so none for the sum.

The proposition counts seats, and one device may fill two. It does not show that the value displayed for a note is the true one. It also needs an honestly made account key. Founding a shared account rests on duties of its members that nothing enforces, and if one is skipped, a malicious member can for example replace the only copy of the member list (Appendix I of [the specification](../systems/recursive-design-specification.md)).

For recursive proofs, (I1′) follows from Lemma 2 of [the end-to-end analysis](../systems/recursive-design-end-to-end.md) under its assumptions (E1), that satisfying assignments can be extracted, and (Rw), that the circuits are correct. Lemma (I2) is the part of Theorem 9(a) and (b) of the design's ledger that does not rely on the MAC, and our proof of the proposition follows Lemma 3 of the end-to-end analysis.

For the bounded-depth variant we assume (I1′) outright, on the real hashes. Its [block proof](../recursion/masked-wallet-aggregation.md) and [the wallet proofs](../short-proofs/recursive-inner-proofs.md) that this verifies each have an extractor in an ideal model, by Theorem 3 of their pages. But those do not combine, since the block proof's circuit computes the Keccak that the other extractor treats as an oracle. The assumption also covers decoding an assignment into a witness.

## 7. Limits, Lean and code

### A one-time key that signs twice

A fault below a signed pair makes a one-time key open two digests. So does a second build that searches differently at type 4, even though its signatures verify. Each chain is then public up to the larger of its two digits, and many digests lie under that ceiling. A forger who gets such a digest for a tree of its own can graft that tree below the key. [Castelnovi, Martinelli and Prest](https://eprint.iacr.org/2018/102) found this attack on the SPHINCS framework, building on the analysis by [Groot Bruinderink and Hülsing](https://eprint.iacr.org/2016/1042) of one-time signatures under two messages, and [Genêt](https://eprint.iacr.org/2023/042) studies it for SPHINCS+.

Against our signer, the forger runs through the counters at one call per try, and changes its tree only when all $2^{32}$ have failed. The cost depends on the two opened digests. Taken over those, the median is $2^{63}$ tries, and the mean probability per try is $2^{-58}$. The forger also needs a message digest that passes and lands below that key. For a key in layer $l$, that adds $2^{11+h_0+\dots+h_l}$ calls, where the $h_i$ are the layers' heights.

Two builds can be worse than one fault, since each common message can double a key in every layer, and the forger picks the weakest. For such builds, [we compute](../../code/shared/one-time-key-reuse/two_uses.py) the median over keys of the expected cost, for a forger who sees the signatures, without charging for reading them.

| Messages signed by both builds | 1 | $2^7$ | $2^{16}$ | $2^{32}$ |
|-|-|-|-|-|
| $\log_2$ of the calls, rounded up | 57.6 | 51.3 | 46.7 | 43.4 |

A forger who is content to land below any weak key gets to about 42.7 at $2^{32}$ messages, and 42 at $2^{64}$. The computation takes digests as uniform on $\mathcal D$. [A count on real signatures](../../code/systems/prime-device-spec/thefts.out) gives 57.7 for the first entry, and 58.0 and 51.6 for the first two if the forgery must also fit the circuit's windows. One build that randomizes its search is worse. There a forgery takes $2^{35}$ calls after 32 signatures and $2^{16}$ after 256, and the same program runs it through to a theft. Both searches, for the tree and for the message, look for a marked input among unstructured tries, so Grover's algorithm makes each in about the square root of the calls. All builds must therefore sign bit for bit alike. [Note 000011](../../../000011-bitcoin-upgrade/13-signing-devices.md) shows the same pitfall in another scheme, where one seed is used with two ways of pruning the trees, and its repair is ours too: a build that signs differently needs a new text in $\mathsf{id}$, from which $K_1$ is derived, and then shares no one-time key with the old one.

### Other faults

The theorems assume a device that computes $\mathsf{Sign}$ exactly. Computing it twice and comparing stops a fault in a tree that does not repeat, but opens another leak. Whether a placed fault has any effect can reveal a secret bit, as [Dobraunig et al.](https://eprint.iacr.org/2018/071) show for ciphers. [On the emulator](../../code/signing/recursive-hash-signer/device_faults.out), 256 such faults, one in each approved run, give the seed, with two passes or three. The other faults in Section 9 of [the 17 kB signer](stateless-hash-signer.md) work here too. The same flipped bit in every pass makes a one-time key open a second digest, one redirected return signs a request that the user declined, and one skipped instruction in the loop that sends the signature sends the seed. Nor does this firmware have the memory protection of [our guarded AES signer](aes-signature-residue-tail.md), which still loses its seed to a glitch at a reset.

### Mirror keys

Because $\Delta$ omits $\mathsf{vk}$, anyone who has seen one signature of our scheme and its message can make a *mirror* of the key. They replace that signature's leaf in the top tree, and rehash its path to get a new public key with the same $P$. Any honest signature through one of the other 31 leaves then verifies under the mirror, once one sibling is changed. In [our test](../../code/signing/recursive-hash-signer/signer.out), 122 of 128 signatures avoided the replaced leaf, and all of those converted. So the scheme lacks the *non-re-signability* of [Cremers et al.](https://eprint.iacr.org/2020/1525), once two or more signatures are shown.

This forges nothing under the honest key. But a mirror passes the test that an account's keys are distinct, and if it gets a seat beside the original, a host can fill two seats from one member's signature. Proposition 1′ counts the mirror's seat as corrupt. A proof of possession would not help: by putting their own one-time key at the replaced leaf, the mirror's maker can convert every signature and also sign.

Devices sign only for the $\mathsf{avk}$ in their MAC, so the mirror must be made before the account is founded. That takes an earlier signature by a member's key, from a reused label or an exported test, and either a malicious member or a failure to compare keys. The wallet's policy asks for fresh labels, but a stateless device cannot check this.

The scheme and the design as specified allow mirrors. There are two repairs. One is to hash $\mathsf{vk}$ into $\Delta$, for one more call. The other is to open each $\mathsf{vk}$ to its $P$ and top pair when the account is founded, and to refuse equal $P$. That shows each member's $P$ to the others.

As for the 17 kB signer, the theorems also leave out side channels, hiding, strong unforgeability and binding under a malicious key.

### Lean

Most of the Lean is in [the recursive ledger's development](../../lean/shared/recursive-ledger), where `WordSigSet` defines the signer and verifier of Section 2 on 64-bit words. There `QuantumVerifier.eufW` proves Theorem B′ for attackers with finite registers. The game is played on the scheme's own code, with $H$ and $\Lambda$ as parameters, and at BLAKE3 that code is `WordSigSet` (`b3_text`). `eufW_std` evaluates the bound to 151.98 and 74.99 bits, for up to $2^{46}$ keys of which $2^{30}$ sign $2^{64}$ messages and the others 32. Both count more crudely than the theorem, charging 3,072 evaluations for the verifier in place of 1,308, and also charging for verifying honest signatures. `euf_seeds` is a form of Lemma 7′(b) with two steps of derivation, for $2^{30}$ accounts and $Q=2^{64}$. It has no $\Phi$, no theft of $\mathsf{sk}$ and no use of a key after corruption, and it holds every key to its limit. Lemma 5′ is `met_verify`, `verify_met` and `signOf_ok`, for any compression function.

[This page's folder](../../lean/signing/recursive-hash-signer) tests these games. With random functions, $\mathsf{Sign}$ gives up with probability at most $2^{-170}$, for any seed and message (`sign_fails`), so the signing oracle does answer. If $\Delta$ ignores one word of the message, a single signature wins both games, except with that probability (`blind_loses`, `blind_loses_seeds`). And the attackers include Deutsch's algorithm, which gets the XOR of two bits of $H$ from one query (`deutsch_works`).

The folder additionally states Fact 1 and Lemma 2′ for our parameters, the latter under the key's own $P$ (`slack_iff`, `digit_incomparable`, `descent_std`). For the C signer at BLAKE3, the kernel checks a single signature. It confirms that the verifier accepts it, that a slot's constraints are satisfiable for it, and that three one-bit changes are rejected (`vec_accepted`, `vec_met`, `vec_refused`). The theorems `row_vf` and `spread_vf` derive, from a satisfying assignment of a circuit, signatures that the verifier accepts. The first does so provided there is no collision or zero value between the two openings of a slot's output. The two theorems assume correct hash calls and that the circuit passes the mechanical checks `checkCL` and `checkG`. For the recursive circuits, these checks establish soundness alone. In compiled runs both checks return true, within `recAll` on [the recursive circuits](../../code/shared/recursive-proof/checks.out) and within `relSpread` on [the circuit file of the bounded-depth variant's tower](../../code/short-proofs/graded-tower-seal/proofs/test.out). These runs rely on the compiler, and the kernel does not check any instance of the hypotheses at these circuits.

With signatures left abstract, the tally is modeled by `RecursiveRows.RecursiveSoundness.truth`, `g_ok`, `rl_ok` and `any_order`, which are stated in the ledger's own terms and correspond to Lemma 6′ only informally. The spread rule has `spread_sound` and, for one group at a time, `spread_full`. The theorem `met_iff` writes its checks out in numbers, and for two slots they are the three conditions above Lemma 6″. Theorem A′, Lemma 7′(a) and (c), Lemma (I2) and Proposition 1′ are not in Lean.

### Code

[The code folder](../../code/signing/recursive-hash-signer) contains a short C signer and verifier for Section 2. The verifier accepts 256 test signatures and rejects every single-bit change to one signature. On two test vectors, its keys and signatures [agree](../../lean/runs/WideSignerVectors.out) with those of Lean's definitions, run as a program. [The firmware](../../code/shared/hash-tree-device) produces [the same signatures](../../code/signing/recursive-hash-signer/device.out) on 256 messages, using 6.0 kB of RAM and 26 kB of flash. There are also exhaustive toy models of the swap, the routing and both quorum rules.

### Related work

Fixed sums are an older idea, which [the page on the 17 kB signer](stateless-hash-signer.md#related-work) traces. We take the search for them, and the test bits, from SPHINCS+C, by [Kudinov, Hülsing, Ronen and Yogev](https://eprint.iacr.org/2022/778), where the test bits are called FORS+C. [Kudinov and Nick](https://eprint.iacr.org/2025/2203) compare searching over a counter with searching over randomizers, in their Section 9.2. [Drake, Khovratovich, Kudinov and Wagner](https://eprint.iacr.org/2025/055) give security notions for searched digests, and [Abri and Katz](https://eprint.iacr.org/2025/2069) and [Herold et al.](https://eprint.iacr.org/2026/016) analyze such searches with random oracles. The slack digit is close to the one-chain checksum of [Khovratovich, Kudinov and Wagner](https://eprint.iacr.org/2025/889), their Construction 3. A pair is the smallest case of the Merkle caps of [Chiesa and Yogev](https://eprint.iacr.org/2021/281). The soundness of both quorum rules also appears, with the same proof, as Lemma 11 of [the ledger](../systems/recursive-pruned-ledger.md). [Note 000010](../../../000010-single-framework/README.md) treats quorums of another kind, whose members hold shares of one key and must agree on a session. Here each member signs alone under a key of their own, and the proof does the counting.
