# What a light wallet reads and reveals in the cell design

A shielded wallet finds its payments by trying to decrypt everyone's. With ML-KEM-1024, that means downloading 1.6 kB of ciphertext for every payment on the chain. How much of this can a phone hand to servers, and what do they learn in return?

We work this out for the cell design, whose [specification](../systems/cell-specification.md) builds each transaction from identical *cells*. A cell spends two notes, publishing a fixed *nullifier* for each to mark it spent, and makes two new ones. The first is always the payer's own, such as change. The second comes with a ciphertext, so it can go to a payee. The design's wallets are *stateless*: their files are only a cache, which may be lost, rolled back or copied. Reading has to stay private through all of that.

A wallet looks to the chain for its receipts, its change, and news of which of its notes are spent. Only receipts need the ciphertexts. So a server that holds the account's *detection key* can do the decrypting, and send back a 32-byte seed in place of each ciphertext. Encryption is deterministic in that seed, so the wallet can rebuild the ciphertext of a receipt and compare it with a digest that the block header commits to. The server can hide a payment but cannot add one to a block, and the download per cell shrinks eightfold. With two more servers, one of them honest, the wallet can skip the cells too, and privately fetch the few that concern it. The price is a fixed budget of receipts, which spam can exhaust.

We prove what servers learn from these reads, against classical attackers. We also show that a server can test a cell against any number of accounts with a single re-encryption, after about 3 µs of work per account.

## 0. The levels at a glance

A *read level* is a way of syncing. It is the wallet's own choice, and changes nothing in consensus.

| Level | The wallet reads | Bytes per cell | A server holds |
|-|-|-|-|
| B | whole transaction bodies | 2,378 | no key |
| S | the fields that a scan needs, and a memo on demand | 1,832 | no key |
| D | cells with seeds in place of ciphertexts | 296 | the detection key |
| P | short hashes of the nullifiers, and a few cells in private | 10 | the detection key |
| P-Loc | a few lookups and cells, all in private | none | the detection key |
| F | its own notes | none | the full viewing key |

[We compute](../../code/sets/cell-light-clients/costs.py) daily totals for one account, one cell per transaction, and no traffic in the transparent pool, Zcash's public coins. They include 4.4 MB of headers and miners' rewards, and the private reads of Section 3, which have a fixed size. They leave out the signatures on replies and the Merkle paths of the rewards, which with ML-DSA-87 add 1.6 to 1.9 MB at level P and 2.2 to 2.6 MB at P-Loc. Uploads at these two levels come to 0.4 to 1.0 MB.

| Level | 1 per second | 100 per second | 50,000 per second |
|-|-|-|-|
| B | 210 MB | 21 GB | 10 TB |
| D | 30 MB | 2.6 GB | 1.3 TB |
| P | 9 MB | 95 MB | 43 GB |
| P-Loc | 13 MB | 13 MB | 14 MB |

At one transaction per second a phone can afford level B, where [what it reads is independent of its secrets](../../goals.md#z24). At 100 per second, level B is a steady 1.9 Mbit per second. That suits a node at home, which can then serve the phone at level F. A phone without such a node has level D on Wi-Fi, or level P. At 50,000 per second, level B needs 0.95 Gbit per second, and 2 to 3 cores for trial decryption alone. Only P-Loc and F are then light for the phone. Every level from D down hands a server a key that never expires, so at this load no light level keeps reads independent of the wallet's secrets.

The work that the phone sheds falls on the servers, and it grows with the load. One core of a detection server keeps up with about 3,200 accounts at 100 transactions per second, and with 6 at 50,000, counting only the first stage of the trial in Section 1. Each server for private reads passes over a range's whole tables for every wallet. At P-Loc these have 49 MB or 28 GB, and from [timed passes](../../code/sets/cell-light-clients/xor_reads.out) we compute that a core serves about 330,000 or 470 wallets, before it decrypts uploads or masks and signs replies.

These counts are for wallets that follow the tip, with many accounts scanned in one pass over a range. Each dummy key that pads a wallet's list (Section 3) counts as an account. An account that is scanned alone pays the second stage in every cell as well, and at the 45 µs of a lone wallet's trial a core serves about 220 such accounts at 100 per second. A restored wallet reads the account's whole history again. Each year of it takes 2.7 core-hours of first stages at 100 per second, or 56 core-days at 50,000, if they are batched with other accounts, and 15 times as long for an account scanned alone. The servers for private reads must also keep or rebuild the tables of past ranges, which at P-Loc grow by 3.5 GB or 2.0 TB per day.

These figures are for ML-KEM-1024, 32-byte digests and the specification's binary trees. The specification's own figures are for [our diversified KEM](../delivery/lwe-diversified-addresses.md), which gives each address its own public key; with its Gaussian parameter set L34, levels B and S are 128 bytes per cell shorter. Levels P and P-Loc are designs on paper, and their sizes rest on the layouts given in Section 3. Times are from [our programs](../../code/sets/cell-light-clients), on one core of an Ice Lake server.

## 1. One re-encryption per cell

The design wraps ML-KEM as follows (the instance MK in Section 1 of the specification). An account's detection key $\mathtt{dt}$ expands to $g = 8$ key pairs $`(\mathtt{ek}_j, \mathtt{dk}_j)`$. An address is named by a 16-byte diversifier $d$. From $d$ and $\mathtt{dt}$ come a tag $\mathtt{sg}$ and the index $\mathrm{scope}(d)$ of the address's key $\mathtt{ek}$. A payer takes a seed $\mu$ and the output's public label $\mathtt{ad}$, and computes

```math
m' = G_c(\mu, \mathtt{ad}, d, \mathtt{sg}), \quad (K, \mathtt{ct}) = \mathrm{Encaps}(\mathtt{ek}, m'), \quad w = \mu \oplus G_w(K, \mathtt{ad}), \quad x = d \oplus G_x(\mu, \mathtt{ad}).
```

Here Encaps is the deterministic internal encapsulation of FIPS 203, and $G_c$, $G_w$, $G_x$ are one hash under three tags. The ciphertext is $c = \mathrm{Enc}(\mu) = (\mathtt{ct}, w, x)$. The ordinary trial, Dec, decapsulates under each key $j$, and unwinds $\mu$, $d$, $\mathtt{sg}$ and $m'$ from the resulting $K$. It accepts if $\mathrm{scope}(d) = j$ and $`\mathrm{Encaps}(\mathtt{ek}_j, m') = (K, \mathtt{ct})`$.

The expensive step is re-encryption, and Dec repeats it for every key. But the format already holds a cheap check: the message inside $\mathtt{ct}$ is a hash of the seed that it unlocks. Under a wrong key that loop does not close. So the trial $\mathrm{Dec}^\ast$ finds the key first, and re-encrypts afterwards.

1. For every key of every account, run only ML-KEM's inner decryption, K-PKE.Decrypt, to get a message $m$. Let $K$ be the first half of $`\text{SHA3-512}(m \Vert H(\mathtt{ek}_j))`$, as in ML-KEM, and unwind $\mu$, $d$, $\mathtt{sg}$ and $m'$. The key *passes* if $m = m'$.
2. Select the passing key, or a dummy if there is none, without branching on the choice. Accept if it passed, $\mathrm{scope}(d) = j$ and $`\mathrm{Encaps}(\mathtt{ek}_j, m) = (K, \mathtt{ct})`$.

A server derives the key pairs itself and merges equal detection keys, so that no key is on its list twice. [Trial decapsulation under many keys](../delivery/trial-decapsulation.md) develops the same idea for another format.

**Lemma E (two stages suffice).** Model the wrapper's hashes, the key derivation and ML-KEM's hashes as independent random oracles, with $q$ queries in all, those of the trials included. Whoever picks the detection keys and the ciphertexts, the following hold on every $(c, \mathtt{ad})$ that is tried, except with probability at most $q^2 2^{-256}$.

(a) $\mathrm{Dec}^\ast$ agrees with Dec for every account.

(b) At most one key passes.

Both parts take the key pairs to be derived from the detection keys, and equal detection keys to be merged, as above.

*Proof.* Call a pair of queries *bad* if the output of the later one equals a 256-bit target that the earlier one sets. For SHA3-512 we read the first half of the output. The targets are as follows.

- For two queries to the same oracle among the key derivation, $H$, SHA3-512 and $G_c$, the target is the first 256 bits of the earlier output.
- For SHA3-512 and then $G_c$, it is the message $m$ in the earlier input. For $G_w$ and then SHA3-512, it is the $K$ in the earlier input.
- For SHA3-512 and the hash $J$ that gives ML-KEM's rejection key, in either order, it is the earlier output.
- Two queries to $G_w$ are treated below.

Until one of these pairs is bad, a query $(K, \mathtt{ad})$ to $G_w$ has at most one chain of earlier queries behind it, in which SHA3-512 gave $K$ on a message $m'$ and $G_c$ gave $m'$ on a seed $\mu$. If it has one, its *candidate* is $\mu \oplus G_w(K, \mathtt{ad})$, which is uniform. Two queries to $G_w$ are bad if their candidates are equal. Each pair of queries has at most one target, so some pair is bad with probability at most $q^2 2^{-257}$. Suppose that none is.

(b) If a key passes, its trial queries SHA3-512 on $m = m'$, $G_w$ on $K$, and $G_c$ with the output $m'$. No pair is bad, so these were first queried in the order $G_c$, SHA3-512, $G_w$, and $w$ is the candidate of the last. Distinct keys on the list come from distinct inputs to the key derivation, so they have distinct matrix seeds, distinct $H(\mathtt{ek})$ and distinct $K$. Two passes would give two queries to $G_w$ with the candidate $w$.

(a) By (b), stage 2 sees the only key that passes, so we can compare the trials key by key. If $m$ re-encrypts to $\mathtt{ct}$, decapsulation returns the $K$ of stage 1, and both trials unwind the same $m'$. Dec's test of $m'$ then holds exactly when $m' = m$, since another message would give another $K$. If $m$ does not re-encrypt to $\mathtt{ct}$, then $\mathrm{Dec}^\ast$ does not accept under this key, and decapsulation returns the rejection key, an output of $J$. Dec would accept only if SHA3-512 gave that same value on some $m'$, which is a bad pair. ∎

So a server that scans a cell for $U$ accounts at once pays for $gU$ first stages and one encryption, whatever the cell contains, and crafted ciphertexts add no work. Since the outputs are those of Dec, the KEM's privacy properties (DK2 and DK2′ in the specification) carry over.

They carry over only if the pass bit stays inside the trial. On a malformed ciphertext it depends on the decryption key, which is just what the re-encryption in standard decapsulation is there to hide. It must reach no log, cache, clock or client. The same goes for which key stage 2 selects, so the sampling of ML-KEM's matrix, which DK4 exempts from constant work, must either be done beforehand for every key or be done in constant time. Nor can stage 1 be replaced by a test that the decryption noise is small, since an inner ciphertext $(u, v)$ with $u = 0$ decrypts alike under every key. [Liu, Sotiraki, Tromer and Wang](https://eprint.iacr.org/2024/510) study resistance to such ciphertexts, which they call snake-eye resistance.

For a lone wallet, [our portable code](../../code/sets/cell-light-clients/trial.c) keeps the eight matrices expanded and selects one by masks, with SHAKE256 for the wrapper's hashes. It [takes](../../code/sets/cell-light-clients/trial.out) 45 to 65 µs per cell, from AVX-512 down to SSE2, against 315 to 473 µs for Dec with its eight decapsulations and eight encapsulations. An ML-KEM tuned for AVX-512 brings Dec, with the opening of the note, down to [67 µs](../../code/wallets/scan-stateless-wallet/scan/time.out) on a newer server in [the scanning wallet](../wallets/scan-stateless-wallet.md), so the two stages matter most on plainer processors and on servers. [Taint tracking](../../bench/ct/README.md) finds no branch or address that depends on the keys in any of four builds. That program and a [plain model](../../code/sets/cell-light-clients/staged_equivalence.py) check that the two trials agree on valid and malformed ciphertexts.

For a server, stage 1 [takes](../../code/sets/cell-light-clients/stage_one.out) 0.39 µs per key in [our batched code](../../code/sets/cell-light-clients/stage_one.c), with its hashes timed as Keccak permutations on dummy inputs. That is 3.1 µs per account and cell, and an account's keys occupy 29 kB. The figure leaves out stage 2, which is paid once per cell, whatever the number of accounts. Its selection can be kept small by taking only the 32-byte detection key and the index, and deriving the key pair again. That derivation then depends on which key passed, so it must run on the dummy too and sample the matrix in constant time: five blocks of SHAKE128 for each of the 16 entries, with the accepted values moved into place by masks. Five blocks fall short with probability $2^{-261}$ (FIPS 203, Appendix B). Over $q$ queries that fits between the bound of Lemma E and the $q^2 2^{-257}$ of its proof.

An L34 ciphertext carries no such check, so a server that holds only the detection key must perform a full trial, of about 50 µs, for each account and cell (see Section G of [that KEM's page](../delivery/lwe-diversified-addresses.md)). Adding a check field to the ciphertext, as the variant L34t in Appendix K of that page does, recovers the saving: with AVX-512, [its first stage](../../code/delivery/lwe-diversified-addresses/check_field.c) [takes](../../code/delivery/lwe-diversified-addresses/time.out) 0.56 to 0.73 µs per key.

## 2. The schedule

A wallet that slows down or asks again when it finds a payment shows the payer where it is. So the wallet reads the chain on a fixed schedule, whatever it finds.

Let $b$ be the chain's tip. Let $a$ be the height that the wallet's cache has reached or, with no cache, the account's *birthday*, the height from which it scans. The wallet first reads what it needs to extend Merkle paths in the note tree. That is the tree's frontier at $a$ and, for each height $t$ in $(a - 64, b]$, the header, the root of that block's notes, and the context $\mathtt{ctx}(t)$, which holds the tree's root and the fee rate. It goes back 64 blocks because a transaction is proved against an earlier height, its *anchor*, which can be that old.

It then reads $(a, b]$ one range at a time. *Range* $y$ is the 16 blocks $(16y, 16y + 16]$, or twenty minutes. Level P reads only whole ranges: it rounds $a$ down, and stops at the last range end at or below $b - 10$. A range is short enough that the wallet need only look in it for spends of notes that it held beforehand.

**Lemma (one range).** On a valid chain, no note of positive value is both made and spent in one range. Here, as throughout, a note's value is what it is worth after any fee written beside it.

*Proof.* By rule S2 of the specification, an input of positive value lies in the note tree as it stands after the anchor's block. By rule C2, an anchor is a multiple of 8, and a transaction is mined at least 11 blocks after its anchor. A note made above height $16y$ therefore needs an anchor of at least $16y + 8$, and is spent at height $16y + 19$ or later. ∎

A range closes at a time fixed by its size and by the wallet's *setting*: its level, servers and other standing choices. If a check fails, the range is *void*. It is discarded with all later ones, and retries depend only on the number of voids. Each account has a *record* in the cache, which names the setting and servers that it came from. Channels to servers are encrypted, replies are bound to requests under keys fixed in the setting, and transactions leave by another path. A payment that the user has approved does not count as expired until its nullifiers have been checked up to its deadline.

A light wallet does not validate blocks. It checks proof of work, and checks what it reads against the header's *scan digest* $\mathtt{cs}$, a commitment to the fields that show notes and spends, and at level B against the transaction ids too. So someone who does the work to forge a block can show it a false receipt. Reading the proof that comes with each block, [60 kB](../../code/shared/cell-prototype/counts.out), would add 69 MB per day.

Our results are about reads. What the wallet's payments reveal is the subject of [the design's privacy theorem](../zero-knowledge/cell-privacy-theorem.md), under its own assumptions. At best a light wallet gets Theorem 5(a) there, which lets the attacker feed it any data, but compares only runs with the same pattern of equal values. That payments leak no more than the design allows is proved only for wallets that validate.

## 3. The levels

Our statements use the game $G^+$ of Section 8 of the specification. The attacker runs the miners, servers and network, and can pay the wallet, drop its transactions and have keys revealed. It can also act on any *host*, a computer that runs the wallet. Restore empties the host's disk, Clone and Rollback install another or an earlier disk, Crash interrupts it, and Replay repeats its randomness or resumes a session from an earlier step. The leakage $L$ that the design allows includes the heights and level of reads, and we count their times in it too.

A scan consists of four tests (Section 6 there). *In* finds receipts: it runs Dec and then *Open*, which rebuilds the note and compares it with the published commitment. *Own* finds change, using a symmetric key and no ciphertext. *Out* recovers the wallet's sent payments from $x$ and a 48-byte field $\mathtt{out}$. *Spent* looks for the nullifiers of the notes held. Their results make up the record $f(\text{keys}, \text{chain})$.

We borrow two lemmas. By the proof of Lemma ML in the specification, whatever is done to the disks, each record stays a function of the keys, the chain up to its block hash, and any server answers that it names. By Lemma I of [the barriers to stateless sync](memoryless-sync-barriers.md), the data of Section 2 and the fields under $\mathtt{cs}$ give exact Merkle paths and spent status for the notes found.

### Levels B and S: read everything

Level B reads whole bodies. Level S reads only what the four tests need, the specification's *stream* and $\mathtt{out}$. It leaves out memos, and fetching one after a match tells the server which transaction matched. Without the memos it cannot check $\mathtt{out}$, since $\mathtt{cs}$ omits that field and the transaction id hashes it together with the memo. So at level S any server can hide sent payments, though it cannot alter them, because Out ends in Open.

It may seem obvious that a wallet which reads everything reveals nothing. But it could pause on a match, or notice a bad block only when one of its own notes is affected. It could save its cache only when it has found something, so that its next session starts at a telling height. Three rules exclude such leaks at level B.

- **(B1) Requests.** The servers, ranges, level, retries and times of all requests, mempool reads included, follow from the setting, the start time, the block hashes of the host's records, the answers received and the number of voids in the session. The setting holds the identifiers, birthdays and key levels (which keys the host has) of its accounts, whether to read the mempool, and the pace. A request holds only a range of heights and the level, and no memo is fetched. A host runs one read session at a time, which Restore, Clone, Rollback, Crash or a new setting ends. Channel randomness is drawn independently of everything else.
- **(B2) Checks.** A range is void exactly when a public test fails, and everything that $f$ reads falls under some test. The tests cover lengths, the deadline, the chaining and work of headers, transaction ids, $\mathtt{cs}$ and channel tags. They check each $\mathtt{ctx}(t)$ against header $t + 1$, and the frontier and block roots, with the nodes that join them, against the roots in $\mathtt{ctx}$. The context and block root of a range's last block are computed from that block and the previous context.
- **(B3) Pace.** A range closes at a time fixed by its size and the setting, late enough for all trials and for a match in every cell. If it is not void, one atomic write at that time renews every record that the specification lets it replace, whatever was found. Which records these are depends only on heights and work.

The *skeleton* of a disk is the list of its records by account identifier, key level and setting, with their block hashes, heights and work. The point of the rules is that nothing else on the disk affects the traffic.

**Proposition B (reading bodies).** In $G^+$, let the hosts read at level B under (B1) to (B3).

(a) With no assumption, and for any answers, forged chains included, the read traffic (its bytes, lengths, times and addressees), the void bits and all skeletons are a fixed function of the following: the settings, the start times, the answers and their times, the channel randomness, and the calls Restore, Clone, Rollback, Crash and Replay of a read session, with the hosts and times that they name. Here a session's memory holds, whole, the states that it writes. So servers and network together can produce this traffic from the sessions' ranges (of headers too), servers, times and settings and the repeats of channel randomness, whatever keys are revealed and whatever is paid to the wallet, dropped or replayed.

(b) Barring a hash collision, after a range that is not void each record is $f$ of the keys and the data committed under its block hash. On a valid chain, the status and paths of the notes found are exact.

(c) Under the privacy theorem's hypotheses, let both sides of its game have the same settings, session starts, calls of (a) and repeats of channel randomness, up to one renaming of hosts and accounts, and let the attacker know the settings. Then showing the attacker the read traffic keeps the bound of Theorem 5(a), with that page's query counts $T_1$, $T$ and depth $D$ raised by the queries of the public tests and channels.

*Proof.* (a) Induct on time. An empty disk has the empty skeleton. Restore, Clone and Rollback install the empty disk or that of a named host at a named time, whose skeleton is already determined, and Replay resumes a named session at a named step. Crash keeps the writes made so far, which by (B3) are whole and fall at times already determined. A session takes its first request from the skeleton and setting. It rewinds each record to its newest block hash among the headers received, which compares only public strings, and $a$ is the least height so found, or a birthday. Each later message by (B1), each void bit by (B2), and each closing time and new skeleton by (B3) is then a function of the listed items. Keys, matches and payments enter none of these steps, and there is no other read message. To produce the traffic, send these ranges at these times, with fresh or repeated channel randomness.

(b) By (B2), two different strings that pass under one header give a collision, so the block hash fixes what $f$ reads. Lemma ML carries this through the four operations on disks. The frontier at $a$ and the contexts above $a - 64$ are the true ones, so Lemma I applies.

(c) The answers are the attacker's own strings, common to both sides. It can draw the channel randomness itself, with the common pattern of repeats, since nothing else in the game depends on it. By (a) it can then compute the traffic, at the cost of those extra queries. ∎

So at level B the reads [show no reaction to decryption](../../goals.md#z25). Their start times do show, and a sync just before a payment stands out unless sessions follow a clock. A host that cannot keep the pace, or whose disk fills, is outside (B3).

At level S, with no memo fetched, part (a) holds under the tests of (B2) that remain, since its proof uses only that they are public. Part (b) holds for In, Own and Spent.

### Level D: a server decrypts

The wallet reads 200 bytes per cell from any server, and checks them against $\mathtt{cs}$. They are the nullifiers, the note commitments, 40 bytes that Open needs, and a digest of $c$. It reads *mints*, the notes that reward miners, whole.

To a *detection server* E it sends the range, the range's last block hash, and a *padded list* of detection keys. The list is filled with dummy keys, which the host hashes from its viewing keys under a separate tag, to a length that the setting fixes. A host with more accounts than that does not read under the setting. If E is on another chain it refuses, which voids the range. Otherwise it computes Dec, in two stages if it likes, and returns 96 bytes for every cell: $\mu$ if Dec accepts and zeros if not, then $x$ and $\mathtt{out}$. Four slots follow, with the memos of the first four receipts and zeros if there are fewer. So the reply's length depends only on the range, and an honest E sends it after a delay that depends only on the range and the length of the list. Every cell is answered, so a flood of payments can crowd out memos but never receipts.

On every cell, zeros included, the wallet unmasks $d$ from $x$ and runs Open. It credits the note if Open accepts and $\mathrm{Enc}(\mu)$ matches the digest of $c$. Failures are silent, and the range's fixed time allows for deriving an address and encrypting to it in every cell. Own, Out, Spent and the paths run as at level B.

**Proposition D (a detection server).** Let the reads in the clear, the times of the requests to E, retries and writes follow (B1) to (B3). Let the channel to E be CCA-secure and authenticated, with randomness that does not repeat. Model the hashes as in Lemma E. The following hold up to that lemma's bound, a hash collision and, for each exchange with E, the channel's errors.

(a) If E is honest and its view stays hidden, the record is that of level B without memos, transparent items and transaction ids, and the reads show everyone else only $L$ and the setting.

(b) If E is malicious, its view of the reads can be simulated from $L$, the setting, the padded lists of detection keys, and which network endpoint sends which list in each session. Apart from voids and unchecked memos, its only effect on the wallet's later actions is to choose the subset of its receipts and sent payments that the wallet knows. On a valid chain the wallet's change, and the paths and status of the notes that it holds, stay exact. The test In accepts every note credited, barring a decryption failure (DK1 in the specification, counting any search for one by E).

*Proof.* As at level B, no length, time or void of the wallet's messages depends on a key, and the same holds for an honest E's reply. The channel hides the contents of both. The commitment $\mathtt{cs}$ fixes everything that Own, Spent and the paths read, so Lemma I applies whatever E sends. If $\mathrm{Enc}(\mu)$ has the digest of $c$ then it is $c$. Unless decryption fails, the key of the address passes on $c$. By Lemma E it is the only one, so Dec returns $\mu$, and In goes on to the same Open. Conversely, Dec accepts only if $\mathrm{Enc}(\mu) = c$, and $\mathrm{Dec}^\ast$ agrees with it, so an honest E supplies every receipt. Out ends in Open too, so a false $x$ or $\mathtt{out}$ can hide a sent payment but cannot alter it. Lemma ML, with E's answers named in each record, carries all this through the operations on disks. ∎

The condition on randomness matters. If Replay made two replies share a pad, their XOR would show the network which cells hold receipts. Under rules V3 and V5 below, a repeat only resends the same request, and an honest E sends the same reply (Proposition (repeated names)).

E itself learns a good deal. It sees each receipt arrive, forever, and can link the account's addresses. Given a whole address, it reads the payments to it and can rewrite their memos, which the wallet therefore shows as unchecked. A restore tells it the birthday. The list of keys ties together a user's hosts and accounts. A shared account has one detection key, so one member who uses E exposes it for all of them.

A passive E sees no change and no spends, beyond what the timing of syncs suggests. An active one can omit receipts, unnoticed until the range is read again. By showing a restored wallet a single receipt, it can steer which note the wallet spends, and if that payment is dropped and retried, the repeat reveals the note's nullifier. If the wallet has lost its log of approved payments, E can also steer a retry onto different notes, so that both payments are valid and the user pays twice.

### Level P: fingerprints and private reads

Level D still reads every cell, in order to spot the wallet's own spends and change. For spotting, a short hash is enough. Level P downloads the list Fp of a range's *fingerprints*, in chain order: 40 bits of a hash $\mathrm{B2}(\text{salt}; \mathtt{nf})$ for each nullifier $\mathtt{nf}$. The salt comes from the range's last block hash, so it is unknown when the nullifiers are chosen. When one of its notes matches, the wallet fetches that cell and its neighbors, to confirm the spend and collect the change.

Fetching them in the clear would point to its transaction. Sorting the fingerprints into buckets and asking only for its own would be unsafe too, since a dropped payment may already have shown its nullifier. So the wallet reads Fp whole, as in profile W of [the barriers to stateless sync](memoryless-sync-barriers.md), and fetches cells by private information retrieval from two servers, $R_1$ and $R_2$.

Take a table of four rows. To get row 2, the wallet sends $R_1$ a random set of rows, say $`\{0, 3\}`$, and sends $R_2$ the same set with row 2 toggled, $`\{0, 2, 3\}`$. Each returns the XOR of the rows in its set, and the XOR of the two answers is row 2. Either set alone is uniform. A *distributed point function* (DPF), such as that of [Boyle, Gilboa and Ishai](https://eprint.iacr.org/2018/707), replaces the two sets by short keys, of 145 to 290 bytes in [our code](../../code/sets/cell-light-clients/xor_reads.c) for the tables of cells below.

A lying server might hope to corrupt one row, and learn from the wallet's reaction whether that was the row it wanted. But any error $\Delta$ in its answer lands on the row that the wallet rebuilds, whichever that is. If each row carries its Merkle path and every byte is checked, the wallet rejects exactly when $\Delta \ne 0$, which the server knew already. This is the authenticated retrieval of [Colombo et al.](https://eprint.iacr.org/2023/297), and our task is to fit it into a stateless wallet. In each range the wallet does four things.

1. It gets from both servers a summary $\mathtt{rec}$, which commits to the range's tables. It also reads the *clear part* whole: the mints, and the transactions with transparent items.
2. It reads Fp.
3. It privately fetches four rows of the table Cel, taking those with matches first and uniform rows for the rest. A row holds 11 consecutive cells at 264 bytes each (level D's 200 with $x$ and $\mathtt{out}$), with their positions, anchors and fees, the nodes that join them to their block's root, and the row's own path. That comes to 4.0 kB per row at 100 transactions per second, and 4.6 kB at 50,000.
4. It gets four slots from E, each with room for the seed, memo and Cel row of one receipt.

*P-Loc* replaces step 2 by eight private lookups in a table Loc, which maps a nullifier's fingerprint to its transaction, in rows of 4 kB and a path. The tables are adapted from Part II, Section 3 of the barriers page. Its rules P1 to P7 apply in their XOR mode, with one exchange per table and range, except where ours differ. Ours are *unbatched*: each row wanted has its own DPF.

### The rules for private reads

A *pass* is one exchange with E, or one with $R_1$ and $R_2$ on one table. It has $u$ slots: 8 for Loc, and otherwise 4. A range runs its passes in the order Loc (at P-Loc only), Cel, E, and stops at a void. A read at level D is also a pass with E, with that level's reply and no $\mathtt{rec}$.

One danger is special to our wallets. A clone may repeat its randomness $z$, and in the example above, one random set toggled at two different rows would show $R_2$ both. So V3 and V5 hash $z$ together with the request, the history that led to it, and each account's *hedge key* $\mathtt{hk}$, a secret that guards against bad randomness. Below, $Z$ is an account's full viewing key, and $F$ and $G$ are hashes.

- **V1 (setting).** The setting fixes deadlines, bounds on the tables' dimensions, with $N \ge 1$ rows, and distinct signing and encryption keys for $R_1$, $R_2$ and E. An honest server uses its keys in one role only. Software never replaces, scores or blames servers.
- **V2 (summary).** As in rule P2, $\mathtt{rec}$ binds the range $y$, its last block hash $\mathtt{bh}$, and each table's dimensions and *cap*, a top layer of its Merkle tree. It also binds the counter of Loc's salt, and digests of Fp and of the clear part, which includes note-tree nodes up to the block roots. Fp's salt is that of rule P2 at counter 0. Fp and Cel both cover all the range's cells. The clear part lists the number of cells in each block, and a row of Cel does not cross a block, so a position in Fp or Loc names a row. A block that starts a branch ends a range and has no cells (rule C2), so a range's tables hold the cells of one branch, which $\mathtt{rec}$ names. An honest server builds all this from a valid chain up to $\mathtt{bh}$ by a fixed rule, with a row of one fixed length at every index $`i < N`$, and answers under no other $\mathtt{rec}$. The check $\mathrm{Chk}(\mathtt{rec}, \text{table}, i, \text{row})$ hashes the table's name, $i$ and the row's whole body, and climbs the row's path to the cap by the bits of $i$. Before any upload, the wallet tests that both servers sent the same $\mathtt{rec}$, that $\mathtt{bh}$ is on its chain, that the dimensions are within bounds, and that the caps and clear part match their digests. At level P it also tests that Fp matches its digest, and that it has two entries for each cell of Cel. At P-Loc it does not read Fp. A failure, or no agreed $\mathtt{rec}$ by the deadline, is a void.
- **V3 (names).** Each record keeps a hash chain $\mathtt{nm}$ over its account's $Z$, birthday and level, and every read and rewind that it came from. For each of these the chain absorbs the range, its last block hash and the next (whose header commits to the root in V7), how it was read, the setting, every $Z$, the $\mathtt{nm}$ of every record used, $\mathtt{rec}$, the void bits, E's whole unmasked answers, the fields $\mathtt{out}$ read at level S, and the session's tip hash and tail (the blocks after its last range). For a host without the full viewing key, $Z$ stands throughout for the keys that it holds. The *name* of a pass consists of $z$, every $\mathtt{hk}$, every $Z$, the setting, the $\mathtt{nm}$ of every record used, the level, $y$, $\mathtt{bh}$, $\mathtt{rec}$, the table and the pass number.
- **V4 (needs).** The *needs* $(i_1, \dots, i_u)$ of a pass are indices below $N$, or blanks. They are a total function of the keys $Z$ (and no other key), the setting, the shielded state, $\mathtt{rec}$, the clear part, Fp at level P, and the rows kept from the range's earlier passes. They never depend on the mempool or the log of approved payments. By default the wallet *asks for* its notes of positive value that were credited below range $y$ and are not known to be spent. Loc slots take the rows of the eight most valuable. Cel slots are filled by note value, without repeats: at P with the row of each matching position in Fp, and at P-Loc with the rows of each matching transaction, nearest the match first.
- **V5 (upload).** Let $e = G(\text{read}; \text{name}, \text{needs})$. All randomness is $F(e; \text{tag}, \text{server}, \text{slot})$, and a blank takes a uniform index. Slot $s$ has DPF keys $(k_s^1, k_s^2) = \mathrm{Gen}(N, i_s)$. Server $R_j$ gets a public-key encryption of $(k_1^j, \dots, k_u^j, \kappa_j)$, where $\kappa_j$ is a 256-bit reply key, under the label $\mathtt{lb} = (\mathtt{rec}, \text{table}, \text{pass number})$. Its answer in slot $s$ is the XOR of the rows at which $\mathrm{Eval}(k_s^j, \cdot)$ is 1. It masks its answers with $F(\kappa_j; \mathtt{lb}, \text{digest of the upload})$, and signs $\mathtt{lb}$ with digests of the upload received and the reply. E's channel is alike. Its plaintext is a reply key and the list of detection keys, padded with dummy keys hashed from the $Z$ to a length that the setting fixes. Its label is $(\text{level}, y, \mathtt{bh}, \mathtt{rec})$. An honest E refuses another chain or $\mathtt{rec}$, and otherwise answers by a fixed rule on the padded list and the chain up to $\mathtt{bh}$, with cells of $y$ only. The length and delay of an honest reply, from $R_j$ or E, follow from its label and the length of the upload.
- **V6 (verdict).** Nothing is decoded until both replies are in, at full length and by the deadline, with valid signatures on this upload. Row $s$ is the XOR of the two answers, and Chk runs on all $u$ rows, blanks included. Any failure is a void. The rows at needs are then *kept*, and those of blanks dropped. A pass with E is void only for a refusal, a wrong length, a missed deadline or a bad signature; a bad slot is dropped silently. A void keeps nothing of the range but the void bit, and a range with no void is *kept*. Handling time is constant. The reads in the clear (headers, contexts, block roots, $\mathtt{rec}$, the caps, the clear part and, at level P, Fp), the start times of passes, retries and writes follow (B1) to (B3).
- **V7 (state).** Spent needs the full nullifier in a kept row or the clear part. Own and Out run on both of these, and In on the clear part. A slot from E is credited exactly when its row passes Chk, $\mathrm{Enc}(\mu)$ matches the digest of $c$, Open accepts, and the note lies under the root of the wallet's chain at height $16y + 16$. A note is *checked in* $y$ in just two cases: $y$ was read at level D, S or B with the note held; or $y$ was kept, the note was asked for (at P-Loc, in a slot of Loc), and each match on it lies in a kept row or the clear part and shows another nullifier. A payment never uses a note that is unchecked in some range above its own.

### What private reads reveal

We compare the real game with one that has *ideal reads*. There a simulator watches the reads in the clear and the tests of V2, which run as before. The host computes its needs by V4, but the simulator is told only the time, setting, range, table and pass number. It runs the pass with the attacker and announces whether it is void. If not, the host gets the data and rows that an honest server builds for $\mathtt{bh}$, and E's answer. That is the true answer if E is honest. If E is malicious it is whatever E sent, and the simulator is also given the padded list of detection keys.

The bound uses the following terms.

- CR is the probability of a hash collision, and EUF that of a valid signature on a new message.
- CCA and $\delta$ are the advantage against the channel's encryption and its decryption error, for one ciphertext.
- DPF is the advantage with which one DPF key tells two indices apart. We require that $\mathrm{Eval}(k^1, \cdot) \oplus \mathrm{Eval}(k^2, \cdot)$ is always the unit vector at the index, and that key lengths depend only on $N$.
- A *hidden word* is a uniform 256-bit word, or an oracle's output on an input that holds one, which is never revealed and is read only by oracles. With $n$ hidden words, every $e$ and $\kappa$ included, $q$ oracle queries in all and $\omega$ key fields per input, $`\mathrm{coins} = (\omega q + n)\,n\,2^{-256}`$.

**Theorem (unbatched reads).** Let $F$ and $G$ be random oracles. Let one of $R_1$, $R_2$, fixed at the start and named in every setting, be honest, with hidden keys and memory. The attacker runs the other one, any servers of public data, the network, the miners, the oracles of $G^+$, and perhaps E. Suppose that every name holds a hidden word among $z$ and the $\mathtt{hk}$, and that no name repeats. Over $Q_R$ passes with $R_1$, $R_2$ and $Q_E$ passes with E, the whole run (the view, the states and all later calls) can be told from the run with ideal reads with advantage at most

```math
\mathrm{CR} + \mathrm{EUF} + \mathrm{coins} + Q_R\,(\mathrm{CCA} + \delta + u\,\mathrm{DPF}),
```

plus $`\mathrm{EUF} + Q_E\,(\mathrm{CCA} + \delta)`$ if E is honest and hidden. Here $u$ is the most slots that a pass has, 4 at level P and 8 at P-Loc. The simulator does not rewind.

*Proof.* Call the honest server $R_1$. We first make the verdict independent of the rows wanted, and then remove the two DPF keys in turn.

*Game 1.* Draw $e$ and $F(e; \cdot)$ from private tables indexed by name and needs. The games agree until an outside query holds a hidden word or two hidden words are equal. Until then each is uniform given the view, so this costs coins.

*Game 2.* Let $\Delta_s$ be the XOR of $R_2$'s unmasked answer in slot $s$ with the true answer to $k_s^2$ on $R_1$'s table. Declare a pass not void exactly when the public tests of V2 and V6 hold, $R_1$ answered this upload under this label, the reply delivered is the one that it signed, and every $\Delta_s = 0$. In that case hand the host the true data and rows. This agrees with Game 1 until a collision, a forgery or a decryption error. Indeed, a valid signature from $R_1$ names the label, this upload and this reply. So $\mathtt{rec}$ is $R_1$'s, and the caps, the clear part and, at level P, Fp are true by their digests; under any other $\mathtt{rec}$, $R_1$ signs nothing and both games void. Row $s$ is then the true row at $i_s$, XORed with $\Delta_s$. The true row passes Chk, and another string of that length that passes at the same table, index and cap collides with it at the leaf or at a node. So the verdicts agree.

*Game 3.* One pass at a time, encrypt zeros to $R_1$. It answers that ciphertext and label from a table, and any other pair through the decryption oracle, so each step costs CCA. Now $\kappa_1$ is a hidden word, and a label and upload have just one answer, so $R_1$'s reply is a uniform string, at a cost counted in coins. Its length and delay follow from the label and the length of the upload, by V5. An honest E is treated like $R_1$ in Games 2 and 3. Its answer is a function of the padded list, $y$ and $\mathtt{bh}$, and is handed to the host from a table.

*Game 4.* Nothing now reads the keys $k_s^1$. Only the upload to $R_2$ and $\Delta_s$ read $k_s^2$, and states depend on uploads only through the verdict. So we can replace $i_s$ by 0 in one slot at a time, at the cost DPF each. The reduction holds all wallet keys and computes $i_s$ itself.

Uploads, replies, verdicts, lengths and times now depend on no need, and depend on the wallet's keys only through the padded list sent to a malicious E. The reads in the clear are the same in both games, as functions of the run so far. This game is the simulator, which plays $R_1$, and an honest E, with keys of its own on the public chain. ∎

No step assumes that the attacker is ignorant of the needs. So the theorem still holds when a dropped payment has shown a nullifier, or a later spend will.

The terms CR, EUF, CCA and DPF are for an attacker that also runs the rest of the game, with all wallets and the honest servers' passes over their tables. The DPF keys of our code have 127-bit seeds and up to 16 levels. For an ideal generator, a hybrid over the levels and the leaf, for two indices, gives $`\mathrm{DPF} \le 34\,T\,2^{-127}`$ against $T$ evaluations of the generator. For a million wallets at P-Loc over a year, $uQ_R$ is about $2^{39}$, which [puts the term](../../code/sets/cell-light-clients/costs.out) at $`T\,2^{-83}`$, short of [profile P1](../../conventions.md#profiles-p1-and-p2). Seeds of 255 bits, with 256 rows to a leaf, bring it to $`T\,2^{-211}`$, and keys for Cel then take 257 to 546 bytes.

Fresh randomness keeps names distinct, but Replay can make one repeat. Then the wallet just resends its first upload. The next result covers this case, and with $Q_R = 0$ it covers the passes of level D.

**Proposition (repeated names).** Drop the hypothesis that no name repeats, and let $Q_R$ and $Q_E$ count distinct names. With ideal reads, let the simulator also be told which hosts have the same $Z$, and which passes have the same $z$, $\mathtt{hk}$ and $Z$. Then the theorem's bound holds.

*Proof.* Games 1 and 2 do not use the hypothesis. In Game 2, and barring the collisions that CR counts, a name fixes all the inputs of the chains $\mathtt{nm}$ in it. We make two claims about this game and the later ones.

First, *the inputs of a record's $\mathtt{nm}$ fix its contents, and a name fixes the needs of its pass*. Induct on writes. The claim on records names no time, so it survives Restore, Clone, Rollback, Crash and Replay, as in Lemma ML. Take a pass. Its name holds the $Z$, the setting, $\mathtt{rec}$ and the $\mathtt{nm}$ of the records used, which fix the shielded state. An upload is made only after the clear part and, at level P, Fp match their digests, so $\mathtt{rec}$ fixes these, even if it is false. At P-Loc, the name fixes Loc's salt and dimensions through $y$, $\mathtt{bh}$ and $\mathtt{rec}$, and with them the row of each nullifier. The pass on Cel also reads the rows kept from the pass on Loc. That pass was not void, so they are the rows of $R_1$'s table, which $\mathtt{rec}$ fixes, at needs that the same items fix; the rows of blanks were dropped. By V4 nothing else enters the needs. Now take a write. A rewind or a void is a function of the old record and of items that $\mathtt{nm}$ absorbs. Otherwise V7 computes the new record from the old ones, the $Z$, data in the clear that block hashes and $\mathtt{rec}$ fix, kept rows, E's answers and any $\mathtt{out}$ read at level S, and $\mathtt{nm}$ absorbs the last two.

So equal names have equal $e$, and equal uploads, since the padded list is a function of the $Z$ and the setting. In Games 3 and 4, replace the ciphertext and the DPF keys once for each name, and send the same bytes at a repeat. An honest server's masked answer is a function of the label and the upload, so it repeats too, and no mask covers two different strings. The verdict of a repeat depends only on the public tests and the new $\Delta_s$.

Second, *the simulator can tell which names are equal*. Apart from $z$, $\mathtt{hk}$, the $Z$ and the $\mathtt{nm}$, it knows every item of a name. Two $\mathtt{nm}$ are equal exactly when their inputs are. By induction the simulator can compare all of these but E's answers. A malicious E's answers it reads, since it chose the reply key. An honest E's answer is a function of the list, $y$ and $\mathtt{bh}$, so these answers agree once the other inputs do. ∎

### What private reads find

Four rows and four slots are fixed budgets. The next lemma says that a wallet within them misses nothing, provided that E is honest and the rows fetched hold its change. It also shows that false matches are rare. For real reads, add the bound of the theorem.

**Lemma (budgets).** With ideal reads, on valid chains and barring hash collisions:

(a) *Truth.* Every nullifier, cell, path and fingerprint kept is true. The test In accepts every note credited from a slot of E, barring a decryption failure and, with random oracles, the bad event of Lemma E.

(b) *Completeness.* Let the state below range $y$ hold, with exact status, all notes of positive value that a full scan credits to the accounts, and let $y$ be kept, with the default needs of V4. Let E be honest and serve every cell and seed outside the clear part that Dec yields under a listed key, so that there are at most four. Let the kept rows and clear part hold every matching cell, and every cell where Own accepts an output of positive value. At P-Loc, let at most eight of these notes be unspent at the start of $y$. Then the state has the same property at the end of $y$, and all unspent notes of positive value credited below $y$ are checked in $y$. If E runs $\mathrm{Dec}^\ast$, this is up to the terms of Lemma E.

(c) *False matches at level P.* Let B2 and the header hash be random oracles, and let $q$ count their queries by 32-byte words of input. On every valid chain, let the run's accounts have at most $M$ notes below $y$, none with a key that the attacker picks after $\mathtt{bh}$ is hashed, and let $y$ have at most $n_y$ nullifiers. Let at most $1 + w_y$ headers with valid work be found at the last height of $y$. Then, even if all nullifiers are known, some note matches a nullifier other than its own with probability at most $`(1 + w_y)\,M n_y\,2^{-40} + q^2 2^{-255}`$.

*Proof.* (a) Ideal reads hand over true rows and data. A credited slot passes Chk under a true $\mathtt{rec}$, so its row is true too, and the rest is as in Proposition D.

(b) A spend in $y$ of an older note publishes that note's one nullifier (Lemma N of the specification), which matches in Fp or in the Loc row asked for; rule P2 chooses Loc's salt so that no row overflows. Its cell is kept and shows the full nullifier, and other matches show a different one. A note of positive value made in $y$ lies in the clear part, or is found by Own in a kept cell, or is one that In accepts. In the last case Dec accepts, E serves $\mu$, and $\mathrm{Enc}(\mu) = c$ because Dec re-encrypts. By Lemma (one range), none of these new notes is spent in $y$.

(c) The second term covers a fresh oracle output that equals an earlier output or a word of an earlier input. Otherwise, when a header is hashed, the queries so far fix all cells at or below it, and so all notes and nullifiers, and neither $\mathtt{bh}$ nor the salt has been queried. The fingerprints of distinct nullifiers are then fresh, and independent of the test of work. Take a union bound over pairs and over headers with valid work. ∎

At 100 transactions per second a range has 240,000 nullifiers. So if no block is discarded, a note has a false match in about one range of 4.6 million, or one of 9,200 at 50,000 per second. The match costs it one of the four rows. The hypothesis on change in (b), though, can fail well within the budgets. Fp locates only the matching cell, so at level P a transaction that crosses a row boundary can leave its change in a row that is not fetched.

**Proposition P (two servers and a detection server).** Under the hypotheses of Proposition (repeated names), and up to its bound, the attacker's view of reads at level P or P-Loc can be simulated from the same items as at level B (the sessions' ranges, servers, times and settings, and the repeats of channel randomness), and from the equalities among $z$, $\mathtt{hk}$ and $Z$ that are listed there. If it runs E, it also learns the padded lists of detection keys and which endpoint sends each, and can omit receipts as in Proposition D(b).

*Proof.* Pass to ideal reads. The view then consists of the reads in the clear and the simulated passes. By V6, the reads in the clear, the start times of passes and the writes follow (B1) to (B3), and the tests of V2 are public. So the induction in Proposition B(a) goes through, with one addition. A range can also be void by a pass, and the simulator computes that bit from its own view. The order of the passes is fixed, so their times, ranges, tables and numbers, which are all that the simulator is told beside the listed items, follow from the run so far. A bad slot from E is dropped silently, and on a valid chain a slot credits only a true receipt, by part (a) of the last lemma. ∎

This covers the reads, and we leave open whether the wallet's later payments keep their privacy. They skip unchecked notes, so they depend on budgets and false matches, and the privacy theorem does not cover a wallet that branches on these. Level P has four further limits.

(i) *Spam blinds it.* E returns four receipts per range, so a fifth is missed, and anyone who knows an address can fill the slots for four fees. A reply that grew, or a second read after an overflow, would be visible to the network, and a payer could use that to link two addresses. Corollary 11(b) of [keyless message detection](../delivery/keyless-message-detection.md) is a lower bound of this kind for receipts, and Proposition F of the barriers page is one for spent status, in a statistical model. A variant, *level I*, gives E the incoming viewing key so that it can fill the slots by value, but E then reads every receipt.

(ii) *What it misses needs level D.* A wallet must read again at level D to find its own cells outside the four rows fetched, the change from spending a note that it missed and, at P-Loc, the status of notes beyond the eighth. In these cases it is no longer true that [the viewing key sees every spend](../../goals.md#z7), that [receiving depends only on keys and the ledger](../../goals.md#z18), or that [the wallet keeps no memory that matters](../../goals.md#r39).

(iii) *The two servers must not collude.* Together they see which rows the wallet fetches, and so can place its transactions within 11 cells. At P-Loc they also see the row in which it looks up an unspent nullifier. That row's index is a short hash of the nullifier, under a new salt in every range. With enough of these hashes, the servers recognize the nullifier when it is published. They can also fake a note's status, so that the user pays twice. Nor do the reads have forward secrecy, since each upload is encrypted to a key that the setting fixes (V1). An attacker who runs one server, records the network and later obtains the other's decryption key sees all past reads under it. In the same way, an honest E's key opens every detection key that was sent to it.

(iv) *Either server can stall every read.*

### Level F: a server scans

The wallet gives E its full viewing key, though never $\mathtt{hk}$. The reply has one size: its 32 most valuable notes with their Merkle paths, which come to 54 kB, or 63 kB at 50,000 transactions per second. E sees all that this key opens (Section 8 of the specification), which is nearly the account's whole history. It can lie about what In accepts, and can call a spent note unspent, so that the user pays twice. It cannot steal, since spending needs a signature from the spending key, which stays on the user's signing device. If E is the user's own node, reading at level B and paired with the phone by hand, outsiders see only $L$ and the setting.

## 4. A better format, and open questions

At level D the fields $x$ and $\mathtt{out}$ come from E unchecked, which is what lets it hide sent payments, and at level S $\mathtt{out}$ is unchecked too. If $\mathtt{cs}$ committed to both directly, the wallet could read those 64 bytes from anyone and check them. E would send only the 32-byte seed, and the chain would be no larger. [The sealed-cell design](../systems/sealed-cell-design.md), which splits the cell's proof in two, binds both fields to the header. It keeps levels B and S, uses D only for watching and receiving, and does without P (Appendices D.6 and D.10 there).

Beside the privacy of payments at level P, two questions are open. First, can a server be given less than a detection key for all time? A key for one of the eight key pairs does not help by itself, since the wallet needs all eight scanned to be sure of its receipts. Formats that add a clue to each payment do give less: in the oblivious message retrieval of [Liu and Tromer](https://eprint.iacr.org/2021/1256) the server does not learn which messages match, and the fuzzy message detection of [Beck, Len, Miers and Green](https://eprint.iacr.org/2021/089) hides them among false matches. A cell has no field for a clue, and [the cell design](../systems/cell-design.md) gives the price of one. Second, do Lemma E and the theorem on unbatched reads hold against quantum queries to the oracles?
