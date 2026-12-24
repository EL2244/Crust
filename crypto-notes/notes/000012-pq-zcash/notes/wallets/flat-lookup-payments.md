# Finding payments from the seed with an eight-byte tag

A *stateless wallet* treats its files as a cache, and must be able to find its money from its seed alone. In our recursive design, a shielded ledger built on hash-based proofs, it does so by [scanning](../../09-delivery.md): it downloads every payment and tries to decrypt it. With an ML-KEM-1024 ciphertext inside, a payment has 2,272 bytes, so at ten payments per second a scan reads about 2 GB per day. Can such a wallet read less?

One answer is a short tag that the payee can recognize, derived from a shared secret and a counter. A stateless wallet cannot rely on keeping either. So we use things that are already there. The tag is an AES encryption, cut to eight bytes, whose key is a hash of the KEM public key in the payee's address, and whose input is a nonce hashed from the transaction itself.

Suppose that Alice pays Bob. Bob's seed gives $q=4{,}096$ KEM keys, and each of Bob's addresses holds one of them. Alice computes the tag from the address and the transaction, and remembers nothing. Bob downloads about 11 bytes for each payment on the chain, its nonce and a few bits that depend on its tag, and tries every key on every nonce. Bob then fetches the few payments that match through [our private lookup](../delivery/private-batch-lookup.md), a lattice scheme built to hide from the server which rows were read, assuming key-dependent Ring-LWE.

At ten payments per second, [we compute](../../code/delivery/private-batch-lookup/costs/daily.py) that a wallet that keeps to our schedule reads 16.7 MB per day, 118 times less than a scan. That load is above the 6.7 per second that the design's relay rules admit, and at three per second the wallet reads 8.5 MB, 70 times less. The tag fits in spare bits, so payments do not grow. Under the design's own assumptions, we prove that an approved payment to an honestly issued address can be found by its tag, if the user compares the address's fingerprint and all parties agree on the chain, its memo versions and its kinds of seed (Theorem F1), and that with a true birthday, true headers, filters and answers, an honestly written cache, no nonce that occurs 17 times in one table, and honest servers that keep archives, the wallet's scheduled, padded reads find every such payment (Theorem F2). The lookup's theorem covers what these reads show a server, under its own hypotheses, which include a sound proof of the server's tables. That the chain, the tags and the reads together leak no more than we list is a conjecture (F5). Our results concern classical attackers.

The saving comes from giving up part of the goal of [reusable, unlinkable addresses](../../goals.md#r41). Anyone who holds one of Bob's addresses can compute the same tags, and so sees every payment to its key. Such an address cannot be published. Bob also saves far less computation than traffic, waits six hours on average for a payment to be credited, and depends on a server that proves its tables correct. A copy of the wallet can repeat a payment without warning for about 12 hours. So scanning remains the default, and a seed opts in to tags.

Recognizing a keyed function of a nonce by trying every key is a well-studied idea. [Juels and Weis](https://eprint.iacr.org/2006/137) analyze it for RFID tags, and [Fischlin and Sanina](https://eprint.iacr.org/2021/1597) for Bluetooth's resolvable addresses. [Damgård and Østergaard](https://eprint.iacr.org/2006/234) prove that with independent symmetric keys, the reader in a strongly private and sound RFID system must try virtually all of them. [Auerbach et al.](https://eprint.iacr.org/2026/1926) use such tags in anonymous authenticated KEMs, and prove for a natural class of tags that finding the key costs about as much as trying every key, even with precomputation. Theorem 11 of [our lower bounds for stateless wallets](memoryless-wallet-barriers.md) limits what tags can do if addresses are to be unlinkable.

## 1. The payment format

We call the protocol FL. It modifies the recursive design's *eight-key memo* M, and has to be adopted at genesis. Appendix A of [the specification](../systems/recursive-design-specification.md) defines M, and numbers such as [86] name the checks there.

We need only an outline of M. An untrusted computer, the *host*, lays out a payment as a *plan*. A *device* that holds the seed checks the plan, and shows the user a fingerprint of each payee's address. The result is a *bundle* of spends and outputs in $c$ groups of four, whose *body* is everything but the proof. Each group publishes a hash of itself. The last of these, $A$, is signed, unpredictable, and can be mined only once.

The body carries a memo in 32-byte words: one header word, a two-word *record*, and $c$ *entries* of 57 words. From the record the payer recovers the change, and the *fee note* that returns whatever was set aside for the fee and not used. Each entry encrypts one note to a KEM key $\mathit{ek}$, or is a filler. An address holds such a key and a 128-bit index $j$, and its fingerprint binds both.

### Two kinds of seed

A seed of kind 0 scans as under M, with 8 KEM keys per account. A seed of kind 1 has $q=2^{12}$ keys and reads by tags. Its index picks a key as under M, but modulo $q$ in place of 8, and readers test this in [96]. Both write the same memo format, which has its own version number $v_F$, so that the chain need not show who uses tags.

The kind is a field under the seed phrase's checksum. It is hashed into the seed, so the two kinds share no keys. It also takes three bits of $j$, which hosts, devices and readers test ([87], [99], [106], and when an address is displayed), and the device shows it for payer and payees. Each *branch*, or set of consensus rules, lists one memo version of this form and the kinds in use, which are never removed. A device of kind 1 refuses other memo versions.

Kind 1 has a single account, which cannot be shared. It has no address for transparent coins or for *mints*, the notes that are created in the clear, and it keeps no such output for itself, though it can pay out to the transparent pool. To issue an address, the wallet redraws the index up to 64 times to avoid keys that have been paid, and for the first 16 draws also avoids keys in its cache. The default address and its key are reserved for the user's own payments into the wallet.

### Tags and marks

An entry of M packs the note's value, its position in the bundle and $j$ into one masked word, as 64, 64 and 128 bits. But 51 bits suffice for a value and 13 for a position. That frees the top eight bytes, which we leave unmasked for the tag. Entry number $a$ has

```math
\nu_a=H(A,a),\qquad k=H\bigl(\mathsf{par},H_{\mathrm{ek}}(\mathit{ek})\bigr),\qquad \mathrm{tag}=\text{AES-256}_k(\nu_a\Vert\mathit{bp}).
```

The nonce $\nu_a$ and the tag are cut to eight bytes. The eight bytes $\mathit{bp}$ are the branch and four bytes of the chain's identifier, and $\mathsf{par}=(v_F,8,t,l)$ holds M's parameters, with the lengths $t=2$ of a text and $l=49$ of a key, in words. The new uses of the ledger's hash $H$ take three new domains.

For each output to a payee of kind 1, exactly one entry carries this tag; if several payees fit the output, the first counts. An address that the payer's own seed has issued is a payee like any other. Every other entry carries the pseudorandom value $H(k_1,A,a)$ in its place. These are the fillers, the entries to kind 0, and those of M's *own payees*, the further change that goes to indices which are never handed out.

The payer must find its own payments too, to recover the change. For that the header word becomes $(v_F,\mathrm{mark},t,l)$. The eight-byte *mark* is $H(k_0,\nu_0,\mathit{bp})$ for a payer of kind 1, and $H(k_1,A,c)$ for kind 0. The secrets $k_0$ and $k_1$ come from the payer's change key, as $\mathrm{key}(\mathit{chg},11,0)$ and $\mathrm{key}(\mathit{chg},12,0)$.

### What the device and the reader check

A malicious host could make a payment unfindable just by writing a wrong tag. So the device recomputes the header word and all $c$ tags, fillers included, in $3+3c$ calls. It also checks that values are below $2^{51}$, that positions are below $2^{13}$, and that $c\le32$. A device of kind 1 refuses a bundle with no fee note, so the record always has one to open to [92]. Where M tests that a memo starts with $\mathsf{par}$, devices and readers compare the header word apart from its mark.

An entry is *listed* if its memo's version belongs to the body's branch, $`a<c\le32`$, and the memo has exactly $3+57c$ words. The mark is listed with entry 0. Servers index exactly what is listed, and every reader of kind 1 applies the same rule, even when it has whole blocks or is checking a proof of delivery [108]. It opens a listed entry only under a key that matches the tag. It looks for change, own payees and sent payments only in a *marked* body, one whose mark matches and whose record opens to the fee note's commitment, whatever the value. This test takes the place of M's condition that a sent payment spend one of the wallet's notes. Holders of the view root, from which the change key comes, can plant marked bodies from their own funds. So, as under M, the payments of a marked body that spends none of the wallet's notes are listed as unapproved, and their addresses are never reused.

## 2. Reading and sending

The lookup hides which rows a wallet reads, but not when or how many. So the wallet reads on a schedule, in *passes* of fixed size that it pads with dummies, and whatever does not fit goes into a backlog. This section gives the main rules, and Appendix A the rest.

### What the server offers

The chain is divided into *windows* of 512 blocks, about 11 hours. The server also offers the *recent range*, the 512 blocks below a *tip*. Every eighth block is a tip, and the wallet takes as $B$ the newest one at least 10 blocks below its newest header, so $B$ is 10 to 17 blocks deep. For each range it builds the first three tables below. A hash-based proof, the [*tie*](../delivery/keyless-window-tie.md), shows that they are the right tables for the block headers.

| Table | What it holds | One pass asks for |
| --- | --- | --- |
| Tags | Each listed entry's whole tag, its mark or number, and its place on chain | $g=56$ nonces, or 120 at higher loads |
| Bodies | The bodies. A *wide* one takes several rows, of which the first is its *head* | 4 rows |
| Words | The place of each nullifier or other value that a spend or output records | 8 values |
| Files | The *epoch trees* | 116 notes |

A note has a different nullifier in each *epoch* of 4,096 blocks. An epoch tree holds a closed epoch's recorded values as a sorted Merkle tree, so the right row of it either shows a note spent or proves that it was not spent in that epoch.

The list that the wallet downloads whole is the *filter*. For each listed entry it has the nonce $\nu$ and the top 27 bits of $s\cdot\mathrm{tag}$, and for $a=0$ also the top 15 bits of $s'\cdot\mathrm{mark}$. The products are in $`\mathbb{F}_{2^{128}}`$, and $(s,s')$ is a pseudorandom function of the memo version, the branch and $\nu$, keyed by a *salt* that is hashed from the range's last header. Sorted by branch and nonce, the filter compresses to about 11 bytes per payment.

Why not just truncate the tag? Someone who knows a key could then write wrong tags that agree with the right ones in the bits shown. With multipliers drawn after keys and entries are fixed, a wrong tag matches only by chance, independently for each nonce (Lemma Q in Appendix B of [the lookup page](../delivery/private-batch-lookup.md)). Over $2^{12}$ keys, 27 bits make that probability about $2^{-15}$, the same as for a mark.

The entries that share a nonce form a *run*, nearly always of length one, and the wallet refuses a filter with a run longer than 16. A run *matches* if the filter's bits are right under one of the wallet's keys. It is a *hit* if a whole tag or mark is right too.

### Catching up

The wallet keeps two cursors, which say how far it has read the windows and the epoch trees.

0. **Schedule.** The wallet reads each window at a pseudorandom time 10 to 58 blocks after its end, or else on waking. It checks the headers, and drops whatever it learned from blocks that have left the chain. It pads the number of unread windows to a power of two, and runs steps 1 and 2 on each, oldest first.
1. **Tags.** It fetches the filter and its tie through a separate network endpoint, and tries its keys offline. One pass over Tags then asks for the matching runs. Four slots go to the newest of its own plans whose $\nu_0$ is in the filter with a matching mark. The other matching marks form one request, or *need*, and the matching entries another, which is asked only if the first is. A need is asked whole or not at all, and one that is not asked is *owed*. A pass over Bodies follows, with two rows for incoming hits and two for the wallet's own.
2. **Bodies.** A second such pass reads further rows of wide bodies, and then further bodies. The wallet checks each note's tag, birth height and path in the tree of notes. It tests the nullifiers in its own bodies against its older notes, and keeps them to test on notes that it learns later. A hit whose body is still unread becomes a *debt*, and the window cursor moves to the window's end. Owed needs and debts make up the *backlog*.
3. **Epoch trees.** Once no window is unread, the wallet reads the new epoch trees in order, up to the lowest backlog. It asks each about all the notes that were unspent, as far as earlier trees and its own bodies show, at that epoch's end. A note whose nullifier is there is spent. The epoch cursor advances when all the notes have their rows. It never passes an unread hit, so a note that is found late is still born above it.
4. **Backlog.** The wallet works off the backlog oldest first: owed needs by splitting them into pseudorandom parts, and debts by further passes over Bodies. Past set limits it downloads the table or the window whole. If it woke off schedule, this step waits for the next scheduled time at which it is awake, or for the user.

Step 1 has one more rule. The answers for plans are always used, but the answer for the other marks is used only if it has at most 27 hits (53 when $g=120$). The answer for entries is used only if it has at most 16 hits (32), and those marks had at most 4. Otherwise the answer is discarded and the need is owed. Here and in step 4, an answer for marks counts only whole marks as its hits, and an answer for entries only whole tags. This reserves the remaining slots for runs that match by chance. As long as those fit, their number, which depends on the wallet's keys, has no effect on what the server sees next.

Only an always-on host acknowledges payments unprompted, 64 blocks after the window's end. A user who cannot wait may ask for a *look*, which runs steps 1 and 2 on the recent range, at their fixed sizes. What it finds is shown and may be spent, but moves no cursor and prompts no acknowledgment.

### Sending, and paying once

The cache may be half a day old, and a copy of the wallet may have spent since. So a *send* first asks for its inputs' nullifiers, eight to a pass, in the unread epoch trees, and then in Words of every window since the last epoch tree and of the recent range. If it finds one, the payment is abandoned, though the reads run to their end.

The harder danger is to [*pay twice*](../../10-wallets.md): to retry from other inputs a payment that seemed lost but was mined. As under M, a retry spends an input of the plan that it replaces, so that only one of the two can be mined. The cache keeps up to 64 plans for this purpose, and a 65th waits.

An ordinary plan expires within 46 blocks, though the user may ask for one that lasts for epochs. A plan is *dead* once the last height at which it can be mined lies below the window cursor and below all backlog that concerns marks.

- A kept plan whose $\nu_0$ appears in a filter counts as mined and pending until it is dead. Its inputs are locked, and new plans need not conflict with it.
- A dead plan is dropped if it was paid, or if its first input left the chain or was spent by an own body that the wallet has read. Otherwise that input is *kept* until the tree of the plan's last epoch shows it unspent, and it goes into the next plan for the same fingerprint.
- If an unpaid plan is not pending, and its first input is found spent by a body that the wallet has not read, that input enters no send. The wallet warns, and bars the fingerprint until the user decides.

A copy of the wallet learns of its twin's plans only from the chain. So the wallet shows a warning, under which the user is to hold back any retry, while one of these holds:

- the window cursor is below $B-512$;
- a need for marks, a mark that belongs to no plan, or a kept input is outstanding;
- a spend has been found at a place that the cursor and the reads of own bodies have not passed;
- the window cursor is at most $t_0+56$, where $t_0$ is the height at which the wallet was restored, and it has not finished reading the marks up to $B$. Ordinary plans made before the restore expire by $t_0+46$, and until the cursor has passed that height, a retry waits for the wallet to search for them up to $B$.

## 3. What we can prove

All statements here take the hypotheses of M and of the recursive design, valid blocks, and a true *birthday*, a height below which the seed has received nothing. The *closure* of a seed is the set of notes that its reader, with the rules of Section 1, finds when run on every block above its birthday. Theorem F1 says that approved payments lie in the closure, and that the hits are enough to compute it. Theorem F2 says that the sessions of Section 2 read every hit or keep it in the backlog, which honest servers with archives let them settle.

**Theorem F1 (delivery).** Assume that a witness is given for each accepted proof, and that devices, readers and tables agree on the chain's identifier and on each branch's memo versions and kinds. Let a device check a bundle as its seed's kind, and let the user approve it after comparing the fingerprints of honestly issued addresses. Then for any hosts, except on a break of the hash or a KEM decryption error:

- (a) If the bundle is mined, each payee's note is in that payee's closure, and the payer's own notes are in the payer's, whatever funded the bundle.
- (b) A reader of kind 1 that sees only the listed entries and marks that match its keys, with their bodies, finds exactly the closure.

*Proof.* (a) The device checks $c\le32$ and the memo's exact length [86], so every entry is listed. A fingerprint binds $j$, and hence the kind, and it binds $`H_{\mathrm{ek}}(\mathit{ek})`$, so the payer's $k$ is the payee's. The signed transaction identifier covers $A$, the memo and the branch, so the tags and the mark that are mined are those that the device recomputed, under the $\mathit{bp}$ that readers use. A payee of kind 1, the payer's own seed included, therefore opens its entry. The device sees the whole bundle, fee note included ([80], [75]), and tests that the record opens to it [92]. So for a payer of kind 1 the body is marked. The payer's reader then runs M's tests for the change, the fee note and own payees ([97], [94]), which use no tag. Within the checked ranges, the shorter packing is one-to-one. M's tests read the header word only to compare it with $\mathsf{par}$, so they run on this memo as on one with 8 in place of the mark. The rest is delivery for M, as stated in Section 6 of [the lookup page](../delivery/private-batch-lookup.md), with the bound on decryption errors multiplied by $q/8$. (b) Every test by which the reader finds a note reads one body alone, and it accepts nothing without a matching tag or mark. ∎

We also expect a seed of kind 0 to have exactly the closure that it has under M. Lean proves this for the reading of a single entry (`FL.kind0_back`, `FL.kind0_exact`).

**Theorem F2 (sessions).** Take the hypotheses and exceptions of Theorem F1. Assume that the headers, the filters and the lookup's answers are true (the last two are the tie's job), that only honest hosts wrote the cache, and that no run is longer than 16.

- (a) Every hit below the window cursor has been read or is in the backlog. Below a height that lies under the window cursor and all backlog, the wallet has found every note of the closure and every marked spend, which includes all approved spends. A note that it holds as unspent was not spent below the epoch cursor.
- (b) A send accepts no input that was spent in a tied range below $B$. This leaves out the oversized windows that sends skip (Appendix A).
- (c) Given honest servers that keep archives, step 4, once it runs at a scheduled time or for the user, settles the backlog that it starts with in finitely many passes.
- (d) Let the wallet be copied or rolled back, and show no warning. Then for each of its seed's approved payments mined below $B-512$, it has read the body or holds the plan as pending, unless two of the seed's plans share their $\nu_0$.
- (e) Entries tagged to the wallet's keys add no need for marks and no debt on an own body, as long as the windows have table shapes and the marks that match by chance fit their reserve. They change the reads of a send with given inputs only through the number of unread epoch trees.

*Proof.* Parts (a) to (c) are Theorem 6(b) of [the lookup page](../delivery/private-batch-lookup.md), whose proof follows four invariants of the cache through every write, and does not use the time at which a step runs. For (b), that proof covers each input from its birth up to the tip, the recent range included. Approved spends are marked by the proof of F1(a).

(d) The first warning is off, so the payment lies below the window cursor. Its body is marked, so its mark is a hit, and by (a) it has been read, lies in an owed need, or is a debt. The second warning is off, so no need for marks is owed, an oversized window included, and an unread mark has the $\nu_0$ of a kept plan, which is the payment's own. That nonce has appeared in a filter, and the plan is not dead, since the debt is backlog that concerns a mark and lies at a height where the plan can be mined. So the plan is pending.

(e) In step 1 the marks take their slots before the entries, and whether their answer is used depends only on the whole marks that are right. Own bodies have their own two rows in every pass over Bodies. The passes of a send are fixed by its inputs, the plans, the tip and the epoch cursor, and none of them waits for step 4. ∎

With $H$ a random oracle, $m$ plans of honest hosts, with distinct $A$, meet the exception in (d) with probability at most $\binom{m}{2}2^{-64}$. A malicious host chooses words that enter $A$, so about $2^{32}$ queries give two plans of its own the same $\nu_0$. But the proof needs only that the payment's $\nu_0$ is not that of another plan in the cache, which honest hosts wrote. So if its plans repeat no honest plan's $A$, such a host adds only $Qm\,2^{-64}$, for $Q$ queries to $H$, to the probability that the conclusion of (d) fails.

By part (e) a flood cannot block a send from an intact cache with fewer than 64 plans, though it can add passes over epoch trees. It can hold up a retry, which waits on the warnings.

Part (d) leaves a gap. A copy can miss the last $512+17$ blocks, and an ordinary plan can be mined up to 46 blocks after it is made. So there are 575 blocks, or 12 hours, against one hour under M, in which a copy may retry its twin's ordinary payment without warning. For an ordinary plan made before a restore, the last warning cuts the restored wallet's gap to $46+17$ blocks, or 80 minutes, during which the plan can still be mined above $B$. The only guard in either case is for the user to check on the device that the retry names the same input. The warnings have their own cost: when a dead plan is not dropped, its first input is kept, and a retry waits for the tree of the plan's last epoch. On average that takes half an epoch, the 512 blocks until the tree is out and 34 for the schedule, or 54 hours.

If the tie is unsound, a server can hide payments and spends, and alter memos and heads. A credited note is still a real note of the wallet's, by Theorem 5(c) of [the lookup page](../delivery/private-batch-lookup.md). But paying only once rests on the tie, even with an intact cache. A server that forges a tie can alter a mined plan's body, so that it seems to spend the first input without paying the payee. Our wallet then drops the plan once it is dead, and a retry from other inputs pays twice without warning.

A run of 17 shows in every filter for its window. Every wallet of kind 1 that has to read that window would refuse the filter for good, and its window cursor would stop there. Since $A$ is mined only once, such a run takes 17 inputs with one 64-bit hash, at [about $2^{63}$ classical queries](../../code/delivery/private-batch-lookup/terms/chance_passes.py), or at most $2^{36}$ quantum ones by 16 Grover searches for one nonce. The search can be made in advance, since $A$ reads no anchor, branch or expiry height.

The short nonce also limits the tags themselves. In the next two results $H$ is a random oracle, AES is an ideal cipher and the key $k$ is uniform, as it is for an attacker who lacks $\mathit{ek}$ (step 7a of Appendix B). The attacker makes $Q$ queries to $H$ and AES, among which we count the nonces of the entries that it writes. We omit the $2^{-128}$ per pair of inputs that separates a random permutation from a random function.

**Proposition F3 (repeats).** Within a branch, $m$ tags that honest hosts make under one key have distinct nonces, except with probability $\binom{m}{2}2^{-64}$. For a million payments that is $2^{-25}$. They then look uniform unless the attacker queries AES under $k$, which has probability at most $Q2^{-256}$.

**Proposition F4 (copies).** Let honest hosts make $m$ tags under $k$. Let the attacker write $r$ entries in bundles whose hash $A$ is not that of an honest plan. Then one of its entries matches a whole tag under $k$ with probability at most $(Qm+r)2^{-64}+Q2^{-256}$. And one of its entries repeats the nonce of one among $T$ entries of honest plans with probability at most $QT\cdot2^{-64}$.

*Proof.* Each honest plan has a fresh $A$, so its nonces are independent and uniform. The attacker's nonces come from queries at other values of $A$, and each such query meets a given honest nonce with probability $2^{-64}$. At any nonce not yet shown, $`\mathrm{AES}_k`$ gives a fresh value, as does $H(k_0,\cdot)$ for a mark. ∎

A different bundle with an honest plan's $A$ could simply repeat that plan's nonces and tags. That the ledger's proofs and signatures keep such a bundle off the chain is part of Conjecture MJ in Appendix G of [the specification](../systems/recursive-design-specification.md).

An entry that copies a nonce and its tag costs the key's owner a read of one to three rows of Bodies.

For privacy we build on Theorem MS of [the specification](../systems/recursive-design-specification.md), Appendix G, which simulates the memos of M from a stated leak. Call a KEM key of kind 1 *known* if the account's incoming viewing key is open, or once an address with that key is *held*, both in the sense of that theorem. Held addresses include those paid by entries that are disclosed, or that a payer's outgoing viewing key opens, even if their strings are never shown. Both properties are fixed when the viewing key or the address is made, so a key becomes known late only through a new address.

**Conjecture F5 (privacy).** Take the hypotheses of Theorem MS, (A), (B)(i), (C) and (D) of Theorem 5 of the lookup page, and the hypotheses of Proposition 2 there, with $`H_{\mathrm{ek}}`$ a random oracle and AES an ideal cipher, neither computed in a circuit. Then the attacker's view of FL can be simulated, within the error of Appendix B, from the leak $L_J$ that the specification gives for the ledger with M, together with:

- the kinds of the held addresses;
- the key, number and nonce of every entry to a known key, past ones included;
- the draws made in issuing addresses, and the verdicts on payments that are handed over;
- what servers see when Section 2 is run on symbolic names and times, in place of keys and bytes, with a copied entry counted as a hit of its key, and with the further rows of an epoch tree for nullifiers that the attacker has seen.

This is Conjecture 8 of the lookup page, and Appendix B gives our evidence for it. Part (i) of hypothesis (B) says that the blocks are fixed before the salt of their tables. The rest asks, roughly, that the sets of things looked up together be fixed apart from the table's code. Proposition 2 in Appendix B of [the lookup page](../delivery/private-batch-lookup.md) proves this of our rules, given part (i), valid blocks, the hypotheses of Theorem 6 there and an honestly written cache, barring a hash collision. Payments funded from the transparent pool lie outside Theorem MS, and so outside the conjecture.

## 4. Who learns what

These are the main leaks that we know of in our protocol. [Three scripts](../../code/wallets/flat-lookup-payments/README.md) compute the figures for shared keys, looks and floods.

**The chain** shows the number of groups, as under M. A bundle that has transparent inputs, or uses M's format for long texts, must come from kind 0.

**The holder of an address** may be a payer, an auditor, or anyone with a leaked list. The holder recognizes every payment to that key for life, whatever the payer's kind and even before it is mined, and so can see which peer relayed it or censor it. The index, the position and the shielded value stay hidden.

Two addresses of one wallet share a key, and so are linked, with probability $1/4{,}096$, against $1/8$ under M. Among 75 addresses drawn with no memory, some two share a key with probability about $1/2$, and among 365, about 8.5% share theirs with another. Someone who can request $q$ addresses collects 63% of the keys from a wallet with no memory, and so sees the payments to 63% of its later addresses. From a wallet that avoids the keys in its cache, [the requester collects 96%](../../code/wallets/flat-lookup-payments/keys.py). That wallet steers toward the remaining keys, so its next address has a collected key with probability about $0.96^{17}\approx1/2$. After a quarter more requests, the probability is 99%.

A new address can also have a key that has already been paid, and its holder then sees the earlier payments to that key. A stale copy of the wallet hands out such keys, and so does any wallet as its keys run out. When 99% have been paid, all 65 draws of the index give a paid key with probability $0.99^{65}\approx1/2$, so a new address has one at least that often. A requester who pays tiny amounts to the addresses that it collects can use up the unpaid keys, and then collects the paid ones.

**A server** sees the wallet's network endpoint, when it reads, whether it is sending, and how far behind it is. A restore shows the birthday, and a look shows how fast the wallet's hardware is. The server also sees any load beyond the padding: more than four receipts or four sends in a window (two, if they are wide), more than eight nullifiers in a send, or more than 116 notes. Each send leaves a fee note, so a wallet that pays daily and never merges them passes 116 in four months. Backlog links one session to the next.

**A server that works with a holder** can cause such a load at will. Five tagged entries in a window overflow the four rows of Bodies, and so pick out the wallet's endpoint. Four entries reveal whether it received anything else in that window. Seventeen (33 when $g=120$) leave a need owed. Backlog holds back the epoch cursor, so until it is worked off the wallet's sends can read extra epoch trees, and stand out too. A gift of about a hundred notes brings the wallet to the edge of 116, where the number of passes over the next epoch tree shows whether it has sent or received. A server that works with a payer can find the endpoint by withholding service, as under M, and for one fee can link an address to a spend that follows a look.

With no address at all, an attacker can still make some wallet stand out. It can copy the nonces and tags of entries from a year's traffic, which we take at ten payments per second. If a million wallets share that traffic equally, [about $2^{46}$ queries](../../code/delivery/private-batch-lookup/terms/chance_passes.py) give two copies for one wallet, and $2^{39.4}$ give one for a wallet that has two real receipts in the same window. Two copies of a chosen entry make its payee's wallet stand out in the same way, if the payee is of kind 1. They need two preimages of its nonce, at about $2^{65}$ queries, or $2^{33}$ by Grover search. The attacker can also grind 240 or 480 values with a common prefix into an epoch tree, enough to fill five rows of 48 or 96, which can add a pass for a wallet that asks about that prefix. This takes about $2^{40}$ hashes, and a plan that is broadcast and never mined shows a nullifier to aim at (Appendix B of the lookup page).

**A holder alone** can tell from acknowledgments whether a wallet missed its scheduled times. Sixteen tagged entries (32 when $g=120$) hide a receipt from a look, since the answer for entries is then discarded. Fewer can crowd it out of the four incoming rows of Bodies, if they go to distinct keys or to the receipt's own. Then $j\ge4$ entries hide it with probability $1-4/(j+1)$, and two in wide bodies [with probability 1/3](../../code/wallets/flat-lookup-payments/look.py).

A holder can also flood the wallet. Each further pass over Bodies takes a new set of lattice keys and serves two incoming rows, which [comes to](../../code/wallets/flat-lookup-payments/flood.py) 0.13 to 0.21 MB per row at 0.1 to 10 payments per second. An entry in a wide body takes two or three rows. The wallet downloads the window once that is cheaper, so a flood costs about a scan at most. By filling blocks with the worst of five patterns of junk, anyone can raise a day's reads to [20 to 23 MB](../../code/delivery/private-batch-lookup/costs/daily.out), provided that servers can prove tables that large. [The tie that we have built](../delivery/keyless-window-tie.md) covers no such shape. [Seven blocks of junk](../../code/delivery/keyless-window-tie/hash/capacity.out) at three payments per second, or four at ten, leave a window with no tie. Every wallet of kind 1 must then wait or download the window's bodies (Appendix A), about 0.3 or 0.9 GB.

Kind 0 gives up a little too. It loses bundles of more than 32 groups, long texts to payees of kind 1, three bits of its index, and part of the crowd that it hides in. Its device needs AES to pay kind 1. And a user of kind 1 who wants a public address, mining rewards, deposits from the transparent pool or a shared account needs a second seed, of kind 0, and has to scan for it.

## 5. Costs

[One script](../../code/delivery/private-batch-lookup/costs/daily.py) computes a day's reads for a wallet that keeps to the schedule and sends once, block headers included. A payment here has one group. Blocks hold about 12 such payments per second and the relay rules admit 6.7, so the last two columns look beyond the design as specified. The *baseline wallet* is Tachyon's stateful delivery flow, [costed by us](../../conventions.md#terms) on the same tables and schedule.

| Payments per second | 1 | 3 | 10 | 100 |
| --- | --- | --- | --- | --- |
| Kind 1, MB per day | 6.2 | 8.5 | 16.7 | 108 |
| Baseline wallet, MB per day | 4.7 | 5.1 | 6.1 | 11 |
| Scanning, MB per day | 198 | 591 | 1,965 | 19,632 |
| Kind 1, GB to restore a year | 1.8 | 2.6 | 5.5 | |
| Scanning, GB to restore a year | 72 | 216 | 717 | |

Up to ten per second, the figures for kind 1 use a fixed list of table shapes. They assume that the ties that a send needs are joined into one proof, which saves 0.27 MB. The last column and the baseline choose shapes freely.

At low loads, headers and the lookup's fixed costs dominate, and kind 1 is close to the baseline. But the filter grows with the traffic. At ten per second it is 4.3 of the 6.5 MB that a window or a look takes, while a send takes 1.6 MB. A wallet that is opened once a day, with a look, reads 25 MB at that load.

Computation is linear too. At ten payments per second the wallet makes 3.5 billion AES trials per day. On one server core [they take](../../code/delivery/private-batch-lookup/trial/time.out) 4.3 s with 512-bit AES instructions and 10.5 s with 128-bit ones, against 5.8 s to [scan one account](../delivery/trial-decapsulation.md) with AVX2, at 6.7 µs per payment. The eight accounts that a wallet scans under M take 23 s, [at 27 µs](../../code/delivery/trial-decapsulation/timing.out).

A wallet that is awake credits a payment after half a window and 34 blocks on average, or six hours, where a scan waits 10 blocks. Servers have to prove each tie and keep 3 to 6 TB per year at 3 to 10 payments per second, and nothing in the design pays them. Section 8 of [the lookup page](../delivery/private-batch-lookup.md) gives their costs.

## 6. Lean, and open questions

[The Lean development](../../lean/wallets/flat-lookup-payments/README.md) proves Theorem F1(a) on the ledger's byte format (`FL.final`), for its own model of the device, given also that each transparent input is used once. It proves F1(b) as `FL.by_tags`. For F2 it models a session as steps that come in any order, given an ideal lookup, true headers, hash paths and filter, and a cache that is written honestly and atomically. Below the backlog, the cache holds exactly the notes of the closure, and every marked spend of them (`FL.sync_exact`), which is the second sentence of F2(a). If no read is aborted, a restore from the seed ends in such a cache (`FL.restore`). A note that has been asked about at every height since its birth, with nothing found, is unspent (`FL.spends`, whose hypothesis on the ledger comes from `FL.bytes_sync`), which is the core of the third sentence and of F2(b). The cursors, the schedule, padding, warnings and privacy are not modeled, so the rest of F2 is argued on paper. The instances shown to meet the hypotheses use a toy KEM, cipher and signatures.

The main open problem is a proof of F5, which needs Theorem MS to extend to caches, copied wallets and time. The rules also have some limits. The last warning assumes that $t_0$ is at most 10 blocks stale. Copies whose source of randomness is stuck all read at the same time, and a new wallet's first download of headers shows its birthday.

## Appendix A. The remaining rules

**The cache** is one snapshot with a single writer. A MAC under a hidden key covers it, along with the wallet's keys, both parameter sets, the software release and the birthday. It is written at fixed steps and at the end of every session, whether or not anything was found. It holds the header data that Lemma 8 of the lookup page asks for, from the end of the last epoch whose tree was out at the birthday. An own body's nullifiers are kept until the epoch cursor passes the body, and a note until that cursor passes its spend, when it is dropped. Below the epoch cursor the wallet already knows every note of its closure, and a look, a send or a handover must take none from a body there.

**Sessions.** Steps 1 and 2 on one window form one session of the lookup, with separate lattice keys for each step. The passes over one epoch tree, a send, and each turn of step 4 to a window are sessions too. Each first drops what a fork has removed, then reads its tables' roots and clear data, and checks their ties before it asks anything. Its identifier covers those roots, the cache, and all answers and verdicts so far. The wallet records or acknowledges only what comes from requests that were answered in full and used, or from a handover. The parts of a wide body are named by place and number and kept as parsed words, and heads are reread in each new session.

**Headers and aborts.** The scheduled time is a hash of fresh randomness, the host's hedging key, the parameters and the window's last header. Headers are fetched from the first of the padded windows. After the specification's clock test, a chain with less work than the cached one counts as an abort. In a reorganization, each range read, need and debt falls with its table's last header, and the rows of an epoch tree fall with the header that commits to the tree. A note or an own body falls with the window that holds its block, whichever session read it. The window cursor, if it is higher, falls to the start of the first window that lost a block, and nothing learned of lower blocks is dropped. This repeats until a cached header links to the chain. A fork that reaches below the epoch cursor calls for a restore. After an abort the wallet retries under the same last header, on up to three servers, or else returns to step 0. Past a cap on aborts it asks the user. A tip that has merely lapsed is no abort.

**Order of bodies.** The wallet's plans are served first, alternating between the two passes. The incoming hits of each key are ranked at random. Hits go by rank, with ties broken at random, for as long as the two passes can hold them whole; after that, heads go first. A request is named by its place on chain and its entry's number or mark, and equal requests merge. Of a wide incoming body the wallet reads the head and the one or two rows that hold the entry. Of a wide own body it reads only the head if all the groups' hashes are those of a kept plan, which counts as paid if the digest of its transparent part matches too. Otherwise it reads the record, and the rest once the record opens.

**Epoch trees.** Let $k_s$ be a key derived from the viewing key. A *full pass* over the tree of epoch $e$ is made only if the epoch cursor is at the start of $e$, and the window cursor and all backlog lie above its end. The list for $e$ has the notes born below that end, less those that an earlier tree shows spent and those that a marked body spends below it. It is sorted by a pseudorandom function of $k_s$, the salt and the note, and cut into parts of 116. A full pass has a slot for the first row of each note of one part, and for the first four further rows of the whole part, in order. Notes that already have their rows, or that a marked body spends later, keep their slots, which hold dummies and ask for no row. Every other pass over Files asks for at most 16 rows.

**Backlog.** An owed need is split into $2^i$ parts, for $i=1,2,3$ in turn, by the top $i$ bits of a pseudorandom function of $k_s$, the salt and the nonce. A pass asks for all the runs of one part that match in the need's way, on the mark or on a tag, those of plans and those already answered included, or for none if they do not fit. It reserves no slots for plans. Its answer is used if it has at most $g-f_i$ hits, where $f=(17,13,10)$ for $g=56$ and $(34,23,17)$ for $g=120$. If eight parts do not suffice, Tags is downloaded whole. Debts are read two own and two incoming rows to a pass, and each must be settled by a body below its table's last header. A window of 4,000, 38,000 or 384,000 entries is downloaded whole once either sort of debt exceeds 70, 620 or 4,100 rows, with linear interpolation between. At these counts [the private reads cost as much as the download](../../code/wallets/flat-lookup-payments/flood.out).

**Sends** use their own endpoint, and run step 0 without writing the cache. A send also asks for the first input of each earlier plan whose outcome is unread, if the cache still holds that note; otherwise a dummy takes its place. It reads two rows of Bodies in the recent range, to follow such a plan or to fetch a place that a payer has named, and a note found there that lies above the epoch cursor and passes the reader's tests can be an input from the next send on. A recent range that spans two epochs takes two passes over Words, and dummies stand for notes in tables below their birth and, in Words, for notes that an epoch tree has shown spent. In the first 64 blocks of a window, a send also reads the previous window's headers and any epoch tree just published. An input found spent is set aside until its table's last header leaves the chain, or the epoch tree shows it unspent.

**Without a tie** for a range, a sync or a send waits, or downloads all the range's bodies, checks them against the headers, and applies the same tests and padding. A range has 0.9 GB at ten payments per second. A window whose headers show it too large for any table shape becomes an owed need, for marks as well as entries, to be downloaded whole. The window cursor moves on, the epoch cursor waits, and sends skip that window with a warning, asking the user before they replace a plan.

**Handing over and restoring.** A payer can hand over a payment by naming the address and giving the entry's secret, the body, its identifier and its paths. The wallet checks the paths against the block headers, requires a depth of 10 blocks, and tries that key and index alone, in fixed time. It acknowledges at once if the entry passes the reader's tests, and takes the note only if the body also lies above the epoch cursor. A restore keeps any plans that are still readable. It reads the windows in any order, treating unread ones as owed, then the epoch trees, and ends with a look that repeats until all marks are read. A marked body with no known input shows as pending.

## Appendix B. Evidence for Conjecture F5

The game is that of Theorem MS on FL's memo, with hosts of kind 1 running Section 2 against the attacker's servers. A listed entry is a *copy* if it repeats the branch, the nonce and the whole tag or mark of an honest one. The simulator joins those of Theorem MS and of the lookup. It computes the tags and marks whose keys are known and draws the others uniformly. When a key becomes known, it draws $\mathit{ek}$, computes $k$, and programs AES to agree with the tags already shown. We expect the error to be at most

```math
\varepsilon_B+\varepsilon_M+\sum\binom{m}{2}2^{-63}+6n\,\mathsf{PRF}+O(\mu^*)+\mu_G+2Qn_K2^{-256}+Rq\,2^{-64}+\omega\sum_{\text{passes}}\varepsilon_{\text{pass}}.
```

As in Theorem MS, $n$ bounds the entries and so the plans, $n_K$ counts the KEM keys under secret viewing keys, and $\mathsf{PRF}$ and $`\mu^*`$ are the PRF advantages for one key and for many. Its error $\varepsilon_M$ is taken with $q$ keys per account of kind 1, with trials on matching entries only, and with 117 free bits of $j$ in place of 120.

The terms $\varepsilon_B$ and $Rq\,2^{-64}$ and the last sum add up over the honest wallets of kind 1. The table Words stores only 44 bits of each value's hash, and over a year the term for these short hashes alone reaches 1 at 20,000 to 30,000 wallets with 116 notes, even for $\omega=1$ (Appendix A of the lookup page). Section 5 there reads the bound for one wallet, and lets the attacker play the others. Here a payer that the attacker plays holds its payee's address, which puts the payment in the leak. So a wallet's honest payers of kind 1 have to be counted with it.

The argument reruns the ten hops of Theorem MS with these additions, numbered by where they fall.

**Step 0** swaps the lookup for its ideal version, incurring an error $\varepsilon_B$ from the lookup's Theorem 5 and Lemma 8 and from the schedule's randomness. Section 2 and Appendix A contain rules J1 to J6 of the lookup page, so given (B)(i), (C) and the hypotheses of Theorem 6 there, with a cache as in its part (b), Proposition 2 supplies the rest of hypothesis (B). It puts one more collision term in $\varepsilon_B$, for the paths of bodies that are handed over. It is open whether Theorem MS extends to caches, copied wallets and time, which its game leaves out.

**Step 1a** stops if two honest tags under one unknown key, or two marks under one secret $k_0$, share a nonce. A plan's $A$ comes from fresh randomness through six PRF steps, after which a pair collides with probability $2^{-64}$. The first sum runs over these keys, with $m$ the number of tags or marks made while the key is unknown.

**Step 2** replaces $H$ under $k_0$ and $k_1$ by random functions. Another body then passes as marked only by chance or as a copy, and a copy's record fails to open, as in Theorem MS.

**Step 7a.** By now only tags and trials read the $\mathit{ek}$ of an unknown key. So we answer AES under its $k$ from a private table, and draw $\mathit{ek}$ when the key becomes known. This shows only if $`H_{\mathrm{ek}}(\mathit{ek})`$ or AES under $k$ was queried earlier. For $Q$ queries, apart from honest hosts' under unknown keys, that costs $`\mu_G+\mu^*+2Qn_K2^{-256}`$, where $\mu_G$ is $n_K$ times the advantage in telling the output of ML-KEM's key-generation hash from uniform. The tags are then uniform up to $2^{-128}$ per pair, which with step 1a gives $2^{-63}$.

**Step 7b.** An entry that was not honestly tagged under a given unknown key, and is no copy of one that was, is a hit for that key with probability $2^{-64}$. So the leak determines the hits. Here $R$ counts the listed entries in all windows read, twice if they have a mark. Runs that match by chance obey Lemma Q, and are invisible while they fit. The term $`\varepsilon_{\text{pass}}`$ collects the probability $2^{-32}$ that they do not, the filter's PRF term, and the terms for short hashes and epoch trees in Appendices A and B of the lookup page. Those for epoch trees cover nullifiers that the attacker has not seen, and a pass forced through a seen one is in the leak. The factor $\omega$ counts the headers of valid work that the attacker can try at one height.

Passing from this simulation to a bound on telling two histories apart would also need Conjecture MJ of the specification.
