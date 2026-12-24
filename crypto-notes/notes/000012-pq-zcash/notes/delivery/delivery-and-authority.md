# Exact records for light wallets, and the price of not scanning

A shielded wallet can find its payments by *scanning*: it downloads every payment on the chain and tries to decrypt each one. The payee can publish one address, go offline for a year, lose everything but the seed, and still find its money without telling anyone what it was looking for. But a lattice ciphertext here is about 1.5 kB, so at 100 payments per second a scan reads 15 GB per day or more. Can a wallet find payments to a static address with 50 MB per day, and leak no more than a scan does?

Half of the problem is to get a true record from servers that may lie, and hashes are enough for that. Block headers commit to the payments in a way that can be read in pieces, and every spend carries a four-byte mark that its owner can recognize.

The other half is to learn which payments are the wallet's *arrivals*, the ones made to it. We explore four designs, and each gives up something that a scan has. Three let a helper or a committee see who is paid. The fourth gives up the static address, and we estimate that it reads 3 MB per day. The designs that come under 50 MB also trade those marks for cheaper methods, about which we can show less. For wallets that go on scanning, we also give a KEM that tries 512 keys in about 0.04 ms.

All statements concern classical attackers. For two of the designs we prove on paper, from the theorems of the ledger on which we build, that the record is exact and that payments are found. Both results hold on a valid chain whose blocks follow the design's rules from the wallet's starting height on, once the wallet's reads have passed their checks. If the marks use the key hook of B.1, an exact record also needs an assumption on keyed BLAKE3 that holds for a random oracle (F.4).

- With *responder tags*, a service that the payee's address names marks each payment to the payee. A payment mined at or above the payee's starting height is found if the user approved the fingerprint of an address that the payee issued, and the payer's device followed the rules and checked the receipt.
- With *doors*, each payer gets an address of its own, derived from a *listing*, the mined cell that records the payer's request. The results need a true starting height, devices that follow the rules, a fingerprint matched between them and memos of listings that can still be read. They also assume that the ledger's theorems survive a genesis rule that we expect doors to need (rule 5 of F.4).

Of privacy we prove that one read from three servers, at most one of them malicious, hides its target for a host with fresh randomness, and that the KEM shows only which addresses share a key, and we sketch a theorem for the marks. "We expect" introduces a property that we have not proved.

## The setting

We build on [the sealed-cell design](../systems/sealed-cell-design.md), a hash-based shielded pool. A payment there is a *cell*, with two spends, two outputs and one ciphertext. Each cell has a *value proof*, which checks its notes and their sum, while a separate proof checks who may spend them.

A wallet has two parts. Its *device* holds the seed and signs when the user approves. Its *host* is the untrusted computer that reads the chain and makes proofs. The wallet is *stateless*: the host's files are only a cache, which may be lost, rolled back or copied to a *clone*. So no design can rely on the wallet to remember a counter. [Chapter 9](../../09-delivery.md) and [Chapter 10](../../10-wallets.md) give the background.

Our yardstick for privacy is the *ideal scan*, a wallet that reads every entry and may show its server which entries were hits. That allowance is realistic, since a scanning wallet shows a hit when it fetches the payment's memo separately.

## A true record from lying servers

Think of a block as a table, with one *row* for each cell. Let the header commit to this table twice, by rows and by *columns*. We call the result the *board*. A light wallet downloads a few narrow columns in full, picks the rows that interest it, and fetches those by private information retrieval (PIR). It checks every byte against the header. A server can refuse to answer, but it cannot change or omit anything unnoticed.

The first thing that a stateless wallet needs from the columns is its own spends. If it overlooks a payment that a clone has made, it may pay the same debt twice. So each cell carries an 8-byte nonce, and each spend shows a *print*: four bytes of a PRF of that nonce, under a key of the spent note's owner. To a stranger the print is noise. The owner recomputes it for every nonce in the column, and fetches the rows where it matches.

The value proof checks the print, so no spend can leave it out, whoever signed. On a valid chain, the wallet's record is therefore *exact*: it depends only on the wallet's keys and the chain, and it marks every spend in the blocks that it has read ([B.1](#b1-the-board-and-spend-prints)). Lying servers can still stall the wallet.

Keeping prints private takes more care. A wallet that delegates its proofs has to lend out a key, so B.1 gives a key derivation that should limit what the lent key can recognize. Appendix F.3 sketches how prints can stay private even when the wallet is cloned.

The columns grow with the chain, though. At 100 payments per second, the nonces alone take 69 MB per day, which is already over our target. We estimate 81 MB in all for a trimmed variant, which has one print per cell, sorts the rows and reads only the leading bits of each print.

There are two cheaper ways for a wallet to find its spends, with weaker guarantees. *Hidden labels* replace the nonce with one of a small set of values, and take 29 MB. *Lookup tables*, committed in the headers, let the wallet look up the nullifier of each note that it holds, and take 2.4 MB, most of which is headers. For a wallet that receives by doors (below), tables give an exact record too, if the wallet knows a true starting height and its own signers follow the rules. But we have no privacy proof for them, and a restore needs hundreds of round trips for each year of chain.

## Four ways to find arrivals

### A responder tags each payment

An arrival could be marked in the same way, with a four-byte *tag* under a key of the payee. But the payer makes the cell, and a payer who had that key would recognize everyone else's payments to the payee. So the payee lends its detection keys, one for each month, to a *responder*: a stateless service that the address names. The payer asks the responder for each tag.

A wrong tag would now leave a payment on chain that its payee never finds. To rule this out, the address commits to the detection keys, and the responder returns a *receipt*, a hash-based proof that the tag is right. The payer's device checks the receipt before it signs, which takes about 22 million cycles on an emulated Cortex-M4. The responder can refuse to help, but it cannot make a payment go missing ([B.2](#b2-responder-tags-and-channels)).

The responder does see arrivals, for up to 24 months for each address issued. Our design also leaks when a payer's wallet is cloned or its randomness is replayed. Finding a version that stays private in those cases is open.

### Channels for repeat payments

Once two parties have met, they can share a secret and derive tags themselves. We call this a *channel*. The payee knows in advance which tags may appear, so it looks them up privately and needs no column for them. Only first contacts, and renewed ones, go through the responder.

Neither side keeps a counter, so both must work out from the chain which tags are in play. We put the tags on a binary tree, and let the payer use any unused node whose parent is already on chain. The payee looks up the root, and whenever it finds a tag it looks up the two children. In this way it reaches every tag that has been used.

At 100 payments per second, a wallet with responder tags and prints reads 133 MB per day. With channels it can read 22 MB, if a fifth of all payments are first contacts. Channels are only part of that saving: the second wallet also finds its own spends in lookup tables, and does not hide how many rows it fetches.

### Posted doors

To do without the responder, give each payer an address of its own, which is a channel from the start. We call such an address a *door*. A stateless wallet would forget which doors it had handed out, so it lets the chain remember. The payer sends a request, the payee gets a cell mined that lists it, and the door is derived from that listing. A restored wallet finds its listings and derives all its doors again.

The danger is a fork. Suppose that Bob lists Alice's request and sends her the door, and then a reorganization drops the listing. If Alice pays now, her money goes to an address that a restored Bob will never derive.

So the door names a header root that covers its listing. In the sealed-cell design, Alice's signature is already valid only on chains that hold a certain earlier header. Her device checks, in 66 hashes, that the door's root describes a prefix of that header's chain. On any chain where the door is unlisted, her payment is then invalid ([B.3](#b3-posted-doors)).

Doors need no helper, and their reads hardly grow with the chain: we estimate 3.0 MB per day at 100 payments per second, and 3.4 MB at 50,000. The price is that the payee must be reachable and funded when a new payer appears, and that a channel can have only so many payments pending. A payment to a door has no ciphertext on chain, so no scan can rescue one that is missed. Appendix F.5 proves that none is missed if the two devices follow the rules, the user has matched the door's fingerprint between them, the payee knows a true starting height, and the memos of listings can be read. We have no privacy proof for doors or for channels.

### A committee

A responder sees arrivals because it holds the keys. A committee of 100 members can hold them in shares. Each address carries a secret of the payee, encrypted to the committee, and the payer attaches a disguised copy of this ciphertext to the cell. The members decrypt it jointly, without learning it, and build a table in which each wallet looks up its arrivals. The payer sends one message, and the payee stays offline.

The hard step is to check each ciphertext by re-encrypting it, as the Fujisaki–Okamoto transform requires. The ciphertext lives modulo 3,329, while the cipher that makes its randomness works on bits, and secret values would have to cross between the two. Our idea is to move the public values instead. Anyone can rescale a ciphertext to a modulus that is a power of two. If the key is shared in a ring of that characteristic, each member can apply its share of the key locally. The decrypted bits stay shared, now in the field of AES. A random linear test, rescaled in the same way, then checks the re-encryption without opening anything ([B.4](#b4-the-committee)).

Arrivals cost the wallet about 1 MB per day. But any 34 members together see them, for years and unnoticed, and so does whoever chooses the members. A single member can stop every run, because we have no way to tell who cheated. We prove the error bounds of the linear test, and have no proof for the scheme as a whole.

## The designs side by side

![Daily download of a light wallet against the network's payment rate. Scans, responder tags and channels grow linearly, while posted doors stay below 50 MB.](figures/delivery-and-authority-1.svg)

The figure and the table give [our estimates](../../code/delivery/delivery-and-authority/costs.py) for one account that syncs three times per day. They count arrivals, the wallet's own spends and 2.1 MB of headers. Our four designs read privately from three servers, of which at most one may be malicious. That is a further trust, and nobody is paid to run these servers.

| Design | Who sees arrivals | What it takes to send | Address | Own spends found by | MB per day, at 1 payment per second | At 100 per second |
|-|-|-|-|-|-|-|
| Scan, with the many-key KEM below | Nobody | One message | 1.6 kB | The scan | 150 | 15,000 |
| Responder tags | The responder | Four round trips with the responder, up to 97 kB | 2.1–3.2 kB, for 16–24 months | Prints | 4.1 | 133 |
| Channels, 20% first contacts | The responder, for the payments that it tags | As above at first contact, then 0.9 kB cells | As above | Lookup tables | 2.7 | 22 |
| Posted doors, 20% first contacts | No helper | At first contact, two messages of 1.6–1.7 kB, a fee and a wait of 12–19 blocks | One for each payer | Lookup tables | 2.5 | 3.0 |
| Committee | Any 34 members | One message, 3.9 kB longer | 3.6 kB, for 1–2 years | Hidden labels | 4.4 | 30 |

None of the three designs that remain below 50 MB relies on the column of nonces and prints. When spends are found by prints, the record marks every spend, regardless of who signed it. Lookup tables instead mark the spends of the notes the record has already reached. A restore therefore needs a correct starting height, and the wallet's signers have to follow rules that leave a trail. We prove that this record is exact for doors and expect it for channels, and for both it is open whether servers can make a wallet pay twice. When hidden labels are paired with a committee, we lack an argument for exactness.

For reference, the figure shows the sealed-cell design's scan on its longest ciphertexts, and the ideal scan at an assumed 0.3 kB per payment. It also shows the *baseline wallet*, which is Tachyon's delivery flow as we cost it on this ledger. That wallet relies on its files. At 100 payments per second it reads 2.0 MB per day from three servers, or 7 MB from a single server by lattice-based PIR, which is the dashed gray line. [The comparison of daily reads](../systems/daily-reads.md) sizes it on another model.

The dashed blue line is the responder design with 48 fetches per day, which hides when the wallet sends if its host is always on. The far right of the figure is a model only, since the sealed-cell design holds 218 payments per second at the starting depth of its note tree.

A server that cannot see what a wallet fetches can still see how much it fetches. Hiding the number of arrivals with dummy fetches, or *padding*, raises channels from 22 MB to 26 MB, and doors from 3 MB to 5 MB. The responder and committee designs always pad, but an attacker can overflow the padding. Someone who holds an address and works with one server can tie the address to the wallet's network endpoint, at the price of 33 small gifts in our responder design. In our committee design it takes 42 junk cells, which are free.

Only doors make the whole wallet sublinear. The servers' work for each wallet still grows with the rate: at 100 payments per second, the private reads of one wallet with doors cover 37 GB of tables per day at each of two servers. Appendix D gives the model behind the estimates, the servers' work, and the costs of restores and of reading from a single server.

## Why a short list of lookups leaks

Suppose that each payment is filed in a lookup table under some *name*. Consider a wallet that hands out addresses without posting anything, goes offline, and later looks up a list of $q$ names. Having no counter, it draws each address independently. Every payment to any of its addresses must land on one of those names. Now take anyone who can compute the name on which a payment would land. They can simulate a payment to each of two addresses, and compare. If both addresses belong to this wallet, the names agree with probability about $1/q$ or more. A short list therefore makes addresses easy to link, and a long one is expensive to read.

Helpers can keep this power from the public, but together they have it themselves. Likewise, if those who build the lookup tables compute the names, then a quorum of them and one address holder can watch arrivals without paying a fee. Appendix C proves these bounds. They indicate that a wallet of this kind can match the ideal scan exactly only by trusting someone. Doors escape them by posting each address, and oblivious message retrieval also lies outside their model. So does the responder design, whose wallet tests a whole column.

Whether a cheap design can come *close* to the ideal scan is open. On a different ledger, stateless wallets can find payments with [two zero-value actions](../wallets/forgetful-wallet-payments.md) or with [the fee note as a channel](../wallets/fee-note-channel.md).

## Many keys for a wallet that scans

A scanning wallet has a linking problem of its own. Two addresses that hold the same ML-KEM key plainly belong together, and each further key adds a decryption to every trial. With the eight keys of the sealed-cell design, two addresses link one time in eight.

Our *many-key KEM* gives a wallet up to 4,096 Module-LWE keys, on one matrix shared by the whole network. The idea is that recognizing the right key is much easier than decrypting. On a scale from 0 to 15, the right key turns a ciphertext into 256 numbers that are each close to 0 or 8. A wrong key gives numbers spread over the whole scale. A quarter of those numbers are plenty to tell the two apart, and every fourth one can be computed in a smaller ring. So the wallet ranks all its keys there, and decrypts and re-encrypts only once ([B.5](#b5-the-many-key-kem)).

| KEM | Ciphertext (bytes) | Address (bytes) | Two addresses link |
|-|-|-|-|
| [Wrapped ML-KEM-1024](../wallets/scan-stateless-wallet.md) with eight keys (MK) | 1,616 | 1,667 | 1 time in 8 |
| Many-key, with 512 keys | 1,424 | 1,635 | 1 time in 512 |
| [Diversified KEM](lwe-diversified-addresses.md), on its Gaussian set L34 | 1,488 | 1,507 | No, under Module-LWE |

A trial with 512 keys [takes 31–45 µs](../../code/delivery/delivery-and-authority/many-key-kem/bench.out), against [6.7 µs](trial-decapsulation.md) for eight ML-KEM keys on the same processor. With random oracles, a random network seed and honestly made keys, we prove that a payer cannot make the ranking miss, except with probability $2^{-190}$ for each try and key at 512 keys, plus birthday terms in $2^{-256}$. The diversified KEM is the only one of the three whose addresses do not link, but it uses lattice parameters of our own. The many-key KEM keeps the ring, rank and noise of ML-KEM-1024, and has the shortest ciphertext.

## Appendix A. Terms, target and assumptions

### The base

The *base* is [the sealed-cell design](../systems/sealed-cell-design.md). Its value proof $P$ has room for 167 *hash calls*, each one BLAKE3 compression in the circuit. A host may delegate $P$ to a *prover*, by lending it some keys. A *viewer* is anyone who holds an account's viewing key.

An *approval* is the user's consent on the device. The resulting signature covers the hash of an earlier block, the *pinned block*, and is valid only on chains that hold it. A *branch* is one version of the consensus rules. An *era* is 8,192 blocks, about a week. A wallet's *birthday* is the height from which a restore starts.

| Symbol | Meaning |
|-|-|
| $h$ | A cell's signed anchor height: the height of the block against whose note tree it spends |
| $nf$, $cm$ | A spend's nullifier, and an output's note commitment |
| $ad$ | An output's label, unique on a chain |
| $pol$ | The commitment to an account's spending policy |
| $rk$ | A cell's fresh commitment to the policies of its two inputs |
| $d$, $pk$ | An address's diversifier, which tells it from the account's other addresses, and the key to which its notes are paid |
| $H$, $F$, $\mathrm{Com}$ | A hash, a PRF whose key comes first, and the base's hiding commitment, two openings of which give a hash collision |
| $`\mathrm{KH}_k`$, $`\mathrm{XOF}_k`$ | BLAKE3 under the key $k$, with fixed and extendable output |

Other letters are local to their section.

### Private reads

We price two ways to read privately. *Three-server reads* need only hashes for the retrieval itself, and assume that at most one of the three servers is malicious. They use the distributed point functions of [Boyle, Gilboa and Ishai](https://eprint.iacr.org/2018/707), as F.1 specifies. *Lattice PIR* needs a single server, and we price the two-level read in Appendix A.4 of [the page on pruned epochs](../sets/pruned-epoch-nonspend.md), which builds on [Sabhnani and Wu](https://eprint.iacr.org/2026/1816) and on [Akhavan Mahdavi, Patel, Seo and Yeo](https://eprint.iacr.org/2025/1352).

A read *aborts* when it ends in a visible failure and changes nothing. A *finder* is any layer that tells a wallet where its arrivals are.

### The target

Our two working loads for [scale](../../goals.md#r32) are 100 and 50,000 payments per second. At the lower one, we aim for:

- 50 MB and one minute of a phone's work per day, growing sublinearly with the rate;
- a restore that covers a year of chain in minutes;
- a static address under 1.2 kB;
- no payment missed without a visible failure;
- for each coalition of parties, a leak no greater than that of the ideal scan, or one whose price to the attacker we can state.

One leak is no greater than another if it can be simulated from it. The ideal scan's allowance comes from scan level S of the base (D.8 there), which names a transaction to its server when it fetches a memo. The target takes [wallet state to be a cache](../../goals.md#r39), without counters, and the seed to be the device's whole storage.

### Assumptions

Supply integrity, spend authority and the privacy of cells rest first on the assumptions of the base. The privacy of payee and amount rests on whichever KEM it uses. Corruption is static.

We model hashes as random oracles. They are BLAKE2b, BLAKE3 and cSHAKE, used as in A.1 of the base, with outputs cut to the widths given below. The key hook of B.1 needs keyed BLAKE3 to resist collisions even across different keys (F.4), which holds when [keyed calls act as a random oracle](../systems/hash-modes.md). The committee uses AES-256, which we model as an ideal cipher.

The privacy of payments, of requests, of private reads and of what passes through the committee rests on lattices. We use ML-KEM-1024 and ML-DSA-87 as they stand, for example on the links to the three servers. The many-key KEM and the committee's encryption assume Module-LWE at the sizes of ML-KEM-1024, on one shared matrix. Lattice PIR brings its own assumptions.

## Appendix B. Constructions

### B.1 The board and spend prints

#### The board

A *row* holds the fields of a cell, with its transaction id, its index among the transaction's $c$ cells, and the public words of its leaves. For block $t$, the digest $rb(t)$ hashes the branch, $t$, the block's counts, its node of the note tree, the digests of the columns, the Merkle root of the rows and, on a branch with lookup tables, the roots of the tables described below. Header $t$ holds $rr(t)$, a fixed-depth Merkle root over $rb(0),\ldots,rb(t)$, under which a reader accepts paths only at the positions up to $t$. One header therefore commits to every row so far. To extend the tree, a validator keeps a frontier of 33 digests. The branch and the counts fix the depth of the tree of rows and the length of every field. A column's digest is chained over its bit positions, from the last to the first, so that a reader can check the leading bits alone. A branch may also sort each block's rows, which makes the sorted column cheaper to send.

#### Prints

A cell's full nonce is $w=(n,\mathrm{branch},h)$. Its 8 bytes $n$ come from a hash, given in B.2, so it is costly to aim them at a chosen value. Input $j$, for $j=0,1$, shows the print $to_j$, which is bytes $4j$ to $4j+3$ of

```math
\mathrm{XOF}_{k_j}(pol_j,w).
```

Here $pol_j$ commits to the input's policy, and $k_j$ is the print key of the owner under which its nullifier opens. The inputs take different bytes so that two inputs of one account do not show the same print. The value proof $P$ proves both prints, on dummy inputs too.

#### Syncing

To sync a range of blocks, the wallet reads each $rb$ and the columns of nonces, heights $h$, tags and prints in the clear. For prints, the leading bits are enough. A row is a *match* if the bits read agree with a print or tag that the wallet computes under one of its keys. The wallet fetches the matches privately. A match is *true* if the fetched row spends, creates or pays one of the wallet's notes.

Some matches are accidents. Let $f$ be a number that the false matches exceed with probability at most $2^{-40}$, when the nonces are distinct. The wallet fetches in *steps* of fixed size: $f+32$ rows in step 0, and $32\cdot 2^{i-1}$ more in each later step $i$. It stops at the first step $i$ at which it has fetched every match and the true matches number at most $32\cdot 2^i$. A single byte that fails its check aborts the range, which then changes nothing.

Let $K$ stand for the wallet's keys and its birthday. The *record* up to height $p$ is the list of rows from the birthday to $p$ in which a print or tag agrees with the wallet's in all four bytes, together with what the base's trials compute from these rows. The cache holds the record and its *ends*. An end $(p,s)$ says that the heights up to $p$ were read under the header $s$, at height $p$ or above. A range is read under one header $s$, starts just above an end $(p',s')$ where $s'$ is $s$ or an ancestor of it, or else at the birthday, and closes with one write that adds the end $(p,s)$. Each end carries a 32-byte tag over $p$, $s$ and the record up to $p$, under a key derived from $K$. Before the wallet does anything, it rewinds the cache to the last end whose tag verifies and whose header is on the chain.

#### What the record guarantees

The adversary controls all servers, the network, payers, provers, miners, responders and other hosts, as well as any signers that ignore the rules. It may feed the wallet any headers that carry proof of work, and it may restore, clone and roll back caches. It does not have the key that authenticates the cache.

**Lemma (rows).** Barring a hash collision, only one string passes, under a given header, as each row, each column, and each number of leading bits of a column. On a valid chain it is the true one.

*Proof.* The header fixes $rr$, and the height fixes a path of fixed length from $rr$ to $rb(t)$. Two different openings of $rb(t)$ that pass hash to the same root along this path, which gives a collision. The opening fixes the branch and the counts, and so the shape of the path on to the row or column, where the same argument applies. On a valid chain the true string passes. ∎

The base also uses $P$ in *off-chain proofs*, with which a user shows someone that they made a payment or own an address. These must show no print, so the statement of $P$ has a bit that drops the equations for the prints. Validators set it to 0.

**Proposition (exact record).** Suppose that we are given the witness of each accepted value proof, that no hash collision occurs, that no tag of the cache is forged and, if some branch has the key hook below, that Assumption (tied key) of F.4 holds. Let every block from the birthday on be on a branch that proves prints. Take an end $(p,s)$ in the cache of an honest host, such that the chain of $s$ is valid. Then the record at this end is a function of $K$, $p$ and the blocks up to $p$. It holds every row from the birthday to $p$ in which a nullifier opens under one of the wallet's accounts, whoever signed.

*Proof.* Write $\mathrm{Rec}(K,p)$ for the record that the definition gives on the true rows of the chain of $s$. We show that the cache holds it, by induction on the order in which honest hosts wrote their ends. As no tag is forged, some honest host with the same $K$ wrote $(p,s)$, at the close of a range that did not abort.

That range started at the birthday, or above an end $(p',s')$ that was written earlier. The chain of $s'$ is a prefix of the chain of $s$, so it is valid, and by induction the host held $\mathrm{Rec}(K,p')$. By Lemma (rows), the counts, the columns and the rows that it accepted in the range are the true ones. A row that agrees in all four bytes agrees in the leading bits, however many were read, so it is a match, and the host stops only when it has fetched every match. Whether a fetched row enters the record depends on that row, its branch and $K$ alone. So the host added just the rows that the definition asks for. The trials are deterministic, and the base runs them in any order.

Now take a row in which $nf_j$ opens under an account of the wallet. The validator computed the statement of $P$ from the row's fields, with the off-chain bit at 0, so the witness satisfies the equation for $to_j$ at the row's own $w$. (In a cell with one print, both inputs open under one owner, and the equation is that print's.) The witness contains one for the base's $P$, so by Lemma N of the base (B.2 there) it has the account's $nk'$ and $pol$. On a branch without the hook the print key is $nk'$. On one with it, the key is $nk'$ or, if the account has one, $kv$, by Lemma (forms) of F.4. The wallet computes the print under each of these, so the row is in $\mathrm{Rec}(K,p)$. ∎

Forging a tag costs the PRF advantage and $2^{-256}$ for each try. Witnesses come from the base's extraction results (B.4 and B.5 there). The proposition covers dummy inputs, so it covers shieldings, and the wallet's change lies in a cell that shows one of its prints whenever that cell has an input of the home account. The variant of F.3 makes this a rule.

The base guards against paying twice: a logged payment and its retry cannot both be mined (Claim WP in F.2 there). We expect this to hold against any servers if the record reaches the tip of the chain, though they can stop the wallet from spending by aborting its reads. For the base's slow accounts, whose approvals last a day or a week, this needs forks to be shorter than 128 blocks. The rules also let a wallet spend on a record up to 24 blocks old, and that case is open.

#### What a server learns

With three-server reads, a step shows one malicious server only the wallet's endpoint, the time, the range and the size class. F.1 proves this for a host with fresh randomness, and F.3 treats hosts that have instead a key that the adversary lacks. The servers deal the rows into buckets by a shuffle, and the host must salt it. With a shuffle known in advance, an adversary that has the wallet import chosen keys, or that steers a restore, can test one row per read.

For lattice PIR such a bound is open. A sole server that lies gains one chosen bit for each abort, and with one invalid block it can test who owns a cell.

The padding of the first step hides up to 32 true matches. So 33 small gifts overflow it, and tie an address to an endpoint. Responders, provers and viewers can do the same without gifts. A miner who grinds equal nonces can also raise the probability of an overflow above $2^{-40}$, though a 33rd gift is cheaper. We expect that sizing $f$ for the equal nonces in the range restores the bound (rule 4 of F.3).

Timing shows a server when the wallet sends, unless an always-on host fetches on a fixed schedule and no range aborts. With 48 fetches per day, responder tags read 149 MB at 100 payments per second, against 133 MB with three. Prints also show viewers more than the base does. They see spends of notes that are hidden from them, and *shieldings*, which move coins in from the transparent pool.

We expect the privacy theorem of the base (its Appendix C) to carry over, given hiding receipts, fresh randomness, and no clones or rollbacks. It would say nothing about long ranges read under keys that have been lent. With clones or replayed randomness, our design does leak: two live copies of one transaction, both approved, show which cells pay a payee. The two propositions on the record and on delivery do not depend on this.

#### Other ways to find the wallet's own spends

**A nonce from the cell itself.** Taking the nonce from $H(h,nf,cm,rk)$ gives prints that need no responder. F.3 works out this variant for wallets that are cloned, rolled back or given replayed randomness. It adds six rules, of which one falls on consensus and none costs a byte on chain. They include the host's salt, and a separate read for each finder. We sketch there that the wallet's bytes stay private up to a stated leak, for scans and for three-server reads of valid blocks with one honest server in each pair. We have no such argument for lattice PIR.

That statement leaves aside what a finder learns, and every finder that it covers sees arrivals. We have no general privacy proof for prints beside a finder, and privacy fails if the finder names its positions late.

Some leaks remain. A prover, or the viewer of another of the wallet's accounts, can fill the first step with matches for [about 41 fees](../../code/delivery/delivery-and-authority/costs.out) at one payment per second, or 106 at 100. With one server, it then learns whether the wallet has rows in that range, and rollbacks let it aim the test. Replays repeat queries. Two of a wallet's cells at one height link if their nonces agree, which has probability $2^{-64}$.

**Hidden labels.** The print can be computed on one of $V=2^{16}$ hidden labels for each height. The wallet then reads 2.8 bytes per cell, or 29 MB per day in all at 100 payments per second. This assumes sorted rows, and so does the committee's total, which includes it. Spam costs more here than elsewhere, since a miner can give all its cells one print. The read then grows to the size of a scan, unless consensus caps the equal prints in a block (Appendix D). A cap has its own price: for $2^{32}$ hashes and a few fees per block, anyone can fill it with the print of a pending transaction, and so delay it. We expect two transactions built in ignorance of each other to link on chain with probability about $1/V$. We have proved neither exactness nor privacy for labels beside a finder.

**Lookup tables.** The *names* of a cell are its two nullifiers and its channel tag. A branch fixes a family of aligned *spans* of blocks, and each span has a table of the names shown in it. For a span that ends at block $t$, the salt is the hash of block $t$, and $rb(t+1)$ holds the table's root. An entry consists of some bytes of $H(\mathrm{salt},\mathrm{name})$ and the position of the row. The leading bits of the hash sort the entries into buckets, which are padded to the length of the fullest, and the root is a Merkle root over the buckets. Since the salt comes after the names, crowding a bucket costs a block's proof of work for each try.

To look a name up in a range, the wallet covers the range with spans that end below its header, so that their roots lie under it. The range therefore ends below the header too. It fetches the name's bucket from each table privately, fetches the rows of the entries that agree, and keeps those that lie in the range and show the name in full. Validators compute each table from its span, and the branch and the counts in $rb(t+1)$, which include the length of a bucket, fix the shape of its tree. So the proof of Lemma (rows) covers buckets as it does rows, and a lookup under a header of a valid chain either aborts or returns exactly the rows of the range that show the name.

A wallet does not know all its names in advance. It walks from each note to its spend, from there to the change, and on to the next spend. F.5 gives this walk for an account that receives by doors, and shows that its record is exact, provided that the birthday is true and that the wallet's own signers follow the rules. A late birthday does more harm than with prints, since it breaks the walk and so hides later cells too. A restore takes hundreds of round trips for each year. We have no privacy proof for tables.

The walk starts from trees of tags (B.2), which are a finite budget of names: 511 for each tree and era.

#### The key hook

The obvious print key is $nk'$, the part of the account's nullifier key $nk$ that enters each nullifier. But a wallet lends that key to every prover it uses, who could then recognize all its spends. The *key hook* puts a second key above it. From the root $vr$ of the viewing keys, derive

```math
kv=F(vr;pol),\qquad nk'=\mathrm{KH}_{kv}(pol\Vert 7),
```

and hash $nk'$ into $nk$ beside its other inputs. Provers are lent $(pol,nk',nk)$, and never $kv$.

Once a branch proves prints, $P$ takes a key $k$ and a hidden bit for each of them. According to the bit, it checks either that $`\mathrm{KH}_k(pol\Vert 7)=nk'`$ or that $k=nk'$. A host that makes its own proof prints under $kv$, and a prover prints under $nk'$. So we expect a lent key to recognize only the cells that were built for provers. Wallets that never delegate, or always do, gain nothing.

Lemma (forms) in F.4 proves three things, given each accepted proof's witness. The hook preserves integrity on the first branch, every note stays spendable once prints are proved, and any signer must print under $kv$ or $nk'$. The last needs the assumption that nobody can find a key other than $kv$ whose keyed hash on $pol\Vert 7$ is $nk'$. What viewers and light wallets see of spends rests on this, and so does paying once. We have no privacy proof for the hook, and the host sets the hidden bit unseen.

In every later proof, a print adds one hash call and the hook a second. If both inputs of a cell belong to one owner, as in F.3, one print is enough for the cell, and the three calls that open the second owner are not needed. A channel tag (F.5) uses seven calls, or eight next to a print, because the statement then needs another block. [Our count](../../code/delivery/delivery-and-authority/hash_calls.py) of these totals for $P$ is in the table below. $P$ is limited to 167 calls.

| Depth of a block's note tree | 15 | 17 | 19 |
|-|-|-|-|
| The base | 158 | 162 | 166 |
| One print | 157 | 161 | 165 |
| Two prints | 162 | 166 | 170 |
| One print and a channel tag | 165 | 169 | 173 |
| A channel tag, one owner | 162 | 166 | 170 |
| A channel tag, two owners | 165 | 169 | 173 |

All of these fit at depth 15. At depth 17, a tag fits only in a cell with one owner and no print.

#### What must be fixed at genesis

We expect that a later branch can bring in most of this page's additions, with no byte or hash call reserved for them, provided that four rules hold from genesis. A fifth, on pinned blocks and transaction weight, shortens the wait between sends on a channel, and we expect doors and the committee to need it. F.4 gives their texts. None of this covers the many-key KEM.

Adding things later has a price. Most additions need new addresses, the branch fixes how each account receives, and keys lent since genesis see more than they did. Blocks from before the addition must still be scanned, however early the board began and even if the hook was there. At one payment per second, that is 55–84 GB for each year. If the hook itself comes later, it needs a new key format, and it protects only accounts that move their funds to that format.

### B.2 Responder tags and channels

#### The address

A wallet has four trees of detection keys, each of depth 9, and each responder is assigned one of them. A node's key gives the keys of its two children, and $kb(j,y)$ is the leaf for month $y$ in tree $j$. Let $R$ be the root of a Merkle tree of depth 11 whose leaf $(j,y)$ is $H(kb(j,y))$, and let $us$ be a secret that the payee derives from its detection key and the diversifier $d$. The address holds:

- the commitment $hc=\mathrm{Com}(pk)$;
- the commitment $cK=\mathrm{Com}(H(R,hc,us))$;
- the hash of the responder's name;
- a token, encrypted under a symmetric key that the responder rotates.

The token is what lets the responder be stateless. The payee has it made when it issues the address, over an anonymous link that is encrypted to the responder's certified key. It holds three adjacent nodes that each give eight months of keys, the at most 11 digests that lead from them to $R$, and one seed that gives $us$ and the mask of $cK$. That [comes to 514 bytes](../../code/delivery/delivery-and-authority/hash_calls.py). The address's *fingerprint*, the digest by which users identify it, covers everything but the token. At 32 bytes for each hash or commitment, these fields add 610 bytes to a base address of 1,507–2,563 bytes.

#### The request

The payer's host fetches a fresh certificate for the responder, over a fresh anonymous link. The two then make the nonce together, each committing before it sees the other's contribution. The month $y$ is a function of $h$, and $kb$ is the key for that month.

1. The host sends a commitment $ca$ to $(ad,cm,\rho)$: the output's label, its note commitment and the note's unique value $\rho$.
2. The responder derives 16 bytes $`\nu=\mathrm{XOF}_{kb}(a)`$, for $a=H(ca,h,\mathrm{branch})$, and commits to them.
3. The host opens $ca$, and proves that $cm$ pays at least a minimum value to the key $pk$ in $hc$. The responder checks with the token that $cK$ opens to $H(R,hc,us)$.

The responder then reveals $\nu$. With $g=H(ad,cm,\nu,h)$, the nonce $n$ is the first 8 bytes of $g$, which validators compute. The tag $\tau$ is the first 4 bytes of $`\mathrm{XOF}_{kb}(w)`$, for the full nonce $w$ of B.1. There is also a check value, cut to 12 bytes:

```math
km=\mathrm{XOF}_{kb}(g)\oplus\mathrm{XOF}_{us}(g).
```

The triple $(\nu,\tau,km)$ is signed with the cell. It adds 32 bytes, and the two prints make that 40. A cell with no payee fills these bytes at random.

The payee tests each tag under the four keys $kb(j,y)$ of the row's month. On a fetched row it runs the base's trial for arrivals, which gives $d$ and so $us$. It *accepts* the cell exactly if the trial passes and, under one of the four keys, it can recompute both $\tau$ and $km$. The key $kb$ serves every address on its tree, so it is $us$ that ties the check to one address.

#### The receipt

The receipt is a zero-knowledge proof in the base's proof system, of [26 hash calls](../../code/delivery/delivery-and-authority/hash_calls.py). Its public inputs are $cK$, $hc$, $y$, $a$, $g$, $\nu$, $\tau$, $km$, the branch and $h$. It shows that there are $kb$, $j$, $R$ and $us$ such that $H(kb)$ is leaf $(j,y)$ under $R$, that $cK$ opens to $H(R,hc,us)$, and that these keys give $\nu$, $\tau$ and $km$. The device takes $cK$ and $hc$ from the address, and $ca$ from the host. It recomputes every other public input from the fields that it signs.

**Proposition (delivery with a receipt).** Suppose that the user approved the fingerprint of an address that the payee issued, that the payer's device followed the base's rules and checked the receipt against that address, and that a valid chain holds a transaction with the sighash that it signed. Then the payee accepts the cell. If the block lies at or above the payee's birthday, on a branch with these rules, the payee has the cell in its record once it has read the block, under a header of that chain, in a range that does not abort. This holds given the receipt's witness, and barring a hash collision and a failure of the KEM.

*Proof.* The fingerprint fixes $pk$, $hc$, $cK$ and the KEM's fields, so these are the payee's own. The receipt's witness opens $cK$. The commitment binds, so the witness has the payee's $R$ and the $us$ of this address. Its path leads from $H(kb)$ to $R$ at the position $(j,y)$, so $kb=kb(j,y)$, a key under which the payee tests this row.

The sighash fixes $h$, the branch, $nf$, $rk$, $cm$, $\nu$, $\tau$, $km$ and the envelope, and with them $ad$, $g$, $n$ and $y$. So the mined row has the values on which the device checked the receipt, and $\tau$ and $km$ are what the payee computes. The device also recomputed the ciphertext, $cm$ and the masked value, for an address that is payable on the branch (rule A3 in A.8 of the base). So the trial returns $d$ unless the KEM fails, and the note opens. By Lemma (rows) the payee reads the true column, in which the row is a match, and a range closes only when every match has been fetched. ∎

In a shape fitted to its 26 calls, [the receipt](../../code/delivery/delivery-and-authority/receipt/) has 36,848 bytes. On an emulated Cortex-M4 with no wait states, checking it takes 21.5 million cycles and 21.9 kB of RAM, and reads 37.0 kB.

#### What the responder learns

A key serves every address on its tree, so a responder recognizes the tags of all those addresses, including any that name another responder. An actively malicious one can reach all four trees, and it may keep the keys that it has seen. A responder is also cheap to flood, and each address shows which one it uses. No bound that we have shows that so large a leak is necessary.

We expect privacy otherwise, given fresh randomness and no clones. The certificate must really be fresh, since a cached one lets the responder join payer to payee.

#### Without the responder

If the responder is gone, the payee can still scan. Or the payer can hand it a *claim* off chain, which holds the cell's row, its Merkle paths and its opening data. At the user's request, the wallet tests that one cell, and refuses it unless it pays at least the minimum value to the named address. The wallet then *sweeps* the note, moving it to an output of its own, and acknowledges the payment once that output is in the record.

With lookup tables, nothing in the record leads to the claimed note, so its sweep must be an *own move* (F.5), which the tables do lead to.

#### Channels

A derandomized KEM gives payer and payee a shared key at first contact. With $kt$ the channel's tag key, a repeat payment shows

```math
T=\mathrm{Com}\big(H(from,to);\ \mathrm{XOF}_{kt}(era,i)\big).
```

Here $from$ and $to$ are keys of the payer and the payee. The index $i$ is a node of a binary tree of 511 nodes, and its parent's tag must lie at or below the pinned block. Consensus lets each tag appear only once. The value proof checks $T$, so showing a tag takes the payer's approval and a payment of the minimum value. F.5 proves, for the channels of doors and under the premises listed in B.3, that a payment to the door is credited if both devices follow the rules and the user has matched its fingerprint between them.

The body of such a payment takes 871 bytes. Waiting for the parent puts 11–18 blocks between sends under the fifth genesis rule (F.4), and 43–50 without it. At 100 payments per second, the daily read is 22–59 MB as first contacts range from 20% to 60%, or 26–63 MB with padding.

Channels are read through lookup tables, so they need a true birthday, and whether servers can make a wallet pay twice is open. We expect the walk of F.5 to give an exact record here too, with first contacts found by their column, provided that the signers of payer and payee follow the rules, including the one on the parent's tag. Payees can link payers, and first contacts stand out as long cells. Two clones that pay on an idle channel are certain to choose the same tag.

### B.3 Posted doors

#### Listing a request

A payer's request holds one of its address keys, $fr$, and an ephemeral KEM key $epk$. The payee answers by approving a cell of its own, a *license*. The license shows a channel tag (B.2) on a tree keyed from the payee's incoming viewing key, which is how a restored wallet finds it.

A license can list up to eight requests in its memo, each as an entry $(fr,H(epk))$ of 64 bytes, masked by a pad. It can also name a small *hot account*, which signs on a host, and cap what that account may grant. The hot account's cells, called *posts*, then list the requests.

Let $g$ be a listing of either kind, with label $ad_g$. Its door $i$ has the seed

```math
F(dk;\ ad_g,i,\mathrm{entry}_i),
```

where $dk$ is the payee's key for deriving addresses. The seed gives $d$, and so $pk$, and a channel secret $cs$. A host releases $pk$ and $cs$ only encrypted to a key whose hash is in the entry. The door is a string of 135 bytes. Since it is already a channel, even the first payment needs no ciphertext on chain.

#### Binding a door to the chain

The door's fingerprint covers the door, a height $t_0$, the root $rr(t_0)$ and the key to which the door is encrypted. The payee's device shows the fingerprint only after checking that the listing, and the rows that lead a reader to it, lie under $rr(t_0)$.

The payer's device runs the *prefix test*. It checks that $t_0$ is at most the height $t$ of the pinned block, takes leaf $t_0$ and its 33 siblings, and hashes up the tree twice. As they stand, they must give the root in the pinned block's header. With every right-hand sibling replaced by an empty subtree, they must give $rr(t_0)$.

For example, take a tree of four blocks and $t_0=2$. The siblings of $rb(2)$ are $rb(3)$ on its right, and the hash of $rb(0)$ and $rb(1)$ on its left. Emptying $rb(3)$ leaves exactly the tree as it stood after block 2.

**Lemma (prefix).** If the prefix test passes, then barring a hash collision, whatever verifies under $rr(t_0)$ is true of every valid chain that holds the pinned block, and lies at or below block $t_0$.

*Proof.* On a valid chain the root $rr(t)$ in the pinned block's header is the root over $rb(0),\ldots,rb(t)$, with empty leaves above $t$. The first pass shows that the leaf and its siblings are those of this tree. The right-hand siblings cover exactly the leaves after $t_0$, so the second pass gives the root of the same tree with those leaves emptied. A path that verifies under $rr(t_0)$ therefore ends at a leaf of that tree, at a position $t'\le t_0\le t$, where the leaf is $rb(t')$ of the chain. Now argue as in Lemma (rows). ∎

#### What doors guarantee

F.5 gives the rules in full, and proves the first three of these statements from the base's theorems. They assume that the chain is valid and is read under its own headers, that accepted proofs have witnesses, that collisions and forgeries are hard, that $F$ is a PRF, that the birthday is true, that memos are kept, that all parties have the branch's own parameters, and that an unused tag can be proved absent as a nullifier can. Under rule 5 of F.4 they also assume the base's theorems for the new class and weights, which we only expect.

**No silent miss.** A payment to a door is credited, once the payee's reads end without an abort, if the user has matched the fingerprint directly between the two devices, the payee's account is honest and both devices follow the rules. This holds against both hosts, the hot account's signer, the servers and forks.

**Own spends.** A wallet with doors reads no prints. It looks up the nullifier of each note in its record, and reads the whole transaction that spent it. A shielding spends no such note, so it carries an *own move*, a tag on the tree of the account's licenses. Payments back to a payer use a second tree under the door's channel secret.

**Funds.** The base's guarantees survive licenses, posts and sweeps, except that tags are a new way for transactions to conflict, and whoever holds an open door can block a payment on it. Whoever holds the hot account's key can take its balance, and the account must be swept before its parameters are retired.

**One key for each door.** An honest host, however it is cloned or rolled back, releases a door that was listed for a payer's request only under a key with the hash in its entry, and the chain fixes the entry. So barring a collision, all copies of the door are encrypted to one key. Other doors have seeds at other inputs of the PRF $F$, and show nothing about this one.

**Paying once.** An *open door* is one that serves a payer whose key is not known in advance. Two clones of a payer can pay two open doors for one debt. F.5 says when we expect a payer to pay only once, and as with channels, the question is open for a wallet that reads lookup tables.

#### The price

A new payer waits 12–19 blocks, if the listing is mined in the next block. A payee can remove the wait by listing a stock of doors in advance and issuing them from RAM. We expect that to survive lost files, cloned disks and rollbacks, but a copy of the RAM or replayed randomness issues the same door twice.

Because fingerprints are compared between devices, there is no remote or unattended authentication. The guarantee that a payment will be found rests on the two devices' checks, and not on a circuit. Payees can link payers. A new wallet has no funds for a license, so it starts on an open door that needs no listing and has four trees. All who hold that door can link it, and two of them who pay at the same time clash with probability 1/4 or more. Padding hides neither the listing nor the read that follows a request, so a requester and the node at which the listing enters the network can together identify the payee's endpoint.

We estimate that doors read 2.5, 3.0 and 3.4 MB per day at 1, 100 and 50,000 payments per second, or 3.6, 5.0 and 6.4 MB with padding. On a fixed schedule they read 8.5 MB at 100 per second, or 33 MB with padding. With lattice PIR they read 19 MB at 100 per second and 581 MB at 50,000, where the baseline wallet reads 24 MB.

Two clones that make a license or an own move before either is mined can pick the same node, and are certain to do so if the tree is still empty in that era. Only one of the two transactions is then valid. The 511 nodes of a tree are a budget that can run out before the era ends.

### B.4 The committee

#### The parcel

The encryption is Module-LWE of rank 4 over $`\mathbb{Z}_{3329}[X]/(X^{256}+1)`$, the ring and rank of ML-KEM-1024. Ciphertexts are uncompressed, and their randomness comes from AES-256.

The payee has a *locator key* $kl$. Its address holds the token $\tau=\mathrm{Enc}(T;kl)$, an encryption of that key under the committee's yearly key $T$, with randomness derived from $kl$ and a digest of the address.

The payer and payee share a seed $\sigma$, from which the payer derives the cell's *parcel*. It has three parts:

1. the token under an LWE pad, $\tau+Br'+e'$, where $B$ is a public matrix and $r'$ and $e'$ are short vectors derived from $\sigma$;
2. the address digest, masked;
3. the seed, encrypted under the committee's daily key as $`\mathrm{Enc}(t_{\mathrm{day}};\sigma)`$, with randomness derived from $\sigma$.

The cell's signature covers the hash of the parcel, which the payer's device and the payee both recompute. The parcel itself can be pruned.

#### What the members compute

Working on shares, the members decrypt $\sigma$ and test its ciphertext. They strip the pad, decrypt $kl$ and test the token. Then they derive the payee's key for this era, or a fresh key if a test has failed. No test result is ever opened.

Next they number each payee's cells. A fixed merge network sorts the cells by a shared linear hash of the era key, and then by position. The members rank the cells that have the same key, undo the sort, and open one padded row of the table for each cell. For $2^L$ cells, the network has $L(L+1)/4$ comparators per cell. We expect the ranks to follow the order of the chain, with nothing opened along the way.

The shares live in the Galois ring $GR(2^w,8)$, an extension of degree 8 of the integers modulo $2^w$. Reduced modulo 2, it is the field of AES. Sharing is *packed*: with $n$ members, of whom $t$ may be malicious and $l$ silent, one polynomial carries $k=(n-l-2t+1)/2$ cells. A product of two sharings then has degree $n-l-1$, so the other members can still open it. Before any such opening they add a fresh random sharing of that degree, of zeros or of a mask, so that it shows only the values intended.

To move a bit from the field to the ring, the members use a random bit $b$ shared in the ring, whose reduction modulo 2 is a sharing in the field. They open the sum of the two bits as $c$, and take $c+(1-2c)b$. To make $b$, they draw a random $r$ in the ring and open $r^2+r$. The equation $X^2+X=r^2+r$ has two roots, $x$ and $-1-x$, whose difference is a unit, so $b=(r-x)/(-1-2x)$ is a uniform bit.

To decrypt, they apply the shared key to the rescaled ciphertext. The pad is secret, so for the token they also hold shares of $sk^{\top}B$ and of $sk$, for the yearly secret key $sk$, each scaled by $2^w/q$ and rounded once a year. The products with $r'$ and $e'$ then give the pad's part of the decryption.

#### The window test

Re-encryption is a linear statement, $`M\,val=y`$ modulo the prime $q=3329$. The matrix $M$ and the ciphertext $y$ are public. The short integer vector $val$ holds the randomness and the message, and the members have it only in shares modulo $2^w$.

Once $val$ is fixed, they draw a uniform challenge vector $\chi$ and consider

```math
2^w\,\chi\cdot(M\,val-y)/q \pmod{2^w}.
```

If the statement is true, the inner product is a multiple of $q$. Scaling turns that into a multiple of $2^w$, which is zero. If the statement is false, the result is spread evenly over the whole range.

The coefficients of this linear form are public fractions, so the members can round them. Let $c_0,c_1,\ldots$ be the entries of $(-\chi\cdot y,\ \chi^{\top}M)$, reduced to $[0,q)$, and put $val_0=1$. Each $c_j$ becomes $\hat c_j=\lfloor(2^wc_j+z_j)/q\rfloor$, for a fresh public $z_j$ that is uniform on the integers in $[0,q)$. The members can now evaluate $S=\sum_j\hat c_j\,val_j$ locally on their shares, and as $val$ is short, the rounding moves the result only a little.

The test passes if $S$ lies in a window around zero that covers a quarter of the range, and the members read this from six bits. They open $S+\rho+2^{w-6}\rho'$, where $\rho$ is made of $w-6$ random bits and $\rho'$ of six. Subtracting $\rho'$ from the top six bits, on shares, leaves the top six bits of $S+\rho$. With a public offset, these tell whether $S+\beta$ modulo $2^w$ lies in $[-2^{w-3},2^{w-3})$, where the *blur* $\beta=\rho-2^{w-7}$ is at most $2^{w-7}$ in size.

**Lemma (window test).** Let $M$, $y$ and $val$ be fixed before $\chi$ and the $z_j$ are drawn, and let each blur be any integer of size at most $2^{w-7}$. Let $N\ge\Vert val\Vert^2+1$, and put $\Delta=2^{w-3}-2^{w-7}$. A true statement fails a test with probability at most $2\exp(-2\Delta^2/N)$. A false statement passes all of $\kappa$ tests with probability at most $a^\kappa$, where

```math
a=\frac14+\frac1q+2^{1-w}\big(0.63\sqrt{N}+2^{w-7}\big).
```

*Proof.* Fix $\chi$, and write $2^wc_j=qk_j+r_j$ with $`0\le r_j<q`$. Then $\hat c_j$ is $k_j+1$ with probability $r_j/q$, and $k_j$ otherwise. So the errors $\varepsilon_j=\hat c_j-2^wc_j/q$ are independent, and each has mean zero and lies in an interval of length 1. By Hoeffding's inequality, $`E=\sum_j\varepsilon_j\,val_j`$ is at least $x$ with probability at most $f(x)=\exp(-2x^2/N)$, for $x\ge0$, and likewise at most $-x$.

The integer $`\sum_jc_j\,val_j`$ is congruent modulo $q$ to $\delta=\chi\cdot(M\,val-y)$, which we take in $[0,q)$. Hence $S\equiv\delta s+E$ modulo $2^w$, where $s=2^w/q$.

If the statement is true, then $\delta=0$. When $`\vert E\vert<\Delta`$ we have $`\vert E+\beta\vert<2^{w-3}`$, and the test passes.

If it is false, then $\delta$ is uniform, because $q$ is prime. Put $R=2^{w-3}+2^{w-7}$. A pass needs an integer $k\equiv\delta\pmod q$ with $\vert ks+E\vert\le R$, an event that does not depend on the blur. For one $k$ it has probability at most $g(ks)$, where $g(x)=1$ for $\vert x\vert\le R$ and $g(x)=f(\vert x\vert-R)$ otherwise. Each integer $k$ belongs to one value of $\delta$, so the event has probability at most $`\frac1q\sum_{k\in\mathbb{Z}}g(ks)`$. As $g$ is even and does not increase on $x\ge0$, the terms with $k\ne0$ sum to at most $\frac1s\int g$, and $`\int g=2R+2\sqrt{\pi N/8}<2R+1.26\sqrt{N}`$. With $qs=2^w$, this gives $a$. The events of different tests depend on independent challenges and roundings. ∎

We take $w=12$ and 45 tests. For the ciphertext of $\sigma$ we take $N=3{,}601$, and for the token, whose vector also holds $r'$ and $e'$, we take $N=6{,}301$. The randomness derived from one seed exceeds these bounds with probability below $2^{-190}$. [We compute](../../code/delivery/delivery-and-authority/window_test.py) that a true statement is then rejected with probability at most $2^{-178}$ for the seed and $2^{-99}$ for the token. A false one passes each test with probability at most 0.291, and all 45 with probability below $2^{-80}$.

These bounds are for one cell. The challenges are drawn after the cell, so each try costs an attacker a cell, but junk cells are free. Over a year of full blocks, which has $2^{32.7}$ cells, the bounds come to $2^{-47}$ for a wrong pass and $2^{-66}$ for a wrong rejection. As no test result is opened, a wrong rejection is a miss that nobody sees.

We expect that the members' ideal computation can be simulated from the log of AES calls, and that parcels, tokens and era keys look uniform. This would assume an ideal cipher and Module-LWE, and hold up to decryption failure and the error of the tests.

#### Costs and limits

Take 100 members, of whom 33 may be malicious and 3 silent, so that a polynomial carries 16 cells. A cell takes 224 AES blocks and about 35,000 random bits. We charge four products for an S-box, one product in the ring for a random bit, and three elements sent by each member for a packed product with its mask. [We estimate](../../code/delivery/delivery-and-authority/committee.py) that each member then sends about 130 kB per cell, or 13 MB per second at 100 payments per second. Of that, 80 kB is for random bits and 38 kB for S-boxes. Checks against malicious members come on top, and so does making the daily and yearly keys, which are defined modulo $q$ but shared modulo $2^w$.

An address outlives the year of its key, so two yearly keys are in use at once. A parcel that named the token's key in the clear would show the year in which the address was issued. With the name under the mask of the digest, the members decrypt and test under both keys locally and choose on shares, for about 300 more products, or 0.7 kB, per cell.

Arrivals cost the wallet 1.3 MB per day at three syncs. Being credited within about half an hour takes 48 syncs, which cost 15 MB. Most of the 30 MB in our comparison goes to finding the wallet's own spends by hidden labels. Addresses are only as unlinkable as the KEM makes them. They take 3.6 kB with the many-key KEM, and 3.4–4.5 kB with a diversified one.

A sync is padded to 41 fetches, which is why 42 free junk cells show at a server. A wallet that reads a longer list over several syncs credits its other arrivals late, so with a few hundred such cells a payer who sees the delay can link two addresses without a server. One compromise of $t+1$ members reveals the positions of years of arrivals, and $t+1$ members can also omit payments. If more than $l$ members fall silent or are cut off from the network for an era, delivery visibly fails for a week of arrivals. Wallets must then scan that week, which takes 104 GB with the many-key KEM at 100 payments per second.

A full design would need a way to assign blame, guaranteed output, a handover between committees, and rules for choosing and paying members. These are open, as is the cost of a run with disputes.

### B.5 The many-key KEM

This is an instance of the base's diversified labeled KEM (A.6 and D.1 there), and we keep its names: $ad$ is the label, $sd$ the wallet's KEM seed, and $sg$ the tag that marks a diversifier $d$ as issued. Each hash below is keyed BLAKE3 under a public key of its own. [The code](../../code/delivery/delivery-and-authority/many-key-kem/) fixes the encodings.

#### Keys

The ring, rank and noise are those of ML-KEM-1024: vectors of four polynomials modulo $X^{256}+1$ and $q=3329$, with short coefficients from the centered binomial distribution on $[-2,2]$. The network shares one seed, from which FIPS 203's sampler gives the matrix $A$ and two uniform *dithers*, a vector $z$ and a polynomial $z'$.

A wallet with $g$ keys, for $g$ a power of two, derives short vectors $s_j$ and $e_j$ from $sd$, for $`j<g`$, and sets $t_j=As_j+e_j$. An address with diversifier $d$ holds the key $ek=t_j$ of index $j=\mathrm{scope}(d)$, a PRF of $d$ under $sd$. The text that defines the KEM (A.6 of the base) has to fix $g$: a wallet that restored $sd$ under another $g$ would compute other scopes, and reject the payments to about half of its addresses or more. The key is encoded as in FIPS 203, so that with the network's seed appended it is an ML-KEM-1024 key. It takes 1,536 of the address's 1,635 bytes, and a payable key must pass the modulus check of FIPS 203. We write $h_j=H(t_j)$.

#### Encryption

The seed $\mu$ has 247 bits, and $C$ is the extended Hamming code of length 256, which corrects one error. The payer derives short $r$, $e_1$ and $e_2$, and 256 values $\beta$ that are uniform in $[0,16)$, from the *coin oracle* $H(\mu,ad,d,sg,h_j)$. Coefficients are rounded by

```math
\mathrm{Rd}_{10}(x)=\Big\lfloor\frac{1024\,x}{q}\Big\rceil \bmod 1024,\qquad \mathrm{Rd}_4(x;\beta)=\Big\lfloor\frac{16x+\beta+1657}{q}\Big\rfloor \bmod 16,
```

for $x\in[0,q)$. The ciphertext is $(u,v,x)$, where

```math
\begin{aligned} u&=\mathrm{Rd}_{10}(A^{\top}r+e_1+z), \qquad \nu=H(ad,u),\\ v&=\mathrm{Rd}_4(t_j^{\top}r+e_2+z';\beta)+8\,C(\mu)+H(h_j,\nu) \pmod{16},\\ x&=d\oplus H(\mu,ad). \end{aligned}
```

The three parts take 1,280, 128 and 16 bytes. We call the last term of $v$ the *pad*. A filler ciphertext, in a cell that pays nobody, has an honestly made $u$ and uniform $v$ and $x$.

The two kinds of offset do different jobs. The public dithers make the rounding errors independent of the keys and the noise, which the bound on misses needs. The private $\beta$ makes $`\mathrm{Rd}_4`$ exactly uniform on a uniform input, since $16x+\beta$ is then uniform below $16q$. Privacy needs that, because an address holder can remove the pad. Under plain rounding, one residue modulo 8 would have 417 preimages and the others 416, and the holder could tell a payment to its key from any other cell with [advantage 0.005](../../code/delivery/delivery-and-authority/many-key-kem/bounds.out).

#### Decryption

Let $`\mathrm{Up}_b(k)=\lfloor qk/2^b\rceil`$, and let $\bar{u}=\mathrm{Up}_{10}(u)-z$. Under key $j$, put $y=s_j^{\top}\bar{u}+z'$ and $k=v-H(h_j,\nu)\bmod 16$. The *distance* at a coefficient is $E=2y-\mathrm{Up}_3(k\bmod 8)$, reduced to $(-q/2,q/2)$. The message drops out of $k\bmod 8$, so the right key leaves only noise. A *score* is a sum of squared distances.

Every fourth coefficient of $s_j^{\top}\bar{u}$ can be computed in the subring generated by $Y=X^4$. Write each polynomial as $a_0+a_1X+a_2X^2+a_3X^3$ over that subring. The part of a product without $X$ is then $a_0b_0+Y(a_1b_3+a_2b_2+a_3b_1)$. The polynomial $Y^{64}+1$ splits into linear factors modulo $q$, so a key costs 1,024 multiplications and one inverse transform of length 64. The wallet keeps a table of the transforms of each $s_j$, with $h_j$, at about 2 kB per key.

1. Score every key on those 64 coefficients, and keep the four with the least scores.
2. Score these four on all 256 coefficients, and let $j$ be the one with the least score.
3. Read a bit as 1 if $y-\mathrm{Up}_4(k)$, reduced to $(-q/2,q/2)$, exceeds 832 in size. Decode to $\mu$, and recover $d$ and $sg$.
4. Accept if encrypting again under $t_j$ gives the ciphertext and $\mathrm{scope}(d)=j$.

All four steps must run on every ciphertext, so that the work depends only on $g$ (DK4 in D.1 of the base). The vector code is written with no branch or address that depends on a key, a seed or the ciphertext, and [taint tracking](../../bench/ct/README.md) finds none in either build, with 64 keys.

#### Why the search does not miss

A malicious payer would like to make a valid ciphertext on which some wrong keys outscore the right one, since the payee would then never find the payment. The payer knows the randomness, so neither IND-CCA security nor key privacy rules this out. And without the pad, all $g$ scores would be functions of one pair $(u,v)$.

With the pad, each wrong key subtracts its own oracle value at $\nu$, a point that the randomness has already fixed. The wrong keys therefore score independently, much as uniform strings would, whatever their $s_j$. The right key's score comes only from noise.

A *point* is an input $(\mu,ad,d,sg,h)$ of the coin oracle. It is *honest* if $\mu$ is canonical and $(d,sg,h)$ belongs to an address of an honest wallet, whether issued or not, and it *misses* if that wallet does not accept its encryption. The counts $q$, $q_1$, $q_D$, $n_W$, $n_C$, $n_1$ and $m$ are those of D.1 of the base. To keep $q$ for the modulus, we write $Q$ for the number of oracle queries and $Q_1=q_1+n_C$. There are $n_K=gn_W$ keys, and $p=2^{-256}$.

**Lemma (no miss).** Let the hashes be random oracles, and let $A$, the dithers and the keys be independent and distributed as above.

- (a) Fix $j$ and $\mu$, and draw $A$, $z$, $z'$, $s_j$, $e_j$, the coins and one pad for each of the $g$ keys independently. Let the other keys be any function of everything but the pads. Then steps 1 to 3 fail to return $j$ and $\mu$ with probability at most $\delta_g$, where $`\delta_{64}=2^{-198}`$, $`\delta_{512}=2^{-190}`$ and $`\delta_{4096}=2^{-182}`$.
- (b) Let $p_u$ be the mean, over $A$ and $z$, of the largest probability of one value of $u$ on fresh coins. Then $p_u\le 2^{-506}$.
- (c) Give the attacker every $(s_j,e_j)$. The probability that an honest point misses, among those that it queries before the last Issue, Chal or trial and those that Chal uses, is at most

```math
e_f=Q_1n_K\delta_g+(Q_1+1)(Q+q_D)(p+p_u)+n_K^2\,p.
```

For comparison, FIPS 203 puts the failure rate of ML-KEM-1024 at $2^{-174.8}$. Without the code, our bound for one wrong bit is $2^{-120}$.

*Proof.* (a) *The noise.* Let $x=t_j^{\top}r+e_2+z'$, and let $\delta_u=\mathrm{Up}_{10}(u)-(A^{\top}r+e_1+z)$, centered. Then $y=x-N$, where $N=e_j^{\top}r+e_2-s_j^{\top}w$ and $w=e_1+\delta_u$. The dithers make the inputs of both roundings uniform, and independent of each other and of $(A,s_j,e_j,r,e_1,e_2)$. So the coefficients of $\delta_u$, and the pairs $(x_i,\beta_i)$, are independent of these and of each other. With $k_0=\mathrm{Rd}_4(x;\beta)$, put $\rho=2x-\mathrm{Up}_3(k_0\bmod 8)$ and $\rho'=x-\mathrm{Up}_4(k_0)$, centered. The right key has $|E_i|\le|\rho_i-2N_i|$. A message bit shifts $\mathrm{Up}_4$ by 1,664 or 1,665 modulo $q$, so bit $i$ is read correctly unless $|\rho'_i-N_i|\ge 832$.

All our bounds are expectations of nonnegative functions. So we may replace the law $P$ of a rounding error by the symmetric measure $\max(P(a),P(-a))$, scaled to mass 1, and pay its mass once for each coefficient. The masses are below 1.0004 for $\delta_u$ and 1.0007 for $\rho$ and $\rho'$. Say that a symmetric variable $X$ has *proxy* $c$ if $\mathbb{E}e^{tX}\le e^{ct^2/2}$ for all $t$. That holds if $\mathbb{E}X^{2k}\le c^k(2k-1)!!$ for all $k$, which is a finite check for bounded $X$. A short coefficient has $\mathbb{E}e^{tX}=\cosh^4(t/2)$ and proxy 1. The check gives $c_u=0.925$ for $\delta_u$ and $c_\rho=14{,}448$ for $\rho$.

*Decoding.* The code fails only if two bits $i\ne i'$ are wrong. Fix them, the signs of the two deviations and $\lambda>0$. By Markov's inequality, the probability is at most $e^{-2\cdot 832\lambda}$ times the moment generating function of the signed sum. The terms in $e_2$ and $\rho'$ factor out. Averaging over $e_j$ and $s_j$ leaves one factor $\cosh^4(\lambda(\pm a\pm a')/2)$ for each of their coefficients, where $a$ and $a'$ are two coefficients at distance $i'-i$ in one polynomial of $r$ or $w$. These pairs form cycles of length $\ell=256/\gcd(i'-i,256)$. With $P$ the law of a coefficient, let $K(a,a')=\sqrt{P(a)P(a')}\cosh^4(\lambda(a+a')/2)$, and let $J$ be the permutation $a\mapsto-a$, which commutes with $K$. The mean over one cycle is the trace of $K^\ell$ or of $K^\ell J$, so it is at most the sum of $|\kappa|^\ell$ over the eigenvalues $\kappa$ of $K$. The union over pairs and signs comes to $2^{-227}$.

*Wrong keys.* Fix everything but the pads of the wrong keys. At each coefficient, such a key has $k\bmod 8$ uniform, independently across coefficients and keys. Let $M(\lambda)$ be the largest, over residues $c$, of the mean of $e^{-\lambda E^2}$ for $E=c-\mathrm{Up}_3(k)$ and $k$ uniform below 8. Let $S$ be the right key's score on a set of $n$ coefficients. A wrong key scores at most $S$ there with probability at most $e^{\lambda S}M(\lambda)^n$. Step 1 loses $j$ only if four wrong keys do so at $n=64$, and step 2 only if one does at $n=256$. For any event $G$ on $(r,w)$ and any $\theta>0$, these have probability at most $\Pr[\bar{G}]$ plus

```math
\binom{g-1}{4}M(\theta/4)^{256}\,\mathbb{E}[e^{\theta S};G]\qquad\text{and}\qquad(g-1)\,M(\theta)^{256}\,\mathbb{E}[e^{\theta S};G].
```

*The right key.* Fix $(r,w)$. The $n$ scored coefficients of $N$ are a linear function of $(e_j,s_j,e_2)$, with Gram matrix $\Gamma$. Split $r$ and $w$ into polynomials $f$ of degree below $n$ in $X^{256/n}$, of which each has $1024/n$. The map is a sum of multiplications, modulo $Y^n+1$ for $Y=X^{256/n}$, by the $\pm f$ or $\pm Yf$, so $\Gamma$ has the eigenvalues $`\lambda_\zeta=1+\sum_f|f(\zeta)|^2`$ at the complex roots $\zeta$ of $Y^n+1$. Conjugate roots give equal eigenvalues, and the sum over $n/2$ pairs is $\frac n2(1+\Vert r\Vert^2+\Vert w\Vert^2)$.

For a standard Gaussian vector $\gamma$, we have $e^{\theta\Vert a\Vert^2}=\mathbb{E}e^{\sqrt{2\theta}\langle\gamma,a\rangle}$. Apply this to $a=\rho-2N$, and use the proxies. It gives

```math
\mathbb{E}[e^{\theta S}\mid r,w]\le\mathbb{E}\,e^{\theta\gamma^{\top}(c_\rho I+4\Gamma)\gamma}=\prod_{\text{pairs}}\big(1-2\theta c_\rho-8\theta\lambda_\zeta\big)^{-1}.
```

Let $G$ be the event that every $\lambda_\zeta$ is at most $L$, and let $`2\theta c_\rho+8\theta L<1`$. The function $-\ln(1-2\theta c_\rho-8\theta\lambda)$ is convex, so on $[0,L]$ it lies below its chord, of slope $\sigma$. On $G$ the product is therefore at most $(1-2\theta c_\rho)^{-n/2}\exp(\sigma\frac n2(1+\Vert r\Vert^2+\Vert w\Vert^2))$, whose mean factors over the coefficients.

For $\Pr[\bar{G}]$, fix $\zeta$ and treat $f(\zeta)$ as a vector in the plane. The unit vectors $\zeta^i$, for $`i<n`$, have $\sum_i\langle\gamma,\zeta^i\rangle^2=\frac n2\Vert\gamma\Vert^2$, because the $\zeta^{2i}$ sum to zero. The same identity gives $\mathbb{E}e^{\phi|f(\zeta)|^2}\le(1-n\phi c)^{-1}$, with $c=1$ for $r$ and $c=1+c_u$ for $w$. Markov's inequality and a union over the $n/2$ pairs bound $\Pr[\bar{G}]$. [A script](../../code/delivery/delivery-and-authority/many-key-kem/bounds.py) chooses $L$, $\theta$, $\phi$ and $\lambda$, and evaluates the three terms. At $g=512$ they are below $2^{-227}$, $2^{-190.1}$ and $2^{-236}$.

(b) The largest probability is at most the square root of the probability that two independent coins give one $u$. So $p_u^2\le p_2$, the mean of that probability over $A$ and $z$. The ring is a product of 128 fields of $q^2$ elements. All of $r-r'$ vanishes in a given set of $k$ fields with probability at most $(3/8)^{8k}$, since in each polynomial the lowest $2k$ coefficients of $r$ are then fixed by the rest. If it vanishes in exactly those, $A^{\top}(r-r')$ is uniform on $q^{1024-8k}$ vectors. A value of $`\mathrm{Rd}_{10}`$ has at most four preimages, which are adjacent, so equal $u$ leaves it at most $7^{1024}$ values. Hence $p_2\le\sum_k\binom{128}{k}(3/8)^{8k}\min(1,7^{1024}q^{8k-1024})$, which is below $2^{-1012}$.

(c) Two keys are equal with probability at most $(3/8)^{1024}$, so all digests $h_j$ differ except with probability $n_K^2p$. Let a trial that decodes to a point which neither the attacker nor Chal has queried reject at once. This changes an answer only if fresh coins give the ciphertext's $u$, which costs $q_Dp_u$. Now take an honest point when it is first queried. Its coins are fresh. A trial need hash only its own pair $(ad,u)$, since it can compare $u$ first when it encrypts again. So the new pair has been hashed before with probability at most $Q+q_D$ times the largest probability of $u$. Otherwise $\nu$ is fresh, and it has entered a pad before with probability at most $(Q+q_D)p$. Short of these events the $g$ pads are fresh too, and we may draw them independently. Step 4 passes whenever steps 1 to 3 succeed. The events that (a) bounds, a lost ranking or two deviations $|\rho'_i-N_i|\ge 832$, do not depend on $\mu$. So given $A$, the dithers and all keys, the point misses with probability at most some $\pi_\kappa$ that depends only on its key $\kappa$, and whose mean is at most $\delta_g$. The attacker chooses the key, so each point costs at most the mean of $\sum_\kappa\pi_\kappa$. ∎

At $g=512$, with $2^{64}$ wallets, the first term reaches 1 at $2^{117}$ queries, and with $2^{40}$ wallets the second term gives out first, at $2^{128}$. In a run of 100,000 payments to a wallet with 512 keys, the right key scored [at most 3.1 million](../../code/delivery/delivery-and-authority/many-key-kem/test.out) in step 1, and the best wrong key at least 24.9 million.

#### Privacy and linking

We use the game DK2′ of the base (D.1 there). Addresses with the same key form a class. Let $`\mathrm{MLWE}_k`$ be the advantage against Module-LWE of rank 4 with $k$ ring samples, at the noise above, and let $\mathrm{prf}$ cover the values derived from the detection key. For $k=4$ and $k=5$ [the block size](../../code/delivery/delivery-and-authority/many-key-kem/bounds.out) is 877, as for ML-KEM-1024. We take fillers with true randomness. Expanding $n_F$ of them from 32-byte seeds adds $Qn_Fp$.

**Proposition (privacy).** Let the hashes be random oracles, including the one that gives $A$, and let the network's seed be fixed before any query. Against classical queries, the many-key KEM meets DK2′ with

```math
e_{\mathrm{DK}}\le\mathrm{prf}+e_f+Q_1n_Wp+(q_D+Q_1^2)\,p_u+n_K\,\mathrm{MLWE}_4+(2n_Kn_1+n_C)\,\mathrm{MLWE}_5+(Q+n_C)\,m\,2^{-247}.
```

*Proof.* We follow Lemma 3 in D.2 of the base. A *name* is a pair $(d,sg)$, and a point is *read* once the attacker or Chal has queried it.

*Keys.* At cost $\mathrm{prf}$, make the short vectors, scopes and tags independent. At cost $n_Cm2^{-247}$, let Chal take its seeds from $m$ distinct values drawn beforehand for each label. Let Guess be the event that the attacker reads a point at a name of a wallet that has not issued it, or that Issue returns a name of a second wallet.

*No secret key.* In game J0, Dec accepts a challenge pair exactly at the wallet that was paid. On any other call it searches the points that the attacker itself has queried, with this label, a name that the wallet was the first to issue and the digest of that name's key. It returns the first that encrypts to the ciphertext, or rejects. A point that only Chal has queried encrypts to its own challenge pair, so the search can leave it out. J0 uses no unissued tag, so Guess has probability at most $Q_1n_Wp$ there. The real test accepts only an encryption of an honest point of the wallet. Outside Guess, it differs from J0 only in three cases, which we bound in J0. A read honest point misses, which costs $e_f$. Or the real test accepts at a point that is not read. That point is fixed by the keys, the ciphertext and the other oracles, its coins are independent of the history, and they must give the ciphertext's $u$, which costs $q_Dp_u$. Or two read points give one $u$, which costs $Q_1^2p_u$, as the later one has fresh coins.

*Uniform keys.* J0 uses only the $t_j$. Replace them by uniform vectors, one at a time. The reduction programs $A$ with its challenge matrix and makes the other keys itself, so this costs $`n_K\,\mathrm{MLWE}_4`$.

*Challenges.* Let Hit be the event that the attacker queries the coin oracle, the mask on $d$ or the oracle for note keys at a drawn pair $(\mu,ad)$. In J1, Chal draws its coins, the mask and the note key privately. Each of these inputs serves one challenge, and the search reads only the attacker's points, so nothing changes until Hit. In J2, each challenge's pair $(A^{\top}r+e_1,t^{\top}r+e_2)$ is uniform. We use one hybrid for each key and each index of a payment to it, in which the reduction takes $A$ and $t$ from its challenge. That costs $`n_Kn_1\,\mathrm{MLWE}_5`$, for any event that the reduction can test. In J2, $`\mathrm{Rd}_4`$ is uniform and independent of $u$, so $v$ is uniform and independent of $u$, $\mu$ and the pad, and $x$ and the note key are uniform. No drawn seed is used, so Hit has probability at most $Qm2^{-247}$. We pay for the step from J1 to J2 twice, once for the output and once for Hit.

Last, replace each challenge's uniform vector under $`\mathrm{Rd}_{10}`$ by a fresh $A^{\top}r+e_1$, at cost $`n_C\,\mathrm{MLWE}_4`$, which is at most $`n_C\,\mathrm{MLWE}_5`$. The challenges are now fillers, an address is made from $d$, a uniform tag and the uniform key of its class, and the game is Ideal. ∎

So an address holder, who can compute the pad, learns only whether two addresses have the same key. Binding (DK3 in the base) holds in the same model. The note commitment fixes $(\mu,ad,d)$. Two keys share a digest $h$ with probability at most $Q^2p$. Since $u$ depends on the key only through the coins, two points with different $(sg,h)$ give one ciphertext with probability at most $Q^2p_u$, for keys of any origin.

Having many keys on one matrix costs the factors $n_K$ and $n_Kn_1$, the second of which wrapped ML-KEM also pays. The block size makes no allowance for them. Model an advantage as the reduction's work divided by the core-SVP cost, $2^{256}$, as in C.9 of the base. At $g=512$ the factor $2n_Kn_1$ then [leaves](../../code/delivery/delivery-and-authority/many-key-kem/bounds.out) 166 classical bits of that work with $2^{40}$ wallets and as many payments to one key, and 118 with $2^{64}$, where wrapped ML-KEM keeps 120 (D.3 there). These figures count the primal attack alone, and the dual hybrid that C.9 prices takes about 14 bits off each.

The lemma and the proposition give means over $A$ and the dithers. If a party picks the network's seed among $Q_0$ that it has tried, the terms in $\mathrm{MLWE}$, $\delta_g$ and $p_u$ are multiplied by $Q_0$: the reductions guess which seed to program, and $\delta_g$ and $p_u$ are summed over the seeds. Also, ML-KEM gives each key a matrix of its own, while here one very costly lattice reduction of $A$ would serve against every wallet. [Alkim, Ducas, Pöppelmann and Schwabe](https://eprint.iacr.org/2015/1092) call this concern "all for the price of one".

Equal keys do link addresses, and addresses are free to ask for. Someone who collects $J$ addresses from each of two identities of one wallet finds a common key with probability about $1-e^{-J^2/g}$. At $g=512$ and $J=23$, that is 64%. So $g$ is a budget for the wallet's lifetime, and a service that issues addresses automatically will use it up. Having 64 times the keys of the base buys 8 times the addresses before two meet.

#### Costs

We [implemented the KEM](../../code/delivery/delivery-and-authority/many-key-kem/) in portable C, and with AVX2 and AVX-512. These are [the times](../../code/delivery/delivery-and-authority/many-key-kem/bench.out) in µs for a whole trial, on one core of a Xeon 8375C. In a batch, four cells share each read of the table.

| Keys $g$ | 64 | 512 | 4,096 |
|-|-|-|-|
| One trial, AVX2 | 13 | 45 | 452 |
| Batched, AVX2 | 12 | 38 | 356 |
| One trial, AVX-512 | 13 | 42 | 409 |
| Batched, AVX-512 | 12 | 31 | 248 |
| Building the table, in ms | 0.2 | 1.8 | 16 |

Enc takes 6 µs, and Fill under 2 µs. On the same processor, [our scanner for ML-KEM-1024](trial-decapsulation.md), which also re-encrypts once, takes 6.7 µs per record under eight keys, in batches with AVX2. So 64 times as many keys take five to six times as long. Both figures are for the KEM alone, while a cell scan in D.3 of the base also looks for own outputs and payments sent. A scan with the many-key KEM [reads 1,688 bytes per cell](../../code/delivery/delivery-and-authority/sizes.py).

## Appendix C. Lower bounds

### Wallets that list names

Every send to an address has a *name*, which is computed efficiently, perhaps with the aid of helpers such as a responder or a committee. A *state* $\omega$ consists of the wallets' keys, the chain and all that the helpers hold. An idle wallet looks up a list $L(\omega)$ of at most $q$ names. It misses a payment with probability at most $\eta$, so a send to a random address of the wallet lands on the list with probability at least $u=1-\eta$, on average over the state.

The payee is offline, and anyone can obtain its addresses. Given the state, it draws them independently from one distribution, and issues them without posting anything. The helpers are *stateless* if sends leave the state unchanged and, given the state and the addresses, get their names independently. Such helpers may hold keys, but they consult no record of earlier sends, not even the chain. All the sends of one game are made in one state.

Two games measure privacy, and in each the advantage is the difference between the probabilities of one output in the two cases.

- In the first, the attacker holds an address $A$ of the wallet and an address $B$ of another wallet. It purchases $M$ sends, sees the name of one more send, and tells whether that went to $A$ or to $B$. The best advantage $`e_{20}(M)`$ measures whether [reusing an address is harmless](../../goals.md#z20).
- In the second, it holds two addresses, and tells whether they belong to [one wallet](../../goals.md#z4) or to two. The best advantage is $e_4$.

Let $\gamma$ bound the probability that sends to addresses of two different wallets get the same name. It is negligible when names are long, and a scheme in which it is large makes wallets fetch each other's payments.

**Proposition (lists of names).**

(a) *Names can be bought.* Let names be visible, and the helpers stateless. For $u(M+1)\le q$,

```math
e_{20}(M)\ge u\big(1-(1-u/q)^M\big)-M\gamma,
```

and for every $M$, $`e_{20}(M)\ge u-q/(M+1)-M\gamma`$.

(b) *Helpers without a lasting secret can be simulated.* Let names be visible and the helpers stateless. Suppose that a holder of two addresses can draw a state of the helpers for itself, in which sends to these addresses get names with the same joint distribution as in a real state. Then

```math
\big(e_4+(q/u+2)\gamma\big)\big(e_{20}(1)+\gamma\big)\ge\frac{u^3}{32\,q},
```

for an attacker who simulates at most $`\sqrt{q/2u}+1`$ sends to each address.

(c) *Helpers with a lasting secret can link.* Whoever holds the helpers' part of the state links two addresses with advantage at least $u^2/q-\gamma$. The helpers need not be stateless.

(d) *Table builders can watch.* Suppose that those who build the lookup tables compute the names. Then a quorum of them and a holder of $A$ tell a send to $A$ from a send to another wallet with advantage at least $u-q/(M+1)-M\gamma$, by simulating $M$ sends and paying for none. Again the helpers need not be stateless.

(e) *An address that works without its post can clash.* Let the helpers be stateless, and let the wallet post something when it issues an address. Take two clones that each issue an address, with independent randomness, and withhold both posts. Each address goes to a payer of its own, and the two payers act alike and independently, given the state. Let $\pi$ be the probability that a send to such an address is then made, and $\eta\le\pi$ the probability that it is made and a copy restored from the seed misses it. The two sends get the same name with probability at least $(\pi-\eta)^2/q$.

With a list of 1,000 names and no misses, part (a) says that 100 purchases expose nearly a tenth of later payments. For part (b), let the wallet divide its list into groups of $k$ names, and give each address one group. One purchased send then recognizes a payment with probability $1/k$, and two addresses share a group with probability $k/q$. The wallet can choose $k$, but not the product.

*Proof.* For a state and an address $A$ of the wallet, let $p_i$ be the probability that a send to $A$ gets name $i\in L$, and put $m=\sum_ip_i$. Then $\mathbb{E}[m]\ge u$. We write $p'_i$ for a second address $A'$ of the wallet, and $c=\sum_ip_ip'_i$.

*A collision bound.* Let $G$ be a set of pairs of a state and an address, and let $1_G$ and $1'_G$ say whether $A$ and $A'$ fall in it. Given the state, the two addresses are independent and identically distributed. So by the Cauchy–Schwarz inequality over the names, and then Jensen's inequality over the state,

```math
\mathbb{E}[c\,1_G1'_G]=\mathbb{E}_\omega\sum_{i\in L}\mathbb{E}[p_i1_G\mid\omega]^2\ge\mathbb{E}[m\,1_G]^2/q.
```

(a) The attacker makes its $M$ sends to $A$, and answers $A$ if the last name is among those that it saw. If the send went to $B$, that has probability at most $M\gamma$. If it went to $A$, it has probability at least $\mathbb{E}[m-\sum_i\psi(p_i)]$, where $\psi(p)=p(1-p)^M$. This function rises up to $p_0=1/(M+1)$, is concave there, and then falls. Let $\hat\psi(p)=\psi(\min(p,p_0))$, which is concave, is at least $\psi$, and has slope at most 1. Then $\sum_i\psi(p_i)\le q\hat\psi(m/q)$, with absent names counted as $p_i=0$. The function $m-q\hat\psi(m/q)$ is convex and does not decrease, so its mean is at least $u-q\hat\psi(u/q)$. If $u/q\le p_0$, this is $u-u(1-u/q)^M$. In any case $\hat\psi\le p_0$, which gives the second bound.

(b) Put $s=\sum_ip_i^2$ and $\bar s=\mathbb{E}[s]$. The attack of (a) with $M=1$ gives $`e_{20}(1)\ge\bar s-\gamma`$. Since $s\ge m^2/q$, we have $\bar s\ge u^2/q$.

Let $T=2\bar s/u$, let $G$ be the set where $s\le T$, and let $K=\lceil T^{-1/2}\rceil$. By Markov's inequality an address falls outside $G$ with probability at most $u/2$, so $\mathbb{E}[m\,1_G]\ge u/2$ and $\mathbb{E}[c\,1_G1'_G]\ge u^2/4q$. The attacker draws a state of the helpers, simulates $K$ sends to each address, and answers "one wallet" if a send to the first and a send to the second share a name.

For two wallets, this has probability at most $K^2\gamma$, and $`K^2\le(\sqrt{q/2u}+1)^2\le q/u+2`$. For one wallet, fix the state and two addresses in $G$, and let $X$ count the pairs of sends that share a name in $L$. Then $\mathbb{E}[X]=K^2c$. Sorting two pairs by the sends that they have in common gives

```math
\mathbb{E}[X^2]=K^2c+K^2(K-1)\sum_i\big(p_i^2p'_i+p_ip_i'^2\big)+K^2(K-1)^2c^2.
```

Every $p_i$ and $p'_i$ is at most $\sqrt{T}$, $c\le T$ by Cauchy–Schwarz, and $`(K-1)\sqrt{T}<1`$. So $\mathbb{E}[X^2]\le 4K^2c$, and $\Pr[X>0]\ge\mathbb{E}[X]^2/\mathbb{E}[X^2]\ge K^2c/4\ge c/4T$. Averaging, the attacker answers "one wallet" with probability at least $u^2/(16qT)=u^3/(32q\bar s)$. Multiply the two bounds.

(c) Simulate one send to each address, each from its own copy of the state, and compare the names. Given the state they are independent, so the collision bound applies with $G$ everything.

(d) The quorum sees the name of the real send and knows the helpers' state before it. From copies of that state it simulates $M$ sends to $A$, which are independent and distributed as a real one. The proof of (a) applies.

(e) The chain shows nothing of either address, so a restored copy has one list $L$ of at most $q$ names, which depends on the state alone. Let $p_i$ be the probability that the send is made and gets name $i\in L$. Then $\mathbb{E}[m]\ge\pi-\eta$. Given the state, the two addresses with their sends are independent, so the collision bound applies. ∎

By (e), unless its helpers keep track of sends, a stateless wallet of this kind cannot issue addresses that are both payable without a post and free of clashes. Doors wait for the post.

### Two further limits

We expect one limit to bind every scheme. A read of a given size can report only so many arrivals. Beyond that capacity, the wallet must either read more, which shows to anyone who taps its link, or fall behind, which shows to an address holder.

The other limit concerns the wallet's own spends. Suppose that servers are stateless, and that a spend shows nothing keyed but its nullifier. The wallet must then compare its set of nullifiers with the chain's, which is the problem of set disjointness. From the communication bound for that problem (Lemma 1 of [the lower bounds for stateless copies](../wallets/memoryless-wallet-copies.md)), we expect its reads either to grow with the notes that it holds or to be linear in the chain. A spend could show some other name, but if $P$ alone forces that name, then any prover to whom $P$ is delegated can compute it.

### Ways out

A wallet that scans, or tests a whole column as the responder design does, lists no names, and pays with a linear read. Short of that, a design can escape the bounds on lists by posting each address, as doors do. It can also use oblivious message retrieval, or let payers help to build the tables. Whether there are other ways is open.

Helpers that count sends, as the committee does, are a partial way out. They need never repeat a name, so they escape the three bounds on stateless helpers. But together they can still link addresses and watch arrivals.

## Appendix D. Costs

Our estimates come from [a cost model](../../code/delivery/delivery-and-authority/costs.py), whose [output](../../code/delivery/delivery-and-authority/costs.out) has every design at five rates. ([The folder](../../code/delivery/delivery-and-authority/README.md) lists all the programs for this page.) It counts the bytes that a wallet sends and receives to find its arrivals and its own spends, and leaves out the upload of a payment.

At high rates, what matters most is how much a wallet reads of every cell. At 100 payments per second there are 8.64 million cells per day, so each such byte costs 8.64 MB, and the target of 50 MB allows fewer than six of them.

### Inputs

We assume the loads and the wallet's habits, and take the sizes from the base and from Appendices B and F.

| Input | Value |
|-|-|
| Chain | One cell for each payment and one mint for each block. A block's cells have two anchor heights, or seven under spam |
| Header and board | 1,500 bytes, and 328 to open $rb$: 2.1 MB per day, 0.77 GB per year |
| Wallet | One account with 10 notes and 30 channels or doors. One arrival and one send per day, each send spending the change of the last |
| Syncs | Three per day. A *fixed schedule* is one every 24 blocks, or 48 per day |
| Row | The whole cell, with its ciphertext (L34, or the many-key KEM for the committee), memo and transaction id. It comes with its path to the root of the rows and its path in the block's note tree, 3,184 bytes in all for responder tags at 100 per second |
| Short cells | Payments on channels and doors have no ciphertext, and take 871 bytes. Beside long cells, they have a table of their own |
| Columns | 8 bytes of nonce, 3 bits for $h$, and the leading bits of each tag and print. A tag is tested under four keys and a print under two |
| Sorted rows | Each block's rows are ordered by $h$ and then by nonce, or by print if labels are used. The sorted column is in the Elias–Fano code |
| Lookup tables | As in B.1. A span starts at a multiple of $8^{i+1}$ and has $m\cdot 8^i$ blocks, for $i\le 3$ and $1\le m\le 8$. A range starts at a multiple of 8. An entry has 4 bytes of the hash and a position, and a bucket has at most 16 entries on average |
| Three-server step | Two offers and the fixed fields of the message take 15.8 kB. Each bucket adds a record and the correction words: 64 bytes for the last 512 positions, and 33 for each level above. The message travels once, and the two masked answers come back as their XOR |
| Lattice PIR | [The sizes of the two-level read](../../code/shared/wallet-reads/tables.py), with entries of 192 or 1,638 bytes and a fresh secret for each request. Short records share an entry, and long ones take several. A table past $2^{32}$ short or $2^{27}$ long entries is cut into parts, and a request goes to each part |

The model makes the wallet's choices for it. It picks how many leading bits to read, weighing the column against the $f+32$ rows of step 0. At 100 payments per second, a wallet with responder tags reads 17 bits of each tag and 16 of each print, or 14.5 bytes per cell, and fetches 418 rows in a sync. It picks the spans that cover a range, and may first read the leading bits of the sorted entries of the smaller tables, to look up only the names that pass. It reads a whole table where that is cheaper.

A wallet on lookup tables starts a sync with the nullifiers of its notes, one tag for each channel or door, and two tags on each of its own trees. Each row found costs a fetch and a further round of three names. With padding, every sync makes three further rounds, each of 9 rows from each table of rows and 27 names, and the first contacts of channels are read with the padding of B.1. Doors add one listing to the chain for each first contact. We let the committee's tables have the form of lookup tables, in which a sync looks up 41 names before it fetches 41 rows.

The baseline wallet reads headers but no board. For each sync it has one lookup table of tags and one of nullifiers and commitments, which the headers do not commit to, so it fetches no paths. It looks up a tag for each of its 30 channels and five unpaid addresses, and its notes. An arrival costs one more lookup and a memo of 528 bytes, and one in five also costs an ML-KEM-1024 ciphertext.

### Daily reads and restores

Responder tags and the committee always pad. In the other rows, a figure in parentheses includes padding. A percentage is the share of payments that are first contacts. The rows for own spends leave out arrivals, and the first two of them assume sorted rows, as does the committee. All figures include headers.

| Design | MB per day from three servers, at 1 payment per second | At 10 | At 100 | MB per day by lattice PIR, at 100 | GB to restore a year, at 100 |
|-|-|-|-|-|-|
| Responder tags | 4.1 | 16 | 133 | 174 | 51 |
| Responder tags, sorted rows | 4.1 | 15 | 119 | 160 | |
| Responder tags, fixed schedule | 13 | 26 | 149 | 369 | |
| Channels, 20% | 2.7 (5.4) | 4.6 (8.1) | 22 (26) | 37 (105) | 7.8 |
| Channels, 60% | 3.1 (5.7) | 8.3 (12) | 59 (63) | 76 (151) | 22 |
| Posted doors, 20% | 2.5 (3.6) | 2.7 (4.5) | 3.0 (5.0) | 19 (62) | 0.84 |
| Posted doors, 20%, fixed schedule | 2.7 (20) | 6.0 (25) | 8.5 (33) | 41 (364) | |
| Committee | 4.4 | 7.1 | 30 | 157 | 13 |
| Baseline wallet | 1.9 | 2.0 | 2.0 | 7.2 | 0.64 |
| Own spends, by one print | 3.6 | 11 | 81 | 107 | 30 |
| Own spends, by hidden labels | 3.5 | 6.0 | 29 | 120 | 13 |
| Own spends, by lookup tables | 2.3 (3.8) | 2.4 (4.4) | 2.4 (4.9) | 6.8 (49) | 0.80 |

At 50,000 payments per second, doors read 3.4 MB from three servers, or 6.4 MB with padding. By lattice PIR they read 581 MB, and the baseline wallet 24 MB.

These figures leave out computation. A wallet with responder tags makes six keyed hash calls for each cell, or 52 million per day at 100 payments per second. The servers' work for each wallet is at least linear in the chain in every design, since each step covers whole copies of a table with its paths, and a server XORs about half of each (F.1). At 100 per second, the copies for one wallet at each server come to 110 GB per day with responder tags, and to 37 GB with doors, or 271 GB with padding. At 50,000 per second, doors need 26 TB, or 184 TB with padding.

We price a restore from three servers, for eight accounts, one era at a time and without padding on lookup tables. The baseline wallet instead catches up from its files. With doors, all but 0.07 GB of the download is headers and boards, and lattice PIR would make the total 2.9 GB. A walk through lookup tables takes about 800 round trips for each year, since each send takes two. Every restore relies on an archive, which nobody is paid to keep.

For comparison, the base's scan reads 23,000 MB per day at 100 payments per second, and 8,400 GB to restore a year. That is its level S on its longest ciphertexts, at 2,648 bytes per cell (D.3 there).

### Spam and clones

A wallet that reads columns also pays for spam, since miners can fill blocks for free. Full blocks of 16,376 cells, over an honest load of 100 payments per second, raise responder tags to 286 MB per day and channels at 20% to 131 MB, while doors stay at 3.0 MB. Equal nonces add little. In groups of four, at about $2^{52}$ hashes per block, they bring responder tags to 294 MB.

Hidden labels fare worse, because a miner chooses the labels of its own cells and can give many of them the same print. These cells match together, so $f$ must be sized for the groups (rule 4 of F.3), and the read grows to 17.5 GB per day, as much as a scan. If consensus allows at most four equal prints for each block and anchor height, it grows only to 95 MB.

The rules for clones in F.3 are not in the table. They give each finder a read of its own, which adds 0.7 MB per day at 100 payments per second. That becomes 11 MB on the fixed schedule, and 16 MB by lattice PIR at three syncs. The host's salt has a cost for servers, which can no longer answer reads in large batches.

## Appendix E. Open problems

Problems that belong to one design are given with that design. These are the wider ones.

- **Close to a scan, cheaply.** Can a cheap design leak little more than the ideal scan, or does some lower bound forbid it?
- **Own spends.** Can a wallet find them without reading a column, walking a chain of change, capping its pending sends or linking its cells?
- **A single server.** What can a lying server learn from a wallet that reads by lattice PIR?
- **Quantum attackers.** Which of these arguments carry over?
- **First contacts.** What share of real payments are they? The cost of channels turns on it.

## Appendix F. Exact rules and their proofs

The three-server read in F.1 stands on its own. The rest of this appendix amends [the base](../systems/sealed-cell-design.md), and is best read beside its specification and theorems (its Appendices A to C).

### F.1 The three-server read

A *distributed point function* splits a request for one row into two keys, each of which alone says nothing about the row. Two servers each apply one key to their copy of the table, and the XOR of their answers is the row. In the construction of [Boyle, Gilboa and Ishai](https://eprint.iacr.org/2018/707), a key is a secret *root seed* and a list of *correction words* that both keys share. Each step of a sync uses two of the three servers. After an abort, the host moves on to the next pair.

We need two things more. A step fetches many rows, and should not cost the servers a pass over the table for each, so they deal the rows into buckets and the host takes one row from every bucket. And a server must learn nothing by spoiling part of its answer and watching for an abort, so the host checks every row that it gets, even those that it did not want.

#### Dealing the rows

Let $J$ be the range of heights being read, and call the rows that the host wants its *needs*. Both servers hold four copies of the rows of $J$, with their Merkle paths. Each copy is dealt into $\beta$ *buckets* of its own. To deal a copy, cut it into runs of 1,024 positions, fill up the last run with all-zero rows, and shuffle each run. The top bits of a row's new position name its bucket.

Every row now lies in four buckets. The host matches its needs to distinct buckets, and asks for a dummy row from each bucket that is left. If no matching exists, it makes a second *pass*.

The number of buckets comes from a *size class*. A step takes the least class that holds the size fixed for it in B.1, however few needs it has.

| Needs $t$ | 9 | 41 | 96 | 204 | 421 | 853 | 1,718 | 3,448 |
|-|-|-|-|-|-|-|-|-|
| Buckets $4\beta$ | 32 | 64 | 128 | 256 | 512 | 1,024 | 2,048 | 4,096 |

Larger reads go in batches of the last class, and a read of up to four rows takes a whole copy for each.

The servers can see a second pass, so it must be rare whatever the needs are. If the shuffles were known in advance, an adversary could plant needs that have a matching unless one chosen row is needed too. So the host picks the shuffles, once its needs are fixed. It sends a 32-byte *salt*, and both servers draw exactly uniform shuffles, one for each copy and run, from the XOF keyed by that salt. We write $\mathrm{PRF}$ for the multi-key advantage against keyed BLAKE3 and its XOF as a PRF.

**Lemma (salted dealing).** Fix any set of at most $t$ rows, for a size class $(t,4\beta)$, and then draw the salt uniformly. A second pass is needed with probability at most

```math
\mathrm{PRF}+\sum_{k\le t}\binom{t}{k}\sum_{a_1+\cdots+a_4=k-1}\ \prod_{i=1}^4\binom{\beta}{a_i}\Big(\frac{a_i}{\beta}\Big)^k,
```

and the sum is below $2^{-40}$ for each class.

*Proof.* Failure is an efficient test on the XOF's output, so at the cost $\mathrm{PRF}$ we may take the shuffles to be uniform and independent. By Hall's theorem, failure means that some $k$ rows have all their buckets in a set of $k-1$ buckets. Say that $a_i$ of these belong to copy $i$.

A set of $a_i$ buckets holds the share $a_i/\beta$ of the positions of each run. So $j$ given rows of one run all land in it with probability at most $(a_i/\beta)^j$, and different runs and copies are independent. Now take the union over the rows and the sets. [We compute](../../code/delivery/delivery-and-authority/salted_dealing.py) that the sum is below $2^{-40.7}$ for the smallest class, and below $2^{-42}$ for the others. ∎

#### One step

1. Each of the two servers signs an *offer* with ML-DSA-87. It holds the parameters, the server's role and peer, the hash of its best header, the range $J$, the length of a row and a fresh ML-KEM-1024 key.
2. The host verifies both signatures, and goes on only if both offers name its own best header and its range $J$. It then sends one message, which holds the size class, the salt, one encapsulation for each server, a nonce, and the correction words of a point function for each bucket. A server's root seeds come from its encapsulated key.
3. Each server XORs its answer with a stream, which it derives under its encapsulated key from the hash of both offers and the message. Streams and root seeds are outputs of the XOF.
4. Before it applies any wallet key to the results, the host tests every byte returned for every bucket. It tests each row against the header, at the position that it asked for, or against zero if that position only fills up a run.

**Lemma (one step).** Let one server of the pair be honest: it offers only headers of its valid chain, and answers from the rows under the header of its offer. The other server and the network may be malicious. Let the host's randomness be uniform and independent, drawn after the needs are fixed, and shown only through the message.

Then a step that does not abort returns the true rows. Moreover, the adversary's view, together with whether the step aborts, can be simulated efficiently without the needs. The simulator takes the offers, the rows of $J$, the size class, a uniform salt, and the honest server's answers on other pairs of offer key and ciphertext. Both claims hold up to the sum of:

- the advantage at forging an offer;
- the CCA advantage against the KEM, over all honest offers, and the probability that the KEM fails or that the host's ciphertext reached the honest server before the host made it;
- the bound on a second pass;
- $\mathrm{PRF}$, the probability of a hash collision, and $2^{-256}$;
- for each bucket, the advantage at telling the correction words from simulated ones, when one root seed is uniform and hidden and the other is any value independent of it.

*Proof.* Call the honest server $S_1$ and the other $S_2$. Let $K_i$ be the key that the host encapsulates to the offer in the name of $S_i$, with ciphertext $c_i$. Let $y_i$ be the string that an honest $S_i$ would return on the host's offers and message under $K_i$, stream included. We change the game in six moves, each of which costs one of the terms listed.

1. *The offer.* Halt if the host accepts an offer that $S_1$ did not sign. Otherwise the host's header is on a valid chain, and $S_1$ answers from the true rows.
2. *The test.* Let the step pass only if every bucket gives the true string for the position asked. By Lemma (rows) the true string passes the host's test, and any other string that passes gives a collision. This proves the first claim.
3. *One pass.* The needs are fixed before the salt is drawn, so we may halt if no matching exists, by Lemma (salted dealing).
4. *The key.* Halt if $S_1$ saw $c_1$ under this offer's key before the host made it, or if $c_1$ does not decapsulate to $K_1$. Then replace $K_1$ by a uniform key, at the host and wherever $S_1$ meets $c_1$ under this offer's key. A reduction to CCA security holds the signing key and the other offers' keys, and answers other ciphertexts with its decapsulation oracle.
5. *The XOF.* Replace the XOF under $K_1$ by a random function, and halt if two different triples of offers and message have one hash. The root seeds of $S_1$ are now uniform, and each different request that holds $c_1$ gets a stream of its own. So we may draw each such answer of $S_1$ uniformly, $y_1$ among them, and define the stream from it. Equal requests get equal answers.

   Let $x$ be the XOR of the two strings that reach the host. A point function is correct for any two root seeds, so the host computes the true strings XORed with $\Delta=x\oplus y_1\oplus y_2$, and the step passes exactly if $\Delta=0$. If $S_1$ has not yet returned $y_1$, then $y_1$ is uniform and independent of $x$ and $y_2$, and at least 32 bytes long. In that case let the step abort, at a cost of $2^{-256}$. Otherwise $\Delta$ is a function of the adversary's view, the rows, the salt, the correction words and $K_2$.
6. *The correction words.* The root seed of $S_1$ for a bucket is now read only by the computation of that bucket's correction words, and the root seed of $S_2$ comes from $K_2$, which is independent of it. Replace the correction words by simulated ones, one bucket at a time.

In the last game nothing reads the needs or the matching. The simulator draws $c_1$, $K_2$, $c_2$, the nonce, the correction words and the answers on $c_1$ itself, takes the other answers of $S_1$ as given, and aborts unless $y_1$ was returned and $\Delta=0$. ∎

The last term of the lemma is at most one advantage against the point function's pseudorandom generator for each correction word of the bucket, with uniform strings as the simulated words. Go down the path to the wanted position, one word at a time. The hidden seed at each node is uniform, given the earlier words and the other root seed. Replacing its expansion by a uniform string makes that node's word uniform, and the next hidden seed with it. These are the hybrids in the proof of Theorem 3.3 of Boyle, Gilboa and Ishai, which use nothing about the other root seed but its independence.

Since the host uses only the XOR of the two masked answers, and the message is the same for both servers, one server may relay the message and combine the answers. The lemma already gives the network to the adversary.

### F.2 Names from the base

Besides the symbols of Appendix A, we borrow the following from the base. Every hash or PRF call there carries a domain tag, which we set in sans serif.

| Name | Meaning |
|-|-|
| $Z$ | The zero digest |
| $\mathrm{B2}$; $\mathrm{H2}$, $G$ | Hashes used outside circuits: BLAKE2b; cSHAKE |
| $\mathrm{Ex}$ | Expands a value $x$ into a key $x'$ and a commitment mask $s_x$ |
| $ZA$, $acc$ | An account's description, and its hash |
| $ver$ | An account's key version. With the text that defines it, this is the account's *format* |
| $vs$ | The view secret, from which $nk$ and $vr$ are derived |
| $iv$, $chg$, $ovk$ | The keys below $vr$, for arrivals, own outputs and payments sent |
| $dk$, $dt$ | The keys below $iv$, for making addresses and detecting arrivals |
| $fvk$, $ivk$ | The full and the incoming viewing key |
| $hk$ | The key with which a host hedges its randomness |
| $ow$ | A note's *owner*: a commitment to $nk'$ and $pol$, under the mask $`s_{nk}`$ |
| In, Own, Out | A scan's trials for an arrival, an own output and a payment sent |
| Open | The last step of each trial, which opens a note from its *note key* |

An *action* is half a cell: one spend and one output. A *mint* is a note that a miner creates in the coinbase. The *sighash* is the digest of a transaction that signatures cover.

A host makes a payment in three stages. It *builds* the transaction, deriving its random choices from a seed $r$ that depends on a digest $V$ of the whole plan. It enters the transaction in its *log* of pending approvals, before anything is signed. Then it *releases* it. The device shows the user each *named* output, under a *banner* that identifies the account. An account is *single* or *shared*, and one approval may spend from several single accounts, of which the *home* account takes the change.

### F.3 Prints under clones, rollback and replay

Replayed randomness does harm when one random value serves two different purposes. If two cells of an account got the same nonce, they would show the same print. If two different reads used the same root seeds, a server could compare them. The remedy is to derive each such value by hashing everything that it will be used with. Two copies of a wallet then send either exactly the same bytes, or bytes that look unrelated.

#### The variant with one print

Each cell has one account for its inputs, dummies and own outputs, and $P$ shows that both inputs have the same owner $ow$. The cell carries a single print $to$, which is four bytes of $`\mathrm{XOF}_k(pol,w)`$. We call $w=(n,\mathrm{branch},h)$ the print's *point*. The print goes into the first of the cell's digests, and a row holds $h$. The public statement of $P$ gains $w$, $to$ and the off-chain bit described below.

The key follows the hook of B.1, with the owner in the hooked form of F.4. It is $k=kv$ when the hidden bit is $b=0$, and $k=nk'$ when $b=1$.

A mint shows a print $tm$, which is not proved. It is four bytes of the XOF under $ko=F(chg;\mathsf{own},ow,par)$, where $par$ is the digest of the base's parameter text. Its point is 8 bytes of $\mathrm{B2}(\mathsf{sm};ad,cm)$, together with its height.

A light host whose cache has reached height $a$ syncs a range $J$ above $a$, as in B.1. Its needs are the rows, of cells and mints, whose print matches under a key that it holds, in the leading bits that it reads in the clear. It does not run In on them. Let $g$ count the true matches, which are the needs at which Own opens a note.

These rules hold with or without clones.

- **The hidden bit.** $b=1$ exactly if the user's request names a prover, the account's format has no $kv$, or the proof is off-chain. The digest $V$ covers $b$. Neither $kv$ nor a witness with $b=0$ ever goes to a prover.
- **The off-chain bit.** An off-chain proof sets a proved bit, which validators fix to 0. When it is set, $P$ drops the equation for the print, and $w$ and $to$ are zero.
- **Domains.** Keyed calls under one key differ in length or in their last byte.
- **Reads.** Both offers name the hash of the host's best header. No wallet rule or act of the user starts a read. Reads in the clear run at a pace that the wallet's settings fix, and the results of a range become available after a fixed time, which is sized for step 0.
- **The cache.** Each range makes one durable write. Loading the cache recomputes $rr$ on the headers, and retests each cached row. The host refuses to build, log or release unless the tip is at most 24 blocks above $a$, and $a$ has reached a best header since the load.

#### Six rules for clones

Only the first rule falls on consensus, and none adds a byte on chain. A wallet that scans (at level B or S of the base) needs only the first and third.

**1. The nonce comes from the cell.** Validators compute $n$, and readers recompute it from the row. With $net$ naming the network, it is 8 bytes of

```math
\mathrm{B2}\big(\mathsf{sn};\ net,\ \mathrm{branch},\ h,\ \mathrm{B2}(\mathsf{sn.in};nf_0,nf_1,cm_0,cm_1),\ rk\big).
```

**2. A read's randomness depends on the whole read.** A read is split into *parts*: the *own part*, for the wallet's own spends, and one part for each finder. For each account, let $kh$ be the $\mathrm{H2}$ hash of all its keys that the host holds, and of $hk$ (or $Z$, if the host lacks it). All the randomness of a step comes, under distinct tags, from one seed $\sigma=G(\mathsf{read};\ldots)$, whose arguments are:

- fresh bytes $zr$;
- $kh$ and the birthday, for every account that the part serves;
- $par$, the wallet's settings, and both offers in the order of their roles;
- $J$, the height of the finder's cache, and the part, step and pass;
- the needs, and the messages so far.

The order in which servers are used comes from the same call, with the offers, needs and messages left empty.

**3. Caches are authenticated.** The wallet's own cache and the finder's cache carry 32-byte tags under $F(kh;\mathsf{rec})$, on each end as in B.1, and each tag also covers the birthday.

**4. False matches are counted in groups.** Rows at one point can all match together. So the bound $f$, and the number of print bits read in the clear, are computed on the groups of rows in $J$ that have equal $(n,h)$.

**5. A finder's rows are read apart.** The positions that a finder names are read in its own part, with no stop rule, in the least size class that holds both 32 needs and all the positions. Rows that the host already has are fetched again.

**6. The host salts the shuffle.** The salt of F.1 is $F(\sigma;\mathsf{deal})$. A step's needs are taken in chain order, before $\sigma$ is computed.

#### What leaks

The base has ten kinds of leak (L1 to L10 in C.5 there). To those we add the following. The list may miss a case, and the exact leak is whatever the test EQ of the game below compares.

- **Building.** The layout of a transaction has one account for each cell. A host visibly refuses to delegate a transaction built with $b=0$, and to act on a stale cache.
- **The shape of a read.** The adversary sees the order of ranges, the aborts and the parts, and the size of each finder's part. It sees $f$ and the bits read, which give away the number of print keys held. It also learns the step counts $`i_{lo}`$ and $`i_{hi}`$, and the prints that the sixth test counts as sent, both defined below.
- **A filled step.** The adversary can fill a step with matches, by using keys that it has been shown or by grinding rows onto points whose prints it knows. The number of the wallet's own rows in the range then shows, and so does whether the host holds a shown key.
- **Repeats.** Queries and salts repeat exactly if all the arguments of $\sigma$ do. The order of servers repeats if all but the offers, needs and messages do.
- **Invalid blocks.** If the wallet reads invalid blocks, one of them can test which account owns a cell that the adversary has seen. It needs a copy of that cell's $h$, nullifiers, commitments, $rk$ and $to$, or else a row ground onto the same $n$.
- **Lent keys.** Provers, and anyone else who holds $(pol,nk',nk)$, see the cells with $b=1$. A holder of $fvk$ sees all spends, and $b$. Whoever learns the seed of one value proof with $b=0$ sees every spend of the account.

#### The game

In the privacy game of the base (C.3 there), the adversary sends commands in pairs, and must tell which *side* of each pair the challenger runs. The challenger also runs both sides symbolically. In that run each random value is a placeholder, a *serial*, with a *name* that decides when it repeats. A test called EQ refuses any pair on which the two symbolic runs differ, so whatever EQ compares is the leak. The hypothesis SYM says that the symbolic run describes every value sent and every key exposed, and that wallets branch only on five tests that it knows.

A key is *hidden* unless it is *shown* to the adversary, and Rule X lists the other keys that each shown key brings with it. A hash is *closed* by a secret in its input, and is otherwise *open*. A value is *sent* once the adversary has it, and a cell is *listed* if the challenger built it. In *reading (a)* of the game, wallets read whatever they are fed. In *reading (b)*, invalid data is dropped.

We make these changes.

**State.** A host's state is its log, caches, sessions and RAM. An honest server's state is the keys of its offers. The commands Clone, Rollback and Crash act on any state, between any two messages. The randomness of hosts, devices and servers may be fresh, replayed in the same role, or chosen by the adversary. A server whose keys come from chosen randomness counts as malicious.

**Commands.** Sync runs a light read. Edit writes any string as a cache. Reading (b) drops that cache if one of its ends lies on an invalid chain, but it keeps all headers that carry work for the purpose of rewinds, aborts and refusals. Name gives a finder's list of positions, as a string common to both sides. Tell, which reports on a host's results, reads the host's advice that a cell was mined only for sent cells.

**Rule X.** The keys $kv$ and $ko$ are circuit keys, and showing a key brings others as follows.

| Key shown | $vr$ | $kv$ | $nk$, or $F(vs;\mathsf{nk})$ | $chg$ |
|-|-|-|-|-|
| It also brings | $pol$, $kv$, $nk$ | $nk'$, $nk$, $pol$ | $nk'$ | $ko$ |

Delegating $P$ needs $b=1$, and sends $b$ and $w$. A value proof with an open seed and $b=0$ brings $kv$. The seed $\sigma$ is closed by $zr$, or by a hidden key in some $kh$ that is used only outside circuits. If neither closes it, the needs of that part are open.

**Names of prints.** The two digests behind $n$, and the one behind a mint's point, are what the base calls *early digests*, which count as serials. An unsent closed nullifier or mint nonce also closes them.

The print of a listed cell or mint is at first named by that object. Once the 8 bytes of its point are open, or the print is sent, it is named by its key and point, and we say that the *point is named*. Sending a print or $n$ counts as sending both nullifiers, both commitments and $rk$, or for a mint, its nonce and commitment. EQ compares prints by name, and no string is parsed as a print.

**A sixth test.** Take each hidden print key of the reader. A row at a point whose print under that key has been sent is compared with that print. At any other point, the print is drawn, named and counted as sent only if both of the following hold.

- Some verdict on the row is true. The verdicts are that Own passes, that Out passes, or that the row shows a held nullifier, a logged transaction id or the spend of one of the wallet's transparent coins.
- The row does not already match in all four bytes under another of the reader's keys, either a shown key or one whose print at that point was sent earlier.

The second condition is safe because a row that matches under one key is a need, whatever the other keys give. It matters because a host with the key hook tests both $kv$ and $nk'$. Without the condition, each of the wallet's own cells would send a print under the key that it did not use, and EQ would count the wallet's spends.

**EQ at a sync** compares one part at a time. The two sides must agree on the ranges, their order, the aborts, the parts, $f$, the bits read and the size of a finder's part.

In the own part, the number of steps must not depend on the side or on luck. Let $y$ count the rows of $J$ that match, in the bits read, under shown keys or at sent points. Let $f'$ be the least number that the matches at all other points exceed with probability at most $2^{-40}$, for uniform prints. Let $cap_i$ be the number of needs that steps 0 to $i$ hold. Then $`i_{lo}`$ is the least $i$ with $g\le 32\cdot 2^i$ and $y\le cap_i$, and $`i_{hi}`$ is the same with $y+f'$ in place of $y$. EQ refuses the pair unless all four of these numbers, two for each side, are equal.

#### The bound

We write $n_c$ for the base's count $n$ of cells, with mints counted as cells, and $n_r$ for the number of read steps and batches, replays included. The base's count $n_s$ of steps now includes these reads, its count $q$ of trials includes loads of caches, and its count $B$ of closed calls includes the new ones. There are $U$ accounts.

As in the base, $p=2^{-256}$, and $\mu$ and $g'$ bound the probability of guessing a commitment or an opening. The term $K(v;p')$ is the cost of assuming that the adversary never queries any of $v$ closed inputs, each of which it can guess with probability $p'$.

Prints under a hidden key link only if two of them fall on one point. Let *Meet* be the event that a listed cell or mint becomes named at a point that is already named for another object or row, under a hidden key that some side gives to both. We limit the adversary by a number $N_1$. On each side, for any one key and height, $N_1$ bounds the named points. It also bounds the transactions, built by all copies of the wallet, whose $rk$ (or mint nonce) has been sent.

**Lemma (unaimed nonce).** In the symbolic run of this game, where unsent serials are independent draws that nothing has read (step 9 in C.6 of the base), Meet has probability at most

```math
e_w=2n_cN_1\,2^{-64}+K(2n_c;g')+K(8n_c;\mu).
```

*Proof.* If the transaction's seed $r$ is open, then the keys of its plan are shown. So let $r$ be closed. The digest $V$ fixes $h$, the inputs and the outputs before $r$ is drawn. For a mint it fixes the height (A.7 of the base), which the label $ad$ also hashes (A.6), so a reader computes another point for a copy at another height.

The oracle input that gives $n$ holds $rk$, or for a mint, its nonce (through $ad$). Until the transaction is first sent, this value is an unread draw, or a commitment under an unread seed (Lemma U1 of the base). So, except with probability $K(2n_c;g')$, the input has not been queried by then, and it differs from those of other cells and mints.

Until the point is named, its 8 bytes are not open. The input therefore still holds an unsent closed $rk$, $cm$, $nf$ or mint nonce, or an unsent digest over one of them, and it stays unqueried except with probability $K(8n_c;\mu)$.

Hence the 8 bytes are uniform when the point is named. They meet each of at most $N_1$ named points with probability $2^{-64}$. Take the union over the objects and both sides. ∎

The base's privacy theorem (Theorem P in C.4 there) bounds the adversary's advantage by a small multiple of a sum of terms, $\delta$. In reading (b) it adds $I_3$, the probability that spend authority fails.

**Theorem (prints under clones).** Assume the model and conditions of the base (C.2 and C.10 there), SYM for the six tests, and the rules above. Assume that Lemma (rows) and Proposition (exact record) hold for this variant, the latter failing with probability $e_x$. Then, for a classical adversary within the base's limits LIM (C.3 there), parts (a) and (b) of Theorem P hold in this game, with $I_3$ taken for this $P$, and with

```math
\delta+2\,\mathrm{PRF}+(U^2+q)p+e_w+e_{rd}
```

in place of $\delta$. For wallets that scan, $`e_{rd}=0`$. For light hosts on three-server reads, in reading (b) and with one honest server in each pair, $`e_{rd}`$ is the sum over all steps of the terms of the two lemmas in F.1, plus $n_r2^{-40}+e_x$.

In words, if Lemma (rows) and Proposition (exact record) hold for this variant, as the theorem assumes, the wallet's bytes show nothing beyond what EQ compares, however it is cloned or rolled back. Two of the new terms are large, though neither grows with the adversary's hashing. Every step read costs at least $2^{-40}$. Light hosts have only part (b), which pays $\delta$ three times, so their bound is vacuous by $n_r=2^{38.5}$, a count that about ten million hosts with one finder reach in a year on the fixed schedule. The 8-byte nonce makes the bound vacuous by the time $n_cN_1$ reaches $2^{62}$, and at the $2^{40}$ cells of C.9 of the base it raises the work-independent term of part (a) from $2^{-46}$ to at least $2^{-22}$.

*Proof sketch.* We list the changes to the base's proof, whose ten steps are in C.6 there.

- **Memory.** A range writes once, a rewind reads only headers, and an abort reads no key. If some key in $kh$ is hidden, a cache that the challenger did not write passes its tag with probability $p$. Otherwise every key that the load reads is shown, and the test is open.
- **Randomness.** The name of a built transaction fixes $w$, the key and the print, so copies of the wallet give equal bytes. The name of $\sigma$ holds the needs, so equal names give equal messages, and other names give fresh randomness. In the own part the record is exact, so the needs are a function of the other arguments, and they add no equality that the adversary could test.
- **Step 1, keys used outside circuits.** Also close the calls that give $kv$, $ko$, $kh$, the cache tags, $\sigma$ and the salts. The call that gives $nk$ is closed by $F(vs;\mathsf{nk})$.
- **Step 2, names and verdicts.** Replace each read step whose $\sigma$ is closed by the simulator of Lemma (one step), once for each name, and replace its result by the record. A replayed offer key meets either a new ciphertext or an equal message. The salt is drawn after the needs, so we may halt at a second pass.
- **Steps 3 and 4, simulating proofs.** Compute $to$ from the witness, and remove $kv$ and $b$ from $P$. One PRF hop, over all the hidden keys $kv$, then makes $nk'$ and the prints at $b=0$ uniform, with $U^2p$ for two equal values of $nk'$. A second hop, over all the hidden keys $ko$, does the same for the prints of mints.
- **Step 7, commitments.** Its part (iii) covers the prints under $nk'$. Now let reads stop at step $`i_{lo}`$. In that run nothing reads the prints at unsent points, since a match changes no tested state if its row has no true verdict, or already matches under another key. Their matches exceed $f'$ with probability at most $2^{-40}$ per step, and until then the two runs agree.
- **Step 8, early digests.** Also close the two inputs behind $n$, and the one behind a mint's point.
- **Steps 9 and 10, the two sides agree.** Halt at Meet, which is an event on strings and names, and so is the same in both worlds. Outside it, prints with distinct names are independent, and we draw them with shared randomness when they are sent.

The theorem does not cover what a finder learns, lattice PIR, hidden labels, or the base's level D, at which a server holds the detection key. It also leaves out what the base's game leaves out (C.11 there), apart from malicious servers on three-server reads.

### F.4 Rules fixed at genesis

An account's keys are fixed when it is made, and its notes must stay spendable on every later branch. So a later branch can add prints or doors only if the first one has left room for them. The five rules below amend the list of what is fixed for the chain, in A.4 of the base.

**1. Forms of the nullifier key.** Let $x=F(vs;\mathsf{nk})$. The key has one of two forms, and there is no third.

| Form | $nk$ | $nk'$ | $`s_{nk}`$ |
|-|-|-|-|
| Plain | $\mathrm{H2}(\mathsf{nk};x,pol)$ | The key part of $\mathrm{Ex}(nk)$ | The mask part of $\mathrm{Ex}(nk)$ |
| Hooked | $\mathrm{H2}(\mathsf{nk1};x,pol,nk')$ | Computed from $(vr,pol)$, as the format says | The whole mask part of $\mathrm{Ex}(nk)$ |

A format *has* $kv$ if $`nk'=\mathrm{KH}_{kv}(pol\Vert 7)`$, with the $kv$ of B.1. A format that has $kv$ makes no other keyed call on $pol\Vert 7$, and any other format makes none. No rule ever refuses an $nk'$ or $`s_{nk}`$.

Suppose that a cell shows some value, other than the nullifier, under a key tied to $ow$. A hidden bit $b$ then chooses that key. It is $nk'$ if $b=1$. Once some format has $kv$, it can also be a key $k$ with $`\mathrm{KH}_k(pol\Vert 7)=nk'`$, at $b=0$. There is no other way to tie a key to $ow$, and no other 33-byte input ends in the byte 7.

If the very first format has the hook, then the plain form is never payable, and the hooked form takes the tag $\mathsf{nk}$.

**2. Scope of the format text.** The base hashes a format's text into its keys, so nothing in that text can change for an existing account. This rule keeps the text short. It ends at the derivations of $ow$, $hk$, $iv$, $chg$, $ovk$, $dk$ and $dt$. It also holds the tests on $ZA$, the limit $kmax$ on how old a pinned block may be, the enrollment and rebuilding of shared accounts, and the indices that a restore tries.

The rest of A.6 to A.8 of the base becomes a text of the branch. Each block is read under its own branch's text, and these texts stay in the tables of constants that devices and wallets keep for each branch. A branch's text obeys four constraints.

- It names the *id* that enters addresses and deliveries, through the base's values $bl$, $sg$, $sd$, $\mu_s$ and $fp$. At genesis this is the id of the KEM. A new id invalidates all addresses.
- It may add domain tags under the seed, under $vr$ and under the keys below $vr$, but never under the signing keys $ask$ and $ck$.
- Every rule that the device applies to inputs admits every note of positive value.
- A call whose inputs or length change either takes a new tag or reads the id.

**3. Layouts of blinding values.** A note's randomness and an address's blind keep the layouts

```math
rcm=F(key;\mathsf{rcm},pk,word,\rho),\qquad bl=F(key;\mathsf{bl},ow),
```

while the keys are left to the branch. The note's value is the low 51 bits of the 8-byte $word$, whose other bits are zero on the first branch. The fixed rule for values is that of clause S1 of $P$, which opens a note.

**4. The export warning.** Exporting a key or delegating a proof shows this text:

> After a network upgrade, this key may reveal more than it does now, up to every payment that you make or receive. Whoever has it may be able to clog your wallet with junk, or block payments to addresses that you have given out. It cannot spend your funds, except that an issue key can spend what is in its hot account.

Issue keys are defined in F.5. The base's table of what each key reveals (Table C2 in C.5 there) therefore speaks only of blocks under the first branch's text.

**5. Pinned blocks and weight.** In the base, an approval pins the block at height $h-32$ (its *class* 0) or an older one (classes 1 and 2). A channel waits less if its payer can pin a newer block. So a branch may add an offset in $[0,32]$ under an unused class, ordered below class 0. Transparent inputs and transactions with several payers keep class 0.

The formula for a transaction's weight becomes one of the branch's constants, like the fee unit, and wallets never drop it. The weight is additive over cells. It reads only fields that are in the clear in the sighash and in the header's column T (D.6 of the base). It is at least the base's $2c+3+n_X$, for $c$ cells and a transparent part of weight $n_X$, and it leaves a transaction of one cell room under the cap of 80.

Channels can do without the newer pinned block, at the longer wait given in B.2, but we expect doors and the committee to need rule 5.

We expect the base's theorems on spend authority (B.3 there) to survive this rule, once they are adjusted for the new class and weights. The newer pinned block has a price. A reorganization through it invalidates the approvals of its class, and the proof of spend authority, for every class, waits for that block.

#### Account kinds

An account's *kind* is the way it receives: by scan, responder or door. This is separate from its being single or shared. The kind is a function of the id and $ZA$, and it is hashed into the keys below $dk$ and $dt$. So one id fixes one kind for each account index. A branch's text lists the kinds that read lookup tables, and on a branch with doors the kind door is one of them. When a branch brings in kinds, viewers need a new export, and keys exported with no kind issue no address and acknowledge no payment. The minimum value of B.2 is named by a code, its *value class*, which is a function of the id and $ver$.

#### The hook keeps notes safe and spendable

The last part of the next lemma needs an assumption, which holds when keyed BLAKE3 acts as a random oracle. In both, an account is one whose keys are derived from a seed as its format says. By rule 1, a format without $kv$ makes no keyed call on $pol\Vert 7$.

**Assumption (tied key).** Nobody can find an account whose format has $kv$, together with a key $k\ne kv$ such that $`\mathrm{KH}_k(pol\Vert 7)=\mathrm{KH}_{kv}(pol\Vert 7)`$. Nor can anybody find an account whose format does not have $kv$, together with a key $k$ such that $`\mathrm{KH}_k(pol\Vert 7)=nk'`$.

**Lemma (forms).** Suppose that we are given the witness of each accepted proof, and that no hash collision occurs (the event Col in B.1 of the base, which covers $\mathrm{H2}$ and the mask part of $\mathrm{Ex}$).

- (a) On the first branch, $P$ is the same for both forms, and an account's $ow$ fixes its $nk'$, $`s_{nk}`$, $pol$ and $nk$. So Lemma N of the base (B.2 there), by which a nullifier fixes its note and owner, still holds.
- (b) Every witness of the first branch's $P$ extends to a witness of the $P$ with two prints. It extends to a witness of the $P$ with one print if its inputs share $ow$.
- (c) Under the assumption, take a branch whose $P$ proves prints, and an accepted action whose nullifier opens under the $ow$ of an account. That action shows the print under that account's $kv$ or $nk'$.

*Proof.* (a) Circuits take both parts of $\mathrm{Ex}$ as free witnesses (A.1 of the base), so no clause of $P$ reads the form. The commitment $ow$ fixes its message and its mask. The message fixes $nk'$ and $pol$, and the mask fixes $nk$.

(b) Set $b=1$ and $k=nk'$, and compute the print.

(c) The witness contains one for the first branch's $P$, so by (a) and Lemma N it has the account's $nk'$ and $pol$. If $b=1$, the print key is $nk'$. If $b=0$, it hashes $pol\Vert 7$ to $nk'$, so it either is $kv$ or breaks the assumption. ∎

### F.5 Funds behind doors

Doors put money in a new place. A license moves funds to a hot account, which spends them on posts without the device, and a sweep brings back what is left. We want the base's guarantees to survive this, and we want a wallet that has lost its files to find all these cells and recover the balance.

The idea is to use the tag tree of B.2 twice. One tree leads the wallet to its licenses. Each license gives the key to a second tree, which leads to the hot account's posts. A signer uses a node only when its ancestors are sure to be on chain, so a reader who starts from the root always reaches it.

#### Parameters

In this section, $par$ is the digest of the door rules. In every branch, it fixes the id under which account kinds and all the keys below are derived. Each branch has a list of *readable* values of $par$, and a list of *payable* ones, which are all readable. A reader stops at a block whose branch it does not know.

We write $e$ for the era of $h$, and $pk(d)$ for the account's address key at the first 16 bytes of $d$. A cell gains one signed field, $bnd$. Like the base's signed fields $out$ and $mem$, it has a fixed length.

#### Tags

A tag tree belongs to a *direction* $D=(key,from,to)$, which comes with a value class (F.4). Its tag key is $kt=F(key;\mathsf{tag},letter)$, with one letter for each type of direction. Its tag at node $`i<511`$ is the $T$ of B.2, with the class hashed beside $from$ and $to$, and the branch beside the era.

Every cell has one $T$, which enters the statement of $P$, the transaction id and the sighash. Each pair $(e,T)$ can be shown only once on a chain. The value proof shows that $T$ commits, under any mask, to two values:

- $from$, which is $Z$ or an address key of the owner of input 1;
- $to$, which is $Z$ or the key of output 1. In the second case, that output is worth at least the minimum value of the class.

Validators keep the pairs shown in a set of the same form as the nullifier set. The *full path* of a node is the set of rows that show its tag and the tags of all its ancestors. All these tags are for one era and branch, in which the $h$ of each row must lie, and the heights of the rows must not fall on the way from the root.

#### The hot account

The user types a name, and $u$ is 16 bytes of $F(dk;\mathsf{u},par,name)$. The hot account $Q$ has a seed of its own,

```math
ps=F(seed;\mathsf{post},acc,par,u),
```

where $seed$ is the licensed account's, or one member's if that account is shared. Then $Q$ is the single account of index 0 under $ps$, in the format of the licensed account, and $pk_Q$ is its key at diversifier 0. It signs on a host, and issues no address.

To export it, the device takes either the name or a bare $u$, and shows which it was given. It also shows the digest $G(\mathsf{au.q};par,u,pk_Q)$. On approval, it releases $ivk$ and $ps$, which together are the *issue key*.

#### Licenses, posts and sweeps

An account's licenses lie on the tree of the direction

```math
G_1=\big(F(dk;\mathsf{lic},par),\ pk(F(dk;\mathsf{licd},par)),\ Z\big).
```

A license $y$ is a cell that shows a tag of $G_1$. Let $ad$ be the label of its output 1. Under pads $F(dk;\ldots,par,ad)$, its field $bnd$ holds $pk_Q$ or $Z$, and its field $out$ holds $u$ and the license's *terms*:

- the sorts of door that it allows, whether listed for a payer's key or open, each with a lifetime;
- a cap on the doors that one post grants;
- a depth $pd\le 8$ for the tree of posts;
- a life of $`L_g\in\{4,16,64\}`$ eras, counted from the era $e_y$ of the license, so that it ends with era $e_y+L_g-1$.

Put $kq=F(dk;\mathsf{pst},par,ad)$. Output 1 has the note key $G(\mathsf{lat};par,kq,ad,T)$, and it pays $pk_Q$. If the license holds $Z$ in place of $pk_Q$, the output instead pays the account's own key $pk_b=pk(F(dk;\mathsf{back},par,ad))$, and we call the cell an *own move*.

A license that names a hot account defines a second direction,

```math
G_2(y)=(kq,\ pk_Q,\ Z),
```

in which a full path must start at or above the height of $y$. A post is a cell that shows a tag of $G_2(y)$ at a node below $2^{pd+1}-1$, in a transaction of $Q$ alone. Its output 1 is normally an own output of $Q$. In a sweep, that output pays the $pk_b$ of its own label, and is exempt from the test that an address is payable. Its note key is formed as above, from the $kq$ of $y$ and the sweep's own $ad$ and $T$.

#### Doors and payments

A license or a post is a *listing*. Its memo holds up to eight entries under the pad $F(dk;\mathsf{ent},par,ad)$, of which a post grants as many as the cap of its license allows. An entry is $(fr,H(epk))$, with $fr=Z$ for an open door, and it gives a door only if the terms of the license allow its sort. Door $i$ of listing $g$ has the seed $F(dk;\mathsf{door},par,ad_g,i,\mathrm{entry}_i)$, which expands to $d$ and $cs$. It is *alive* from the era of $g$ to a *last era*, which the terms give. The four *starter* doors have the seeds $(d_0,cs_i)$ from $F(dk;\mathsf{start},par,i)$, are open, and are always alive.

A door has a *forward* direction $(cs,fr,pk(d))$ and, if $fr\ne Z$, a *backward* direction $(cs,pk(d),fr)$, with different letters. A payment on either shows a tag of that direction, and its output 1 pays the key $to$ under the note key $G(\mathsf{lat};par,cs,ad,T)$. In a forward payment with $fr=pk(d_f)$ under the payer's account, $out$ holds $pk(d)$, the class and the last era, and $bnd$ holds $(cs,d_f)$, both under pads $F(ovk;\ldots,ad,cm)$.

The fingerprint of a door covers $par$, $fr$, $pk(d)$, $cs$, the class, the last era, $t_0$, $rr(t_0)$ and $epk$. The payee's device shows it only after deriving these from rows that verify under $rr(t_0)$: the full path of a license $y$ that lists the entry, or the full paths of $y$ and of a post on $G_2(y)$ within the life, depth and cap of $y$. It checks that $par$ is readable in the branches of these rows, and reads the memo against the row's digest. The fingerprint of a starter door covers $par$, $pk(d_0)$, $cs_i$ and the class, which the device derives from its keys.

#### What signers check

**The hot account's host** is the only signer of posts. Every transaction of $Q$ holds a post, has no transparent part, and has only own outputs apart from sweeps. The host recomputes $T$, which is filler in the transaction's other cells. It builds a transaction only if:

- $par$ is readable in the branch of $h$ and in that of $y$;
- the license is alive, that is, $`e_y\le e<e_y+L_g`$, and the node is within its depth $pd$;
- the full path of $y$ lies at or below the pinned block;
- the parent node is in the era and branch of $h$, and either its full path also lies at or below the pinned block or it is in the same transaction.

**A device that approves a license** recomputes every field. It derives $pk_Q$ from $u$, or for a shared account takes it as given. It checks that:

- input 1 is a note or the dummy of the licensed account, even if that is not the home account, and the approval names that account, whose kind is door (or, for an own move, any kind that reads lookup tables);
- $par$ is payable in the signed branch, though readable is enough for a *closing license*, which allows no door, has value 0 and has $pd=0$;
- the node is in range, and the terms are well formed;
- the parent's full path lies at or below the pinned block, in the era and branch signed.

Output 1 is named on the screen. An own move appears as "own move", with the account's banner. Any other license appears as "hot account", with the digest $G(\mathsf{au.q};par,u,pk_Q)$, even at value 0, and may carry at most 4,096 fee units. The user compares that digest with the one that the export showed under the licensed account's banner, without going through a host.

**A device that approves a payment on a door** recomputes $T$, $cm$, the masked value, $out$ and $bnd$, and names the output by the door's fingerprint. In a forward payment with $fr\ne Z$, it refuses unless $fr=pk(d_f)$ under the account of input 1. It checks that $par$ is payable in the signed branch, that the door is alive in the era of $h$, and that the node is in range and is a root or has its parent's full path at or below the pinned block, in the era and branch signed. For a forward payment on a door of a listing, open or not, it runs the prefix test, and the parent's full path must start above $t_0$. For a backward payment, the full path of some forward payment on the door must lie at or below the pinned block, and the parent's full path must start no lower than that payment.

**In every approval,** the device recomputes $T$ and $bnd$ for each cell that it covers. In a payment, $T$ either is filler or has $to\ne Z$. In a cell that is neither a payment nor a license, both fields are filler. If the approval covers transparent inputs, and the kind of the home account reads lookup tables in the signed branch, one of its cells must be an own move of that account. No device uses a key equal to $Z$.

A filler $T$ has $to=Z$, and its $from$ is a key of the owner of input 1. Its blind and mask, and a filler $bnd$, are derived from $vr$, that owner's policy, the era, $ad$, and a $par$ that the request names, which may be $Z$.

#### Reading the record

A holder of $ivk$ searches every era, every branch in that era and every $par$ readable in that branch, under every format and on the rows whose $h$ lies there. A node's children are looked up starting at the height of the row in which the node appears. Any other name it learns from a row is looked up starting at the lowest height at which a row provides it, and the rest starting at the birthday.

It begins by looking up the root of $G_1$. A node that it looks up is *reached* if some row shows its tag, whatever else that row holds. At each reached node it tries Open on $pk_b$, and looks up the two children. For each reached license $y$, it also looks up the roots of $G_2(y)$ within its life, and goes on in the same way down to depth $pd$. For the starter doors, and each door of a reached listing, it looks up the forward roots of the eras in which the door is alive, tries Open on $pk(d)$ at each reached node, and looks up the children.

A holder of $fvk$ adds three rules. It looks up the nullifier of each note of positive value that it has credited. Whenever a lookup returns a row, it reads all the rows of that transaction and runs Own on them. And on each of these rows it removes the pads from $out$ and $bnd$. If the result gives the row's $T$ as a forward tag at some node, the payment is *recognized*, and the reader searches the backward direction as above, from that payment's height and era to the door's last era, crediting notes on $pk(d_f)$. Mints show no tag, so the reader of an account that mines also reads the rows of all mints in the clear, and credits its own. The *record* up to height $p$ is the least set of rows up to $p$ that is closed under all these rules.

A holder of the issue key finds the funds of $Q$ in the notes of its licenses, and in all rows of the transactions that hold its posts.

#### Closing the hot account

The user must sweep $Q$ before its $par$ stops being readable. Once the license's life has run out, this takes a closing license with the same $par$, $u$ and $pk_Q$. By Corollary G of the base, the fee for that license must come from inputs under its own approval, such as a note of the account. An empty shared account must first be paid.

#### What the rules guarantee

**Theorem (door funds).** Take a valid chain, under these rules and the hypotheses of the base's theorems on spend authority (B.3 there). Suppose that we are given the witness of each accepted proof, that no forgery or hash collision occurs, and that $F$ is a PRF. Suppose that devices, hosts and readers have the branch's own lists of $par$, and that a pair $(e,T)$ not yet shown can be proved absent, as a nullifier can (XB2 in B.1 of the base). Count an honest holder of $ps$ as a device of $Q$ that follows the rules, and let the licensed account be honest. If the branch uses rule 5 of F.4, assume the base's theorems for the new class and weights.

**(a) The base's guarantees stand.** These are its theorems on supply integrity (S), spend authority (A), loss (B), the life of an approval (H) and non-malleability (M(a)), with Corollaries G and P, where output 1 of a license or a sweep counts as named. Theorem R, by which funds cannot be frozen, stands with $(e,T)$ as one more value on which transactions conflict: its part (b) also asks that the transaction's pairs be distinct and not yet shown, a co-payer can also invalidate the transaction by showing the tag of one of its own cells elsewhere, and a payment on an open door can be invalidated by anyone who holds that door. For $Q$, clause (d) below replaces R(c), which says when notes can be spent.

**(b) A tag needs its payer's approval, and brings its payee a note.** A tag whose $from$ is a key of an honest account is shown only in cells approved under that account. So the forward tags of a door listed for a payer's key need that payer's approval, and its backward tags the payee's. Likewise, the tags of $G_2(y)$ for an approved $y$ need $ps$, provided for a shared account that the exporting member's device follows the rules and the user compared the digests.

A tag with $to\ne Z$ comes with a note on the key $to$ worth at least the minimum value, though the payee may be unable to open it. An open door has $from=Z$. Anyone who holds one, including the payee's viewers and the payer's prover, can show its tag at that price, and so block a pending payment.

**(c) The wallet finds these cells.** Let the birthday be at or below the account's first license, own moves included, and let the reader's lookups be made under headers of the chain and not abort (B.1). Then every mined cell that is an approved license or own move, or a post or sweep that is mined under the signature of an honest host, is in the record, and its output to $pk_b$ is credited.

**(d) The hot account can be swept.** Let only honest hosts hold $ps$, and let all signers of the licensed account follow the rules, with the digests compared as in (b). Then notes of $Q$ are spent only in the transactions of these hosts, whose fees this clause does not bound.

Under the hypotheses of (c), a valid sweep can be made from the seed that gives $ps$, together with $ZA$, a quorum of the account, the chain and the fee for a closing license. It takes unspent notes that came from licenses and from those transactions, as many as Theorem R(c) admits (64, or fewer if a branch raises the weights under rule 5 of F.4). This holds provided that:

- each note is worth more than the fee unit, and together they exceed the sweep's fee;
- no other approval or post competes;
- $par$ stays readable, and the hypotheses of R(c) hold, until a closing license and the sweep have been mined.

A node for it is free in the next era at the latest.

*Proof.* We take part (a) apart from Theorem R first, then (b), which uses only Theorem A, and then Theorem R, which uses (b). As in B.1 of the base, "equal" means equal barring a collision.

*(a), apart from Theorem R.* The fact that $P$ proves gains the 32 bytes of $T$, beside the base's 272. Its 304 bytes are a length that no other input under its key has. So the base's Lemma I and Theorem F hold as written. A witness of the new $P$ contains a witness of the base's, so Lemmas N and L and Theorem S hold too, and the rule that a tag appears once can only refuse a transaction. The board's roots are functions of the blocks.

The proof of Theorem A uses the commitment $rk$, the form of the signed message and the device's recomputation of each nullifier under an account of the approval. All three remain, and a licensed account's dummy at input 1 opens under such an account. The proof of Theorem B uses that the sighash fixes every field, and that the signer opened every action and counted each output once, as kept or as named. The sighash covers $T$ and $bnd$, a dummy has value 0, and the new kinds of output 1 are recomputed and named. Theorems H and M(a) and Corollaries G and P follow from A and B as in the base, since the pairs $(e,T)$ that a transaction files are a function of its body.

(b) The commitment $T$ fixes the hash of $from$, $to$ and the class, and so these three. Let $from$ be a key of an honest account, so that $from\ne Z$. In the witness of the cell's $P$, it is computed from the owner of input 1. The key fixes its owner, and so $nf_1$ opens under the account's policy, and Theorem A gives the approval. For $G_2(y)$ the key $from$ is $pk_Q$. In a single account the device derived it from its own seed. In a shared account the user matched the digest on the screen with the one that the exporting device computed from its seed, and the digest fixes $pk_Q$. So $Q$ is the account of $ps$, and barring a forgery only a holder of $ps$ signs for it. The claim about $to$ is a clause of $P$. With $from=Z$ no clause ties the tag to an input, and a witness needs only the tag's mask.

*Theorem R.* Part (a) of it is Theorem A. In part (b), add the hypothesis that the transaction's pairs $(e,T)$ are distinct and not yet shown. The proof of absence that we assumed then makes the transaction valid. A transaction that files one of these pairs first is covered by an approval of the same account, by (b), unless the tag is that of an open door or of a co-payer's cell.

For R(c), give every cell a filler tag. Suppose that the chain already shows one of them, or that two agree. By (b), the other cell was approved under the same account, so a signer that follows the rules computed its $from$. The tag fixes $from$, and an address key fixes its blind. A filler's blind is an output of $F$ under a domain tag that no other blind uses, on an input that holds $ad$. So the other tag is a filler with the same label $ad$, and hence the same $nf_1$. But the nullifiers of the new transaction are distinct and unfiled.

(c) Let $z$ be a mined license or own move at node $i$, in era $e$. The device checked that $par$ is readable in the signed branch and that the node is in range, so the reader searches this tree. If $i$ is the root, the reader looks it up from the birthday. Otherwise the device verified the parent's full path under the header of the pinned block. By Theorem H(b) the chain holds that block, and by Lemma (rows) it holds those rows, below $z$. Each shows a tag of $G_1$, which by (b) was approved under the account. It has $to=Z$ and a blind that is not a filler's, so the cell is a license, at or above the birthday. The rows have their $h$ in the era and branch searched, a pair $(e,T)$ is shown only once and the heights do not fall, so the lookup of each node returns the row of the path. Induction on the depth reaches $z$.

Let $z$ be a post on $G_2(y)$, mined under an honest host's signature, so that the chain holds the block that this host pinned. The host verified the full path of $y$ below the pinned block, in a branch where $par$ is readable, so $y$ is reached as above. The era of $z$ is within the life of $y$ and $par$ is readable in its branch, so the reader looks up the root of that era from the height of $y$. Follow parents from $z$ inside its transaction, whose cells are all the same host's, until a root or a node whose parent's full path was verified. That path starts at or above the height of $y$, and the same induction applies.

The keys $pk_b$ and $kq$ and the note key are functions of $dk$, $par$ and the rows reached. The signer computed $cm$ and the masked value from them, so Open passes.

(d) Since $F$ is a PRF, $ps$ is as good as a fresh seed to anyone who is not given it, so $Q$ is an honest account of the base with its hosts as signers. Theorem A gives the first claim.

By (c) the wallet reaches every license, and the pad under $dk$ gives $u$, from which the device exports $ps$ without the name. A note that came from a license opens under that license's note key. A note that came from a host's transaction is an own output of $Q$ in a transaction that holds a post. Part (c) reaches the post, and a holder of the issue key reads all the rows of that transaction.

If a live license has a free node whose parent's full path can be pinned, the sweep uses it. Otherwise the account makes a closing license. By (b) only the account shows tags of $G_1$, and no approval competes, so the root of the next era is free if no node of this one is. Theorem R, parts (b) and (c), makes the closing license valid. Once it is mined and can be pinned, the root of its own tree is free in each era of its life, since only the hosts could show it. The proof of R(c), with the reserve for raising the fee waived, then builds a transaction of $Q$ on the chosen notes. One cell shows that root and pays the balance less the fee to $pk_b$, and the other outputs are own outputs of value 0. It meets the host's four conditions, and R(b) makes it valid. ∎

Some funds of $Q$ lie beyond clause (d). A malicious holder of $ps$ can take the whole balance, and a balance left unswept when $par$ stops being readable is stranded. More notes take more sweeps, and a note worth at most the fee unit is not worth sweeping. If the other notes come to no more than the fee, they are stranded once $par$ is no longer payable.

#### The record from lookup tables

**Proposition (record from tables).** Take the hypotheses of Theorem (door funds), and a reader that holds $fvk$ for a set $W$ of honest accounts, with a birthday at or below the first row that shows a tag from or to one of their keys. Let its lookups and reads, those of the memos of listings included, be made under headers of the chain, and not abort.

(a) The record up to $p$ is a function of the keys, the birthday and the blocks up to $p$, however the blocks are divided into ranges.

(b) It holds every spend of a credited note of positive value, whoever signed.

(c) Take a mined transaction with an approval whose accounts are all in $W$. If the approval spends a credited note of positive value, or covers an own move, or covers a transparent input and has a home account whose kind reads lookup tables in the signed branch, then the record holds the whole transaction, its own outputs are credited, and its forward payments on doors listed for the payer's key are recognized.

(d) Take a forward payment on a door, listed or starter, whose fingerprint the payee's device showed and the user matched with the one on the payer's device. If it is mined under the signature of that device, which followed the rules, and the payee's account is in $W$, the payment is credited. Nothing is assumed of either host, or of the holder of $ps$.

(e) A backward payment to an account of $W$ is credited if it is mined under the signature of a device that followed the rules, and the forward payment that this device checked is covered by (c) and was approved under the same fingerprint of the door.

*Proof.* (a) By Lemma (rows), each lookup and read returns the true rows. Each rule adds rows as a function of rows already present, and adding rows never disables a rule, so the least closed set does not depend on the order of the rules. A row at height $t$ leads only to rows at $t$ or above. So the record up to $p$ restricts to the record up to any $`p'<p`$, and a reader that continues from $p'$ need only look up its open names above $p'$.

(b) By Lemma N of the base, the note's leaf has one nullifier, which the reader computes from its opening and the row's public words. A spend of positive value has a path to the root of an earlier block, so it lies above the note.

(c) The lookup of the nullifier returns a row of the transaction by (b), and that of an own move does by part (c) of the theorem. Transparent inputs bring an own move of such a home account by the device's rule. The reader then reads all rows. The device recomputed each own output under the home account, so Own passes. In a forward payment, it computed $out$, $bnd$ and $T$ under the account of input 1, which is in $W$.

(d) For a listed door, equal fingerprints give both devices the same $par$, keys, class, last era, $t_0$ and $rr(t_0)$. The device's signature is valid only on chains that hold its pinned block, as in Theorem H(b), so by Lemma (prefix) the rows that the payee's device verified are on this chain, below the payment. They are full paths in branches where $par$ is readable, from roots that the reader therefore looks up. So the induction in part (c) of the theorem reaches the listing, whoever signed the posts. The row fixes the memo, so the reader derives the same door.

The door is alive in the payment's era and $par$ is readable, so the reader looks up the forward root from the listing's height on. The parent's full path, which the payer's device verified, starts above $t_0$ and so above the listing, and a payment at a root lies above the pinned block. The induction on the depth reaches the payment, and Open passes because the payer's device computed $cm$ and the masked value from $cs$, $ad$ and $T$. For a starter door the fingerprints give both devices the same $par$, keys and class, and the search starts at the birthday.

(e) By (c) the reader recovers $cs$, $d_f$, $pk(d)$, the class and the last era from the forward payment, which lies at or below the pinned block and so below the backward one. Equal fingerprints give both devices the same last era, so the era of the backward payment is among those searched. The parent's full path starts at or above that forward payment, so the argument of (d) applies. ∎

So the record follows its value through every approval whose accounts are all in $W$, and value enters it by the shieldings of (c), the payments of (d) and (e), an honest host's sweeps, and mints. A note that reaches the wallet in another way, such as a claim (B.2), enters only when the wallet sweeps it by an approved own move.

#### Paying once

Two more rules apply to the payer. A door request that names an amount writes a log entry for an unsent payment (A.7 of the base). That entry has transaction id $Z$, an id of its own, its inputs, and the expiry that a transaction built at that tip would have. The first payment is then a retry under that id.

And when the host logs a payment, it shows the user each mined payment on a channel to the same payee name under another fingerprint. If nobody is attending, it refuses.

We expect these rules to stop two copies of the payer from both paying, if they see the same chain, the request names an amount, and its log entry is kept. The two payments then share an input, as in the base. Otherwise each payment is a new act, and the user must read the history first (duty U5 of the base). A door listed for the payer's key is such a channel, so the host shows mined payments to these doors under the same name, but not first payments to open doors. So copies that see different chains, or whose request names no amount, can pay two open doors for one debt.

## Appendix G. Related work

**Prints and labels.** A print is closest to the tag in the hash-based EPID signatures of [Boneh, Eskandarian and Fisch](https://eprint.iacr.org/2018/261). Each of their signatures shows a fresh nonce and a proved PRF value on it, so whoever has the key can recognize the signer. Hidden labels resemble the tokens of [Camenisch et al.](https://eprint.iacr.org/2006/454), whose serial numbers are a PRF of the time period and a hidden index from a small range.

**Finding arrivals.** [Beck, Len, Miers and Green](https://eprint.iacr.org/2021/089) introduce fuzzy message detection, in which a server's key matches a recipient's messages along with a chosen share of everyone else's. With the oblivious message retrieval of [Liu and Tromer](https://eprint.iacr.org/2021/1256), the server scans under homomorphic encryption and learns nothing about which messages match. [Lattice clues](lattice-building-blocks.md) let the wallet test a few bytes of each cell by itself. BIP 47 and [Aztec](https://docs.aztec.network/developers/docs/foundational-topics/advanced/storage/note_discovery) derive addresses or tags from a secret that payer and payee share, as channels do.

**Private reads.** Fetching a row with its Merkle path from several servers, so that an abort shows nothing about the row, is the authenticated retrieval of [Colombo et al.](https://eprint.iacr.org/2023/297), who credit Kushilevitz and Ostrovsky with suggesting Merkle trees for this. F.1 adds batches, a salt and root seeds from a KEM. Our buckets are a probabilistic batch code, in the sense of [Angel, Chen, Laine and Setty](https://eprint.iacr.org/2017/1142). [Yeo](https://eprint.iacr.org/2022/1455) studies such codes when the set to be read is chosen after the hash functions, which is the danger that the host's salt removes.

**The committee.** Its task is the private signaling of [Madathil et al.](https://eprint.iacr.org/2021/853), in which servers tell a recipient where its messages are, with no contact between sender and recipient. In their constructions trusted hardware, or two servers that do not collude, file each encrypted signal blindly in a table with a row for each registered recipient. Checking a re-encryption on shares is also the central task in masking lattice KEMs against side channels. [Bhasin et al.](https://eprint.iacr.org/2021/104) reduce the comparison to a few random linear combinations. Coron, Gérard, Montoya and Zeitoun [switch to a power-of-two modulus](https://eprint.iacr.org/2021/1314) to mask decryption, and [give several masked comparisons](https://eprint.iacr.org/2021/1615) of polynomials. [Abspoel et al.](https://eprint.iacr.org/2019/872) show how an honest majority computes modulo $2^w$ on shares in a Galois ring. For decryption by a committee, [Bootland et al.](https://eprint.iacr.org/2025/699) share lattice keys over Galois rings.

**The many-key KEM.** [Katsumata, Kwiatkowski, Pintore and Prest](https://eprint.iacr.org/2020/1107) put many lattice keys on one shared matrix, in order to encrypt cheaply to several recipients at once.
