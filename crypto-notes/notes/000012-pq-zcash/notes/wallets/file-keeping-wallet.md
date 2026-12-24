# What a wallet gains and risks by keeping state

A shielded payment has to tell its payee about the new note, in an encrypted *memo*. In Zcash today the key exchange for this costs 32 bytes, and with ML-KEM it costs 768 to 1,568. The simplest wallet puts such a ciphertext in every payment, and finds its own payments by trying to decrypt everyone's. This *scanning wallet* is stateless: its files are only a cache, and may be lost or copied. [Tachyon](../../01-tachyon.md), Zcash's proposed next protocol, has a thriftier flow. The payer sends one ciphertext, both sides remember the key, and later payments carry only a short tag that the payee looks up. That makes the wallet *stateful*, since it now relies on its files.

This page asks what that state buys on two of our hash-based ledgers, and what it puts at risk. It summarizes and prices two wallets that follow Tachyon's flow under rules of our own. Both are designs on paper, with small models.

The savings are large. On [the recursive design](../systems/recursive-design.md), which checks sums and signatures inside proofs that anyone can merge, a repeat payment shrinks from 2,272 bytes to 444, before its share of the block's proof. On a chain with ten payments per second, we compute that the wallet reads about 10 MB per day, where a scan reads 200 times as much. It can also give every payer a fresh address. On a variant of [the flat design](../systems/flat-design.md), which has no recursion, a repeat payment in a full block takes about half the bytes, and daily reads fall from over a gigabyte to about 9 MB. On both, the proofs, the proving time and the signatures stay as they were.

These savings are against scanning, and on the recursive design [stateless wallets with channels](#reads) come close to them. State also means a weaker goal than statelessness, and neither of our two wallets meets even that goal in full. Their principle is that what a seed owns is a function of its keys and the chain, and the files only say where to look. But the files are also what stops a wallet from *paying twice*, that is, from settling one debt with two valid payments, so a copied or wiped wallet can do just that. Malware on the payer's computer can hide a payment from its payee, some waits have no bound, and both wallets leak more than we set out to allow.

## How the wallets work

A wallet has two parts. The *device* holds the seed, and signs what the user approves on its screen. The *host* is the untrusted computer that drives the device, makes the proofs and keeps the files. For an account with one owner, all the state is on the host, and the device counts nothing. We call a host *intact* if its files have never been wiped, rolled back or copied.

The full rules are in [the stateful wallet for the recursive design](stateful-light-wallet.md) and [its counterpart for the flat design](../systems/flat-ledger-memos.md). We call them the *recursive wallet* and the *flat wallet*, and start with the first.

### Channels and tags

Suppose that Alice pays Bob every week. Bob gives Alice an address, which holds a KEM public key and four short random-looking strings, its *labels*. Alice's first payment, the *first contact*, carries one of the labels and a ciphertext. The key $K$ that they now share is their *channel*. Alice's later payments, the *repeats*, are numbered 1, 2, 3 and so on. Repeat $m$ has no ciphertext, only a six-byte *tag* hashed from $K$ and $m$.

Bob's host keeps $K$ and the highest number that it has seen. A few times a day it asks a server about the next two tags of each channel, and about the labels that it has not yet seen used. It asks by *private lookup*, a form of private information retrieval, so that the server does not learn which rows of its tables were fetched.

So the files hold channel keys, a counter at each end of each channel, and a count of addresses. Three precautions keep the money from depending on them.

**A repeated counter reuses no pad.** The obvious design would encrypt repeat $m$ under a pad derived from $K$ and $m$. Restore Alice's host from last week's backup, and it would use that pad on a second amount. We derive the pad instead from $K$, the tag and $\psi$, a public value of the new note that consensus keeps unique on a chain. An honest host makes $\psi$ from randomness that hashes the whole payment, so even two clones get the same $\psi$ only by making the same payment. A repeated counter therefore repeats a tag, which links the two payments, but no pad hides two amounts. If both are mined, Bob's host, which asks only for tags that it has not yet seen, finds the later one at an audit (below), or when Alice points it out.

The randomness of the note's commitment is hashed from the same values, the amount and any text for the payee, and Bob accepts a payment only on recomputing that commitment. So the commitment doubles as a MAC. Apart from the text, the memo needs only 16 bytes for each spend or output: a tag, a short check and a masked value.

**The seed recognizes its own addresses.** A label encrypts the index of its address under a key derived from the seed. So with the seed alone, Bob can try every label on the chain, recover the key of each channel that was opened, and then try every number on it. There is no gap limit, or run of unused addresses after which the search gives up. Change is found from the seed too, since the memo entries of a payment's spends carry its value. We call this a *full scan*. It is the last resort, and it needs only a few dozen bytes of each payment.

**A repeat waits for its first contact.** Suppose that a fork removes Alice's first contact, and a repeat is mined anyway. Bob would then own a note under a key that nothing on the chain reveals. But every payment is proved against an *anchor*, a commitment to a recent state of the chain, and its proof is valid only on chains that passed through that state. So an honest host sends a repeat only on an anchor that holds the channel's first contact, or together with that first contact. A fork that removes the one then takes the other with it.

This last argument needs a property that we call **(N)**: if the host proves a payment itself and keeps its randomness secret, then any chain that mines the payment holds an anchor that the host sent for it. In other words, seeing a proved payment is not enough to move it to a chain on which it was never proved. (A delegated prover, or anyone who reads the host's files, can simply prove it again at another anchor.)

For the recursive design, where strangers may merge proofs and move them to newer anchors, (N) is an assumption. For the flat design we prove it on paper, in the random-oracle model, as long as the host's requests to the device stay secret as well as its files (Lemma N of [the flat wallet](../systems/flat-ledger-memos.md)).

### Reading little

Three more rules keep the wallet's reads small.

**Posts.** About once a month the host saves its state, incoming channel keys included, in an encrypted payment to itself. This *post* has a tag that can be computed from the seed, so a restore looks up the latest post and carries on from there.

**History.** A note's *nullifier*, the value that marks it as spent, changes with every *epoch* of 4,096 blocks (3.6 days). To spend an old note, the host must prove that none of its past nullifiers appeared, which takes a path in the sorted Merkle tree of each past epoch. It asks for these paths in the clear, by 24-bit prefixes of the nullifiers mixed with decoys. That shows roughly how many notes it holds and how old they are, but a nullifier that was never shown points to no payment. The exception is a payment that was sent and then dropped, whose nullifiers the network has seen. An intact host fetches those paths by private lookup, unless the user overrides it.

**The tip.** One anchor fixes all earlier notes and the trees of all past epochs, so the wallet need read no block headers. It takes the anchor from its servers, and limits what one of them can do. The recursive wallet also keeps a Merkle tree over short digests of the blocks that it has read, and compares it with the server's at every session, so that a session with a truthful server notices any fork, and any false block that an earlier server showed. A single server's claim may put a fact on the screen, make the wallet reread recent blocks or raise its address counter. A lasting act, such as signing a deadline, needs two servers to agree, and a clock to cap the length of the chain.

The recursive wallet needs new rules on the device, but no change to consensus or to the circuits. The flat wallet needs a ledger with different consensus rules, which we call the flat design *with channel memos* (Section 3 of [its page](../systems/flat-ledger-memos.md)). There validators put a hash of each memo into the note tree beside its note, so that one Merkle path authenticates both. The flat wallet also masks its ciphertexts, which the recursive wallet sends as they are.

## What we ask of a stateful wallet

Files may be wiped, rolled back or copied, payments may be dropped or withheld, and servers may lie. Of a stateless wallet we ask that it [keep no memory that matters](../../goals.md#r39). Of a stateful one we ask less.

- No accident may allow theft or destroy funds, and a resync from the seed and the chain must find whatever honest software paid.
- The payments that the wallet shows as received must be real.
- An intact wallet must not pay twice. Nor must a wiped one, if the user warns it that the debt may already have been paid.
- An intact wallet may leak only a short list of facts, such as a payment's time and fee and whether it is a first contact. The chain must not show how an account is held, for instance whether it is shared.
- No wait may last more than 8,192 blocks, or about a week.

Section 2 of [the recursive wallet](stateful-light-wallet.md) states these requirements as games, and has the list of leaks. It allows three further effects, because Lemmas 10.1 to 10.3 there show that wallets like ours must have them in some measure.

1. If a first contact is withheld, and the payer has no other channel to that payee, the repeat behind it must wait, carry the ciphertext again, or reuse a tag. This holds for wallets that number their payments, take their channel keys from mined first contacts and miss no payment.
2. When more payments arrive than a fixed quota of reads can fetch in time, the server sees the extra reads. This holds for wallets that must find their payments promptly, and that read, in linkable sessions, fewer rows than arrivals could fill. A wallet that downloads a whole public bucket escapes it.
3. A retry of a payment that can still be mined must share an input with it or wait, even when another pending payment has taken those inputs. This is the price of paying once.

We make two more allowances. After a wipe, a payer opens its channels afresh, and a restore shows the servers the dates of the wallet's notes. And a wallet that delegates its proving is promised no privacy for its reads. A repeat that it delegates can be hidden, by a fork deeper than 100 blocks or by two lying servers, until the payer sends the channel's ciphertext again.

## What can go wrong

These are the main faults that we have found. The two wallets' pages list more.

### A malicious host can hide a payment

The host picks a payment's number, and a device with no state cannot know whether the channel was ever opened. So a malicious host can send even Alice's very first payment to Bob as repeat number 7. The note belongs to Bob, but Bob cannot find it. The recursive wallet's device at least shows whether a payment is a first contact, and the flat wallet's does not.

The cure is for Alice to open that channel from an honest host. This needs no files, because a channel is determined by the payer's seed, the address and a few bits that can be searched. Our requirements tolerate this fault, but a wallet that sends a ciphertext every time does not have it.

### Lost or copied files can pay twice

Suppose that a payment seems to have failed, and the user tries again. Before each payment, the host lists all its past sends, and the user names any that were tries at the same debt. The new payment then shares an input with each of them, or waits until that try can no longer be mined. The list keeps every payee, value and text for good, because a list that is stale, or cut down to recent sends, lets even an intact wallet pay twice.

A host that was copied or rolled back without noticing lacks the latest entries, so a second approval there can pay again. Our requirements tolerate that too.

A host that knows it was wiped does better. If the user flags a payment as perhaps made before, the host shows the payments of its own that it has found on the chain. It then either waits for any lost try to expire, which takes 7 to 21 days on the recursive design, or spends all the notes that it tracks, so as to conflict with that try. The flag passes on to every later try that names a flagged one. This still falls short of our requirement. In both wallets the debt can still be paid twice if:

- the lost try was mined before the state that the last post saved, so that the restore passes over it;
- the lost try spent only notes that the restored wallet does not track, because they are small or were missed. Whoever paid such a note can make the wallet miss it, with a short fork that spoils its memo;
- the payee has supplied a new address, so that the lost try is shown with no payee;
- the spending of all notes is split over several payments;
- a fork is deeper than 100 blocks, or the restore starts from a false post.

Statelessness is no complete cure either. A restored scanning wallet can pay twice until its first try expires, and later after a fork, whether real or only shown to it. Appendix I of [the recursive design's specification](../systems/recursive-design-specification.md) gives six ways to make its wallets pay twice on an honest host, and more after lost state.

### Waits, lies and leaks

Behind a withheld payment, a request to the recursive wallet can wait eleven days. Each further withheld payment starts the wait again, unless the user steps in. In the flat wallet, a repeat that is queued behind a payment that dies can wait until the user asks again, and whether an extra rule bounds that wait is Open problem 4.6 of [its page](../systems/flat-ledger-memos.md). In both, a wallet that has been asleep can show a received payment later than our games allow.

Lying servers cannot steal, but they can show a payment that was never mined, hide a spend or leave a payment out. An omission can last until an *audit*, in which the wallet asks for everything again.

Section 10 of [the recursive wallet](stateful-light-wallet.md) lists six leaks of an intact wallet, and one after a loss of files, that go beyond what we allow. For example, a payee can sometimes tell that the same transaction carried another text. What the requests for history show comes on top of these. The flat wallet has a similar list.

Finally, the rules make demands on the user. They need two or three servers, a clock, and 9 to 18 extra approvals per account per year for the posts. They leave many decisions to the user, such as naming an earlier try, overriding a wait or taking a new label. The servers must rebuild their tables for each new tip, and nothing here pays them to do so.

## Costs on the recursive design

### Bytes on chain

Our reference payment has two inputs, a payee and change, and the KEM is ML-KEM-1024. A payment's *body* is all that it leaves on chain, apart from its share of the *block proof*, which covers all the payments in a block. We [compute](../../code/wallets/file-keeping-wallet/chain_bytes.py) these sizes for it.

| Body, in bytes | Scanning wallet | Stateful wallet | Stateful, change folded |
|-|-|-|-|
| Without a memo | 352 | 348 | 284 |
| Repeat | 2,272 | 444 | 348 |
| First contact | 2,272 | 2,076 | 1,980 |
| Mean, with posts | 2,272 | 847 | 751 |

Every payment in this design also makes a *fee note*, which returns the unused part of its fee, so the reference payment has three new notes. *Folding* puts the change into the fee note and leaves two. It keeps the design's cap on fees but gives up its fixed shape of transaction, and the ledger's hiding theorem does not cover it.

The mean takes one payment in five to be a first contact. It also shares out a monthly post of 2.3 kB, which is 77 bytes per payment for someone who sends daily. For a weekly sender it is about 540 bytes, or 180 if the state fits the smallest post, of about 0.8 kB. ML-KEM-768 and ML-KEM-512 would take 480 and 800 bytes off each payment that carries a ciphertext, so that state would save 1.3 or 1.0 kB on a repeat in place of 1.8.

### Reads

Take a chain with ten reference payments per second, and a wallet with one account, 30 channels and twelve notes that syncs three times per day. (The design's relay rules stop a little short of that load, at 500 payments per block, or 6.7 per second.) The private lookups are those of Sections 7 and 8 of [the recursive wallet](stateful-light-wallet.md), and their answers are checked against a digest of the table that the wallet must trust. We [compute their bytes](../../code/wallets/file-keeping-wallet/lookup_cost.py) from the shapes of the tables, and [add up the wallet's reads](../../code/wallets/file-keeping-wallet/light_wallet_reads.py) with truthful servers. On the six lookups of a day with a send, [our prototype's messages](../../code/wallets/file-keeping-wallet/wire_test.out) agree with the model to within 40 bytes each.

After a long sleep or in a restore, the wallet works through a table for each epoch that it has missed. We count [the fewest rounds](../../code/wallets/file-keeping-wallet/README.md) of lookups that its rules allow, which come to 12 MB per epoch after a sleep and 18 MB in a restore. The payments that it finds can call for more rounds, at 2.5 MB each, so those totals are rough.

| Reads, without headers | Scanning wallet | Stateful wallet |
|-|-|-|
| A day | 1,963 MB | 8.7 MB |
| A day with a send | 1,963 MB | 10.2 MB |
| Catching up after a year asleep | 0.7 TB | roughly 1 GB |
| Restore, from a post 16 days old | 0.7 TB per year of chain | roughly 0.1 GB |
| Restore, from a post 40 days old | the same | roughly 0.2 GB |
| Restore, with no post | the same | roughly 2 GB per year of chain |
| Full scan | the same | 15 GB per year of chain |

The stateful wallet's daily figures include the Merkle paths that it needs in order to spend. Its other figures leave out the history of old notes, which for twelve notes takes 104 MB per year. Nearly all of that goes on the private lookups that hide dropped payments, and a wallet that lets those show needs only 2.5 MB.

Block headers would add 1.7 MB per day, making 10.4 MB, or 12.0 with a send. Audits are not counted. In two rounds of the smallest size, one takes about 1 GB per year of chain, and more as the channels' counters grow. So even at the smallest size, auditing each epoch once would add 2.6 MB per day, and auditing the whole chain at each turn of an epoch about 0.3 GB per day for each year of chain. If an attacker fills the blocks with junk, the day's three syncs nearly double, to about 16 MB. The quotas of reads are sized for one send per day. A restore can hide the dates of its notes by reading from every epoch, which adds about 0.1 GB per year of chain. The full scan takes the server's list on trust. To rule out an omission it must also open every transaction's id, down to the part of the memo that holds the tags and labels (the first 256 bytes, in a reference payment), and check it against the headers, which comes to roughly 100 GB per year of chain.

The design's specification has a stateful wallet of its own, the *channel wallet*, with longer memos and a cap on its addresses. Its repeats take 896 bytes. On [the same model of lookups](../../code/wallets/file-keeping-wallet/channel_wallet_reads.py) it [reads 18 MB per day](../systems/daily-reads.md) with headers, against the 10.4 above, and 53 MB if it lets a year's fee notes pile up. A year's history of twelve notes takes 191 MB.

Three stateless wallets also use channels. [The light wallet](seed-chain-payment-recovery.md) takes 2,144 bytes for a first payment and 480 for a later one, and reads 15 MB per day with headers, or [25 MB](../systems/daily-reads.md) on the same model of lookups; [a script](../../code/wallets/file-keeping-wallet/three_wallets.py) sets it beside the scanning and stateful wallets. The later payments of [the two-action wallet](forgetful-wallet-payments.md) and [the fee-note wallet](fee-note-channel.md) take 512 bytes and twice the fee, and on a day with a send these wallets [read 13 and 19 MB](../systems/payment-layer-costs.md#what-five-wallets-write-and-read), unchecked, from one server. The two-action wallet's theorems take the change folded, and then its later payments take 416 bytes and the usual fee, against our 348. Only the fee-note wallet needs no change to the ledger. Under the hypotheses of their theorems, all three keep a payer's malicious host from hiding a payment from its payee. They have waits and leaks of their own. Against 480 or 512 bytes, a repeat of 444 saves 36 or 68, which is less than the 77 that a daily sender's posts add. The light wallet always folds its change, and against its 480 bytes, which include 64 of text, our folded repeat saves 132.

### Addresses, and what stays the same

The scanning wallet tries each of its KEM keys on every payment. It has eight per account, and addresses that share a key can be linked. The stateful wallet has no cap on addresses, and each has its own KEM key. An address takes 1,665 bytes. Each payer should get a fresh one, because labels are sent in the clear, and anyone can link two first contacts that show the same label. That includes a first contact that is sent again on the same channel. Whoever knows an address, or even its hash, can recognize all the first contacts made to it, and the owner's host can link all the owner's addresses.

State does nothing for the proofs. A payment is still relayed with a mergeable proof of 128 kB, and the block proof is still 107 kB. (The design's 81 kB variant has 81 kB and 60 kB.) The device still sends a 29 kB signature, and the host still proves the history of its own notes, so [the times to sign and prove](../systems/build-timings.md) are those of the scanning wallet.

### Beside Tachyon

With short memos, the recursive design's payments are shorter than Tachyon's. A repeat takes 444 bytes, against about 1.0 kB by [our count of Tachyon's fields](../../code/shared/tachyon-sizes/). The difference comes from the ledger and not from the wallet: sums and signatures are checked inside the proof, so they take no room in the body. In exchange the block proof is about 90 kB longer, at 107 kB against 17.7 kB. So how many payments must a block hold before the shorter bodies pay for the longer proof?

To count both sides alike, we give each one proof per block and the same memos and posts, which then cancel. The break-even point is the difference between the proofs, divided by the saving per payment. With three new notes on each side, that is 90 kB over 0.6 kB, or about 150 payments. Counting the fee note on our side only makes it about 220. In the table, Tachyon's bytes include the transaction id that a merged payment keeps, and neither side includes the block proof.

| Payment, without a memo | Our body | Tachyon, merged | Break-even, 128 kB variant | Break-even, 81 kB variant |
|-|-|-|-|-|
| Two inputs, three new notes | 348 bytes | 947 bytes | 150 | 70 |
| Two inputs, two new notes | 284 bytes | 755 bytes | 190 | 90 |
| One input, two new notes | 220 bytes | 563 bytes | 260 | 120 |

At 75 payments per block, or one per second, we [compute](../../code/wallets/file-keeping-wallet/chain_bytes.py) that a mean payment on the 128 kB variant takes 1.35 to 1.7 times Tachyon's bytes, depending on its shape. At 500 per block it takes 0.7 to 0.85 times. The scanning wallet never breaks even against a Tachyon wallet that uses channels, since its body alone is longer than that wallet's mean payment, of about 1.4 kB.

These counts are sensitive, because the saving is a small difference. A tighter encoding of Tachyon's payments would raise every count, and so would larger posts on our side alone. With a weekly sender's posts against a daily sender's, the 128 kB variant breaks even at about 180 payments at best, and at worst never.

A shorter block proof would lower the counts. For the 81 kB variant we have experimental ones, from [a commit-first proof](../short-proofs/commit-first-block-proof.md) of 29 kB down to [a layered proof](../short-proofs/recursive-backend-block-proof.md) of 15 kB, which would break even at 3 to about 30 payments. They rest on [the projected-quotient test](../short-proofs/projected-quotient-testing.md) and on further heuristics. The shortest also needs a wider extraction assumption. Given that and the other hypotheses of the lemma on parties in Section 5.3 of the layered proof's page, supply integrity and spend authority carry over, on chains that span no upgrade and with no concrete bound.

## Costs on the flat design

In the flat design each payment has a single proof, and validators derive its challenges from digests that stay on chain. The table sets the base design, whose wallets scan, beside the variant with channel memos. Unlike the bodies above, these sizes include a payment's share of the block proof, so they depend on how full the block is. The payment has two inputs and two new notes, and the KEM is ML-KEM-768. ML-KEM-1024 would add 480 bytes to each ciphertext, and ML-KEM-512 would save 320.

| | Base design | With channel memos |
|-|-|-|
| Repeat, 910 payments per block | 2,076 (2,038) bytes | 966 (928) bytes |
| First contact, 910 per block | 2,076 (2,038) bytes | 2,131 (2,093) bytes |
| Repeat, 75 per block | 5,103 (3,566) bytes | 3,993 (2,456) bytes |
| A day's reads | 1.2–2.3 GB | 9.0 MB |
| A scan from the seed, on a chain ten years old | 4.5–8.3 TB | 82 GB |

The figures come from Section 8 of [the flat wallet](../systems/flat-ledger-memos.md). Those in parentheses use set W of [the design's variants for quantum attackers](../quantum-proofs/flat-ledger-quantum-variants.md), to which we have only sketched how channel memos carry over. If blocks vary in size around a mean of 910 payments, the repeat's 966 bytes become 1,096. With a daily sender's posts, and one first contact in five, the mean payment in a full block takes 38% less than in the base design.

Reads are again at ten payments per second. The base design's range runs from a wallet that trusts miners, with ML-KEM-768, to one that validates blocks, with ML-KEM-1024. The stateful wallet believes its servers and reads no headers, and its figures leave out audits, which at two rounds take 0.8 GB per year of chain, or about 2 MB for each day of chain. We [compute](../../code/systems/flat-ledger-memos/prices.py) 8.1 MB for three sessions, 0.3 for history and block roots, and 0.6 for checking on its own pending payments. Of the total, 3.4 MB are queries and keys that it uploads. A send adds 1.3 MB, and may force a further session. Its full scan takes 8 GB per year of chain, or 169 GB if it checks what it reads.

Keeping state narrows the gap to Tachyon, though only when blocks are full. Assuming the same 58 bytes of memo, [our script for bytes on chain](../../code/wallets/file-keeping-wallet/chain_bytes.py) puts a merged Tachyon payment with two new notes at 0.83 kB when a block holds 910 payments, and 1.05 kB when it holds 75. A repeat is 1.2 (1.1) times that size at 910, and 3.8 (2.3) times at 75.

Again the proofs gain nothing. A wallet still uploads 644–841 (334–430) kB per payment, proofs do not merge, and the device's 17 kB signature must come before the proof.

Channel memos also have costs of their own. The note tree gets twice the leaves, which caps the chain at 55 payments per second, and validators must sort a set of published values every 1,024 blocks. The wallet can make new proofs of an ordinary approval for only 21 to 43 hours. And the ledger's theorems have to be restated, with weaker recovery and a larger leak. The memo's short fields put terms of 56 and 90 bits into the privacy bound (Theorem B′ of [the flat wallet](../systems/flat-ledger-memos.md)). They come to $2^{-18}$ and $2^{-20}$ on one chain filled to capacity, with up to $2^{32}$ payments prepared per account. The bound is vacuous once an account has prepared $2^{45}$. All of these bounds are classical.

## What is proved

The proofs are on paper, on the two wallets' pages, and parts of the recursive wallet's are also in Lean. They cover classical attackers and accounts with one owner, and they model hashes as ideal. They assume an honest device, an unforgeable signature, a correct KEM, and a user who checks the hash of the payee's address on the device's screen. They also take the assumptions of [the recursive ledger](../systems/recursive-safety-statements.md) or of [the flat one](../systems/flat-ledger-premises.md).

For the recursive design, those assumptions include [extraction](../../07-recursion.md) of a witness from each accepted proof. They also include that nobody finds the design's [simulation trapdoor](../../08-zero-knowledge.md), a hash preimage in the manner of [Feige, Lapidot and Shamir](https://doi.org/10.1137/s0097539792230010). Nobody generates that secret, since its hash is a public constant, but whoever found it could forge proofs. The recursive wallet's theorems leave out public coins, notes made in the clear and changes of format.

| Claim | [Recursive wallet](stateful-light-wallet.md) | [Flat wallet](../systems/flat-ledger-memos.md) |
|-|-|-|
| Whatever the hosts do, a full scan of the true chain finds approved change and first contacts | Theorem 9.3(a) | Theorem A′ |
| It also finds the repeats that honest software sent | Theorem 9.3(b), assuming (N) | Theorem 4.1 |
| If the servers report the true chain, a payment shown as received is real | Theorem 9.5 | Theorem 4.3 |
| A seed's only host, if intact, pays once when the user names every earlier try | Theorem 9.7, assuming (N) | Theorem 4.4 |
| After a noticed wipe, a flagged retry pays once, with exceptions | Theorem 9.7, assuming (N) | Theorem 4.5 |
| An intact wallet hides its keys, amounts and texts, and which rows it looks up | Theorem 10.6, a sketch, assuming (N) | Theorem 5 |

**Finding payments.** Besides change, the first row covers only what the payer's host chose to send as a first contact. The flat wallet's scan needs the account's number as well as the seed, so the owner must check that number on the device and keep it. Its bound multiplies the KEM's failure rate by a factor that grows with accounts and addresses. For $2^{30}$ accounts with as many addresses each, the factor is $2^{108}$, and at FIPS 203's estimate of $2^{-164.8}$ for ML-KEM-768 the term comes to $2^{-56.8}$.

The second row needs the payer's files to be secret, and not written by a malicious host. For the recursive wallet it then holds under any fork. The flat wallet also needs requests to the device to stay secret, a user who overrides no precondition of a payment, and forks to stay above a checkpoint that ships with the software, as it does for paying once. If proving is delegated, both need forks to stay within 100 blocks, and no two servers to lie (or, for the flat wallet, to lag or be silent).

A spend can become visible late even when the servers are truthful, and a small note's spend only at an audit.

**Paying once.** The fourth and fifth rows need files that no attacker reads, and a user who stops on seeing a try mined. If proving is delegated, they can also need the conditions above on forks and servers. The exceptions after a wipe include those listed under "What can go wrong". The theorems have further hypotheses on the restore. For instance, two of three servers must be truthful and up to date, the files must stay unread, and no fork or liar may have made the wallet rewind its reading past the point to which it caught up. The flat wallet's user must also remember any payment approved with a distant deadline.

**Privacy.** Both theorems are for one intact host that delegates nothing, with truthful servers and forks within 100 blocks. Both fix in advance which keys the observers hold. Both need the key from which the wallet's viewing keys derive, and its nullifier keys, to stay undisclosed, and the recursive wallet's needs the same of its change key. The flat wallet's theorem also needs a true clock, and it leaves out lookups of public coins. It covers reads while the user overrides no wait for history, and sends only in calm runs, which have, among other things, no fork, withheld payment or instruction from the user. Amounts and texts rest on the KEM's CCA security and on the proofs hiding their witnesses, which is heuristic for the recursive design. So that ciphertexts do not link first contacts, the recursive wallet assumes that they are pseudorandom. The flat wallet masks them, and assumes that they and the public keys are hard to guess. The reads rest on the private lookups. These use a true digest of each table, and the private information retrieval of [Sabhnani and Wu](https://eprint.iacr.org/2026/1816), under a key-dependent form of Ring-LWE that follows their Definition A.5. What the choice of inputs, the shape of a payment and its timing reveal is listed by going through the rules, and neither theorem treats the list of past sends.

Both bounds keep the advantages against the KEM, the lookups and the hiding of proofs as named terms. The KEM's advantage for a single key is multiplied by keys times channels in the flat wallet, and by a factor of order $J^2$ in the recursive one, for $J$ addresses and channels. There the short fields add $J^22^{-69}+N^22^{-65}$ for $N$ honest first contacts, and $J^22^{-55}$ more once an account passes $2^{18}$ addresses. In these three terms, one factor of each square need only count the addresses of one account, or the first contacts on one label.

The recursive wallet's bound also includes a large term, the probability that a false match in a lookup changes the size of a read. Over a year this probability [adds up to 0.7](../../code/wallets/file-keeping-wallet/false_hits.py), which makes the bound almost vacuous. Reading 0.23 MB more each day would cut it to 0.016. In the flat wallet, which reads spare positions in every session, the corresponding sum is $2^{-14}$.

**Assumption (N).** That no value is created, and that only approved spends pass, does not depend on (N). Nor does the table's first row. A small change would earn part of (N). Claim 11.4 of [the recursive wallet](stateful-light-wallet.md) adds one hash call to the circuit, so that a signature may be bound to an anchor. For a single signer whose signatures stay secret, the statement about anchors then follows from the hiding of proofs and from extraction for the changed circuit. The full assumption also fixes the payment's epoch, which this does not reach.

**Lean.** [A Lean model](../../lean/wallets/stateful-light-wallet/README.md) proves the recursive wallet's claims on what a full scan finds (`find_chg`, `find_own`, `find_first` and `find_pay`) and parts of those on paying once (`once_all` and `once_doubted`). It treats hashes as free terms and the KEM as correct, and it takes the ledger's properties, (N), most of the host's rules and the user's duties as hypotheses. These leave `once_all` little to do beyond showing that the user's list misses no earlier send, and `once_doubted` assumes what was read and listed after a wipe, and does not model split payments. In the same model, chains with one or two payments meet the hypotheses at the wallet's parameters (`real_find`, `real_once` and `real_wipe` state the hypotheses and the conclusions of `find_pay`, `once_all` and `once_doubted` on such chains). Section 13 of [the recursive wallet](stateful-light-wallet.md) describes the model and our toy simulators.

## Appendix. Further options

State alone does not buy a short or fast signature, a single signature for a shared account, or cheap [signing and proving in either order](../../goals.md#r6). [A companion page](wallet-options.md) explores what more can be had, and the section numbers below refer to it.

**A shorter ciphertext** (Section 1). A KEM of our own cuts the ciphertext from 1,568 bytes to 1,280, on the keys of ML-KEM-1024. Its analysis is classical, and bounds its mean failure rate by $2^{-204}$. It needs no state, so the scanning wallet can use it too. That wallet's bodies then come to 1,984 bytes and its daily reads to 1.7 GB, while scanning takes about 15% longer.

**Shared accounts** (Section 2). On the recursive design, stateless wallets can [set up a shared account on chain](paying-once.md), by a payment that takes about two hours to become final. With state, up to 16 members can do it off chain, by comparing one hash. Each member then keeps the list of all their keys in a store, such as a card, that no host can touch. Losing all those copies and one seed destroys the funds. Every member sees the account's activity, and at some thresholds a malicious host that collects the signatures can have a debt paid twice. Apart from timing, such an account looks like any other to outsiders, if its members and host are honest, nobody else sees the setup, the list of keys, the devices' screens, stores and messages or the hosts' files, proving is not delegated, no input is a public coin and the proofs hide their witnesses (Theorem 2.5 there), and whether it pays once is open. On a variant of the flat design without channel memos, which the ledger must choose at genesis, quorums of up to five can post their approvals on chain (Theorem 2.4), at one extra payment for each approval but one.

**Either order** (Section 3). If the device certifies a stock of keys beforehand, a single signer's host can finish its proof before the approval. The time saved is 0.76 s, though by our estimate the extra key and the refills cost at least 0.5 s. Hash-based keys add 17 kB to every relayed payment.

**Payments with no signature** (Section 4). Under a few conditions, a protocol that lets the user pay anyone, and that stops theft even when the payer's and payee's hosts collude, is a signature scheme (Lemma 4.1). For a payee fixed in advance, we sketch approval by a token of 416 bytes.

**Checked tips** (Section 6). A wallet can check its servers' tip against all the headers since its software's release. Given a new field in the header, it can sample them instead, for 0.43 MB per day in place of 1.7, with weaker bounds. Both are analyzed in an ideal model of mining, and neither catches an omitted payment.
