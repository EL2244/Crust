# Four stateless wallets for the prime design, and what each gives up

A seed is backed up once. A wallet's files change with every payment, and they get lost, restored from old backups and copied to a second machine. So we would like a *stateless* wallet, one whose files are only a cache. Can such a wallet still find its payments cheaply and privately?

An ML-KEM ciphertext takes 768 to 1,568 bytes, so it pays to send just one, at first contact. That sets up a *channel* from payer to payee. Each later payment bears a short *tag*, derived from the channel's key, which the payee can look up. But a payer that has lost its files may not know which tags it has used, and a tag used twice links two payments. The simple alternative is to put a ciphertext in every payment, and have every wallet try to decrypt them all.

We explore this trade with four sketches of wallets for the [prime design](../systems/prime-design.md), a ledger that keeps the layout of [Tachyon](../../01-tachyon.md) on hash-based recursive proofs. Two of them look up tags. On a chain with ten payments per second, [we estimate](../../code/wallets/prime-wallets/costs.py) that they read 16 and 18 MB per day to find their payments, but both link payments after a loss. The third scans, and reads about 2 GB per day with ML-KEM-1024. The fourth leaves the scan to a server, which it has to trust.

We judge the four by a game for wallets that lose state, with one level for funds and a stricter one for privacy. None is shown to meet either level. Three of them lose at the strict level, by attacks that we give. For the scanning wallet the question is open if all accounts of its seed have a single signer, and with a shared account beside them it loses at both levels. A birthday bound, proved in Lean, explains some of the trouble with tags. It is far from ruling out a wallet that is stateless, private and *light*, by which we mean that it reads a tenth of what a scan does, or about 200 MB per day at ten payments per second. Whether there is such a wallet is the main question that we leave open. [Our lower bounds for stateless wallets](memoryless-wallet-barriers.md) rule out some classes of them.

## What we ask of a wallet

A wallet has two halves. The *device* holds the seed, and signs a payment on the user's *approval*. The *host* is the untrusted computer that drives the device, keeps the files and talks to servers.

In our *wallet game* (Appendix D), the attacker causes the accidents. It wipes files, brings back old ones, runs clones side by side and forks the chain up to 99 blocks deep. It makes servers lie, and it may have controlled the host in the past. The game has two levels.

- At the **funds level**, nothing is stolen or made unspendable, no approval takes effect twice, and the wallet works no harder than a scan would, even if the attacker reads the files. Nor is any note *stranded*, left on chain where the wallet cannot find it.
- At the **strict level**, accidents also reveal no new links, whether to readers of the chain or the mempool, to holders of an address, to peers or to servers. A few links are excused, such as the inputs that a retry shares with the first try.

Both levels ask less than [our goals for stateless wallets](../../goals.md#r39). They excuse addresses that share a key, and the loss of outputs that a malicious host built. They let servers see the ranges read, which served or pending transactions are the wallet's, its real inputs, and links between its sessions. They leave out the transparent pool, upgrades, and a user who approves a payment again after a loss or a lie. They also ignore *dust*, an amount of at most 5,000 *base units*, the ledger's smallest denomination, that another party sends or that one approval loses in all. And they let a wallet refuse a payment whose fee would eat the notes that fund it.

## The four wallets

### The counter wallet

The first idea is to number the payments on a channel, and to keep the count on the chain instead of in a file. The ciphertext of the first payment is determined by the payer's seed and the payee's address, so a wiped payer can derive the channel's key again. The tag of a repeat payment is an 8-byte PRF of its number under that key. Both ends can then recount the channel from the chain. The payee has no key until the first payment is mined, so a payment behind it must wait or carry the same ciphertext again.

Suppose that the chain shows Alice's payments to Bob up to number 7. Her next is number 8, or 9 if she has already seen 8 used. Bob looks up both tags, and goes on watching an earlier number until any approval that could bear it has expired.

The chain cannot tell Alice about payments that have not reached it. Let her laptop send number 8, and let her phone, a copy of the same wallet, pay Bob from other notes before the first payment lands. The phone uses 8 too. Both payments are mined, and everyone can see that they belong to one channel. So the wallet misses the strict level.

It misses the funds level too. Wipe Alice's files, and let her server leave out the tags 4 and 5 while she recounts. She stops at 3, and sends her next payment as number 4. The payment is valid, since the ledger does not read tags. Bob stopped watching 4 long ago, so the note is stranded. To be safe he would have to ask for every number that a channel has ever used, in every table, for life.

### The burst-leak wallet

A ledger already has a way to stop two copies from doing the same thing: a note can be spent only once. So in the second wallet, each payment on a channel creates a note of zero value, and the next payment spends it. Every *action*, a spend or an output, publishes a 32-byte value $\mathsf{rk}$. The $\mathsf{rk}$ of this spend serves as the tag, since the payee can compute it in advance. A first payment has no zero note to spend. In that place it puts a second zero output, whose $\mathsf{rk}$ is determined by the seed and the address, after checking that the chain does not show that value already.

Now a payer that is lied to about its channel spends a zero note that is already spent, or was never made, and the ledger refuses the payment. If the server hides the first payment itself, the payer sends another first payment, and the payee watches every channel that a first payment opens. That stops the attack on the counter wallet's funds. We know of no other for this wallet, provided that it recovers from failed lookups (Appendix B), and whether it meets the funds level is open.

It does miss the strict level. Alice's laptop and phone try to spend the same zero note, and at most one of their payments lands. But the link has only moved to the mempool. Whoever sees both rivals there knows that they go to one payee. In the same way, a payment that expires unmined is linked to the next one for that payee, however much later it comes. And a burst of payments to one payee must go one at a time, even if no file is lost.

The two extra actions have a price too. Paying one payee from $i$ notes takes $i+4$ actions and $i+2$ fee units, so a lone note worth up to three units is eaten by its fee, against two units in the other wallets. A second payee brings the count to at least eight actions, so a smaller count shows the number of inputs.

Proving costs more as well, by an amount that we do not price. The zero note must be proved unspent, like any other, over the chain since the last payment to that payee. And every payment has at least five actions, more than the four that [one recursive step](../systems/prime-design.md#appendix-f-steps-and-throughput) proves, though with one signer and up to 15 actions all but one step can run before approval.

These two are the *lookup wallets*. Neither can look up a first payment, since the payee has no channel key yet. Each reads a list with a short entry for every first contact, and tests these entries in place of the ciphertexts. So part of its cost is still linear in the chain's traffic, and anyone who holds the address can recognize its first contacts too. Both wallets find their own payments, and so their change, by looking up the nullifiers that mark their notes as spent. Both also depend on where a restore starts. A scan that starts too late misses the earlier payments, but a lookup wallet misses the later ones too, on every channel that was opened before its start.

### The scanning wallet

The third wallet has no channels to lose. Each payment has a fresh ML-KEM ciphertext for every payee, and the wallet downloads all payments and tries to decrypt them. An account has eight KEM keys, and each new address draws one of them at random. The wallet therefore need not remember which addresses it has issued, but two of its addresses share a key, and so are linked, with probability 1/8. More keys would mean more trial decryptions.

A payment's ciphertexts and encrypted data make up its *memo*. The device rebuilds each payee's part of the memo before it signs, to keep a host from slipping in one that the payee cannot open. This needs ML-KEM's encapsulation in the firmware, where the recursive design's similar check [takes](../../code/systems/recursive-design-specification/firmware.out) under 2 million cycles per payee, and it rules out joint payments. The rules are in the section "Memo standard" of [the device specification](../systems/prime-device-spec.md), whose Proposition 1 shows that a scan finds the notes of a memo that a device has checked: the payer's own notes of nonzero value, and those at addresses issued by the rules, given witnesses for the proofs, and barring a hash collision, a hash output of zero or a failed decapsulation.

For privacy the rules assume that ML-KEM is key-private, meaning that a ciphertext does not show which key it was made for. In the game senders learn whether a wallet credits what they send, so this must hold under chosen ciphertexts, and for many keys and payments at once. [Maram and Xagawa](https://eprint.iacr.org/2022/1696) prove it for Kyber, before the changes that gave ML-KEM, with one challenge and quantum oracle queries. Lemma X in Appendix D of [the standard-parts design](../systems/standard-parts-design.md) brings ML-KEM-1024 under [Xagawa's](https://eprint.iacr.org/2021/1323) theorems on a stronger notion, in games with one key.

This wallet aims at the strict level, for seeds whose accounts all have a single signer. We take a restore to save the keys of all accounts in one write, since a file that is short of an account strands its notes. We then know of no attack on such a seed at either level, and a proof is an open problem.

A seed that also has a place in a shared account misses the funds level. By rule 9 of the standard, an output of at most 5,000 base units is credited only if its account approved the transaction, or another account of the seed did and both are single. So let a shared account pay two such outputs to the single account of a member who approves. Together they exceed dust, and they are never credited. Under the wallet's fee cap with ML-KEM-768, [one approval can make 59 of them](../../code/systems/prime-design/figures.py), or 295,000 base units.

The wallet also gives up the goal that [spends and outputs look alike](../../goals.md#r14), though the game excuses this. A memo for $n$ actions has $\max(1,n-5)$ ciphertexts, so a payment to two payees is padded to seven actions. A payment with fewer than seven therefore has one payee, change and $n-2$ inputs.

### Server scanning

The fourth wallet sends the same payments as the third, but hands its decryption keys to a server. The server tries every ciphertext, and the wallet fetches what it finds.

The server learns every arrival, forever, since the keys cannot be revoked. They test payments that the wallet has not yet been served, so it misses the strict level. Funds depend on the server too. Even with intact files, the wallet cannot tell whether it has dropped a payment, short of scanning for itself. The game never takes a server that holds the wallet's secrets to be honest, so a dropped payment is a stranded note, and the wallet misses the funds level as well.

## What they cost

We price a payment with two inputs, one payee, change and a 16-byte text. The yardstick is the *baseline wallet*, our model of Tachyon's delivery flow on this ledger. It keeps files, sends one ciphertext per channel, and finds later payments by private lookup. [One script](../../code/wallets/prime-wallets/README.md) gives the figures of this section, and Appendix B lists its inputs.

| With ML-KEM-1024 | Repeat payment, bytes | First payment, bytes | Address, bytes | Fee units | Payments per second |
| --- | --- | --- | --- | --- | --- |
| Baseline | 531 | 2,099 | 1,600 | 2 | 24.9 |
| Counter | 566 | 2,242 | 1,620 | 2 | 24.3 |
| Burst-leak | 730 | 2,531 | 1,767 | 4 | 19.5 |
| Scanning, at home or by a server | 2,175 | 2,175 | 1,616 | 2 | 11.3 |

The byte counts are for a payment's body and memo. They leave out proofs, and the [22 bytes](../../code/systems/prime-design-rules/bytes.out) of a transaction that lie outside its bundle. Fees follow the rule assumed in Appendix C of [the prime design](../systems/prime-design.md), here two units fewer than the number of actions. The last column is what fits in a 2 MB block every 75 seconds, with those bytes counted, if one payment in five is a first contact and proofs are fully merged. One proof of 107 kB then covers up to [8,191 published values](../../conventions.md#working-values), which makes 910 payments of four actions or 630 of six, and it takes 32 bytes to list each payment beside its proof.

ML-KEM-768 takes 480 bytes off each payment that has a ciphertext, and 384 off each address. ML-KEM-512 takes off 800 and 768. A scanning payment is then 1,695 or 1,375 bytes, and the chain carries 13.6 or 16.7 of them per second.

On chain, then, a repeat payment is 37% longer than the baseline's in the burst-leak wallet, and about four times as long in the scanning wallet with ML-KEM-1024. The differences in what a wallet must download are much larger.

| Wallet | MB per day, at one payment per second | MB per day, at ten | GB to read a year of chain, at ten |
| --- | --- | --- | --- |
| Baseline | 6.5 | 12 | 0.9 |
| Counter | 6.9 | 16 | 2.2 |
| Burst-leak | 5.9 | 18 | 4.5 |
| Scanning, ML-KEM-512 | 119 | 1,188 | 434 |
| Scanning, ML-KEM-768 | 146 | 1,464 | 535 |
| Scanning, ML-KEM-1024 | 188 | 1,879 | 686 |
| Server scanning | 34 | 340 | 124 |
| Server scanning, and services see spends | 1.6 | 16 | 6.0 |

The last column is a restore from the seed, except for the baseline wallet, which needs the keys in its files. A busier counter wallet reads more (Appendix B). Block headers add 1.7 MB per day to every row. The scanning rows are the size of a payment times the number of payments. The first three rows are estimates, from the model of private lookup in [our study of stateful wallets](file-keeping-wallet.md), whose wallet trusts a digest of the server's table. They count only the finding of payments. Unless a server supplies it, the evidence that old notes are unspent adds 249 MB per day at ten payments per second, or 359 MB with the burst-leak wallet's six actions per payment. A server that supplies it sees which notes it is asked about, and can link the wallet's sessions. A scanning wallet has read that data already.

The last two rows show how much hangs on our choice to count servers as observers. A wallet that hands over its decryption keys still reads 340 MB per day to track its own notes. If it also lets services see its spends, it reads about as little as a lookup wallet, and adds no link on chain. It must then trust every answer that it gets.

Real traffic also has larger payments. Take a *mixed load* in which 8% of the payments have three payees and 2% sweep twenty notes. With ML-KEM-1024 a payment then averages 3.0 kB, a scan at ten payments per second reads 2.6 GB per day, and 2 MB blocks carry only 8.1 payments per second. With ML-KEM-768 the scan reads 2.0 GB.

A scan costs more in bytes than in time. [Our trial decapsulation](../delivery/trial-decapsulation.md) tries ML-KEM-1024 ciphertexts in batches, at 6.7 µs each for all eight keys. At ten payments per second, that makes 6 core-seconds per day for one account. A server that scans for a million wallets would occupy 67 cores at that speed, or 330 if it decapsulated key by key with the fastest library timed there.

The 6.7 µs were measured with AVX2 on the recursive design's memo, whose entries differ from these. Plain C takes nine times as long. The mixed load has 1.48 ciphertexts per payment, counting those that only pad a memo, and the times grow in proportion. All these times leave out the wallet's check of each block against its header, and its sort of the values published in each 3.6 days, which [takes](../systems/prime-design.md#costs) 1 core-second and 0.84 GiB at ten payments per second.

## What none of them prevents

A wallet that has forgotten a pending payment may ask its user to approve it again. If the two payments spend different notes, both are valid, and the debt is *paid twice*. Our four wallets limit the danger by making an approval expire after 40 blocks, or 50 minutes. Until then, a lost approval and its replacement can both land.

A fork can stretch that window, by reviving the lost payment below its expiry. The replacement is proved against the state of the chain ten blocks below the tip, so it survives the fork if it was made fewer than 50 blocks after the first approval. A later one survives in two cases. Whoever proved it may have kept the approval, and prove it again on the new branch. (That nobody else can move it there is [an assumption](file-keeping-wallet.md).) Or the blocks between the fork and that state may hold no payments, since within an *epoch*, a period of 4,096 blocks or 3.6 days, the state does not change over such blocks. A fork of 99 blocks then stretches the window to 139.

A false report of the chain's tip stretches it further, because the 40 blocks count from the tip that the wallet is shown. A server can add empty blocks to the true chain, as far as the end of the current epoch. The lost payment is then valid on the true chain until 40 blocks after the false tip. A malicious host can set any date. The device shows the last height, and only a user who checks it against another source will notice. And a user who approves again on the strength of an old file or a false view of the chain can pay twice at any time. [Our study of paying once](paying-once.md) takes up this problem.

All four serve single payers, and have no viewing keys or disclosure of payments. Appendix C lists the features of the ledger that they give up. They rely on [the device's rules](../systems/prime-device-spec.md) against theft, among them that the members of a shared account compare their seats at setup and that all builds of the signer agree, and they depart from several of that page's duties for owners and hosts. Its limits of the memo standard include faults that the game does not count, such as a member's refusal or silence, which locks a shared payment's inputs for 40 blocks.

## Open questions

**Is there a light wallet at the strict level?** We would allow it about 200 MB and a few core-minutes per day, at ten payments per second. With fast trial decryption the scanning wallet has time to spare, but even with ML-KEM-512 it reads about six times too much. Our lower bounds leave room for such a wallet, and Appendix E goes through the routes that might lead to it.

**Must every payment be as long as a ciphertext?** We ask this of a wallet at the strict level that anyone can pay, with no help from the payee. Both of our attempts at short repeat payments create links. The bound in Appendix A points the same way, since two copies that pick among $n$ tags collide with probability at least $1/n$, but it does not settle the question.

**Can addresses stop sharing keys,** without a trial decryption for each address? [Our oracle bounds for issuing addresses without state](../delivery/blind-address-issue.md) suggest that black-box constructions cannot do it. [Our diversified KEM](../delivery/diversified-kem.md) gives one key any number of addresses, and how a wallet on it fares in the game is open.

## Appendix A. A birthday bound on tags

Could a cleverer choice of tags keep Alice's laptop and phone apart? Suppose that Bob watches two tags, and that each copy picks one at random. They collide half the time, and no other way of picking one does better, since the copies know the same things and cannot coordinate. If Bob watches $n$ tags, they collide with probability at least $1/n$.

A collision need not give anything away. If every payment on the chain bears the same tag, then sharing it means nothing, but Bob is back to scanning. The theorem below relates the two cases: either strangers' payments bear Bob's tags too, or the tags show something about who is paying or being paid.

**The model.** A payment is one transaction, sent with no help from the payee, and it bears a set of public tags. Copies of the payer have the same seed, file and view of the chain. They do not see each other. Each has its own randomness, and draws its request independently from the same distribution. All random choices are uniform on finite sets, and the *shared state* consists of everything but the copies' own draws, including the payee's keys and randomness.

The payee asks for tags, adaptively, and is handed the transactions that bear them. It may read other data too, such as block headers, a digest of the server's table and paths, all of which change when a transaction lands. Its *watch list* $L$ is the set of all tags that it ever asks for on the *idle chain*, the one on which the payment never lands. A transaction is *found* if adding it alone to the idle chain gives a valid chain and changes the payee's output, while the other data do not *steer* the payee. That is, up to and including the first request that is answered differently, the payee asks for the same tags at the same times as on the idle chain, and reads other data at the same steps. If no request is answered differently, its output is the same. Take the output to be the payments that the payee credits, without the tip or the paths. Then checks that honest answers always pass do not steer the payee, while a scan of whole blocks is steered by the payments that it finds.

Let $s$ be the probability that a copy's transaction is found, and let $n>0$ bound the expected size of $L$.

**Theorem 1 (tag collisions).**

(a) With probability at least $s^2/n$, the transactions of two copies are both found and share a tag of $L$.

(b) Suppose that $L$ never has more than $n$ tags. In any collection of pending transactions, each of which is found, at most $n$ share no tag of $L$ with another.

For the other two parts, a transaction bears at most $l$ tags. There are two payees, one of which is drawn uniformly. The copies' seed, file and view, and the distribution of their requests to either payee, do not depend on the draw. An *advantage* is a difference of acceptance probabilities. Now $L$ is the drawn payee's watch list, $s$ refers to payments to that payee, and all expectations include the draw.

(c) Let a copy's payment to the *other* payee bear at most $\rho\le s$ tags of $L$ in expectation. Then a test that needs no key distinguishes two copies that both pay the drawn payee from two that pay one payee each, with advantage at least $(s-\rho)^2/(nl)$.

(d) ("Scan or show.") Let a stranger's transaction bear at most $r$ tags of $L$ in expectation. Suppose that the test of (c) has advantage at most $\varepsilon_U$. Suppose also that the drawn payee, knowing $L$, distinguishes the payer's payment to the other payee from the stranger's transaction with advantage at most $\varepsilon_N$. Then

```math
r\ \ge\ s-\sqrt{nl\,\varepsilon_U}-l\,\varepsilon_N .
```

*Proof.* A found transaction bears a tag of $L$. Otherwise the payee, not being steered, would ask for the same tags as on the idle chain, get the same answers and give the same output. Assign one such tag to each found transaction. Part (b) is now the pigeonhole principle.

For (a), fix the shared state, and let $p_t$ be the probability that a copy's transaction is found and is assigned the tag $t$. The copies are independent, so they are assigned the same tag with probability $\sum_t p_t^2\ge(\sum_t p_t)^2/\lvert L\rvert$. Averaging over the shared state, with the Cauchy–Schwarz inequality again, gives $s^2/n$.

For (c), the test counts the tags that the two transactions have in common, and accepts with probability equal to that count divided by $l$. Fix the shared state, apart from the draw of the payee. Let $p_t$ and $q_t$ now be the probabilities that a payment to the first and to the second payee bears $t$. The expected count is $\frac12\sum_t(p_t^2+q_t^2)$ if both copies pay the drawn payee, and $\sum_t p_tq_t$ if they pay one each. So the advantage is $\Delta/l$, where

```math
\Delta=\mathbb{E}\Big[\tfrac12\sum_t(p_t-q_t)^2\Big].
```

Let $u_t$ and $v_t$ indicate whether $t$ is on the first and on the second payee's list. In expectation, a payment to the drawn payee bears at least $s$ tags of $L$, and a payment to the other at most $\rho$. Hence $\mathbb{E}[\frac12\sum_t(u_t-v_t)(p_t-q_t)]\ge s-\rho$. Since $\mathbb{E}[\frac12\sum_t(u_t-v_t)^2]\le n$, Cauchy–Schwarz gives $n\Delta\ge(s-\rho)^2$.

For (d), the payee counts a transaction's tags in $L$, up to $l$, and accepts in the same way. Its advantage is at most $\varepsilon_N$, so we may take $\rho=r+l\varepsilon_N$. If $\rho\ge s$ there is nothing to prove, and otherwise (c) gives $`(s-\rho)^2\le nl\,\varepsilon_U`$. ∎

The four parts are proved [in Lean](../../lean/wallets/prime-wallets/README.md), in this model, as `one_view`, `few_apart`, `shows` and `scan_or_show`, and examples there meet each with equality. A payee there that checks every answer against a digest finds exactly the transactions that bear a tag it asks for (`checked_look`). Part (d) counts tags. To turn them into reads, consider a new transaction that is added alone to the idle chain, and let the payee ask for $r'$ of its tags in expectation while it can be looked up. It is handed to the payee, or steers the payee through other data, with probability at least $r'/l$ (`served_steady`). If it can be looked up at all times, then $r'$ counts all its tags in $L$, as $r$ does. Copies without randomness may collide merely by sending the same transaction, which links nothing. The file has variants of (a), (c) and (d) that allow for this.

**What the theorem leaves open.** The bound is weak, and despite the name of (d) it forces no full scan. The number $n$ counts the tags of a whole lifetime, so $1/(nl)$ is small, though far above the $2^{-64}$ that the game leaves to luck. Ten years of the counter wallet's syncs (Appendix B) [ask for](../../code/wallets/prime-wallets/costs.out) about $2.8\cdot10^6$ values, and its payments of four actions have $l=10$ entries in the index. So $1/(nl)$ is about $2^{-25}$, and with both advantages at $2^{-64}$ part (d) gives $r\ge s-2^{-19}$.

The room lies elsewhere. By the remark above, it suffices to hand the payee a share $r/l$ of strangers' transactions, roughly a tenth at $l=10$, or to steer the payee by other data. Because the counter wallet's tables drop a transaction after 1,024 blocks, $r'$ can be much smaller than $r$, in which case the remark requires even less. A public list that everyone reads whole counts as one tag, borne by all of its entries, and payments found through it satisfy the theorem for free, however short the entries are. Both lookup wallets find first contacts in that way. The links that we report for them come from their own rules, rather than from this theorem.

The model also covers only lookup by equal tags. It leaves out tables that mix transactions together, reads by position, servers that hold keys, and tags that are related algebraically. It leaves out payers who contact the payee or use several transactions, and copies that share a store or a signer that counts. [Our lower bounds for stateless copies](memoryless-wallet-copies.md) treat some of these cases, and Theorems 2 and 3(c) there are the nearest relatives of this one.

## Appendix B. Behind the tables

### What each wallet reveals

| Wallet | With its files intact | Added by lost, old or cloned files |
| --- | --- | --- |
| Counter | First contacts show by their length, and those to one address are linked. A payee can link a payer's payments, and servers can link a wallet's sessions. Payments wait behind a first contact or repeat it, and one that is held back can land twice | The same tag, or the same first contact, appears twice on chain |
| Burst-leak | First contacts show, each with one of the address's four labels. Holders of the address recognize them, and a repeated label links them for everyone. Payees and servers as for the counter wallet. The number of actions, below eight, shows the number of inputs. Only one payment per payee is in flight, so bursts show by their waits | Rival payments cancel each other, so one of them comes late, and the mempool shows that they have one payee. A first contact can be made twice, which shows on chain |
| Scanning | The number of actions, which below seven shows the number of inputs. Addresses share eight keys, and the ranges read link a wallet's sessions | Rival payments can share inputs, which the game excuses |
| Server scanning | As for scanning, and the server learns every arrival | As for scanning |

We have not proved the table complete. A scanning server also learns who pays whom among its users, and it reads the amount and the text of payments to any address that it holds. It cannot read them at other addresses, though what it has read of a payer's receipts can bound the amount.

None of the four passes [our privacy game for ledgers](../zero-knowledge/privacy-game.md), which excuses neither first contacts that show nor addresses that share a key.

### Sizes

A body with $n$ actions and no memo has $83+96n$ bytes, and publishes $2n+1$ words of 32 bytes for its notes. The scanning wallet's memo is that of the device specification. The other sizes are the allowances of our sketches.

**Baseline.** An address holds a payment key and an ML-KEM key. A memo has 64 bytes, and a first payment adds the ciphertext.

**Counter.** An address holds a payment key, a random 16-byte index, an ML-KEM key derived from the seed and that index, and a 4-byte check. A memo has a 27-byte head and a 36-byte entry for each action beyond two, with at least one entry. A first payment adds the ciphertext and 108 bytes. Among them are the index and the check, which are its entry in the list of first contacts.

**Burst-leak.** An address holds a payment key, an ML-KEM key derived from the seed and a random index, four 37-byte labels, and 19 bytes for the index and a date. A memo has 71 bytes. A first payment adds the ciphertext, 229 bytes that include one of the labels, and a 4-byte mark. Its entry in the list has 41 bytes: part of the label, a nonce and the mark, by which the payee recognizes its own.

### Reads

A lookup wallet has 30 peers and twelve notes, and syncs three times per day on tables that cover 1,024 blocks. One table indexes every tag and word, at 12 bytes an entry. The wallet asks it twice, for the next tags of each peer and the nullifiers of its notes, padded to a power of two. It then fetches two first payments and four others, with their paths to a header. An entry keeps 8 bytes of its value, and a payer can make two such values collide. So the table lists every payment that bears one, and the wallet must read them all. The baseline wallet also asks for 32 labels of open addresses, where the other two read their lists, of 3.5 and 7.1 MB per day at ten payments per second. The lists grow with the load, to 17 and 35 GB at [50,000 per second](../../goals.md#r32).

To read a year, a wallet works through one set of tables per epoch. A round on a set fetches two first payments and eight others. We suppose that no peer pays more than four times in an epoch. The burst-leak wallet then needs four rounds on each set, since it learns a tag only from the payment before, and we give the others one. One round is too few for a wallet that spends its change again within the epoch, since it learns each change note only from the payment that made it. In the same model the counter wallet's year, 2.2 GB in the table, takes 3.3 GB with four rounds, 2.7 GB with 64 fetches in place of eight, and 5.2 GB with both.

Reads grow with the number of peers. With 365 of them, the baseline, counter and burst-leak wallets read 55, 58 and 48 MB per day at ten payments per second. Anyone who holds an address can add peers by junk first contacts, until the wallet does better to read whole blocks.

The priced lookups fail by chance more often than the game allows. For values that fall at random, each bucket of the index overflows with probability about $2^{-28}$, and an honest reply is rejected at [an estimated rate](../sets/pruned-epoch-nonspend.md) of up to $2^{-22}$. To meet the funds level, a wallet has to notice each such failure, and ask again or, after an overflow, read the table whole. That adds little on average, though the extra read shows. But an overflow can be forced. A payer who repeats a counter wallet's tag, or aims values at one bucket under a known hash, overflows it with at most 200 entries. Unless the server then enlarges the table for everyone, a wallet that asks there reads the whole index, which is 92 MB at ten payments per second, or 175 MB for the burst-leak wallet.

With server scanning, the wallet reads 393 bytes of each payment: the nine words, the 33-byte head of the memo, the transaction's id, the word that binds the fee note, and the fee. If services may see its spends, it reads only the 19 bytes of nonce and mark by which it recognizes its own payments, and asks for the rest in the clear.

## Appendix C. Features given up

All four wallets make one version of each approval, at one fee, valid for 40 blocks. So they give up [proving again without a new signature](../../goals.md#r7) and [raising the fee after signing](../../goals.md#r8), which the ledger offers. Their devices check the memo, which gives up [a memo that the device need not read](../../goals.md#r22). For the lookup wallets that check is a sketch: the device rebuilds the memo, and any zero notes, from the memo's nonce, and shows every payee. Whether a wallet without files must make these choices is open.

The lookup wallets keep [one ciphertext per channel](../../goals.md#r35), and [find repeat payments without a scan](../../goals.md#r28). Each of their addresses has a key of its own, though its first contacts show a value from the address. The scanning wallets give up the first two, and their addresses share keys, against the goals of [fresh](../../goals.md#r20) and [unlinkable](../../goals.md#r41) addresses.

## Appendix D. The wallet game

The attacker plays against honest wallets for as long as it likes, causing accidents as it goes. Then it must let things run fairly, and we look at what the wallets can recover. The game is stated in prose, to the precision that the verdicts above need. An *address* is the whole string that is handed out. A *version* is one proved instance of an approved payment, with its fee and its *anchor*, the state of the chain against which it is proved.

### Parties and moves

**Declarations.** Before the game, the wallet declares:

- the depth $d\le 99$ at which it counts a note as its own, or *credits* it;
- the life $X$ of an approval, in blocks, which neither level bounds;
- a gap $G\ge 10$ of unpaid addresses, and a cap $N\ge 50$ on inputs;
- a wait $W$ of at most an epoch, which depends only on the heights of the tip and of the inputs, a wait $w$ after a restore, and a lag $Y$, with $w+Y$ at most two epochs and 100 blocks;
- its rules for picking inputs, for the fee, anchor and deadline, for refusing a request, and for the shape of a transaction;
- a leak $L_0$, which is what it reveals even without accidents.

**The world.** Blocks form a tree under the ledger's validity rule. The attacker mines and orders them. It holds every version that a wallet has released, sees all servers, and knows the secrets of every third party. A party has a seed, a *birthday* at least 100 blocks before its first address or payment, a number of accounts, a device and files, and its *peers* are the parties that pay it or that it pays. The device has the seed, a screen and memory for one request, and may sign any number of times. A *file* is everything that a host keeps between sessions, or that a service, registry or store keeps for the seed to read back. Saves are atomic, randomness is fresh, and no block passes during a session.

**Algorithms.** *Issue* gives an address. *Pay* takes a request (an account, and addresses with amounts and texts) and gives versions of it, and *Retry* tries a request again. *Sync* reports "done" at the served tip, with the wallet's credits. *Restore* is a Sync that has been told that its file is lost or old. The user supplies only the seed, the birthday, the number of accounts, the backup that each shared account makes of its members at setup, the calls and authentic addresses. A Restore may be given an earlier birthday, or a larger number of accounts, which then count as the party's own. The user gives one approval for each Pay or Retry whose screen shows the payees, the amounts and the fee cap. The user also grants any posts of state on chain, and any further approvals or exports, that the wallet declares before the game.

**Accidents.** *Load* starts a session from any file that was ever saved, or from none, and clones may race each other. The wallet is told if its file is empty, and otherwise need not be. *Hold* leaves a valid version out of the next block. *Reorg* moves to a longer branch, with a fork of depth at most 99. *Lie* makes a server, or a store, omit data, lag or forge. *Cut* ends a session and loses its memory.

**Malicious parties.** Payers, payees, holders of addresses, provers and services are malicious. They may land any valid transaction, and they learn whether a fair Sync credits it. *Host* puts a malicious host beside the honest device. Lie and Host *taint* a session, and all sessions that start from its files, until a Restore. An *honest* session runs honest code and is free of Host, though it may have been lied to.

**The fair end.** In the last phase, each held version either lands before the first session or lands only if it is sent again. Wallets are told of taints. Hosts, provers and servers are honest, except servers that have been handed a secret of the seed. Contacts answer, and there are no reorganizations. One copy acts in each block, and a valid transaction lands in the next. A *fair* session is one in this phase.

### The funds level

The attacker also reads the files. It wins in any of the following ways.

- **Theft.** Value leaves a seed beyond what an approval's payees, amounts and fee cap allow, or a shared account is spent by fewer members than its threshold, by hosts or by old messages.
- **Burn.** An untainted credit, whose block stays on the chain, becomes unspendable with no approved spend, as when two credited outputs share a nullifier. Or a transaction that the seed never approved invalidates a valid version, other than through a lost anchor or the seed's own Host.
- **Strand.** After the lag $Y$, a copy's fair Sync does not report "done", or does not credit an unspent output of nonzero value at depth $d$ that it ought to find. It ought to find every output that was once credited untainted. It ought also to find every output that an honest Pay sent, however late, to an address issued free of Host, including change and whatever the fee leaves over. No gap of unpaid addresses excuses a miss.
- **Credit.** At an untainted "done", some credit is unmined, not owned, wrongly valued, counted twice or spent.
- **Once.** One approval has two effects on a branch, or versions that share an input land on one branch. Or, with no Load or taint, Retry makes a request land twice, other than by a Reorg across its last valid height.
- **Toll.** Sessions free of Cut and Host pay more in fees for transactions that the user did not ask for than they would without accidents. Or a fee exceeds that of the longest declared shape on like inputs. Or Restore needs a transaction, funds, a peer, an approval, a particular server, or a second export of keys from the device for one account.
- **Cost.** A fair session reads more than the chain's bytes, plus terms linear in the wallet's own notes, addresses and peers, and in their pairs with epochs that are new to the file. Or it tries more keys on one action or ciphertext than it has items of its own: accounts, Issue calls plus $G$ per account, payments, and credits above dust.
- **Live.** In the fair end, a request to a single issued address, never paid or tried, needs more approvals or contacts than it would without accidents, or has not landed after $W+w+Y+1$ blocks at which the ledger accepts payments, although its account has at most $N$ credits above dust, and the free ones among these cover the amount and the fee for $N$ inputs. The request may instead name up to $N$ free credits of any size that cover both, and must then spend them. A credit is not free if it lies in a version that was approved or orphaned within the last 50 blocks or, until a Restore, in a live version dated under a taint. Or Issue refuses, in an untainted session that is not Cut, while the account has made fewer than $G$ calls since the newest one that was paid. After a Load it may take $w+Y$ blocks from a fair "done" to answer.

An output of at most 5,000 base units is excused in two cases. It comes from a payment that the seed's device did not approve. Or all such outputs to the seed's accounts, in a payment that the device approved, sum to no more than 5,000.

### The strict level

The attacker must also fail at **Quiet**, which extends [our privacy game](../zero-knowledge/privacy-game.md) (sections 1–5 of its Appendix A). There the attacker gives pairs of instructions, one side of which is run, and it tries to guess the side. We play it with memos in band, with its clause J2 applied only to versions of payments, and at each of its levels, with and without Host. We add the accidents, Sync and Restore, paired or not. Wallets find their own notes and choose their own reads, and a request may name the credits that it spends. At the top level the attacker sees all blocks of the tree, the mempool and the reads, and it sends and receives notes. After a Load it may order a Pay to an address that was paid or tried before, or an Issue that repeats an address. It may also play a *twin*, in which one side repeats the other's requests with chosen Loads, Cuts and Lies deleted. It wins by guessing the side, when $L_0$ and the excused items are equal on both, with the randomness of the two sides coupled. It also wins if a shared or recomputable value appears beyond those, unless the payments of unrelated wallets would show it as often, as they do when short random fields collide.

The leak $L_0$ is a function of the requests and of the addresses issued, with the accidents removed, and each of its items must show in some play without accidents. It may hold the number of actions, the public value, the fee, the policy for anchors and expiry, and what a hired prover sees. Beyond these it may hold only the length of the text, which payments are first contacts, declared posts, writes to a registry, the sizes of reads, the first request on an address as its holders see it, a payer's payments to one address as the payee sees them, values that addresses share, public keys included, waits of up to an epoch, and the view of servers in item 4. Addresses that share a value count as one, and one address may serve many payers. All that a seed does is open forever to its Host and to a reader of its files. To others, secret keys, amounts and texts are never excused. The following are.

1. Whoever saw two versions may see that they share a *planned* input: one that the request named, or that the wallet picked from its credits above dust without looking at addresses, because none was named or to replace a named one that is spent, uncredited or locked. The input's place in each version may show, and so may whether a version is sent again. Outputs may be linked within one approval.
2. Across a Load, payers may see equal addresses, and a payee may see two payments.
3. The number of actions, the fee, the anchor, the deadline, waits and refusals may show, if they follow the declared rules and do not depend on addresses. A stall behind a held version is excused only if the request needs that version's inputs. Whether a call that was Cut gives its output may show too.
4. Servers may see the ranges read, which served or pending transactions are the seed's, its real inputs, and links to old sessions. But a value handed to a server is excused only if it tests nothing but versions that an observed session had by then sent, saved or been served.
5. Whether an output of at most 5,000 base units is credited may show.

A repeated tag is a shared value, a zero note is not a planned input, and a decryption key tests future payments. These are the wins against the counter wallet, the burst-leak wallet and server scanning.

At both levels, a win that happens by luck counts, unless its total probability over $2^{32}$ calls is at most $2^{-64}$ and the attacker cannot raise it without breaking a primitive. The game does not model network identity, timing, censorship, upgrades, bad randomness, stolen seeds, imported keys or payers who deliver nothing. It leaves out transparent coins, though the shielded outputs that they fund count, and notes sent out of band, which never include what Pay sends.

## Appendix E. Ways out of the scan

There is a rich literature on finding one's messages without reading everyone's, and Appendix E of [the prime design](../systems/prime-design.md) prices its main routes on this ledger. The methods of this page have forerunners there, which [Beck, Len, Miers and Green](https://eprint.iacr.org/2021/089) and [Liu and Tromer](https://eprint.iacr.org/2021/1256) describe. Angel and Setty's Pung fetches messages privately at names derived from a shared secret, as the lookup wallets do. Lazar and Zeldovich's Alpenhorn sorts first contacts into buckets that clients download and try to decrypt, and Zcash's ZIP 307 shortens what a scan must read.

In some ways our game asks for more than these schemes set out to give, since its attacker holds every server at once, and even a very rare miss counts. In the fuzzy detection of Beck et al. and the two-server private signaling of [Madathil et al.](https://eprint.iacr.org/2021/853), that attacker can test for arrivals. In the oblivious retrieval of Liu and Tromer the server learns nothing. The usual parameters miss a payment with probability about $2^{-30}$, which the funds level counts as stranding it, but [Fisch, Liu, Tromer and Wang](https://eprint.iacr.org/2026/910) give a set with $2^{-128}$. Whether this route meets the strict level is open. It leaves the 249 MB of evidence, which alone exceeds the target unless a service supplies it blindly. Every route that uses a server must also trust it not to drop payments, or have it prove that it dropped none, and spam can force a wallet back to scanning.

Shorter ciphertexts help only so far. Without its ciphertext a scanning payment still has 607 bytes, which is 524 MB per day at ten payments per second.

Two simple measures come near a light wallet. The owner can run a scanner that is always on, so that a phone reads little more than headers while the scanner reads everything. In other hands that scanner is a scanning server, and how the pair fares in the game is open. Or each payment can show six bits that put its payee in one of 64 public buckets. The wallet then reads what it reads with server scanning and one memo entry in 64, which comes to 362 MB per day, but the bits stay on chain forever. And on a chain with less than about one payment per second, the scan is already light.
