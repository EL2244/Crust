# Two zero-value actions let stateless wallets find payments by tag

A shielded payment that carries an ML-KEM-1024 ciphertext takes about 2.3 kB on our ledger, most of it for the ciphertext. If the network sees 100 such payments per second, a wallet that scans them all for its money downloads about 20 GB per day. [Tachyon](../../01-tachyon.md)'s documentation describes a flow that avoids scanning. Each sender gets an address of their own, their first payment carries a handshake, and their later ones carry short tags, which the payee finds by private lookup.

We ask whether that flow can also meet a goal of our own: serving a *stateless* wallet, whose [files are only a cache](../../goals.md#r39) and may be lost, rolled back or copied. The natural way to make a fresh tag is to count payments, and such a wallet cannot keep a count.

So we let the ledger count. A transaction is a list of *actions*, each a spend or an output. Our *two-action wallet* adds two more kinds, both of value zero, that make the order of a sender's payments part of their validity. Suppose that the payee's signing device displayed an address, and that the sender's device approved a payment to it. That payment can then be mined only under a tag that the payee can work out from its key and the chain. This holds whatever the sender's computer, the prover and the miners do. It needs a sound ledger, no forgery, hash collision or decapsulation error, a sender's device that checks every approval, a sender who compares the whole fingerprint of the address, and a payee who knows when its seed was made (Theorem 1).

The extra action in a later payment takes 64 bytes. We compute that a wallet's traffic is 32 MB per day at 100 payments per second, against 9 MB for a baseline that relies on its files and does not pad its reads. In exchange, payments sometimes have to wait, and the waits leak. An unpaid address expires, and anyone who holds it can void it. Even an honest lookup server can link a wallet's payments.

## Why a counter fails

Suppose that Alice pays Bob every week. We call her payments to one address a *channel*, and the first of them its *opening*. The opening carries a ciphertext that gives Bob a key $K$. A first attempt would tag her $`i`$th later payment with $H(K,i)$, and have Bob look up tags 1, 2, 3 and so on until one is missing.

Someone has to know $i$. Alice's wallet has two parts: a *device*, which holds her seed and signs what she approves, and a *host*, the untrusted computer that drives the device and makes proofs. The device has no counter, no clock and no view of the chain. That leaves the host.

An honest host can look up how far the channel has got. But two copies of it that pay at about the same time will both use tag 5, which links their payments for everyone to see. A malicious host can do worse. It can ask for tag 1,000,000, or throw the opening away and send only the payments that follow it. The device shows Alice the right payee and the right amount, her money leaves, and Bob never finds it.

The device cannot tell whether a tag is unused, or whether the one before it was mined. But these are just the two kinds of fact that a shielded ledger already knows how to prove.

## Splitting a spend in two

We work on the hash-based ledger that our [tower](../systems/tower-specification.md) and [recursive](../systems/recursive-design-specification.md) designs share, which checks sums and signatures inside its proofs. A transaction is called a *bundle*, and each of its actions publishes two *words* of 32 bytes. Time runs in *epochs* of 3.6 days. A note has a different nullifier in each epoch, and validators remember the words of only two epochs.

A spend therefore proves two things. A Merkle *path* shows that the note lies under the *anchor*, a recent commitment to the chain. A *history* shows that none of the note's nullifiers appeared in the closed epochs since its birth. The path says "this has happened", and the history says "this has not". Each half is useful alone, as a *virtual action* that moves no value.

**LOCK is a history without a path.** Derive a nullifier key from Bob's address, so that the address behaves like a note which nobody had to create. The opening spends it. A second opening would be a double spend, whether it came from another copy of Alice's wallet or from someone else. The opening also publishes a word called the channel's *root*.

**STEP is a path without a history.** In each epoch the channel has numbered *slots*, and a later payment's tag is a hash of channel, epoch and slot number. STEP publishes that tag as its first word. Validators reject a repeat of it, as they would a repeated nullifier, and since the tag is good for only one epoch's bundles, it needs no history. The path shows that the anchor holds a *parent*: a slot of the same epoch that is lower by at most seven, with the root standing in for slot 0.

For example, once her opening is under the anchor, Alice can use any of slots 1 to 7. Say that she draws 3. When that payment is under the anchor in turn, she draws from 4 to 10. Bob looks for slots 1 to 7, finds 3, extends his search to 10, and stops once seven slots in a row are empty. Next epoch they both start again from the root. A host that reuses slot 3, jumps to slot 1,000,000 or withholds the opening has only made an invalid transaction.

Nobody else can fill Alice's slots, not even Bob, who can compute their tags. The proof derives each tag from a key for which only her account can sign.

Why allow seven slots, and not just the next? It lets seven payments be in flight at once. It also gives two copies of Alice's wallet, unaware of each other, a good chance of drawing different slots. If they do draw the same one, the loser needs a new proof but no new approval, because the device never signs a slot. It signs a small Merkle tree of the channel's keys for eight epochs, and leaves the epoch and the slot to the prover.

Bob still has to find the opening. Each address contains a six-byte *label* that his key can recognize, and the opening publishes it. He downloads two public lists, one of the labels of all openings and one of short hashes of all tags. He searches them himself, and fetches the matches from a server by private information retrieval.

[Goldberg et al.](https://eprint.iacr.org/2026/474) use the same skeleton on Starknet, with a write-once marker for each channel and slots that must be filled in order. Appendix B.10 compares the two.

## What is proved

Call the payments that Bob reaches in this way, from each opening up through its slots, his *credit set*. It depends on his key and the chain alone. Theorem 1 says that if Alice's device checks every approval, then each of her mined payments to an address that Bob's device displayed is in that set, and no tag or opened address occurs twice. Appendix B.4 gives the hypotheses and the proof.

The theorem is about any chain on which its hypotheses hold, whether a classical or a quantum attacker made it. It does not bound the probability that a hypothesis fails. By the estimates in B.4, the 160-bit fingerprint falls short of [our usual target](../../conventions.md#profiles-p1-and-p2), against classical and quantum queries alike. The absence of decapsulation errors, under keys and randomness that hosts choose, has a thin margin against quantum queries. The theorem covers a single account and single-party bundles, so joint payments, shared accounts, upgrades and the shielding of transparent coins are outside it.

A light wallet does not hold the chain, but it must still compute the credit set, from a cache that may be stale or may have been fed lies. Theorem 2 says that one sync with an honest server does so, in a symbolic model of the hashes and the KEM where the lists come one block at a time. It makes an exception for the wallet's own change: after a deep fork or a fake block, a dishonest payer can make a light wallet miss some of it (B.4).

## What it costs

The table and figure give one light wallet's daily traffic, as we [compute](../../code/wallets/forgetful-wallet-payments/README.md) it from the sizes of its reads. The wallet has 30 channels and 12 notes, and syncs three times per day. We assume that a fifth of the network's payments are openings. The *baseline wallet* follows Tachyon's delivery flow and relies on its files, and we price it on the same ledger, with an index of tags, and also with a *filter*, a public list of short hashes of the tags, in front of that index. Our wallet *pads* its first round of reads with dummies, to hide how many it needs, and the baseline does not. Appendix B.8 gives the basis of these figures.

| MB per day | 1 payment per second | 10 | 100 | 1,000 |
| --- | --- | --- | --- | --- |
| A wallet that scans every payment | 200 | 2,000 | 20,000 | 200,000 |
| This protocol, lightly padded | 7.0 | 10.1 | 31.8 | 223 |
| Baseline wallet, unpadded | 8.0 | 8.1 | 8.7 | 12.6 |
| The same, with a public filter of tags | 4.2 | 5.4 | 8.7 | 12.6 |

![Daily traffic of one light wallet against network load, for a scan, this protocol, its variant without STEP and the baseline wallet](figures/forgetful-wallet-payments-1.svg)

*Lines are computed. Dots are the bytes on the wire in [runs with real private reads](../../code/shared/wallet-reads/run_day.out) on synthetic traffic. The variant without STEP is explained below.*

Up to ten payments per second, statelessness costs at most a few megabytes per day. Beyond that the two public lists begin to tell. They take only about 19 bits for each payment on the network, but they grow linearly, and at 100 payments per second they are 21 of the 32 MB. A wallet that has lost its cache must read them back to its birth, so at that load a restore takes about 8 GB for each year of the wallet's age.

As a yardstick, allow a wallet 30 MB per day. The protocol stays within that up to about 90 payments per second. Two further costs come on top. At 100 payments per second, a further sync and a test of the inputs for the day's one send raise the 32 MB to 36, if the wallet proves in the same session. A wallet that shields transparent coins must also scan the *mints*, the notes that shielding creates in the clear. If they are 2% of traffic, at 84 bytes each, that adds another 15 MB. With both, 30 MB lasts to about 45 payments per second.

## What it gives up

**Payments wait, and waits leak.** A later payment cannot be proved until its opening is under the anchor, and the eighth payment of a burst must wait for one of the first seven. So an observer who knows when payments were requested can tell from the chain that they share a payee. Other waits and refusals show an address's age, or which note a bundle spent. The protocol therefore loses ledger indistinguishability, the usual definition of privacy, in which the adversary makes the requests.

**The server links payments.** Each sync is a *session* with the server that starts at the height where the last one ended, so even an honest server can chain them. Sending runs a session, and so the server links the wallet's payments. A server that lies can learn more, by failing one record and watching who is held up. Appendix B.5 lists the leaks that we know. Whether the list is complete is open.

**Addresses and approvals expire.** A wallet will open a channel only to an address issued in the last 27 to 42 days, depending on the date of issue. The ledger's own limit is two weeks longer, and it bounds both the history that LOCK proves and the dates that Bob must try. An open channel does not expire, but the approval of a later payment does. That payment can be proved for at most eight epochs and mined for one more, or 32 days in all.

**Anyone who holds an unpaid address can void it.** They need only open it first, for the price of one fee. That also invalidates any pending bundle that opens the same address, along with the other payments batched in it.

**Unmined openings cause trouble.** An opening that was dropped or orphaned has shown its label, so it identifies the next attempt. In several known cases, mostly around unmined openings, a payment stalls or needs a second approval. Many of them arise because we let Alice approve a later payment before her opening is under the anchor. Forbidding that would cost an offline signer a second visit, and having her approve the payment both as an opening and as a later payment could pay Bob twice.

## Two simpler choices

**Scan everything.** The recursive design's [scanning wallet](../systems/recursive-design-specification.md) uses static addresses and sends a ciphertext with every payment. It has the same guarantee that approved payments can be found, proved for the actual bytes under that design's assumptions (Theorem 6 there). It needs no virtual actions, never waits for a channel, and has no addresses to void. On the other hand, two of its addresses share a key with probability 1/8, and its privacy on the ledger is a conjecture (Conjecture MJ there). It reaches 30 MB per day at about one payment every seven seconds.

**Keep LOCK and drop STEP.** A later payment could instead carry a signed reference to the channel's root, and be tagged by a hash of $K$ and 64 bits of its note commitment. That saves the 64 bytes, and removes the limit of seven payments in flight. But Bob can no longer predict his tags, so he must try each of his channels on each record. We compute 7.4, 15 and 86 MB per day at 1, 10 and 100 payments per second. This variant needs one more ledger rule, for the reference, and the theorems do not cover it.

## Appendix A. The adversary and the aims

The adversary picks the requests, builds the tree of blocks, drops transactions and runs the server. It may control a host, or a prover to which the host delegates. Before each call to a wallet, it chooses that wallet's *cache*: any earlier state of any copy of the wallet, unedited, or none at all.

The user compares the fingerprint of an address, and keeps the seed, the account number and the addresses that they have yet to pay. An *approval* yields one signature by the device on a transaction's effects and its memo. Redoing the proofs under the same signature gives another *version* of the transaction.

Against this adversary we ask for five things. [The fee-note channel](fee-note-channel.md), a related protocol that needs no change to the ledger, states similar aims as games in its Section 2.

1. *Nothing is missed.* One sync with an honest server, by any copy, credits all that the wallet is owed, even after a malicious host has acted. Theorems 1 and 2 address this, with the exception for change in B.4.
2. *Nothing repeats.* Honest transactions that are mined share no word. Theorem 1(c) gives this for the new words.
3. *Nothing is blocked* by bursts, junk or idle years, and approvals can be proved again. This holds only up to the waits, expiry and voiding described above. Theorem 2(f) says when the STEP of an approved later payment can be proved again.
4. *Little leaks.* Each party's view follows from a short list of facts. Appendix B.5 gives our list.
5. *It is cheap.* A wallet's traffic is at most 30 MB per day at 100 payments per second, and a later payment is at most 64 bytes longer than the baseline wallet's. We compute 32 MB, just over. A later payment's excess is 64 bytes in our layout, but 96 if change is a separate output (B.8).

## Appendix B. Protocol and proofs

### B.1 The ledger

We use the notation of [the tower design's specification](../systems/tower-specification.md), which leaves room for virtual actions.

A bundle of epoch $e$ is mined in epoch $e$ or $e+1$. Each of its actions shows a pair of words $(tg_0,tg_1)$, dated $e$ and $e+1$. For a spend these are the nullifiers $`(nf_e,nf_{e+1})`$, derived from the note's nullifier key $mk$. Validators keep a set $F_f$ for each date $f$. They take the actions of a block in order, check that neither word is in the set of its date, and then add the word that is dated with the block's epoch to that epoch's set. The word $tg_0$ also becomes a leaf under later anchors. Validators drop each set after two epochs, and anchors commit to the closed sets in a digest $hist$. The anchor of a bundle of epoch $e$ commits to the complete sets of all dates below $e$.

Actions are proved in groups of four. An account has a key $avk$, under which its device signs, and each action has a blinded key $`ak=H_{\mathrm{ak}}(avk,\beta)`$. The four keys of a group must open to the same $avk$. The signature under that $avk$ is on the transaction's identifier, which covers all groups of the bundle: their keys, a word $\alpha$ that fixes each action, the memo, and a last epoch $`e_{\mathrm{max}}`$ for the bundle.

Every bundle also creates a *fee note*, which returns what is left after the fee. A wallet can fold its change into that note and save an action, as ours does.

### B.2 Two virtual actions

Below, $H$ and $W$ are hashes with a separate domain for each use, $e$ is the bundle's epoch, and $q$ is the action's key $ak$.

**LOCK.** The action $\mathrm{LOCK}(\xi,b)$ takes a word $\xi$ and a birth epoch $b$. It shows $`(nf_e,nf_{e+1})`$ under the nullifier key $mk=H(\xi,b)$, and proves that

```math
0\le e-b<16\qquad\text{and}\qquad nf_f\notin F_f\text{ for all }b\le f<e.
```

**STEP.** The action $\mathrm{STEP}(R,y)$ takes the root $R$ of a Merkle tree of depth 3, and a word $y\ne 0$. The prover supplies a word $\lambda$, a look-ahead $`\omega<8`$, a slot $i$ and a parent slot $i'\ge 0$. With $\mu=H(q,\lambda)$, the action shows $W(\mu,e,i,0)$ and $W(\mu,e,i,1)$. It proves that

- $H(\mu,e,\omega)$ is a leaf of $R$;
- $`0<i-i'\le\omega`$ over the integers, with $`i<2^{32}`$; and
- the anchor holds $W(\mu,e,i',0)$ if $i'>0$, or $y$ if $i'=0$.

The same circuit publishes a channel's root. A **ROOT** is $\mathrm{STEP}(R,0)$, which takes 0 for both the epoch and the slot, and reads nothing under the anchor. It still proves that $H(\mu,0,\omega)$ is a leaf of $R$, so the signed $R$ fixes its $\mu$. It shows $W(\mu,0,0,0)$, which we call $root$, and $W(\mu,0,0,1)$. From here on, "a STEP" means one that is not a ROOT.

The signed word $\alpha$ fixes only $(\xi,b)$ or $(R,y)$, which is why the slot and the epoch are the prover's to choose. Validators treat the new words like any others.

### B.3 Protocol

An account's viewing secret gives four keys: $nk$ for nullifiers, $ik$ for addresses and incoming payments, $ovk$ for outgoing payments, and $ck$, which blinds a channel's key.

**Addresses.** An *era* is four epochs, or about two weeks. An address has an index $j=(\eta,d,r)$, made of an era $\eta$, a number $`d<32`$ and 27 random bits $r$. Its six-byte label is $r$ with 21 check bits keyed by $ik$. From $(ik,j)$ come an ML-KEM-1024 key pair, with public key $ek$, and the blind $\beta$ of the address's payment key $pk$. The full address takes 1.6 kB. Its *fingerprint* $fp$ binds $pk$, the label, the era and $ek$. Its lock has $b=4\eta$, and $\xi$ is a hash of the address.

The host issues addresses using its clock and the era's first header, starting one to two days into the era. The device, having no clock, accepts every $j$ in a range of eras that starts at the wallet's birth era, defined below.

The number $d$ resolves a small conflict. An issuer should not hand out one address twice, yet labels that never repeated would reveal that they had a common issuer. So $r$ is always drawn independently, and an issuer that still has its files uses $d$ to tell repeats apart. This works until some $r$ is drawn more than 32 times. By a Poisson estimate, that has probability $2^{-195}$ at $2^{24}$ requests in an era, and $2^{-8}$ at $2^{30}$. An issuer without files draws all 32 bits at random, and repeats an address among $Q$ requests with probability at most $Q^2 2^{-33}$.

**Channels.** The payer derives $K$ from $(ovk,fp)$, so all its copies agree on it. The channel's action key is $`q=H_{\mathrm{ak}}(avk,\beta')`$, with $\beta'$ derived from $(ck,fp)$. For each epoch $K$ gives a word $\lambda_e$, and hence

```math
\mu_e=H(q,\lambda_e),\qquad \mathrm{slot}(e,i)=W(\mu_e,e,i,0).
```

The tree $R$ of a STEP has the leaves $H(\mu_e,e,\omega)$ for eight epochs, with $\omega=7$. The key $K$ gives one more word $\lambda$ for the ROOT, whose tree has $H(H(q,\lambda),0,\omega)$ at all eight leaves.

**Payments.** The part of a memo that describes one output is its *record*.

- An opening carries a LOCK, a ROOT and a long record. The record shows the label and a KEM ciphertext that is fresh for this note, as in Section 3 of [the fee-note channel](fee-note-channel.md). In masked form it holds $q$, the value, the text and the seed of $K$.
- A later payment carries $\mathrm{STEP}(R,root)$ and a short record. This holds the masked value and text, which the note's commitment $cm$ authenticates.
- Change is the fee note, which the wallet rebuilds from 24 masked bytes.
- Virtual actions come last. The real ones are shuffled, and the output's position is masked: under the encapsulated key in an opening, and under $K$ later.
- The long and short records name the bundle's last positions. In order, a long record takes two, for its LOCK and its ROOT, and a short record takes one, for its STEP. A record is *indexed* under the $tg_0$ of its first position. Servers and wallets apply this rule to every bundle, and index nothing in one that has too few actions.

**Check** runs on the device before it signs, together with the checks that the ledger asks of a device (§7 of [the tower design's specification](../systems/tower-specification.md)). It parses the request at fixed widths, and recomputes every group and the memo. It admits no virtual action other than those above, and no change worth more than the account's own inputs. It displays the account, $fp$, the value, the text, and whether the payment is an opening or a later one.

**Send** builds a later payment if $root$ has been mined. Otherwise it privately tests the address's lock, and refuses if the lock is spent. If an opening is pending and can still be mined, Send builds a later payment to follow it. If that opening can no longer be mined, Send waits until it has ceased to be pending. If none is pending, it builds an opening, provided that the address's era is the present one or one of the two before. It refuses older addresses.

**Prove** waits until $root$ is under the anchor and fewer than $\omega$ slots are pending or mined above the anchor. It then picks $i$ uniformly from the unused ones among the $\omega$ slots that follow the highest one under the anchor.

**The credit set.** A wallet's *birth era* is the era before its seed was made, and is written down as part of the seed. Fix a chain, a key and a birth era. An *opening of index* $j=(\eta,d,r)$, for $\eta$ at or above the birth era, is a bundle with the LOCK of that address, at $b=4\eta$, in which the record indexed under the LOCK's $tg_0$ is long, shows the label of $j$ and opens under the key. The record gives $K$ and $q$, and so the channel's slots. A bundle with a short record indexed under $\mathrm{slot}(e,i)$, where $i\ge 1$, *counts* if and only if it lies in a block above the opening and $i\le\omega$, or it lies in a block above a counted slot $(e,i')$ with $i'\in[i-\omega,i)$. The key's *credit set* consists of the payments in these openings, and of those in counted bundles whose indexed records open.

**The lists.** The server divides the chain into *windows*, which are aligned runs of blocks, and divides a window's bundles by the two epochs that they can have. Each part has two public sorted lists. One holds, for each long record, the label, less some of its check bits (B.8), and a short hash of the word under which the record is indexed. The other holds such a hash for each short record. The short hashes are salted, with a salt drawn after the words were mined. A table, which wallets read privately, has a *pointer* for each item of a list, made of a longer hash of the word and the position of its bundle. A hash chain $D$ covers the lists and, by a Merkle root, the table.

**Sync** keeps a cache of headers, of values of $D$ up to a *cursor*, and of *facts*: openings, counted slots, credits, change, spends and absences. Each fact names the block on which it rests. For the length of a session the wallet also holds its mints, from a list that it is given (H8 in B.4). The headers, the values of $D$, the two lists and the list of mints are read in the clear, and every other read is private (B.6). A session has three steps, and each step writes all its changes to the cache at once.

1. *Compare.* Fetch the headers and the values of $D$, and stop unless each links to the one below it. Lower the cursor to the last window at which both the cached header and the cached $D$ equal the server's, or to the start of the birth era if there is none, and drop the values of $D$ above it. Replace the cached headers by the server's, and drop every fact whose block is gone.
2. *Search.* Download the lists above the cursor, and check that they are sorted, in range and match $D$. Try each label with every $(\eta,d)$ that LOCK's age limit allows, which makes 128 trials, and leave out eras below the birth era. In each window, look for the slots that would count there, given the facts of lower blocks. For each match read the pointer, which must have a path to $D$. If its longer hash differs, the match is false. Otherwise read the bundle, which must have a path to its header and index a record of the list's kind under the word. Test it against the definitions of an opening, a counted slot and a credit, and add the facts that pass. A read that fails is *owed*, and so is a list that is missing or fails its check. Repeat until nothing is new. Then move the cursor up to just below the lowest window that owes a read, and cache the values of $D$ up to it.
3. *Follow.* Take each held note, mints included, that has no recorded spend, and each epoch since its birth for which no absence is cached. If the epoch is closed, read the note's nullifier in its set, and cache an absence that is shown under $hist$. Otherwise, or if the nullifier is present, look it up and read the bundle that shows it. Ask likewise for the bundle that spends each of the wallet's transparent coins. A bundle is recorded as a spend only if it has a path to its header and shows the nullifier or spends the coin. It is recorded together with its change, which is held if its commitment recomputes. Repeat until no note is new.

Send and Prove run Sync, and write nothing else to the cache except their own plans. To restore is to run Sync with an empty cache, whose cursor is at the start of the birth era, just below the era's first window.

### B.4 Safety

**Hypotheses.** Take one account, change folded into the fee note, single-party bundles and fixed parameters. The ledger is sound and unforgeable: each accepted proof has a witness, and each signature under $avk$ came from the device. Take the hash calls made by the chain, its witnesses, the devices and the payee in working out its credit set. No two different calls return the same word or the same fingerprint, and none returns the zero word. Shorter values, such as the check bits of labels and the short hashes of the lists, are exempt, since they do collide. We also assume the following.

- **H1.** Every signature under $avk$ over a STEP or ROOT follows Check, under one set of keys, on bytes that are parsed injectively.
- **H2.** A record that Check recomputed is the only one indexed under its word, and the payee's key opens it. This sets aside decapsulation errors, and a bound on those must cover encapsulation randomness that a host chooses.
- **H3.** The payee's device displays only addresses of the form in B.3, with an era at or above the birth era.
- **H4.** Nothing of the wallet's lies before its birth era. The host that created the wallet supplies that era, and if it is too late, payments are missed silently.
- **H5.** The user compares all 160 bits of the fingerprint.

H2 says that the payee can open a record once it gets there. The work is to show that it gets there, and that takes three facts: a lock or slot is used at most once, only the payer can fill a slot, and every filled slot has a parent.

**Lemma 1 (once).** A chain holds at most one LOCK for each $mk$, and at most one STEP for each $(\mu,e,i)$ with $i>0$.

*Proof.* A LOCK mined in epoch $t\ge b$ adds $nf_t$ to $F_t$. Take a later LOCK with the same $mk$, and so the same $b$, in a bundle of epoch $e$. If $`t<e`$, it must prove that $nf_t\notin F_t$, which is false. Otherwise $`t\in\{e,e+1\}`$, and it shows $nf_t$ while validators still hold $F_t$.

Two STEPs with the same $(\mu,e,i)$ show the same pair of words with the same dates. The first adds one of those words to its set, and validators find it there when they check the second. ∎

**Lemma 2 (who fills a slot).** An action that shows a channel's $\mathrm{slot}(e,i)$ or $root$ was approved under the payer's $avk$, in a payment that the device displayed as going to $fp$. If it shows $root$, that payment is an opening.

*Proof.* Since no hash calls collide, the word fixes $\mu$, which fixes the action's key $q$, which fixes $(avk,\beta')$. So the action's group was signed under $avk$. By H1, Check recomputed the action, and $\beta'$ fixes the $fp$ for which it did so. Check admits a ROOT only beside the LOCK of the same address. ∎

**Lemma 3 (parent).** Take an accepted STEP whose $(R,root)$ came from Check. Then it shows some $\mathrm{slot}(e,i)$, and a lower block shows either $root$, with $i\le\omega$, or $\mathrm{slot}(e,i')$, with $`0<i-i'\le\omega`$.

*Proof.* Only the leaves of $R$ have paths to $R$, so the prover must have used the channel's $\mu_e$ and $\omega$. The parent word is a leaf under the anchor. By its hash domain, that leaf can only be the $tg_0$ of a virtual action, in a block that the anchor covers. ∎

**Theorem 1 (credit).** Under these hypotheses, the following hold for all hosts, provers, miners and holders of the address.

- (a) An approved, mined payment to a fingerprint that the payee's device displayed is in the payee's credit set.
- (b) Whether a payment at height $h$ is credited depends only on the blocks up to $h$, whoever the payer is.
- (c) On any one branch, no word of a LOCK or STEP occurs twice, no honest payer's $root$ occurs twice, and no index has two openings.

*Proof.* (a) By H5, the address that Check used is the payee's. By H3 and H4, it has an index $j$ whose era is at or above the birth era. Suppose first that the device displayed an opening. Check recomputed the LOCK at $b=4\eta$ and the record with the label, and by H2 the record opens. So the bundle is an opening of $j$, it is credited, and the payee learns this payer's $K$ and $q$.

For a later payment, induct on its height. By Lemma 3, its parent word is in a lower block. By Lemma 2, that word belongs either to this payer's opening of $j$ or to another of its approved later payments to $fp$, which counts by induction. So this payment counts too, and by H2 its record opens.

(b) The rule for counting refers only to records in lower blocks.

(c) Equal words come from equal hash calls, so Lemma 1 covers LOCKs and STEPs. Two openings of one index have the same $\xi$ and $b$, and so the same $mk$. By Lemma 2, an honest $root$ appears only beside the LOCK of its address, which occurs at most once. ∎

**Lean.** The shared ledger development [defines](../../lean/shared/recursive-ledger/LedgerRules/VirtualLockStep.lean) both actions as one circuit, `virtLock`, in which a bit chooses between LOCK and STEP. It [proves](../../lean/shared/recursive-ledger/LedgerRules/VirtualSlotDuties.lean) the parts of Lemmas 1 to 3 that concern the ledger. `UOk.u1` and `UOk.u2` are the two halves of Lemma 1, the second given that no pair of words is accepted twice in an epoch (`PairOnce`, which `hGap_pair`, [`hQuad_pair` and `hB_pair`](../../lean/shared/recursive-ledger/LedgerRules/QuadPairDuty.lean) prove for each format of the ledger's history, at parameters that meet `Par.Ok` and, under the second of its two window rules, with no lag in the epoch index). `BOk.u3` says that a channel's word lies in a group that $avk$ signed, and `UOk.u4` that a STEP's parent word is a leaf or a mint's commitment in a lower block. They start from facts about the chain (`UOk`) that `Fam.Ok.uok` derives from the witness of each accepted proof, if no transparent coin or mint is used twice and no hash calls collide or return zero. The steps that involve Check, and Theorem 1 itself, are argued on paper.

**Margins of the hypotheses.** Treat the hashes as ideal, and let the device accept 256 eras, or ten years. It will then display any of $2^{40}$ addresses, and at that count two hypotheses have less margin than the 32-byte words. We estimate both, with [the script](../../code/wallets/forgetful-wallet-payments/costs.out) for the arithmetic.

The first is that fingerprints do not collide. Part (a) fails if the payer's host finds another address with the fingerprint of a displayed one. With $N$ targets and $T$ queries, that has probability about $TN2^{-160}$, or of order $T^2N2^{-160}$ for quantum queries. A payee's host knows $ik$, so if it colludes it can take $N=2^{40}$, by searching first and asking for the display afterwards. This leaves 120 bits against classical queries and about 60 against quantum ones, short of [profile P1](../../conventions.md#profiles-p1-and-p2). The clause of (c) on $root$ has less, because two addresses with one fingerprint give a payer the same $root$ under two locks. An attacker who makes both addresses finds such a pair in about $2^{80}$ classical queries or $2^{53}$ quantum ones.

The second is H2. Hosts choose among the same $2^{40}$ keys, and each try at the encapsulation randomness costs a query. At the mean failure rate $\delta=2^{-174.8}$ of ML-KEM-1024, a heuristic union bound over the keys gives $2^{40}T\delta$, or of order $2^{40}T^2\delta$ for quantum queries. At $T=2^{64}$ these are $2^{-70.8}$ and $2^{-6.8}$, so the quantum bound says little. Section 4 of [the fee-note channel](fee-note-channel.md) makes a similar count, and gives the source of $\delta$.

#### Finding the credit set

A light wallet sees only its cache and a server's answers. We treat it in a symbolic model. There hashes are injective, apart from the check bits of labels and the short hashes of the lists; the KEM never fails; and each window is one block. The *final chain* is a valid chain, and an *honest server* serves its headers, lists, tables and sets. Earlier servers may show any headers, valid or not, and give any answers. We need three more hypotheses.

- **H6.** A header fixes the headers below it and its block. A value of $D$ fixes the values below it, and the lists and pointers that pass under it. On the final chain the true lists have an item for each indexed record, and the true pointers lead to their bundles.
- **H7.** The digest $hist$ in a header of the final chain fixes the closed sets, so only a word that is absent from a set can be shown absent.
- **H8.** In each session the wallet gets a list of its mints and of its own transparent coins, including those already spent. An honest server's list is true.

The *recorded* funds on the final chain are the credits, the entries of H8's list, and the change of every bundle on it that was approved after Check and has a recorded input. All other funds are *unrecorded*.

**Theorem 2 (sync).** Work in the symbolic model, under the hypotheses above and H6 to H8. Take a cache that any sequence of sessions under this key has left, with any servers.

- (d) A session with an honest server ends, and the credits that the wallet then holds are exactly the credit set of the final chain.
- (e) The wallet also holds the change of every bundle of the final chain that was approved after Check and has a recorded input.
- (f) On one branch, take an approved later payment, an epoch $`e\le e_{\mathrm{max}}`$ of its $R$, and an anchor of that epoch. Suppose that $root$ is under the anchor, and that fewer than $\omega$ of the channel's slots of epoch $e$ are pending or mined above it. Then the STEP has a witness, for an unused slot.

*Proof.* Call a height *true*, for a given cache, if the cached header there is the final chain's. Cached headers link, so by H6 the true heights are an initial run. A bundle that has a path to a header at a true height is in the final chain. Every cache has three properties.

- (i) An opening, a counted slot or a credit at a true height is one on the final chain. A spend recorded at a true height is a bundle of the final chain that shows the note's nullifier or spends the transparent coin, and the cache has the change that its memo gives, if the commitment recomputes.
- (ii) If a height $h$ up to the cursor is true and its cached $D$ is the true one, the cache holds all openings, counted slots and credits of the final chain up to $h$.
- (iii) An absence that rests on a true height is true.

They hold for the empty cache. Nothing of the credit set lies at or below its cursor, which is below the first window of the birth era, since an opening's LOCK has $e\ge b=4\eta$ and counted slots lie above their opening. We check each step. Step 1 keeps a fact or a value of $D$ only if its header stays, and then all lower headers stay, with their facts. So a kept height is true after the step exactly if it was before, and a height that becomes true has nothing cached. Steps 2 and 3 remove nothing.

For (i), the tests that Sync makes on a bundle are the conditions that define an opening, a counted slot and a credit, applied to facts of lower blocks. At a true height the bundle is in the final chain and the lower facts are at true heights, so we can induct on height. A recorded spend has a path to its header too, so at a true height it is in the final chain, and its change was recorded with it. Property (iii) is H7.

For (ii), let step 2 move the cursor from $c$ to $c'$, and let a height $h$ with $`c<h\le c'`$ be true, with the true $D$. No window up to $c'$ owes a read, so its lists passed their check. By H6 the values of $D$ below $h$, and all lists and passing pointers up to $h$, are true. So the cache was complete up to $c$, by (ii) or because $c$ is the start of the birth era. Take the lowest opening or counted slot of the final chain that is missing, at a height $h'\le h$. Its item is on a list of $h'$. For an opening, LOCK's age limit puts its $(\eta,d)$ among those tried. For a slot, the opening or slot that makes it count is lower, so it is held, and the search went on until nothing was new. Either way there was a match on that item. The pointer that passed is the true one, so its longer hash agrees and it leads to the true bundle. No read is owed at $h'$, so the bundle was read and its facts were added, which is a contradiction.

(d) After step 1 every cached height is true. True answers pass all tests, so nothing is owed, and the cursor reaches the tip with the true $D$. Properties (i) and (ii) give the claim. The session ends because each repetition of step 2 adds a fact that rests on the final chain, each repetition of step 3 adds the change of a bundle there, and the chain is finite.

(e) We show by induction on height that all recorded notes are held. Credits are held by (d) and mints by H8. Let the bundle $X$, mined in epoch $y$, be approved after Check and have a recorded input. If the input is a transparent coin, step 3 asks for $X$, or has recorded it by (i). If it is a note, the note was made in a lower block, so it is held, and $X$ put its $nf_y$ into $F_y$. A spend that is already recorded for the note is true by (i), and is $X$, since the ledger spends a note only once. Otherwise (iii) rules out a cached absence for $y$, so step 3 asks, and the honest server returns $X$. Check recomputed the memo of $X$, so its change recomputes and is held.

(f) Let $i^{\ast}$ be the highest slot of epoch $e$ under the anchor, or 0 if there is none. Each of the slots $i^{\ast}+1,\ldots,i^{\ast}+\omega$ has a parent under the anchor. They are below $2^{32}$, because by Lemmas 2 and 3 each block raises the channel's highest slot by at most seven, and bundles of epoch $e$ are mined within two epochs, or 8,192 blocks. By the proof of Lemma 2, only the payer's own approvals show either word of such a slot. Those that they have taken are not under the anchor, so there are fewer than $\omega$ of them. ∎

Part (f) concerns only the STEP. The rest of the payment needs what any payment does: inputs that are unspent, under the anchor and within the ledger's limit on age. Nor does (f) say that a wallet finds the witness. One that has overlooked a STEP of its own, in a bundle paid for only by unrecorded funds, may not find it until the next epoch.

The theorem does not cover the wallet's records of its own payments, the text that it displays, or finding mints.

**How change can be missed.** The exception in (e) can catch a wallet whose own host is honest. A dishonest payer signs one note for Bob under two memos, of which he can open only the first. Bob sees the first, in a fake block or on a branch that is later abandoned in a fork deeper than the anchor. He spends the note, with no other input. The final chain has the second memo, so the note exists and his spend can be mined. But Sync has taken the credit back, so it no longer asks about that note's nullifier, and it misses his change. A scan of the blocks finds it. The fee-note channel has the same fault, and [its Section 7](fee-note-channel.md) discusses remedies.

### B.5 Privacy

For privacy we have a conjecture about the bytes of the records, and a list of known leaks. Privacy rests on treating the hashes as random oracles, on ML-KEM ciphertexts hiding their key, and on the private reads of B.6. What follows concerns classical attackers.

**Conjecture.** In the random-oracle model, the bytes of the records are private, with a multi-user loss, if ML-KEM is strongly pseudorandom under chosen-ciphertext attack (SPR-CCA, as in [Xagawa](https://eprint.iacr.org/2021/1323)). When headers are checked, one version of a bundle shows its numbers of actions, inputs, records and openings, and its records' types and labels. It hides which real action is an output, except from someone who opens the record or sees a second version.

The evidence is the sketch for similar records in Theorem 5 of [the fee-note channel](fee-note-channel.md), and the conjecture takes over that theorem's limits on revealing keys.

Section 2 of that page also sets out a *base leak*, which we allow any protocol of this kind. Everyone learns the ledger's own leak and which payments are openings, and holders of an address see its opening. The server learns the time and range of each sync, and counts of the wallet's addresses, notes, incoming channels and receipts. Beyond that, we know of these leaks in our protocol.

1. **An honest server** chains a wallet's sessions by the last height read. Send and Prove each run a session, so the server links the wallet's payments, and one dust payment ties an address to its owner's next send. The server also sees tests of locks, and reads of the wallet's own bundles, where they exceed the padding. The note tree has a table for each epoch, so an unpadded read of a Merkle path shows the epoch of its leaf. For $root$ that is the epoch of the opening, unless the wallet has kept the path.
2. **The chain** shows waits, which can exceed two epochs, and refusals. These can reveal that two requests share a payee, that a bundle spent the input of a payment not yet approved, or that an address is old.
3. **A lying server** that fails one mined record learns whose it is, and which output, and links it with certainty to that wallet's next payment. It can also learn an input's age and the birth era.
4. **A delegated prover** sees the lock, the opening, an epoch of the channel's STEPs and the account. A web page that issues addresses can read what they receive, and $ovk$ opens everything that the account has sent.
5. **A retry** of a dropped or orphaned opening is linked to it, and an address shows its era.

A lying server has two more tools. Once a word is mined, it may be able to tell whether the wallet was already looking for that word. Each earlier read gives it a small probability of this, and a larger one if the word is a lock's. And by presenting an old tip, it can roll back even a wallet that has never lost its files, and so identify that wallet's old bundles. Rollbacks let the small probabilities add up without bound. A defense against old tips is an open problem.

Two copies of a wallet that pay one address at the same time, unaware of each other, also give themselves away by clashing in the mempool. Later payments clash with probability at least $1/\omega$, and openings always do. Finally, hosts' clocks must be right to within an hour.

### B.6 Reads and schedule

The wallet reads by the default mode of [our private reads for pruned epochs](../sets/pruned-epoch-nonspend.md) (Section 5 and Appendix A.4 there), which does not check the server's table against a digest. It rests on key-dependent Ring-LWE, and takes its parameters from [Sabhnani and Wu](https://eprint.iacr.org/2026/1816), with our own rounding and levels. Ignoring the key dependence, the [core-SVP estimate](../../code/sets/pruned-epoch-nonspend/lattice_sizes.py) gives block size 599, against 624 for ML-DSA-65. That counts the primal attack alone, with up to 4,096 samples. The secret has deviation 0.46, and most of its coefficients are zero. [Further attacks](../../conventions.md#the-two-formulas) take 4 to 13 bits off instances with binomial or ternary secrets, which are wider, and we have not priced them for this one. A true reply is decoded wrongly with probability up to about $2^{-34}$ per read (Lemma 15 there), an error that Theorem 2's model leaves out.

Lemma 14 there shows that an upload hides what the wallet wants to read. A lying server can still learn from the wallet's reaction to a bad reply. Each query has its own secret, so that the server cannot couple queries through that secret, but the reaction may reveal a joint predicate of all the positions read. In that page's sessions, reactions leak a little about nullifiers that are not yet public (Claim 13 and the attacks after it). A bound for ours is open.

The number of queries could leak too. Short hashes produce false matches, and how many a wallet gets depends on its keys. We make them long enough that one slot has a false match in a session with probability at most $2^{-9}$. The wallet also pads with dummy queries, in passes. Let $P_i$ be a count that the false matches exceed with probability $2^{-30}$, and let $g_i$ be an allowance for true matches, which doubles with each pass. Pass $i$ ends when $P_i+g_i$ queries have been made. With $N$ matches, of which $T$ are true, Sync stops after pass

```math
\min\{\,i:N\le P_i+g_i\text{ and }T\le g_i\,\},
```

unless a lie aborts it. As long as the false matches stay within $P_i$, the second condition implies the first. On true lists, the traffic should then depend only on $T$ and on how many labels and slots the wallet is looking for.

This is an argument rather than a proof, and it needs each slot to be tried only in windows at or above its parent. Its error is not negligible: the bound is a small multiple of $2^{-30}$, times a factor that grows as miners discard blocks in order to grind for false matches. [We estimate](../../code/shared/wallet-reads/pad_schedule.py) that some tens of discarded blocks make the bound vacuous.

### B.7 What is forced

Why should a wallet download anything for other people's payments? In an ideal model, a stateless wallet that reads each of its payments from a single position must trade the bits that it downloads against private reads, and against the probability that its payments are linked.

Let a table, built without keys, give each item $c$ bits of data that everyone downloads and one position that its owner reads, in one round and with no miss. Let a key that has received nothing read $f$ positions on average, each with probability at most $\rho$ whatever the public data are. Take two items posted by copies of one wallet that have not seen each other, and that neither wait nor conflict. By Theorem 3(b) of [our bounds for stateless copies](memoryless-wallet-copies.md), an observer with unlimited computation links them with mean advantage at least

```math
\frac{2}{\mathrm{e}}\cdot\frac{1-\rho}{f\,2^c},
```

where $\mathrm{e}$ is Euler's number. Each bit per item in a public list halves this bound, and so does doubling the number of private reads. Our list of labels spends bits.

With more rounds we have only a count. To say which $Q$ of $N+Q$ items are one's own takes about

```math
(N+Q)\,h\!\left(\frac{Q}{N+Q}\right)
```

bits, where $h$ is the binary entropy. We conjecture that finding $Q$ jointly unlinkable items among $N$ others costs this much in any number of rounds, unless the wallet sends the server a short key. At $Q=N$ that is two bits for each of the wallet's items. We expect every copy of a wallet to bear this cost, since its cache cannot show whether a lost copy was paid.

The voiding of addresses follows from making openings exclusive, by a short argument that we only sketch. Suppose that when two payers share an address, either first payment can be mined alone, but not both. Then anyone who holds the address can void a pending first payment, by paying one unit as the second payer and being mined first.

It is open whether the write-once words, the expiry dates or, for $`Q<N`$, a linear list are necessary. Two questions stand out. Without a write-once word, can copies that send at the same moment, choosing among $V$ labels, repeat less often than about $1/V$ without coupling their payees? And how else could a stateless device protect a later payment from its own host? We know four ways: the payment's validity implies the opening, as here; the device sees that the opening is final; the payment carries its own ciphertext; or anyone who holds the address can open it.

### B.8 Costs

**Traffic.** The figures are for one account and one server that may lie. They include headers and the reads needed for histories, and leave out the notes' Merkle paths, shielding and any registry of addresses. This is the *lightly padded* client of Section 6 of [the fee-note channel](fee-note-channel.md), with the padded reads of pointers from B.6. Before an opening it also tests the lock in twelve closed sets and in the open epochs. The scanning wallet reads whole blocks, at 2,272 bytes per payment in the recursive design.

The figures with sending add the paths of two inputs, read from the open epoch. They leave out the path that a STEP needs, which takes 79 to 89 kB more at 100 payments per second.

[The model](../../code/shared/wallet-reads/README.md) counts the reads of a day and takes their sizes from the wire formats of the two private reads. Windows have 13 sizes, from one block to an epoch. The lists are Golomb–Rice coded, at the widths that minimize traffic, but never below those that B.6 asks for. Of a label's 21 check bits, the list of openings keeps 16 for a sync at up to 100 payments per second, and 19 for a sync at 1,000 or a restore at 100. [A driver](../../code/shared/wallet-reads/run_day.py) codes the lists of synthetic traffic, tries the labels and slots, follows the matches with real reads, and then makes every pass of the day on tables of full size. Its bytes agree with the model's to within 1%.

| | This protocol | Without STEP | Baseline wallet, with the index |
| --- | --- | --- | --- |
| MB per day at 1 / 10 / 100 payments per second, with sending | 9.2 / 13.2 / 36.4 | – | 9.5 / 9.8 / 10.5 |
| Restore at 100 payments per second, GB per year of age | 8 | 28 | – |
| Later payment with two inputs, bytes | 412 | 348 | 348 |

At 100 payments per second the two lists take 9.0 and 11.7 MB per day, and junk STEPs that double the number of actions raise the daily total to 61 MB. Channels do not close. With 365 of them, which is five years of one receipt per day when a fifth are openings, the total is 33.8 MB.

At the same load the wallet makes $2.2\cdot 10^8$ trials of labels per day, and $8\cdot 10^{10}$ for each year restored. At the measured [6.6 ns](../../code/wallets/fee-note-channel/price/trial_kernel.out) of a keyed BLAKE3 trial, we estimate 1.5 s and 9 minutes of one core. The driver uses a faster mixer and does not time its trials. With 16 check bits on the list, about 1,100 trials pass in each session, and each needs an ML-KEM key generation before its lock's word can be tested.

The server's tables for two epochs and 13 closed sets take 0.6 TB, without the note tree. Restores read the tables of every epoch, which take 15 TB for each year of the chain, or 17 TB with the note tree. On one core of a Xeon 8375C, the server [spends](../../code/shared/wallet-reads/run_day_times.out) 15 s per day on a wallet if it answers 64 requests to a table together, and 32 s if it serves the wallet alone.

On the index alone, the baseline wallet pays 0.11 MB per day for each channel, so at 100 payments per second it loses its lead near 250 channels. With the filter in front it still reads only 15 MB there.

A wallet that checked its reads against true digests of the tables should be safe from a server that fails chosen records. The checked mode in Section 5 of [the private reads](../sets/pruned-epoch-nonspend.md) makes such checks, given a source of true digests. The server could still chain sessions, cut them short or show old tips.

**On-chain bytes.** In the tower design, a bundle of $n$ actions in $c$ groups takes $60+32c+64n$ bytes before its memo, and the recursive design adds 4. A later payment with two spends, an output, a STEP and a 64-byte memo thus takes 412. With the same memo the baseline takes 348, or 64 fewer.

If change is a separate output, as in the ledger's default layout, the STEP is a fifth action and needs a second group. The payment then takes 508 bytes, against 412 for the shortest baseline in that layout.

An opening takes 2.2 kB. Blocks of 2 MiB hold about 36 payments per second of our mix, so the higher loads on this page need larger blocks. The relay rules of [the recursive design](../systems/recursive-design-specification.md) (*Wallet and policy*) set a lower cap, of 500 units in an honest block. A later payment of four actions counts as one unit and an opening with two inputs as two, so these rules allow 5.6 payments per second of the same mix.

**Proofs.** The tower design's circuit for a group, compiled with both actions, [proves](../../code/systems/tower-specification/lockstep.out) a payment with a ROOT, a STEP or a LOCK in 73,526 bytes, against [73,326](../../code/systems/tower-specification/times.out) without them. An opening with two inputs has five actions, so it needs two groups and twice the wallet's proofs.

### B.9 Other variants

Several nearby designs look simpler, and each has a drawback.

| Idea | Drawback |
| --- | --- |
| Use an output of value zero as the write-once word | A malicious host can plant it |
| Have the device sign the slot | Each clash costs a new approval |
| Leave the epoch out of the slots | Each send needs reads for a history |
| Pass a note of value zero along the channel | It takes 160 bytes |
| Bind the lock to the payer | A second payer repeats the label |
| Give each account a short list of addresses | Reads become sublinear, but addresses run out, clash between copies and can be voided in advance |
| Keep a budget of reads in the wallet's state | A rollback resets it |
| Refuse to send after any failed read | A lying server links payments through the refusal |

### B.10 Prior work

The flow, with one address for each sender, one handshake, tags and private lookup, comes from Tachyon's documentation.

The closest construction is that of [Goldberg et al.](https://eprint.iacr.org/2026/474) for Starknet. The payer derives the channel key, the proof checks a write-once marker for the channel, and a payment's slot must be empty while the one below it is occupied. That is our skeleton at $\omega=1$, with slots that are undated and signed. They choose to reveal the payee when a channel opens, which spares them the list of labels. Their marker is also tied to the payer, so nobody else can void it. Our lock belongs to the address alone, because a second payer would otherwise repeat the label.

Their Section 11.3.3 describes a leak like that of our unmined openings: a reverted transaction has shown its slot, and so is linked to the next one that uses it. They suggest filling such a slot with an empty note, in a dummy transaction.

In Zether, [Bünz, Agrawal, Zamani and Boneh](https://eprint.iacr.org/2019/191) use write-once words that are dated, and so can be forgotten when their epoch ends. [Auerbach et al.](https://eprint.iacr.org/2026/1926) prove that, for a natural class of stateless tags, detecting the right key costs about as much as trying every key. They contrast this with stateful messaging, as in ASMesh by [Bienstock, Rösler and Tang](https://eprint.iacr.org/2023/1053), where the receiver computes its tags ahead from a chain of keys. That is the counter of our first attempt. [Colombo et al.](https://eprint.iacr.org/2023/297) treat selective failure, in which a server learns from which reads fail, and design authenticated private retrieval against it. Our records are protected in the manner of the synthetic IV of [Rogaway and Shrimpton](https://eprint.iacr.org/2006/221), and our lists are coded as in BIP 158.

### B.11 Open problems

- **Sync on real bytes.** Carry Theorem 2 over to byte formats, padded passes and windows of many blocks.
- **Privacy.** Show that a complete list of leaks determines each party's view, first for honest servers and then with lying ones, adaptive choices and quantum queries.
- **Sublinear openings.** Find a way to discover first payments with sublinear reads, or prove that none meets the aims of Appendix A.
- **Shielding.** Reading mints in the clear should find them against any server, given a block format for mints such as L7 of [the fee-note channel](fee-note-channel.md). Lemma 4 there proves such a result without virtual actions, for a wallet that reads all transparent bytes, assuming that they parse uniquely.
- **The rest of a wallet.** Add joint payments, shared accounts, upgrades, replies to a payer and a way to close a channel.
