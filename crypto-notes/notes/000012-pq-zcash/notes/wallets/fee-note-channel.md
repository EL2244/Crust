# The fee note as a channel: short payments for stateless wallets

An ML-KEM-1024 ciphertext has 1,568 bytes, against 32 for a curve point, so we would like to send one per pair of parties rather than one per payment. We borrow a flow from the documentation of Tachyon, Zcash's proposed next protocol: the payee gives each sender an address, the first payment carries a handshake, and later payments carry only a *tag* that the payee recognizes ([Chapter 9](../../09-delivery.md)). Can a [stateless wallet](../../goals.md#r39), whose files are only a cache and may be lost or copied, use such a flow?

This page gives one way, on the hash-based ledger shared by two of our experimental designs: the [recursive design](../systems/recursive-design.md), whose proofs anyone can merge, and the [tower design](../systems/tower-specification.md), which stacks four fixed levels of proof. It leaves that ledger's consensus rules and proofs as they are. Each payment leaves behind a small note, the unused part of its fee allowance, and the next payment to the same payee spends it. The payee can compute that note's *nullifier*, the value that the spend publishes, and uses it as the tag. A later payment with one input then takes 412 bytes, proofs apart, where a first one takes 2,108.

## 1. The idea

Suppose that Alice sends Bob a key $K$ with her first payment, and tags her $i$-th later payment with $H(K,i)$. Two things can go wrong. If her wallet is restored from an old backup, it may use some $i$ again, and the repeated tag links two payments in public. And if the first payment was never mined, Bob never learned $K$, so the later ones go to notes that he cannot find.

Alice's *device*, which holds her seed and shows each payment for her approval, can prevent neither. It has no counter and no view of the chain. It would have to take the word of its *host*, the untrusted computer that drives it and makes the proofs.

### A note in place of a counter

The ledger already has something that can be used only once, and only after it has been mined: a note. On our ledger every *bundle*, or shielded transaction, even makes one to spare. Alice approves a maximum fee, the prover picks the actual fee later, and the difference returns to her as the *fee note*.

Alice chooses this note's secrets so that Bob, once he has read the payment, can compute its nullifier. The note is still hers, since spending it takes her signature. We call it a *channel note*. Three payments look like this.

| Payment | Spends | Makes | How Bob finds it |
|-|-|-|-|
| First (*long*) | Alice's funds | Bob's note, change, channel note 1 | He tries his keys on a 1.7 kB entry in its memo, which gives him $K$ |
| Second (*short*) | Channel note 1, funds | Bob's note, change, channel note 2 | He watches for the nullifier of channel note 1 |
| Third (short) | Channel note 2, funds | Bob's note, change, channel note 3 | He watches for the nullifier of channel note 2 |

Both failures are gone from the chain. Two mined payments cannot share such a tag, because that would be a double spend. And the second payment is valid only if the first was mined, because otherwise channel note 1 does not exist.

### Why a device without memory can trust it

That last step supposes that the channel note came from a real payment. The host knows $K$, so it could invent a payment that never happened, and have an accomplice create the channel note that would have followed it. A short payment that spent this note would be valid, and Bob would not be watching.

The ledger's format lets the device rule this out. Every note has a unique nonce $\psi$, and a fee note's $\psi$ is a hash that commits to the account that signed for it. So the device asks the host to open that hash, and checks that its own account is inside. If the short payment is ever mined, then the note that it spends was made by a bundle that this account approved. At that approval, the device checked that the fee note followed from a payment to Bob in the same bundle. That payment was either long, or short and checked in the same way. By induction the device has checked every step back to a handshake, though it remembers none of them.

### What we prove

**Main theorem (Theorem 1, informally).** Take a valid chain of the ledger as Lemma 1 configures it, one memo format, and bundles with a single payer. Assume that witnesses can be extracted from the ledger's proofs; that there is no forgery, hash collision, preimage of a constant or decapsulation failure; that inputs from the transparent pool of public coins are used only once; and that every approval in the life of the payer's account includes a device that runs our check. Then, for all hosts, provers, miners and copies of the wallet, a mined payment that such a device approved for the whole fingerprint, or hash, of the payee's address lies in a *credit set* that depends only on the payee's viewing key and the chain.

A wallet also has to compute this set without downloading the chain. Theorem 3 says that, after any stale state, forks, lying servers and fake blocks, one session with an honest server on the final chain recovers the set as far as the server's index is complete. The wallet needs its seed and a correct *birthday*, a block height from before the account's first use. Any saved state must be as an honest copy wrote it, headers and digests must be binding, and blocks must have the format that L7 in Section 3 describes. Lean proves Theorem 1 for a check with three more tests, and proves Theorem 3 for a closely related reader (Section 7).

These safety results hold on any chain that meets their hypotheses. Wherever we bound a probability, the attacker is classical, except in one estimate of decapsulation failures in Section 4. The privacy argument of Section 5 is a sketch, and is for a client that pads and caches its reads differently from the one in Theorem 3. With about a million addresses and ten years of entries, we estimate that its bound says nothing from about $2^{55}$ queries on.

### What it costs, and where it stops

We compare with two wallets on the same ledger. The *baseline wallet* follows Tachyon's delivery flow and keeps state; the costing is ours ([conventions](../../conventions.md#terms)). Its later payments take 348 bytes with one input and 412 with two, against our 412 and 508. The *scanning wallet* is stateless, sends a ciphertext with every payment, and tries to decrypt them all.

Our wallet downloads a few bytes for each payment on the chain, so its reads grow with the chain's traffic. At ten payments per second, a fifth of them long, we compute about 20 MB per day, against 7–17 MB for the baseline wallet with unpadded reads and about 2 GB for scanning. Our figure leaves out the search for notes made from transparent coins, which grows with the wallet's age (Section 3).

Short payments save bytes, but the recursive design's relay rules charge and cap by groups of four actions. Under them a short payment counts as much as a long one, or twice as much with two inputs. Section 6 has the details. The other limits are these.

- **Long payments recur.** A payment is long again whenever no channel note is free, as in a burst, after a dropped payment or after a year's silence, and for all but one payee of a batch. It needs the payee's full 1,649-byte address, and its length shows something of the channel's history.
- **Copies collide.** Two copies of a wallet that have not synced may spend the same channel note. Only one of the two payments can then be mined, and whoever sees both in the mempool can link them by the shared nullifier.
- **Handing addresses to all comers is an open problem.** Long payments are found by trying the account's 4,096 tag keys, and each address contains one. The wallet avoids repeating a key, so whoever makes 4,096 requests collects every key not yet issued, and can see from then on when a long payment arrives under one of them. Without state it cannot avoid repeats: among 64 addresses, two share a key, and so are linked, with probability 0.39.
- **Change can be lost.** The main theorem protects incoming payments. The wallet's own change is safe only under the conditions of Theorem 2, and a malicious payer can upset them with the help of a fork or a fake block.
- **Channels linger.** The last channel note lies idle until the payer closes the channel, which the payee sees. Junk payments cost the payee work for life.

The wallet pays only addresses of its own format. The [two-action wallet](forgetful-wallet-payments.md) answers the same question with two kinds of partial spend, of value zero. It reads less, and its later payments are shorter if change is folded into the fee note, but it changes the ledger's rules and lets whoever holds an unpaid address void it.

## 2. The ledger and the games

We use the ledger of two of our designs: the [recursive design](../systems/recursive-design-specification.md), which checks sums and signatures inside hash-based proofs that anyone can merge, and the [tower design](../systems/tower-specification.md), which stacks four fixed levels of proof. The rules are those of *the specification*, Appendix A of the recursive design's page. The theorems take its signature statement with a plain quorum. Sizes are the tower design's; the recursive design's default bodies carry an expiry, which adds 4 bytes.

A *word* has 32 bytes. $H^t$ is the ledger's hash in domain $t$, and plain $H$ is the same hash with a separate domain or role number for each use. The operation $\oplus$ cuts its mask to length. By a *collision* we mean a collision within or across domains, or a preimage of the all-zero or all-one word, among the hashes computed by the chain, its witnesses, the devices and the wallets that read it.

### Keys, notes and bundles

An account has a key $avk$, which names a signing policy such as a quorum of keys, and a view root $vr$. The host holds both. The device holds the seed, and has no clock, counter or chain. A payment key is

```math
pk=H^{pk}(ak,H^{nk}(nk)),\qquad ak=H^{ak}(avk,\beta).
```

A *derived* key takes $\beta$ and $nk$ from $vr$ and an index, in a domain of the ledger. But the proofs accept any $\beta$ and $nk$, and that freedom is what lets Alice share a nullifier with Bob.

A note $(pk,v,\psi,rcm)$ has a commitment $cm$, a nullifier key $mk$, and one nullifier for each *epoch* $e$ of 4,096 blocks:

```math
\kappa=H^{own}(rcm,pk),\qquad cm=H^{cm}(\kappa,\psi,v),\qquad mk=H^{mk}(nk,ak,rcm,\psi),\qquad nf_e=H^{nf}(mk,e).
```

A bundle of epoch $e$ has $n$ *actions*, which are spends or outputs, at positions $0,\ldots,n-1$. Each shows a pair of words: $`(nf_e,nf_{e+1})`$ for a spend, and $(cm,\psi)$ for an output. The actions come in *groups* of four, and an account signs for a range of groups. Each group publishes a *descriptor*

```math
H^{cell}(H^{rk}(\gamma,ak_1,\ldots,ak_4),rest).
```

Here $\gamma$ hashes a random word $\zeta$ and the signed range. The word $rest$ commits to the actions and to a last epoch $`e_{\max}`$. In the last group it also commits to the fee note $(\kappa,w,feemax)$, which is worth $w$ before the fee. We write $A$ for the last descriptor.

The transaction identifier covers $n$, the descriptors, the memo and $id$, which names a single-use input from the transparent pool and is 0 if there is none. The prover then picks $e$, the $fee$ and the *anchor*, the state of the chain against which the spends are proved. Each choice is one *version* of the transaction.

An *approval* is a run of the device, for an account, that passes its checks and displays the request. The device then signs, unless the range has only outputs and a one-time key of the host stands in.

### Six facts about the ledger

Our proofs use the ledger through the following facts. They hold on a valid chain with quorum signing and without the optional zero-value *virtual* actions, given witnesses, if each $id$ is used once and there is no collision. Lemma 1, at the end of Section 4, states these assumptions in full and derives the facts from the specification.

- **L1 (birth).** A spent note was made in a lower block, in one of three ways. It was an output, and $\psi$ is a hash in domain *pad*. Or it was a fee note, with $\psi=A$ and commitment $`cm_{fee}=H^{cm}(\kappa,A,w-fee)`$. Or it was a *mint*, a note made in public from the transparent pool, and $\psi$ is a hash in domain *mint*.
- **L2 (once).** No $\psi$ occurs twice, and no note is spent twice. A bundle with $id=0$ spends a note, and makes no more value than it spends.
- **L3 (authority).** The four $ak_i$ of a group, which include those of its spends, open on one $avk$. That account's policy signed the identifier and a range that holds the group.
- **L4 (display).** A device that ran on the identifier of a mined bundle saw its $n$, $id$, descriptors and memo, and recomputed the groups in its range, on its own $avk$ if it signed. The notes that it saw are the bundle's, at their positions, and $`e\le e_{\max}`$. If it saw the last group, then it saw the fee note, and $fee\le feemax\le w$. Also $`v,w<2^{51}`$ and $`n<2^{12}`$.
- **L5 (epoch words).** A bundle of epoch $e$ is mined in an epoch $`y\in\{e,e+1\}`$. An action's *epoch word* is the first word of its pair if $y=e$, and otherwise the second, so for a spend it is always $nf_y$. An action shows a nullifier of $mk$ if and only if it spends a note with that key's four inputs. Headers commit, by hash trees, to all fields of each mined version. From 512 blocks after an epoch's last block, they also commit to its *epoch tree*, the sorted Merkle tree of its epoch words. Validators keep only recent nullifiers ([Chapter 5](../../05-sets.md)), so a spend proves, in zero knowledge, that its note's nullifier for each epoch from its birth to $e-1$ is absent from that epoch's tree. These are its *absence proofs*.
- **L6 (life).** Suppose that a request is honestly built and approved, and that its inputs are unspent and under the anchor. Then it has a valid version in each epoch up to $`e_{\max}`$, within the caps on size and age, if there is no expiry and no consensus upgrade. Only a spend of an input, or a use of $id$, voids it. Lemma 1 has the exact form.

### The games

We test payment protocols for stateless wallets against one adversary. It picks all requests, builds the tree of blocks, and drops or mines each version. It runs the read server, which may show fake blocks. It asks for addresses, makes payments, and may control hosts and provers. It also chooses the *saved state* for each call of a wallet: any earlier state of any honest copy, unedited, or none. A copy is *blind* to the calls that this state does not reflect. The user keeps only the seed, the birthday and payees' address strings, and on the device compares whole fingerprints, values and $feemax$.

- *No miss:* one honest sync of any copy finds everything that approvals owe it. *No strand* asks the same after malicious hosts.
- *Sound:* credits are distinct, spendable notes, and their spends are seen.
- *No repeat:* mined honest bundles share no word that an observer can test for.
- *No cap* and *life:* bursts, junk and idle years block nothing, credited notes can be spent, and approved payments can be proved again.
- *Cost:* a later payment is at most 64 bytes longer than the baseline wallet's, and a wallet reads at most 28 bits per foreign payment, which is 30 MB per day at 100 payments per second.
- *Leak:* each party's view follows from the base leak, together with any items that the protocol names.

The *base leak* is what we allow every protocol, and depends only on the play. It has chiefly the following. Everyone learns the ledger's own leak, the number of payments in a bundle, and which are a payer's first to an address. Holders of an address learn of those first payments to it, and a payee learns its own receipts. The read server learns the time and range of each sync, and the counts of addresses, notes, incoming channels and receipts. Holders of revealed keys, hosts and provers learn what they are given.

Our protocol loses *leak* and *cost*, and it loses *no miss* through the lost change described after Theorem 2. It also loses *no strand*, *sound* and *no cap* on a few traces that involve channel notes. Section 7 has the runs.

## 3. The protocol

We take one account, bundles with a single payer, and one memo format, named by a byte $ver$. Change is an ordinary output, and by default $w=feemax$. Unlike the specification's device, ours does not require full groups. From the ledger the protocol needs only a value for $ver$ and five hash domains, which the specification assigns.

The KEM is ML-KEM-1024, with its randomness derived as below. $H$ is domain-separated BLAKE3, modeled as ideal. The function $F_z$ is AES-256 or keyed BLAKE3 under the key $H(z)$, cut to 8 bytes.

From $(vr,ver)$ the wallet derives $nk$, a key $ik$ for incoming payments, a key $ovk$ for outgoing ones, and a key $ck$ for its own notes. For $z=ik$, $ck$ or a channel key $K$, we write $z_i(\cdot)=H(z,i,\cdot)$. There are two constants, which belong to the account and are never taken from a host: the number $q=2^{12}$ of tag keys, and a number of epochs $\Lambda$, one year, for which a payer keeps using an idle channel. The incoming viewing key is $ivk=(avk,H^{nk}(nk),ik,q)$.

### Addresses

A stateless payee does not know which addresses it has issued, and cannot try them all. So addresses are sorted into $q$ *classes*, and the payee tries one symmetric *tag key* per class.

An address has an index $j$, which is any 16 bytes. Its class is $ik_0(q,j)\bmod q$, and its tag key is $tk=ik_1(\text{class})$. Its $\beta$, and hence its $pk$, come from $(ik,j)$, as does its KEM key pair $(ek,dk)$. Its digest and *fingerprint* are

```math
dg=H(j,tk,H(ek)),\qquad fp=H(ver,pk,dg).
```

The *full address* $(ver,pk,j,tk,ek)$ has 1,649 bytes. The *compact address* $(ver,pk,dg)$ has the same fingerprint, and is enough for a short payment.

**Issue** makes an address without asking a server. It draws $j$ until the class is one that, by the saved state, has been neither issued nor paid. If there is no such class it avoids only those paid, and failing that it takes any. The device displays $fp$ for any $j$.

### Channels and notes

A channel is a function of the payer's keys and the payee's fingerprint, so a restored payer derives the same one:

```math
\chi=H(ovk,fp),\qquad K=H(fp,\chi),\qquad o=H^{ak}(avk,ck_0(fp)).
```

A payment has a value $v$, a text, and a 3-byte epoch number $x$. The payee will *watch* for the next payment until epoch $x$, and $x=0$ means no watch. The payment's note has

```math
k=H(K,\psi),\qquad rcm=H(k,fp,v,x,H(\text{text})),
```

and its contents travel in the *box* $(\varepsilon,tx)=(v\Vert x,\text{text})\oplus H(k,cm)$. The box needs no authenticator of its own, since $cm$ commits to everything in it.

The **channel note** of $(K,o,cm,x)$ is the fee note with

```math
ak=o,\qquad nk=K_0(cm,x),\qquad rcm=K_1(cm,x),
```

where $cm$ is the commitment of the payment. Its $\psi$ is the public descriptor $A$, so a payee who has $K$ and $o$ has all four inputs of its $mk$. Only the payer can spend it, because $o$ opens on the payer's $avk$. Any other note is called *plain*.

The payer must be able to find its own notes again too. Every bundle has one change output, of value $v'\ge 0$, at a position $p'$; call its nonce $g$. It has the derived key of index $ck_1(g)$, and $rcm=ck_2(g)$. A plain fee note uses $ck_3(g)$ and $ck_4(g)$ in the same way. In the last group, $\zeta$ and the $\beta$ of each position that is not a spend are the values $ck_5(rest,i)$, so that a restored host can open $A$ for the device. All other randomness is as the ledger specifies, hashed from the whole input together with $avk$, $x$ and the bit *short* below.

### The memo

A memo begins with 64 fixed bytes. Its *slot* holds a short payment, whose output is at position $p$, and its *own record* is the payer's reminder to itself.

| Field | Bytes |
|-|-|
| $ver$ | 1 |
| The text sizes of the slot and of the entries, each 0, 32, 128 or 512 bytes | 1 |
| The number $f$ of entries | 2 |
| The slot $(p\oplus K_2(A),\varepsilon)$, or $ck_7(A)$ if unused | 2 + 10 |
| The own record $(w,v',p',rest)\oplus ck_6(A)$ | 7 + 7 + 2 + 32 |

Then come the slot's text $tx$, the $f$ *entries*, and zeros up to a whole word. An entry holds a long payment. For entry $r=1,\ldots,f$, let $N_r=H(A,r)$, let $\nu_r$ be its first 8 bytes, and let $(ct,\mu)=\mathrm{Encaps}(ek;H(ovk,fp,cm))$. The entry has 1,734 bytes besides its text.

| Field | Bytes | What it gives |
|-|-|-|
| $`\tau=F_{tk}(\nu_r)`$ | 8 | The tag, on which the payee tries its tag keys |
| $j\oplus H(tk,N_r)$ | 16 | The address, and so $dk$ |
| $p\oplus H(\mu,N_r)$ | 2 | The position, for the payee |
| $p\oplus H(ovk,N_r)$ | 2 | The position, for the payer |
| $\varepsilon$ | 10 | $v$ and $x$ |
| $o\oplus K_3(cm)$ | 32 | The $ak$ of the channel notes |
| $\chi\oplus H(cm,\mu,ct)$ | 32 | $K$, for the payee |
| $(pk,dg)\oplus H(ovk,cm)$ | 64 | The compact address, and so $K$, for the payer |
| $tx$ | text size | The text |
| $ct$ | 1,568 | $\mu$ |

A bundle that is funded from the transparent pool may spend no note by which its payer could find it. So if $id\ne 0$, the last entry is the *own mark*, which is $`F_{ck}(\nu_f)`$ followed by zeros.

Anyone can write a memo, so every string needs a reading. A memo has a slot, a record and entries only if it starts with $ver$ and has at least 64 bytes. Its entries are *listed* if and only if $f\le n$ and the length fits; otherwise $f$ is read as 0. A position $p\ge n$ is read as position 0.

### The device's check

**Check** takes the request, the payees, $x$ and a bit *short*. The first payee is the *lead*, whose channel the fee note may carry. The first three rules make the device recompute all that payer and payees will later rely on.

- **C1.** The signed range holds the fee note. The output at $p'$ is the change. Every other output is a payee's note, the lead's with $x$ and the others with 0.
- **C2.** The memo equals its recomputation, at fixed widths. The lead is in the slot if short, and otherwise in entry 1 if $x\ne 0$. All other payments are long, in an order keyed by $ck$. Every payee's address has this format's $ver$. Long payments use full addresses that pass the key test of FIPS 203.
- **C3.** If $x=0$, the fee note is the plain one, with the derived key of index $ck_3(g)$ and $rcm=ck_4(g)$. Otherwise it is the lead's channel note, and $w=feemax$. A channel note is neither displayed as kept nor counted in balances.

The other three apply only if the lead is short. They are the inductive step of Section 1, and the host's evidence for them takes 259 bytes: the 3-byte $x'$, and the eight words $cm'$, $\gamma$, $ak_1,\ldots,ak_4$, $\beta$ and $rest$ of the earlier bundle.

- **C4.** The range starts at group 0, and position 0 spends the channel note of the lead's $(K,o)$ and some $(cm',x')$.
- **C5.** That note's $\psi$ opens as a descriptor in which some $ak_i=H^{ak}(avk,\beta)$.
- **C6.** Some group has $`e_{\max}<x'`$.

C6 is how a device without a clock knows that the payee will still be watching: the payment cannot be mined after epoch $x'$.

### Sending

**Send** runs on the host and builds a *plan*, a payment laid out for approval. A plan, whether approved or still a *draft*, *locks* the channel note that it spends for as long as it can be mined. Send sets $`e_{\max}`$ two epochs past the tip's. It takes $x=2^{24}-1$, or $x=0$ if the user asks for that or if $\Lambda=0$.

A channel note is *free* if the wallet has it under the anchor with its absence proofs, it is unspent and unlocked, the wallet can reopen its descriptor, and $`e_{\max}`$ is below both its $x'$ and its birth epoch plus $\Lambda+2$. A payee with a free channel note leads, short, on the newest one, provided that the *send session* finds it unspent. That session is a private test of a payment's inputs, from Section 5 of [the page on non-spend over pruned epochs](../sets/pruned-epoch-nonspend.md). Otherwise any payee leads, long.

A bundle spends at most one channel note, at position 0, and always beside another note that the wallet holds or an $id$. The channel note is not counted when Send tests for sufficient funds. The other actions take uniformly random positions. If $x\ne 0$, the device itself signs.

So each long lead with $x\ne 0$ starts a sequence of channel notes, whose last one lies idle with value $feemax-fee$. If the user asks, Send spends any unlocked channel note at position 0 instead, which *closes* its sequence.

Send has the device sign one range that holds all groups. Proving is as on the ledger, except that it waits while another plan locks the channel note. It also waits while an input, other than a note handed over out of band, is not held under its anchor. The games of Section 7 have only the first wait.

### What a wallet is owed

We first define what a wallet should find, as a function of its keys and the whole chain. To *open* a box under $K$ at position $p$ is to unmask it using the pair at $p$, and to accept it if and only if $cm$ recomputes. The **credit set** $\mathrm{Cr}(ivk)$ consists of the notes that two rules open, applied bundle by bundle in chain order, with $y$ the epoch of the block.

- **R1 (long).** Try each of the $q$ tag keys on each listed entry. If $\tau$ matches and the unmasked $j$ has this class, decapsulate $ct$, unmask $p$, $\chi$ and $o$, and open the box.
- **R2 (short).** Watch each credit with $x\ne 0$. If $y\le x$, $n\ge 3$ and the epoch word at position 0 is $nf_y$ of that credit's channel note, open the slot under its $K$. The index $j$ and the word $o$ carry over to the new credit.

A note counts once, but the watches form a set indexed by $mk$, with one for each reading of $o$. The set $\mathrm{Sent}(ovk)$ is defined in the same way on whole blocks, with the entries unmasked under $ovk$.

The wallet *holds* its credits and its own mints. A third rule finds what its own bundles return to it.

- **R3 (own).** A bundle is *own* if its mark matches under $ck$, or if it spends a held note; a channel note counts here only below age $\Lambda+2$. In an own bundle, read the record, entry 1 under $ovk$ if $f\ge 1$, and the slot under the $K$ of a held channel note spent at position 0. Hold the change and the fee note if and only if their commitments recompute, with $o$ derived from $avk$.

The *closure* is everything that R1–R3 give, with the own mints.

### Finding it with few reads

A server keeps an **index** of the chain, divided into *windows* of blocks, each inside one epoch. For each window, every wallet downloads two lists, in the clear and in chain order. The *entry list* has the 16 bytes $(\nu_r,\tau)$ of each listed entry. The *nullifier list* has 8 bytes of the epoch word at position 0 of each bundle with $n\ge 3$. The digests of the lists are chained, and a wallet stores those that it computes for closed windows.

The rest is read by private information retrieval, and each answer, or *row*, is proved under a header. An entry is read by its list position or by $(A,r)$, and a pair by $A$ and its position. A bundle's *head* is read by list position or by epoch word. It has the height, $e$, $n$, $A$, pair 0, $fee$ and $`cm_{fee}`$, and the memo's length, first 64 bytes and slot text.

**Sync** computes the closure from the index, and a *reader* is a program that runs it. It applies the tests of R1–R3 to the rows that it reads, and stores each reading that passes, with its height, as a *fact*. The same reading at another height is another fact. Two cursors mark the windows and the epoch trees that it has finished. A session saves its state once, at its end.

A session tries the $q$ tag keys and $ck$ on each item of the entry list, and the watched nullifiers on the nullifier list, and reads each match by its list position. A new credit brings a new watch, so this goes on in rounds until nothing is new. Held notes are looked up by nullifier, from their birth on, in open epochs and in epoch trees, as on [the non-spend page](../sets/pruned-epoch-nonspend.md). The wallet's own channel notes are looked up in epoch trees only, and in every session they are also tested against pair 0 of its own heads, which it keeps.

The server may lie, so four rules keep a lie from outliving the next honest session.

- **S1 (rows).** A row must fit its Merkle path, its window or its head's height, the word or list bytes asked for, and the rule for listing. Equal list items need distinct rows, and each row is tested on all the watches that match. A spend counts only above the height of its note, and only once all that it gives has been read. A failed or missing row is *owed*: the session then stores no digest, and the tree cursor can only fall, to the lowest new fact.
- **S2 (absence).** Absence is final only in an epoch tree, proved under the first header that commits to it. A note is looked up in every tree from the cursor on, or, if this session found it at a height at which it was not yet held, from that height on, up to the epoch of its lowest recorded spend. A note with a recorded spend is not looked up in open epochs.
- **S3 (rereading).** Each session rereads from the first window whose digest differs from the stored one. A watch whose note has been spent is tried on each window read up to that spend, and is *retired* above it.
- **S4 (forks).** The wallet keeps one chain of headers, each linked to the one below, and what it stores at a height belongs to the block whose header it then has there. Facts, recorded spends, digests and cursors stay as long as their blocks do, and an epoch tree as long as its first header does. A cursor falls to the end of the highest window or tree that stays. Restoring is Sync from the birthday, an epoch of headers at a time.

Two variants do without the nullifier list. The *always-long* variant forbids $x\ne 0$ in Check and drops R2. *Key mode*, for high rates, takes $`x=e_{\max}+\Lambda`$ and looks up all channel notes like held notes.

### Mints

Own mints are recognized as in the specification (Memo, check [100]). For a 12-byte index $d$, it derives from $vr$ a key index $j_d$, which is not an address index, and a word $rcm_d$. These use its own domains, and are the same for all memo formats. Let $pk_d$ be the derived key of index $j_d$, and $\kappa_d=H^{own}(rcm_d,pk_d)$. The device displays the *mint address* $(d,\kappa_d)$.

To find mints against a lying server we use one more fact, about formats. It comes from §0, §2, §8 and §15.1 of the specification, which gives its transparent pool in outline, so the clause on parsing is an assumption.

- **L7 (mints).** A header holds a digest of the block's transparent bytes. It also holds a hash of three counts and of the root of a binary tree, of least depth, over a list of words whose length $N$ the counts fix. The bytes parse on their own, in one way, and list $M\le N$ mint outputs $(v_i,d_i,\kappa_i)$ for $`i<M`$. In a valid block the mints are $(id_i,\kappa_i,v_i)$, in this order, and word $N-M+i$ of the list is $cm_i=H^{cm}(\kappa_i,H^{mint}(id_i),v_i)$.

The word $id_i$ is the mint's own identifier. The assumption of single use covers these identifiers too, and collisions include those of the digest. Mint $i$ is *own* if and only if $`\kappa_i=\kappa_{d_i}`$.

A block's *mint row*, which is part of the index, has its transparent bytes, the counts, the root, and an $id_i$ and a path for every $`i<M`$. It passes if and only if the bytes, counts and root hash to the header's words, $M\le N$, and each recomputed $cm_i$ climbs to the root from index $N-M+i$, at the depth that $N$ fixes. Each session reads, in the clear, the mint row of every block from the birthday to its tip, and a failed or missing row is owed. For each own mint in a passing row, the wallet holds $`(pk_{d_i},v_i,H^{mint}(id_i),rcm_{d_i})`$, as a plain note and a fact of that height.

The digest is flat, so a row carries all the transparent bytes of its block. This read grows with the wallet's age and shows its birthday to the server.

## 4. Safety

We use three hypotheses.

- **H1 (approvals).** Whenever the policy of $avk$ is met on a message of a mined bundle, some signature comes from an approval. A member's key may also serve other accounts, but if that approval was for $avk$, then it did one of three things. It ran Check; or it ran the check of a memo format with another $ver$, which pays only addresses of that $ver$ and has the same derivation of $fp$, $K$, $o$ and channel notes, and the same C3; or it put the fee note on a derived key.
- **H2 (ledger).** The assumptions behind L1–L6 hold, as Lemma 1 lists them. They include the extraction of witnesses, which for recursive proofs is a heuristic assumption ([Chapter 7](../../07-recursion.md)).
- **H3 (decapsulation).** The payee's $dk$ does not fail on an encapsulation whose randomness is $H(ovk,fp,cm)$ for a mined $cm$.

H1 covers the account's whole life, because a single lax approval could plant a false channel note that stays usable forever. Theorem 1 needs it only for short payments.

A single decapsulation failure hides the whole sequence of payments that follows it. Hosts choose keys and randomness, and so can search for a failure. A heuristic union bound over $Q$ keys and $Q$ choices of randomness gives probability at most $Q^2\delta$, where $\delta$ is the KEM's mean failure rate. FIPS 203 gives $\delta=2^{-174.8}$ for ML-KEM-1024, so the bound is $2^{-46.8}$ at $Q=2^{64}$, and [reaches 1](../../code/wallets/fee-note-channel/price/bound_terms.out) at $Q=2^{87.4}$. The rate $\delta$ is itself a heuristic estimate, as [Barbosa et al.](https://eprint.iacr.org/2025/1562) explain.

For quantum queries, take one payee's account, with a view root that the attacker did not choose, fix the hashes inside ML-KEM, and call a key *weak* if it fails on more than a fraction $\sqrt{\delta}$ of the choices of randomness. By Markov's inequality, weak keys are on average a fraction of at most $\sqrt{\delta}$. A host must find an index $j$ with a weak key, or a failing value $H(ovk,fp,cm)$ for a key that is not weak. Three indices share a fingerprint only with negligible probability, so the failing values for one $fp$ have density at most $2\sqrt{\delta}$. Two uses of Lemma K2 of [the toolkit for quantum oracles](../quantum-proofs/quantum-oracle-kit.md) then bound the probability by about $12Q^2\sqrt{\delta}$, which says nothing from about $Q=2^{42}$ on.

### Every payment is credited

Two lemmas make the argument of Section 1 exact. The first finds the approval that made a channel note, and the second shows that it paid the same payee.

**Lemma 2 (origin).** Assume H1 and H2. Let a mined bundle spend a note whose $\psi$ opens as in C5. Then the note is the fee note of a lower bundle $X$ with $A=\psi$, and an approval under $avk$ saw $X$ with a fee note of this $pk$ and $rcm$.

*Proof.* The nonce $\psi$ is a hash in domain *cell*, so of the three cases in L1 only the fee note remains. By L3, $A$ also opens on the key that signed the last group of $X$. The two openings agree, so that key is $avk$, and H1 gives an approval in which the device signed this message. By L4 that approval recomputed $A$ on its own key, which is therefore $avk$, and it saw the $\kappa$ in $`cm_{fee}`$. Equal commitments have equal $\kappa$, and so equal $pk$ and $rcm$. ∎

**Lemma 3 (step).** Assume H1 and H2. Let $Y$ be a mined bundle whose approval under $avk$ ran Check, with a short lead on the channel $(fp,K,o)$. Then a lower bundle $X$, whose approval ran Check, has a lead with the same $fp$, $K$, $o$ and $ovk$, and rule R2 for that payment opens the slot of $Y$ to the note that the device displayed.

*Proof.* By L4, $Y$ spends the note of C4 at position 0. Take $X$ from Lemma 2. If the fee note of $X$ had a derived key, then $ak=o$ would equate a derived $\beta$ with $ck_0(fp)$, a collision across domains. So by H1 and C3 it is the channel note of the lead of $X$.

We now have two descriptions of one channel note. Their $rcm$ agree, so they have the same $(K,cm',x')$, and their $pk$ agree, so they have the same $o$. The key $K$ fixes $fp$, and so $ver$. Each format pays only addresses of its own $ver$ (C2, H1), so the approval of $X$ ran Check. The key $K$ also fixes $\chi$, and so $ovk$.

It remains to meet the conditions of R2. The spend's witness opens the same commitment, so its $mk$ is the watched one, and by L5 the epoch word at position 0 is $nf_y$. By L5, L4 and C6 in turn, $`y\le e+1\le e_{\max}+1\le x'`$. The spend, the payment and the change make $n\ge 3$. Last, C2 and L4 put the true position and box in the slot. ∎

**Theorem 1 (credit).** Assume H1 and H2. Let a bundle $Y$, mined at height $h$, have the identifier of an approval under $avk$ that ran Check and displayed the payment $(fp,v,\text{text})$.

- (a) If $fp$ is the fingerprint of index $j$ under $ivk$, and H3 holds, then the note is in $\mathrm{Cr}(ivk)$ of the blocks up to $h$, with $j$, $v$, $x$, the text, and the payer's $K$ and $o$.
- (b) It is in $\mathrm{Sent}(ovk)$, even without H3.
- (c) For any payers, under H2 alone, the credits at height $h$ depend only on the blocks up to $h$. Each is a mined output on the key of its index, has only one reading apart from $o$, and has an $mk$ of its own. Only the payee's policy can spend it.

*Proof.* (a) We induct on $h$. Suppose that the payment is long. By L4 and C2, the mined memo is the one that the device recomputed. Each entry has an output to itself, a payee's note or, for the mark, the change. So $f\le n$, and the entry is listed. The fingerprint fixes $(pk,dg)$, and $dg$ fixes $(j,tk,ek)$, so the payer used the payee's address. When R1 tries its class, $\tau$ matches, H3 gives $\mu$, and each mask cancels. By L4 the pair at $p$ is $(cm,\psi)$. So the payee recovers the payer's $\chi$, $K$ and $o$, and $cm$ recomputes.

Suppose that the payment is short. By induction, the lead of the bundle $X$ in Lemma 3 is credited, with $K$, $o$, $cm'$ and $x'$. So it is watched, and R2 opens the slot of $Y$.

(b) The argument is the same, except that $\chi$ is recomputed from the unmasked $(pk,dg)$, and nothing is decapsulated.

(c) The rules never read a later bundle. A credited first word is a hash in domain *cm*, so its action is an output. Two openings of it agree on $pk$, $\psi$, $v$ and $rcm$, and hence on $k$, $fp$, $x$, the text, $K$ and $j$. Distinct outputs have distinct $\psi$ by L2, and so distinct $mk$. A spend of the note has the payee's $ak$ by L5, so L3 applies. ∎

### Change

A payee is told of a payment by its memo. A restored payer has to recognize its own bundles, and unless one carries a mark it does so by what the bundle spends. So change is safe when the wallet can find the input that paid for it.

**Theorem 2 (own notes).** Assume H2, and H1 with this memo format's Check in every approval. Then held notes are mined notes under $avk$ (for mints, given L7). Let $Y$ be approved and mined, with $id\ne 0$ or a held plain input. Then R3 holds its change, and its fee note if that is plain. R3 holds its channel note if the lead is long, or if the channel note that $Y$ spends is held. With honest hosts, the change and the fee note of every approved, mined bundle are held, provided that every plain input of all these bundles is held on this chain, and not only on a dropped or fake branch.

*Proof.* The first claim holds because R3 tests commitments; Theorem 1(c) covers credits, and Lemma 4(b) below covers mints. For the own mints of the chain's blocks, which are those of the closure, its proof uses only H2 and L7. The bundle $Y$ is own, because L5 shows its held input or C2 forces the mark. By C1, C2 and L4 the record is true. It gives $g$, $v'$ and $w$, and so the change and a plain fee note. A channel note needs the lead's $(K,o,cm,x)$. Entry 1 gives them as in Theorem 1(b), and by Lemma 3 so does the slot under the held $K$. For the last claim, Send puts a plain input or an $id$ in every bundle, and by Lemma 2 the channel note that it spends comes from a lower such bundle, so we can induct on height. ∎

The proviso is needed, as this attack on our protocol shows. Mallory pays Bob, and signs two bundles that make the same note, one with a good memo and one with none. Bob's wallet sees the good one, credits the note, and spends it as the only input of a payment. But the block that it saw was fake, or is dropped by a fork that reaches past his anchor, and the final chain has the other bundle. The note exists there too, so Bob's spend can be mined, but no memo delivers the note to him. His wallet no longer holds the input, does not recognize the spend as its own, and never finds the change.

Waiting to prove until each input is held under the anchor is only a partial cure, since anchors do not cover memos, and a delegated prover need not wait. Section 7 describes an optional format that removes this loss.

Change that the device displayed as kept can be lost in the same way whenever it is funded only by channel notes, by notes handed over out of band, or by *gifts*, notes that a host makes for the account with no memo that delivers them. Such a bundle has $id=0$, since C2 would otherwise force the mark, so by L2 it makes no more value than it spends. The same holds for any later bundle that is funded only by such inputs and the notes so lost. So the notes lost in this way that remain unspent are together worth at most the inputs of these three kinds. The change of an approval under another memo format is lost too. A malicious host can also strand the value on channel notes, $feemax-fee$ each by C3. That value is never displayed as kept, and the host could burn it as a fee anyway.

### Mints

**Lemma 4 (mints).** Assume H2 and L7 for the final chain, and that headers are binding. Let the wallet's headers up to height $h$ be that chain's.

- (a) The true mint row of block $h$ passes, and any row that passes gives exactly the block's own mints. They include every mint whose output carries a mint address of the account.
- (b) Each own mint is a mined note with a $\psi$ and an $mk$ of its own. The reader computes its $mk$, and only the policy of $avk$ can spend it.
- (c) Let $h$ be at or above the birthday. An unedited state of an honest copy, whose tree cursor has passed the epoch of $h$, holds all own mints of block $h$.

*Proof.* (a) The true row passes by L7. If a row passes, its bytes, counts and root are the block's, so $M$, $N$ and all the $(v_i,d_i,\kappa_i)$ are true. The index and depth are then those of word $N-M+i$. Every node above that word is a hash of its two children, and two paths to one root from one index and depth start from the same word. So the recomputed $cm_i$ is the block's, which fixes $H^{mint}(id_i)$. The test for an own mint reads only $d_i$, $\kappa_i$, $avk$ and $vr$, and a mint address $(d,\kappa_d)$ passes it.

(b) The held note has commitment $cm_i$. No $\psi$ occurs twice, by L2, and $mk$ hashes $\psi$. Its $nk$, $\beta$ and $rcm$ come from $vr$ and $d_i$. The witness of a spend opens $cm_i$, so it has this $\kappa$, $pk$ and $ak$. By L3, $ak$ opens on the key whose policy signed, which is therefore $avk$.

(c) Take the last session that raised the cursor past that epoch. It held the first header that commits to the epoch's tree, which lies above $h$ (L5, S2). It owed nothing (S1), so it read a passing row for its block at $h$. The cursor stays only while that header does (S4), and the header binds the block, so the block has stayed too. Hence the row was tested under the final chain's header, (a) applies, and S4 has kept the facts. ∎

A mint on $\kappa_d$ that gives another index is not found. Mints to one address share $ak$, $nk$ and $rcm$, as they do on [the recursive ledger](../systems/recursive-pruned-ledger.md).

### One honest session is enough

A lying server can omit an item, and the wallet cannot tell at the time. So Sync never takes a server's word as final. A false list leaves a false digest, which makes the next honest session reread it, and a claim that a note is unspent becomes final only with a proof.

**Theorem 3 (sync).** Assume H2 and L7 for the final chain, a birthday below every marked bundle and every note of the closure, and binding headers and digests. Let the saved state come, unedited, from sessions of honest copies with servers that lie freely and show any blocks, valid or not. Let $\Phi$ be the least set of notes that has $\mathrm{Cr}(ivk)$, the own mints, and the change and plain fee note that R3 gives in each bundle that has the own mark or spends a plain note of $\Phi$.

Then a session on the final headers and the true index ends. Up to its last closed window, it holds only facts of the closure, and it holds all of $\Phi$. If held channel notes are spent only at position 0, beside a mark or a plain note of the closure, then it holds the whole closure.

*Proof.* Call a height *true* if the wallet's headers up to it are the final chain's. By L5 and binding, a row that passes S1 at a true height has the fields of a mined version, and an epoch tree under a true first header is the final chain's. Saved states keep three invariants.

- (i) Facts at true heights are in the closure, and the spends recorded there are true.
- (ii) If a stored digest is the true one, and its window ends at a true height, then all credits up to that height are facts, and all marked bundles have been read as own.
- (iii) Take an epoch $y$ below the tree cursor whose tree has a true first header, and a plain note that is held at a true height. If the final chain spends the note in epoch $y$, then the spend is recorded, with all that it gives.

*A change of headers.* By S4, a fact, a spend, a digest or a tree stays only if its block does, and then so do all lower blocks and what rests on them. What stays lies at a height that is true after the change exactly if it was true before. A height that becomes true has nothing stored, and the cursors fall below it. So all three invariants survive.

*New facts.* Each new fact passes the tests of R1–R3 on rows of its own height and on lower facts (S1), or is an own mint in a passing row. At a true height the rows are true and the lower facts are at true heights, so (i) follows by induction on height, with Lemma 4(a) for mints. A recorded spend shows the note's nullifier in a true row, so it is a spend of that note by L5.

*A session that owes a row* adds facts, stores no digest and lowers the tree cursor to its lowest new fact. So (ii) is untouched. In (iii), a new note is born at or above the cursor, and by L1 it has no spend in a lower epoch.

*A session that owes nothing,* for (ii). Let it store a true digest for a window that ends at a true height. The digests are chained, so the stored digest below the first window that it read is true, and so are the lists that it read up to this window (S3). Below the first window we have (ii) already, and above it we induct on height. Every key was tried on every item. Where $m$ equal items match, the session has $m$ distinct true rows with these bytes (S1), and so all of them. The further reads are true, so R1 and the test for marks give what they give on the chain. For R2, the watched credit lies lower (L5, L1, L2), so it is known, and the rounds went on until nothing was new. Its watch was tried at this height unless a spend was recorded below it (S3). Such a spend would lie at a true height, and by (i) it would be a second spend of the channel note, against L2.

*The same session,* for (iii). Let the note be spent in epoch $y$, below the new cursor. If the note was already held at that true height and $y$ is below the old cursor, nothing has changed. Otherwise S2 looks the note up in the tree of $y$, unless a spend is recorded in a lower epoch. That spend would lie below the tree's true header, so again (i) and L2 rule it out. The tree has $nf_y$ (L5), so absence cannot be shown and the session read the head for $nf_y$. Nothing is owed, so that head passed S1, at a height in epoch $y$. It is true and lies above the note (L1), so the spend was recorded once all that it gives had been read.

*The honest session* first discards all that is not true. Heads fix $n$, $f$ and the lengths, so each read names a true row, and by Lemma 4(a) the true mint rows pass. So nothing is owed. Each round but the last adds a fact of the closure, which is finite, so the session ends, with true digests and with every committed tree below its cursor. By (ii) it holds $\mathrm{Cr}(ivk)$ and what R3 gives in marked bundles without a channel note, and by Lemma 4(a) it holds the own mints. For the rest of $\Phi$, induct on height. Let $Y$, mined in epoch $y$, spend a plain note of $\Phi$, which is lower and so is held. If $y$ is below the cursor, (iii) applies. Otherwise the note is looked up in the open epoch $y$, where the true index gives $Y$, unless a spend is recorded, which is $Y$ by (i) and L2.

Under the last hypothesis, every own bundle has a mark or spends a plain note of the closure. The same induction then finds every own bundle, and its head is kept. Its channel note comes from entry 1, which was read with the bundle, or from the slot under the $K$ of a lower channel note. That note is held, and it is tested against pair 0 of the kept head. ∎

Until the wallet meets an honest server, lying ones can hide its receipts. The birthday matters too: a late one, which the wallet takes on its host's word, hides whole channels, and the change from earlier notes.

### Liveness

A channel should not stop its payer from paying. Here a payer who has the full address can fall back on the long form.

**Proposition 4 (life).** Assume H1, H2 and honest hosts.

- (a) A copy that holds the inputs of a built bundle, whose groups open on $avk$, can reopen its descriptor $A$.
- (b) Take a request with full addresses of this format that pass the key test and with no two equal payments, which is funded by notes that are held under the anchor and are not channel notes, closes nothing, and stays within all caps with one more input. Then Send adds no wait or refusal to the ledger's, and Check passes.
- (c) On one branch, with no upgrade or expiry and within the caps on age, only the payer's approvals or transparent keys can void a request up to $`e_{\max}`$.

*Proof sketch.* (a) The record gives $rest$, and so $\zeta$ and the $\beta$ of each position that is not a spend. The range holds all groups, so $n$ and $\zeta$ give $\gamma$. Spends are recognized by their nullifiers (L5), and bring their own $\beta$. (b) A free channel note meets C4–C6, and the long form needs no read. No definition is circular: $\psi$ gives $cm$, then the fee note, then $rest$ and $A$, and then the memo. (c) This is L6, since every input, the channel note included, has an $ak$ that opens on $avk$ (L3). ∎

Forks do get in the way. If a reorganization drops a bundle $X$, a short payment that follows it has to wait. If $X$ is then mined at another fee, its channel note has another commitment, and the short payment needs a new approval. A dropped plan locks its channel note for up to four epochs. And a restore recovers only compact addresses, which is why the user keeps the address strings.

### The ledger facts

It remains to derive L1–L6 from [the specification](../systems/recursive-design-specification.md). This part is for a reader who has that page open. The sign § names its sections, square brackets name its checks, and T1 and T2 are Theorems 1 and 2 of Appendix D on the same page. There our $A$ is $`A_{c-1}`$, and $`cm_{fee}`$ is $`cm_{chg}`$. We write $E=4096$, and $vbal$ for a bundle's public balance. V and S are the statements for value and for signatures (§10), and $\alpha_i$ and $`\alpha_{fee}`$ are the words that fix an action and the fee note (§5, §6). A *section* is a bundle's transparent part, a *ground* is a single-use input from which its nonces are derived, and a *pad* is an output's $\psi$.

**Lemma 1 (ledger facts).** Assume the following.

- (a) The chain is witnessed in the sense of Appendix D, with groups of four, $`n_{\max}=4095`$ and lag 511 (§16). There is no virtual action, and in every consensus branch S uses a quorum, with its seats read in sorted order (§15).
- (b) The transparent pool meets the duties [2], [lnFund] and [lnOnce] of §15.1. What a section pays out is the sum of its public outputs and mints, none of them negative.
- (c) A device derives the identifier from its request, hashing the lengths of the request's own lists. Numbers are 64-bit limbs, the range lies among the listed descriptors, and a group has at most four actions. The run passes [dCell], [dSome] and [dLen] of §7. What it *saw* is what the request holds, and it *signs* if it signs the message of L3.
- (d) There is no collision, counting the hash of the epoch trees (§13), the calls that give each key, note and nullifier named, and, for L6, the calls of the request and its witnesses.
- (e) For L6 only: proofs are complete, and every group lies in an approved range whose signatures, or the host's under its one-time key, pass [57] to [60]. The prover has the plan, the opening of the policy with its key paths, and an archive. *Honestly built* means that the groups follow §4 to §6 on inputs with distinct $cm$, where the $pk$ of each input opens on the $ak_i$ of its position and an $nk$ that the prover has. They also pass [count], [vbal] and the ranges of §10, fit the fields of §17, balance, clear one ground, and give the pads distinct randomness. In L6, $id$ stands for any input of the section.

Then L1–L5 hold, and L6 holds in this form. On a chain of $h$ blocks, take the anchor of the first $\ell\le h$ blocks, of epoch $e$, with $`h<(e+2)E`$ and with $`e\le e_{\max}`$ in every group. (The choice $\ell=h$ meets the first bound, as then $h\le(e+1)E+511$.) Let the inputs be leaves of blocks below $\ell$. Let the epochs from birth to $e-1$, summed over the spends of a group, number at most the reads that §16 allows. Take any $fee\le feemax$. Let block $h$ hold this version alone and pass [branch], [expiry], [mint], [room], [85] and the size limits, and let the transparent pool accept it if the chain spends no input and does not use $id$. Then the block is accepted, unless the chain spends an input or uses $id$.

*Proof.* By (d), a hash value fixes its domain and arguments, and is not 0. So the identifier fixes $n$, $id$, the descriptors and the memo, since §8 hashes the counts that fix the shapes of the trees. A descriptor fixes its opening, each $\alpha_i\ne 0$ fixes the action's kind and $cm$, and $cm$ fixes $(\kappa,\psi,v)$.

*L1.* By T1(b), a spent $cm$ was made in a lower block. The leaves of a block are first words of pairs, fee commitments and mints (§9), and the first words of spends lie in another domain. The checks [g0], [g1] and [cmF], with §2, give the three forms of $\psi$.

*L2.* The first sentence is T1(d) and (c). Every bundle has a ground, by the proof of T1, and if $id=0$ it is a spent $cm$, by [hasU]. By [2], $id=0$ means either no section and $vbal=0$, or a section with no input, which by [lnFund] pays out between 0 and $vbal$. By T1(a), the outputs and $w-fee$ sum to the inputs less $vbal+fee$. So they and the section's mints are together worth at most the inputs.

*L3.* The check [sOpen] opens the four $ak_i$ on one $avk$, and [cell] opens the same descriptor on the $ak$ of each spend. The checks [sLo], [sHi] and [sSig] give signatures on the message that hashes the identifier and a range holding the group. By [57] to [60], their keys sit at $\max(1,t)$ distinct seats of the policy, where $t$ is its threshold.

*L4.* The first sentence is (c), since a run recomputes on the host's one-time key only where it does not sign (§7). In each group of the range, [dCell] and [cell] open one descriptor. So device and witness agree on $`e_{\max}`$, on every $\alpha_i$ and on $`\alpha_{fee}`$, and on both sides a zero marks an unused position or a missing fee note. Hence kinds, positions and $(\kappa,\psi,v)$ agree, the device's $(rcm,pk)$ opens $\kappa$, and both have the same $(\kappa,w,feemax)$ in the last group. The checks [xe] and [x1] give $`e\le e_{\max}`$, and moving a proof to a newer anchor keeps $e$. The bounds on $fee$ are [fee] and [capw]. By [rng] and [wmax], $`v,w\le\mathrm{MAX}<2^{51}`$ (§16), and by [count], $n\le 4095$.

*L5.* In block $h$ of epoch $y$, [idx] and [known] give $e\le y$, and [age] gives $y\le e+1$. The word dated $y$ goes into the epoch tree (§4, §13). A spend shows nullifiers of its $mk$, by [g0] and [g1]. Conversely, a shown nullifier of $mk$ is neither a $cm$ nor a pad, by its domain, so the action is a spend, and the word fixes $mk$ and its four inputs.

The header's tree (§8) is hashed with its counts. It has a leaf for each bundle, which hashes $e$, $fee$, $`cm_{fee}`$, the identifier and a tree of the pairs. It also has a leaf for each stamp, or proof of some bundles, which hashes its count and anchors with the evidence. The header of block $h$ also holds the anchor of epoch $e_h=\lfloor\max(h-511,0)/E\rfloor$, which chains the trees of the epochs below $e_h$ (§9, §13). So the tree of epoch $d$ enters at $h=(d+1)E+511$, which is 512 blocks after the last block of $d$. Absence proofs are the ports and reads of §13.

*L6.* S has a witness by (e), and reads no anchor, epoch or fee. The checks of V on openings, grounds, sums, ranges and pairs hold by construction, and leaves have paths. By T2(a) the chain shows no nullifier of an input. So for each epoch from birth to $e-1$, the nullifier, being neither 0 nor all ones, lies strictly between two neighbors in the epoch tree. These share a block of four, and §16 gives enough levels and ports.

For [nodup], words in different domains differ. Inputs have distinct $\psi$ by T1(d), and so distinct $mk$, and the two nullifiers of a spend differ in epoch. Pads differ as their randomness does, and commitments as their $\psi$ do. A hit in [p0] or [p1] would be a word shown earlier, but [nodup] rules that out for this bundle and T2(b) for any other. The checks [age], [idx] and [known] hold because $`\ell\le h<(e+2)E`$, the checks [1] and [one] are immediate, and the rest are assumed. ∎

Theorems 1 to 3 and 5 of [the ledger from hashes and signatures](../systems/hash-signature-ledger.md) give the matching facts for a simpler model, without mints, quorums, headers, expiry or rules for the transparent pool.

## 5. Privacy

Two things could give a payment away: the bytes of its memo, and the behavior of the wallets, such as whether a payment is long and how many rows a reader fetches. We first argue that the bytes add nothing to a stated *leak*, which describes that behavior. Then we look at what the leak tells each party, which is a good deal more than the base leak of Section 2.

### Masks never repeat

The memo masks its fields with hash values, as in a one-time pad, and the danger for a stateless wallet is to use a mask twice. So every mask depends on a value that the ledger keeps unique. Call the hash input of a mask its *point*.

**Lemma 5 (masks; no repeat).** Assume L2, honest hosts and no collision, and let $H$ and $F$ be random oracles.

- (a) No two mined memos share a point, and each point that is ever used masks only one plaintext.
- (b) Among $m$ entries under one tag key, two share $(\nu,\tau)$ with probability at most $m^2 2^{-65}$.
- (c) Let $ct$ have 250 bits of min-entropy over the randomness of encapsulation, under each key that passes the key test. Take $b$ entries of honest payers, for distinct payment notes. As long as no query of the adversary contains a payer's $ovk$, two of them share $ct$ with probability at most $b^2 2^{-251}$.

*Proof.* Each point contains a domain and one of $A$, $N_r$ and $cm$. By L2 these differ between mined bundles, entries and outputs. The versions of one approval share their memo. Across approvals, mined or not, $A$ and $cm$ each depend on randomness that is hashed from the whole input, $cm$ through its $\psi$. So equal points come from one request, which fixes the orders and the memo. For (b) and (c), the $\nu_r$ and the KEM's randomness are oracle values at distinct inputs. ∎

A malicious host can find two equal $\nu$ in about $2^{32}$ steps. Theorem 3 survives this, because S1 demands distinct rows for equal list items.

### The leak

What a server sees depends on exactly how a wallet reads, so we fix a client. It uses the sessions of [the non-spend page](../sets/pruned-epoch-nonspend.md). It pads the numbers of lookups, rows of epoch trees and heads to powers of two, and does not pad its reads of entries and pairs. It reads the pair of every matching entry, whatever later tests say. Within a session it fetches a row each time that it needs it, and in later sessions a cached row serves only the purpose for which it was fetched.

The reader of Theorem 3 differs from this client and shows the server more, as do the readers of our games and our prototype (Section 7). So Theorems 3 and 5 are about two different clients.

To define the leak, run the client with its caches and locks on *names* in place of keys, with the channel note added to each request. The leak is what this run shows, together with all that revealed keys derive. These are the main cases.

| Whoever sees or holds | Learns |
|-|-|
| The chain or the mempool | The ledger's leak, with actions in their published order; $ver$, the text sizes and $f$; refusals, and waits for a lock or a sync |
| A tag key | Which entries are of its class, and their $j$ |
| A full address, or its tag key with the $ovk$ of an entry to it | How to make payments that the address credits |
| A channel key $K$, which the payee's $ivk$ or the payer's $ovk$ gives | The channel's values, $x$, texts, positions and $o$; the openings and nullifiers of its channel notes |
| A payment's $k$ and the compact address | That payment |
| A prover's input | The witnesses, with $o$ or $ck_0(fp)$, which repeat exactly when the channel does |
| A request to the device | Its addresses, texts and evidence, and the keys of its groups |
| A host | The whole account |
| An honest server's view | Times, network endpoints, cursors and the first window read; counts of reads by table, epoch and round, and so each receipt and its kind; row widths; the size class of each send |
| A lying server's view | Also the positions that the client needed, and the outcomes |

### The bytes add nothing to the leak

A masked field is easy to simulate: show random bytes, and program the oracle if the key is revealed later. The ciphertext is harder. It travels unmasked, so it must not show whose key it was made for.

The property that we need is strong pseudorandomness, or SPR-CCA, as in [Xagawa's](https://eprint.iacr.org/2021/1323) study of anonymous KEMs. An attacker gets one $ek$ and one pair $(ct,\mu)$, and may have other ciphertexts decapsulated. The pair is either real, or a *sample* ciphertext drawn without any key together with a uniform $\mu$. Let $`\epsilon_{\mathrm{SPR}}`$ be the advantage in telling which, as a difference of probabilities. Lemma X in Appendix D of [the standard-parts design](../systems/standard-parts-design.md) shows that Xagawa's bound on it applies to ML-KEM-1024.

A ciphertext also cannot be reprogrammed. If the payee's $dk$ is revealed later, the ciphertext already shown must decapsulate under it, so the simulator has to know that payee in advance. Call an entry *named* if, when it is first shown, its address is given by the leak or by a *hint* from the adversary. Part (b) of the theorem compares two plays, and needs no hints.

The ledger's own words are handled as in [the recursive design's privacy proofs](../zero-knowledge/recursive-privacy-liveness.md). There a machine Leak runs the honest code on formal terms, a simulator shows a random word for each new term and programs the oracle when a term opens, and Theorem A bounds the difference from the real game. Our wallet derives some keys and randomness differently, and masks fields with hash values. The next lemma shows that the method still applies. We use that page's words *node*, *open*, *known*, *secret*, *opaque*, *decoded*, *guard*, *point* and *Bad*, and its counts $Z$ and $Q$.

The lemma takes an *ideal KEM*, which is a table. It gives each address a fresh word in place of $H(ek)$, and each honest entry a fresh $\mu$ and a $ct$ from a sampler that the simulator can run, all with 250 bits of min-entropy or more. It shows the word of an address to whoever knows the address, or $ik$ and $j$. It shows $ct$ and $\mu$ to whoever knows the address, $ovk$ and $cm$, and shows $\mu$ to whoever knows $ct$, $ik$ and $j$. A holder of an address may ask for a fresh pair, which the table records for that address. Any $ct$ that is not recorded for an address decapsulates to a hash of $ik$, $j$ and $ct$, as with implicit rejection. Theorem 5 pays for the step to ML-KEM.

**Lemma 6 (the ledger's part).** Take the game of Theorem A with single accounts and an ideal KEM, whose honest keys pass the key test. Let $F$ be a random oracle, and let the honest code follow Section 3. Add moves for Issue, Send and Sync, each on a saved state that the adversary names, which show an address, a refusal or a wait, and the tables and counts of the client's reads. Stop the game if two tags or own marks of honest plans, under one key and with different $N_r$, have equal $\nu_r$, or if a test of a tag, an own mark, a class or a list item, or the opening of a box or a record, does not follow the terms. Then Leak and the simulator extend to this code, with error at most $QZ/2^{250}+QZ'/2^{116}+QZ''/2^{80}$. Here $Z'$ counts the key indices, the address indices and the entries, and $Z''$ the short payments that are planned by accounts whose $vr$ is known.

*Proof.* The proof of Theorem A uses the honest code only through its Lemmas H1 to H4, and we check them in turn.

*New nodes.* Section 3 adds hash nodes, and some values that are read as numbers. The values of the KEM's table are opaque nodes, which are shown and never opened. The class word $ik_0(q,j)$ and the words that order the entries are decoded nodes, which Leak draws and sends when they open, as it does for signing keys. Leak also draws the positions other than that of a spent channel note. The key indices $ck_1(g)$ and $ck_3(g)$, which have 120 bits, are opaque nodes, and so is $j$, which has 116 bits given its class.

*Masks.* A mask is a hash node that no hash reads. In honest plans it hides one plaintext: its point holds $A$ or $cm$, these are distinct nodes for plans with different inputs or randomness, and equal inputs and randomness give the same memo. A host that sends malicious requests knows $vr$, and chooses the plaintexts and encapsulates by itself, so its memos consist of written words. We add the masked fields of honest plans to the opaque nodes. Such a field gets a uniform value of its length, and opens when its mask does. Then Leak shows the plaintext, and the simulator programs the mask's point to the field plus the plaintext. A uniform mask and a uniform field give the same joint distribution, whether or not the plaintext was known before.

*Lemma H1 (guards).* A hash node that is not open needs a secret opaque argument. It has a secret argument, and this is opaque because no hash takes a decoded node as an argument. What a hash may read is a number computed from one, namely a class, a position or an order, and that counts as a plain word. Each such hash has an opaque guard until it opens. For the tag key $ik_1(\text{class})$ it is $ik$, and the key opens, class included, once $ik$ is known. Positions and orders enter only the ledger's own hashes, as in Theorem A, and the hashes over the memo, which we treat below. We count a node in Bad only if it can be the last guard of some hash, and we need these to be long. Indices are paid for by the second term of the bound. The other short values are the masked fields, the filler of an unused slot, the tags and the own mark, which only the hashes over the memo read, on the way to the transaction identifier. We make these hashes a single node, whose arguments are the descriptors and the whole memo, since no move shows an inner one before a release shows the memo. While $A$ is secret it guards that node, and a move that shows the memo shows $A$. So we make the node $`F_z(\nu_r)`$ of a tag or a mark only when $A$ becomes known. Then $\nu_r$ is open, and the new node is either open or guarded by its key. If $ck$ is secret, the masked $rest$ is a secret word. Only the moves that show $vr$ show $ck$; a prover sees some values $ck_i(\cdot)$, which are nodes of their own. So if $ck$ is known then so is $vr$, and a field is secret only through a secret $A$, $cm$, $\psi$, tag key or address. A secret $A$ is a guard. No move shows an output's $cm$ before its $\psi$. So for a field of an entry, a secret $cm$ or $\psi$ leaves a word-long field secret, and a secret tag key or address leaves the masked $j$, of 128 bits, or $ct$. The record and the filler are open once $ck$ and $A$ are known. That leaves the slot of a short payment. If any of it is secret then so is $\varepsilon$, which has at least 80 bits. It can be the last guard, against a prover that is shown $A$ and the identifier but not the payee's group, and the third term pays for it.

*Lemma H2 (points).* Its proof uses only guards and Bad. Each pair of a word and a node causes Bad with probability at most $2^{-250}$, $2^{-116}$ for an index or a masked $j$, or $2^{-80}$ for such an $\varepsilon$.

*Lemma H3 (tests).* Issue branches on classes. Send branches on numbers, locks and the equality of nodes with words of the chain. Check compares a request with its recomputation, and tests an adversary's $ek$ as a plain word. Saved state is a list of nodes and numbers, so the adversary's choice of it is one more argument of a move. A reader compares a short value with a word only when it tries a tag, the own mark, a class or a list item, or opens a box or a record, and these tests follow the terms until the game stops. A position that it unmasks with the wrong key is a fresh uniform number, which Leak draws as a decoded node.

*Lemma H4 (honest steps pass).* The proofs accept any $\beta$, $nk$, $\zeta$ and order, and compare each opening with itself.

The words for the order and for the mask of the sums still depend on the plan's secret randomness, so they never open. What changes is the output of Leak: a descriptor $A$ now opens to whoever knows $vr$ and the bundle, and a channel note opens to whoever knows $K$ and $o$. ∎

**Theorem 5 (privacy).** Assume the following.

- *The primitives.* Proofs, signatures and hashes are ideal, including the hashes inside ML-KEM, and $F$ is keyed BLAKE3. Seeds have 256 bits of min-entropy, $ek$ has 255, and samples have 250. For each choice of randomness and each key that passes the key test, $ct$ has 250 over the hashes inside ML-KEM.
- *The network.* Running times and the links to devices are hidden, and headers lie on valid branches. Private reads are ideal, so that a server sees only the table, the number of reads and their widths. A read gives the true row or none, except that a server which knows the word asked for may give any answer.
- *The scope.* The ledger and the moves are those of the game in Lemma 6. That is the game of Theorem A, on the recursive ledger's model, which is simpler than the specification. Accounts have one signer, and bundles have one range. Wallets use the nullifier list, a host that sends malicious requests knows $vr$, and each $id$ is the account's own. No note is handed over out of band, and the read of mint rows is left out.

Take a classical adversary that makes $Q$ oracle queries and adaptively chooses reveals, saved state, drops, forks and lies. Let there be $a$ addresses and $b$ entries.

(a) Suppose that the hints are true, and that each reveal of $ik$ or $ovk$, directly or through $vr$ or a host, opens only named entries. Then the adversary's view can be simulated from the leak and the hints, with error at most

```math
3ab\,\epsilon_{\mathrm{SPR}}+(Q+a)(Q+b)\,\delta+\eta.
```

Here $\delta$ is the mean failure rate, since oracles give both the honest keys and the randomness. The term $\eta$ collects $2^{-64}$ for each trial on a list, and the terms of Lemmas 5 and 6, in which the width of a key index is that of Memo in [the specification](../systems/recursive-design-specification.md). Lemma 6 counts the values of nodes in its own $Q$, so its terms include the birthday terms for keys and indices. The term $\eta$ also has $2^{-80}$ for each bundle that closes a channel, where the payee unmasks an unused slot, whose ten bytes could by chance be the true box of a long payment to it.

(b) Now allow those reveals at any time. Let the adversary give two alternatives for each call, referring to an honest address by the number of its Issue call. Run both plays on names with common randomness, and halt the game before their leaks differ. Then the advantage in telling the two views apart is at most twice the bound in (a).

*Proof sketch.* (a) By Lemma 6, the simulator can draw each word of the ledger and each keyed field except $ct$ uniformly when it is first shown, and program the oracle when its key opens. What remains is to pass from the ideal KEM to ML-KEM, and to bound the chance that the game of the lemma stops. The key $tk$ opens $\tau$ and $j$; $\mu$ opens $p$ and $\chi$; $K$ opens the box, $o$ and the channel note; $ck$ opens the record; $ovk$ opens $(pk,dg)$, the position and the KEM's randomness; and $ik$ opens the seed of $dk$.

The simulator makes a key pair for an honest address when it is first named. An entry to an address of the adversary is always named, and uses the $ek$ given. A named entry gets a real encapsulation, and any other gets a sample.

Three steps each cost $`ab\,\epsilon_{\mathrm{SPR}}`$. In each, the reduction guesses an address. It reads honest ciphertexts from a table indexed by $ek$, which costs the term in $\delta$, and passes all others to its decapsulation oracle.

1. Replace $(ct,\mu)$ in the unnamed entries, one by one. Their $dk$ and their randomness never open. The SPR attacker is given $ek$, so a sample stays convincing if the tag key or the address is revealed later.
2. In a named entry to an honest address, not even a holder of the address queries $\mu$ before $ik$ or $ovk$ opens. So $\chi$ stays hidden, and $p$ shows only where the leak gives it.
3. The adversary does not query $H(ek)$ until the address, $ik$ or the $ovk$ of an entry to it opens. For once all entries to the address are replaced, nothing shows $ek$: a ciphertext of the adversary passes re-encryption only by chance, and otherwise gets the rejection key.

It remains to see that honest readers branch as they do on names. A foreign list item matches only by chance or as a copy. An entry to an address of the adversary that reuses an honest $(j,tk,ek)$ makes their owner read its position, which the leak gives to the payee anyway, and then fails to open, since $K$ binds $fp$. Unless its payer or payee is corrupt, a copied or altered entry gives a fresh $rcm$, and under a new $N_r$ it gives two uniform bytes for $p$. And by L3 and L5, a word of an honest payer appears only in an approved bundle.

(b) Give hints for the entries that go to the same address in both plays. A reveal that opened any other entry would make the leaks differ. So (a), which holds jointly with the run on names and its randomness, applies to both plays with one simulator. ∎

We conjecture that with ideal hashes, sending $ct\oplus H(H(ek),N_r)$ removes the limit on reveals in (a) for addresses that the adversary does not hold, at no cost in length, since the simulator could then choose $ct$ later.

We [compute](../../code/wallets/fee-note-channel/price/bound_terms.py) the terms as follows. At the failure rate of Section 4, with $Q=2^{64}$ and far fewer addresses and entries, the term in $\delta$ is about $2^{-46.8}$. The 64-bit tags contribute more. Over ten years at 33 payments per second, a fifth of them long, a wallet meets a false match on the entry list with probability about $2^{-21}$, and each watch meets one on the nullifier list with probability about $2^{-31}$. Summed over $2^{21}$ wallets, the first of these reaches 1. The last term of Lemma 6 is larger still at this $Q$. It is $2^{-16}$ for each short payment that is planned by an account whose $vr$ is known, and $2^{16}$ such payments use it up. The middle term of that lemma comes to $2^{-18.5}$ over the ten years, with one key index for each payment. It reaches 1 near $Q=2^{82.5}$ and the term in $\delta$ near $2^{87}$, well short of the $2^{128}$ classical queries of [profile P1](../../conventions.md#profiles-p1-and-p2).

The term in $`\epsilon_{\mathrm{SPR}}`$ can give out sooner. Xagawa's Theorem 4.1, which also covers quantum queries, has a failure term of about $80Q^2\delta'$, since by Lemma X a query to ML-KEM's hash counts against two of its oracles. Here $\delta'$ is the rate at the worst message, which is at least $\delta$. At the heuristic $\delta'=2^{-169}$ that Appendix D of [the standard-parts design](../systems/standard-parts-design.md) quotes, the term is about $2^{-35}$ at $Q=2^{64}$. With the $2^{31}$ entries of ten years, $3ab$ times this passes 1 at five addresses. With $2^{20}$ addresses it reaches 1 near $Q=2^{55}$, or $2^{58}$ if $\delta'$ were as small as $\delta$. At the bound of $2^{-95}$ that the appendix quotes, proved from Module-LWE, it does so near $2^{18}$. For classical queries, Lemma X multiplies the advantage against Module-LWE by up to 6, so the theorem multiplies it by $18ab$, which is then $2^{55}$. That advantage is taken against reductions that run all honest parties and make one encryption for each query to ML-KEM's hash. Theorem A′ of that appendix pays for failures once per key against classical attackers, but it is for another wrapper, and the sketch above does not use its method.

The theorem leaves out real hash functions, timing and fake headers. Fake headers do leak. Under them a server can show the wallet one of its own pending bundles with a pair or the fee altered. Whether the wallet can then fund its next send shows whether that pair was the change, or whether the fee note was plain. The record's mask is a plain xor, so the server can also flip bit $i$ of the masked $w$ and raise the fee by $2^i$. The fee note still recomputes exactly if that bit was 0, as [the prototype shows](../../code/wallets/fee-note-channel/prototype/hostile.out). Each probe gives one bit per send, and can be repeated.

Real proofs and reads need further assumptions. The private reads rest on key-dependent Ring-LWE, which Appendix A.4 of [the non-spend page](../sets/pruned-epoch-nonspend.md) states after [Sabhnani and Wu](https://eprint.iacr.org/2026/1816). Ignoring the key dependence, the two instances on that page [have block sizes 746 and 599](../../code/sets/pruned-epoch-nonspend/lattice_sizes.out) by the core-SVP estimate, against 624 for ML-DSA-65. That counts [the primal attack alone](../../conventions.md#the-two-formulas). A coefficient of the second instance's secret is 0 [with probability 0.79](../../code/sets/pruned-epoch-nonspend/sampler_terms.py), and we have not priced hybrid attacks on it.

### Who learns what

Take an outsider, who has no key, address, note, witness, request, plan or disk, and neither pays nor is paid by an honest party. Under the assumptions of Theorem 5, it learns no key or text, and it learns about values only through public balances, transparent parts, fees and refusals. With honest servers, even $ivk$ identifies none of its account's spends, except those of channel notes in payments to itself. But the protocol does not have Zerocash's ledger indistinguishability. Here is what each party does learn, most of it beyond the base leak.

**The chain** sees which payments are long. Suppose that Alice has one channel note for Bob and one for Carol. She pays Bob, and pays again before that payment is mined. The second payment is long if it is to Bob, and short if it is to Carol, so its length says whether the two share a payee.

A later payment can also be long because of a draft, a delayed or dropped version, an interrupted sync, an earlier payment with $x=0$, or an idle year. It is long if it does not lead its batch, or if its bundle closes a channel. In [a simulation](../../code/wallets/fee-note-channel/leak/class_links.py) of payments at random times, idleness makes about a third of later payments long if they come yearly on average, and 2% if quarterly. A burst leaves spare channel notes, and so affects later lengths too.

The chain also learns from $f$, to within one, how many of a bundle's actions are inputs. In a payment with $f=0$ or a slot text, it knows that position 0 spends a fee note under a year old. A reorganization, or a lock that a copy has not seen, can delay or void the next payment to the same payee, and **the mempool** sees blind copies show the same nullifier.

**Whoever asks for addresses** collects tag keys. If it has no server, key, witness or acknowledgment of a payment, it cannot link addresses until two share a class. With intact state that never happens below $q$ issues, and beyond $q$ it is certain. Among $a$ blind issues it has probability at most $a^2/2q$, and 0.39 among 64.

With $q$ requests the asker gets every key not yet issued, and so the number issued before. For the rest of the account's life it can see long payments arrive under those keys, link the account's public identities, and as a miner censor those payments. Two copies that are blind to each other are linked much sooner: 64 requests to each, which neither answers with a repeat of its own, yield a common key with probability 0.64.

**The holder of an address** sees every long payment to its class, including each reopening of a channel. It can also put the tag key into addresses of its own, so that payments from its customers make the victim read.

**A payee** learns $feemax$, and sees the bundle that closes the channel. It sees the same $K$ and $o$ in all of one payer's payments to an address, even if $x=0$. With the help of a lying server, it can find the payer's network endpoint, and force a long payment at will.

**An honest server** gets no query for an address or an incoming channel, since these are tried on the public lists. But it can chain a wallet's sessions by their heights. It sees the send sessions, the number of rounds, the reads of the wallet's own long entries and the count of its recent outgoing channels, and it can infer $q$ from the time that trials take. It sees a close, as one more read of a pair by the payee. When the wallet finds a note late, or fetches absence proofs that it did not keep, the epoch trees that it reads show the note's age. In key mode it would see the counts of channels too, both ends would need the same row, and $x$ would tell the payee $`e_{\max}`$.

The server also sees any read that an attacker provokes by grinding a bundle until 8 listed bytes match an item that the wallet tests. The target is the $\nu$ of an entry, whose $\tau$ the attacker copies, or a watched nullifier that a pending payment has shown or that $K$ gives. Matching one of $m$ values takes about $2^{64}/m$ tries, which is $2^{33}$ against ten years of entries at 33 payments per second. The proof of Theorem 5 counts such an item as a copy, which the leak covers, so $\eta$ has no term for it.

**A lying server** can list an old entry again, at no cost and at any later time, and see which wallet reads. The rereads that it forces show the birthday and past receipts, and show the next server who was lied to.

**A prover** learns the channel's previous bundle, and can link the payments of one channel by $o$ and those of one account by $nk$.

**A service that hands out addresses** for an account needs $ik$ to run Issue, so it can also read the account's receipts.

This list is not complete. The ledger's own leak comes on top, and the finite $`e_{\max}`$ dates an approval. The always-long variant removes the items for the chain and the mempool, except for what $f$ says about the inputs. But it shows every arrival to the holders of an address, so it loses *leak* as well.

## 6. Cost

What the channel note chiefly buys is block space. With a fifth of payments long, which we assume throughout, blocks carry 33 payments per second in place of 13, if bytes are the only limit. It does much less for a wallet's reads.

### Bytes

A bundle with $n$ actions takes $60+32\lceil n/4\rceil+64n$ bytes, apart from its memo and proofs. A short payment with one input has four actions: the channel note, the input, the payee's note and the change. Its 64-byte memo brings it to 412 bytes. The baseline wallet has a memo of the same length, and one action fewer. A long payment's memo has 1,824 bytes.

We [compute](../../code/wallets/fee-note-channel/price/model.py) the following sizes, in the tower design's format, and [the prototype](../../code/wallets/fee-note-channel/prototype/directed.out) produces those in the first column. Only the scanning wallet's memo has a text, of 64 bytes, and that wallet pads its actions to a whole group.

| | This protocol | Always-long | Two-action | Scanning | Baseline |
|-|-|-|-|-|-|
| Later payment, one input | 412 | 2,108 | 412 | 2,268 | 348 |
| Later payment, two inputs | 508 | 2,172 | 508 | 2,268 | 412 |
| First payment, one input | 2,108 | 2,108 | 2,236 | 2,268 | 1,948 |
| First payment, two inputs | 2,172 | 2,172 | 2,300 | 2,268 | 2,012 |
| Two-input payments per second, in 2 MiB blocks | 33 | 13 | 32 | 12 | 38 |

The two-action and baseline wallets can save an action by folding change into the fee note, which this protocol cannot do. The two-action wallet's theorems are for that form, in which its later payments take 348 and 412 bytes and blocks carry 36 per second. The baseline's then take 284 and 348 bytes, at 42 per second.

With two inputs, our channel note is a fifth action and needs a second group. In [the tower design](../systems/tower-specification.md), whose wallet proves each group apart, that doubles the wallet's proofs. A bundle with a transparent input carries 1,728 or 1,760 more bytes for its own mark.

The rates count only the bytes of bodies. At 33 per second a block [holds](../../code/wallets/fee-note-channel/price/bound_terms.out) about 4,500 groups. In the recursive design that takes two stamps of at most 4,095 groups each, and its bounded-depth variant, with two seals of 1,024 groups, stops at 15 per second unless it adds the tower that is meant for high loads.

The relay rules of [the specification](../systems/recursive-design-specification.md) (*Wallet and policy*) count a shielded payment by its groups, or by its bytes in steps of 3,800 if that is more. They set fees by this unit, and stop honest blocks at 500 units. A long payment is one unit there, and a short one with two inputs is two. So under those rules the channel note doubles the fee of such a payment and lowers the rate from 6.7 to 3.7 per second. With one input it changes neither. For two-input payments, any gain in rate needs blocks of over 1,700 groups, and a saving in fees needs fees that go by bytes.

Two more things eat into the gain in bytes. If a quarter of later payments have to be long, blocks carry 24 payments per second. And the last channel note lies idle. With fees proportional to bytes, four short payments save 3.1 times the fee of a long one, so a channel note that is worth more than this, and is never closed, cancels the saving.

### Reads

Every wallet downloads the two lists: 16 bytes for each long payment and 8 for each bundle, or 11.5 bytes per payment with framing. That is about 1 MB per day for each payment per second, and it loses *cost*, which allows 3.5 bytes. Headers and private reads add 9 to 13 MB per day, so the total passes 30 MB just below 20 payments per second.

We [compute](../../code/wallets/fee-note-channel/price/curves.py) these figures from the wire formats of the two private reads in Appendix A.4 of [the non-spend page](../sets/pruned-epoch-nonspend.md). A lookup of a word takes 33–46 kB and a row of up to 1,638 bytes takes 59–109 kB, by the size of the table. [A driver](../../code/shared/wallet-reads/README.md) builds the tables from synthetic traffic, finds planted payments with real reads, and counts the same bytes on the wire. The figures are for one account with 12 notes, which syncs three times per day with one server that may lie. It receives one payment per day and sends one, so it has 73 outgoing channels under a year old. Mint rows are not counted.

In each session the padded client makes 16 lookups and then 4 more, and reads four heads. It repeats these on the last epoch's tables until that epoch's tree can be read, and then reads 128 rows of the tree. The send session takes 128 headers, eight lookups and eight rows, and two more reads fetch Merkle paths.

The baseline wallet looks up one tag for each incoming channel and for five unpaid addresses, without padding, and we cost it on three layouts. On a *tag index*, a private read maps a tag to a position, and the row is read from there. A *tag filter* puts a few bits of each tag in a public list, in front of the index. With *lookup tables*, each epoch has a table keyed by tag, a read returns the whole row, and we assume that a table of first payments spans four epochs. In this table the baseline wallet pays for our send session and Merkle paths too. Rates above those in the last row of the table of sizes need blocks larger than 2 MiB.

| MB per day | 1 payment per second | 10 | 30 | 100 |
|-|-|-|-|-|
| This protocol, padded as in Section 5 | 10.2 | 20.4 | 41.5 | 112 |
| Baseline, 73 incoming channels, tag filter | 5.7 | 7.1 | 9.0 | 14.7 |
| The same, tag index | 14.2 | 14.5 | 14.7 | 15.4 |
| The same, lookup tables | 15.5 | 16.7 | 18.4 | 22.8 |
| Baseline, 30 incoming channels, tag filter | 5.6 | 7.0 | 8.7 | 10.5 |
| The same, tag index | 9.5 | 9.8 | 9.9 | 10.5 |
| The same, lookup tables | 10.8 | 11.8 | 13.1 | 16.2 |
| Scanning wallet | 198 | 1,961 | 5,880 | 19,597 |

To compare the stateless designs, we take *lightly padded* clients. These have no send session and read no paths. A session always makes the first round of lookups, padded to a power of two, three reads for one bundle of the wallet's own and two more lookups, and it reads receipts as they come. Ours should not be run that way, since it would leak more and could miss a recent spend of a channel note.

| MB per day, lightly padded | 1 payment per second | 10 | 30 | 100 |
|-|-|-|-|-|
| This protocol | 8.2 | 18.2 | 39.1 | 109 |
| Always-long | 6.7 | 19.4 | 47.4 | 145 |
| Key mode, 73 channels each way | 10.5 | 42.1 | 51.7 | 78.7 |
| [Two-action wallet](forgetful-wallet-payments.md), 30 channels | 7.0 | 10.1 | 15.4 | 31.8 |
| Baseline, unpadded, 30 channels, tag filter | 4.2 | 5.4 | 7.0 | 8.7 |
| The same, tag index | 8.0 | 8.1 | 8.3 | 8.7 |

So the channel note saves reads over always-long only above five payments per second. It shortens the lists, but each outgoing channel has to be looked up in every epoch tree. That is also the price of $\Lambda=\infty$, which would remove the leak from idle channels: 365 of them in place of 73 add 7 to 12 MB per day. The channel notes' absence proofs take about 5 MB of cache, if their ages are spread evenly over the year. A wallet that fetches them only when it sends pays 0.2 MB per epoch of the note's age, and shows that age to the server.

A restore reads everything since the birthday. At ten payments per second we compute about 6 GB per year of age, against 2 GB for the two-action wallet and 716 GB for scanning. The lists are 3.6 GB of this, and a server that lies about the first digest makes a wallet reread them twice.

### Junk

An attacker who fills every block with the smallest bundles of three actions adds 70 MB per day to the lists. A holder of an address can aim better. By the same model, each junk payment costs its payee 0.15–0.35 MB before padding, and two or three rounds, each time that it is read. An attacker who has started about 6,000 sequences of channel notes can then fill a block with 348-byte payments from those notes alone, which costs the payee 900 MB or more. Like any note on this ledger, each junk note also costs 0.14–0.18 MB per day in lookups until it is spent.

### Time

On one core of a Xeon 8375C, a trial of one tag key [takes](../../code/wallets/fee-note-channel/price/trial_kernel.out) 6.6 ns with keyed BLAKE3, which is the choice of $F$ that Theorem 5 covers, and 1.15–2.4 ns with AES. The BLAKE3 figure is for a kernel that hashes 16 entries at once. At ten payments per second the trials [come to](../../code/wallets/fee-note-channel/price/bound_terms.out) 4.7 s per day, or 0.8–1.7 s, and they would take 256 times as long with $q=2^{20}$. A restore at that load takes about 28 minutes of trials per year of age, or 5–10 with AES. Blocks full of entries would raise the 4.7 s to about 36 s. The client's side of the private reads [adds](../../code/shared/wallet-reads/run_day_times.out) 0.1 s per day. At the same load the server spends 11 s per day on a padded wallet if it answers 64 requests to a table together, and 16 s if it serves the wallet alone.

On an emulated Cortex-M4, Check [takes](../../code/wallets/fee-note-channel/prototype/cycles.out) 0.4 million cycles for a short payment with two inputs and 2.7 million for a long one. The recursive design's device [takes](../../code/signing/recursive-hash-signer/device_wallet.out) 317 million to check and sign.

## 7. Lean and experiments

### Lean

[The Lean development](../../lean/wallets/fee-note-channel/README.md) proves Lemmas 2 and 3 and Theorem 1. It carries parts (a) and (b) down to the bytes of the memo, up to a collision among listed hash calls or a failure of H1 or H3. Its Check also tests $n\ge 3$ and $f\le n$, and refuses a short payment whose output has an identical twin.

For Theorem 2 it covers a short lead only if no lower approval paid that channel from inputs that are not held. The last sentence is proved from the premise that every bundle approved for the account and mined up to that height has $id\ne 0$ or a held input. Of Lemma 5 it proves the first half of (a), that the words $A$, $N_r$ and $cm$ do not repeat on the chain.

Lean proves Theorem 3, with the set $\Phi$, for a reader that differs from ours in four ways. It keeps asking about a note or a watch above a recorded spend, and drops it only once that spend lies below the cursor or the first window read. It compares the digest of every stored window, with no chain of digests. It is handed its mints. And its closure has no limit on a channel note's age. A session is a relation between saved states, with no bound on its steps. It is given the height at which the stored headers leave the server's chain, and the theorem says that the honest session ends.

Proposition 4 is proved in parts, for requests with a shielded input. Send's plan exists and passes Check whenever the ledger's draft exists and no output has two readings. That draft leaves $`e_{\max}`$ unbounded when the request has an expiry, so C6 refuses a short lead, and Lean covers short payments only without expiry. The device signs the plan, and its statements have witnesses. A block that holds it alone is then accepted, given that the proof system accepts those witnesses' proof and the transparent pool accepts the block, as Lemma 1 assumes for L6.

Extraction, the single use of $id$, and the properties of Merkle paths, listing and epoch trees enter as hypotheses. Example chains meet them. All have toy parameters, a toy KEM and toy signatures, and those for the theorems on bytes use BLAKE3 and the true memo sizes. On chains with a toy hash, the kernel also checks runs with one test switched off. For 13 tests of the device a note is then lost, and for 18 tests of the readers a note is missed or wrongly taken. Apart from facts about masks on symbolic terms, the Lean proofs do not cover Lemmas 1, 4 and 6, the remainder of Lemma 5, Theorem 5, Issue, padding, the always-long variant, or Send's rules on locks, closing and $\Lambda$.

### The games

We also wrote the games of Section 2 as [programs](../../lean/wallets/fee-note-channel/games/), with toy parameters and ideal proofs, and without send sessions, ranges or mints. They have their own reader, which no theorem ties to the one above. [Searches](../../lean/runs/GamesDriver-all.out) over 24 families of short plays find no loss of value or liveness, except for payments voided by blind copies or hosts, and approvals past their last epoch. A 25th family reverses the order of the actions after signing, a case that L4 excludes, and there wallets [miss notes](../../lean/runs/GamesDriver-flip.out). The searches are weak against a malicious host that has the device approve payments. Even with C4 to C6 and the test of the payees' notes in C1 removed, the two families of that kind [find nothing](../../lean/runs/GamesDriver-unchecked.out). Dropping any one of these tests makes [hand-written plays](../../lean/runs/GamesDriver-dir.out) lose a note; these plays also find the flags on channel notes listed below.

The protocol loses [*leak*](../../lean/runs/GamesDriver-leak-1.out) and [*cost*](../../lean/runs/GamesDriver-cost.out), for the reasons in Sections 5 and 6. It loses [*no miss*](../../lean/runs/GamesDriver-twomemo.out), with honest hosts, to the payer who signs one note under two memos (see after Theorem 2). The loss is at most the value of that note, and the two-action wallet has the same fault (Appendix B.4 of [its page](forgetful-wallet-payments.md)).

Three more games raise flags that concern channel notes.

- *No strand.* A malicious host starts a channel from a gift that the wallet does not hold, or pays from a channel note that is too old for R3. The wallet then misses notes that those bundles return to it.
- *Sound.* Other software spends a channel note, and Sync may not notice at once, since it looks up its own channel notes only in epoch trees.
- *No cap.* Send refuses to spend a channel note alone, and a close can wait up to four epochs behind a dropped plan. Without a send session, a payment that follows a channel note spent by other software is void.

### An own tag recovers the change

Change is lost because R3 recognizes most bundles by their inputs. An optional memo format lets the wallet recognize them from the lists alone. Every bundle either has $n\ge 3$ and spends at position 0 one of the account's channel notes, whose $\psi$ opens as in C5, or carries an *own tag* $`F_{ck}(\nu_1)`$, and the device checks this at every approval of the account's life. The tag finds a bundle directly, and a channel note leads back to a tagged bundle. For that, the wallet watches its own channel notes on the nullifier list, at any age. This format also allows a close with no other input.

The tag takes the first eight bytes of the slot when no short payment uses it. The entry list shows those bytes for every bundle that has an entry or a slot text of 512 bytes, so a bundle with no payee carries that much filler, derived from $ck$ and $A$ like the rest of an unused slot.

In [the games](../../lean/wallets/fee-note-channel/games-own-tag/), this format clears [the loss under two memos](../../lean/runs/TwoMemoTag.out) and [both cases of *no strand*](../../lean/runs/TagDriver-dir.out). It still loses [*leak*](../../lean/runs/TagDriver-leak.out) and [*cost*](../../lean/runs/TagDriver-cost.out). [Lean proves](../../lean/wallets/fee-note-channel/README.md#own-tag) that if every approval runs the new check, then the change and the fee note of every approved, mined bundle are held, whatever its inputs, and one honest session finds them. That proof has the hypotheses of Section 7 and a correct birthday, and is for a related reader, which takes a watch until $x=2^{24}-1$ to have no end.

The flags for *sound* and *no cap* remain when other software spends a channel note. The tag [adds](../../code/wallets/fee-note-channel/price/own_tag.py) 1.6 bytes per payment to the lists' 11.5. The chain can tell a bundle with no payee from a short payment without a long text, and any later lying server can identify the wallet's past sends. Theorem 5 does not cover this format.

### Other programs

[The code](../../code/wallets/fee-note-channel/README.md) includes a model of the protocol on symbolic terms, run beside the leak function of Section 5. In random plays, equal leaks gave equal views. Its ciphertexts hide their keys by construction, so it tests only our account of what leaks.

The code also has a prototype on bytes, with a reader of its own, toy parameters, and ideal proofs, signatures and private reads. Its tests cover directed and random traces, lying servers, malicious hosts, and runs with individual rules disabled.

## 8. Variants, a conjecture and related work

### Tempting changes

Several changes would make the protocol simpler or cheaper. Here is what we expect each to lose.

| Change | What goes wrong |
|-|-|
| Make an address's class public, and never repeat one | The lack of repeats links the issuer. Two sets of 64 addresses share no class if they come from one wallet, and share one with probability 0.64 if they come from two. |
| Require a least value to open a channel, or limit the number of watches | Whether a payment is long then tells something about values. |
| Let readers stop watching before $x$ | The device has no clock, so it can approve a short payment for which nobody is watching. |
| Spend channel notes as ordinary inputs | The payee recognizes the bundle that spends one. |
| Take tags from a list in the address | They repeat, and they run out. |

### What seems forced

How much must a wallet read to find its first payments, and does every such protocol need something like the channel note?

**Conjecture (what is forced).** Take an ideal model in which servers build their tables without keys, wallets send them no key, and addresses are issued offline.

- (a) To find $M$ unlinkable first payments among $M$ foreign ones, for large $M$, a reader needs about 2 bits for each of its own.
- (b) Unless devices can see that a payment is final, or holders of an address may read payments to it, a short payment is safe from its host only if its validity implies that the first payment was mined.

The evidence for (a) is a count: it takes about $2M$ bits to say which $M$ of $2M$ items are one's own. That is 1 bit per item, against 128 on our entry list, so the bound is far from explaining our costs. The evidence for (b) is the failure in Section 1. If a short payment could be valid without the first, then the host could have it mined alone, and the payee would never learn the key. Appendix B.7 of [the two-action wallet](forgetful-wallet-payments.md) has the general count, and [the page on stateless copies](memoryless-wallet-copies.md) proves related bounds.

### Related work

The protocol joins three things: the fee note as both change and channel, its nullifier as the tag, and $\psi=A$ as evidence of the step before. The flow that they serve, with an address per sender, one handshake, tags and private lookup, takes its ideas from Tachyon's documentation. Notes, nullifiers and viewing keys follow Zerocash, Sapling and Orchard. Aztec and BIP 47 have similar flows.

Two constructions are especially close. In Catena, by [Tomescu and Devadas](https://eprint.iacr.org/2016/1062), the first input of each Bitcoin transaction spends what the last one left after its fee, so the chain of transactions cannot fork. A sequence of channel notes is the shielded form of that chain. In the Starknet protocol of [Goldberg et al.](https://eprint.iacr.org/2026/474), the payer derives the channel key, as here, and the proof checks that the channel's previous slot is occupied. Opening a channel there shows the payee.

[Qian et al.](https://eprint.iacr.org/2026/2037) study the game between a signer and a malicious host for silent payments. In the Z-Channel of [Zhang et al.](https://eprint.iacr.org/2017/684), both parties derive their notes' randomness from a shared seed. A channel note is a single-use seal, as used in [Orlovsky's](https://eprint.iacr.org/2025/1400) RGB, and our box uses $cm$ as a synthetic IV, after [Rogaway and Shrimpton](https://eprint.iacr.org/2006/221).

Tags made from a nonce and a shared key, and the trials that they force on a reader, are studied by [Juels and Weis](https://eprint.iacr.org/2006/137) and by [Damgård and Østergaard](https://eprint.iacr.org/2006/234) for RFID, and in Theorem 11 of [Auerbach et al.](https://eprint.iacr.org/2026/1926) for anonymous KEMs.

A wallet can also leave detection to a server. In the fuzzy message detection of [Beck, Len, Miers and Green](https://eprint.iacr.org/2021/089), the server gets a key with a chosen rate of false positives, and in the oblivious message retrieval of [Liu and Tromer](https://eprint.iacr.org/2021/1256) it scans under homomorphic encryption. Our wallet sends no detection key, and the conjecture above leaves these schemes out.

Elsewhere in these notes, we give [bounds for issuing addresses without state](../delivery/blind-address-issue.md), and two other channels that a device with only a seed can check: [the two-action wallet](forgetful-wallet-payments.md) and [short payments found from the seed and the chain](seed-chain-payment-recovery.md).
