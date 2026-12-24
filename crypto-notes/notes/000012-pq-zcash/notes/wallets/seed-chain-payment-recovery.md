# Short shielded payments that a wallet finds from seed and chain

An ML-KEM-1024 ciphertext has 1,568 bytes, against 32 for the curve point that it replaces. So we would like a payer to send one ciphertext to an address, and reuse the resulting key for later payments. The usual way to do that keeps a counter on each side. Can it be done by a [stateless wallet](../../goals.md#r39), whose files are only a cache and may be lost, copied or rolled back?

This page builds such a wallet, the *light wallet*. A first payment takes 2,144 bytes and a later one 480, proofs apart. A value that consensus already makes unique takes the place of the counter. And each approval binds a prefix of the chain, in which the signing device checks that the payee already has the key. ([The recursive wallet](stateful-light-wallet.md), which relies on its files, has the host make a like check and leaves the ledger unchanged.)

We prove that a payee finds every approved payment to its address that is mined, whatever the payer's computer does and however the chain forks (Theorem 1). Besides sound hashes and signatures, this needs a change to the ledger, extraction from its proofs, correct decapsulation, and our device check at every approval in the payer's life.

With help from an untrusted server, and from a prover who shows that the server's list of payments is complete, our prototype reads 15 MB per day when the chain carries ten payments per second. A wallet that tries to decrypt every payment [reads about 2 GB](../systems/daily-reads.md). We also prove, with a classical random oracle and an anonymity assumption on ML-KEM, that the memos of wallets with honest hosts add little to what the ledger shows an attacker who never sees a viewing key, a message to a device, timing or the wallets' reads (Theorem 5). This holds as long as few first payments, counted over all addresses, go to an address that was sent one before, by another payer or by the same wallet, and far fewer than $2^{24}$ pairs of payments, counted over all accounts and the whole run, come from one account within about an hour. Privacy of the changed ledger as a whole is open.

## 1. The idea

We work on the ledger of [the recursive design](../systems/recursive-design-specification.md), which checks sums and signatures inside hash-based proofs that anyone can merge. Its shielded transactions are *bundles*, and a bundle consists of *groups* of four *actions*, each a spend or an output. A payer has a *device*, which holds the seed and nothing else, and shows each payment for approval. An untrusted computer, the *host*, drives the device and makes the proofs.

### A tag with no counter

Alice's first payment to Bob's address carries a KEM ciphertext, from which both derive a key $ch$. We call that payment *fat*, and say that it opens a *channel*. Her later payments are *thin*: in place of the ciphertext they carry an 8-byte *tag* that Bob can recognize.

If the tag were a hash of $ch$ and a counter, a wallet restored from an old backup could use it twice, and so link two payments in public. But every group already publishes a hash of its contents, and the ledger never accepts the same one twice. So Alice takes the tag's nonce from that hash. She has nothing to remember, and the nonce costs no bytes on chain.

The price is that Bob cannot predict his next tag. He has to test every payment's tag under each of his channel keys.

### An approval that names a prefix

Now suppose that Alice's fat payment is never mined, or is lost in a fork, and that her host asks the device for a thin one anyway. The device shows the right address and the right amount. The payment is mined, but Bob never learned $ch$. We call such a payment *stranded*: approved, mined and never found.

The device cannot tell which chain is the real one, and it does not have to. The host names the root $X$ of some prefix of the chain, and we change the ledger so that the approval is valid only on chains that extend that prefix. The device then demands a Merkle path to $X$ from a *parent*, an earlier payment on the same channel. If the host invents $X$, the new payment cannot be mined. If a fork removes the parent, it removes the new payment too.

One more test is needed. The host knows $ch$, so an accomplice could publish an output that looks like a parent but comes with no ciphertext. The device therefore also demands that the parent's bundle spend one of Alice's notes. Then Alice's own device approved that bundle, and ran the same check on it. So the parent is fat or has a parent in turn, and the trail ends at a ciphertext that Bob can read.

### Ten bytes per payment

Bob does not need a whole payment to test its tag. A server sends him a list with a short excerpt of every group: [about 67 bits](../../code/wallets/seed-chain-payment-recovery/reader/estimates.py) for a thin one and 125 for a fat one, at ten payments per second. He fetches the few matches by private information retrieval. The list comes with a proof that it is complete, under the same roots that approvals bind. So if Bob builds a payment of his own on what he has read, and it is mined, then his view of that prefix was true (Lemma 3).

### What it costs

Here is the light wallet beside our other wallets on this ledger, and beside the *baseline wallet*, which is [Tachyon's](../../01-tachyon.md) delivery flow as we cost it. Section 6 compares their reads.

| Wallet | How a later payment is found | Stateless | Change to the ledger | Bytes of a later payment |
|-|-|-|-|-|
| Light | A tag on the group's hash | Yes | Approvals bind a prefix | 480 |
| [Scanning](../systems/recursive-design-specification.md) | A new ciphertext each time | Yes | None | 2,272 |
| [Fee-note](fee-note-channel.md) | The spend of a note left by the last payment | Yes | None | 512 |
| [Two-action](forgetful-wallet-payments.md) | Values that can be written only once | Yes | Two zero-value actions | 512 (416) |
| [Channel](../systems/recursive-design-specification.md) | A tag on a counter | No | None | 896 |
| [Baseline](../systems/payment-layer-costs.md) | A tag, by private lookup | No | None | 416 (352) |

The light wallet *folds* its change into the note that returns the unused fee, and the figures in parentheses do the same. Its 480 bytes include 64 of text, while the baseline's estimate has none. The other three stateless wallets also keep a malicious host from stranding a payment. The light wallet's attraction is that, as long as a channel has a usable parent, bursts, batches and retries of dropped payments all stay thin, with no cap (Theorem 4).

In return, its reads grow linearly with traffic, and junk aimed at one wallet can raise its work without a ceiling. Some linking also remains. Two fat payments to one address, from two payers or from copies of one wallet that have not seen each other, are linked in public with probability 1/32. Two thin ones from such copies are linked by their tags with probability about $2^{-24}$ (Section 5).

Sending has limits too. A second payment to an address waits 11 to 18 blocks for the first to enter a prefix. Approvals expire, and a fork that reaches their prefix, 10 to 17 blocks down, voids them. Two copies of a wallet can still pay one debt twice. And among shielded wallets, a light wallet pays only other light wallets.

## 2. Terms and the ledger

$H$ and $F$ are BLAKE3, each use in its own domain, and the wallet's uses also hash its parameters $par$ (Section 3). A *word* has 32 bytes, and $q$ counts the attacker's queries. $C[..b]$ is blocks 0 to $b-1$ of a chain $C$. A block takes 75 s, and an *epoch* is 4,096 blocks. A *branch* is one set of consensus rules, and lists the memo formats that it allows. Attackers are classical, except where Section 4 says otherwise.

The host reads the chain in sessions, called *syncs*. It lays out each payment as a *plan*, a bundle with its randomness, which is *live* until it is mined, can no longer be mined or is dropped by the user. A *copy* of the wallet runs the host on any earlier state, or on none, and is *blind* to what other copies do. The wallet's *birthday* is the start of an epoch at least 100 blocks below its first use, or genesis if that is unknown.

The attacker picks the requests and the states that copies start from. It withholds and mines bundles, forks the chain, serves reads, posts junk and holds some of the addresses. In Section 4 it also runs the host.

### Notes and bundles

An account has a key $avk$, which names its signing policy (one signer or a quorum), and a *view root* $vr$. For each index $j$, the view root gives a blind and a nullifier key $nk$, and then $ak=H(avk,\text{blind})$ and $pk_j=H(ak,H(nk))$. A *note*, or coin, has a value $v$, a nonce $\psi$ and a seed $sd$. Its commitment and its *nullifier* in epoch $e$, the value that a spend reveals, are given by

```math
rcm=H(sd,\psi),\qquad cm=H(H(rcm,pk),\psi,v),\qquad nf_e=H(H(nk,ak,rcm,\psi),e).
```

A bundle has $c$ groups, and group $r$ publishes a hash $A_r$ over its four actions, its *descriptor*. Each action shows two words: $`(nf_e,nf_{e+1})`$ for a spend, or $(cm,\psi)$ for an output. The bundle also makes a *fee note*, with nonce $`A_{c-1}`$ and value $v_f-\text{fee}$, where the prover picks the fee under a signed cap. It has an expiry, a branch and a memo, and may have a *transparent part*, which moves public coins.

Signatures cover the bundle's txid. A *version* is one proved instance of the bundle, with its fee and its *anchor*, the state of the chain that the proof refers to. A version's wtxid hashes the txid, the fee, the fee note's commitment and all the words shown. A spend proves that its nullifiers are absent from the *epoch trees*, the sorted Merkle trees of closed epochs, and can do so only up to an *age cap*.

We use five facts from Theorems 1 to 3 in Appendix D, and Section 7 of Appendix A, of [the design's specification](../systems/recursive-design-specification.md), under the assumptions of [its safety statements](../systems/recursive-safety-statements.md). In particular, a witness can be extracted from each accepted proof, no branch weakens the signature check, and the ledger's optional *virtual* (valueless) actions are off.

- **L1.** A note or transparent coin is spent once, and a nonce $\psi$ serves one note. Among bundles of $4c$ actions, a descriptor serves one group. Nobody can block a bundle without spending one of its inputs, or show a nullifier of a mined note of an account without spending that note.
- **L2.** The anchor of length $b$ opens to a root $rt_b$ over the blocks of $C[..b]$. A version's inputs lie under its anchor, which stays on the chain.
- **L3.** Each group has $\rho=H(\tau,g)$, where $g$ is an input of the bundle, and each output has $\psi=H(\rho,s)$.
- **L4.** (a) A group that shows a nullifier under $avk$ carries that account's signature on the txid and a range of groups. A transparent coin's key signs the txid, or a transparent part that stands alone. (b) The txid fixes the branch, expiry, transparent part, first transparent coin, memo and descriptors. So it fixes $\rho$, the kind of each action, each action's $cm$, and all of the fee note but the fee.
- **L5.** The device signs only whole bundles. It recomputes the groups, checks that values balance, and shows the outputs, transparent payouts and surplus.

An honest host takes $s$ from the plan's randomness, and $\tau$ too, directly or through a hash. The claim on descriptors follows from the other facts. A descriptor fixes $\rho$ and the $cm$ of each action. Two bundles with one $\rho$ share the input $g$, so only one is mined. Two groups of one bundle with one descriptor would show the same words, which validators refuse.

### Binding a prefix

We need one new property, on every branch that lists our memo format. A wtxid *climbs* to $X$ if a hash path of the shape that the ledger fixes, with each level in its own domain, leads from it to $X$. The path names a block.

**Base.** An approval binds a word $X\ne 0$, which the device opens. Let a valid chain $C$ mine its txid, in any version by any prover. Then $X=rt_h$ for some $h$ up to that height, and a wtxid climbs to $X$ only if it was mined in the block of $C[..h]$ that the path names. At the lengths $h$ that an honest host takes, every wtxid mined in $C[..h]$ climbs to $X$.

Here are two ledgers that have it. Both are specified as edits to the design's rules, modeled in Lean and run in our prototype's test ledger (Section 8).

**Ledger I** changes the circuit, by two edits from [the page on paying once](paying-once.md). In the *floor edit*, the proof takes a word with a path to its anchor's root, and repeats the climb with every right sibling set to 0. The result is the root $X$ of a prefix. The proof then tests $\tau=H(\tau',X)$ for a random $\tau'$, so the txid fixes $X$, and the device sees it by opening each $\rho$. A bundle may also set $X=0$ and bind nothing. The *tree edit* puts the wtxids under the root: a block's root is over its *members*, which are the tree of its *mints* (notes made from transparent coins) and each proof's tree of wtxids. A climb has at most 13 steps in a member, 14 in the block and 32 among the blocks. That page counts 65 hash calls for the first edit and 68 for the second, so a group takes 423 in place of 290. Either way, it takes about 2,800 more to verify the [history proof](../short-proofs/recursive-inner-proofs.md), which shows that its notes were not spent in earlier epochs.

**Ledger II** keeps the circuit and adds two rules for validators. First, flag bits in a bundle set $h$ to the expiry less 56, 1,024 or 16,384, and the txid hashes the flags and an anchor. Validators refuse the bundle unless $h$ is at most the block's height and this is their anchor of length $h$, which they keep for that long. The device opens the anchor to its root $X$. Second, every eighth block ends with an extra leaf, in its own domain, which hashes the lists of Section 6 and eight headers' trees of wtxids. A climb goes through a header's tree and then the extra leaf, and names the block of that header. So every mined wtxid climbs only when 8 divides $h$. Validators must now parse memos, and the flags show who is slow to sign.

The *default anchor length* $b$ is the multiple of 8 that lies 10 to 17 below the tip. An honest host chooses $h=b$ and sets the expiry to $b+56$. On ledger I an empty last block does not change the root, so if block $b-1$ is empty the host chooses $h=b-1$ instead.

**Lemma (ledgers).** Under the assumptions named before L1, with fixed parameters, and barring collisions and preimages of 0, both ledgers have L1 to L4 and Base.

*Proof.* Take ledger I. The floor edit only adds conditions to a witness. Lemma (tree)(b) of the page on paying once gives the specification's Theorem 1 under the tree edit, and the proofs of its Theorems 2 and 3 do not read the root. Lemma (floor) reads only the tree over the block roots, which the tree edit leaves as it is. For Base, the txid fixes each $\rho$, and by L3 some group opens it on $H(\tau',X)$. As $X\ne 0$, that group's two climbs are tested, and the claim in the proof of Lemma (floor) gives $X=rt_h$ for an $h$ up to the anchor's length. Now follow a climb down from $X$. Each word on it is a hash value, so it is not 0, and each call is the tree's own. The 46 upper calls end at a member of the block named, which lies below $h$. Below the member, the domains show that the last word is neither an inner node nor a mint, so it is a wtxid of that block. Conversely, a mined wtxid has its true path.

On ledger II the new rules only refuse more blocks, and the txid only hashes more. The extra leaf is no $cm$, by its domain, so it cannot be spent, and the three proofs stand. The txid fixes the flags and an anchor, which validators compare with the chain's anchor of length $h$, and L2 opens it to $rt_h$. Follow a climb down as before. It passes a leaf in the extra leaf's domain, which is the true one of a block below $h$, and then the true tree of one of its eight headers, down to one of its wtxids. If 8 divides $h$, every block below $h$ lies under such a leaf. ∎

The Lean derivation of these facts allows a schedule of branches as well.

Figures are for ledger I unless we say otherwise.

## 3. The protocol

The parameters $par$ are a format number, $V=32$ labels per address, a channel lifetime of $\Lambda=2^{19}$ blocks (15 months), a least payment $v_0$ of four fees, 7 bytes of value, 64 bytes of text, and ML-KEM-1024. Three viewing keys descend from $vr$: $ik$ for incoming payments, $ovk$ for outgoing ones and $chg$ for change.

### Tags

A reader has to download a tag's nonce, so we keep the nonce short. Let $W$ be the low 64 bits of $A_r$, and $w$ its low $\beta=24$ bits. We add a *date*, which many groups share and which therefore costs almost nothing in a sorted list:

```math
dt=(\text{branch},\ \lfloor\text{expiry}/64\rfloor,\ \lceil\log_2 c\rceil,\ \text{fat or thin}).
```

The tag $T(\text{key},x)$ is 40 bits of $F(\text{key},dt,w,x)$, followed by 24 bits of $F(\text{key},dt,W)$. A reader normally tests only some top bits. The last 24 let it tell a group from a stranger's imitation (Section 6). Two groups with one date share $w$ with probability $2^{-24}$, and then their tags on the same key and $x$ agree in the top 40 bits.

### Addresses

Bob may have issued any number of addresses and kept no list of them, so he needs a single test that finds a fat payment to any of them. Each address therefore comes with some *labels*, and with a key for each label that Bob can recompute from the label alone. Alice publishes one label, and a tag under its key. A label that is used twice links two payments, which is why an address has 32.

For address $`j<2^{56}`$, the KEM keys $(ek,dk)$ and a label seed $sa$ come from $F(ik,j)$. For each $`i<V`$ the address has

- a label $u_i=F(sa,i)$, of 8 bytes;
- its key $e_i=F(ik,u_i)$, of 16 bytes;
- the masked index $t_i=j\oplus F(ik,u_i)$, of 7 bytes, in another domain.

Let $mac=F(ik,j,pk_j)$, of 16 bytes, and let $hr$ hash $ek$, $sa$, every $e_i$ and $t_i$, and $mac$. The address string holds these inputs, $pk_j$ and the format number, in 2,385 bytes. Its *fingerprint* is $fp=H(pk_j,hr)$, which devices show and payers compare. The $mac$ serves a viewer who holds $ik$ alone and cannot derive $pk_j$: without it, a holder of the string could put in a $pk$ of its own, and the viewer would list a payment that the account cannot spend. To issue an address, the wallet draws $j$ with hedged randomness and reads nothing. The device shows $fp$ for any $j$ in that range, and for no other.

### Notes and the memo

A note on the channel key $ch$ has

```math
k=H(ch,\psi),\qquad sd=H(k,fp,v,H(\text{text})),
```

and its *entry* in the memo is $(v,\text{text})\oplus F(k,cm)$. So $cm$ commits to the channel key and the whole address, which is what lets a note serve as a parent. An action *recomputes* under $ch$ if the entry decrypts to a value $v\ge v_0$ and a text that give its $cm$.

A fat group makes the channel key by

```math
(ct,K)=\mathrm{Encaps}(ek;H(ovk,fp,\psi)),\qquad ch=H(K,H(ct)).
```

All change is folded into the fee note, as the ledger allows. That note's $rcm$ and its index, which lies outside the range of $j$, are $F(chg,z,\cdot)$ for a random 16-byte $z$. A group pays at most one payee. Every group has an output at a uniform position, and payees go in uniformly chosen groups. A plan's randomness comes from a hash of a fresh word and the host's whole view.

The memo holds the following fields, padded with zeros. The tags $n$ and $d$ are for the payee, and $o$ lets the payer find its own bundles again.

| Field | How many | Contents |
|-|-|-|
| Header | One | The format number, and a bit for each group's type, fat or thin |
| $(n,o)$ | One per group | $n=T(ch,0)$ if thin, and $n=u_i$ if fat; $o=T(chg,\text{top 16 bits of }n)$ |
| $d$ | One per fat group | $T(e_i,0)$ |
| Fee record | One | $`(v_f,z)\oplus F(chg,A_{c-1})`$ |
| Entry | One per group | As above |
| Fat part | One per fat group | $t_i$, $ch\oplus F(ovk,A_r)$, $(pk,hr)\oplus F(ch,A_r)$ and $ct$ |

A group with no payee is thin, and takes its $n$ and its entry from $F(chg,A_r)$.

### Check: what the device tests

Besides L5, the device does the following.

1. It opens $X$ and refuses to bind nothing: $X\ne 0$, and on ledger II the flags are not 0.
2. It tests all lengths, depths and ranges. It requires an *exact shape*: $4c$ actions, a nonzero expiry, a format that the branch lists, and the memo length that these and the types fix.
3. It requires each output to be a dummy ($pk=v=0$) or its group's payee ($pk\ne 0$ and $v\ge v_0$), and refuses a group with two outputs that are not dummies. It rebuilds a payee's $fp$ and note from the words used. For a fat group it tests $`i<V`$ and runs the key test of FIPS 203.
4. For a thin payee it requires a *parent* $y$. It computes $cm_y$ from $`(ch,\psi_y,v_y,H(\text{text}_y))`$ on this payee's $(pk,fp)$, and a nullifier from one of the account's own indices. Both must be first words of actions in a single wtxid that climbs to $X$, and whose field for a proof's digest is 0, as it is in a mined bundle. On ledger II a header's tree holds other words after its wtxids, so the path must have the depth that the header's counts fix, and start at one of the wtxids' places. The new expiry must be at most $\Lambda$ above the parent's block.
5. It lets a transparent part spend at most one coin, the account's own, and keep no output. It allows no mint, and no transparent part without a bundle.
6. It builds the fee note and the memo itself. Spare bits are 0, and readers ignore them.
7. It shows each $fp$, value and text, the value kept, the fee cap and the deadlines.

### Accept: what a wallet finds

Accept defines an account's *record* $\mathrm{Rec}(C)$ from its keys. It goes up the chain by height, and tries three things on each group in a bundle of exact shape.

- **A fat payment to us.** The tag $d$ passes under the key $F(ik,n)$. Unmasking $t$ gives an index $j$, and $n$ is a label of $j$. Decaps gives a $K$ that is not its rejection key. The pair $(pk,hr)$ is that of $j$, and an action recomputes. Then its $cm$ is credited on $ch$.
- **A thin payment to us.** A key $ch$ is *listed* if it has a credit in the $\Lambda$ blocks below. If $n$ passes under a listed key and an action recomputes, its $cm$ is credited on that key.
- **A group of our own.** If $o$ passes, credited notes whose nullifiers show in the group are marked spent. A fat entry is opened through $ovk$, and a thin one under the keys that were found that way in lower blocks. The field $n$ identifies a group with no payee.

If a bundle's last group is our own and its fee record, with the version's fee, gives the fee note's commitment, Accept credits that note, marks the bundle's transparent coin spent and adds the bundle to the history. It flags the bundle there if it has a transparent part, an unread group or no credited input. If it has a credited input, its entries become parents. Transparent outputs are recognized by the ledger's own test.

So finding funds needs only the seed and the wallet's type, and for a quorum its policy and view root. A birthday saves reading, but one that is set too late hides the channels opened before it.

### Send: what an honest host does

Send follows a sync, whose new credits are not shown yet, and takes $b$ at the end of it. A *deposit* spends one transparent coin and no note, and pays nobody.

Any other plan spends notes that lie below $b$, are held by no live plan and are spent in nothing that the wallet has read. They must also have been followed through the epoch trees (Section 6), or be newer than those. The *lead* is the oldest such note worth at least $v_0$, with ties broken by $cm$. It is taken as the first input if it adds no group, and always for 144 blocks after a loss of state, so that a retry tends to conflict with a forgotten first try. Then come the largest notes. Spare actions sweep up the smallest, as long as the wallet holds more than eight.

A payment is thin if $fp$ has a parent below $b$ that passes Check, and the host uses the newest. Failing that, Send waits while one of its own payments to $fp$ is live or lies above $b$. Otherwise it makes one fat group. It draws the label at random from those that its saved state and parents do not show, or from all 32 if none is left. If a group would have the date, the $w$ and the top 16 bits of $n$ of a known group of the account or of another group of the plan, so that the top of a tag could repeat, it redraws the plan.

For fees, broadcasting and tests of the tip, the host follows the scanning wallet of [the design's specification](../systems/recursive-design-specification.md). Like that wallet, it makes the history proof itself, at the cost that Appendix F there gives for notes of each age.

**Paying once.** To avoid settling one debt with two valid payments, we borrow the rule of [the page on paying once](paying-once.md). If a saved plan to the same address was dropped or has lapsed, a new plan shares an input with it or waits, with no fixed bound. A restored wallet waits until every earlier approval has expired below its new $h$. An approval that an honest host requests expires at most 46 blocks above the tip, so this takes 57 to 64 blocks, or 65 when an empty block moves $h$, plus that rule's margins. The tag $o$ and Lemma 3 should then let it list the ones that were mined.

That page proves the rule safe for one honest host that keeps its plans for life, and after lost files for one honest host, never cloned, that scans every bundle and whose views keep within those margins, given a user who reads and obeys the list of earlier payments. The light wallet does not scan, and there only a host that scans may rely on a plan's expiry. The proofs also leave out ledger II and co-signers, and reach the tree edit only for a host that scans. So paying once remains open here.

### Sizes

In [the prototype](../../code/wallets/seed-chain-payment-recovery/writer/accept.out), a bundle of one group takes 480 bytes thin and 2,144 fat, and each further thin group adds 352 to 384. ML-KEM-768 or ML-KEM-512 would take 480 or 800 bytes off a fat payment, and 384 or 768 off an address. Fees are charged per group, so a thin payment saves no fee.

For a thin payment, Check reads 2.4 kB from the host and computes 122 hashes. For a fat one it reads 3.3 kB, and computes 77 hashes and one encapsulation. It [compiles](../../code/wallets/seed-chain-payment-recovery/writer/size.sh) to 10.5 kB for a Cortex-M4, without the KEM.

## 4. Funds

The device trusts a parent because the account's own signers checked it. A single unchecked approval could plant a false parent, so the hypothesis has to cover the account's whole life, as its counterpart does in Section 4 of [the fee-note wallet](fee-note-channel.md).

**H1.** The account's devices approve payments and show addresses for the light wallet only. Every quorum that ever signs for the account contains a device that obeys L5 and Check.

Throughout this section we assume L1 to L5 and Base, and so extraction. We also assume that the attacker finds no collision, no preimage of 0 and no forgery.

**Theorem 1 (found).** Let the payer's account satisfy H1, and let a valid chain mine the txid of an approval that obeys L5 and Check. Take any payment in that approval whose fingerprint an honest device showed as its account's address. Then that account's record credits the payment at that height, unless Decaps errs on the ciphertext that opened its channel. The payer's record credits the fee note, and marks the credited inputs spent. All other parties, hosts and provers included, may behave arbitrarily.

*Proof.* By L4, the txid fixes the memo, the date, each $A_r$, each action's $cm$, and the fee note up to the fee, to be what the device computed.

Take a fat payment. Its fingerprint fixes the address string to be the payee's, for some $`j<2^{56}`$. Each test of Accept then undoes a step of Check, so the note is credited if Decaps returns $K$. The same goes for the payer's own groups. The proof of the version that was mined ties the fee note's commitment to $v_f$ less the fee that it shows, and this gives the last claim.

For a thin payment, use induction on the height. The device saw a wtxid climb to $X$. By Base, it belongs to a bundle $y$ that this chain mined below $h$, in the block that the path names. That bundle shows $cm_y$, which by its hash domain is an output, and a nullifier under $avk$. So by L4 the account signed $y$, and by H1 and L5 some device ran Check on all of it, this output included.

Since $pk\ne 0$, that device took the output as a payee and rebuilt its note. The note's seed $sd$ fixes $par$, $fp$ and $k$, and $k$ fixes $ch$. So $y$ holds an approved payment to the same address on the same key, and by induction $cm_y$ was credited on $ch$. The test on the expiry puts that credit at most $\Lambda$ blocks below the new payment. Hence $ch$ is listed, the tag passes and the note recomputes. ∎

The proof reads one chain and its witnesses, so it covers quantum attackers too if its assumptions hold against them.

Decaps rarely errs by accident: FIPS 203 estimates the failure rate at $2^{-174.8}$, for a random key and message. But hosts pick $j$ and $\psi$, and a payee's host holds $ik$, so it can look for a weak key. Take $F(ik,\cdot)$, ML-KEM's own hashes and $H(ovk,fp,\psi)$ as random oracles, and fix all but the last. The worst of an account's $2^{56}$ keys fails at a rate of at most the sum of their rates, whose mean is $2^{56}\cdot 2^{-174.8}=2^{-118.8}$. Let $q$ count the queries to the last oracle, with the devices' calls among them. Then Lemma K2 of [the toolkit for quantum oracles](../quantum-proofs/quantum-oracle-kit.md) bounds the probability of provoking a failure by $(q+1)\cdot 2^{-118.8}$ for each payee's account, or by $(2q+1)^2\cdot 2^{-118.8}$ with quantum queries. The second bound [reaches 1](../../code/wallets/seed-chain-payment-recovery/bounds.py) near $q=2^{58}$. Both bounds need a payee's view root that the attacker did not choose.

In an account that a quorum shares, a corrupt member can pick its part of $vr$ after seeing the others (Section 7 of Appendix A of [the specification](../systems/recursive-design-specification.md)), and so try many values of $ik$. Let $q$ then also count the queries that give keys, under any $ik$. With classical queries, a union bound over pairs of a key and a message gives $q^2\cdot 2^{-174.8}$, which [reaches 1](../../code/wallets/seed-chain-payment-recovery/bounds.out) near $q=2^{87}$. All three bounds use only the mean rate, and none is an attack.

Theorem 1 says that the record misses nothing. The next says that it holds nothing false, even if payers run no check at all. Call *the hypotheses for spending* those of Theorem 4(c) of [the specification](../systems/recursive-design-specification.md) on quorums, signatures, ages, sizes, archives, the completeness of the proof system and the transparent pool.

**Theorem 2 (one record).** Whatever the payers do, the record of a prefix of $C$ is a prefix of $\mathrm{Rec}(C)$. Its credits are distinct notes, and a credited $cm$ fixes its address, value and text. If the account satisfies H1, the record sees every spend of a credit. Under the hypotheses for spending, credits that $C$ has not spent and whose values cover a fee can be spent within the age cap while a branch lists our format, and a single signer can spend them from the seed.

*Proof.* A verdict reads only its bundle and the record below it. A credited $cm$ was mined, is unique by its $\psi$ (L1), and opens to one of the account's keys $pk$. Unwinding its hashes gives the address, value and text. A spend was approved (L4), so under H1 its groups carry the tag $o$.

For the last claim, a credit comes with its index, value, $\psi$ and $rcm$, and the view root gives the index's blind and $nk$. Plan a bundle with these notes as inputs, no payee, and all the value in the fee note. It needs no parent and no address, so it passes Check, and Theorem 4(a) below makes it valid. A single signer's seed gives $avk$, $vr$ and the signing key. ∎

Binding a prefix also protects a wallet from the servers that it reads. They may show it a false prefix, but an approval that binds that prefix cannot be mined. The *view* of a plan is the record in the host's cache, cut at the plan's $h$.

**Lemma 3 (true views).** Assume H1 and the hypotheses of Theorem 6, and consider notes only, not transparent coins. If an honest plan is mined on a valid chain $C$, then its view was $\mathrm{Rec}(C[..h])$, whatever headers were shown. Of two such plans of one account, either one lies in the other's view, or they are *concurrent*: their inputs are disjoint, and neither is mined below the other's $h$.

*Proof.* First, $X=rt_h$ on $C$ for the plan's own $h$. On ledger II the flags fix $h$. On ledger I the cache has a path to $X$ from its block $h-1$ with all right siblings 0, and $h$ is odd or that block is not empty, so Lemma (floor)(a) applies. If $h=b$, use Theorem 6(a) on $C$. If $h=b-1$, the cache has an empty block at $b-1$, and $b$ is even, so its root at $b$ is $X$. That is also the root at $b$ of $C[..h]$ followed by an empty block. Theorem 6(a) covers this padded prefix, whose record is $\mathrm{Rec}(C[..h])$. A plan that is mined below the other's $h$ has its fee note and its history in $\mathrm{Rec}(C[..h])$, by Theorem 1. The inputs are disjoint by L1. ∎

**Theorem 4 (void, wait).** (a) An honest plan passes Check, if the branch lists our format, some block below $h$ is not empty, the request passes the tests on values and KEM keys and the host's paths are true. Under the hypotheses for spending, and while the plan is kept, a version at any fee within the cap can then be mined alone in the next block, for as long as the plan has not expired, the branch has not changed, the chain extends $C[..b]$, its notes are within the age cap and unspent, and its transparent coin, if any, is on the chain and unspent. Only an approval of the account can spend them. (b) Assume the hypotheses of Theorem 6, and let syncs reach $b$ on a valid chain. Once a channel has a parent below $b$, the channel adds no wait and no cap. Bursts, batches, payments after a dropped one, and payments after an idle span shorter than $\Lambda$ less the approval's lifetime all go thin.

*Proof.* (a) The host builds the shape, the outputs and the memo by the rules that Check tests, $X$ is the root of a prefix with a block that is not empty, so it is not 0, and Send takes only a parent that passes. Theorem 4(c) of the specification gives witnesses on the unchanged ledger, by an argument that reads neither the memo nor the origin of $\tau$. Its other conditions hold. The plan's transparent id is unused while the coin is unspent. The newest anchor is live, lies above the inputs, and before the expiry is at most one epoch past the plan's. The caps on stamps and groups, which that theorem leaves out, are met by one stamp of $c$ groups, since a branch that allows $4c$ actions in a bundle allows $c$ groups in a stamp (§16 there). On ledger I, the floor's two conditions can be met at every anchor of length at least $h$ (Lemma (floor)(b) of the page on paying once), and an input's true path passes the edited test of inclusion. On ledger II, the anchor that the txid names is still the chain's. The last claim is L4.

(b) A parent is an entry of a bundle with a credited input. So that bundle shows its $cm$ and a nullifier of the account as first words, and the record holds the openings of both. By Base its wtxid climbs to $X$, and Theorem 6(a) gives the host the path. The test on the expiry passes within the span stated. Neither Send nor Check counts the payments on a parent, and no rule of the ledger compares memos. ∎

In (b), the rule for paying once can still delay a payment after a dropped one.

## 5. Privacy and freezes

Our aim is that, beyond what the ledger already makes public, a memo's bytes disclose each group's type and little else. To state this precisely, we compare the wallet with an ideal one, in which a simulator generates the memos from a short list of facts. Both games run the ledger with real keys, signatures and proofs, as does the memo simulation in Appendix G of [the specification](../systems/recursive-design-specification.md), so the theorem concerns only the memo and the wallet's tests.

### The games

No circuit or validator computes $F$, the uses of $H$ in Section 3, $rcm$ from its seed, the words derived from a view root or ML-KEM's rejection hash. We model these as one classical random oracle. The ledger's other hashes stay as they are. Let $col$ be the probability that a collision of them is found. Let $u$ bound both the probability that a uniform $rcm$ gives a $cm$ fixed beforehand, and the excess over $2^{-\beta}$ of the probability that a new descriptor has a given $w$. Both are small if $H$ is a PRF, as the specification assumes.

**The real game.** Honest accounts have uniform view roots and honest hosts, and satisfy H1. Fresh words are uniform. The attacker makes $q$ queries, and plays all other accounts, the miners and the provers. It has four moves.

- *Issue.* An account issues an address. The attacker says whether it is *held*, and if so gets the string.
- *Sync.* A copy, started from any state that it saved or from none, gets the record of a prefix of a valid chain, from a birthday. The attacker picks all of these. (Theorem 6 gives the cache this record, and Theorem 7 treats the reads.)
- *Send.* The attacker names payees, values and texts. A payee is an issued address, or a string that the attacker writes, which is *foreign* unless it is held. The attacker gets the version and its witnesses, or the refusal.
- *Ask.* The attacker learns whether a record credits a group that it wrote.

It sees no viewing key, no message to a device and no timing. Holding and corruption are static. An address whose string may leak later must be marked as held at issue, and an account whose keys may leak must be the attacker's from the start. Whoever gets a string later can tell from its labels which earlier fat groups paid it. Nor is anything forward secret: $ik$ opens every earlier payment to the account, and $ovk$ every earlier one from it.

A group of a plan is *open* if it pays a foreign string, and otherwise *shut*. Both games end at *Stray*, before any wallet reads on, and the attacker then outputs its bit. Stray is the event that a synced chain mines a bundle that is no version of an account's plan, but shows a descriptor of one, a word of one of its outputs, or a nullifier of one of its notes. It needs a failure of extraction, a collision or a forgery. For such a bundle spends a note or coin of the account (L1, L3), so it is a plan of the account (L4), and plans differ in $\rho$.

**The ideal game** keeps a table of the plans, with names for addresses and channels. It draws distinct indices for addresses, and it draws the $rcm$ of each shut payee and the index and $rcm$ of each fee note. A record follows Accept on names. A mined version credits its shut payees, a thin one if its channel is listed, and shows the payer its own groups. Any other credit comes from the simulator. Send runs on these records, never redraws, and leaves the memo to the simulator, which learns the leak $L_D$:

- what the chain shows of every bundle outside the memo, the format number and each group's type;
- the $pk$ of each held address, and which fat groups pay it;
- of an open group, the string, the value, the text, the position and the name of the channel.

The simulator makes the string of a held address from new KEM keys and uniform $sa$, $e_i$, $t_i$ and $mac$. For a fat group to a held or foreign string, it draws $i$ among the labels that no earlier plan has shown for that string, and sets $n$, $d$ and $t$ by the rules. In a shut fat group it samples $ct$ without a key. In an open group it follows Section 3 on uniform coins, and hands $rcm$ to the game. All other fields are uniform, among them every $o$, fee record and $ch\oplus F(ovk,A_r)$. It passes a fat group that is not shut if $(n,t)=(u_i,t_i)$ for a held address, $ct$ is not one that it sampled, and the other tests of Accept pass, apart from that of the rejection key. It tests thin groups under the keys found in this way.

**Counts.** These bound every run. There are $n_g\le 2^{64}$ groups in plans, $J$ addresses, $N$ hash calls by honest parties, and $R$ *trials*, each a test of a group under one key. Of the pairs of groups, $m$ have one account and date. At most $\mu$ fat groups of plans share a date and $w$. For a fat group $p$, let $\nu_p$ of its string's labels have been shown by earlier plans, and let its payer avoid $\eta_p$ of them. Then $\lambda$ bounds the sum of $(\nu_p-\eta_p)/(V-\eta_p)$, where a term is 1 if $\nu_p=V$.

Last, $`\epsilon_{SPR}`$ is the advantage, over all issued keys and shut fat groups, in telling $(ct,K)$ from a ciphertext sampled without a key and a uniform $K$, with access to Decaps on other ciphertexts. This is SPR-CCA security, which [Xagawa](https://eprint.iacr.org/2021/1323) uses to prove KEMs anonymous. That game has one key and one ciphertext. Step 4 below leaves at most $V=32$ shut fat groups per key, so a hybrid over the keys, and then over each key's groups, bounds our advantage by $32J$ times the advantage in that game. The reduction makes the other keys and ciphertexts itself, runs the ledger and the wallets, and needs at most $R$ decapsulations. To $`\epsilon_{SPR}`$ we add the probabilities that Decaps errs on such a group, and that its $ct$ has occurred before. We assume the sum small for ML-KEM-1024, and Appendix D of [the standard-parts design](../systems/standard-parts-design.md) discusses that assumption.

**Theorem 5 (memo bytes).** In this model, the attacker tells the two games apart with advantage at most

```math
\epsilon_{SPR}+\lambda+m(2^{-\beta}+u)+J^22^{-54}+\mu q2^{-128}+n_g^22^{-129}+R(4u+2^{-63})+col+(q+N)^22^{-255}.
```

If the real game runs on past Stray, add the probability that the hypotheses of Section 4 fail in it: the errors of extraction, collision and forgery.

*Proof.* We change the real game in steps. Call a word *closed* if the attacker has not been shown it and cannot derive it from what it was shown. Each game stops if the attacker queries the oracle at a point that holds a closed 256-bit word, if two such words agree, or if two oracle values agree on a whole word. These events, and the trials below that pass with probability $2^{-256}$, make up the last term. So a value at a point with a closed key is uniform, and only honest parties read it.

1. *Fresh points.* View roots are closed, and so are $ik$, $ovk$, $chg$, the KEM's seeds and the plans' randomness. Stop if two groups of plans share an $A_r$, or two outputs a $\psi$ or $cm$ ($col$), if two fee notes of an account share $z$ ($n_g^22^{-129}$), or if two addresses share an index or a label ($J^22^{-57}+(32J)^22^{-65}$). Now KEM keys, coins, $sa$, $e_i$, $t_i$ and $mac$ are uniform.
2. *Own groups.* In a version of the account's plan, $o$ passes and the masks invert, so Accept finds what the table holds. Let $o$ fail on every other group. If it had passed, no nullifier would match, short of Stray. The masks under $ovk$ and $chg$ lie at a new $A_r$, so a fat entry or a fee record unmasks to uniform words. These give a uniform $rcm$, unless the record's $z$ is that of a plan, and a commitment fits with probability at most $u$ for each of four actions, or $u+n_g2^{-128}$ for the fee note. A thin entry may open under a key of an open channel, but without the fee note it enters neither history nor parents.
3. *Dates.* Stop if a new group has the $(dt,w)$ of an earlier group of its account, which costs $m(2^{-\beta}+u)$. Stop too if the $o$ of a group from step 2 would pass at a $(dt,w)$ that the account has not used, which costs $2^{-64}$ per trial. Send then never redraws, and each $o$ and thin $n$ lies at two new points. Every $o$, fee record, masked $ch$ and field of a group with no payee is now uniform.
4. *Labels.* Stop if a fat group draws a label that an earlier plan has shown for its string. Otherwise the label is uniform among those not shown. This costs $\lambda$.
5. *The KEM.* Drop the test of the rejection key. While the test stands, nothing else reads the rejection seed, so an invalid $ct$ would give a uniform $K$, a closed $ch$ and a uniform mask, and $(pk,hr)$ would fit with probability below $2^{-256}$. Next, let the payee's key answer a shut group's $ct$ with the stored $K$, and replace these pairs by sampled ones, at a cost of $`\epsilon_{SPR}`$. The reduction answers all other trials with Decaps.
6. *Shut channels.* A shut $K$ is now closed, and so are $ch$, each $k$ and each $sd$. A copy of $ct$ in another group meets the mask at a new $A_r$, and fails as in step 5. A thin trial on an action that no plan made on this channel meets a new $\psi$, so $k$, $sd$ and $rcm$ are new, and each action passes with probability at most $u$. What remains are versions of plans, which the table delivers. Thin tags, entries, masked pairs and the $rcm$ of shut groups are uniform.
7. *Addresses.* Take a fat trial outside the table, which unmasks $t$ to an index $j$. If $j$ is held, then $n$ must be one of its labels, and so $(n,t)=(u_i,t_i)$. If not, its $sa$ is closed, and $hr$ enters only $fp$, which enters only points with closed keys. So $hr$ is uniform and unread, and the trial passes with probability $2^{-256}$. Refuse it. Each label of an address that is not held is now read once, so $n$ and $t$ are uniform. So is $d$, unless the attacker queries one of its two points. A query fixes $(dt,w)$ and must guess a 128-bit $e_i$, which costs $\mu q2^{-128}$.

The device's test of a parent passes on a plan built from such records exactly when its paths do, and these are the ledger's in both games. What is left reads no closed key and programs no oracle. It is the ideal game. ∎

The bound is useful only on a small scale. Two payers of one address really do pick the same label with probability 1/32, and then everyone sees that their first payments have one payee. So the bound is vacuous by nine payers of one address, or 32 addresses with two payers each. It is also vacuous at 5,800 groups of one account and date.

The ideal game still runs the ledger on the true payees, values and inputs. To conclude that two runs with equal leaks look alike on chain, one also needs the privacy of ledger I or II, and that is open. [The ledger's privacy statements](../zero-knowledge/recursive-privacy-liveness.md) take ideal proofs or unproved assumptions and are for the unchanged ledger, and its specification lists folded change among the losses of privacy, after Theorem 8(a).

### What else leaks

Both games choose inputs, shapes and times in the same way, and these depend on the wallet's private state. Here are the main leaks that we know of, apart from those to servers.

- A payment is fat exactly when its payer's record has no parent for it below $b$ and within $\Lambda$ of its expiry, and everyone sees the type. A channel is opened again if its first payment is dropped, if it lies idle for $\Lambda$ blocks less an approval's lifetime, after a late birthday or by a blind copy. That needs the address string again, and its holders see it.
- Fat payments by two blind copies share a label with probability 1/32. Both are mined only if they are concurrent (Lemma 3). If both take the same lead, one voids the other, but a copy that knows of no loss of state skips the lead when it would add a group.
- A shared input ties a retry to a dropped plan, and so to its payee. A wait reveals a new channel or a loss of state. The expiry and forks reveal $h$.
- For a thin payment, the message to the device holds $ch$ and an old input, so it must stay private. Proving delivery of one payment opens the whole channel. A payer who colludes with the prover of one of the payee's spends can follow the spends of the channel's notes.

By inspection, the light wallet therefore loses some of the games in Section 2 of [the fee-note wallet](fee-note-channel.md), as that wallet and the two-action wallet do. The games forbid visibly reopening an idle channel, repeating a label, voiding a blind copy's payment, and reading over 30 MB per day at 100 payments per second.

### What can freeze a wallet

A send waits for a sync, so a lying server or a flood of junk delays it. It also waits for a free note below $b$. A wallet that was funded once has only one note. A plan that is withheld from the chain expires after 39 to 46 blocks, and locks the note until that expiry lies below $b$, which is 57 to 64 blocks in all.

A fork that reaches below $b$ voids the approval and all that were built on it, so payees lose those receipts until the payers approve again. [Stifter, Judmayer, Schindler and Weippl](https://eprint.iacr.org/2021/1182) study the risks of transactions whose effect depends on the fork. The wallet also gives up proofs at anchors below $b$, approvals with no expiry and bundles shared between accounts. A branch that stops listing its format freezes its funds.

## 6. Reads

Accept is defined on whole blocks, but it needs little of them. A group's *row* holds the group, the chunks of the memo with the header and the group's own fields, the fields of the txid and the wtxid, their paths, and the lowest 10 levels of the wtxid's path. The last group's row has the fee record too. On ledger II a note's path does not pass through the wtxid, so there a row also holds the lowest 12 levels of the paths of its actions' first words, and in the last group of the fee note.

**Locality.** The notes, history and parents in a record are fixed by the rows of the groups on which a tag passes in full. For each of the three tests on a group starts with a tag, and reads only that group's row and the record below. What Accept does for a whole bundle reads the rows on which $o$ passed, and the number $c$, which tells whether a group is unread.

So a reader can download a few bits of every tag, and privately fetch the rows of those that pass. The work lies in doing this with a server that may lie.

### Lists of excerpts

Divide the chain into *units* of 8 blocks, and let $U$ be the tree node over a unit's block roots. Each group in a bundle of exact shape has an *excerpt*. It holds the format number, $dt$, $w$, the label if the group is fat, and the top bits of its tags. If the unit has between $2^\gamma$ and $2^{\gamma+1}-1$ tags of a kind, we keep $\gamma+18$ bits of a thin $n$, $\gamma+12$ of $d$ and $\gamma+11$ of $o$, and never more than 40. The unit's *list* is its excerpts in sorted order, which compresses well.

Short tags invite an attack on our own reader. A stranger can copy the tags of Alice's group into a group of their own, and grind its hash, in $2^{24}$ tries, until it has the same $w$. Bob then fetches the imitation too, and enough of them would make his session stand out.

So repeats are listed with more bits. An excerpt's *sort key* is its $dt$, $w$ and top 16 bits of $n$. The excerpt is *long* if its sort key occurs twice in the last 16 units. It is also long if $\lfloor\text{expiry}/64\rfloor>\lfloor\text{height}/64\rfloor+1$, which confines the short excerpts of one date to 16 units. A long excerpt carries a flag, and adds $W$ and each tag's low 24 bits, on which the imitation almost always fails.

The server keeps two tables of rows for each epoch, one of fat groups and one of all groups. Rows are laid in *slots* of 1,638 bytes, at positions that follow from the lists. In a small bundle a thin row takes one slot and a fat row two, and no row takes more than five.

### Checking a list

A Merkle path shows that a row is real, but not that a list is complete. For that we need **Listing**: a test, using no keys, that passes a list only if it is the list of every valid chain with the given root at that unit's end. Whoever holds the blocks must be able to pass it. On ledger I, where a host may bind $h=b-1$, the same must hold for a *padded prefix*: the blocks $C[..b-1]$ of a valid chain, for a unit end $b$, followed by an empty block, whose root is 0. There are three ways to get such a test.

- **A proof.** Anyone can open all the wtxids under $U$ and prove a product over their excerpts, which the reader recomputes from its list (Theorem 9, in the appendix). That costs 60 kB per sync, and validators never parse memos. Our prover takes 2.4 core-seconds per unit at ten payments per second. The design has no way to pay it or the read servers.
- **Unfolding.** With no proof, the reader downloads those preimages and checks them itself (Lemma 8). At ten payments per second that [takes](../../code/wallets/seed-chain-payment-recovery/reader/opening.out) 2 MB per unit, or 290 MB per day. The wallet does it for up to 5 MB per sync, and beyond that if the user agrees. So a user who accepts the download can send without waiting for a prover, though the server sees that choice.
- **The extra leaf.** On ledger II, validators commit to the list.

Transparent outputs, which are how funds first reach light wallets, form a second list. It is read whole, under a cursor of its own that gates only their spends, and it needs one honest server out of two, or a further rule for validators. In the rest of this section the record means notes only.

### The sync

Rows can be fetched by any one-server private read whose uploads can be simulated from their sizes to within $\epsilon$. It must use fresh secrets, run in fixed time and err with probability at most about $2^{-34}$ on true replies. Its randomness hashes a fresh word with $vr$, the cache, the pass's range and last header, the slots asked and the table parameters that the server offers. So a word that is replayed after a rollback repeats a secret only with the whole upload.

The *cache* is a single snapshot, authenticated under $vr$, that holds nothing unchecked. It has a cursor $a$, which starts at the birthday, and the record $\mathrm{Rec}(C[..a])$. For sending, it keeps the tree's frontier at the birthday and at the cursor, and the block roots in between. It also keeps the notes' paths, their proofs of absence from the epoch trees, and the rows of parents with the upper levels of their blocks' trees. For forks, it keeps the roots and header hashes at the last 13 unit ends and at every 64th. For testing the flags, it keeps the sort keys of the last 29 units. Rows above $a$ that have passed their tests are held by root and rank.

A sync first reads headers back from the tip to the first hash that it has kept, or to one fixed in the software. It refuses a chain with less work than it holds, and rewinds the cache to the last root that still stands. If it lacks the sort keys of the 15 units below the cursor, as at a birthday, it fetches the frontier at the start of those units, and their lists, and tests them as in step 1 below, apart from the flags. Their block roots must lead from that frontier to the root kept at the cursor, and at a birthday they give the frontier and the root there. Then it advances in *passes*. A pass goes from $a$ to $a'$ over at most 64 units of one epoch, and stops at least $\delta=3$ blocks below the tip.

The first three steps of a pass find payments, and the last two keep notes spendable. A spend must prove its nullifier absent from each closed epoch since the note was made. So the wallet *follows* the note through each new epoch tree: it fetches the run of consecutive sorted values around the nullifier, with its path. Such a run is a *row of the epoch tree*.

1. Download the lists and the upper levels of the blocks' trees. Test the headers, the anchors (placing roots by position from the frontier), Listing, the order and the flags. Test that no date is past and that the tables cover the range. A failure or an unknown branch ends the session.
2. Fetch a first batch of rows. It *needs* those whose $d$ passes for any of eight accounts.
3. Fetch a second batch. It needs the rows whose $o$ passes, or whose $n$ passes under a key that was listed at $a$ or has been opened since. To blur the number of channels, it leaves only after the time that $512\cdot 2^i$ keys would take, for the least $i$ that fits. When all needed rows are held, replay Accept and set $a=a'$.
4. For each new epoch tree below the default anchor's epoch, follow $16\cdot 2^i\le 128$ nullifiers through it. They belong to notes worth at least $v_0$ that are not spent 100 blocks deep, half the oldest and half the largest, and are padded with random values.
5. To find their rows in the epoch tree, use an untrusted *router*, which holds 40 bits of each row's first word and whose top level is downloaded. One batch reads the router, and the next reads the rows. A router that is smaller than its batch is downloaded whole.

A group's row is *good* if it opens one wtxid of exact shape that climbs to $U$, with the group, its words and its chunks each at their own rank and the height taken from the path. On ledger II the paths of its notes must climb to $U$ as well. It must match the listed excerpt, and its $A_r$ must be new under that root. The last test matters when a unit has several equal excerpts, which we call a *class*: without it, a server could answer for all of them with one imitation. A class is asked for in a single batch, and held whole or not at all.

Batches are padded to $4\cdot 2^i$ slots with other uniformly chosen rows of the range, and shuffled. A spare slot repeats another. Padding is tested like the rest and then dropped. Batches are split near 64 slots, with the wallet's own rows first and the rest by address. A good batch is written to the cache, and its credits are shown on a clock that does not depend on sends. One bad slot is an *alarm*, which drops the batch and ends the session.

A row of an epoch tree must climb to that tree's digest from the position asked. Neighboring rows share an end. A row is *near* a value if the value's top 40 bits lie between those of the row's two ends, or equal one of them, and the row asked must be near its value. If an end of a row fetched for a value has the value's 40 bits, the neighbor on that side is near too, and the reader *steps*: it asks for one such row that it has not yet fetched for this value, even if it holds the row for another. The values take turns in a queue, with one row per turn, until none needs a step. So the reader fetches all rows near each value, in [batches](../../code/wallets/seed-chain-payment-recovery/hostile/steps.out) whose sizes do not depend on where the router first pointed. One of these rows must bracket the value or contain it, and otherwise the last batch raises an alarm.

A note whose nullifier is found, or that is not followed, is set aside. One that was not followed can catch up later, which shows the server its age. The trees are read again, and the notes that were set aside are released, after a rewind to more than 100 blocks below the highest cursor held, or if a digest does not match the anchor.

Two cases skip the private read. A table with under 160 slots in the range is downloaded, and all its rows are tested. And if a pass needs over 64 slots, and more than one for each 80 kB of listed bundles, the reader downloads those bundles, and tests the rows of all their groups.

Send can start once $a\ge b$ and steps 4 and 5 are done.

### What the cache holds

**Theorem 6 (true or stays).** Assume Listing, the hypotheses of this page's Section 4, an unforged cache and a true birthday. Take any server and any snapshot of the cache.

(a) If a valid chain $C$, or on ledger I a padded prefix, has the cache's root at some unit end $b\le a$, then the cache holds $\mathrm{Rec}(C[..b])$ and true paths, whatever headers were shown.

(b) On the headers of a fixed valid $C$, the rows of epoch trees are true, and the rows held give only credits of $\mathrm{Rec}(C)$. A true server brings a reader that keeps up to within $7+\delta$ blocks of the tip, apart from errors of the private read. This needs a list proof or the user's consent to unfolding, and branches that the software knows.

*Proof.* The root at $b$ was computed by position from the frontier at the birthday and the block roots above it. It equals that of $C$, so these words and each $U$ are those of $C$. The same goes for the units whose sort keys were fetched below a cursor, since their block roots lead to a root that the cache keeps, and so are the ones from which it was computed. So Listing fixes the lists. A good row belongs to a mined group. If a class of excerpts is answered by as many distinct descriptors as it has members, these are the whole class (L1), and so a held group never clashes with another true answer.

A tag that passes in full passes on any of its bits. Take a key that is listed at some height in the range of a pass. Follow its credits down: they lead to a credit below $a$, and then the key was listed at $a$, or to a fat group in the range, which the first batch fetched. So by Locality the reader holds everything that the record uses. Now use induction on the passes, noting that a rewind leaves a prefix.

A path to a root of length between the birthday and $b$ has three parts. The row gives the levels up to the tenth above the wtxid, and the upper levels of the block's trees lead on to the block root. Each was tested against the next. Among the blocks, a sibling over blocks below the birthday is a node of the frontier, and any other is computed from the block roots. On ledger II the row also gives the lowest 12 levels of its notes' paths. There step 1 downloads and tests the upper levels of both trees of each block, the eight headers' words and the path of the extra leaf, and these complete both kinds of path in the same way.

So far we have used Listing, L1 and the trees under the block roots below $b$. A padded prefix has the blocks of a valid chain there, apart from a last one under whose root 0 nothing climbs. So (a) holds for it too.

A row of an epoch tree climbs to a digest that was tested against an anchor of $C$, so it holds the consecutive values of the sorted tree at the position asked. For progress, a true server's feed passes step 1, since whoever holds the blocks can pass Listing, and its rows are good. Each batch holds at least one more class, and each step in an epoch tree moves to a row not yet read for its value. So every pass ends, and the last one ends at the multiple of 8 that lies $\delta$ to $7+\delta$ below the tip. ∎

A light client cannot validate blocks, so a miner who spends the work on $\delta+1=4$ invalid ones can make it show a false note or miss a true one. By Lemma 3, a payment whose prefix holds the falsehood cannot be mined on a valid chain.

### What a server learns

Padding is tested like needed rows, so a server that spoils every row does not learn whether any was needed. But it can spoil a single row and watch who raises an alarm. This is the leak by selective failure that [Laur and Lipmaa](https://eprint.iacr.org/2006/088) allow in their consistent protocols, which refine the covert adversaries of [Aumann and Lindell](https://eprint.iacr.org/2007/060), and that the authenticated retrieval of [Colombo et al.](https://eprint.iacr.org/2023/297) is designed to prevent. We show that alarms are all that false rows buy.

For each session, let the leakage $L_S$ be the network endpoint, the times, the tip, the ranges $(a,a')$, the padded sizes, the open downloads and the tables asked. In the *corrected run*, the server still shows any tip, size or offer, withholds proofs or stops, but the wallet gets the true router and the true row for every slot that it asks, and raises no alarm. Apart from the router, an open download is tested whole and without keys, so a false one counts as a stop. Steps in an epoch tree show in $L_S$, as further batches. At ten payments per second a tree has [about 540,000 row ends](../../code/wallets/seed-chain-payment-recovery/reader/estimates.out), so 16 to 128 values meet one by chance with probability $2^{-17}$ to $2^{-14}$ per epoch. A nullifier that is in the tree is an end once in 24 times. Aiming a step at a known nullifier takes at least $2^{40}$ hashes, or $2^{40}/\nu$ against any one of $\nu$, for a word that must then land on an end. That is little: $2^{40}$ hashes [take](../../code/wallets/seed-chain-payment-recovery/bounds.py) about two core-hours at the faster speed of a trial (below). And such nullifiers can be known, since a plan that is broadcast and then dropped shows ones that its wallet goes on to follow while the notes stay unspent.

**Theorem 7 (servers).** Assume headers of valid chains, fresh randomness and the hypotheses of Theorem 6, whose errors add to those below.

(a) With $Q$ uploads and any lies, clones and rollbacks, the server's view is within $Q\epsilon+\Pr[\text{alarm}]$ of one simulated from the $L_S$ of the corrected run, which the simulator learns as the run goes.

(b) Let no run have more than $l$ batches. An event in the server's view with at most $\theta$ alarms has probability at most $`N_{\theta}(p+Q\epsilon)`$. Here $`N_{\theta}=\sum_{i\le\theta}\binom{l}{i}`$, and $p$ is the event's largest probability in a corrected run with simulated uploads, in which a string of $l$ bits fixed in advance says which batches raise an alarm.

(c) With random oracles, an excerpt is needed only if it is the wallet's, was made under a key that has left the wallet, imitates such a group, or passes by chance. A chain holds at most one short imitation of a group, which takes $2^{24}$ hashes. A long one passes with probability $2^{-24}$ per fee, or takes $2^{64}/\nu$ hashes offline against any one of $\nu$ groups. About 1.2 excerpts per day [pass by chance](../../code/wallets/seed-chain-payment-recovery/reader/estimates.py), for eight accounts and 30 channels at ten payments per second. Combining this with Theorem 5 adds an error of about $2^{-36}$ per group, or $2^{-29}$ under junk.

*Proof of (a) and (b).* Consider a hybrid run, in which the wallet reads the router's answers as the real one does, and asks first for the rows of epoch trees that they point to. In all else it acts as in the corrected run. It takes each such row for the true one at that position if this is near its value, and otherwise for the one that the true router gives. A batch of the real run that raises no alarm gives the wallet true rows of groups and of epoch trees, by the proof of Theorem 6. The rows of a class may come in any order, but a class is held whole, and the wallet uses a row by its position on the chain. The rows near a value, among those that the size shown allows, are consecutive, and two neighbors among them share an end with the value's 40 bits. So from any of them the value's steps reach all, in as many turns as there are rows, whatever was fetched for other values. What the wallet keeps, the row that strictly brackets the value or the fact that the value was found, does not depend on the start. Hence the hybrid can take its steps so that it agrees with the real run until an alarm, and its $L_S$ is that of the corrected run.

All that the wallet sends in the clear is in $L_S$, including the sizes and times that depend on its keys. In the hybrid, replies bear only on which slots later uploads ask. Replace the uploads by simulated ones, from the last to the first. When one is replaced, the later ones are already simulated, so nothing reads its reply. This gives (a). For (b), let the hybrid raise an alarm, dropping the batch and ending the session, in just the batches that a given string of $l$ bits marks. A real run whose verdicts, padded to $l$ bits, form this string agrees with that hybrid throughout. Replace the uploads as before, and sum over the strings with at most $\theta$ alarms. ∎

*Proof sketch of (c).* The short excerpts of a date lie in 16 units, where a second copy of the sort key is long, and at all other points the oracle is fresh. To combine with Theorem 5, note that a reader may have tested a tag's point before an approval publishes it. Redraw the value at the approval, and use the new one from then on, so that later excerpts at this point pass only as imitations. The redraw errs only if one of the two values passes on an earlier excerpt. Those excerpts cannot aim at $w$, which is new. Each of the 16 units has under $2^{\gamma+1}$ such tags, and this gives $64\cdot 2^{-24-18}$ for $n$, and at most $64\cdot 2^{-24-11}$ for $o$ and $d$. These two also depend on the top bits of $n$ or on the label, so only excerpts that repeat those, as aimed junk can, come near the second term. Long excerpts of that date may lie in any earlier unit, but must pass on 24 more bits, which adds at most $2^{-57}$ per unit, or $2^{-36}$ over $2^{24}$ blocks (40 years). ∎

Part (a) says nothing against a server that is willing to cause alarms, and (b) is vacuous once $`N_{\theta}p>1`$. Four syncs per day of two batches each give $l\ge 2{,}920$ in a year. Then $N_2$ is [over four million](../../code/wallets/seed-chain-payment-recovery/bounds.py), so two alarms void the bound for $p=10^{-6}$. By spoiling a row, a server learns in each session whether that row was fetched. So one row spoiled for everyone picks out the sessions of both its payer and its payee. In (c), Grover's search would make a long imitation in $2^{32}$ steps. Taking $W=A_r$ prevents that, at a [computed](../../code/wallets/seed-chain-payment-recovery/reader/estimates.py) 85–108 MB more per day when junk fills the blocks beside ten payments per second.

The permitted leakage matters too. We assume a fresh network endpoint for each session and each broadcast. Otherwise a payee and a server together could pick out a payer, since a send follows a sync. At four syncs per day, one wallet in 360 syncs in a given minute, so three payments single out one of a million. Even with fresh endpoints, the cursor is one of the last 36 or so unit ends, which narrows a million wallets to about 28,000. And a busy wallet outgrows its padding unprovoked. In [a simulation](../../code/wallets/seed-chain-payment-recovery/reader/pad_breaks.py) with 1, 3 or 10 sends per day and as many receipts, the second batch exceeds four slots in 0.5%, 6% or 60% of syncs, or in 1.4%, 9% or 63% on ledger II. Someone who holds the address can force a larger batch for two or three fees, and so tie the address to a session.

### Junk

Anyone who holds an address can make its wallet fetch rows. At ten payments per second, each fee buys 79 kB of traffic for a thin row or 132 kB for a fat one, before padding, and more in a wide bundle. In [our runs](../../code/wallets/seed-chain-payment-recovery/reader/junk.out), 300 such payments cost the reader 25 MB. [We compute](../../code/wallets/seed-chain-payment-recovery/reader/estimates.py) that 1,800 to 9,000 fees per day, by the width of the rows, push it back to downloading bundles, which is 0.7 GB per day. Junk that fills the blocks without aiming at anyone raises every reader from 15 to 111 MB.

Junk channels cost computation, and they last. Each costs the attacker $v_0$ and a fee, and adds a key that the victim must try on every thin group for the next $\Lambda$ blocks. A trial [takes](../../code/wallets/seed-chain-payment-recovery/reader/bench.out) 7 ns with AVX-512 and 95 ns without vector instructions, on a Xeon 8375C in the best of nine runs. So an ordinary wallet with 30 channels spends a quarter of a second per day on trials, at ten payments per second and the faster speed. One day of junk at 500 channels per block, which pays the victim 2.3 million fees' worth, raises that to 0.9 core-hours per day, or 11 at the slower speed. That can freeze a wallet until it changes its seed or the channels lapse, and further junk adds to it without a ceiling.

### Daily reads

We [ran](../../code/wallets/seed-chain-payment-recovery/reader/day.py) one sync of the prototype on a generated chain, and scaled it to four syncs per day. The wallet has eight accounts and 30 channels. The chain's payments have 1.05 groups on average, and a fifth are fat. There is one transparent output for every 100 payments, and three more per block. A header counts as 1,500 bytes, a list proof counts at the size in the appendix, and the server's tables are filled out with repeated blocks.

| MB per day, at this many payments per second | 1 | 6.3 | 10 | 30 | 100 (ledger II) |
|-|-|-|-|-|-|
| Lists | 0.95 | 5.58 | 8.96 | 27.20 | 92.25 |
| Rows, up and down | 2.10 | 2.55 | 2.57 | 3.27 | 4.69 |
| Headers | 1.73 | 1.73 | 1.73 | 1.73 | 1.73 |
| Transparent outputs | 0.37 | 0.75 | 1.03 | 2.50 | 7.64 |
| Epoch trees | 0.32 | 0.54 | 0.57 | 0.58 | 0.64 |
| List proofs | 0.24 | 0.24 | 0.24 | 0.24 | none |
| Total | 5.7 | 11.4 | **15** | 35.5 | 107 |

The recursive design's relay rules stop at 6.7 groups per second, or 6.3 of these payments, and its blocks [fill](../../code/wallets/seed-chain-payment-recovery/reader/estimates.out) at 34 payments per second, so the later columns look beyond it. At ten per second, [restoring a month](../../code/wallets/seed-chain-payment-recovery/reader/month.py) reads 414 MB, with each private read counted at its size on the tables of a whole epoch. That is 5 GB for each year since the birthday, or since genesis if only the seed survives. At the same rate the tables of a whole epoch [take](../../code/wallets/seed-chain-payment-recovery/reader/day.out) 34 GB. The server [spends](../../code/wallets/seed-chain-payment-recovery/reader/times.out) about 7 core-seconds per wallet per day when it answers 64 slots together, and 16 for one wallet alone.

Our private read has two levels, after InsPIRe by [Akhavan Mahdavi, Patel, Seo and Yeo](https://eprint.iacr.org/2025/1352). It rests on key-dependent Ring-LWE, since the client uploads key-switching keys. Its ring parameters are those of [Sabhnani and Wu](https://eprint.iacr.org/2026/1816), with our own rounding and levels, as in Appendix A.4 of [the page on pruned epochs](../sets/pruned-epoch-nonspend.md). Ignoring the key dependence, the core-SVP estimate [gives](../../code/sets/pruned-epoch-nonspend/lattice_sizes.py) them a block size of 599, against 624 for ML-DSA-65. That counts [the primal attack alone](../../conventions.md#the-two-formulas). The secret is 0 in [79% of its coefficients](../../code/wallets/seed-chain-payment-recovery/bounds.py), and we have not priced hybrid attacks on it. Sabhnani and Wu chose the ring's degree and the Gaussian width as the smallest that give at least 128 classical bits by the lattice estimator.

Lemma 14 of that appendix gives the $\epsilon$ of Theorem 7 for the upload of one slot. It sums the advantage over the shapes of table, and adds terms for guessing a seed and for inexact sampling. It programs the hashes that give the public matrices, and counts classical queries.

### Against the other wallets

The other wallets' figures are computed in the cost model of [the payment layer](../systems/payment-layer-costs.md), where a wallet syncs one account three times per day and sends once. The light wallet keeps its four syncs and eight accounts, its list proofs and its transparent outputs. It checks its reads from one server, while the others check theirs only in the second column, against digests from two servers. Its own second figure [prices its private reads](../systems/daily-reads.md) on those lookups. The baseline does not pad its reads. Its lookup tables return a tag's whole entry, and its tag index only a position.

| MB per day at 10 / 30 / 100 payments per second | On reads from one server | On reads checked by two servers |
|-|-|-|
| Light | 15 / 36 / 107 | 25 / 61 / 193 |
| Fee-note | 19 / 39 / 110 | |
| Two-action | 13 / 19 / 36 | |
| Channel | | 20 / 32 / 69 |
| Baseline, on lookup tables | 12 / 13 / 16 | |
| Baseline, on the tag index | 9.8 / 9.9 / 11 | |
| Baseline, on the channel wallet's tables | | 9.6 / 13 / 22 |

At ten payments per second, the light wallet's checked reads from one server cost less than the stateful channel wallet's from two, and 2 to 5 MB more than the baseline and the two-action wallet read. At higher rates it falls behind all three.

## 7. Options

Here are four variations.

**No change to the ledger.** Put a salt in each entry, and give the device the full address string at each approval, so that it can derive $ch$ again by itself. The host must now check that a thin payment has a parent within $\Lambda$ of its expiry, and provers must use only anchors that contain that parent. If they do, payments are still found (Lean: `found0`). But a malicious host can hide a thin payment, which is lost for good if the address string is lost too. Two fat payments with one salt repeat $ct$, lists need two servers, and Lemma 3 is gone.

**A longer nonce.** With $\beta=64$ there are no short imitations, no flags and no repeats at $2^{-24}$. Each excerpt grows by five bytes, so [reads rise](../../code/wallets/seed-chain-payment-recovery/reader/estimates.out) to 20, 49 and 152 MB per day at 10, 30 and 100 payments per second.

**A second server** could hash the first one's answers, so that alarms leak nothing if either is honest. Both must be online, and the work doubles.

**Lookup in place of a scan.** If the lists also commit to sorted keys, a payer can look up its own nullifiers in place of testing $o$. A payee can look up thin tags too, if there are few enough to enumerate: take $F(ch,dt,id)$ for a hidden $`id<16`$ that Check tests. The lists then keep only the fat excerpts, without $o$, which is 2.2 of their 9 MB per day at ten payments per second, and lookups replace the rest. But channels now have caps, blind copies repeat a tag with probability 1/16, and readers ask for values that may later appear on chain.

## 8. Bounds, related work, tests and Lean

### How short can an excerpt be?

Of the 67 bits in a thin excerpt, 44 serve the payee and 23 are the payer's tag $o$. In an ideal model, the payee's part cannot fall below 28. That follows from Theorem 3(b) and Section 8 of [the bounds on stateless copies](memoryless-wallet-copies.md), for 30 channels and a linking advantage of $2^{-24}$ against tests with unlimited computation. The model has each payment filed in one place, one place listed for a fresh key, and copies that send at once and never conflict.

Two questions remain open. Can blind copies repeat a label on chain less often than once in $V$ tries, perhaps by tying the label to the lead when they spend it? And we know four ways to keep a host from stranding a payment: a signed prefix, descent from the first payment, finality, and a ciphertext every time. Is there a fifth?

### Related work

Finding notes from keys and chain by trial decryption goes back to Zerocash, by [Ben-Sasson et al.](https://eprint.iacr.org/2014/349). Sapling and Orchard add diversified addresses and outgoing viewing keys, and sending one ciphertext and then tags is Tachyon's payment flow.

[Auerbach et al.](https://eprint.iacr.org/2026/1926) study stateless tags made of a nonce and its PRF value under a shared key. They prove that, for a natural class of such tags with long nonces, the receiver needs work linear in its number of keys. Our tag has the same shape, but its nonce is borrowed from the ledger, and is too short for their bound to apply. [Qian et al.](https://eprint.iacr.org/2026/2037) analyze labels, scanning costs, omitted payments and matches crafted to single out a light client in Bitcoin's silent payments. They set its detection beside Monero's view tags, which pass by chance, as our excerpts do, but with probability $2^{-8}$. Zcash's light wallets also scan a compact form of each message ([ZIP 307](https://zips.z.cash/zip-0307)), which [Liu and Tromer](https://eprint.iacr.org/2021/1256) count as 116 bytes. Their oblivious message retrieval and the fuzzy message detection of [Beck, Len, Miers and Green](https://eprint.iacr.org/2021/089) move the scan to a server instead. [Goldberg et al.](https://eprint.iacr.org/2026/474) make notes findable on Starknet by enforcing sequential indices.

Having a transaction sign a block hash is an old idea with other uses. [McCorry, Heilman and Miller](https://eprint.iacr.org/2017/694) discuss [Dashjr](https://bips.dev/115/)'s proposal for it as protection against replay across a hard fork. [Gaži, Kiayias and Russell](https://eprint.iacr.org/2018/248) and [Azouvi, Danezis and Nikolaenko](https://eprint.iacr.org/2019/1440) use it against long-range attacks on proof of stake.

### Tests

[The prototype](../../code/wallets/seed-chain-payment-recovery/) implements Check, Accept, Send and the sync on real bytes, with the real hash and KEM. It runs on a test ledger of either kind, which checks each witness directly and treats signatures, proof of work, list proofs and the cache's authentication as ideal. The list prover of the appendix has [tests of its own](../../code/wallets/seed-chain-payment-recovery/list-proof/faults.out). The tests here concern finding and keeping notes. They leave out timing, paying once and the separate cursor for transparent outputs.

Its device refuses [40 hand-made malicious requests](../../code/wallets/seed-chain-payment-recovery/writer/negatives.out), and 30 of them strand a payment or lose the payer's funds once the relevant test is switched off. One of the 30 puts a wtxid among a header's other words, which the Lean model of ledger II leaves free and the design's hash domains exclude. [Random schedules](../../code/wallets/seed-chain-payment-recovery/writer/schedules.out) of clones, restores, drops and forks strand nothing, while the same kind of schedule does strand payments when the prefix is left unbound. None of [our lying servers](../../code/wallets/seed-chain-payment-recovery/hostile/liars.out) gives the reader a false record of a valid chain. When we delete one of four rules of the reader, [random lies](../../code/wallets/seed-chain-payment-recovery/reader/joined.out) expose the deletion for two of them, and aimed lies for the other two.

### Lean

[The Lean development](../../lean/wallets/seed-chain-payment-recovery/) proves Theorems 1 and 2, except that credits can be spent, on ledger I (`funds_T`) and on ledger II (`funds_pin`, where the anchor is bound through a signed word). It derives the ledger facts and Base from each ledger's rules, which in these two theorems hold from genesis. `funds_pin_late` lets ledger II start on a later branch, for an account whose devices sign only on branches with the new rules, and a wtxid then climbs only if its block lies under an extra leaf.

The development assumes a witness for every proof, transparent coins that are used once, and no collision or preimage of 0 among the hash calls made. On ledger II a bundle that binds no anchor has a transparent digest that is 0 or the value of such a call in another domain. The Lean form of H1 says that each message on which a mined group passes the signature check under the account was approved by a device on a request that passed Check, so it also carries unforgeability and the step from a quorum to such a device. The KEM is a parameter, and the model works on words rather than bytes. Given the ledger facts and Base, the theorems' conclusion also holds without Check's test $X\ne 0$ (`funds_any0`): no parent can climb to 0, so that test only makes the other approvals bind a prefix too.

These theorems concern a single memo format, which H1 then fixes for all of the account's approvals. For an account that approves under several formats, with a record that runs Accept under each of them, `foundM`, `foundM_fee`, `seenM` and `balM_iff` give the payments, the fee note, the spends and the balance from H1, the ledger facts and Base. With the rules in force from genesis, `endT` and `endP` derive the facts and Base, with no format in view.

Kernel-checked runs of a deposit, a fat and a thin payment satisfy the hypotheses at this page's sizes, using a stand-in hash and KEM, one signer and two history reads per group (`page_run`, `pin_page_run`, `late_page_run`). The runs on ledger II also mine bundles that bind no anchor; the last run starts ledger II at height 16. In a run at toy sizes that uses the floor edit with the extra leaf, a payer approves under two formats that differ in their number (`ver_run`). On ledger I, deleting the floor edit or any of three tests of the parent's climb strands a payment (`floor_tree_falls`, `climb_tree_falls`).

The development proves model versions of three other results. The record in Theorem 6(a) is `cache_true_tree` on ledger I and `cache_true` with the extra leaf. Lemma 3 is `view_true_tree` with `ordered_tree` on ledger I, for a view that ends at $b$ or $b-1$, and `view_true_pin` with `ordered_pin` on ledger II. The two on ledger I are stated given the ledger facts and Base. All take a true birthday and Listing as hypotheses: on ledger I that a list which passes is true of every prefix of the chain that has its root, and with the extra leaf, present from genesis, that validators hashed the true list into it. Parts of Theorem 4 are `send`, `stays` and `thin_live`, the first two on a ledger with the extra leaf, which `thin_live` assumes from genesis on ledger II. Transparent funds, the choice of inputs, waits, paying once, note paths, epoch trees, the private read, the list proof and privacy lie outside all of these. Theorems 5, 7 and 9 are argued on paper.

## Appendix. The list proof

The prover meets the excerpts in the order of the tree, while the reader holds them sorted and compressed. To keep sorting and compression out of the circuit, each side multiplies together one random linear form per excerpt. A product does not depend on the order, and different multisets almost surely give different products. This appendix is about ledger I.

### Unfoldings

Let $\omega$ be the branch's settings: its formats, $\beta$ and lengths, or two such settings where the branch changes. An *unfolding* of $U$ opens just enough of the unit to read its excerpts.

1. It gives a preimage, in the domain of its level, of every nonzero word on the top $3+14$ levels.
2. It leaves each block's first member, the mints, shut. It opens the other members to depth 13, each word as a node or a wtxid according to its domain, and leaves 0 shut.
3. It opens each wtxid and txid in full.
4. If the bundle has $4c$ actions, a nonzero expiry and a memo, it opens the memo's first chunk, at the depth that the length fixes.
5. If the shape is exact, it opens the chunks that hold tags, and every $A_r$.

**Lemma 8 (one unfolding).** Barring collisions and preimages of 0, $U$ has only one unfolding. On a valid chain or a padded prefix it exists, and lists the groups of the unit's bundles of exact shape.

*Proof.* From $U$ down, each word is the one that validators computed, or the root 0 of the empty block that ends a padded prefix. Domains separate nodes from wtxids, 0 marks only empty positions, and depths come from fields that are already open. ∎

### The relation

Let $E=\mathrm{GF}(2^{192})$, the field in which the design's circuits multiply. Give the $i$-th group, in tree order, a flag $f_i$. Let $\xi_i\in E^2$ be an injective encoding of $f_i$ and the group's excerpt, with its tags cut to the three widths $wd$, and taken long exactly when $f_i$ is set. This fits in 384 bits when $W$ has 64, as in our prover. With $W=A_r$ (Section 6) a long fat excerpt, with a 64-bit word for each of its three tags, has 448 bits before its date. It needs a third coordinate of $\xi_i$ and of $\chi$, with a term $\chi_2\xi_{i2}$ in each form below. Theorem 9 then holds with the same error.

Consider a tuple

```math
x=(\omega,U,N_t,N_f,wd,\phi,\chi,\pi),\qquad\chi\in E^2,\quad\pi\in E.
```

It is *true* if an unfolding of $U$ has $N_t$ thin and $N_f$ fat groups, and there are flags with hash chain $\phi$ such that

```math
\pi=\prod_i(\chi_0+\xi_{i0}+\chi_1\xi_{i1}).
```

The prover has some freedom in laying the unfolding out in its circuits. So the chain $\phi$ also hashes the bits of the layout, and with $U$ these fix the group to which each flag belongs.

A proof for $(\ell_0,\ell,m)$ shows $m\le 512$ true tuples with $`\ell_k=H(\ell_{k-1},H(x_k))`$ and $\ell_m=\ell$. Adjacent proofs merge, and anyone may start anywhere. The statement bounds no depth.

### The reader

The reader takes $\omega$ from the branches in force at the unit's heights, $U$ from the block roots, the counts from the list, the widths from the counts by the rule of Section 6, and $\phi$ from the server. It sets $\chi=G(\omega,U,N_t,N_f,wd,\phi,\text{list})$, where $G$ is a random oracle that no circuit computes, and computes $\pi$ from the list. Hashing $\phi$ keeps the prover from choosing the flags after it has seen $\chi$.

Starting from a word that the server gives, the reader chains its own tuples and then any further hashes from the server, at most $m$ in all, to reach $\ell$. It checks the proof, the order and the flags before it fetches any row.

**Theorem 9 (listing).** Assume that this relation's proofs can be extracted at any depth, with error $\kappa$, by an extractor that passes the prover's queries to $G$ on unchanged. Let $col$ be the probability of a collision or a preimage of 0 in two runs of the prover, the extractor and the reader, let $q$ count the queries of the extractor and the reader too, and put $\sigma=(N_t+N_f)/2^{192}$. The prover stands for all parties that build chains, so the chains below are those built in a run. Their hash calls count, as do those of the extracted witnesses. Except with probability

```math
\kappa+\sqrt{q(col+\sigma)},
```

a list passes the proof only if, on every valid chain or padded prefix with $U$, it holds the excerpts of the unit's groups under some flags. If the reader's sort keys for the 15 units below come from lists that passed in the same way, the test on flags then leaves only the list of every such chain that also has those units. If $H$ is ideal, the error is $\kappa+col+q\sigma$. And if the proof system is complete, whoever holds the blocks can pass the test.

*Proof.* Let $\alpha$ be the probability that $m$ true tuples are extracted and a list passes that the first claim excludes. Fork the prover, the extractor and the reader together at the first query to $G$ for that list, with a fresh answer. By Cauchy–Schwarz, both runs succeed at that query with probability at least $\alpha^2/q$, counting the case of equal answers. Barring a collision or a preimage of 0, the reader's tuple is among those extracted in each run, and both runs give the same unfolding, layout and flags. By Lemma 8 the unfolding lists the unit's groups, so its excerpts under these flags differ from the list's as multisets. The first run fixes them, and the second run's $\chi$ is uniform and independent of it. Distinct multisets give distinct products of linear forms that are monic in $\chi_0$, and these agree at a random point, be it the first run's or another, with probability at most $\sigma$. So $\alpha^2/q\le col+\sigma$. The counts in the tuple are those of the unfolding, and the reader computed the widths from them. Sort keys lie in the part of an excerpt that no flag changes, so the reader holds the true keys of 16 units, and these fix $f$. On a valid chain, the unfolding of Lemma 8 and the flags of Section 6 make the reader's tuple true. ∎

The errors are for one list, and add over the lists that a reader relies on. The reader takes at most $2^{19}$ excerpts in a list, so $\sigma\le 2^{-173}$. The first bound is vacuous from $q=2^{85}$, through its collision term. The second is heuristic, since circuits compute $H$, and so is extraction at any depth, which the recursive design assumes for its own proofs too. A list that passes in error stays in the cache until a rescan.

### Cost

An unfolding [needs](../../code/wallets/seed-chain-payment-recovery/reader/opening.out) 288 bytes and 9 hash compressions for a thin payment, and 512 bytes and 14 for a fat one, with hash prefixes cached and $\phi$ left out. [Our prover](../../code/wallets/seed-chain-payment-recovery/list-proof/) is built on the proof system of the 81 kB variant of the recursive design. Its circuits [use](../../code/wallets/seed-chain-payment-recovery/list-proof/counts.out) 16 compressions for a bundle of one group, 13 more for a bundle of two groups, and 103 more for every eight groups of a wider bundle. They fix the format number, $\beta$ and the memo's lengths, so that $\omega$ is a pair of branch numbers. They open every memo, beyond what step 4 requires, and leave the depth of a member to its domains. Because their work stack is a hash chain using BLAKE3's counter, $col$ counts collisions of the compression function. A single recursion step holds around 6,100 bundles. As many as eight steps merge into one. One more step joins the result to a chain of earlier units, and three shorten it. Times were measured [on a single core](../../code/wallets/seed-chain-payment-recovery/list-proof/units.out) of a Xeon 8375C.

| Payments per second | 1 | 10 | 30 | 100 | 10, in blocks filled with junk |
|-|-|-|-|-|-|
| Seconds to prove one unit, join it to a chain and shorten it | 2.1 | 2.4 | 5.1 | 13.5 | 7 to 18 |

Roughly one second of this goes to those four steps, which several units can share: at ten payments per second, eight units need 1.3 s each. The proof is 59,792 bytes long and is checked in around 7 ms. The reader also spends 14 ns per excerpt on the product. A list proof as long as the 107 kB block proof of the design's 128 kB variant would add 0.2 MB to four syncs a day.
