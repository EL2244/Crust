# A scanning wallet built on a standard KEM

A seed is backed up once. A wallet's files change with every payment, and sooner or later they are lost, restored from an old backup or copied to a second computer. Zcash's Sapling and Orchard protocols handle this gracefully. Viewing keys never change, addresses can be reused, and a wallet with nothing but its seed finds its money again by trying to decrypt every payment on the chain. Can such a *scanning wallet* be built on a standard post-quantum KEM, with its algorithms and parameters unchanged?

We build one on ML-KEM. We prove that its scan cache is dispensable, that a malicious computer cannot take more than the user approves on a signing device, and that honest wallets leak only what we list. The proofs cover classical attackers, with hashes as random oracles and an ideal proof system. The price is a KEM ciphertext in every payment, a ledger that remembers every spend, and addresses that are linked whenever they share a KEM key.

## Three ideas

Each idea replaces something that a wallet would otherwise have to remember.

**Let consensus make coins unique.** A coin is called a *note*, and spending it publishes its *nullifier*, a value that the chain accepts only once. If a payer could create the same note twice, the payee would see two payments and be able to spend only one. So, as in Orchard, each note that a transaction creates is paired with a spend, and commits to that spend's nullifier. No nullifier appears twice on a chain, so neither does any such note.

**Derive the randomness from the payment.** Our wallet has two parts. A *device* holds the seed and signs what the user approves, and a *host* is the computer that scans, builds transactions and proves them. A host restored from a snapshot may draw the same random string twice. If it used the string directly, two different payments would share fields that link them. So it hashes the string together with a secret *hedge key* and a full description of the payment, and builds the transaction from that hash. A replayed string then gives either the same transaction again or, if anything in the description has changed, unrelated random values.

**Spread the addresses over a few KEM keys.** With curves, one decryption key serves any number of unlinkable addresses. A standard KEM does not offer that. If all addresses held the same KEM key, anyone could link them. If each had its own, a restored wallet would have to know how many it had issued, and try every key on every payment. We give an account $g=8$ keys. An address is named by a 16-byte *diversifier*, and a secret hash of the diversifier picks its key. The payer encrypts the diversifier. The payee tries all eight keys, recovers it, and re-encrypts to check that the ciphertext was made for exactly that address.

## What we prove

**The scan cache is dispensable (Theorem 1).** A host saves the results of scanning on its disk. Barring a hash collision, whatever an adversary can do by having that disk erased, rolled back or copied to a second honest host, it can also do to a wallet that recomputes those results every time. That wallet may still consult a log of earlier payments, which the adversary picks, and a stale log has a cost. For example, two copies of a wallet can pay one debt twice, from different notes.

**Loss is bounded by the device's screen (Theorem 2).** An account has a single member or is *shared* among several, and it needs signatures from $t$ of them. The adversary may run every host, and hold every viewing key and fewer than $t$ of the seeds. Even so, the notes that a scan finds have distinct nullifiers, and $t$ members can spend them, once they are old enough and cover the fee. Once an approved payment is mined, its payee's scan finds it, and the payer's scan finds the change. The account loses no more than the amounts that its members approved. This does not fix every destination: our device shows only a sum for value that leaves the shielded pool, or leaves the approved part of a transaction, so a malicious host can redirect that value.

**Transactions leak only what is listed (Theorem 3).** With honest hosts and fresh signing randomness, every byte that the wallets release can be simulated from an explicit table of leakage. This holds when transactions are dropped, the chain is reorganized, addresses are reused and the hosts' randomness is replayed. The table also says what each viewing key gives away, if it is revealed when the account is created. The proof asks only passive security of the KEM.

## What it costs

| Bytes | ML-KEM-512 | ML-KEM-768 | ML-KEM-1024 |
|-|-|-|-|
| Address | 899 | 1,283 | 1,667 |
| Payment: two inputs, a payee, change and a 512-byte memo | 1,578 | 1,898 | 2,378 |
| The same without the memo field | 1,050 | 1,370 | 1,850 |

The transaction header and the proof are extra. By our count, the same payment without a memo leaves [0.77 kB](../../code/shared/tachyon-sizes/) on the chain in [Tachyon](../../01-tachyon.md), Zcash's proposed next protocol, with its share of a merged proof in a block of 910 payments, and 0.99 kB in a block of 75. In the mode of [the cell design](../systems/cell-design.md) that Section B uses, the block proof has [53 kB](../../code/systems/cell-design/bench/table.out), and a share of it brings our 1,850 bytes to [1.91 and 2.56 kB](../../code/wallets/scan-stateless-wallet/limits.out). The wallet also uploads a proof of 59 kB for each cell. Tachyon takes the other road: its wallets keep channel state for each sender and find payments by privately retrieving tags, so only a first contact needs a KEM ciphertext. Its validators can also prune old nullifiers, whereas our Lemma B.3 and Theorem 2 assume that all of them are kept.

With ML-KEM-1024, testing one payment for one account takes [78 µs with vector code, or 0.59 ms with portable code](../../code/wallets/scan-stateless-wallet/scan/time.out). At 100 payments per second, a day of the chain is 20.5 GB, and takes 11 or 85 minutes to scan. Eight keys also buy only a little unlinkability. Among four random addresses of an account, some two share a key with probability 59%, and about 22 addresses show all eight.

Section G derives these figures and evaluates the bounds. With ML-KEM-1024 and $2^{30}$ wallets, their hash terms reach 1 at about $2^{124}$ queries. Decryption failures add another term. It is largest for the guarantee that a payee finds a payment, when the payee's account is shared or malicious. At the failure rates in FIPS 203, it then reaches 1 at about $2^{68}$, $2^{81}$ and $2^{86}$ queries for ML-KEM-512, -768 and -1024. The bounds also have terms for the signature scheme, and the bound on privacy has the advantage against Module-LWE, multiplied by about $2^{78}$ at the counts of Section G. If that advantage is read as running time over the core-SVP cost, the term reaches 1 by a time of about $2^{41}$, $2^{105}$ and $2^{178}$ for the three sets. On that reading, Theorem 3 says nothing for ML-KEM-512 at these counts, and for ML-KEM-768 the term ends before the hash terms do. All these figures are for classical attackers, and Section I turns to quantum ones.

## Related work, Lean and code

The hierarchy of keys follows Sapling and Orchard, in the Zcash protocol specification, and [Jivanyan and Feickert](https://eprint.iacr.org/2021/1173) have a related one in Lelantus Spark. [Cinal](https://eprint.iacr.org/2026/872) studies what privacy such systems keep once a viewing key is revealed. Zerocash, by [Ben-Sasson et al.](https://eprint.iacr.org/2014/349), already receives payments by scanning. [Yilek](https://eprint.iacr.org/2009/474), [Bellare et al.](https://eprint.iacr.org/2012/220) and [Bellare and Tackmann](https://eprint.iacr.org/2016/290) show how to hedge encryption against resets and bad randomness. [Grubbs, Maram and Paterson](https://eprint.iacr.org/2021/708), [Xagawa](https://eprint.iacr.org/2021/1323) and [Maram and Xagawa](https://eprint.iacr.org/2022/1696) study the anonymity of post-quantum KEMs that re-encrypt. Grubbs et al. trace that notion to the key privacy of Bellare, Boldyreva, Desai and Pointcheval (ASIACRYPT 2001), and explain that trial decryption also needs the robustness of [Abdalla, Bellare and Neven](https://eprint.iacr.org/2008/440), under which it is hard to make a ciphertext that is valid for two users. Part (b) of Theorem 2 is our counterpart, and rests on the note's commitment. Fuzzy message detection, by [Beck, Len, Miers and Green](https://eprint.iacr.org/2021/089), and oblivious message retrieval, by [Liu and Tromer](https://eprint.iacr.org/2021/1256), move the scan to a server that learns less than a holder of our detection key.

[Pu, Thyagarajan, Döttling and Hanzlik](https://eprint.iacr.org/2023/1148) and [Mikić, Srbakoski and Praška](https://eprint.iacr.org/2025/112) build stealth addresses on Kyber, and [Hu](https://eprint.iacr.org/2023/062) builds a stateless post-quantum wallet. [Qian et al.](https://eprint.iacr.org/2026/2037) analyze Bitcoin's silent payments, which also bind an output to the inputs beside it. [Arapinis, Gkaniatsou, Karakostas and Kiayias](https://eprint.iacr.org/2019/034) give a formal model of hardware wallets.

[Lean](../../lean/wallets/scan-stateless-wallet/README.md) proves the cores of two lemmas: Lemma B.1, for openings whose hash calls do not collide, and Lemma D.1, for abstract hosts, with an invariant of the keys and the disk alone and with no bound on the cost of the keyless program that tracks their disks. The same folder has symbolic models of a ledger and a wallet, with collision-free hashes and no probabilities. They derive keys and price transactions as the cell design does, have one KEM identifier, and have no device.

[The code](../../code/wallets/scan-stateless-wallet/README.md) has two parts. A C program implements the addresses, the envelope, the outputs and the trials of Section C on ML-KEM, and gives the times. A Python model with ideal primitives removes the wallet's rules one at a time, to see what they prevent. It follows Section C for keys, outputs, trials and the device's checks, and simplifies the ledger, Prove and the disk. Each folder's README lists the departures.

## A. Model and primitives

**Oracles.** Every hash is a random oracle, with one independent oracle for each tag. Inputs are encoded injectively, and every tag names the network. A *query* returns a 256-bit *answer*. A longer output takes several queries, with an answer index, and a shorter one is a prefix of an answer.

We write $`H_{\mathsf{tag}}(x)`$ for the hashes that a transaction's proof evaluates. Treating them as oracles makes sense only because proofs are ideal too. Outside the circuit we write $F(\kappa;\mathsf{tag},x)$ when the first field $\kappa$ is a 256-bit key, and otherwise $G(\mathsf{tag};x)$ or $B(\mathsf{tag};x)$. Each displayed tag has one use, except $\mathsf{bl}$, which has two.

**Ideal proofs.** A functionality keeps a set of statements. $\mathsf{Prove}(\xi,\omega)$ adds $\xi$ if the witness $\omega$ satisfies the relation of Section B, and its queries count as the caller's. $\mathsf{Verify}(\xi)$ tests membership. Proof strings are empty.

**The KEM.** $\mathsf{Gen}$ maps 64 random bytes to a key pair $(ek,dk)$. Encapsulation $\mathsf{Encaps}(ek;\theta)=(K,ct)$ is a deterministic function of $ek$ and 32 bytes $\theta$, with a 256-bit shared key $K$ and a ciphertext $ct$ of fixed length. $\mathsf{Decaps}(dk,ct)$ always returns 256 bits. The wallet supplies all of this randomness itself, so for ML-KEM it needs the deterministic internal functions of FIPS 203, rather than the interface that the standard offers to applications.

The KEM queries none of our oracles, and enters the bounds through three quantities.

- The failure rate $\delta$ is the probability that $\mathsf{Decaps}(dk,ct)\ne K$, over the randomness of $\mathsf{Gen}$ and over $\theta$. We then say that $\theta$ *fails* under the key.
- The likeliest shared key has probability $\sigma$. That is, $\sigma$ is the maximum of $`\Pr_{\theta}[K=K^{*}]`$ over outputs $ek$ of $\mathsf{Gen}$ and strings $`K^{*}`$. Put $\bar{\sigma}=\max(\sigma,2^{-248})$.
- The pseudorandomness term $\mathsf{spr}$ is the best advantage in telling $(ek,ct,K)$ from $(ek,ct',K')$, where $ct'$ is an encapsulation to an independent fresh key and $K'$ is uniform. There is no decapsulation oracle.

**Signatures.** The signature scheme is generic. A 256-bit value $sk$ determines a 32-byte key digest $ak$. $\mathsf{Sign}(sk,\mathsf{msg})$ uses fresh randomness from the device, honest signatures always verify under $\mathsf{Vf}(ak,\mathsf{msg},\cdot)$, and the scheme queries none of our oracles. We write $`\varepsilon_{\mathsf{euf}}`$ for the multi-user EUF-CMA advantage. We write $`\varepsilon_{\mathsf{sig}}`$ for the probability that, in a game, two independent $sk$ share an $ak$ or two signing runs output the same signature.

No game lets the adversary replay or choose the device's randomness, a case about which EUF-CMA says nothing. With replayed randomness, or with a deterministic signer, two approvals of one transaction would also give $`\varepsilon_{\mathsf{sig}}=1`$ and make Theorem 3 vacuous.

The proofs use two small facts about random oracles. An answer that nobody has asked for is still uniform, and an unlikely property holds at only a small share of an oracle's inputs.

**Lemma A.1 (fresh point).** Run any process up to a stopping time. Then compute a point $P$ of tag $\tau$ from the run and from oracles of other tags. On the event that the run has not queried $P$, the value at $P$ is uniform, and independent of the run and of the tables of all other tags.

*Proof.* Fix the randomness of the process and the other tables, and sample the table of $\tau$ lazily. The run and $P$ are functions of the values sampled so far, and the value at $P$ is not among them. ∎

**Lemma A.2 (shares).** Let $2^{256}$ independent events each have probability at most $s$, with $s\ge 2^{-248}$. The probability that a share of at least $8s$ of them occurs is at most $2^{-3189}$.

*Proof.* With $`L=\lceil 8s\,2^{256}\rceil\ge 2048`$, the probability is at most $`\binom{2^{256}}{L}s^L\le(e\,s\,2^{256}/L)^L\le(e/8)^{2048}<2^{-3189}`$. ∎

## B. The ledger under the wallet

The wallet runs on the ledger of our [cell design](../systems/cell-design.md), with pruning turned off and with secrets hashed as ordinary inputs (Appendices A.5 to A.9 there, in the keyed-data mode of A.12). A transaction is a sequence of identical *cells*, each with a proof of its own. A cell holds two *actions*, and an action spends one note and creates one.

An ordinary payment is a single cell. To pay 8 from notes worth 7 and 5, the wallet spends both, puts the change of 4 in output 0, and gives output 1 to the payee. The fee is not part of this balance. If it is 1, consensus writes a public deduction of 1 beside output 0, which is then worth 3. So the fee can change, up to a signed cap, without changing anything that was signed.

### Notes and nullifiers

An account keeps its members' key digests in a *key tree* of depth 4, with root $kr$. The tree's nodes use the tags $`\mathsf{pn}_0,\ldots,\mathsf{pn}_3`$. A member's leaf is $`H_{\mathsf{pl}}(ak)`$, and an unused position holds a filler leaf $`H_{\mathsf{plf}}(\varphi)`$. Four nested hashes lead from this tree to the commitment of a note:

```math
\mathsf{pol}=H_{\mathsf{pol}}(t,kr),\quad\mathsf{ow}=H_{\mathsf{ow}}(nk,\mathsf{pol}),\quad pk=H_{\mathsf{pk}}(\mathsf{ow},bl),\quad cm=H_{\mathsf{cm}}(v,\rho,rcm,pk).
```

The policy $\mathsf{pol}$ says that $t$ members must sign. The owner $\mathsf{ow}$ adds the account's nullifier key $nk$, and $pk$ hides the owner behind a blind $bl$. The commitment $cm$ adds the value $v$, randomness $rcm$, and a field $\rho$ that will hold the nullifier spent beside the note.

Consensus turns each commitment into a *leaf* $\lambda$ of the note tree by adding four public *leaf fields*, and the nullifier $nf$ is computed from the leaf:

```math
\lambda=H_{\mathsf{leaf}}(cm,\mathsf{mode},\mathsf{amt},w_2,w_3),\qquad nf=H_{\mathsf{nf}}(nk,rcm,\lambda,bl).
```

An *opening* is a tuple $(t,kr,nk,bl,v,\rho,rcm,\mathsf{mode},\mathsf{amt},w_2,w_3)$ with $1\le t\le 15$ and $`v,\mathsf{amt}<2^{51}`$. It yields $cm$, $\lambda$ and $nf$ by these formulas. It must be in one of two modes, which gives its value $\mathsf{val}$.

- Mode 0 is for the output of a cell, or *proved* output, where $\mathsf{amt}$ is the deduction. It requires $\mathsf{amt}\le v$, and $\mathsf{val}=v-\mathsf{amt}$.
- Mode 1 is for a *mint*, a note created by a block's coinbase, where $\mathsf{amt}$ is the public amount. It requires $v=0$, and $\mathsf{val}=\mathsf{amt}$.

### Transactions

A transaction has $m\le 2^{11}$ cells, and action $a=2i+j$ is action $`j\in\{0,1\}`$ of cell $i$. These are the *effecting fields* of a cell:

| Field | Bytes | Purpose |
|-|-|-|
| $nf_0,nf_1,cm_0,cm_1$ | 32 each | The two spends and the two outputs |
| $N$ | 24 | A nonce |
| $hdr_0,hdr_1$ | 8 each | The outputs' values, masked |
| $c$ | Set by the KEM | The ciphertext for the payee of output 1 |
| $\mathsf{out}$ | 48 | The payer's record of output 1 |
| $\mathsf{mem}$ | 528 | The memo of output 1, encrypted |

We write $X$ for the transaction's transparent items (its public inputs and outputs), with its lock time and expiry height. $X$ fixes an integer $\mathsf{pub}$, the value that leaves the shielded pool apart from the fee. The sighash $sh$ and the transaction id are trees of $B$-queries over $m$, all effecting fields at their indices, $X$, and the *branch id*, which names the consensus rules in force. A coinbase has mints $(\nu,cm,N,c,\mathsf{out},\mathsf{mem})$, with public amounts $`0<\nu<2^{51}`$.

One transaction can be proved many times. Each *version* of it adds a 16-byte salt $s$, $m-1$ *links* that join the cells, and an *anchor* height $h$, at which the note tree has the root $\mathsf{root}(h)$. The fee $\phi$ is a public function of $(m,X)$ and the chain up to $h$.

A member signs the sighash together with a *scope* $sc=(lo,hi,D,\mathsf{cap})$, which stays off the chain. It approves the *range* of actions from $lo$ to $hi$, until the deadline height $D$, with $\mathsf{cap}$ as the cap on the fee.

### The relation

The cells' proofs together run one small machine over the actions. It adds up the values, and it counts signatures for each *run*, a stretch of actions that spend under one policy. An action has room for one signature, so a run with threshold $t$ needs at least $t$ actions.

The machine's hidden state is $\Sigma=(u,\mathsf{open},sc,\mathsf{pol},\mathsf{need},\mathsf{last})$. Here $u$ is the running balance, and $\mathsf{open}$ says whether a range is in progress, under the scope $sc$. The current run has the policy $\mathsf{pol}$ and still lacks $\mathsf{need}$ signatures, and $\mathsf{last}$ keeps any member from being counted twice. Each cell hands the state to the next in a link, which is a salted hash of it.

The statement of cell $i$ is

```math
\xi_i=(i,m,h,\phi,\mathsf{pub},\mathsf{root}(h),sh,nf_0,nf_1,cm_0,cm_1,lk_{in},lk_{out},s).
```

If $i=0$, the state starts with $u=2^{62}-\mathsf{pub}$ and all else 0. Otherwise it must satisfy $`lk_{in}=H_{\mathsf{lk}}(\mathsf{salt},\Sigma)`$. These rules then apply for $a=2i$, and again for $a=2i+1$. The witness has two bits for each action: $sw$ starts a run, and $act$ supplies a signature.

- (R1) *Input.* A witnessed opening yields $nf_a$. Call its policy $`\mathsf{pol}_a`$, its threshold $t_a$ and its key root $kr_a$.
- (R2) *Membership.* Either $\mathsf{val}=0$, or $\lambda$ has a path to $\mathsf{root}(h)$.
- (R3) *Output.* $`cm_a=H_{\mathsf{cm}}(v'_a,nf_a,rcm',pk')`$, with $`v'_a<2^{51}`$.
- (R4) *Scope.* If $\mathsf{open}=0$, a scope with $lo=a$ is witnessed, and $sw=1$. Always, $a\le hi$ and $h+64\le D\le h+1216$. If $a=0$, then $`\phi\le\mathsf{cap}\le v'_0`$.
- (R5) *Run.* If $sw=1$, then $\mathsf{need}=0$ is required, and $`(\mathsf{pol},\mathsf{need},\mathsf{last}):=(\mathsf{pol}_a,t_a,0)`$. Otherwise $`\mathsf{pol}_a=\mathsf{pol}`$.
- (R6) *Signature.* If $act=1$, then $\mathsf{need}>0$, a signature on $`H_{\mathsf{msg}}(sh,sc)`$ verifies under some $ak$, and $`H_{\mathsf{pl}}(ak)`$ has a path to $kr_a$ at an index $ix$ with $ix+1>\mathsf{last}$. In that case $\mathsf{last}:=ix+1$ and $\mathsf{need}:=\mathsf{need}-1$.
- (R7) *Close.* If $a=hi$, then $\mathsf{need}=0$ is required, and $(\mathsf{open},sc,\mathsf{pol},\mathsf{last}):=0$. Otherwise $\mathsf{open}:=1$.
- (R8) *Balance.* $`u:=u+\mathsf{val}-v'_a`$ over the integers, with $`0\le u<2^{63}`$.

The last cell, $i=m-1$, must end with $u=2^{62}$ and $\mathsf{open}=0$. Any other cell ends with $`lk_{out}=H_{\mathsf{lk}}(\mathsf{salt}',\Sigma)`$.

### Valid chains

A version is *verified* on a chain if all $m$ of its statements verify. The $`lk_{out}`$ of cell $i$ and the $`lk_{in}`$ of cell $i+1$ are read from one field, and $\mathsf{root}(h)$ and $\phi$ are read from the chain.

A nullifier is *filed* when it enters the chain's nullifier set. The chain starts with no leaf, no filed nullifier and a pool of value 0. A block at height $ht$ is *valid* under three conditions.

- Each version in it is verified, names the branch of $ht$ and has a valid $X$. Its anchor lies in that branch, with $ht-64\le h\le ht-11$.
- Each $nf$, in order, is nonzero and not yet filed. It is then filed.
- The pool stays non-negative. It gains $\nu$ for each mint and loses $\mathsf{pub}+\phi$ for each version.

Consensus appends one leaf for each output. Its leaf fields are $(0,\phi,0,0)$ at $a=0$ and $(0,0,0,0)$ at $a>0$. For a mint they are $(1,\nu,ht,\mathsf{rank})$, where $\mathsf{rank}$ is its position in the coinbase. A repeated $cm$ is no error. The note tree has a fixed depth, level tags of its own, and a further tag for empty leaves. We assume that it never fills. A header commits by $B$-queries to its parent and to all of the block's data.

Each branch id fixes a list of the account versions that may be paid, and one KEM identifier $did$. This is the hash of the KEM's name and defining text, which includes the number $g$ of keys per account.

### Four lemmas about the ledger

Let $\mathsf{Col}$ be the event that two queries of the game at different points (tags included) return the same answer, or that a query returns 0. All objects named in a statement count as queried. The next four lemmas hold outside $\mathsf{Col}$, where equal hashes have equal inputs.

**Lemma B.1 (names).** Two openings that yield the same $cm$ agree on $(v,\rho,rcm,pk)$, $(\mathsf{ow},bl)$, $(nk,\mathsf{pol})$ and $(t,kr)$. Two openings yield the same $nf$ if and only if they yield the same $\lambda$, and then they are equal.

*Proof.* Descend from $cm$ through $pk$, $\mathsf{ow}$ and $\mathsf{pol}$. Equal $nf$ gives equal $\lambda$. Equal $\lambda$ gives equal $cm$ and leaf fields, so equal openings and equal $nf$. ∎

So a leaf has at most one nullifier. The second lemma says that the machine does its job: every action is covered by enough signatures, and the values balance.

**Lemma B.2 (tiling).** In a verified version, the actions split into consecutive ranges $[lo,hi]$, each under one scope, and each range splits into runs. All openings of a run have one $\mathsf{pol}$, and signatures on $`H_{\mathsf{msg}}(sh,sc)`$ verify under keys at $t$ distinct leaves of its key tree. The range of action 0 has $`\phi\le\mathsf{cap}\le v'_0`$. Also $\sum\mathsf{val}-\sum v'=\mathsf{pub}$.

*Proof.* Adjacent cells open one link to one state, so the witnesses form one execution, which starts and ends with no range open. A range opens only when none is open, at $a=lo$. It keeps its scope, and closes only at $a=hi$. A run starts at $sw=1$ with $\mathsf{need}=t\ge 1$, and the next $sw=1$ or the close requires $\mathsf{need}=0$. Each decrement uses a leaf of $kr_a$, which $\mathsf{pol}$ fixes, at a rising index. Finally, (R8) telescopes. ∎

For supply integrity, give a mint the *worth* $\nu$, and give a proved leaf the worth $v'-\mathsf{amt}$, with $v'$ from the witness that created it. By Lemma B.2 this is never negative. Call a leaf *spent* once a witness with its $\lambda$ has filed its $nf$.

**Lemma B.3 (supply).** On a valid chain, distinct leaves have distinct $\lambda$, and the pool equals the total worth of the unspent leaves. After any further verified version with distinct unfiled nullifiers, this equality still holds and the pool is non-negative.

*Proof.* By (R3), the $\rho$ of a proved leaf is a filed nullifier, and no value is filed twice. So proved leaves differ in $cm$. Mints differ from them in mode, and from each other in $(ht,\mathsf{rank})$.

An input with $\mathsf{val}>0$ has a path to $\mathsf{root}(h)$. Comparing the path with the true tree from the root down shows that $\lambda$ is a leaf of the tree, and not an empty one, whose tag differs. The input's $\mathsf{val}$ is that leaf's worth, because $\lambda$ fixes the leaf fields and $cm$ fixes $v$. By Lemma B.1 the leaf has no other nullifier, so it was unspent and is spent once. If an input has $\mathsf{val}=0$ and its $\lambda$ is a leaf, or later becomes one, that leaf has worth 0 for the same reason. So the unspent worth changes by $-\sum\mathsf{val}+\sum v'-\phi=-(\mathsf{pub}+\phi)$, as the pool does. ∎

The last lemma goes the other way: a balanced and signed payment can be proved.

**Lemma B.4 (completeness).** Suppose that a transaction has:

- one scope, with $lo=0$ and $hi=2m-1$, that meets the inequalities of (R4);
- runs of at least $t$ actions for each policy, and for each run signatures on $`H_{\mathsf{msg}}(sh,sc)`$ under keys at $t$ distinct member leaves of its key tree;
- openings for all inputs, where every input of positive value is a leaf under $\mathsf{root}(h)$, and outputs as in (R3);
- $\sum\mathsf{val}-\sum v'=\mathsf{pub}$, with both sums and $|\mathsf{pub}|$ below $2^{60}$.

Then every cell has a valid witness, even if $\mathsf{Col}$ occurs. If moreover the $nf$ are distinct and unfiled, $X$ is valid and the height is allowed, then outside $\mathsf{Col}$ the version is valid in a block.

*Proof.* Set $sw=1$ at the start of each run and $act=1$ at its first $t$ actions, taking the signers in the order of their indices. The balance $u$ stays strictly between 0 and $2^{63}$. No $nf$ is 0 outside $\mathsf{Col}$, and the pool stays non-negative by Lemma B.3. The model has no cap on the size of a block, and the note tree never fills. ∎

The cell design does limit the cells, maps and proofs of a block (rules C1 and C3 of Appendix A.9 there). The cap on cells lets their notes fit in the block's tier of the tree. On its ledger, this lemma and parts (a) and (c) of Theorem 2 are about a block that has room for the version.

## C. The wallet layer

We first define the keys, the addresses and what an output carries, and then how a scan reads it. After that we follow a payment through its four steps: the host plans it and builds it, the device approves it, and the host proves it.

### Keys

A *single* account has one member, and a *shared* account may have up to 15. A member's device stores a uniform 256-bit $\mathsf{seed}$ and nothing else. It derives keys along a $\mathsf{path}=(\mathsf{net},\mathsf{ver},\mathsf{kind},\mathsf{idx})$: the network, the *account version*, whether the account is single or shared, and an index. Each member has a signing key $sk$ with digest $ak$, and contributes secret *view bytes* $vb$:

```math
sk=F(\mathsf{seed};\mathsf{sk},\mathsf{path}),\qquad vb=F(\mathsf{seed};\mathsf{view},\mathsf{path},t,\text{all members' }ak).
```

An account with $n_m$ members is given by its *descriptor* $Z=(\mathsf{path},t,(ak,vb)\text{ of all members})$. The descriptor is *well formed* if the $ak$ are strictly increasing and $1\le t\le n_m\le 15$, with $t=n_m=1$ for a single account. It *lists* a seed if the pair $(ak,vb)$ derived from that seed, at the descriptor's path, threshold and key list, is one whole member. So a single account is determined by its seed and path.

Everything needed to view an account follows from $Z$. The account's name is $\mathsf{acc}=G(\mathsf{acc};Z)$ and its view seed is $vs=G(\mathsf{vs};Z)$. The view seed gives the fillers of the key tree, $\varphi_i=F(vs;\mathsf{fill},i)$ for $`n_m\le i<16`$, and four keys:

```math
nk=F(vs;\mathsf{nk},\mathsf{pol}),\quad iv=F(vs;\mathsf{iv}),\quad chg=F(vs;\mathsf{chg}),\quad ovk=F(vs;\mathsf{ovk}).
```

From $iv$ come a diversifier key $`dk^{*}`$ and a detection key $dt$. From $dt$ come a KEM seed $sd$ and the $g$ KEM key pairs, where $g\le 256$ is a power of two:

```math
dk^{*}=F(iv;\mathsf{dk},\mathsf{ow}),\quad dt=F(iv;\mathsf{dt},\mathsf{ow}),\quad sd=F(dt;\mathsf{kem},did),\quad(ek_y,dk_y)=\mathsf{Gen}(F(sd;\mathsf{key},y)),\ y<g.
```

So the owner can hand out keys at six *levels*, none of which can spend.

| Level | Contents | Its job |
|-|-|-|
| Full viewing key | $Z$ | Deriving the other five |
| Incoming viewing key | $(\mathsf{net},\mathsf{ver},\mathsf{ow},iv)$ | Issuing addresses and reading receipts |
| Detection key | $dt$ | Noticing that a payment has arrived |
| Outgoing viewing key | $ovk$ | Making and reading records of payments sent |
| Change key | $(chg,\mathsf{ow})$ | Making and reading change |
| Proving key | $(nk,t,\text{all }ak,\text{all }\varphi_i)$ | Proving, given the notes and signatures |

A level can reveal more than its job needs. The detection key also shows each payment's diversifier, and opens the value and memo of payments to any address that its holder knows. Section F says exactly what each level reveals. All of them are [static](../../goals.md#r40), so there is no forward secrecy and no way to revoke one.

A host also holds a hedge key $hk$, which recovery never needs. It is either $F(\mathsf{seed};\mathsf{hedge},\mathsf{acc})$, which the device exports only together with $Z$, or $F(vs;\mathsf{hedge}')$. The KEM keys depend on the KEM identifier, so in the theorems a *wallet* is a pair (account, $did$).

Three names stand for fixed texts, and a changed text must always take a new name. A one-byte KEM name stands for one $did$. The account version stands for the signature scheme with its parameters, the tree's shape and the tags, since $sk$ is bound to its scheme only through $\mathsf{ver}$. It names no kind, $t$ or $n_m$. The *parameter text* is the name of the rules below for envelopes, notes, scanning, building and filler. The games run one text of each kind.

### Addresses

Any 16-byte diversifier $d$ gives an [address that can be reused](../../goals.md#r41). It is chosen freely, or drawn as $`F(dk^{*};\mathsf{rnd},z)`$ from a random string $z$. It determines the blinded owner $pk$ that goes into the note, and an *address tag* $sg$:

```math
bk=F(dk^{*};\mathsf{bk},did,d),\quad bl=F(bk;\mathsf{bl},\mathsf{ow}),\quad pk=H_{\mathsf{pk}}(\mathsf{ow},bl),\quad sg=F(dt;\mathsf{sg},did,d).
```

Only a holder of $dt$ can compute the tag, so it marks $d$ as issued, with no list to keep. Appendix D.1 of [the sealed-cell design](../systems/sealed-cell-design.md) shows what fails without it.

The address's *class* $y(d)=F(sd;\mathsf{cls},d)\bmod g$ selects its KEM key. Its body and its 32-byte *fingerprint* are

```math
\text{body}=(\mathsf{ver},\mathsf{net},\text{KEM name},d,sg,ek_{y(d)}),\qquad fp=G(\mathsf{au};pk,\text{body}).
```

Let $au$ be the first 16 bytes of $fp$. The address is $(pk,\text{body},au)$, and its short form is $adr=pk\Vert au$. Screens show $fp$ in full.

An address is *payable* on a branch if $au$ checks, the network is ours, the account version and the KEM are listed for the branch, and $ek$ is well formed. A new $did$ therefore retires every address and its $pk$. It strands no funds, because a scan takes $did$ from the block that it is reading.

### The envelope

The payer must deliver two things: a 32-byte secret $\mu$, from which the note is derived, and the diversifier. It binds both to a *label* $ad$, which says where the output sits. For action $a=2i+j$,

```math
ad=B(\mathsf{lab};0,nf_a,N,j),\qquad\rho=nf_a.
```

A mint has no nullifier beside it, and uses $ad=\rho=B(\mathsf{lab};1,ht,\text{parent hash},\mathsf{rank},\nu,N)$.

The *envelope* is $c=\mathsf{Enc}(d,sg,ek,\mu,ad)=(ct,w,x)$, where

```math
\theta=G(\mathsf{coin};\mu,ad,d,sg),\quad(K,ct)=\mathsf{Encaps}(ek;\theta),\quad w=\mu\oplus G(\mathsf{wrap};K,ad),\quad x=d\oplus G(\mathsf{mask};\mu,ad).
```

These values form a loop. The shared key unmasks $\mu$, which unmasks $d$. From $d$ the payee recomputes $sg$, and then it has all that it needs to repeat the encapsulation.

Decryption $\mathsf{Dec}(dt,did,c,ad)$ goes round this loop for every $`y<g`$. It computes $K'=\mathsf{Decaps}(dk_y,ct)$, and then $\mu'$, $d'$, $sg'$ and $\theta'$ by the same formulas. Class $y$ *passes* if

```math
y(d')=y\quad\text{and}\quad\mathsf{Encaps}(ek_y;\theta')=(K',ct).
```

The result is the $(d',\mu')$ of the least passing class, or a rejection if there is none. A passing class has $c=\mathsf{Enc}(d',sg',ek_y,\mu',ad)$, so the payee accepts only what an honest encryption to one of its addresses could have produced. Without these tests, a payer could combine the KEM key of one of our addresses with the rest of another, and learn whether they belong to one account by seeing whether the payment arrives.

A cell with no payee carries filler. $\mathsf{Fill}$ turns a uniform string into a throwaway KEM key, an encapsulation to it, and uniform $w$ and $x$.

### Outputs

Every output is made from a *note key* $k$. $\mathsf{Note}(k,pk,v,\rho)$ computes $cm$ as in Section B, with

```math
rcm=F(k;\mathsf{rcm},pk,v,\rho),\qquad hdr=(v\text{ in 51 bits},0^{13})\oplus F(k;\mathsf{pad},cm).
```

The memo $tx$ is padded injectively to 512 bytes, and encrypted under $km=F(k;\mathsf{mem})$ with a 16-byte tag $tg$ that also serves as the nonce, as in the SIV mode of [Rogaway and Shrimpton](https://eprint.iacr.org/2006/221):

```math
tg=F(km;\mathsf{tag},ad,cm,tx),\qquad\mathsf{mem}=(tg,\ tx\oplus F(km;\mathsf{str},tg)).
```

$\mathsf{Open}(k,pk)$ reverses this, with the commitment as its check. It unmasks $hdr$ and requires the zero bits (a mint has no $hdr$, and $v=0$). It then recomputes $rcm$, and requires the recomputed $cm$ to match. The memo *reads* if its tag recomputes, and otherwise the result is "no memo".

Output $a$ uses the keys of the account that owns $nf_a$, and a mint uses those of the miner's account. There are two types of output. Below, $r$ is the hedged randomness of the transaction, which Build will define.

An **own output**, such as change, needs no KEM, since its owner can derive the key from the label:

```math
k=F(chg;\mathsf{own},ad),\qquad bl=F(k;\mathsf{bl},\mathsf{ow}).
```

At $j=1$ it also has $c=\mathsf{Fill}$ and a random $\mathsf{out}$, both taken from $F(r;\mathsf{pack},a)$.

A **pay output** sits at $j=1$ or is a mint. It has $c=\mathsf{Enc}(d,sg,ek,\mu,ad)$ for the payee's address, with

```math
\mu=F(ovk;\mathsf{mu},did,ad,adr,fs),\quad k=G(\mathsf{note};\mu,ad,d,pk),\quad\mathsf{out}=adr\oplus F(ovk;\mathsf{out},ad,cm,fs).
```

The payer's *keep bit* decides $fs$. With $fs=0$ the payer keeps a *record*: from $ovk$ and the chain it can later unmask $adr$, recompute $\mu$ and read the payment back. With $fs=F(r;\mathsf{fs},a)$ it keeps none.

An action with nothing to spend takes a *dummy input*. This has $v=0$, all leaf fields 0, and $(\rho,rcm,bl)=F(chg;\mathsf{dum},\mathsf{ow},N,j)$, which takes three answers.

### Scanning

A *slot* is one output as a scanner sees it: its $did$, the data of its label, $cm$, and those of $hdr$, $c$, $\mathsf{out}$ and $\mathsf{mem}$ that it has. Only mints and outputs at $j=1$ have the last three. The $did$ is that of the block's branch, never that of the chain's tip. The scanner runs four *trials*, each of which looks at one slot with one account's keys.

| Trial | Its question | Its steps |
|-|-|-|
| $\mathsf{In}$ | Was this paid to us? | Run $\mathsf{Dec}$, derive $pk$ from $d'$, compute $k$, and run $\mathsf{Open}$ |
| $\mathsf{Own}$ | Is this our own output? | Compute $k$, $bl$ and $pk$ as for an own output, and run $\mathsf{Open}$ |
| $\mathsf{Out}$ | Did we record this payment? | Unmask $adr$ with $fs=0$, compute $\mu$, $d=x\oplus G(\mathsf{mask};\mu,ad)$ and $k$, and run $\mathsf{Open}$ |
| $\mathsf{Dum}$ | Is the input our dummy? | Compare $nf_a$ with the nullifier of the dummy at $(N,j)$ |

$\mathsf{Own}$ and $\mathsf{Dum}$ run only on proved outputs. The first three trials *accept* a leaf if $\mathsf{Open}$ passes and, in mode 0, $\mathsf{amt}\le v$, where the scanner reads the leaf fields from the chain. When $\mathsf{In}$ or $\mathsf{Own}$ accepts, it *credits* the leaf to the account, whatever $\mathsf{out}$ and $\mathsf{mem}$ hold.

Anyone who holds $ovk$ can make an output that our $\mathsf{Out}$ accepts. So a record is *believed* only when the account also owns the input beside it: $\mathsf{Out}$ accepts a proved output $a$, and either $nf_a$ is the nullifier of a held note or $\mathsf{Dum}$ passes. Any other record is shown as "made by a holder of $ovk$".

$\mathsf{Scan}$ is a left fold over the valid blocks, starting from a block called the wallet's *birthday*. Its state is the set of credited leaves, with their paths and spent marks, and the records. The set is keyed by $(cm,\mathsf{mode},w_2,w_3)$, and keeps the earliest leaf for each key. A held note is marked spent when some $nf_a$ equals its nullifier. Three further rules govern the scan.

- A field is used only after it checks against the header commitments, and no trial runs on an unmined version. A client that does not download whole transaction bodies reports $\mathsf{out}$ and $\mathsf{mem}$ as not read.
- The set of account indices $\mathsf{idx}$ to scan is a setting, and never depends on what was found.
- Trials do constant work and trigger no traffic.

### Plan

$\mathsf{Plan}$ turns the user's request into a *plan*, the payment laid out for approval. We fix only the rules that it must obey, and the theorems hold for every such function.

It is a deterministic function of the request, the scan's plaintext results (positions, values and marks), the chain, and the *advice* of Section D, which includes the host's log. The only facts that it takes from the advice with the help of a key are tests of the form "this logged $nf$ belongs to that held note".

$\mathsf{Plan}$ either refuses, or returns $h$, $m$, $X$, one scope with $lo=0$ and $hi=2m-1$, the accounts, one run for each account, the inputs and the outputs. The accounts are one shared account, or up to four single accounts of one seed. An output is given by its type, address, value, memo and keep bit. The plan meets the plaintext conditions of Lemma B.4 and of the device, and these rules:

- Each cell has at most one payee.
- Output 0 is own, and holds at least $\mathsf{cap}$.
- A run that keeps value contains an action with $j=0$, and its change sits there.
- The remaining inputs are dummies, and the remaining outputs are own, with value 0 and an empty memo.

The number of cells is public, so an observer learns a bound on the number of payees and on the threshold.

### Build

Build turns a plan and a random string $z$ into cells, and one run of it is a *build*. It first hashes a full description of the payment, as $V=G(\mathsf{view}';\ldots)$ on these inputs:

- the branch id, the parameter text, $did$ and the hash of block $h$;
- $m$, every $Z$, the runs, the scope, and the real inputs' $nf$ by run;
- for each payee, $fp$, the value, the memo and the keep bit;
- the value of each output with $j=0$, at its index (which names its run), and $X$.

The hedged randomness is then

```math
r=G(\mathsf{r};z,\text{all }hk,V),
```

and it never leaves RAM. Cell $i$ gets the nonce $N_i=F(r;\mathsf{N},i)$. By rejection sampling, the stream $F(r;\mathsf{ord},\cdot)$ places the inputs uniformly within their run, and the payees uniformly over the cells, starting from the order in which $V$ lists them. Every effecting field now follows from the formulas above.

For mints, $V=G(\mathsf{view}'';\ldots)$ takes the branch id, the parameter text, $did$, $Z$, $ht$, the parent hash and every $(fp,\nu,\text{memo},\text{keep bit})$, and the stream orders the ranks.

### Approve

The device does not trust the host. It receives *references* to the accounts that it should sign for, the transaction, the scope and the openings. It then recomputes what it is about to show.

- (D0) *Accounts.* The references are one shared account or up to four single accounts. Each is well formed and lists this device's seed. The device makes the same test before it exports a key or displays an address.
- (D1) *Sighash.* Recompute $sh$, reading each cell of the range whole and at its index. The range must consist of whole cells, and the branch must be in the device's table.
- (D2) *Inputs.* Recompute every $nf_a$ of the range from an opening under the $(nk,\mathsf{pol})$ of a referenced account, which we call $`\mathsf{ref}_a`$. The value 0 is accepted only for the dummy at $(N,j)$.
- (D3) *Outputs.* Every output of the range is own or pay, under the keys of $`\mathsf{ref}_a`$. For an own output, recompute $cm$ and $hdr$. A pay output needs $j=1$ and a payable address, and its $\mu$, $c$, $k$, $cm$, $hdr$, $\mathsf{out}$ and $\mathsf{mem}$ are recomputed from the address, the value, the memo and $fs$. If $lo=0$, output 0 is own with $v\ge\mathsf{cap}$.

  For a reference $A$, let $`\mathsf{in}_A`$ be the total value of the inputs with $`\mathsf{ref}_a=A`$. Let $`\mathsf{kept}_A`$ be the sum of $v$ over its own outputs, with $v-\mathsf{cap}$ in place of $v$ at $a=0$, counting only amounts that reach a dust threshold. With several references, each must have $`\mathsf{kept}_A\le\mathsf{in}_A`$.
- (D4) *Screen.* For each reference, show its path, $t$, $n_m$, $\mathsf{acc}$, $`\mathsf{in}_A`$ and $`\mathsf{kept}_A`$. Then show each payment as $(fp,v,\text{memo},\text{record or not})$, followed by the remainder $\mathsf{rem}$ defined below, $\mathsf{cap}$ and $D$. On the user's approval, sign $`H_{\mathsf{msg}}(sh,sc)`$ with the key of each reference. The signing keys sign nowhere else.

The remainder is the value that the screen does not otherwise account for:

```math
\mathsf{rem}=\sum\mathsf{in}-\sum\mathsf{kept}-\sum\text{payments}-[lo=0]\,\mathsf{cap}.
```

The transparent items $X$ enter $sh$, but are not shown, and we do not model their handling or their keys. Section E says what a host can do with that freedom.

Rule (D0) and the bound on $`\mathsf{kept}_A`$ protect the change. Without them, a malicious host could get our device to send the change, beside a dummy input, to an account whose descriptor only the host knows. Two duties remain with the user: to compare $\mathsf{acc}$ and $fp$ with the agreed values, and to refuse a far-off deadline $D$, since the device has no clock.

### Prove

The host now holds a *session*: the plan, the openings and the signatures. If it loses the session, it builds again. Otherwise Prove takes the session, a chain and a second random string $z'$. It picks the newest allowed anchor $h$, and refuses unless (R4) holds and the real inputs lie under $\mathsf{root}(h)$. The version's salts are hedged as the build was:

```math
e=G(\mathsf{e};z',\text{all }hk,sh,\text{all }N,h,\mathsf{root}(h),\phi,\text{all states},\text{all signatures}),\quad s=F(e;\mathsf{s}),\quad\mathsf{salt}_i=F(e;\mathsf{salt},i).
```

### Disclosing a payment

One output can be shown to a third party in two ways, and neither proves who paid. The pair $(pk,k)$ verifies if $\mathsf{Open}$ accepts. A *delivery proof* $(\text{address},\mu)$ also covers the envelope. It verifies if the slot has a $c$, the address is payable on the block's branch, $c$ and $k$ recompute, and $\mathsf{Open}$ accepts.

### Differences from the cell design

This wallet is a smaller relative of the one in [the cell design](../systems/cell-design.md) and [its specification](../systems/cell-specification.md), and the theorems are about the definitions given here. The cell design uses the same envelope, as *wrapped ML-KEM*. We do not cover its [diversified KEM](../delivery/lwe-diversified-addresses.md), which gives one key many unlinkable addresses.

We do not model that design's upgrade word (a field reserved for a later change of signature scheme), its compact viewing key, enrollment of shared accounts, joint sessions, delegated proving, attestation proofs, indexed diversifiers or detection server. Its device names transparent outputs on the screen, and its drawn diversifiers depend on the KEM identifier (Appendices B.10 and B.5 there). Neither holds here.

[The cell design's prototype](../../code/shared/cell-prototype/README.md) has this envelope and these trials too, under that design's keys: a policy names its signature scheme, key leaves hold the upgrade word, and the last leaf binds the view seed. By default it hides notes by the commitments of that design's standard mode, and its device checks and shows the transparent items.

## D. Losing the wallet's files

A wallet that rescanned the whole chain for every request would have no cache to lose. A practical host saves its scan, and we want that to change nothing but its speed.

This takes some care. Suppose that a host saved its position only when it found a payment. Its next request to the block server would start from there, and show whether the last scan had found one. The cure is to make every visible decision about the disk *keyless*, that is, independent of the wallet's keys. An outsider can then predict all that shows of the disk, and the rest of it can be recomputed from the chain. So the disk can be replaced by a value that the adversary itself supplies.

### A program with a disk, and one without

We call a program *keyless* if it is not given the wallet's keys. Its time and its queries count as the adversary's, which is what keeps it from finding the keys by search.

A host program $\Pi$ runs in steps. A step takes the static keys $\kappa$, a chain $C$, a request $rq$, RAM and randomness. It reads the disk at most once, and writes it at most once.

A *diskless program* $S(\kappa,C,rq,\alpha,\mathsf{RAM};\text{randomness})$ takes a value $\alpha$, the *advice*, in place of the disk. It gets $C$ for free, and outputs all messages, including the requests that it would make to the network.

We say that $\Pi$ *refines* $S$ outside an event $E_0$ if there are a predicate $\mathsf{Inv}(\kappa,\text{disk})$, a map $\mathsf{adv}$ from disks to advice, and a keyless program $\mathsf{upd}$, with the following properties outside $E_0$. The predicate may also read the history of the game so far, such as the chains that hosts were given. But once it is true of a disk, it must stay true as the history grows.

- (I0) The empty disk meets $\mathsf{Inv}$, and its advice is a constant $\alpha_0$.
- (I1) A step on a disk that meets $\mathsf{Inv}$ and has advice $\alpha$ leaves a disk that meets $\mathsf{Inv}$ and has advice $\mathsf{upd}(\alpha,C,rq,\text{messages})$.
- (I2) The messages, results and RAM of that step equal those of $S$ on $\alpha$ and the same randomness.

Now take any game in which an environment calls hosts. The game $G^{+}$ adds four oracles, which may be called at any step boundary, and concurrently. Restore empties a disk. Rollback installs an earlier content that was written under the same keys. Clone starts a new host with those keys on such a content. Crash erases RAM. The environment never reads a disk or writes content of its own to one, so stolen or tampered files are not covered.

The game $G^0$ runs $S$ in place of $\Pi$. Its environment supplies $\alpha$ at each step, and may erase or reuse RAM.

An environment $\mathcal{E}$ for $G^{+}$ becomes an environment $\mathcal{W}^{\mathcal{E}}$ for $G^0$ as follows. $\mathcal{W}$ keeps a table with the advice of each host and of each past write. It enters $\alpha_0$ for an empty disk, and updates the table by $\mathsf{upd}$. It performs the four oracles on the table, and calls $S$ with the host's entry. So it is keyless, and apart from keeping the table it costs one run of $\mathsf{upd}$ for each step.

**Lemma D.1 (refinement).** Suppose that $\Pi$ refines $S$ outside $E_0$. Then for every environment $\mathcal{E}$, the output distributions of $\mathcal{E}$ in $G^{+}$ and of $\mathcal{W}^{\mathcal{E}}$ in $G^0$ are within $\Pr[E_0]$.

*Proof.* Couple the randomness and the oracles of the two games, and induct over calls, outside $E_0$. Every disk ever installed is empty or an earlier write under the same keys, so it meets $\mathsf{Inv}$ by (I0) and (I1). Its advice is the table's entry by (I1), and so the step's outputs agree by (I2). ∎

### The wallet's disk

Our host's disk holds a cache and a log.

A *cache entry* has a header, which names the accounts, the key level, how much of each block is read, the birthday and the parameter text. It holds the hashes of the last 128 blocks scanned, the scan state at the last of them with undo data, and a checksum. A bad checksum counts as the empty disk.

To scan, the host takes an entry whose header fits the request, and rewinds it to its newest block in $C$. If it has no such block, the entry counts as absent. The *scan range* runs from that block, or from the birthday if the entry is absent, to the tip. At the end of every scan range, whether or not anything was found, the host writes a new entry, unless the stored one lies on a chain of more work.

The host also needs the note tree's frontier at the birthday, anchors, fee prices and the mempool, and it reads these by keyless rules. It writes nothing unless the frontier, the anchors, the prices and the blocks check against the headers of $C$.

The *log* lists earlier calls, each with its request, block hash and released version. Keyless rules add and prune its entries, never by ownership or by what a scan found.

The advice is the entries' headers, the block hashes with their work, and the log. It leaves out the scan state, with its undo data and checksum. The diskless program $S$ outputs the same scan range as the host. It then recomputes $\mathsf{Scan}$ on $C$ from the birthday, and acts as the host does.

**Theorem 1 (the scan cache is dispensable).** The wallet refines $S$ outside $\mathsf{Col}$. So with $Q$ queries in all, $G^{+}$ and $G^0$ differ by at most $(Q+1)^2/2^{257}$, in the sense of Lemma D.1.

*Proof.* Let $\mathsf{Inv}$ say that each cache entry was computed on some chain $C'$ that a host with these keys was given, and that for each retained block it holds the value of $\mathsf{Scan}$ on $C'$, under the header's keys, from the birthday to that block. The set of chains given only grows, so this stays true. The empty disk has no entry and an empty log, which gives (I0).

For (I2), suppose that a retained hash is that of a block of $C$. Descending through the header commitments shows that, outside $\mathsf{Col}$, the chains $C$ and $C'$ agree up to that block. $\mathsf{Scan}$ is a deterministic fold, so resuming it gives the value that $S$ computes. The scan range, the plan and all later steps are then computed alike.

For (I1), the new entry is such a fold on $C$, including its retained older blocks. Whether it is written, its header and hashes, and the new log entry depend only on $(\alpha,C,rq)$ and the messages. To compute them, $\mathsf{upd}$ repeats the host's checks and hashes of blocks, so it makes no query that the host does not make. Devices have no disk. Finally, $\Pr[\mathsf{Col}]$ is the probability of a collision among $Q$ answers and the constant 0. ∎

### What losing the files still costs

Theorem 2 lets the adversary run the hosts, and Theorem 3 is proved in $G^0$. Together with Theorem 1, they show that lost or stale files cost no funds, and leak only through the plan and the scan range. This holds for a client that reads whole transaction bodies and can get old ones from an archive, with the following qualifications.

- **A restore takes a scan.** The scan range shows the block server the birthday, and each restore. Fetching a memo only after finding a payment, or looking up transparent items, would be further traffic that $S$ does not model.
- **The user must keep a little beside the seed:** the birthday, the number of account indices, and the descriptor of each shared account.
- **A retry can repeat a nullifier,** and so be linked to the attempt that was dropped.
- **Two copies can pay twice,** by settling one debt from disjoint notes.
- **A dropped payment may still be mined.** A restored host cannot read the deadline $D$ of a lost approval. Even if the user never approved a far-off deadline, it must wait up to 1,216 blocks past the restore, about a day, to be sure (Section E).

### The scope of Theorem 1

We would like a wallet to be *stateless*, in the sense that [its files are only a cache](../../goals.md#r39). It is tempting to define this as refining some $S$ that is secure in $G^0$. That definition is too weak, because a counter is keyless advice too.

In our wallet, stored values reach no key, label, diversifier or random value except through the plan. Build reads no advice, and $d$ comes from the request or from a random string. But $\mathsf{Plan}$ has great freedom in how it uses the log. A wallet could add the parity of the log's length to $m$, or never respend a logged note, or refuse to pay when its log is empty. All three theorems would still hold, since Theorem 3 counts $m$, $h$, $X$, repeated nullifiers and refusals as leakage. Likewise, Theorem 2(a) says that a valid spend can be made from the seeds, $Z$ and the chain, and not that a given $\mathsf{Plan}$ will make it.

In another way the definition is too strong. The cell design's host logs its own versions when it sees them in the mempool, and it stores secret request identifiers and sessions. Those writes depend on keys or secrets, while (I1) needs a keyless $\mathsf{upd}$, so Theorem 1 does not cover that host.

**Open problem.** Define statelessness so that it admits such a log of retries, excludes counters, and composes with Theorem 1. For the cell design, Proposition L of [its specification](../systems/cell-specification.md) shows the following, under the conditions that it lists. The design's bounds on integrity carry over to hosts that keep a log. The waits and refusals that this log causes can be waived after an entry's deadline, if the host has read the entry's accounts far enough back and its payment was not mined, at the price of building some plans again. On a host whose accounts are all honest, they end by themselves a fixed time after the last deadline that was logged or approved, apart from refusals over a transaction with no cell. A definition that also excludes counters, and a bound on what the choice of a plan shows, are open.

## E. Funds

Suppose that the user's computer is in an adversary's hands, and only the device is honest. We still want two things: nothing leaves the account without an approval, and the notes that an approval promises do arrive. The first comes from the signatures. The second holds because the device has recomputed each output by the formulas that its owner's scan will use. The one step that a payer's device cannot try for itself is decryption, and that is where the KEM enters the bound.

### The game

The game fixes the list of branch ids at the start. The challenger holds uniform seeds and runs only their devices, which display addresses, run Approve, and export every key except the seeds and $sk$. The adversary plays every host, disk, prover, miner and counterparty. It may supply members of shared accounts, and it obtains any seed that it marks as *leaked* when the seed is made. It outputs valid chains, verified versions, openings and disclosures. So restoring or cloning a disk, rolling it back, dropping a version, reorganizing the chain and reusing an address are all among its own moves.

An account is *honest* if $Z$ is well formed and every member, with at most $t-1$ exceptions, is an unleaked seed that $Z$ lists. A two-of-three account can thus have one malicious member and still be honest. A wallet is *fixed* if its account is single and honest and its $did$ is that of a listed branch, and $n_W$ bounds the number of fixed wallets. The game logs every approval. $Q$ counts the seeds and all queries, including those of the devices, of the trials named below, of verifying disclosures, and of deriving the keys of every fixed wallet.

### Three bad events

Besides a collision, three things could go wrong. The first is that the adversary predicts a value.

- $\mathsf{Pre}$: a seed, or an answer when it is first returned, equals the key field of an earlier $F$-query, the $sg$ field of an earlier $\mathsf{coin}$ query, or the $vb$ field of an earlier single-member $\mathsf{vs}$ query. It also occurs if the adversary makes a query with an unleaked seed as the key.

The other two concern envelopes. An envelope starts from the $\mathsf{coin}$ query that derives its $\theta$, and the address tag in that query says whom it is for. A $\mathsf{coin}$ query with fields $(d,sg)$ *names* the pair $(dt,did)$ if $sg=F(dt;\mathsf{sg},did,d)$ is queried in the game. Outside $\mathsf{Col}$ and $\mathsf{Pre}$, it names at most one pair, and the query for $sg$ came first. The envelope might fail to decrypt, or it might decrypt in two ways.

- $\mathsf{Fail}$: the answer $\theta$ to a $\mathsf{coin}$ query fails under one of the $g$ keys of the pair that it names.
- $\mathsf{Twin}$: two distinct $\mathsf{coin}$ queries name the same pair, and there is one $ct$ for which each, with its own $d$ and $\theta$, has $`\mathsf{Encaps}(ek_{y(d)};\theta)=(\mathsf{Decaps}(dk_{y(d)},ct),ct)`$.

**Lemma E.1 (bad events).**

```math
\Pr[\mathsf{Col}\cup\mathsf{Pre}\cup\mathsf{Twin}\cup\mathsf{Fail}]\le 3(Q+1)^2/2^{256}+Q^2\sigma/2+\varepsilon_{\mathsf{fail}},
```

where $`\varepsilon_{\mathsf{fail}}=g\,n_WQ\delta`$ if $\mathsf{Fail}$ is restricted to fixed wallets, and $`\varepsilon_{\mathsf{fail}}=gQ^2\delta/2`$ without that restriction.

The second form is quadratic because $\delta$ is an average over keys. The proof has to allow for an adversary that searches first for a bad key, and then for a $\theta$ that fails under it. A holder of $dt$ could make the same search over values of $did$, which is why a fixed wallet must have a listed one.

*Proof.* $\mathsf{Col}$ has probability at most $(Q+1)^2/2^{257}$. Each query has at most one of the fields listed in $\mathsf{Pre}$, so its first clause adds $Q^2/2^{257}$. A seed enters only $F$-queries, so until the second clause occurs, the adversary's view is independent of the unleaked seeds. That clause adds at most $Q^2/2^{257}$ too. We bound the other two events outside these, where the name of a $\mathsf{coin}$ query is known when the query is made.

For $\mathsf{Twin}$, fix the tables of all tags except $\mathsf{coin}$. When the later of two points is queried, $ct$ is already fixed by the earlier point and the key that it names. The later point's key is fixed by its name, and its $\theta$ is fresh (Lemma A.1). So its $K$ equals $\mathsf{Decaps}(dk,ct)$ with probability at most $\sigma$, and there are at most $Q^2/2$ pairs.

For $\mathsf{Fail}$, we arrange to draw the keys and the $\theta$ before the game starts. Number the pairs $(dt,did)$ as they first occur in a query under the tag $\mathsf{sg}$ or $\mathsf{kem}$, and sample each pair's $sd$ at that moment. It is fresh, so the probability that any $sd$ equals an earlier $sd$, or the key field of an earlier query, is at most $Q^2/2^{256}$. Otherwise the points that derive the $g$ keys of the $i$-th pair are unqueried, and we answer them with 64-byte values $`\kappa_{i,y}`$ drawn in advance. Likewise, we answer the $l$-th $\mathsf{coin}$ query that names this pair with a $`\theta_{i,l}`$ drawn in advance. This is still lazy sampling. Each triple $(i,y,l)$ fails with probability exactly $\delta$, and the game reaches only those with $i+l\le Q$, of which there are at most $gQ^2/2$.

For fixed wallets, let the challenger make all the queries from the seed down to the KEM keys when a device first uses the account. It does so for the $did$ of every listed branch. Before that moment, no query names the wallet outside $\mathsf{Pre}$. Outside $\mathsf{Pre}$, the $\mathsf{vs}$ query and the $F$-queries among them are new. So we can draw in advance $g$ keys for each wallet and one $\theta_l$ for each $\mathsf{coin}$ query, which makes $`g\,n_WQ`$ triples. ∎

### What the device guarantees

**Lemma E.2 (spend authority).** The following holds outside $\mathsf{Col}$, $\mathsf{Pre}$ and an event of probability $`\varepsilon_{\mathsf{euf}}`$. Suppose that action $a$ of a verified version shows an $nf$ that has an opening under the $(nk,\mathsf{pol})$ of an honest account. Then there is an approval on this $sh$ and on the scope of the range of $a$. In it, $`\mathsf{ref}_a`$ is that account, and the device's opening is the witness's.

*Proof.* By Lemma B.1 the witness has this $\mathsf{pol}$, and so the account's $t$ and $kr$. By Lemma B.2, signatures verify at $t$ distinct leaves. Descending from $kr$ shows that these are leaves of the true key tree, and they belong to members, since fillers have another tag. So one of them holds the $ak$ of an unleaked member.

Outside $\mathsf{Pre}$, that member's $sk$ is uniform and is used only to sign. So either the signature is a forgery, which the reduction reads from the witness, or a device signed that message in Approve, with the same $(sh,sc)$. The device then opened $nf_a$, which $sh$ fixes. By Lemma B.1 its opening is the witness's, and equal $nk$ gives equal $vs$ and $Z$. ∎

The argument applies to every unleaked member among the $t$ leaves. So there are approvals by $t$ members, less the adversary's, and each of them opened every action of the range with the witness's opening.

**Theorem 2 (funds).** Except with probability

```math
\varepsilon_F=\varepsilon_{\mathsf{euf}}+3(Q+1)^2/2^{256}+Q^2\sigma/2+\varepsilon_{\mathsf{fail}},
```

all of the following hold on every valid chain.

- (a) *Credited means spendable.* A leaf credited to a well-formed $Z$ has an opening that can be computed from $Z$, the slot and the leaf fields. Leaves credited at distinct positions have distinct nullifiers. Take any set of the account's credited notes that have positive values and unfiled nullifiers and lie under one allowed anchor, and take an $m$ whose actions have room for these notes and for $t$ signatures. Let $X$ be valid and have no transparent items. If the notes' total is below $2^{51}$ and at least the fee $\phi$ for that $(m,X)$, then $t$ listed seeds, $Z$ and the chain yield a valid version that spends them.
- (b) *One reading.* All acceptances of one slot, whether by trials, devices or disclosures, agree on $(v,pk,k)$, and those that read $\mathsf{mem}$ agree on the memo. At most one account credits the slot. If $\mathsf{Own}$ accepts it, then $\mathsf{In}$ and $\mathsf{Out}$ do not. Acceptances by $\mathsf{In}$, by $\mathsf{Out}$, by (D3) as a pay output and by delivery proofs also agree on $(\mu,d)$.
- (c) *No theft, burn or roadblock.* Every filed $nf$ that opens under an honest account, dummies included, was opened with its true value in an approval of that transaction. A real input never passes as a dummy. Take a version that is verified on a chain $C$, and whose $nf$ are distinct and all open under honest accounts. Take a chain that agrees with $C$ up to the anchor, and a height at which the branch, the anchor and $X$ meet the first condition on blocks. There the version can be invalid only because one of its $nf$ has been filed with such an approval.
- (d) *No stranding.* Let a mined transaction have an action $a$ whose $nf$ opens under an honest account. If the approval of Lemma E.2 took output $a$ as own, then $\mathsf{Own}$ credits it, with at least $v-\mathsf{cap}$ if $a=0$ and with $v$ otherwise. Suppose instead that it took the output as a payment, with the $fp$ of an address derived from an incoming viewing key. Then $\mathsf{In}$ under that key credits $v$. On a slot that has $\mathsf{out}$ and $\mathsf{mem}$ it also reads the memo, and if $fs=0$, the payer's $\mathsf{Out}$ accepts.
- (e) *Exact spent marks.* In a scan under $Z$, a credited note of positive value is marked spent if and only if its $nf$ is filed, and in that case its leaf is spent.
- (f) *Believed records are true.* A believed record $(adr,d,v,\text{memo})$ of an honest account is that of a payment named, with $fs=0$, in an approval by this account.
- (g) *Disclosure.* If a delivery proof $(\text{address},\mu)$ verifies for an address derived from an incoming viewing key, then $\mathsf{In}$ under that key credits the slot.
- (h) *Loss is on the screen.* Let $A$ be an honest account. For each range of a mined transaction that has an action opening under $A$, take any approval given by Lemma E.2. Summed over these approvals, the leaves spent under $A$ are worth $`\sum\mathsf{in}_A`$, and $\mathsf{Own}$ credits $A$ with at least $`\sum\mathsf{kept}_A`$.

Only (d) and (g) need the term $`\varepsilon_{\mathsf{fail}}`$. With its form $`g\,n_WQ\delta`$, these two parts are claimed only for addresses of fixed wallets. With $gQ^2\delta/2$ they hold for all payees.

*Proof.* Work outside the events of Lemmas E.1 and E.2.

(a) The trial holds $(bl,v,\rho,rcm)$. The zero bits give $`v<2^{51}`$, and the trial ensures that $\mathsf{amt}\le v$ in mode 0 and $v=0$ at a mint. $Z$ supplies $(t,kr,nk)$. Together these open the leaf, even if a bad event has occurred. Lemmas B.3 and B.1 give distinct nullifiers.

To spend the notes, fill the other actions of the $m$ cells with dummies, make all outputs own, put all the value in output 0, and set $\mathsf{cap}=\phi$. This balances, since $\mathsf{pub}=0$. Devices that have the branch in their table accept this by recomputation. Dummies at distinct $(N,j)$ have distinct $bl$, and the tags separate these from the $bl$ of credited notes, so all the nullifiers differ. Each filed nullifier therefore rules out at most one value of $N$, and the host retries until its $N_i$ are distinct and usable. Lemma B.4 then applies.

(b) Every acceptance recomputes $cm$, so all agree on $(v,\rho,rcm,pk)$, and equal $rcm$ gives equal $k$. The memo is a function of $(k,ad,cm,\mathsf{mem})$. Trials that credit also recompute $pk$, so they agree on $\mathsf{ow}$, $nk$, $vs$ and $Z$. Finally, $k$ is an answer under the tag $\mathsf{own}$ or the tag $\mathsf{note}$, but not both, and under $\mathsf{note}$ it fixes the input $(\mu,ad,d,pk)$.

(c) Lemma E.2 gives the approval and equal openings, and so equal values. (D2) accepts the value 0 only for the dummy. An input that shows the $nf$ of a dummy has the dummy's opening, by Lemma B.1, and that opening is no leaf's: its mode is 0, so it is no mint, and its $\rho$ is an answer under the tag $\mathsf{dum}$, while the $\rho$ of a proved leaf is a nullifier, by (R3). The second chain gives the same $\mathsf{root}(h)$ and $\phi$, so the version is verified there too. The rule on the pool cannot fail (Lemma B.3), no $nf$ is 0, and a repeated $cm$ is no error. So only a filed nullifier can make the version invalid.

(d) The sighash fixes the branch, and so $did$, and it fixes every field that (D1) read at index $a$. For an own output, the trial repeats the computation of (D3). At $a=0$, Lemma B.2 gives $\phi\le\mathsf{cap}$ for the signed scope, and (D3) gives $\mathsf{cap}\le v$.

For a payment, equal $fp$ gives equal $(pk,\text{body})$, whoever made the address string. So $`c=\mathsf{Enc}(d,sg,ek_{y(d)},\mu,ad)`$ with the payee's true values. These were derived under the $did$ that the body names, which is the branch's because the address is payable. Outside $\mathsf{Fail}$, class $y(d)$ recovers $K$, then $\mu$, $d$, $sg$ and $\theta$, and passes. A second passing class would make a $\mathsf{coin}$ query with another $d'$, and cause $\mathsf{Twin}$. So $\mathsf{Dec}$ returns $(d,\mu)$, and the rest of the trial repeats (D3), with $\mathsf{amt}=0$ since $j=1$. With $fs=0$, $\mathsf{Out}$ repeats (D3) without calling the KEM.

(e) A note is marked only if its $nf$ is filed. Conversely, let $nf$ be filed. By Lemma B.1 the witness was the note's opening, which has positive value. So by (R2) and Lemma B.3, this very leaf lies under an earlier root. The scan held the note by then, and marks it.

(f) The record is believed, so $nf_a$ opens under the account, and Lemma E.2 gives an approval that checked output $a$. By (b), it took the output as a payment, with the same $(v,pk,\mu,d,k)$. Equal $\mu$ gives equal $(ovk,did,ad,adr,fs)$, so $fs=0$. The sighash fixes $\mathsf{mem}$.

(g) The verifier recomputes $c$ and $k$ from the payee's true values, under the block's $did$. Continue as in (d).

(h) The ranges are disjoint by Lemma B.2. Each approval opened every action of its range with the witness's opening. So $`\mathsf{ref}_a=A`$ exactly at the actions that open under $A$, and their values are true (Lemma B.3). Apply (d) to the outputs counted in $`\mathsf{kept}_A`$. ∎

Part (a) asks nothing of the payer's randomness or labels, so repeating them destroys no note. And a trial reads only one slot, so copies, reordering and reorganizations cannot change what it accepts.

### What remains possible

**A host can redirect the remainder.** Part (h) bounds amounts, and not destinations. When the range is the whole transaction, Lemma B.2 shows that $\mathsf{rem}$ is $\mathsf{pub}$ plus the own amounts below the dust threshold. Our device does not show $X$, so a host can change the transparent payees behind an identical screen. With a smaller range, $\mathsf{rem}$ can go to cells that the device never sees. The repair is to show $X$ in full, and to refuse smaller ranges, whenever $\mathsf{rem}$ exceeds the dust. In that case every output of a cell is own or a payment on the screen, by (D3), and $sh$ fixes the $X$ that was shown, so the screen names every destination. Otherwise, by part (h), no more than the dust for each approved range can be redirected out of the approving accounts' notes.

**One debt can be paid twice.** Whoever holds the witnesses and signatures of a dropped transaction can prove it again until the deadline $D$, up to 1,216 blocks past its anchor. If the user has meanwhile paid from other notes, both payments are approved and valid. A restored host cannot read $D$ from $Z$ and the transaction's bytes. Nor does any version that it has seen say whether a later approval was given. So the wait of Section D counts from the restore.

**A large cap can move value.** Whatever part of $\mathsf{cap}$ the fee does not use stays in output 0, without being counted as kept. So a large cap, which the screen shows, can move value between the accounts of one approval. Part (h) still holds for each of them.

**Members can refuse to sign.** Part (a) needs $t$ cooperating seeds. So $n_m-t+1$ malicious members can block spending, and if they are fewer than $t$, the account still counts as honest.

**An address must be compared by its whole fingerprint.** Of the fingerprint, a record holds only the 16 bytes of $au$, so a malicious payee can find two addresses with the same $adr$ in about $2^{64}$ queries. They differ in the 32-byte $fp$ that screens show. Likewise, the verifier of a delivery proof must compare $fp$ with one that the payee has shown. An address with the true $pk$ and another $sg$ would verify, although $\mathsf{In}$ rejects the payment.

**A scan can miss a slot.** The theorem is about trials, and $\mathsf{Scan}$ runs them only from the birthday on, for the account indices that it is given, and on blocks that an archive still serves.

**Mints have no approval,** so (d) and (f) do not cover them. An honestly built mint is found, by (g). A rival miner can copy a mint into a sibling block with a different $\mathsf{out}$ and $\mathsf{mem}$, at the price of paying $\nu$ itself.

Two more facts bear on privacy. A replayed build is the same transaction again. And if an account's members and hosts are all honest, an outsider cannot move its nullifiers into another transaction.

**Proposition E.3 (replays and copies).**

- (i) The following holds outside $\mathsf{Col}$. Builds with equal $(z,\text{all }hk,\text{input of }V)$ have equal effecting fields, or equal mints. On a valid chain, such a transaction is mined at most once, and each such mint is credited at most once.
- (ii) Suppose that all members of an account are unleaked, and that their devices approve only honest builds. Then outside the events of Lemma E.2, every verified version with an $nf$ that opens under this account has the effecting fields of an honest build.

*Proof.* (i) $fp$ fixes the payable address, and the parameter text fixes the rules, so the cells or mints are functions of $r$ and the input of $V$. Equal cells show the same $nf_0$, which can be filed only once. A mint can be mined again, but its $cm$ fixes $\rho$, which is its label, and so the one height and rank at which a trial can accept it. (ii) Lemma E.2 gives an approval on this $sh$, which fixes all effecting fields. ∎

## F. Privacy

To say exactly what the bytes reveal, we show that they can be made without knowing anything else. An adversary $\mathcal{A}$ chooses every request, and sees both the honest wallets' plaintext results and all the bytes that they release. In an ideal game, those bytes come from a simulator that is told only a list of facts, the *leakage*. Theorem 3 bounds how well $\mathcal{A}$ can tell the two games apart. Its proof needs neither unforgeable signatures nor sound proofs.

Take the payment of 8 from Section B, between two honest wallets that have revealed no keys and do not disclose it. The simulator learns little more than the transaction's anchor, that it has one cell, and that its inputs have not been used before. It outputs an encapsulation to a throwaway key, and uniform strings for the cell's other fields. If the transaction is dropped and the wallet tries again with the same notes, the simulator is told that the inputs repeat, and it repeats their nullifiers. The full definition extends this to revealed keys, replayed randomness and outputs made by the adversary.

### F.1 The real game

The game is $G^0$ of Section D, and Theorem 1 carries the result over to $G^{+}$. Honest hosts, devices and payers talk over private channels. $\mathcal{A}$ can query the oracles, call $\mathsf{Prove}$ and $\mathsf{Verify}$, and give these commands.

- *Seed* makes a seed, marked as revealed or hidden.
- *Account* makes an account from existing seeds, with a set $R$ of *revealed* keys, chosen among the six levels and the hedge keys. $R$ is closed under derivation. A revealed seed forces $Z$ and that member's hedge key into $R$, and a hedge key can be revealed only together with $Z$. Revealed keys are sent to $\mathcal{A}$ at once, and all other keys of Section C are *hidden*. The command is refused if an earlier account has the same seeds, path and $t$, and so the same keys.
- *Addr* takes a wallet, a diversifier or a random string from which to draw one, and a mark. It returns $d$ and a number for the address. An address marked *handed* is sent to $\mathcal{A}$. One marked *kept* can be used only by honest payers, and is refused if $iv$ is revealed. The mark is fixed when the address is first issued.
- *Feed* takes a string that claims to be an address, for later use as a payee, and returns whether its $au$ checks.
- *Scan* takes an account, a level, advice and any valid chain $C$, even a stale or reorganized one. It returns the scan range and, by position, the credits, spent marks and records. A credit has its value, its memo and, for $\mathsf{In}$, its $d$. A record has its value, memo and $d$, whether it is believed, and the number of the issued address with that $adr$ (or else the string itself).
- *Send* takes a host, a request, $C$, advice, $z$ and $z'$. It runs $\mathsf{Scan}$, $\mathsf{Plan}$, Build, Approve by $t$ members, and Prove, and decides all refusals before Build. The version goes to $\mathcal{A}$, which may drop it. A Send that crashes before this counts as sent and dropped. *Reprove*, which takes an earlier session, $C$ and $z'$, and *Mint* work alike.

A request gives each payee as the number of a kept address, as a handed address, or as a string fed earlier. Such a string counts as handed if it equals a handed address, and is *foreign* otherwise. A payment may be marked *disclosed*, and then its $(pk,k,\mu)$ is sent to $\mathcal{A}$ too. This mark is fixed when the payment is built, as that of an address is when it is issued. So the game covers neither a payment that is disclosed after its release, nor a kept address that is handed out later. Our simulator could not give a late delivery proof, since the $ct$ of a sealed payment is an encapsulation to a throwaway key.

Advice is any value of the form in Section D, with accounts given by name, whose log entries are earlier calls. We also call a chain *fed* once $\mathcal{A}$ has given it in any command, and likewise each slot on it. After its last command, $\mathcal{A}$ may go on querying the oracles, and then it outputs a bit.

**Randomness.** A device's signing randomness is always fresh. Each random string of a host is either fresh (256 hidden bits), a replay of an earlier hidden string, or chosen by $\mathcal{A}$. A build is *closed* if $z$ or one of its hedge keys is hidden, and *open* otherwise. The same goes for a Prove call, with $z'$. The game refuses an open Prove call on a closed build.

**Names.** The ideal game must recognize a repeat without using any key, so we give objects plaintext names.

- A seed or an account is named by its number, a wallet by (account, $did$), and an issued address by (wallet, $d$). A hedge key is named by its account and its tag, with the member for the tag $\mathsf{hedge}$.
- A random string is named by its number if it is hidden, and by itself if it is chosen.
- A note is named by its account, $cm$ and leaf fields.
- A build is named by its random string, its hedge keys and the input of $V$. In that input, accounts, notes and kept addresses are replaced by their names, and other addresses by their strings.
- A Prove call is named by its random string, its hedge keys, the number of its approval, and $(h,\mathsf{root}(h),\phi)$. Every Send makes a new approval.

**Exposure.** Next we say which parts of a transaction $\mathcal{A}$ is entitled to read. In an open build, every object is *open*. In a closed build, let $A$ be the account of the action.

- The record of a payment is open if $ovk_A$ is revealed and the keep bit is set.
- A payment is open if its record is open, if it is disclosed, if its address is foreign, or if its address is handed and the payee's $dt$ is revealed.
- A payment is *half open* if its address is kept and the payee's $dt$ is revealed. Then $\mathcal{A}$ can decrypt the envelope, but lacks the $pk$ that goes into the note key.
- An own output is open if $chg_A$ is revealed.
- An input is open if the proving key of $A$ is revealed, together with $iv_A$ for a note credited by $\mathsf{In}$, or with $chg_A$ for a dummy or a note credited by $\mathsf{Own}$.

Every other object is *sealed*. A request is refused if, under some placement, it would make an open payment to a kept address. A build's marks and exposures are fixed when its name first occurs.

### F.2 The ideal game and its leakage

In the ideal game, a functionality $\mathcal{F}$ does the wallets' bookkeeping in plaintext, and a simulator $\mathcal{S}$ makes the bytes. $\mathcal{F}$ holds plaintext tables and the strings that it has received from $\mathcal{S}$, which include those in the advice. It has no keys and makes no queries. So $\mathcal{S}$ reports to it the validity, block hashes and roots of each fed chain, and the check of each fed string.

$\mathcal{F}$ runs $\mathsf{Plan}$ and the tests of Prove on plaintext, naming leaves by $cm$ and leaf fields. It draws three things uniformly, once for each name: the placement of a closed build, a drawn $d$ if $`dk^{*}`$ or the random string is hidden, and the class $y(d)$ if $dt$ is hidden. In the other cases $\mathcal{S}$ computes them.

$\mathcal{F}$ passes a name on as a *serial*, its number in order of first appearance. So a serial says only whether an object is new, or which earlier one it repeats. $\mathcal{S}$ receives exactly this leakage.

| For each | $\mathcal{S}$ learns |
|-|-|
| Seed | Its serial if it is revealed, and otherwise nothing |
| Account | Nothing if $R$ is empty. Otherwise its serial, $R$, $\mathsf{net}$ and $\mathsf{ver}$. With the proving key or $Z$, also $t$ and a serial of (seed, path) for each member. With $Z$, also the path, and which members are which revealed seeds |
| Fed string | The string |
| Kept address | Nothing |
| Handed address | $\mathsf{net}$, $\mathsf{ver}$, $did$, $d$, and the serials of (wallet, $d$) and of (wallet, class). Also the account if $dt$ is revealed, and the random string if it was chosen and $iv$ is revealed |
| Scan, Send, Reprove, Mint | The chain $C$, the scan range, and success or refusal |
| Build | The serial of its name, and the branch, $m$ and $X$ (for mints, the height, the parent and $\nu$ by rank). If it is open, the whole plan, the accounts and the randomness |
| Sealed input, by position | The serial of the note's name, or a new serial for a dummy |
| Open input, by position | The account, and the leaf or the word "dummy" |
| Sealed output, by position | The word "sealed", whether it is a payment or an own output |
| Half-open payment, by position | The payee's wallet and $d$ |
| Open payment, by position | The address, $v$, the memo and whether it is disclosed. Also the payer's account if the record is open |
| Open own output, by position | The account, $v$ and the memo |
| Prove call | The serial of its build, $h$, and the serial of its name. If it is open, its random string, the approval's serial and the approving members |

**The simulator.** $\mathcal{S}$ computes whatever is open and draws the rest at random. It samples the oracles lazily, and runs the proof functionality, where it registers honest statements without checking them.

- *Keys.* A revealed key whose parent is hidden is uniform, drawn once for each serial. So are the $sk$ behind a revealed $ak$, and $\mathsf{ow}$ if $nk$ is hidden. The keys below these are derived by queries.
- *Handed addresses.* If $iv$ is hidden, $pk$ is uniform. If $dt$ is hidden, $sg$ is uniform, and each serial of a class gets one fresh KEM key.
- *Builds and Prove calls.* A repeated serial repeats the bytes. An open build or Prove call runs as in Section C. In a closed build $N$ is uniform, and in a closed Prove call $s$ and the links are uniform.
- *Inputs of a closed build.* An open $nf$ is computed. A sealed one is uniform, drawn once for each serial.
- *Outputs of a closed build.* A sealed output has uniform $cm$, $hdr$, $\mathsf{out}$ and $\mathsf{mem}$, and $c=\mathsf{Fill}$ on fresh randomness. A half-open payment has $c=\mathsf{Enc}$ on a uniform $\mu$, and the rest uniform. An open payment is computed, with $\mu$ and $\mathsf{out}$ uniform if its record is sealed. An open own output is computed, with a fresh $\mathsf{Fill}$ and a uniform $\mathsf{out}$.

**Verdicts.** $\mathcal{A}$ can put a slot of its own making on a chain and have an honest wallet scan it. $\mathcal{F}$ has no key with which to run a trial, so it needs a rule that gives the outcome, or *verdict*. Roughly, a trial under hidden keys accepts only an honest output that was built by or for that account, or an envelope that $\mathcal{A}$ made in the honest way. $\mathcal{S}$ can find the latter among $\mathcal{A}$'s queries.

For a slot and an account (or wallet), let $\tau$ be the first time at which the account exists and the slot has been fed. An object is *listed* if a build has made it by time $\tau$. $\mathcal{S}$ processes every fed slot, regardless of who scans, and reports to $\mathcal{F}$. $\mathcal{F}$ fixes each verdict at time $\tau$ by these rules, and adds the test $\mathsf{amt}\le v$.

- (V1) If the keys of a trial are revealed, $\mathcal{S}$ runs it. They are $iv$ for $\mathsf{In}$, $chg$ for $\mathsf{Own}$, $ovk$ for $\mathsf{Out}$, and the proving key with $chg$ for $\mathsf{Dum}$. $\mathcal{S}$ also reports the $nf$ of every leaf that would be an open input.
- (V2) For $\mathsf{In}$ with $dt$ revealed and $iv$ hidden, $\mathcal{S}$ runs $\mathsf{Dec}$. If $\mathsf{Dec}$ rejects, so does the trial. If $d'$ belongs to a handed address of the wallet, $\mathcal{S}$ finishes the trial with that address's $pk$. Otherwise the trial accepts if and only if $(ad,\mu',d',hdr,cm)$ is a listed half-open payment to this wallet.
- (V3) For $\mathsf{In}$ with $dt$ hidden, suppose first that $(ad,c)$ is a listed sealed payment to this wallet. Then the trial accepts if and only if $(hdr,cm)$ is the listed pair. Otherwise $\mathcal{S}$ searches the $\mathsf{coin}$ queries $(\mu,ad,d,sg)$ made so far by $\mathcal{A}$ or for open payments. Wherever $(d,sg)$ belongs to a handed address of this $did$ and $\mathsf{Enc}$ gives $c$, it computes $k$, runs $\mathsf{Open}$, and reports the result under the address's serial. $\mathcal{F}$ takes the first result that belongs to the wallet, and rejects if there is none.
- (V4) $\mathsf{Own}$ with $chg$ hidden accepts if and only if $(ad,hdr,cm)$ is a listed own output of the account.
- (V5) $\mathsf{Out}$ with $ovk$ hidden accepts if and only if $(did,ad,cm,hdr,\mathsf{out},x)$, without $hdr$ at a mint, is a listed payment that the account made with a record.
- (V6) A note key $k$ is *open* if it belongs to an open output, or if $\mathcal{S}$ computes it in (V1) to (V3). $\mathcal{S}$ reports how the memo reads under every open $k$ whose $(ad,cm)$ matches. Any other accepted $k$ is that of a listed output, and under it a memo reads if and only if $\mathsf{mem}$ is the listed one.
- (V7) Where (V1) does not apply, $\mathsf{Dum}$ passes if and only if the account's dummy at $(N,j)$ is listed with this $nf$. A test of a string against a held note whose $nf$ is sealed passes if and only if that $nf$ equals the string and was *emitted*, that is, output by a build before the test.

### F.3 The theorem, and what it shows

The bound uses these counts.

| Count | What it bounds |
|-|-|
| $n$ | Each of: seeds, (member, account) pairs, wallets, Addr calls, actions and mints built, cells proved, and random strings |
| $n_A$ | Cells and mints built under account $A$ |
| $n_K$ | Hidden KEM keys, $g$ for each wallet with hidden $dt$ |
| $n_1$ | Sealed payments to one key |
| $\ell$ | Seeds, random strings, sealed payments, the constant 0, and *sealed queries*, the honest queries that hold a hidden key (Section F.4), counted once for each name and without the tags $\mathsf{ord}$, $\mathsf{key}$ and $\mathsf{coin}$. Counting the rows of the table there gives $\ell\le 128n$, for every $g$ |
| $q$, $q_1$ | All other queries, including those of validity checks and of $\mathcal{S}$'s verdicts, with the chosen random strings: in total, and up to the last command |
| $q_D$ | Triples (account, fed slot, trial) under hidden keys, scanned or not, since $\mathcal{A}$ picks its scans after $\tau$ |
| $q_S$ | Tests of a string against a held note |
| $q_m$ | Altered memos on listed outputs |

**Theorem 3 (privacy).** The output distributions of $\mathcal{A}$ in the real game and the ideal game differ by at most

```math
\begin{aligned}\varepsilon_P={}&2n_Kn_1\,\mathsf{spr}+\frac{4nq}{2^{256}}+\frac{(q_1+\ell)^2}{2^{257}}+\frac{(q_1+n)^2\sigma}{2}+(q_1+n)n_K\delta\\&+\sum_A\frac{n_A^2}{2^{193}}+q_D(9g\bar{\sigma}+2^{-232})+\frac{q_S}{2^{256}}+\frac{q_m}{2^{128}}+\varepsilon_{\mathsf{sig}}+2^{-1500}.\end{aligned}
```

The reduction to $\mathsf{spr}$ runs the whole game once: $\mathcal{A}$, the honest builds and $\mathcal{S}$'s verdicts, where (V3) re-encrypts each $\mathsf{coin}$ query that holds the tag of a handed address. It also keeps a table of all answers, to sample the oracles and to test $\mathsf{Flag}$ (Section F.4). So its time and memory grow with $q$. In $G^{+}$, add the term of Theorem 1, with $q_1$ for $Q$. The proof of that theorem has to exclude only collisions among hashes of the chains' public data, which are counted in $q$, and a collision after the last command changes no step.

The first line pays for distinguishing encapsulations, guessing a hidden key, a collision, $\mathsf{Twin}$ and $\mathsf{Fail}$. The second is mostly luck: a nonce repeats, or a forged slot, nullifier or memo happens to pass.

It follows that two behaviors with the same leakage look alike.

**Corollary F.1 (indistinguishability).** Split $\mathcal{A}$ into users $U_b$, who give commands, see results and make no queries, and an observer, who sees the bytes and the revealed keys, queries the oracles, and supplies chains, randomness and strings. Suppose that the machines $(U_0,\mathcal{F})$ and $(U_1,\mathcal{F})$ give the same distribution of leakage and of messages to the observer, against every sequence of messages from the observer and from $\mathcal{S}$. Then the observer tells $U_0$ from $U_1$ in the real game with advantage at most $2\varepsilon_P$, for counts that bound both sides.

If no key is revealed and each transaction has one account, the leakage consists of:

- the fed chains and strings, the scan ranges, and success or refusal;
- each build's branch, $m$ and $X$, each Prove call's $h$, and the height, parent and amounts of mints;
- each handed address's network, account version, KEM and $d$;
- which builds, proofs, nullifiers, addresses and classes are equal;
- payments that are foreign or disclosed.

The places of the real inputs and of the payees are then uniform injections into $[0,2m)$ and into the cells, whatever the request.

*Proof.* Apply Theorem 3 on each side. In the ideal game, the observer and $\mathcal{S}$ interact with $(U_b,\mathcal{F})$ only through these messages. The list is the table of Section F.2 with $R$ empty, and one account has one run. ∎

The hypothesis ranges over all messages from the observer and from $\mathcal{S}$, including a chain on which the observer has copied an honest nullifier into its own transaction, to see who then refuses to pay. For accounts with no revealed seed, Proposition E.3(ii) says that the observer makes such a chain valid in the real game with probability at most $`\varepsilon_{\mathsf{euf}}+3(Q+1)^2/2^{256}`$. The observer can test this event, so by Theorem 3 its probability in the ideal game is at most $\varepsilon_P$ more. The hypothesis may therefore skip sequences that report such a chain as valid. The two ideal games then agree until one is reported, and the bound becomes $`3\varepsilon_P+\varepsilon_{\mathsf{euf}}+3(Q+1)^2/2^{256}`$.

**What each key reveals.** The exposures give the following, by level.

| Revealed | What its holder sees |
|-|-|
| Detection key | Each arrival and its $d$, which addresses are the account's, and the contents of payments to handed addresses |
| Incoming viewing key | All receipts, but no spends or change |
| Outgoing viewing key | The payments made with a record |
| Change key | Own outputs, and so that the account built those actions |
| Proving key | Nothing on the chain by itself. With the incoming viewing key, the spends of receipts. With the change key, dummies and the spends of change |
| $Z$, or a seed | Everything except payments that have no record and are not open for another reason. In a transaction of this account alone, their sum follows from the balance |

A server that holds every wallet's detection key also sees which cells have no payee.

**What bad randomness reveals.** While a hedge key is hidden, a replayed or chosen $z$ leaks only whether two whole builds are equal. The host's randomness still matters in two places. It must be hidden, to protect a payment without a record from someone who holds $Z$ and the hedge key. And it must be fresh when it draws a diversifier, since a replayed string repeats $d$ even under a new $did$, which links the two addresses.

**What positions reveal.** Output 0 never goes to a payee, so a payee in a one-cell transaction knows that it is the only one. In a transaction with several accounts, the positions of repeated or open objects show the runs. A revealed change key then shows which cells of its run have a payee, and a revealed $ovk$ opens whichever recorded payments the placement puts in its run. This is why the leakage lists inputs and outputs by position.

### F.4 Proof of Theorem 3

Apart from the KEM ciphertext, the fields of a sealed object are hashes of hidden keys, or are masked by such hashes. We would like to replace each such hash by an independent uniform value, and two things stand in the way. Hosts may replay their randomness, so we must know in plaintext when two honest queries are the same. And a scan is a decryption oracle, while we assume only passive security of the KEM.

Names solve the first problem, and verdicts solve the second. Since $\mathsf{Dec}$ re-encrypts, an envelope can hardly pass unless someone has made its $\mathsf{coin}$ query, and that query shows its contents. This is the argument of [Fujisaki and Okamoto](https://doi.org/10.1007/3-540-48405-1_34), which [Grubbs, Maram and Paterson](https://eprint.iacr.org/2021/708) and [Xagawa](https://eprint.iacr.org/2021/1323) study as a route from passive to active anonymity. Grubbs et al. credit Hayashi and Tanaka (ACISP 2006) with the classical form of that result, for the original transform. [Hofheinz, Hövelmanns and Kiltz](https://eprint.iacr.org/2017/604) charge each query for a decryption failure, as $\mathsf{Fail}$ does. They take the rate at the worst message, while an average serves here because $\theta$ is an oracle's answer.

#### Sealed queries

The definitions here are for the three games below, in which the verdicts have replaced the trials, so that a scan makes no query under a hidden key. A query by an honest host or device is *sealed* in the cases below. Every other query is *open*, including all those of $\mathcal{A}$, of validity checks and of $\mathcal{S}$'s verdicts. The name of a sealed query consists of its tag, its answer index and the last column. For a mint, $a$ stands for its rank.

| Sealed when | Tags (and the hidden key in the input) | Name |
|-|-|-|
| The seed is hidden | $\mathsf{sk}$, $\mathsf{view}$, $\mathsf{hedge}$ (the seed) | Seed, and the path for $\mathsf{sk}$ or else the account |
| $Z$ is hidden | $\mathsf{acc}$, $\mathsf{vs}$ (some $vb$); $\mathsf{nk}$, $\mathsf{iv}$, $\mathsf{chg}$, $\mathsf{ovk}$, $\mathsf{fill}$, $\mathsf{hedge}'$ ($vs$) | Account, index |
| $nk$ is hidden | $\mathsf{ow}$ ($nk$) | Account |
| $iv$ is hidden | $\mathsf{dk}$, $\mathsf{dt}$ ($iv$) | Account |
| $iv$ is hidden | For an address, $\mathsf{bk}$ ($`dk^{*}`$); $\mathsf{bl}$ ($bk$); $\mathsf{pk}$ ($bl$) | Wallet, $d$ |
| $iv$ or $z$ is hidden | $\mathsf{rnd}$ ($`dk^{*}`$ or $z$) | Account, random string |
| $dt$ is hidden | $\mathsf{kem}$, $\mathsf{sg}$ ($dt$); $\mathsf{key}$, $\mathsf{cls}$ ($sd$) | Wallet, and $d$ or $y$ where the input has one |
| The address is kept | $\mathsf{au}$ ($pk$) | Wallet, $d$ |
| Some $Z$ is hidden | $\mathsf{view}'$, $\mathsf{view}''$ (some $vb$) | Build, less its random string and hedge keys |
| The build is closed | $\mathsf{r}$ ($z$ or $hk$); $\mathsf{N}$, $\mathsf{ord}$, $\mathsf{pack}$, $\mathsf{fs}$ ($r$) | Build, index |
| The Prove call is closed | $\mathsf{e}$ ($z'$ or $hk$); $\mathsf{s}$, $\mathsf{salt}$ ($e$); $\mathsf{lk}$ (the salt) | Prove call, index |
| The record is sealed | $\mathsf{mu}$, $\mathsf{out}$ ($ovk$ or $fs$) | Build, $a$ |
| The payment is sealed | $\mathsf{coin}$, $\mathsf{mask}$, $\mathsf{note}$ ($\mu$); $\mathsf{wrap}$ ($K$) | Build, $a$ |
| The payment is half open | $\mathsf{note}$ ($pk$) | Build, $a$ |
| $chg$ is hidden | $\mathsf{own}$, $\mathsf{dum}$ ($chg$); for a dummy, $\mathsf{pk}$ ($bl$) and $\mathsf{cm}$ ($rcm$) | Build, $a$, and for the last two the word "dummy" |
| The output is not open | $\mathsf{rcm}$, $\mathsf{pad}$, $\mathsf{mem}$, $\mathsf{bl}$ ($k$); $\mathsf{tag}$, $\mathsf{str}$ ($km$); $\mathsf{cm}$ ($rcm$); $\mathsf{pk}$ (an own output's $bl$) | Build, $a$ |
| The input is sealed | $\mathsf{nf}$ ($nk$ or $bl$) | Note, or (build, $a$) for a dummy |

In the last row, $bl$ is hidden whenever $nk$ is revealed, because the key that makes $bl$, either $iv$ or $chg$, is then hidden.

From here on, the *hidden keys* are those values in parentheses that are hidden seeds, hidden random strings, unsent answers to sealed queries, or the $K$ of a sealed payment. Here $\mu$ counts only for sealed payments, and $pk$ only for kept addresses. We also count the $sg$ of a kept address with hidden $dt$.

Let $\mathsf{Flag}$ be the union of four events.

- $\mathsf{Bad}$: an open query, at any time, guesses a secret. Under the tags $\mathsf{acc}$, $\mathsf{vs}$, $\mathsf{view}'$, $\mathsf{view}''$, $\mathsf{r}$, $\mathsf{e}$ and $\mathsf{rnd}$, this means that it equals a sealed point. Under any other tag, it means that a key field holds a hidden key of the matching kind, whether that key is derived before the query or after it. The key field of a tag is the field in parentheses in the table. Five tags have two: $\mu$ and $sg$ for $\mathsf{coin}$, $\mu$ and $pk$ for $\mathsf{note}$, $ovk$ and $fs$ for $\mathsf{mu}$ and $\mathsf{out}$, and $nk$ and $bl$ for $\mathsf{nf}$. A $\mathsf{coin}$ query also counts if it holds the $sg$ of an address that is handed later, with $dt$ hidden.
- $\mathsf{Col}'$: two of the following are equal: the answers up to the last command, the hidden random strings, the seeds, the $K$ of sealed payments, and 0. We take one answer for each open point and each sealed name, and leave out the tags $\mathsf{ord}$, $\mathsf{key}$ and $\mathsf{coin}$. It also occurs if a chosen random string equals a hidden one.
- $\mathsf{Rep}$: two cells or mints of closed builds under one account, with distinct (build, index), share their nonce $N$.
- $\mathsf{Sig}$: the event that defines $`\varepsilon_{\mathsf{sig}}`$.

**Lemma F.2 (names and points).** In Game 1 below, until $\mathsf{Flag}$ occurs, two sealed queries have the same point if and only if they have the same name.

*Proof.* Induct along the queries, and suppose first that the names are equal. Keys and addresses are functions of their names. Two credits with one note name have openings whose $cm$ and $pk$ points were computed at a build, at issue or in a verdict. Outside $\mathsf{Col}'$ they agree as in Lemma B.1, and their $nf$ has one point. Hence a build's name fixes the inputs of $V$ and $r$, and so all its cells. The device's checks repeat the host's queries, and an approval's number fixes the session.

Now let the names differ. If the hidden keys or the explicit indices differ, so do the points, and outside $\mathsf{Col}'$ keys with distinct names have distinct values. That leaves the queries that share a key.

- Distinct accounts differ in their path, in $t$ or, outside $\mathsf{Sig}$, in their list of $ak$.
- Under one $chg$ or $ovk$, both builds are closed, since an open build has no sealed query under these tags: its objects are open, and its hedge keys are revealed, and with them each $Z$. So outside $\mathsf{Rep}$, distinct (build, $a$) differ in $N$ or in $j$, and so in $ad$.
- Under one kept $pk$, the records are sealed, since open payments to a kept address are refused. So the $\mu$ are answers to sealed queries with distinct names, and differ.
- The dummy and the output of one action differ in $bl$ and in $rcm$, which are answers under different tags.
- The nullifier points of distinct notes differ in $\lambda$ or $nk$, and a dummy's differs from all others in $bl$.
- Inputs of $V$ differ because accounts, nullifiers and fingerprints do. Distinct payable strings have distinct $(pk,\text{body})$, and a string that holds a kept $pk$ causes $\mathsf{Bad}$ at the tag $\mathsf{au}$.
- Distinct approvals have distinct signatures, outside $\mathsf{Sig}$. ∎

#### Three games

**Game 1** replaces the trials and the tests of nullifiers by (V1) to (V7), with $\mathcal{S}$'s procedure run on the true oracles. It also registers honest statements without checking them. The real trial is a function of the oracles, the keys and the slot, whenever it is run. Let $\mathsf{Mis}$ be the event that some verdict, or the opening behind it, differs from the real trial's.

Outside $\mathsf{Mis}$, Game 1 is the real game. Credited notes have openings, by the first step in the proof of Theorem 2(a), so honest witnesses are valid by Lemma B.4. The two games also translate an $adr$ to the same number outside $\mathsf{Bad}$, which an open $\mathsf{note}$ query with a kept $pk$ would cause.

**Game 2** answers each sealed query with a private uniform value, one for each name. It still computes the point, but does not query it. Couple the games by letting Game 1 use the same value when it first queries that point. By Lemma F.2, they are identical until $\mathsf{Flag}$. So the real game and Game 2 differ by at most $\Pr_2[\mathsf{Flag}]+\Pr_1[\mathsf{Mis}\setminus\mathsf{Flag}]$.

**Game 3** gives each sealed payment an encapsulation $ct'$ to a fresh key and a uniform $K'$, as in the definition of $\mathsf{spr}$. In Game 2, the KEM keys of wallets with hidden $dt$ come from private uniform randomness, and their $dk_y$ are never used. The $\theta$ of a sealed payment is uniform, and enters only $\mathsf{Encaps}$. So draw the $n_K$ keys first, and switch the pairs (key, $l$-th sealed payment to it) one at a time. A reduction plants its challenge $(ek,ct,K)$ at one pair and makes everything else itself. It can also evaluate $\mathsf{Flag}$, because $\mathsf{Col}'$ leaves out $\theta$ and the keys' randomness. So the output distribution and $\Pr[\mathsf{Flag}]$ each move by at most $n_Kn_1\mathsf{spr}$.

**Game 3 is the ideal game.** Every private pad is used for one name, on a plaintext that the name fixes. So we can instead draw $w$, $x$, $hdr$, $\mathsf{out}$ and the memo's body uniformly, and define the pads from them. The other sealed values that are released, such as $N$, $nf$, $cm$, the links and a handed $pk$ or $sg$, are private answers, one for each name, and the private stream under $\mathsf{ord}$ gives a uniform placement. Each field then has the distribution that $\mathcal{S}$ gives it. In particular, a sealed payment and a sealed own output at $j=1$ both have $c=\mathsf{Fill}$ on fresh randomness, with the other fields uniform. The class $y(d)$ is uniform because $g$ divides $2^{256}$.

By the definition of the exposures, open queries whose results are sent or tested use only the leakage, revealed values, $\mathcal{A}$'s strings and the values just drawn. The other open queries compute the $\mathsf{pol}$ of unrevealed trees, $V$, the messages to sign, and the leaves and dummy openings behind a sealed $nf$. They feed only into sealed points, and can be dropped. So can the signatures, except in an open Prove call. There the build is open and every $ak$ is revealed, so $\mathcal{S}$ signs with the $sk$ that it drew, once for each approval.

**$`\mathsf{Flag}`$ is rare in Game 3.** After the redrawing, hidden keys occur only in sealed points and in the pads that we defined. So they are uniform, and independent of $\mathcal{A}$'s view and of all open queries. An open query has one tag, and so at most $4n$ targets. (The most are at $\mathsf{nf}$: $n$ values of $nk$, and the $bl$ of addresses, own notes and dummies.) It hits each with probability $2^{-256}$, and an $sg$ that is handed later is fresh when it is issued. So $\Pr[\mathsf{Bad}]\le 4nq/2^{256}$.

Each value in $\mathsf{Col}'$ is uniform given the earlier ones, each $N$ is uniform on 192 bits, and the $sk$ are independent. This gives the two birthday terms and $`\varepsilon_{\mathsf{sig}}`$.

#### The verdicts are right

It remains to bound $\mathsf{Mis}$. A trial that meets an unqueried point gets a uniform value, hashes it a few more times and compares the result with the slot. We want this to fail however many queries $\mathcal{A}$ has spent on the later hashes, so we first show that few values could pass at all.

**Good oracles.** Apply Lemma A.2 in layers, working back from the comparison and each time fixing the tables of the layers already done. Each layer loses a factor of 8. The longest list of parameters, $(\mu,ad,\rho,cm,\mathsf{ow},d,hdr)$, has fewer than 1,500 bits, so a union over $2^{1600}$ cases covers them all. Except with probability $2^{-1500}$, these bounds hold for all parameters.

| The share of | For which | Is at most |
|-|-|-|
| $rcm$ | $`H_{\mathsf{cm}}(v,\rho,rcm,pk)=cm`$ | $2^{-245}$ |
| A dummy's $bl$, given $(nk,\mathsf{ow},\rho,rcm)$ | The dummy has a given $nf$ | $2^{-245}$ |
| $k$, given $pk$ or $\mathsf{ow}$ | $k$ opens a given $(\rho,hdr,cm)$ | $2^{-242}$ |
| $\mu$ given $(ad,x,pk)$, or $pk$ given $(\mu,ad,d)$ | The derived $k$ opens it | $2^{-239}$ |
| An address's $bl$ | The same | $2^{-236}$ |
| $bk$ | The same | $2^{-233}$ |
| $sg$ | $\theta=G(\mathsf{coin};\mu,ad,d,sg)$ gives $`K=K^{*}`$ under the key made from $(sd,y)$ | $8\bar{\sigma}$ |

For the third row, for example, fix the tables of $\mathsf{pad}$, $\mathsf{bl}$, $\mathsf{pk}$ and $\mathsf{cm}$. Distinct $k$ then have independent $rcm$, and the first row bounds each one's probability of success.

**Two KEM events.** Outside $\mathsf{Flag}$, a $\mathsf{coin}$ query names at most one issued address with hidden $dt$, which is known when the query is made. Define $\mathsf{Fail}$ and $\mathsf{Twin}$ as in Section E, for these wallets and the at most $q_1+n$ $\mathsf{coin}$ queries of Game 1. Their probabilities outside $\mathsf{Flag}$ can be computed in Game 2, with the keys and the $\theta$ drawn first. As in Lemma E.1, they are at most $(q_1+n)n_K\delta$ and $(q_1+n)^2\sigma/2$.

**One trial.** Now fix a trial, run Game 1 up to time $\tau$, and then run that real trial alone. "Unqueried" refers to Game 1 up to $\tau$, so Lemma A.1 applies to unqueried points. Outside $\mathsf{Bad}$, a point with a hidden key in a key field has been queried only if it is a sealed point. The labels of fed slots have been queried, so $ad$ fixes $(nf,N,j)$ and $\rho$.

One argument recurs, which we call the *tampering step*. Let $k$ be the hidden key of a listed output $(v,hdr,cm)$ at this label. The listed pair opens under $k$. Suppose that another pair $(hdr',cm')$ unmasks to $v'$. If $v'=v$, as it always is at a mint, the recomputed commitment is $cm$. So acceptance needs $cm'=cm$ and, by the zero bits, $hdr'=hdr$. If $v'\ne v$, the $\mathsf{rcm}$ point is unqueried, and the pair opens with probability at most $2^{-245}$.

(V1) is exact. In the other cases, a figure in parentheses bounds the probability that the real trial accepts from an unqueried point.

(V2) If $d'$ is handed, the verdict is exact. If $d'$ was never issued, the $\mathsf{bk}$ point is unqueried ($2^{-233}$). If it is kept, the $\mathsf{note}$ point is either unqueried ($2^{-242}$) or that of a listed half-open payment, where the tampering step applies.

(V3) Consider class $y$, whose $K'$, $\mu'$ and $d'$ are computed without the tags $\mathsf{sg}$ and $\mathsf{coin}$. If $d'$ was never issued, the $\mathsf{sg}$ point is unqueried, and the class passes with probability at most $8\bar{\sigma}$. If $d'$ was issued and the $\mathsf{coin}$ point is unqueried, it passes with probability at most $\sigma$. So except with probability $9g\bar{\sigma}$, every passing class has a queried $\mathsf{coin}$ point at which $\mathsf{Enc}$ gives $c$. That point either belongs to a listed sealed payment or is an open query. In the second case its address is handed, so $\mathcal{S}$'s search finds it.

Conversely, each such point makes its class pass, outside $\mathsf{Fail}$, and outside $\mathsf{Twin}$ the wallet has at most one. So $\mathsf{Dec}$ returns that one, or rejects if there is none. The rest of the trial is either exact or covered by the tampering step.

(V4) The $\mathsf{own}$ point is either unqueried ($2^{-242}$) or listed, where the tampering step applies.

(V5) Listed tuples pass, since $\mathsf{Out}$ repeats the build. Outside $\mathsf{Rep}$, at most one payment of the account is listed at $ad$, and if it has no record then its $fs\ne 0$. So the $\mathsf{mu}$ point is either unqueried ($2^{-239}$) or that of the listed payment with a record, and then $did$ and $adr$ agree. If $cm'\ne cm$, the point of the record's pad is unqueried, and it unmasks this $adr$ with probability at most $2^{-256}$. So $cm'=cm$ and $\mathsf{out}'=\mathsf{out}$.

If $x$ or $hdr$ differs from the listed one, then the $\mathsf{note}$ point differs or $v'\ne v$. Follow the trial through the tags $\mathsf{note}$, $\mathsf{rcm}$ and $\mathsf{cm}$ to its first unqueried point ($2^{-242}$, $2^{-245}$ or $2^{-256}$). If all three were queried, then outside $\mathsf{Col}'$ acceptance gives equal inputs to $\mathsf{cm}$, and so equal $v$, $k$ and $\mathsf{note}$ points, a contradiction.

(V6) Under an open $k$ the report is exact. Under a hidden one, if an altered $\mathsf{mem}$ unmasks to the listed memo, acceptance forces the listed tag and body. Otherwise the $\mathsf{tag}$ point is unqueried ($2^{-128}$).

(V7) For a listed dummy or an emitted $nf$, the verdict is exact. For an unlisted $(N,j)$ with $chg$ hidden, the $\mathsf{dum}$ points are unqueried ($2^{-245}$). With $chg$ revealed and $nk$ hidden, the $\mathsf{nf}$ point is either unqueried ($2^{-256}$) or, if the trial passes, the one sealed point whose answer is the slot's $nf$. The dummy's $bl$ then equals that point's $bl$. This is $\mathsf{Col}'$ if the dummy's $bl$ had been queried, and has probability $2^{-256}$ if not. For a held note whose $nf$ has not been emitted, take the time of the first such test. In Game 1 only a build that spends the note queries its point, and as in Lemma F.2 the point belongs to no other name. So it is unqueried ($2^{-256}$).

So each trial adds at most $9g\bar{\sigma}+2^{-232}$, each test of a nullifier $2^{-256}$, and each altered memo $2^{-128}$. Summing all the terms gives $\varepsilon_P$. ∎

## G. The wallet on ML-KEM

The theorems hold for any KEM as in Section A. We now take FIPS 203's internal key generation and encapsulation, and its decapsulation, with $g=8$. Figures are for ML-KEM-1024 unless we name another set, and two scripts compute [the tables](../../code/wallets/scan-stateless-wallet/costs.py) and [the limits of the KEM and failure terms](../../code/wallets/scan-stateless-wallet/limits.py).

### What the proofs need from it

ML-KEM computes $(K,\varrho)=G'(\theta\Vert H'(ek))$, and $ct$ is a compressed Module-LWE encryption of $\theta$ with randomness $\varrho$. The public vector is not compressed. Let $`\varepsilon_{\mathsf{lwe}}`$ be the advantage against decision Module-LWE with rank 4, five rows and binomial parameter 2. Let $`\varepsilon_{\mathsf{prg}}`$ bound the effect of replacing the standard's expansions of secret seeds by ideal samples, once. We take the expansion of the public matrix as ideal, as [Bos et al.](https://eprint.iacr.org/2017/634) do for Kyber.

**Lemma G.1 (ML-KEM).** Let $G'$ be a random oracle that is queried $q$ times. Then $\sigma\le 2^{-248}$ for all but a $2^{-1171}$ share of oracles, and

```math
\mathsf{spr}\le 12(\varepsilon_{\mathsf{lwe}}+\varepsilon_{\mathsf{prg}})+2q/2^{256}.
```

*Proof.* Fix $`(H'(ek),K^{*})`$. The probability that 256 or more values of $\theta$ give $`K^{*}`$ is at most $`1/256!<2^{-1683}`$, and there are $2^{512}$ such pairs.

Let $U$ be the compression of a uniform vector, and let $pr$ be the advantage in telling $(ek,\theta,ct)$, with uniform $\varrho$, from $(ek,\theta,U)$. Replace the public vector by a uniform one, then do the same for the five rows of the ciphertext, and then restore the public vector. Each step costs one term of each kind, so $`pr\le 3(\varepsilon_{\mathsf{lwe}}+\varepsilon_{\mathsf{prg}})`$.

Now draw $(K,\varrho)$ privately, which changes nothing until $\theta\Vert H'(ek)$ is queried. Replacing $ct$ by $U$ moves the output and the probability of that query by $pr$ each, and then the query has probability at most $q/2^{256}$. So $(ek,ct,K)$ is within $2pr+q/2^{256}$ of $(ek,U,\text{uniform})$, and so is $(ek,ct',K')$. ∎

The $q$ of the lemma counts the calls of ML-KEM's own hashes, including those that the game makes for honest parties. By the lemma, Theorems 2 and 3 hold for ML-KEM with $\sigma=2^{-248}$, once $2^{-1171}$ is added to their bounds. The same proof covers ML-KEM-768, with rank 3, four rows and parameter 2. For ML-KEM-512, with rank 2, take $`\varepsilon_{\mathsf{lwe}}`$ to be the larger of the advantages for the key (two rows, parameter 3) and for the ciphertext (three rows, a secret of parameter 3 and errors of parameter 2).

### Bytes

We use the wire format of [the cell design](../systems/cell-design.md) (Appendix A.6 there), which adds one byte for $m$ (three from $m=253$ on), and 17 for the anchor and the salt. The anchor's byte names a height that is a multiple of 8, a rule of that design that Section B leaves out. The transaction header and the proof are extra. The *scan stream* is what a wallet needs in order to find its notes, which is a cell without $\mathsf{out}$ and $\mathsf{mem}$.

| Bytes | Sum | ML-KEM-512 | ML-KEM-768 | ML-KEM-1024 |
|-|-|-|-|-|
| $ct$; $ek$ | | 768; 800 | 1,088; 1,184 | 1,568; 1,568 |
| Envelope $c$ | $\vert ct\vert+32+16$ | 816 | 1,136 | 1,616 |
| Scan stream, per cell | $128+40+\vert c\vert$ | 984 | 1,304 | 1,784 |
| Body of one cell | $1+\text{stream}+48+528+17$ | 1,578 | 1,898 | 2,378 |
| Address | $32+3+16+32+\vert ek\vert+16$ | 899 | 1,283 | 1,667 |

Without the memo field, the 2,378 bytes would be 1,850. Two payees need two cells and a link, or 4,770 bytes.

### Linking addresses

Two drawn addresses of a wallet share a class with probability $1/8$. Four fall in different classes with probability $(7\cdot 6\cdot 5)/8^3$, so some two of them share a key with probability 59%. It takes $8(1+1/2+\ldots+1/8)=21.7$ drawn addresses, on average, to show all eight keys, and whoever has collected those recognizes every further address of the wallet. A holder of the incoming viewing key can also choose an address's class by redrawing $d$, which the game of Section F does not model.

### Time

For each cell and account, a scan runs $\mathsf{In}$, $\mathsf{Out}$ and two $\mathsf{Own}$ trials. [Our program](../../code/wallets/scan-stateless-wallet/scan/scan.c) runs them with SHAKE256 for every hash, on the ML-KEM library of [note 000003](../../../000003-fast-mlkem-mldsa/README.md), whose precomputed keys keep the expanded matrix. These are [its times](../../code/wallets/scan-stateless-wallet/scan/time.out) in microseconds, on one core of a Xeon Platinum 8488C, with the library's AVX-512 code and with its portable C.

| | ML-KEM-512 | ML-KEM-768 | ML-KEM-1024 |
|-|-|-|-|
| The four trials of a cell, vector; portable | 63; 363 | 68; 469 | 78; 589 |
| Making a pay output | 12; 37 | 13; 51 | 14; 69 |
| Making an own output with $\mathsf{Fill}$ | 13; 58 | 15; 87 | 19; 124 |

$\mathsf{In}$, with its eight decapsulations and eight encapsulations, takes over four fifths of the first row. $\mathsf{Dum}$, reading the memo, the tests of nullifiers, the paths and the checks of headers are extra. All trials that accept a slot agree on $k$ (Theorem 2(b)), so one reading of the memo for each cell keeps the work constant. From its ten Keccak permutations, we [estimate](../../code/wallets/scan-stateless-wallet/costs.out) it at 5 µs with vector code and 7 to 8 µs with portable code. The times include $\mathsf{Out}$, which a reader of the scan stream alone cannot run. At 100 one-cell transactions per second, we compute these costs for one account on one core.

| | Bodies | Scan stream alone | Trials, vector code | Trials, portable code |
|-|-|-|-|-|
| A day of the chain | 20.5 GB | 15.4 GB | 11 minutes | 85 minutes |
| A year | 7.5 TB | 5.6 TB | 68 hours | 516 hours |

A restore in the cell design scans eight account indices for each account version, which takes 1.5 or 11 hours for each day of the chain. At one transaction per second, all these figures are 100 times smaller. A reader that steps outside the standard's interface can do better, by [re-encrypting once for all keys](../delivery/trial-decapsulation.md). Our proofs do not cover that form.

Sending a payment takes one pay output on the host and one on the device, and a cell without a payee takes a $\mathsf{Fill}$ on the host. By comparison, the proof of a cell takes under 0.1 s and 59 kB, with the cell design's default signature scheme ([Appendix E there](../systems/cell-design.md#appendix-e-cost-tables)). The wallet needs no interaction and adds nothing to the cell's circuit, which already has the owner hash and the blind $bl$. Validators never interpret $c$.

### Where the bounds end

Take $2^{30}$ wallets, $n=n_1=q_m=2^{40}$, $q_D=2^{74}$ and $q_S=2^{80}$. Three of the hash terms grow with the number of queries.

| Term | Queries at which it reaches 1 |
|-|-|
| Collisions and $\mathsf{Twin}$, in Theorems 2 and 3 | $2^{124.5}$ |
| The part of the KEM term for $G'$, $4n_Kn_1q/2^{256}$ | $2^{181}$ |
| Guessing a hidden key, $4nq/2^{256}$ | $2^{214}$ |

The first ends three and a half bits short of $2^{128}$. In Theorem 3 it counts only the $q_1$ queries up to the last command. Later work on a stored chain still counts toward the other two, and toward the advantages against the KEM below. The terms that do not grow with the queries are $2^{-88}$ for memos, $2^{-113}$ for nonces, $2^{-158}$ for trials and $2^{-176}$ for tests of nullifiers.

The proofs use $\delta$ only as an average over keys, so we can evaluate the failure terms at the rates in FIPS 203, which are heuristic estimates ([Barbosa et al.](https://eprint.iacr.org/2025/1562)).

| | ML-KEM-512 | ML-KEM-768 | ML-KEM-1024 |
|-|-|-|-|
| $\delta$ | $2^{-138.8}$ | $2^{-164.8}$ | $2^{-174.8}$ |
| One fixed wallet: $2^3Q\delta=1$ at | $2^{135.8}$ | $2^{161.8}$ | $2^{171.8}$ |
| All fixed wallets: $2^{33}Q\delta=1$ at | $2^{105.8}$ | $2^{131.8}$ | $2^{141.8}$ |
| All payees: $4Q^2\delta=1$ at | $2^{68.4}$ | $2^{81.4}$ | $2^{86.4}$ |
| Failures of honest payments: $2^{73}\delta$ | $2^{-65.8}$ | $2^{-91.8}$ | $2^{-101.8}$ |

Theorem 3 has the last row, and the row for all fixed wallets with $q_1$ in place of $Q$. The row for all payees ends well before the hash terms do. It limits only parts (d) and (g) of Theorem 2, for a payee whose account is shared or malicious. With ML-KEM-512, the row for all fixed wallets also ends before the hash terms, so it limits Theorem 3 and delivery to honest single accounts as well. The row for one wallet is for a wallet that is named when it is made. An adversary that picks its target after seeing the keys falls under the next row.

In Theorem 2 the adversary plays every host, so $Q$ includes the scans of honest users. The four trials of a cell make [about 70 queries](../../code/wallets/scan-stateless-wallet/limits.out), and $2^{30}$ wallets that each scan $2^{40}$ cells make $2^{76}$. With that $Q$ alone, the term for all payees exceeds 1 for ML-KEM-512, and is about $2^{-11}$ and $2^{-21}$ for the larger sets. A finer count removes this. Let honest work query at most $P$ pairs $(dt,did)$ under the tag $\mathsf{sg}$ or $\mathsf{kem}$, and make at most $M$ of the $\mathsf{coin}$ queries that name any one pair. Let $W$ count the queries outside honest work. In the proof of Lemma E.1, the game then reaches only triples $(i,y,l)$ with $l\le M+W$ if $i\le P$, and $l\le M+W-(i-P)$ otherwise. There are at most $g(PM+(P+M)W+W^2/2)$ of them. For fixed wallets, drawing the $\theta$ separately for each wallet gives $`g\,n_W(M+W)`$ triples. Here $P=2^{30}$ and $`M<2^{44}`$, so the three rows in $Q$ hold with $W$ in its place, to the digits shown, and honest work adds at most $2^{77}\delta$.

The advantages against the primitives come on top of these terms. The signature scheme adds $`\varepsilon_{\mathsf{euf}}`$ and $`\varepsilon_{\mathsf{sig}}`$. In Theorem 3, switching one payment at a time multiplies $`\varepsilon_{\mathsf{lwe}}+\varepsilon_{\mathsf{prg}}`$ by $24n_Kn_1=2^{77.6}$, so at these counts the theorem needs that sum to be well below $2^{-77.6}$. The sum is taken at the running time $T$ of the reduction, which runs the whole game, honest work included.

Suppose we model $`\varepsilon_{\mathsf{lwe}}`$ as $T$ divided by the classical [core-SVP estimate](../../conventions.md#block-sizes). For ML-KEM-768 and ML-KEM-1024, the primal formula in [the shared script](../../code/shared/lattice_size.py) gives block sizes 625 and 877, so the term [reaches 1](../../code/wallets/scan-stateless-wallet/limits.out) at about $T=2^{105}$ and $2^{178}$. With ML-KEM-768 it therefore ends before the hash terms do. [Dual and hybrid attacks](../../code/shared/lattice_prices.out), at $2^{174}$ and $2^{242}$, lower the two figures to about $2^{97}$ and $2^{164}$. For ML-KEM-512 the block size is 405 for the key, or $2^{118}$. The ciphertext's instance has narrower errors, since Lemma G.1 takes no credit for the noise of compression. So the term reaches 1 by $T=2^{41}$, which is less than the work of the game's $2^{40}$ encapsulations, and in this model Theorem 3 gives nothing for that set at these counts. This is the loss of our hybrid argument, not an attack.

If the standard's expansions of secret seeds are random oracles too, then $`\varepsilon_{\mathsf{prg}}\le q/2^{256}`$: draw the expanded values privately, which changes nothing until a seed is queried, and a query holds one guess. The KEM term of Theorem 3 is then at most $`24n_Kn_1\varepsilon_{\mathsf{lwe}}+28n_Kn_1q/2^{256}`$. Its second part includes the part for $G'$, and reaches 1 at $2^{178.2}$ queries. Lemma M′ of [the delivery proofs](../delivery/cell-labeled-kem.md) makes the change of Game 3 for all payments at once. Its proof applies here, with at most $n$ sealed payments, and lowers that part to $13q(n_K+n)/2^{256}$, which reaches 1 at $2^{212.3}$.

## H. Why not look payments up?

A wallet could skip the trials if each payment carried a tag from a short list that the payee can compute and look up. A payer with a counter can work through such a list without repeating itself. A payer with no state cannot. If it pays often enough while the chain stays the same, its tags collide, and equal tags link payments.

**Lemma H.1 (short lists of tags repeat).** Fix the keys, the oracles and a chain $C$, and consider payment sessions on $C$ to one payee, with requests fixed in advance, fresh randomness and empty advice. Suppose that a list of $L$ strings, a function of the payee's key and $C$, contains a public field of each session with probability at least $1-\eta$. Then among $n\ge 2L/(1-\eta)$ sessions, two show the same field with probability at least $1-e^{-n(1-\eta)/8}$. Two sessions on the same request do so with probability at least $(1-\eta)^2/L$.

*Proof.* Given the keys, the oracles and $C$, sessions with empty advice are independent. So the number whose field falls in the list dominates a binomial variable with mean $n(1-\eta)\ge 2L$. By the Chernoff bound, that variable is at most half its mean with probability at most $e^{-n(1-\eta)/8}$. Otherwise more than $L$ fields fall in the list, and two agree. Two sessions on one request are identically distributed. Call the first field of a session that lies in the list its tag, and let the tag be the $i$-th string with probability $p_i$, so that $\sum p_i\ge 1-\eta$. The two tags agree with probability $\sum p_i^2\ge(\sum p_i)^2/L$. ∎

This rules out only short lists of exact tags, and not every alternative to scanning. [Our lower bounds for stateless wallets](memoryless-wallet-barriers.md) take the question further, and [one-use invoices](../systems/cell-design.md#finding-payments) get a unique tag by sending the payer a private message.

## I. Beyond the model

**Keys stolen later.** In both games the adversary gets a seed only when it is made, so neither covers a later theft. In Theorem 3 the same goes for every other key.

**Quantum attackers.** All three theorems count classical queries, and so do the tables of Section G, including for later work on a stored chain. The proof of Theorem 3 reads the attacker's queries, so it does not carry over to quantum ones. [The quantum delivery proofs](../delivery/delivery-kem-quantum.md) treat the same envelope under the cell design's keys (Theorem QM there), though not the games of this page. At like counts, their terms reach 1 at $2^{103}$ quantum queries for guessing secrets and at $2^{84.5}$ for collisions. Their failure term for honest keys does so at $2^{51}$, $2^{64}$ and $2^{69}$ for ML-KEM-512, -768 and -1024, and a sketch for a payee that picks its own keys gives about $2^{31}$, $2^{37}$ and $2^{40}$. One Module-LWE term comes under a square root.

**Real proofs.** With a real proof system, Theorem 2 would need extraction. Theorem 3 would need proofs that hide the witness, and standard-model assumptions on the circuit's hashes, which take their keys as part of the message.

**Other leaks.** A malicious host or member holds $Z$ and sees the request, so Theorem 3 promises nothing against it. The theorem also leaves out late disclosure (Section F.1), the disclosure of own outputs, and any timing or traffic that follows a credit.

**A KEM without the envelope.** A wallet with just $g$ fixed addresses could use the KEM directly, with $K$ in place of $\mu$, and drop the 48 bytes of $w$ and $x$. But $\mathsf{Out}$ could derive only $\theta$ from $ovk$, and it needs $H'(ek)$ as well to recompute $K$, so the record would have to carry that hash. The saving is 16 bytes in each cell, or 32 if the hash takes the place of $au$. The wallet would need pseudorandomness under chosen ciphertexts, and pseudorandom rejection. [Maram and Xagawa](https://eprint.iacr.org/2022/1696) prove both for round-3 Kyber, whose key also hashes the ciphertext, and Lemma X in Appendix D of [the standard-parts design](../systems/standard-parts-design.md) carries the theorems of [Xagawa](https://eprint.iacr.org/2021/1323) on both to ML-KEM-1024. We leave the analysis of this wallet open.
