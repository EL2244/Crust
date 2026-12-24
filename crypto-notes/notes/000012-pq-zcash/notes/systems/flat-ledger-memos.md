# Sending the KEM ciphertext once: channel memos and a stateful wallet for the flat design

A shielded payment tells its payee about the new note in an encrypted *memo*. In [the flat design](flat-design.md), our ledger without recursive proofs, every memo carries a fresh KEM ciphertext. That lets a wallet do without files, at two costs. In a full block, an ML-KEM-768 ciphertext takes 1,088 of a payment's 2,076 on-chain bytes. And a payee must try to decrypt every payment, which means reading 1.2–2.3 GB per day at ten payments per second.

[Tachyon](../../01-tachyon.md), Zcash's proposed next protocol, has a neat answer. One KEM ciphertext opens a *channel*, and later payments carry tags derived from the channel's key. Here we bring that idea into the flat design. A repeat payment then takes 966 bytes. A payee who knows which tags to expect can look them up, and we specify a stateful wallet, the *flat wallet*, that believes its servers and reads about 9 MB per day.

The price is state. Payer and payee now keep track of their channels in files, and files get lost, copied and rolled back. Which of the flat design's guarantees survive? We prove that, whatever happens to the files, no value is created, only approved spends pass, and a full scan finds every approved payment whose channel has been opened on chain. We prove that an honest wallet's bytes show only a listed leak, if its seed and the account-wide secrets of its host stay hidden and it is fixed in advance which other secrets will be disclosed. Under hypotheses on forks, its clock, its servers, its payers and its user, and if its files, requests, keys and seed stay secret, we prove that, while it is alone on its seed with its files intact, the flat wallet finds its payments, pays a debt once and, with private lookups that rest on key-dependent Ring-LWE, hides what it reads, transparent coins aside, except for times, ranges and sizes. We also show where the design stops: a payer's malicious computer can hide a payment from its payee, and a wallet that loses its files can pay twice.

The proofs are on paper. They cover classical attackers in the random-oracle model, and Section 7 sketches the quantum case. Section 10 tests the rules on small models.

## 1. The idea and the results

Suppose that Alice pays Bob every week. Her wallet has two halves: a *device*, which holds her seed and approves payments, and a *host*, the computer that keeps the files and makes the proofs. Her first payment, the *first contact*, carries a ciphertext to Bob's KEM key, and so gives the two a shared key $K$. Each *repeat* carries only a 6-byte tag derived from $K$, a short check, and the value and text encrypted under $K$. Here are three things that could go wrong, and what we do about them.

**Alice loses her files.** If $K$ lived only there, it would be gone. So we derive the KEM's randomness from her seed, Bob's address and 18 bits that pick one of her channels to that address. Her device can then recompute the ciphertext and the key for each payment, and stores nothing. If Bob loses his files, he recovers $K$ from the first contact on chain.

**A server lies to Bob.** A Merkle path shows him that a commitment is in the note tree, but says nothing about the memo that came with it. He might be handed a good memo while the chain holds a spoiled one, and he would then lose the note along with his files. So validators put a second leaf beside each commitment, which hashes the memo. One path now vouches for both.

**The first contact never reaches the chain.** A fork may drop it, or a server may tell Alice falsely that it was mined. If a repeat is then mined, Bob has no way to find it. So Alice's host checks that the first contact lies under the very Merkle root against which it proves the repeat. If that root is false, or is lost in a fork, the chain refuses the proof. If the proof is mined, then the root was true and the first contact is on the same chain. The host need not know which of the two will happen. This argument needs one more fact, that nobody else can prove her payment against a different root. Lemma N supplies it, as long as her host proves the payment itself, from fresh randomness, and her files and requests stay unseen.

Here is what channels save. A payment has two inputs, a payee and change, 24 bytes of text and ML-KEM-768, and a full block holds 910 payments.

| On-chain bytes per payment | 910 per block | 75 per block |
|-|-|-|
| With a ciphertext in every memo | 2,076 | 5,103 |
| First contact | 2,131 | 5,158 |
| Repeat | 966 | 3,993 |
| Tachyon, with a memo as long as a repeat's (our estimate) | about 830 | about 1,050 |

We [compute](../../code/systems/flat-ledger-memos/prices.py) these rows, the last from [our model of Tachyon's sizes](../../code/shared/tachyon-sizes/), and Section 8 has the details. In a full block a repeat adds only 58 bytes to the 908 of a payment with no memo. In a small block, most of the cost is the payment's share of the proof that covers the whole block, and channels do nothing for that. They also leave the flat design's 644–841 kB upload as it is, and proofs still cannot be merged.

**Safety (Theorem A′).** We start from the flat design's theorems, which are proved on [the base page](flat-ledger-theorems.md). Let every host be malicious. Inflation, double spends and payments altered under their txid keep the bound that they have there. The same bound covers false credits, where a light wallet accepts, under a true root, a note that a full scan would not find. Theft, frozen funds and payments that a full scan misses bring further terms, chiefly for a signature forgery and a KEM failure.

The guarantee on scans covers approved change, first contacts, and repeats whose channel has a first contact on chain. The device's screen does not show which kind a payment is. So a payer's malicious host can send any payment as a repeat on a channel that was never opened. That payment stays hidden until the payer opens the channel from an honest host.

**Privacy (Theorems B′ and B″).** Now let the host be honest, and let the seed and the host's account-wide secrets stay hidden. If it is fixed in advance which other secrets will be disclosed, a wallet's bytes can be simulated from a listed leak. The list is longer than with stateless memos. A memo's length shows whether it is a first contact. A tag used twice shows, and so do two first contacts that use the same one of an address's four *labels*, which tell the payee what key to try. Anyone who holds an address recognizes its first contacts, and a payee links the payments on a channel.

The base page assumes that memos cannot be told from those of unused outputs. Here we mask the ciphertext, and ask of the KEM IND-CCA security, rare failures, and ciphertexts and public keys that are hard to guess. The bound has 56-bit and 90-bit terms where the base page has a 128-bit one, and is vacuous once an account has planned $2^{45}$ payments. Theorem B″ extends the result, with a larger leak, to servers that lie about roots.

**The flat wallet (Section 6).** These theorems do not bound what a wallet's own choices leak, nor do they stop it from paying one debt with two valid payments. So we fix the rules of one wallet. Suppose that its secrets stay secret, that its user overrides no precondition of a payment, and that no fork reaches below the checkpoint shipped with its software. We prove that a full scan finds the payments that this wallet proves itself, whatever its servers told it, and that a payment and its declared retry are not both mined if the host is alone on its seed and is never wiped, rolled back or copied. For such a host that lends nothing, with truthful servers, a true clock, shallow forks, a user who overrides no wait for history, and private lookups that rest on key-dependent Ring-LWE, we also prove that its reads, other than lookups of transparent coins, show only their times, ranges and sizes, and when it sends. The rules have costs. The wallet can make new proofs of an ordinary approval for under two days, follow-up payments may have to wait, and some waits have no bound.

## 2. The flat ledger

This section recalls what we need from Sections 2 to 4 of the base page. All our theorems are stated under [the ledger's assumptions](flat-ledger-premises.md), whose numbered entries we call *items*. S1 to S9 are sections of [the base page's supplement](flat-ledger-theorems-details.md).

### Hashes, accounts and notes

$G$ and $G'$ are random oracles, which no circuit calls. Each use has its own *role*, a label that we write as a dot, as in $G(vr,\cdot,u)$. Circuits use a fixed sponge $h$. We write $h^{\mathsf{t}}(y,y';\text{number})$ for a call in *domain* $\mathsf{t}$ (the base page says "tag"). Its inputs and output have 64 bytes, though some domains take or give more. The first $j$ bytes of $y$ are $`[y]_j`$. On chain, $y$ is represented by its *name*: $\mathrm{name}(y)$ is $`[h^{\mathsf{nm}}(y)]_{32}`$ with two bits fixed. The constant $pid$ identifies the network and its formats, and a *branch* identifies the rules in force.

An account derives from its seed a signature key $vk$ and a *view root* $vr$. From $vr$ come a key $ok$ for its change and a key $hk$ for its host. An address adds a blinding value $bl$ and a nullifier key $nk$, and its public key $pk$ is given by

```math
kd=h^{\mathsf{kd}}(h^{\mathsf{vk}}(vk),uw),\qquad ak=h^{\mathsf{ak}}(bl,kd),\qquad pk=h^{\mathsf{pk}}(ak,h^{\mathsf{nk}}(nk,pid)).
```

The *upgrade word* $uw$, a field reserved for a later change of signature scheme, is 0.

A note of value $v$ and randomness $rcm$, made as output $j$ of the payment named $a$, has a commitment $cm$ of $\omega=57$ bytes:

```math
ow=h^{\mathsf{ow}}(rcm,pk),\qquad cm=[h^{\mathsf{cm}}(ow,a\Vert j\Vert pid;v)]_{\omega},\qquad c=cm\Vert 0\Vert 1.
```

It has a different nullifier $nf_f$ in each *epoch* $f$, a stretch of $2^{15}$ blocks:

```math
kx=[h^{\mathsf{k}1}(nk,c)\oplus h^{\mathsf{k}2}(rcm,c)]_{32},\qquad y_f=h^{\mathsf{nf}}(kx\Vert pid,c;f),\qquad nf_f=\mathrm{name}(y_f).
```

The note's *opening* is $o=(kd,bl,nk,rcm,v,a,j)$. An opening is *live* if its $cm$ is a leaf of the note tree and validators have recorded none of its nullifiers. A *dummy* input has $v=c=0$, and computes $y_f$ in domain $\mathsf{dm}$ from a random value $s$.

### Plans and versions

A *plan* is a payment laid out for approval. A plan of *class* $`n\in\{2,4,8,16\}`$ has $n$ input slots, outputs $1,\ldots,n-1$ for payees and output 0 for change. Its name is $a=\mathrm{name}(B)$, where $B$ is a call in domain $\mathsf{B}$ on a random $\theta$ and a running hash. That hash covers the change's $ow_0$, its value $w$ before fees, a cap on the fee, a last anchor $`l_{\mathrm{max}}`$, the first transparent input $id$ (0 if there is none) and the inputs $c_1,\ldots,c_n$. A *deposit* is a plan with no real input.

The device signs the txid $m$. This hashes, in domain $\mathsf{tx}$, the constant $pid$, the branch, $n$, the value $vbal$ that leaves the shielded pool, an expiry, the transparent part without its signatures, the new commitments $`cm'_1,\ldots,cm'_{n-1}`$, the memo and $a$. So the signature bounds the anchor and the fee but does not fix them. A *version* of the plan adds an anchor, a fee, the change's commitment $`cm'_0`$ and the nullifiers. A *release* is a version with its proof, as the wallet hands it out.

### Time and the validator

We assume 75 s per block. The *anchor* $l$ is the state after $l$ blocks. It has a note-tree root $rt_l$ and an *index* $e$, the epoch of block $l-512$. The next 4,096 blocks may cite it, and their epochs lie in $[e,e+p]$ for a bit $p$. So each slot shows a nullifier $nf^d$ of epoch $e+d$ for each $d\le p$.

The validator keeps a set $F_f$ of nullifiers for each recent epoch. It requires $fee>0$ and $`nf^d\notin F_{e+d}`$, and *files* the nullifier of the block's own epoch in that epoch's set. A past set $F_f$ is sorted, four names to a leaf, into an *epoch tree* with root $R_f$. Caps called *room* keep blocks small enough for the trees to fit. Of the transparent pool, the chain's public coins, we assume:

**(Tr)** The transparent pool takes each input once. No input's name recurs on the chain, and $id$ names an input injectively. It pays out $vbal$ more than it takes, and never less than 0.

### The relation

The *statement* of a wallet's proof is the version, $rt_l$ and $`R_0,\ldots,R_{e-1}`$. The proof also has *ports*, values that travel with it in the clear but stay off chain. A predicate *Tie* requires the nullifiers shown and $a$ to be the names of ports $y_i^d$ and $B$, and requires $y_i^1=0$ if $p=0$. The relation has five clauses.

1. A real input has $cm$ computed from $vk$ and $uw$, a path from the leaf $cm\Vert\beta\Vert 1$ to $rt_l$, and $`y^d=y_{e+d}`$. Here $\beta$ is the leaf's epoch.
2. For $`\beta\le f<e`$, a *read* of the epoch tree puts the input's $nf_f$ in a gap between neighbors under $R_f$.
3. The outputs are computed as above, with $`v'_0=w-fee`$, $fee\le cap\le w$ and $`l\le l_{\mathrm{max}}`$. Values lie below $2^{51}$ and balance as integers.
4. $B$ is computed as above, and a signature $\sigma$ on $m$ verifies under $vk$.
5. Ports encrypt $\sigma$ under a key $k$, and encrypt $k$ under the $kx$ and $bl$ of each real input.

The last clause is there for the reduction, which can then decrypt a thief's forgery with the stolen note's opening.

### Device and host

The device is a function of its seed and the host's *request*. Its call Addr returns an address, and shows it with its account number. Its call Approve recomputes the payment, shows it, logs it and signs $m$. We call that an *approval*.

The host starts from the user's *intent*, a string $fr$ that ought to be fresh, and the name of its software, its *build*. It draws the plan's randomness from $ck_0=G(hk,\text{branch},\text{build},fr,\text{intent})$. It draws the proof's randomness, the *tape*, from $ck_1$, a value of $G$ on $hk$, the build, the proof's type, $fr$, the statement and the witness less $k$, which $ck_1$ gives. It tests the relation before it proves. It signs a deposit under a throwaway key, though the device still logs it.

### Three tools

A wallet proof belongs to a *type*, which fixes its circuit and protocol. It commits to salted columns, and leaves one digest $d_i$ per round on chain, from which validators derive the challenges by asking $G$. Nonces grind $b_i$ bits in round $i$. A *block proof*, over $G'$, then shows that the block's wallet proofs verify and that their ports pass Tie. A wallet proof is *untouched* if no point at which a reduction has programmed $G$ holds its type, statement and $d_1$.

$T$ is the total work of all parties, and programs take no advice. A *work factor* for a collision finder is a lower bound on its mean time divided by its probability of success. $`W^{*}`$, $W'$ and $W_i$ are work factors for $h$ truncated to $\omega$ bytes, to 254 bits and to digest $d_i$. We write $|d_1|$ for the least length of a first digest over all types.

The first tool is *extraction*. It rewinds the attacker, which is expensive, so a reduction may use witnesses only to find a collision on a wide hash. Every other way for the attacker to win goes into an event Short, which is bounded without witnesses.

**Theorem C (from Section 2 of the base page).** Let all types have the base page's knowledge property (CK), and let $T\ge 4$. Select untouched proofs of accepted blocks, with distinct triples of type, statement and first digest. Take an event of accepted runs, whose ports are read from the log of $G'$. Suppose that on this event, outside an event Short, any witnesses for the selected proofs give a collision of $h$ on $\omega$ bytes, in time $T$ plus $T$ per witness. Then the event has probability at most $\Pr[\mathrm{Short}]+\varepsilon_C$, where

```math
\varepsilon_C=\kappa+2.25\,T^22^{-256}+Q\max_i2^{-b_i}(\varepsilon_i+T/W_i+\chi_iT)+\sum_iT/W_i+2T/W^{*}.
```

Here $\kappa$ is the block proof's error, whether or not $G$ is programmed, $Q\le T$ counts queries, and the $\varepsilon_i$ are the round errors. In first rounds $`\chi_i=(\text{columns}+1)/W^{*}`$, and otherwise $\chi_i=0$.

This is a case of Theorem 2 of [the ledger theorem with no oracle in any circuit](ledger-theorem-no-oracle.md). Put $\varepsilon_0=\varepsilon_C+T/W'$. With two inputs, ideal oracles and the base page's parameters, $\varepsilon_0$ reaches 1/2 at $T=2^{112.1}$. Setting aside the advantages against the signature, the KEM's IND-CCA security and private lookups, and taking the advantage against $h$ as a PRF at the bound that S8 assumes, we [compute](../../code/systems/flat-ledger-memos/bounds.py) the same level for Theorems A′, B′ and B″ and Lemma N, and $2^{111.3}$ for Lemma 3, at the counts given with each. With many users, the first two of these advantages carry large factors. The signature's term then reaches 1/2 sooner, as [the base page](flat-ledger-theorems.md#where-the-assumptions-come-from) shows for SLH-DSA-128f, and so does a published bound on the KEM's, as Section 5 shows for ML-KEM-768.

The second tool is *pruning*, Lemma 1 of the base page. The set $F_f$ is complete at every anchor of index above $f$. A validator that keeps what its verdicts read for $\delta$ blocks longer can undo blocks to depth $\delta$.

The third is *redrawing*, from S8, which Section 5 uses to show that nobody can pay a key that they have not seen. Suppose that a wallet tries to open some bytes as a note, using a 32-byte random value of which those bytes are independent. Let $P$ be the probability of success over that value. At the first success, redraw the value until the attempt succeeds again. This costs $P\cdot P^{-1}=1$ draw per attempt on average. The new value equals the old with probability $2^{-256}/P$, and otherwise two calls on the way from the value to $cm$ collide.

## 3. The ledger with channel memos

The relation, constraints, ports and digests stay as in Section 2. We change the wallets and, from genesis, the consensus rules. From here on $K$ is a channel key and $ct$ is a KEM ciphertext; the base page uses both symbols for other things.

### Consensus

The memo becomes $n$ byte strings $`pt_0,\ldots,pt_{n-1}`$, one for each output. We call them *parts*, and validators never parse them. The txid $m$ hashes their digests $`\lambda_j=[h^{\mathsf{fm}}(pt_j)]_{32}`$. The digest $\lambda_0$ also covers $n$, $vbal$ and a digest, in domain $\mathsf{fm}$, of the transparent part without its signatures. The constant $pid$ no longer names a delivery scheme or a number of addresses. It reserves the domains $\mathsf{en}$, $\mathsf{ch}$ and $\mathsf{pd}$, in which wallets number the calls that this section adds.

The note tree keeps its depth of 39, now split 10 + 15 + 14 into epoch, block and leaf. Beside each commitment's leaf $`cm'_j\Vert\beta\Vert 1`$ the validator puts the leaf $\mu_j\Vert\beta\Vert 2$, where

```math
\mu_j=[h^{\mathsf{fl}}(\lambda_j\Vert a,nf\Vert fee;j)]_{32}
```

and $nf$ is the nullifier filed by slot $j+1$. The last byte gives a leaf's kind, and the two leaves make a *pair*. A path to a pair thus fixes a commitment, its part, its plan, the fee and one nullifier. The new leaf costs no on-chain bytes, since validators compute it from the block. It does cost space in the tree: room now allows a block $2^{13}$ pairs, or about 55 payments per second.

A pair is evidence that something was mined. The flat wallet will also need evidence that something was not. So each *span* $\varsigma$ of 1,024 blocks has a sorted *span tree*. It holds the nullifiers filed in the span, the plan names $a$ mined there, and for each transparent input the name of a call on it in a domain $\mathsf{id}$. Room allows a block at most $2^{13}$ transparent inputs. The tree has leaves like those of an epoch tree, each with three new names, 32-byte nodes and depth 23. A block adds at most $2^{13}$ nullifiers, $2^{12}$ plan names and $2^{13}$ names of inputs, so a span's $2.5\cdot 2^{23}$ names fit. The root $`\Omega_{\varsigma}`$ enters the note tree 128 blocks after the span ends, as the leaf $`\Omega_{\varsigma}\Vert\varsigma\Vert\beta\Vert 3`$. It takes the place of one pair, and room allows that block one pair less.

### Addresses

An account has $J=2^{30}$ addresses, and address $u$ takes $bl$, $nk$ and its KEM keys $(dk,ek)$ from $G(vr,\cdot,u)$. Bob cannot try that many keys on every ciphertext, so a first contact tells him which to use, by a *label* that takes $vr$ to decrypt. Each address has four labels, and label $`z<4`$ is a deterministic 16-byte encryption of $(u,z)$:

```math
\xi=[G(vr,\cdot,u,z)]_{12},\qquad\text{label}=\xi\Vert\big((u\Vert z)\oplus[G(vr,\cdot,\xi)]_4\big).
```

To decrypt a label, Bob unmasks $(u,z)$, and accepts it only if it gives back $\xi$. What he hands to Alice is the address's *string* $(par,pk,ek,\text{labels})$, where $par$ names this format. Every role under $vr$ also reads $par$, except that of the key $og=G(vr,\cdot)$ with which an account opens channels.

Two digests go with a string. The first, $`sa=[G(\cdot\,,ek)]_{32}`$, hashes the KEM public key in a role of its own. It serves as a short uniform key that is known to every *holder* of the address, meaning anyone who has seen the string or $ek$. The second is the fingerprint $`fp=[h^{\mathsf{en}}(sa\Vert\text{string})]_{32}`$, which screens show. Together, $(sa,fp)$ is the address's *handle*.

### Channels

A channel is a tuple $\Gamma=(\text{payer's account},\text{string},z,\zeta)$, where $\zeta$ is a 2-byte salt. So an account has $2^{18}$ channels to each string. The channel's ciphertext $ct$ and key $K$ are given by

```math
(ct,K')=\mathrm{Encaps}(ek;G(og,\text{string},z,\zeta)),
```

```math
dg=h^{\mathsf{en}}(sa\Vert pk,ek,\text{label},ct),\qquad K=[h^{\mathsf{kc}}(K',dg)]_{32}.
```

The digest $dg$ binds the key to the address, the label and the ciphertext. Each payment on a channel has a *number* $`\tau<2^{16}`$, and the *tags* $`tg_{\tau}`$ are the successive 6-byte blocks of $h^{\mathsf{tg}}(K)$.

Since keys and ciphertexts are recomputed, the KEM's three algorithms must be the same maps in all builds. Encaps is defined on every key that passes a public test, has outputs of fixed length, with 32 bytes for $K'$, and does not call $G$. Key generation and Decaps are defined on all byte strings, and generated keys pass the test.

### A payee's part

A first contact has number 0, and its part is *fat*. A repeat has a number $\tau>0$, and its part is *thin*. Either kind begins with a *head*, which is the label or the tag, and goes on with a 3-byte *check* and an encrypted body:

```math
\text{fat:}\quad\text{label}\Vert chk\Vert bd\Vert\big(ct\oplus h^{\mathsf{mk}}(sa\Vert a;j)\big),\qquad\qquad\text{thin:}\quad tg_{\tau}\Vert chk\Vert bd,
```

```math
bd=(v,\text{text})\oplus h^{\mathsf{pd}}(K\Vert a;j),\qquad chk=[h^{\mathsf{chk}}(y\Vert[a]_8,\text{head};j)]_3.
```

The value $v$ takes 7 bytes. The check's key $y$ is $sa$ in a fat part and $K$ in a thin one. With 24 bytes of text, a thin part comes to 40 bytes. Texts are shorter than $ct$, so a part's length tells its kind. The note's randomness is not sent at all. Both sides derive it as

```math
rcm_j=[h^{\mathsf{ch}}(K\Vert a,\lambda_j;j)]_{32}.
```

The pad and $rcm_j$ owe their freshness to the plan's name $a$ and the index $j$. A wallet that loses count and uses a number in a second plan therefore repeats a tag, but gets a new pad and a new note.

Why mask something that is already a ciphertext? A channel may be opened more than once, by a retry for example, and its $ct$ is the same each time. All channels to an address share its four labels, and a fat part shows no tag, so two fat parts with one label may or may not belong to one channel. Sent in the clear, $ct$ would tell everyone which, whatever the KEM. The mask changes with the plan, and leaves that knowledge to the address's holders.

An unused output is a *filler*, with value 0, any $ow$ and a part of thin length. Its head is $`[G(vr,\cdot,\iota)]_6`$. Here $\iota$ is either 12 random bytes or the index of a *post name*, by which the wallet can later look up state that it saved in this payment.

### The change's part

Part 0 is the payer's message to itself. With a random $r$ of 12 bytes, it is

```math
pt_0=r\Vert[G(vr,\cdot,[a]_{12})]_4\Vert\big(w\oplus[h^{\mathsf{pd}}(ok,a\Vert r)]_7\big)\Vert\text{seal}.
```

The four bytes after $r$ let an account recognize its own payments. The *seal* is a self-delimiting list, encrypted under the pad $G(vr,\cdot,r)$. It holds $(j,z,\zeta,\text{handle})$ for each fat output, and then a *post*, which is wallet state saved on chain and may be empty.

Each change note has its own keys $bl$ and $nk$, drawn from $G(vr,\cdot,r)$ in their own roles. Its randomness is

```math
rcm_0=[h^{\mathsf{ch}}(ok,\eta;0)]_{32},\qquad\eta=h^{\mathsf{en}}(r,w,\text{seal}).
```

Here the seal is read as it stands in the part, encrypted. So the change commits to the channels that the plan opens, and through $ow_0$ so does the plan's name. The parts depend on that name, but there is no cycle. The device computes the seal, then $ow_0$ and $a$, then the parts, then each $rcm_j$ and $`cm'_j`$, and last $m$.

### Device and host

The device builds every part except a filler's by itself, from the payees' strings. It tests $ek$, $z$, $\tau$ and the lengths. It derives each input's keys from a $par$ and a $u$ or $r$ that the request names. All formats $par$ come from one finite list, fixed in advance, and each has this section's layout and KEM. An address or a change note reads one of them in all its roles, and the device refuses any other in Addr, in change and in strings.

The host's intent, and so $ck_0$, now holds the strings, $z$, $\zeta$, $\tau$, $\iota$, the post and a bit *lent*. That bit marks a *loan*, a plan whose witness or request will be handed to someone else, such as an outside prover. The value $r$ comes from $ck_0$. A dummy's $s$ is a value of $G$ on $hk$, $\theta$, $m$, the slot, the plan's $fr$ and a counter of tries $`tr<2^{64}`$.

### Scanning from the seed

*Resync* is the full scan, for a wallet that has only its seed, its account number and the chain. It works by *trials*. A trial recomputes a note from a part, $a$, $j$ and the fee, and *credits* the note if its value is in range and its commitment is the leaf's. For each $par$ in the list, Resync runs three kinds.

1. *Change*, on each part 0 whose four bytes fit.
2. *Fat*, on each fat part whose label decrypts to some $(u,z)$ and whose check fits. This trial unmasks $ct$ and runs Decaps under the $dk$ of address $u$. A credit, even of value 0, *lists* $(K,u)$.
3. *Thin*, on each thin part, under each listed $(K,u)$ whose tag and check fit.

The post of a credited change note also lists any $(K,u)$ that it holds, with $`u<J`$ and under the same $par$. The thin trials come last, so the order of blocks does not matter. A repeat is found even if its channel is opened after it.

### Two rules for wallets

The first rule is for payers, and the second is for payees who do not scan.

**(Cov)** A thin output on $\Gamma$ needs a fat output on $\Gamma$. Either that output is in the same version, or, each time the host proves, it holds a path from the output's pair to the root $rt_l$ of that proof. The pair must be *rebuilt whole*: the payer recomputes its part, $cm$ and $\mu$ from $\Gamma$.

It would not do merely to decrypt the part, since anyone who knows $K$ and the address can make one that opens correctly but carries a useless ciphertext. A loan is proved by someone else, who picks the root, so it needs other evidence. By the rules of Section 6, it either inherits the fat output from an earlier payment or reads it as *final*, meaning agreed by two servers and deep in the chain.

**(Cr)** To credit a note, a wallet needs a path to its pair and one of Resync's trials that succeeds there. If the part is thin, it needs the same for a pair that lists $(K,u)$ by Resync's rules, under the same root. The credit is as deep in the chain as the later of the two pairs.

## 4. Safety

### The game

The game is that of Section 4 of the base page. There are $U$ accounts, with independent uniform seeds and with account numbers fixed in advance; no call names another account (item 13). The adversary plays all provers, payers, relays and miners. It also plays all hosts, and so owns all files, which covers every way of losing or copying them. It is given each $vk$ and $vr$. It may call Addr, Approve (for at most $2^{64}$ messages per key) and Reveal, which hands over a seed. In the end it outputs a valid chain, and the versions below are those of that chain.

Five of the seven bad events are the base page's.

- **Sup** (inflation). Distinct live openings are worth more than the shielded pool, $-\sum(vbal+fee)$.
- **Dbl** (a double spend). Two slots show nullifiers of one opening, or an $m$ or a $cm$ occurs twice.
- **Dev** (an altered payment). A version departs from the log entry of its $m$ in its signed data, fee, anchor, change or inputs.
- **Thf** (theft). A slot shows a nullifier of an opening on the $kd$ of an unrevealed account, and the account has no log entry for this $m$ and this input.
- **Frz** (freezing). An approved payment that ought to go through does not.

For Frz, the adversary names a request approved by an unrevealed account, a fee with $`0<fee\le cap`$, and an anchor $`l\le l_{\mathrm{max}}`$ that has a type and that the next block may cite. The request's real inputs must be distinct leaves under that anchor, listed in no log entry of that account whose $m$ is mined. The adversary may add further releases that pass all tests together. The game proves the request, without testing (Cov), and makes the block proof. Frz occurs if no nullifier is shared and the tests of room, expiry, branch and (Tr) pass, yet a proof cannot be made or the block is refused. The game grants this block its mining work and every consensus rule on time (item 12), the latter because the adversary mines every earlier block and chooses its timestamp. The validator of Section 2 has no such rule.

The other two events concern delivery, and the first replaces the base page's event Lost. Call a thin output *covered* if the chain holds a fat output on its channel. Anyone may have made that output, so long as its $cm$ and its whole part, ciphertext included, are as in Section 3.

- **Lost′** (a missed payment). In a version whose $m$ is logged, Resync misses the change, or misses a fat or covered output to a string that Addr returned.
- **Fake** (a false credit). The adversary names an account, an anchor and the pairs, parts and paths for (Cr). The test passes under that anchor's root, but Resync gives no such credit.

### The theorem

We keep the assumptions of the base page's Theorem A, with Encaps in place of its memo encryption. Among them are correct circuits, (CK), (Tr), and a block proof that is complete unless it runs out of nonces.

Let $\mathsf{euf}$ be the EU-CMA advantage against the signature scheme, and let $\mathsf{cor}$ be the probability that Decaps returns a wrong key when the key pair and the ciphertext are made with uniform randomness. The work $T$ includes Resync, and $J$ counts each address once for each $par$.

**Theorem A′ (safety).** Under these assumptions, Sup, Dbl, Dev or Fake occurs with probability at most $\varepsilon_0$, even if the adversary knows every seed. The probability that any of the seven events occurs is at most

```math
\varepsilon_0+U\,\mathsf{euf}+2^{18}U^2J\,\mathsf{cor}+\sum_iT/W_i+2T^22^{-256}.
```

For one victim fixed in advance, the signer in Thf and Frz and the account that scans in Lost′, the terms in $\mathsf{euf}$ and $\mathsf{cor}$ are each smaller by a factor $U$. The following also hold, within these bounds.

- (a) Let a mined version have a logged $m$. If (Cov) passes for it, by a fat output of its own or by a pair and path that the adversary names under the version's root, then its thin outputs are covered, whatever the host believed.
- (b) Approvals with the same $a$ have fat outputs on the same channels.
- (c) Take at most $n$ distinct credited live notes of one account under $rt_l$, with sum $`0<v<2^{51}`$. The request that spends them on fillers and change, with $w=v$ and $vbal=0$, is approved, and needs only the seed, the account number and the chain. It meets the conditions on the request in Frz if the account is unrevealed, room is left, and $l$ has a type and may be cited. The further conditions on fee, deadlines and software are as in Section 4 of the base page.
- (d) Every spend from an unrevealed account lies in a version whose change is credited.

Part (c) says that what Resync finds can be spent. It assumes archives, which keep the parts and nullifiers that validators drop. Part (d) lets an unrevealed account find every payment that spent one of its notes.

*Proof.* The first half is the base page's argument, which the new leaves do not disturb. The new work is in Lost′, Fake and (a) to (d).

Pruning still holds if a span's names are kept for $128+\delta$ blocks past its end. Apply Theorem C to all mined versions. Their statements are distinct, since a repeated statement would repeat a nullifier that the validator still tests. The *clear calls* are the calls of $h$ made by the unpruned validator, Tie, devices, Resync and the honest prover, and those made in testing the openings, pairs and paths that the adversary names. Let (Sc) be the event that two clear calls on distinct inputs agree on 254 bits, in domain $\mathsf{nm}$, $\mathsf{tx}$, $\mathsf{fm}$, $\mathsf{fl}$, $\mathsf{ch}$ or $\mathsf{en}$ or at the nodes of span trees. Short is the union of (Sc) and the events Forge, Stop and Miss below. Outside Short, take any witnesses, and suppose that no two distinct calls agree on $\omega$ bytes. We show that no bad event occurs.

*(i) Inputs are true leaves.* Equal nodes have equal children, so we can descend from $rt_l$ along a real input's path, and find that $cm\Vert\beta\Vert 1$ is a true leaf. By its last byte it is a commitment, and its maker's witness gives it the same value. No clause reads a leaf's position, so the tree's new layout changes nothing. Descending from $R_f$ likewise gives $nf_f\notin F_f$ for $`\beta\le f<e`$. Openings with the same $cm$ are equal.

*(ii) A txid fixes its plan.* One $m$ has one preimage, so it fixes $a$ and each $\lambda_j$, and hence each part. One $a$ fixes $B$, and hence $n$, the $c_i$, $ow_0$, $w$, $cap$, $`l_{\mathrm{max}}`$ and $id$.

*(iii) No commitment or input occurs twice.* Take the first repetition in the validator's order. A repeated $cm$ gives two versions with one $a$. If they had a real input, that would be an earlier repetition. So they have none, $`vbal<0`$, and the transparent input $id\ne 0$ is taken twice, against (Tr). Now take a repeated input, whose nullifier was first filed in epoch $f$. If the second spend has index $e>f$, then (i) and pruning rule it out. Otherwise it shows $nf_f$, which the validator tests against $F_f$.

*(iv) A nullifier fixes its note.* If a slot shows $nf_f(o)$, its port is $y_f(o)$. The witness must compute this in domain $\mathsf{nf}$, so the input is real and has opening $o$.

With clauses 1 and 3, these four facts exclude Sup, Dbl and Dev.

*Thf.* From the ports and the $kx$ and $bl$ of the named opening, decrypt a signature $`\sigma^{*}`$. No memo enters this step. By (iv) and clauses 4 and 5, $`\sigma^{*}`$ verifies under $vk$. Let Forge be the event that it verifies although the unrevealed account never signed $m$. This is decided without witnesses, so a forger need only guess the account and run the game once. Outside Forge, $m$ is logged, and by (ii) its entry lists the input.

*Frz.* Outside Forge, no slot shows a nullifier of the request's inputs. Room makes the trees fit, and no part can be refused for its content. It remains to find unfiled nullifiers for the dummies. Each try $tr$ that is refused either uses up a name in $F_e$ or $`F_{e+1}`$ or repeats an $s$, so two more tries than names are enough, as in Section S15 of [a supplement to the quantum reductions](../quantum-proofs/quantum-ledger-reductions-set.md). Stop is the event that values of $s$ repeat or a search for nonces fails.

*Lost′.* By (ii), and since Dev does not occur, the parts, $a$ and the $`cm'_j`$ with $j>0$ are those that the device made, and $`cm'_0`$ is computed from the logged $ow_0$ and $w$ at the version's fee. For the change, the four bytes fit, the pad returns $w$, and the trial repeats these calls. For a fat output, the label decrypts and the mask comes off. Let Miss be the event that Decaps returns a wrong key on some channel from an account to a string that Addr returned. Outside Miss, the fat trial also repeats the device's calls. For a covered output, the fat output that covers it has the channel's $ct$, so it lists $(K,u)$. The device tested $`0<\tau<2^{16}`$, so the thin trial knows the tag. Two keys that passed at one leaf would give a collision in domain $\mathsf{cm}$, $\mathsf{ow}$, $\mathsf{pk}$, $\mathsf{ak}$ or $\mathsf{ch}$, so the value and text credited are the right ones. Finally, equal fingerprints $fp$ mean equal strings, so a user who compares the fingerprints on two screens has compared the whole addresses.

*Fake and (a).* Descend along the named path, which consists of clear calls. The pair is a true pair, $\mu$ fixes $\lambda$, $a$, $j$, the fee and the nullifier, and $\lambda$ fixes the part. So Resync runs the same trials as (Cr) did, which excludes Fake. For (a), a fat output of the version's own was built by the device. And a mined version has the chain's own root, so a pair rebuilt under it is a fat output on $\Gamma$ in that chain.

*(b)* The name $a$ fixes $ow_0$, which fixes $ok$ and $\eta$, and so the account, $r$ and the seal. The device built that seal, so it lists the fat outputs. In each entry $fp$ fixes the string, and then $og$, the string, $z$ and $\zeta$ fix $ct$.

*(c)* Each credit comes with its $par$ and its $u$ or $r$, from which the device derives the note's keys. A live note that was listed in a log entry with a mined $m$ would be a case of Dev.

*(d)* The version's $m$ is logged, or Thf occurs. So its change is credited, or Lost′ occurs.

*The probability of Short.* (Sc) costs $T/W'$, and it is the only part of Short that Sup, Dbl, Dev and Fake need. Forge costs $`U\,\mathsf{euf}`$. Stop costs the last two terms of the bound, as on the base page. A channel's randomness is the value of $G$ at one point, so each channel fails with probability $\mathsf{cor}$. There are $2^{18}$ channels from each of $U$ accounts to each of $UJ$ strings, and a union over them bounds Miss. ∎

That last count deserves a number. At $U=J=2^{30}$ the factor of $\mathsf{cor}$ is $2^{108}$, however much work the adversary does. FIPS 203 gives ML-KEM-768 a failure rate of $2^{-164.8}$, a heuristic estimate, which makes the term $2^{-56.8}$. It is $2^{-30.8}$ for ML-KEM-512 and $2^{-66.8}$ for ML-KEM-1024. This bounds the probability that any of the $2^{108}$ possible channels, used or not, has a ciphertext that decapsulates wrongly. It enters only through Miss, so what it risks is a missed payment, and it has no bearing on theft or inflation.

The theorem extends across network upgrades that change only the types of wallet proof and the block proofs, and so keep the timing, the depths, room and the spans. Each upgrade must start a branch with a new name, whose height and types are fixed in advance. Old versions must then become invalid, and validators must keep the old tables. The new proofs must meet the theorem's assumptions, item 12 included: a block proof with too short a nonce, for example, would freeze payments. Lemma B(a) of S3 proves this extension for Theorem A, and uses nothing else that Section 3 changes. Lemma B(b), on upgrades that move the timing, covers only the base ledger: it says nothing of spans, or of the 15 levels of the note tree that number an epoch's blocks.

### Hidden payments

The theorem promises nothing about a thin output that is not covered. We call such an output *hidden*. Its money is not lost for good, because Resync ignores order: the payer need only get a fat output of value 0 mined on the same channel. Even a payer with no files can do so from the seed and the payee's string, by trying the $2^{18}$ channels until one fits.

We would like an honest host never to hide an output, and (a) falls just short of that. It speaks of the root at which the host tested (Cov), while the device's signature fixes no root. Someone who held the witness could prove the same plan on a fork without the first contact. The next lemma shows that the releases alone do not let anyone do this. The reason is that a witness contains $\theta$, the random value behind the plan's name, and a release does not reveal it.

Let $\mathsf{prf}$ be the advantage in telling $h$ from random functions, under up to $T$ uniform 32-byte prefixes.

**Lemma N (no foreign version).** Take the assumptions of Theorem A′, and let the wallet proof have a perfect honest-verifier simulator, the base page's property (Z1). Change the game as follows. Some hosts are honest, and prove their plans with $\text{lent}=0$ themselves, on intents, roots, paths and reads that the adversary supplies. It sees their releases, and not their files, witnesses or requests, nor the devices' log entries for these. Suppose either that $hk$ is hidden, because the game withholds $vr$ and the seed of these hosts' accounts, or that each $fr$ holds 32 uniform unseen bytes, in which case all seeds may be known. The adversary may post any number of chains, and $T$ also covers the wallet proofs that we simulate below, and the shadow keys with which the base page bounds stale digests. Then every version on a valid chain whose plan name is the $a$ of such a plan has a statement that a host released, except with probability

```math
\varepsilon_0+6\,\mathsf{prf}+T^2(2^{2-|d_1|}+2^{-252}).
```

Section 7 has two variants of the ledger, made for the sake of quantum proofs. Against classical attackers, the lemma also holds for the one in which each proof carries its witness encrypted under a key that only its prover knows. It does not cover the one that sends binding commitments, called *pins*, with each proof.

*Proof.* We move to a game in which $B$ is an output of $h$ in the wrong domain, so that any witness for it is a collision.

Every point of $G$ under $hk$ that these plans ask holds an unseen $fr$ or the hidden $hk$, and the bit lent separates them from the points of lent plans. So the plans' randomness is uniform until the adversary asks such a point or two such values repeat, which the term $T^22^{-252}$ covers.

Each release has a witness under its own roots, true or false, so its proof can be simulated, as in hop (3) of Section 5. This costs $\mathsf{prf}$ for the salts. The simulator fails if one of its first digests has been asked before, which costs $`2\,\mathsf{prf}`$ and the term in $d_1$. In the variant with an encrypted witness we also replace the pad on the witness by a uniform one, for another $\mathsf{prf}$.

The tests that host and device make do not depend on $\theta$. The values of $G$ that read it are uniform, the proofs are simulated, and requests and log entries are unseen. So $\theta$ is now read just once, as the prefix of the call that gives $B$. The rest of that call's input may be known. Replace $B$ by a uniform value. Then *plant* it: replace it by $`h^{\mathsf{pl}}(s^{*})`$, for a fresh $`s^{*}`$ and a domain $\mathsf{pl}$ that no relation uses. These two steps cost $`2\,\mathsf{prf}`$.

Select the first version, over all valid chains in the order of posting, that has such an $a$ and a statement that was never released. Its proof is untouched, since the simulator programs $G$ only at released statements. Outside (Sc), its port is the planted $B$. Any witness computes that value in domain $\mathsf{B}$, which is a collision, and Theorem C applies. ∎

[The stateful wallet for the recursive design](../wallets/stateful-light-wallet.md) has to assume a statement of this kind, which it calls (N). Here it is proved, and with Theorem A′(a) it completes the argument of Section 1: under the lemma's hypotheses, unlent plans that obey (Cov) hide nothing, whatever roots the host is given.

So in the lemma's setting, hiding a payment takes a malicious host, a file, witness or request that leaks, a weak $fr$ together with a disclosed $vr$, or a loan. A loan can hide one if it is a deposit that its prover replaces, or if the host wrongly took the first contact to be final.

## 5. Privacy

Suppose that Alice pays Bob three times on one channel. A stranger sees one long part and two short ones, and learns nothing from them but their lengths. Someone who holds Bob's address also recognizes the label on the first, but cannot pick out the repeats. Bob links all three. Now Alice restores an old backup and uses number 1 again. Everyone sees one tag appear twice, but the amounts and texts stay hidden, because each pad depends on its plan's name.

We make this precise as in Section 5 of the base page. A *leak* lists what may be learned, and a simulator Sim must imitate the honest wallets' bytes from the leak alone. To cover every accident to the files at once, we let the attacker supply whatever the files would have held.

### The game

An environment $\mathcal{Z}$ chooses every move and sees every answer. It plays payers, payees, corrupt accounts, relays, miners and the transparent pool, whose signers see only releases. An honest account uses its own device. A *tip* is the last block of a valid posted chain, and a *symbol* is a stand-in for a plan or a secret that can only be tested for equality. Where a role under $vr$ reads $par$, "account" means the account together with that $par$.

An intent fixes $n$, the $par$ of the change, the inputs, the outputs (each a string, $z$, $\zeta$, $\tau$, $v$ and a text), each filler's $\iota$, the post, lent, $vbal$, the expiry, the transparent part, $w$, $cap$ and $`l_{\mathrm{max}}`$. It may name an honest payee by account and $u$, and the game then fills in the string without showing it. A string that $\mathcal{Z}$ writes counts as an honest address's if it has the same bytes. The only keys that a post may hold are $(K,u)$ that some tip lists for its account under the $par$ of the change, named by symbol.

| Move | What it does |
|-|-|
| Post | Posts a block, once and after its parent |
| Plan | Takes an intent, a branch, a build and $fr$. Answers whether Approve accepts and the inputs are distinct notes of the account, each *once credited* on some tip. The plan's randomness, orders and fillers, with uniform $ow$ and bytes, come from $ck_0$ |
| Release | Takes $l$, a fee, a build, $fr$ and $tr$, and proves a plan on a tip, with canonical paths, reads and idle values. Tests only $l$, the fee, that the build has a type for the plan's branch, $n$ and $l$, and clauses 1 and 2 |
| Job | Lends a plan to an outside prover, the *borrower*, after the same tests. Discloses the signed data, the parts and the witness, less $k$, the paths and the reads |
| Scan | Runs Resync on a tip. Answers each credit's $u$, $v$, text, key, $\tau$, listing leaf, liveness and seal, with handles and keys as symbols |
| Show; View; Pak | Disclose an address's string; its $dk$; its $(ak,nk)$ |
| File | Discloses a row of an address registry: $pk$, $ek$ and the labels, under a name and a pad keyed by $sa$ |
| List; Tell | Disclose $nf_f$; $(pk,v,rcm)$, of a note once credited. Tell also takes outputs that were released or lent |
| Peek | Answers List's nullifier, a head, $fp$, File's row, or a random value under $hk$ in a role of its own. Or says whether a label, the four bytes of part 0, a check under a named address, channel or listed key, or the payer's whole rebuild of $\Gamma$ fits at a leaf of a tip, with the value and text if the rebuild does |

Two numbers of one channel can have the same 6-byte tag, so Scan's $\tau$ is the least number whose tag is the head. The listing leaf is the first leaf of the tip's chain that lists the key.

Peek is there for light wallets, which compute things that they never publish, such as the tags that they are about to look up. It normally tells Sim nothing, and this will let us treat a whole wallet as part of $\mathcal{Z}$.

Disclosure is *static*. Each $rcm$, $nk$, $bl$, $dk$, $sa$, account key and plan is *marked* open or closed at its first use, and an address's keys when its account is first named. Show, View, Pak, Tell and Job give only open values, and no move gives a seed, $vr$, $ok$, $hk$ or $og$. The marks obey these rules.

- $\mathcal{Z}$'s own randomness is open, and $ek$ has the mark of its $sa$. An open $dk$ needs an open $sa$.
- An open plan needs open $rcm$ and $bl$ on all its inputs, and an open $bl$ needs an open $nk$ and account. An $ow$ is open if its $rcm$ or its plan is, and $kx$ is closed if $nk$ or $rcm$ is. The values $\theta$ and $s$ have their plan's mark.
- An honest payer's channel is open exactly when the string is not an honest one or its $dk$ is open. Then $K$, $rcm$ and the text are open too.
- A trial's $K$ is closed exactly when its $ct$ is that of a closed channel to this address. Under the $K$ of a closed channel, $rcm$ has a mark of its own at the $(a,j,pt)$ of a plan's output on that channel. Under a closed $K$ it is closed everywhere else.
- Each change note has its own symbol and marks. Change trials on any other $r$ or $\eta$ are closed.

### The leak

Sim receives the leak $L'$ at each move that passes its tests, other than Post, Plan, Scan and Peek. A plan, output or symbol is *told* once it is in $L'$. Bold marks the main items that the base page's leak lacks.

- *Numbers:* the branch, $n$, $vbal$, the expiry, the transparent part, the fee, $l$, the roots and **the lengths of the parts**.
- *Symbols:* that of the plan (account, branch, build, filled intent, $fr$), and that of the release (plan, $l$, roots, fee, build, $fr$, and $tr$ if there is a dummy). A slot has the symbol of $(o,f)$, or for a dummy of (plan, slot, $tr$, $f$). **Each head has a symbol**: (address, $z$) for a label, $(\Gamma,\tau)$ for a tag, and (account, $\iota$) for a filler. Show, View, Pak, Tell and List give the symbols of what they disclose. File gives the address if $sa$ is open, and otherwise a symbol of the row.
- *Open values:* an address comes with its marks, with its account if $bl$ is open, and with $par$ and the symbols of its labels if $sa$ is. **A fat part gives its address, $z$ and $\Gamma$ exactly when $sa$ is open. A payee's part gives $\Gamma$ with its string, $\tau$ and the text when $\Gamma$ is open.** Tell gives the note, as does an output with open $rcm$. An input or a List gives the note and $f$ exactly when $nk$ and $rcm$ are open. An open plan gives $tr$, the build, $w$, $cap$, $`l_{\mathrm{max}}`$ and its values by index.

An address is *shown* once the leak has given its symbol. It is *payable* by the attacker if it is shown and its $sa$ is open.

### The ideal world

A functionality $\mathcal{F}'$ keeps the honest users' books, and Sim answers $\mathcal{Z}$'s queries to $G$ and $G'$. So that it can answer Peek silently, $\mathcal{F}'$ also holds Sim's randomness, as uniform functions $\Xi$ of symbols. These include the role of $G$ that gives $sa$, which Sim may ask anywhere and does not program. They also include the *maps* behind checks: for each account a function of $`[a]_{12}`$, which gives the four bytes of part 0, and for each closed $sa$ or $K$ a function of $`([a]_8,\text{head},j)`$. Apart from the role for $sa$, Sim may read $\Xi$ only at symbols in the leak. A payable address's symbol gives its KEM key pair, so Sim can decapsulate there even if $dk$ is closed. Once Sim has drawn a plan's $a$, it is given the four bytes, and the check of each filler and of each part under a closed key, without the index. So all that Sim gets besides the leak is values of uniform functions. A label is such a value, and $\mathcal{F}'$ recognizes one by looking it up among those told or peeked. The one exception to the silence is that $\mathcal{F}'$ shows an address before it reads its open $sa$. Sim *registers* with $\mathcal{F}'$ the bytes that it computes for each string, $a$, open $rcm$ and open $K$.

For each posted block, Sim reports its validity, its fees and a kind for each version: (a) the statement of an earlier Release; (b) the $m$ of a told open plan, within its $cap$ and $`l_{\mathrm{max}}`$; (t) a *twin*, with the $a$ of such a plan but another $m$; or (c) foreign. Twins exist because no input ties a deposit to a signature key. Its borrower can sign it again, with other outputs, under a key of its own.

$\mathcal{F}'$ heeds a block only if it and its ancestors are reported valid. It marks the inputs of kinds (a) and (b) spent, with the block's epoch. It ends the run if one was spent already, or if a chain has two versions of one plan. It also does so at a twin, unless the plan is a deposit and the twin keeps its $n$, its $id\ne 0$ and its bounds on fee and anchor.

An *honest output* is a plan's change or its output to an honest address. It counts in kinds (a) and (b), and in a twin if Sim reports it kept. On each tip, $\mathcal{F}'$ credits honest change and fat outputs, and an honest thin output exactly when its key is listed there. It also credits what Sim reports, with note, text and $K$, for a payable address at any leaf, old or new. For an open $K$ that only a post lists, it runs Sim's trial itself. Fat credits list their keys, and credited change the keys in its plan's post. Closed keys are listed by their channel's symbol and open ones as bytes.

$\mathcal{F}'$ records a note as a *tuple* (address, $rcm$, $v$, $a$, $j$), in which $a$ and an open $rcm$ are bytes and a closed $rcm$ is the symbol of its output. It refuses a tuple that occurs twice on a chain, and a $cm$ that already has another tuple, counting fillers and honest thin outputs that are not listed. Outputs to $\mathcal{Z}$'s strings have no tuple until Sim reports one.

### The theorem

We take the assumptions of Theorem A′, honest-verifier simulation of the wallet proof, and $\mathsf{prf}$ as in Lemma N. The KEM enters through $\mathsf{cor}$ and three more quantities.

- $\mathsf{cca}$ is its IND-CCA advantage, times the number of keys, times the number of channels. [Almeida et al.](https://eprint.iacr.org/2024/843) give a machine-checked IND-CCA proof for ML-KEM.
- $\mathsf{sm}$ is the largest probability of any one $ct$, under any key that passes the public test.
- $\mathsf{km}$ is the largest probability of any one $ek$, on uniform randomness.

Let $N_p$ bound the parts posted on all forks, and $N_a$ the plans or labels of one account. Let $N_c$ bound all plans, posted parts, and keys and channels named in any move, together. Accounts times formats number at most $2^{32}$. The work $T$ covers a check for each of these on every part, planned or posted, and on every string that $\mathcal{Z}$ writes. It also covers $2^{16}$ tags per key, and simulated proofs and shadow keys as in Lemma N.

**Theorem B′ (privacy).** There is one Sim such that every $\mathcal{Z}$ tells the real world from the ideal one with advantage at most $\Delta'+\varepsilon'$, where

```math
\Delta'=7\,\mathsf{prf}+\mathsf{cca}+N_c^2(\mathsf{cor}+\mathsf{sm})+N_cN_a2^{-90}+N_c2^{-64}+T/W'+T^22^{-252},
```

```math
\varepsilon'=\varepsilon_0+U\,\mathsf{euf}+2\,\mathsf{prf}+5T/W^{*}+6T/W'+T^2(2^{2-|d_1|}+2^{-254})+TN_c\,\mathsf{km}+N_p2^{-56}.
```

The same sum bounds the probability that the real world meets one of the halts defined in the proof. Up to the first stop, $\mathcal{F}'$ and Sim make only calls that the last game of the proof makes, so they run within time $T$.

The 56-bit and 90-bit terms are the price of a short memo. The first is for guessing a 7-byte encrypted value, and the second for guessing or repeating a 12-byte $r$ or $\xi$. One full chain has $2^{38}$ parts. With $N_p=N_c=2^{38}$, which leaves out forks and Peeks, and with $N_a=2^{32}$, the two terms are $2^{-18}$ and $2^{-20}$. The term $N_c2^{-64}$, for a label that fits one of $2^{32}$ accounts by chance, is $2^{-26}$. The bound is vacuous from $2^{56}$ parts, or from $2^{45}$ plans of one account, well short of the $2^{64}$ messages that a key may sign. The game caps $N_p$ and $N_c$ only through $T$: $\mathcal{Z}$ makes every move, item 12 grants every block its mining work, and a part counts once posted, in a valid block or not. So the level that Section 2 gives for Theorems B′ and B″ needs a cap on them from outside the game.

At $N_c=2^{38}$, the term $N_c^2\,\mathsf{cor}$ is only $2^{-88.8}$ for ML-KEM-768. If its hashes are ideal, [a count of loads](../../code/systems/flat-ledger-memos/bounds.py) gives $\mathsf{sm}\le 2^{-245}$, since the ciphertext is injective in the 32-byte message for fixed randomness, and $\mathsf{km}\le 2^{-249}$, since $ek$ holds a 32-byte hash of its seed. The factor in $\mathsf{cca}$, keys times channels, weighs more: it can reach $N_c^2/4=2^{74}$. The standard reduction to the underlying lattice scheme pays the failure rate at each hash query, as in Theorem 3.1 of [Hofheinz, Hövelmanns and Kiltz](https://eprint.iacr.org/2017/604). For one ML-KEM-768 key and $q$ queries, Theorem 6 of Almeida et al. has a term $(6q+14)\delta$, where $\delta$ bounds that rate on a message that the attacker picks, and 8 times the Module-LWE advantage. Their advantage is a distance from 1/2 and ours a difference of probabilities, which doubles both. Multiplied also by $2^{74}$, and with $\delta$ at FIPS 203's average rate, the first term reaches 1/2 at $q=2^{86.2}$, and the factor 8 becomes $2^{78}$.

### What an observer learns

To compare two users, split $\mathcal{Z}$ into a user, who drives the wallets, and a viewer, each with its own randomness.

**Corollary 1 (two users).** Suppose that two users give the same joint distribution to their leaks, the values of $\Xi$ that Sim reads or is given, the answers and all else that they pass on, their posted blocks, their transparent signatures and the oracles. Suppose that this holds under every report of Sim and all that the viewer sends or posts, as long as $\mathcal{F}'$ neither ends the run nor refuses a tuple. Then the viewer tells them apart with advantage at most $2(\Delta'+\varepsilon')$.

A value of $\Xi$ is uniform, given all that came before, if it was not read for an earlier leak, Scan, Peek or query to $G$. Numbers and open values aside, releases of two plans share a symbol only if they spend one note and show a common epoch, or repeat (address, $z$) or $(\Gamma,\tau)$, or repeat $\iota$ in one account. They share an entry of a map only if they repeat $`[a]_{12}`$ in one account, or $`[a]_8`$, $j$ and the head under one key.

*Proof.* Sim's bytes and reports are a function of the leak, those values, the blocks and the oracles. So we can couple the two ideal worlds move by move, with equal views until $\mathcal{F}'$ ends the run or refuses in one of them. By Lemmas P2 and P3 it does so only at a stop of the last game. The proof of Theorem B′ bounds the probability of an output bit in the first real world by $\Delta'+\varepsilon'$ plus the probability that the first ideal world gives it with no stop. In that case the second ideal world gives the bit or stops, which has at most $\Delta'+\varepsilon'$ more than the bit's probability in the second real world. The other claims are read off $L'$ and the inputs of the maps. ∎

This answers our question about lost files. They can make a wallet repeat $u$, $z$, $\zeta$, $\tau$, $\iota$, $fr$ or a spent input. That shows only equal heads or addresses, equal plans, a spent nullifier or, to the address's holders, equal ciphertexts. Values, texts, keys and change stay closed. One effect reaches back in time: an address that is handed out a second time may have to count as having had an open $sa$ from its first use.

With intact files, we can compare with the seven *lines of leak* in Section 5 of the base page. Lines 1 to 3 stay: retries are linked for 4 to 32 days, a payment's shape shows, and a release can be recognized on chain. A fork that merely moves payments between blocks below the anchor now invalidates a release. In line 4, a borrower still sees the account, the parts, the signature, and later spends and signatures of an unmined loan's inputs, and it can make twins. But the $nk$ and $bl$ that it learns now reach only one address or one change note, and tracing there takes the string, $dk$ or a Tell. In line 5, a late retry is still a new plan; the expiry shows, and a closed plan's $`l_{\mathrm{max}}`$ does not. Line 6 shrinks: change no longer shares an address, and a reused address shows only through its labels, while a repeated $fr$ still shows equal intents. Line 7, replayed memos, disappears on closed channels, apart from twins. These lines describe consequences of $L'$ and of Sim's powers, which alone define the leak.

### Proof of Theorem B′: stops and hops

We follow the base page. Five hops lead from the real world to a last game $\mathsf{L}$. A game ends at the first *stop* that it tests. There are six *halts*, tested in every game, whose probability in $\mathsf{L}$ is at most $\varepsilon'$, and four *events*, which are paid out of $\Delta'$. The real world gives an output bit with at most the probability that game 0, the real world with the stops tested, gives that bit or stops. Each hop lowers this probability by at most its cost. Adding a stop does not lower it, and a stop is paid for when we cease to test it, or else in $\mathsf{L}$. Lemmas P1 to P6 show that $\mathsf{L}$ is the ideal world until it stops, in the manner of Theorem II of [the page on this step](../zero-knowledge/privacy-theorem-last-step.md).

**The halts.** Before each answer, a game runs Resync on all tips under all named keys, and tests the stops afresh on all that has been named, written or posted. It fixes the kind of each version when its block is posted. Some values that it evaluates are *terms*, which no foreign version should show. They are $y_f(o)$ for $o$ once credited, $B$ and the dummies' $y_f$ of closed plans, and each $cm$ under a closed $ow$, in trials and rebuilds too. An output's *own position* is its $(a,j,pt,cm)$ in a version of kind (a), (b) or (t). A *planted* $ow$ is an open $ow$ of a filler or under a closed $rcm$; the name anticipates hop (5).

- *Stray.* On a valid chain, a version not of kind (a) shows a term or its name, other than an open plan's inputs under its $m$. Or it has the $m$ of a plan and departs from it, or the plan lists an input that is not a leaf under the version's $rt_l$. Or a twin fails one of the conditions that $\mathcal{F}'$ puts on twins, or its $`cm'_0`$ is not the plan's change at the twin's fee. Or a $cm$, the $a$ of a plan or the spend of a note once credited repeats.
- *Match* (the base page's Meet). A term or its name equals a $cm$, $y_f$, $B$ or name that belongs to another symbol, or to a trial or rebuild on other inputs. Or a planted $ow$ equals the open $ow$ of another output of a plan, or the open $ow$ of a trial or rebuild whose $rcm$ is not that output's.
- *Collision.* Take the calls of $h$ that read no closed key, other than those inside the proofs of closed plans and those in the domain $\mathsf{pl}$ of hop (5). All games make these. Two of them on distinct inputs agree on $\omega$ bytes, or on 254 bits in a domain of (Sc).
- *Stale.* In a new release of a closed plan, a first digest has been asked before, or equals that of an earlier try.
- *Guess.* A change trial passes on the $\eta$ of a told plan of that account, at an $a$ other than the plan's. Or a plan's part on a closed channel is posted beside its $a$ and $j$ before the plan is told.
- *Blind.* A tip posted before an address with open $sa$ was shown credits it, other than at an honest output's own position. Or a tip credits an address with closed $sa$ under an open $K$. Or a string that $\mathcal{Z}$ writes, in a Plan that passes or a Peek, holds an unshown $pk$. Or $G$ has been asked for the $sa$ of a closed named $ek$, by $\mathcal{Z}$, or by the game for another address or for a string that $\mathcal{Z}$ wrote.

**The events.**

- *Repeat.* Two distinct plans of one account have the same $r$, or two distinct named labels of it the same $\xi$. Or a posted label decrypts under an account to a $(u,z)$ whose label was neither told nor peeked at the Post. Or a posted part 0 whose four bytes fit an account has the $r$ of a plan of that account that was not told at the Post. Or two open $\theta$, $nk$ or $rcm$, two nonces $\nu$ of clause 5, two values of $h^{\mathsf{nk}}$ or two $dg$, drawn by honest parties at distinct indices, agree.
- *Miss.* Decaps returns a wrong key on a named channel from an honest account to an honest address. For a closed $dk$ this is read only at hop (2).
- *Seen,* from hop (2) on. Each closed $dk$ has a *list* of the $(ct,K')$ of the closed channels named to it. Two of these have the same $ct$, or a fat trial unmasks one in a part that was posted before a fat output on that channel was told.
- *Drop,* up to hop (2). Two calls of $h$ that the game makes on distinct inputs agree on the 254 bits that are free in a name.

From hop (2) on, these tests read values computed under closed keys. They read a closed $dk$ only through Decaps on ciphertexts outside its list, and no other closed key but $ek$. In particular the second arm of Match reads only open $ow$. A closed $ow$ is watched through its $cm$, which is a term.

**Hop (1): uniform randomness.** The values of $G$ under seeds, $vr$, $hk$, $og$, $ck_0$, $ck_1$ and the tapes' keys become uniform. This changes nothing unless a query holds such a key or two random values of 32 bytes agree, for which we pay here. Each closed $sa$ becomes uniform too, until the last arm of Blind, and every later reduction holds $ek$ to test for it. The roles behind labels, the four bytes and Peek's random values, and those that read $r$ or $\iota$, keep their inputs as indices. The others are indexed by symbol. Before a stop, equal symbols mean equal inputs of $G$ and conversely. A note is named by its $cm$, and a handle or a key by its origin, since two origins would be a Drop. A string that $\mathcal{Z}$ writes and that equals an honest one is payable, by Blind, and so is registered. Roots fix canonical paths and reads. A seal's pad is read once, so seals are now uniform. The game reads a seal's contents only at a credit, and takes them from the plan, so the $sa$ and $K$ in it are not read as bytes. Each $\eta$ is new, because $r$ is. Plan's answer comes from Approve's tests of numbers, formats and $ek$. The moves' tests imply a witness, so we drop the host's tests of the relation and of its proof, and keep the cap on nonces. A release that runs out of nonces fails alike in all games, and counts as told.

**Hop (2): the KEM.** A ciphertext meets only the key that its label names. At each closed $dk$, payers, rebuilds and trials now take $(ct,K')$ from the list. This changes nothing outside Miss and Seen, and we pay here for Miss at closed keys. We then replace the $K'$ in the lists by uniform values, one at a time ($\mathsf{cca}$). For the $j$th closed channel, the reduction guesses the key, enters its challenge in the list when the channel is named, and passes all other ciphertexts to Decaps. It holds the challenge from the start, and gives up if a trial meets it before the naming, up to which nothing has read its key. With a right guess the game would then stop at the naming, by Seen, whichever $K'$ it has.

Last, at the own position of an output $j>0$ to an honest address, we drop all fat and thin trials but the one under that address and the channel's key. A dropped trial that passed would agree in $cm$ with the payer's own calls. Outside Drop it would then agree in $ow$, $rcm$, $pk$ and $K$, and so in the address, by Repeat, and in $K'$ and $dg$ if it is fat. We now stop testing Drop, and pay $T/W'$ for it.

**Hop (3): proofs.** We simulate the proofs of closed plans from their statements and ports, by Lemma 7 of [the ledger theorem's page](ledger-theorem-no-oracle.md), at one $\mathsf{prf}$ for the salts.

**Hop (4): keyed hashes.** Closed keys are now read only as prefixes of $h$, so we replace $h$ under each closed key $y$ by a random function $`\mathrm{RF}_y`$. Keys derive from keys, which takes five layers, at one $\mathsf{prf}$ each.

1. $ok$, the replaced $K'$, each closed $sa$, and the witness's key if it is encrypted. No witness holds another key of this layer. Each label beside a closed channel's $ct$ now has its own uniform $K$.
2. Each closed $K$, which makes its tags, checks, pads and $rcm$ uniform. Posts and intents hold it only by symbol.
3. Closed $\theta$, $bl$, $nk$, $rcm$ and $s$. The witnesses of open plans hold none of these. Under a closed $\theta$ the running hash in $B$ drops out, and with it any closed $ow_0$.
4. Closed $ow$ and $kx$.
5. The $k$ of a release of a closed plan, if each real input has a closed $kx$ or $bl$. Each encryption of $k$ then has a pad under such a key at a new point $(\nu,i)$, so it is a uniform value, as a dummy's is, and $k$ is read only as a prefix. A closed deposit meets the condition.

In every other release $k$ stays open, and $h$ under it is the true one. The plan is open or has an input with open $kx$ and $bl$. So either the leak gives such an input's note, address and account, or the plan is an open deposit and signs under a throwaway key. In both cases Sim draws the signature key and $k$, signs $m$ and computes clause 5's ports.

**Hop (5): planting.** As in Lemma N, each uniform term, each $ak$ under a closed $bl$ and each planted $ow$ becomes $`h^{\mathsf{pl}}(s^{*})`$, cut to its length, for a uniform 32-byte $`s^{*}`$ of its own. This is the seventh $\mathsf{prf}$.

### Proof of Theorem B′: the last game is the ideal world

The uniform values of $\mathsf{L}$ are its *cells*. A map *val* from symbols to bytes joins the two worlds. In the table, "the call" is the computation of Sections 2 and 3, "a key" now only indexes a random function, and $\pi$ is a plan and $\rho$ a release.

| Value | If open | If closed | Cells are indexed by |
|-|-|-|-|
| $vk$, $\sigma$ | key generation and signing on a cell | not read | account, or $\pi$ for a throwaway key |
| $dk$, $ek$, $sa$, by the mark of $sa$ | key generation on a cell, then $G$ | $sa$ is a key; only failing trials read $dk$ and $ek$ | address |
| label; four bytes | a cell; from the map | the same | (address, $z$); the map's input |
| $fp$, File's row | the call | a cell | address |
| $ak$; $h^{\mathsf{nk}}(nk,pid)$ | the call | planted; a cell | address, or $\pi$ for change |
| $ct$, by the mark of $sa$ | Encaps on a cell | masked | $\Gamma$ |
| $K$, tag | the call | a key; a cell | $\Gamma$; $(\Gamma,\tau)$ |
| check | the call | from the map | the map's input |
| $bd$; masked $ct$ | the call | a cell | $(\pi,j)$ |
| filler's part | head, check and rest are cells | the same | (account, $\iota$); $(\pi,j)$ |
| $r$, masked $w$, seal | cells | the same | $\pi$ |
| $rcm$ | the call on an open channel, else a cell | a key | $(\pi,j)$ |
| $ow$ | the call, or planted | a key | $(\pi,j)$ |
| $cm$ | the call | planted | $(\pi,j)$, or $(\pi,0,fee)$ |
| $y_f$ | the call | planted | $(o,f)$, or $(\pi,\text{slot},tr)$ and, if closed, $f$ |
| $B$ | the call | planted | $\pi$ |
| $k$, clause 5's ports | the calls, with a cell for each input whose $kx$ or $bl$ is closed | cells | $\rho$ |
| proof | by the build, on a tape of cells | simulated | $\rho$ |

$\mathcal{F}'$ holds all symbols, marks and cells, so it can evaluate val anywhere. Sim writes val at each leak, and answers $G$ from a random function overlaid with the points of the simulated proofs. At a Post it validates the block and recognizes the kinds by statement, $m$ and $a$. In a twin it reports as kept part 0 if it is the plan's, and each output $j>0$ whose part and $cm$ are the plan's. Then it runs *Sim's trial*: the fat and thin trials of Resync under the payable addresses and the open keys listed by fat credits. This trial skips the ciphertexts of told closed channels at their own addresses. At the own position of a told output it runs only if the output is to a string of $\mathcal{Z}$, or under the output's own open key.

The *invariant* is that the two worlds have the same blocks, kinds, overlay, symbols, marks and flags (told, shown), and that told, registered and peeked bytes are val. On each tip they have the same credits (leaf, tuple, text, key) and lists of keys. For each $o$ once credited, $nf_f(o)\in F_f$ exactly when $o$ is marked spent in epoch $f$ on that chain. The invariant and the lemmas are read before the first stop, so "by Match" means that Match has not occurred.

**Lemma P1 (common randomness).** The ideal world can run on the tables of $\mathsf{L}$ with $\Xi$ uniform, and no pair (key, input) serves two symbols.

*Proof.* The maps and the role for $sa$ are the same functions in both worlds. Every other cell of $\Xi$ takes the entry of $\mathsf{L}$ at its pair, plus the plaintext if the entry is a pad, or a fresh value if another symbol has used the pair. The pair is fixed by the ideal world's past, and so is the plaintext, except for a $ct$ under a closed $sa$, which is independent of the entry. The ideal world has not read the entry, even if a failing trial of $\mathsf{L}$ has. So the cell is uniform. The keys take these inputs, besides those of failing trials.

| Key | Inputs |
|-|-|
| $vr$ | each $(u,z)$ and its $\xi$, each $r$ and $\iota$, and its map |
| $ok$ | each $a\Vert r$ and $\eta$ |
| $K'$ | each $dg$ |
| $sa$ | the string, the row's two calls, each (label, $ct$), each $(a,j)$ for masks, and its map |
| $K$ | the tags' call, each $(a,j)$ for pads, each $`(a,\lambda_j,j)`$, and its map |
| $\theta$, $k$ | one |
| $bl$; $nk$; $rcm$ | $kd$; $pid$; $pk$; and each $(\nu,i)$ for $bl$, each $c$ for the other two |
| $kx$; $s$; $ow$ | each $(c,f)$ and $(\nu,i)$; each $f$; each $(a,j,v)$ |

Plans differ in $a$ by Lemma P2, and tuples in $c$ by Lemma P3. Each $r$, $\xi$, $\eta$, $\nu$ and $dg$ is new by Repeat and Collision, and channels to one closed $dk$ differ in $ct$ by Seen. ∎

**Lemma P2 (plans).** Distinct plans differ in $a$. A valid version with the $a$ of a plan $\pi$ that was told at its Post is of kind (a), (b) or (t) for $\pi$. In kinds (a) and (b) it has the parts, outputs and change of $\pi$, the nullifiers of its real inputs, and those inputs under $rt_l$. No valid version has the $m$ of an untold plan, and $\mathcal{F}'$ ends no run at a plan, a twin or a spend.

*Proof.* The names differ by Match if either plan is closed, and by Repeat and Collision if both are open. If $\pi$ is closed, $a$ is the name of a term, so by Stray the version is of kind (a), and it is a release of $\pi$. If $\pi$ is open, a version with its $m$ keeps to its bounds by Stray, and any other is a twin. By Collision $m$ fixes the parts and signed outputs. The rest is the statement and Release's tests in kind (a), since equal roots mean equal trees, and Stray in kind (b). The $m$ of an untold plan would fix its part 0, which is a Repeat. Each ground for ending the run is an arm of Stray.

A version that shows the $a$ of an open plan before the plan is told is of kind (c) for good. It holds neither the plan's part 0 (Repeat) nor its parts on closed channels (Guess), and tuples hold $a$ as bytes, so telling the plan later changes nothing. ∎

**Lemma P3 (tuples).** The $cm$ of a credit is val of its tuple. All credits, fillers and unlisted thin outputs with one $cm$, on any tips, have one tuple, and distinct tuples have distinct $cm$. So $\mathcal{F}'$ refuses nothing.

*Proof.* Take two of them with one $cm$. If either has a closed $ow$, the $cm$ is a term, and a second symbol is excluded by Match in kind (a) and by Stray otherwise. If both are open, they agree in $ow$, $a$, $j$ and $v$ by Collision. A planted $ow$ belongs to one output by the second arm of Match, and the other party has that output's $rcm$; a filler has none, so no trial passes there. Two true calls agree in $rcm$ and $pk$ by Collision, and so in the address by Repeat and Collision. A tuple that occurs twice on a chain repeats its $cm$, which is a Stray. ∎

**Lemma P4 (trials).** On each tip, Resync in $\mathsf{L}$ makes the credits and lists the keys that $\mathcal{F}'$ does. An address for which an open $K$ is listed is payable.

*Proof.* One observation does most of the work. Suppose that a trial arrives at a closed $rcm$ that belongs to no plan's output. Then its $ow$ is closed, and a $cm$ that fitted would be a term, against Match in kind (a) and Stray otherwise. So the trial fails.

*Change.* An $\eta$ of no plan of the account gives such an $rcm$. A plan's $\eta$ fixes $r$, $w$ and the seal by Collision. The plan is told by Repeat, and a pass is at its $a$ by Guess. Then the whole part is the plan's, and Lemma P2 gives the kind. In kinds (a) and (b) the trial passes. In a twin with the plan's part 0 it passes too, since by Stray $`cm'_0`$ is the plan's change, and Sim reports it kept.

*Fat.* At an honest output's own position the label decrypts, the check fits and the mask comes off. The key comes from the table or, outside Miss, from Decaps, and the trial passes. Other keys were dropped there. $\mathcal{F}'$ credits the output, and it lists $\Gamma$ or the registered $K$. If $sa$ is open, as it is on an open channel, the leak has shown the address.

Elsewhere, let $K$ be closed. If $(a,j,pt)$ is that of a plan's output on this channel, the plan was told at the Post by Guess, and by Lemma P2 the version is a twin with another $cm$, so the trial fails. Otherwise the observation applies. Sim finds nothing either: by Seen it skips this $ct$, if it tries the address at all. Now let $K$ be open. By Blind a pass needs an address that was payable at the Post. Sim holds its key pair and string and makes the same calls, except at a filler, where no trial passes (Lemma P3).

*Thin.* So far the two worlds agree on change and fat credits, and so on the keys listed by these and by posts. A closed key is listed only as some $\Gamma$. It passes at the own positions of outputs on $\Gamma$, where the tag is one of the $2^{16}$ and the check fits, and nowhere else, as in the fat case. This is the rule of $\mathcal{F}'$. An open key in a post was listed on an earlier tip, so by induction its address is payable. At an honest output's own position only its own key is tried, and $\mathcal{F}'$ compares that key as bytes. Elsewhere Sim, or $\mathcal{F}'$ for a key that only a post lists, makes the same calls. All passes at one leaf under open keys have one $(K,u)$, by Lemma P3 and Collision, and so one text. ∎

**Lemma P5 (nullifiers).** Let $o$ be once credited. On every valid chain, $nf_f(o)$ enters $F_f$ exactly when a version of kind (a) or (b) with input $o$ is mined in epoch $f$. On a tip that credits it, $o$ is live exactly when it has no spent mark.

*Proof.* All $y_f(o)$ are terms, and the halts are tested again at each move, on all chains. By Stray a version of kind (t) or (c) shows none of their names, and one of kind (b) shows them only at the input $o$. The exception in Stray covers kind (b) alone, since by Lemma P2 no valid version has the $m$ of an untold plan. By Match a version of kind (a) shows only the names of its own symbols. By Lemma P2 a version of kind (a) or (b) with input $o$ shows $`nf_{e+d}(o)`$ as its $nf^d$, so it files the name of its block's epoch. It does so after the leaf of $o$, which lies under its root and does not repeat. ∎

**Lemma P6 (the leak suffices).** Sim can compute val of all that is told.

*Proof.* Go through the table. Closed cells depend only on symbols, $j$, the fee and lengths, and a part's length gives its kind. A filler and a thin part on a closed channel are written alike: a cell at the head's symbol, the check that Sim is given, and a cell at $(\pi,j)$. A fat part with closed $sa$ is a label, a check and cells. With open $sa$ the leak gives the address and $\Gamma$, so Sim encapsulates, masks and checks. This is where the mask is needed: with $sa$ closed, the leak does not say whether a $ct$ repeats, and a KEM's key privacy covers only fresh encapsulations. An open channel brings its string, $\tau$, the text and the note.

An open $rcm$ brings the note, with its address and marks, and the account if $bl$ is open. An open nullifier brings $o$ and $f$, where $a$ and $rcm$ are bytes. An open plan's real inputs are all of this kind, with open $bl$, which gives $vk$; a deposit has a throwaway key. The plan also brings $tr$, the build, $w$, $cap$, $`l_{\mathrm{max}}`$ and the values, and each $ow_j$ is a call or planted. Sim reads the leaves' epochs, the paths and the reads off a tip with the told roots. With $k$ and $\sigma$ as after hop (4), it has the whole witness. ∎

Each move now keeps the invariant and gets the same answer in both worlds.

- **Queries** to $G$ and $G'$ agree. Releases are told when they are made, and outside Stale hop (3) can set their points.
- **Plan** tests numbers, formats and each $ek$, which an honest key passes. Its inputs are named by past credits, and are distinct as tuples exactly when they are as commitments (Lemma P3). Its post names keys from the common lists.
- **Release and Job.** $\mathcal{F}'$ tests clause 1 on the $cm$ that it keeps for each input, and clause 2 on its spent marks (Lemma P5). The bytes agree by Lemma P6.
- **Post** runs the same validator, and Lemmas P2 to P5 apply.
- **Scan** answers from the invariant. The seal is the plan's, and $\mathcal{F}'$ finds $\tau$ from val of the tags.
- **Show, View, Pak, File, List and Tell** agree by Lemma P6.
- **Peek.** Values are val, and stay so if they are told later. By Repeat, a posted label decrypts exactly when it is one that was told or peeked. The four bytes and checks under closed keys are read from the common maps. Under an open $sa$ or channel $\mathcal{F}'$ makes the calls itself, after showing the address; every game sets that flag at the same move. A rebuild of a closed $\Gamma$ takes the kind of the part that it tests. It passes exactly at the own positions of outputs on $\Gamma$, fat or thin, by the arguments for a closed key in the proof of Lemma P4, and $\mathcal{F}'$ has these in its books.

### Proof of Theorem B′: the probability of a stop

By the last section, a first stop of $\mathsf{L}$ has the same probability in a run that takes its answers from the ideal world and tests the stops on the side. That run reads no cell outside $\Xi$, which gives the independence that we use below.

**Events.** For any $`[a]_{12}`$, sixty of the $2^{32}$ accounts share their four bytes with probability at most $2^{32}/60!<2^{-240}$, so outside $T2^{-240}$ the four bytes of a part 0 fit at most 59 accounts. A posted part 0 is then a guess at no more than $59N_a$ untold values $r$. Plans give at most $N_cN_a/2$ pairs within accounts, and the four labels of each key $2N_cN_a$. These counts sum to less than $64N_cN_a$, at $2^{-96}$ each. A posted label that was not given out must match an unread $\xi$, at $2^{-96}$ for each of $2^{32}$ accounts. For Miss, pair the $i$th named key with the $j$th named channel, whose randomness is fresh. There are at most $N_c^2/2$ pairs with $i+j\le N_c$, once for closed keys at hop (2) and once for open keys in $\mathsf{L}$. For Seen, a ciphertext is independent of the run until a fat output on its channel is told, and meets at most $N_c$ parts and other ciphertexts, at $\mathsf{sm}$ each. The term in $T^2$ allows 16 units of $T^22^{-256}$. A query that holds a hidden key costs 1, two equal keys 0.5, repeats among at most $2T$ random values 2, the rest of Repeat under 3, and $T2^{-240}$ costs 1, because $T\ge 2^{16}$.

**Stale, Match and Collision** are bounded as on the base page. In $\mathsf{L}$, Match compares only outputs of $h$, so it is a collision of clear calls or a repeated $`s^{*}`$.

**Guess.** In the first arm, a closed $ow_0$ makes the $cm$ a term. Among the told plans with open $ow_0$, at most one fits the version's $`cm'_0`$, by Collision, Match and Repeat. Its $w$ must come out of seven bytes under the pad at $a\Vert r$, which is no told plan's pair and which the run does not read. In the second arm, $a$ and $j$ single out the output, and its first seven bytes of $bd$ are a cell that the run has not read. Each posted part costs $2^{-56}$.

**Blind.** By Lemma P4 the first blind credit is fat. For an unshown address, the run is independent of the random value under $ak$, which is $bl$ or the planted $`s^{*}`$, so we redraw that value. A draw repeats the trial without Decaps and adds two calls, and equal $cm$ give a collision in domain $\mathsf{cm}$, $\mathsf{ow}$, $\mathsf{pk}$, $\mathsf{ak}$ or $\mathsf{pl}$. For a written string an attempt is its comparison with one $pk$, which $T$ counts, and a draw takes two calls. So the finder takes time at most $5T$. This costs $`5T/W^{*}+T2^{-256}`$. For a closed $sa$, an open $K$ comes from a $ct$ outside the list, and the run does not read the uniform $dg$ of that trial. We redraw it, and a draw repeats the end of the trial, from $K$ to $cm$. Either $dg$ repeats, or two calls in domain $\mathsf{cm}$, $\mathsf{ow}$, $\mathsf{ch}$ or $\mathsf{kc}$ agree on 32 bytes, which costs less than $6T/W'+T2^{-256}$. The run reads no closed $ek$, so each query of $G$ meets each closed key with probability at most $\mathsf{km}$. With the repeated $`s^{*}`$, the small terms take under 2 of the 4 units of $T^22^{-256}$ that $\varepsilon'$ allows.

**Stray.** We apply Theorem C, stopped at the halt, to the versions of that chain that are not of kind (a). They are untouched, since a programmed point holds a released statement. Short is the union of (Sc), over the calls of $\mathsf{L}$ and of the predicate Tie on the ports, and Forge, for messages that $\mathsf{L}$ has not signed. Take the first stray, or the first real input that two witnesses share.

- If the version uses a planted $y_f$, $B$ or $cm$, its witness computes that value in another domain, which is a collision. So it does if it shows an open $y_f$ or its name as $a$ or $cm$.
- If it has the $m$ of a told plan, it has that plan's $a$ and $B$. A closed plan's $B$ is planted. An open plan's fixes the inputs, bounds and change by step (ii), so the version keeps to the plan by clause 3 and step (i).
- If it shows an open nullifier, step (iv) gives the note's opening. Under a closed $bl$ its $ak$ is planted. Otherwise the argument for Thf gives Forge, or the $m$ of a told plan that lists this input.
- A twin's witness has the plan's $B$, and so by step (ii) its $n$, inputs, $id$, bounds and change. A real input would show an open nullifier under another $m$. That is Forge, since a told plan with this $m$ would have this $a$. So the plan is a deposit, and $id\ne 0$ as in step (iii).
- A repeated open $cm$ repeats $a$. Two versions with one $a$ share a real input or a nonzero $id$, as in step (iii), which also excludes a repeated spend. For a release of a closed plan, which has no witness here, Release's tests of clauses 1 and 2 replace the reads, since equal roots mean equal trees. Release does not test liveness, and step (iii) needs only these clauses and (Tr). ∎

### Wallets with files, and servers that lie

**Corollary 2 (transfer).** Assume **(V)**: each $`(l,rt_l,R_0,\ldots,R_{e-1})`$ that a wallet takes is that of one valid block, posted whole beforehand, as in S9. Let $\mathcal{W}$ be a program with files that reaches its keys only through the moves and through the tests (Cr) and (Cov) under such roots. Of a test it reads the verdict and, on a pass, what Scan or Peek would answer at that leaf. Then $\mathcal{W}$, its accidents and its servers can be made part of $\mathcal{Z}$, at a further cost of $T/W'$. So a viewer tells two such wallets with equal distributions over $\mathcal{F}'$, joint as in Corollary 1, apart with advantage at most $2(\Delta'+\varepsilon'+T/W')$. Private lookups need an assumption of their own.

*Proof.* Unless two calls agree on 254 bits, a pair with a path under $rt_l$ is a pair of that tip, with the part, $a$, $j$, fee and nullifier that were served, and a read under $R_f$ or a span root is a leaf of that tree. So (Cr) passes exactly when Scan on the tip credits the leaf and, for a thin part, credits the listing pair with the same key or with a post that holds it. (Cov) passes exactly when Peek's rebuild does at a fat part. All other tests of $\mathcal{W}$ read public bytes and answers of moves. An environment that makes these Scans and Peeks runs $\mathcal{W}$ unchanged. ∎

The corollary moves the question of a wallet's privacy into the ideal world, and does not answer it. A wallet that uploads all its notes meets the hypotheses.

We can also drop (V), and let the wallet believe any root. Like Lemma N, this does not cover the variant with pins. A new move, *Serve*, takes an account and any root, pair and path, with a listing pair if the part is thin. It answers the verdict of (Cr), (Cov) or a rebuild, with Scan's line less liveness. Peek's tests at a leaf take a served pair too. Release and Job now take $l$, the roots, the paths and the reads as bytes. A release's symbol gains the positions of its paths and reads, down to the gap within a leaf, and $L'$ gains the epochs, paths and reads of open plans. Section 7's digest $zid$, where it is used, is taken and leaked like a root.

The functionality $\mathcal{F}''$ answers Serve without telling Sim. It runs the public tests, with nullifiers from $\Xi$, and credits:

1. a copy (part, $a$, $j$, $cm$) of an honest output of a told plan. Change must be at a released fee, and a thin output must come with a listing pair that $\mathcal{F}''$ credits and that lists its key;
2. change on an open $ow_0$, under its own part and $a$, at any fee;
3. whatever Sim's trial, run from $\Xi$, gives a payable address, also under an open $K$ that the listing pair's post holds.

These notes count as once credited, and their keys as listed. A rebuild is decided by case 1 or, on an open channel, run from $\Xi$.

**Theorem B″ (believed roots).** Theorem B′ and both corollaries hold for $\mathcal{F}''$, the second without (V) and for a $\mathcal{W}$ that reads no liveness from its tests, with served pairs counted in $N_c$ and $N_p$, and with $`\varepsilon''=\varepsilon'+2T/W^{*}+T2^{-256}`$ in place of $\varepsilon'$.

*Proof.* A served pair that passes the public tests counts as posted at the time of its Serve in Match, Guess, Blind, Repeat and Seen. If it copies a told output, that is an own position. There is one more halt, *Served*: a trial or rebuild under a closed $ow$ passes at a served pair, other than at an own position, where change must be at a released fee.

No hop reads validity. The tests of Release and Job still imply a witness, under the release's own roots. By Collision the roots and positions fix the bytes of paths and reads, and so $\beta$, and different positions give different witnesses. So symbols still match the inputs of $G$ in hop (1).

In the last step, Lemmas P1, P2 and P6 stand, and Sim is told the paths and reads that it proves with. In Lemma P3 a served credit with a closed $ow$ is at an own position, by Served. For Serve we repeat Lemma P4, with Served in place of Stray. A change trial passes only on the whole part of a told plan at its own $a$. If $ow_0$ is open this is case 2, and otherwise the $cm$ is a term and Served leaves case 1. A closed $K$ passes only at an own position on its channel, which is case 1. An open $K$ passes under its own output, again case 1, or at a payable address by Blind, which is case 3. A thin part's key comes from a listing pair that passes one of these. Release and Job test clauses 1 and 2 on bytes, and $\mathcal{F}''$ makes the same tests with the $cm$ that it keeps and val of the nullifiers. A version of kind (a) on a valid chain has the chain's roots. So its paths and reads descend to true leaves and gaps, by Collision, and Lemma P5 and the bound on Stray stand.

At Served, the $cm$ that the trial computes is a planted term. Its symbol is the trial's input, or a plan's change at a fee never released. No leak has given it, and Peek gives no $cm$. So the run is independent of its $`s^{*}`$, which we redraw at one call per draw. This is the added cost. In Corollary 2, the tests (Cr) and (Cov) are now Serves, and after Corollary 1 a value of $\Xi$ that a Serve or a test of Release or Job has read is no longer uniform. ∎

Within this bound, a liar learns nothing from the bytes beyond the enlarged leak. But it can steer the wallet and watch what it does. It can have a withheld payment credited, report a shown nullifier as spent, or omit things. With a made-up epoch tree it can test a predicate of an unshown nullifier, and with a false $l$ it can draw out those of other epochs. It can try a fork on the wallet without mining one. Served pairs cost it nothing either, and $2^{56}$ of them make the bound vacuous, as do $2^{58}$ Peeks at $N_a=2^{32}$.

## 6. The flat wallet

Alice sends a payment, hears nothing, and wants to try again. If the retry spends one of the same notes, the two cannot both be mined. Otherwise she needs evidence that the first is dead, and she would rather not take a server's word for it. The argument of Section 1 works here too. We give each plan a list of *preconditions*, such as "the first contact is mined" or "the first try is dead", and the host checks them under the very roots that it proves against. A chain that mines the proof has those roots, so the evidence is true of that chain.

Three rules say which preconditions to list. *Meet* is for paying a debt once, *Parent* for keeping a repeat within the payee's reach, and *Wipe* for sending after the files are lost. We adapt them from [the stateful wallet for the recursive design](../wallets/stateful-light-wallet.md), here *the recursive wallet*. Its Section 2 states five aims as games: notes are found (FIND), funds stay spendable with no wait over 8,192 blocks (KEEP), what is displayed is true (TRUE), a debt is paid once (ONCE), and only listed things leak (QUIET). The attacker may start a host on its newest files (*intact*), on none (a *wipe*), or on an old or concurrent copy. We meet these aims in part.

### Reading

The wallet reads no headers, and has three servers. A fact is *agreed* if two give it alike, and *final* if it is also $\varphi=100$ blocks deep. A clock and a *checkpoint* in the software cap the chain lengths that it believes. Some results assume the following, which is stronger than the recursive wallet's assumption on servers.

**(Ag)** At most one of the three servers lies, lags or is silent, and forks stay within $\varphi$ blocks.

The rules for reading are those of Sections 4 and 6 to 8 of the recursive wallet, which we summarize. A server's *table* indexes the heads, nullifiers and $id$ of a *period* of up to 4,096 blocks. In a *session*, the wallet privately looks up its *needs*:

- the unseen labels of addresses $`u<u^{+}+256`$, where the counter $u^{+}$ issues all addresses and skips ahead after a wipe;
- on each channel, the unseen numbers up to $g=2$ past the *top*, the highest number seen by steps of at most $g$;
- for each block's epoch, the nullifiers of its recorded inputs and of its notes worth at least $v_0$, which is 40,000 base units;
- its plans' $id$, from the greatest height read when the plan was recorded.

Each need keeps the height up to which it has been asked, and the least of these heights is the *cursor*. On a hit the wallet fetches the *row*, a pair with its part and path, and the head is *seen* once the row passes (Cr). An unhit number 8 or more below the top is dropped once two servers have been read past the top's block. Batches double in size to fit, until reading the whole table is cheaper. This *round* repeats for addresses with a need whose height is below the last session's tip. Each repeat doubles $g$, and the extra numbers lapse if they are not hit. A *full* session asks for all needs, and a short one, before a request or a version, only for nullifiers. After a fork the wallet *rewinds* and reads again. Credits are displayed at a fixed time, the *tick*. Posts go out on a schedule that ignores sends, under a name made from the period and a random draw. Each saves the reader's state as of a cursor, from which *Restore* resumes, and holds no plan's $fr$ or witness. An *Audit*, run on request or at public heights, asks for everything again, even at addresses that the user has *parked*. A payer's *repairs*, for a payment that the payee has not found, are to tell its position, to open the channel again, or to fill in missing numbers.

To spend an old note, the wallet needs its reads for clause 2. It *asks* for these in the clear, by 24-bit prefixes among decoys. Nullifiers that a version may show are first *reserved*, and fetched by private *passes* instead. A payment, or a later version of one, waits while it would show an asked nullifier. This is the recursive wallet's "tight" schedule, with our epochs and no cap on a note's age.

We add the following.

- Batches have no cap short of reading the whole table in the clear, and a round repeats for needs of every kind. A reply that is missing or not accepted raises no need.
- A hit on a head is first read as a *position*, which holds the pair's place, $`[a]_8`$ and $chk$. Only positions whose check fits go on to rows. A round reads eight positions more than its batch of rows, and these absorb false hits.
- In its own versions the wallet reads the change and the payees' outputs. A payment mined in a block after a number 8 higher is displayed only at the public heights of audits.
- The wallet keeps the note tree's root at the greatest height to which any lookup has raised a need. Before each lookup it tests that this root is a prefix of its server's root. If it is not, the wallet rewinds to the first block whose root differs, however far below the table it lies. As in the recursive wallet, a rewind past $\varphi$ blocks needs agreed roots, or the session is refused. A rewind undoes what the wallet has seen, credited, marked spent or dropped on the strength of that block or higher ones, restores those needs, and lowers all greater heights and tips to that block. A table that ends below the last tip is refused if its roots are a prefix of that tip's, and is otherwise read as a fork.
- An epoch below the index of the agreed anchor is asked once tables have been read 4,608 blocks past it, or to their newest end. Decoys look like names, and passes double to fit, in reads of at most 8 rows.
- A pass on each agreed span tree, up to 8 spans past the last session or send, asks for the $a$ of each sent or lent plan that is not finally mined or dead, until it is answered. Span trees also serve for *stretches* of blocks that the tables missed.

### Preconditions

Before a plan goes to the device, the host *records* it for good, in one write that nobody else sees. The record holds the agreed roots, the preconditions and the bit lent, and $fr$ is 32 fresh bytes with a hash of all these. So no copy of the files can make the witness without having the list. A plan is lent if its witness or request will go to a prover, a quorum of signers or a courier to the device. Whoever alters a request counts as a malicious host.

To send, the host fetches the newest 1,024 block roots. It runs a session before this if these are too few or if it has just started. The anchor $l$ is 10 less than the agreed, uncapped length. It must not lie below the $l$ first recorded for the plan, nor more than $\varphi$ below any agreed, capped length. The host records $l$ along with its roots before a version or a loan goes out. No expiry is set, and $tr$ goes up once the nullifier of a dummy has been filed.

The last anchor $`l_{\mathrm{max}}`$ is $l$, rounded down to a span, plus 2,048, which is 21 to 43 hours ahead. The plan reserves its nullifiers up to one epoch past the index of $`l_{\mathrm{max}}`$. If the user says so, an unlent plan may instead have a *far* $`l_{\mathrm{max}}`$, and it then reserves anew for later versions. Two lying servers can make even a loan far.

A precondition *verifies* under $rt_l$ and the $R_f$ as follows. An output is **mined** if it is in this version, or if its pair, rebuilt whole, has a path. A listed root must be a prefix of $rt_l$. A plan $\pi$ is **dead** in any of four cases.

- (a) *Something else spent its input.* Some $\mu$ shows a nullifier of a real input of $\pi$ beside another $a$, or a recorded plan with another $a$ spends that input and has its pair 0 mined.
- (b) *All its versions belong to other forks.* It is unlent and *erased*, meaning that its $fr$, witness and proofs are gone. And each root released for it opens to a different block root from $rt_l$, at some height below both lengths.
- (c) *Its time has run out.* Its name is absent from the span trees, from its first recorded $l$ to below $`l_{\mathrm{max}}+4096`$. For a lent plan the range starts at the *fork point*, the greatest height below which the host can show that $rt_l$ and the root hashed into $fr$ have the same blocks. For a far plan, unlent and erased, 4,096 blocks from each recorded $l$ are enough. An unlent plan that was never sent uses (b) instead.
- (d) *Its input will never exist.* The recorded maker of a real input is dead or, if the input is change, was mined at another fee.

A plan is **off** if it is dead, or *shares* a note or a nonzero $id$ with the present one.

Some preconditions need no checking, and are *inherited*. That is so if one verified under a checkpoint, by evidence that does not rest on the present version's own inputs or outputs. It is also so if an input is the change of a recorded plan that lists the precondition, or that has a real input and makes the output in question, or that spends the note in question under another $a$. Each time the host proves, every precondition must verify or be inherited.

A borrower picks its own root, so a loan cannot verify anything. Its preconditions must all be inherited, met by sharing, or met by a fat output of its own. Those of Parent, on plans that the user has not named, may be final instead, but are then never handed on. A loan's inputs must all be final, and one must be worth at least $v_0$. That one must be a note if there are preconditions.

### Meet: paying a debt once

A plan is *live*, mined or *stopped*. It stops when it is canceled, refused, dead or out of time, and is then not resent unless the user asks. It is erased at once if it is canceled or named as below, and otherwise 2,048 blocks later. If it is unlent and no $l$ was recorded for a send, it is *dropped* whole. It then counts as dead, and waiting requests apply Parent anew.

The host cannot tell a retry from a new debt, so it asks. At each request it shows the user the plans of all accounts, even those finally mined or dead. Each line has the string, value, text and transparent part, which are kept for good, and the present verdict. The user *names* the plans that were tries of this debt. The host stops these and lists them as off. Once the preconditions verify, the new plan is drawn and approved. If a named plan is found mined, the request ends.

Every new plan with a payee or a transparent output goes through this, even one that replaces another. It is recorded only if no plan has been recorded since the list that the user answered, and otherwise the list is shown again. The test and the recording are one step. The parts of a split payment are recorded together on one list, in some order. Each must meet the rule, and applies Parent to the parts before it. The list has a line for each plan that was recorded and not dropped, and for each dropped plan that Wipe keeps on it. The recursive wallet's option for shortening it relies on the user's memory.

The host picks at most 16 inputs from the request's account. It takes all unlocked inputs of named plans. Then, until the amount is covered, it takes final notes before others, the largest first, and transparent coins only if they are final. Inputs of stopped plans come last, and only if the plan is dead or out of time or the user says so. A recorded input may be spent on the strength of a path. A live plan locks its inputs, and a far plan whose input fails does so until it is canceled.

### Parent: keeping within the payee's reach

Bob looks only $g=2$ numbers ahead, and gives up on numbers 8 behind. So with numbers 0 and 1 mined and 2 still pending, Alice may send 3, but 4 must wait. In general, the heads in one plan differ, and an output on $(z,\tau)$ lists:

- if $\tau>0$, its channel's fat output as mined, which is (Cov), and likewise some number $\ge\tau-g$ that is itself reached by such steps (these are its *parents*);
- other plans on the same number as off;
- plans on numbers $\le\tau-8$ as mined or dead, and those on numbers $\ge\tau+8$ as dead.

The rule runs separately for each account, string and *persona*. A persona is a fresh start with a known string, made when the user says so, and there can be 256. This counts as reusing the string: if the payee has already seen the label, the new persona's payments go unseen until an Audit.

If the rule allows, a retry keeps the named plan's $\Gamma$ and $\tau$ for this payee, and its fillers' heads. (A payment made only to kill a named plan has no payee and new heads.) Otherwise an output is thin exactly when a fat output is live or mined and numbers remain. It takes a new $\tau$ or, if that is barred, a used one. A fat output forms $\zeta$ from the persona's byte, which posts keep, and a random byte. It draws a $z$ that the persona has used in no account, and if none is left it needs a new string.

### Wipe: sending after the files are lost

A wiped host cannot list its lost plans, and one of them may yet be mined. But it can bound where their inputs lie, and account for those instead. It notices the wipe by the absence of a small *token*, which stays off backups along with the files. It sets $t_w$ to $\varphi$ plus the median of the three servers' lengths, where a missing length counts as infinite. The token keeps $t_w$ and the progress of this rule, and the user may have $t_w$ read again.

The host then reads two servers, from the post's cursor up, with at least two rounds below $t_w$. Each need has a height for each server. From the start, at the cursor, the needs include the labels of all addresses $`u<u^{+}+2^{18}`$, for the post's $u^{+}$. Below $t_w$ they include the nullifiers of all notes, whatever their value, and the spenders of the coins, which the host takes from both servers by its transparent addresses. It shows the user each version of its own that it finds, whole, trying the $2^{18}$ channels to the request's string. New plans wait until, on each server, no need's height lies below both $t_w$ and the tip read. Once both servers have been read up to $t_w$, the coins' spenders included, it closes the *wipe set*: all accounts' notes and transparent coins worth at least $v_0$ and born by $t_w$, and the change of the versions shown.

Once Wipe has started, the user may mark a request as *doubted*, meaning perhaps approved before. A record keeps this mark, and keeps its line on Meet's list even if the plan is dropped. A request that names a marked record is doubted too, so the host keeps the wipe set until Wipe starts anew and closes another. Shown versions are displayed as mined, and stay on the lists. A doubted request lists the note tree's root at $t_w$, under which the set was closed, and the shown pairs on the list that the user answered. If a fork has changed that root, the set is closed anew, and if the pairs change before the plan is recorded, the list is shown anew. The request also lists each member of the set as **clean**, which can hold in three ways.

- It was spent, as in (a), beside an $a$ that is so listed or is recorded. A transparent coin must lie in that version's signed transparent part, read from the coin's spender, or be finally spent outside the shielded pool.
- It is absent from the span trees, from its birth through the *range*, which ends 6,144 blocks after $t_w$ rounded down to a span. Under (Ag), this outlasts every lost plan that is not far. A coin's birth must be read as final.
- The plan itself spends it, because the user has asked for a *sweep*.

A clean precondition that rests on a shown pair is inherited only if that pair is on the present list, and one that rests on absence only if its range ended no lower.

A host also starts Wipe when the servers agree on a nullifier of its own in a version that it does not know, and resets the token in the same save as that row. Its older records then count as lent, with a pass on demand or the user's instruction as ways out. Inside the last Wipe's range, such a version is only shown.

### What the rules guarantee

A plan is *mined* on a chain if a version there has its $a$. In this section no instruction of the user overrides a precondition, and the wallet's transparent coins are taken only by versions whose $m$ their owner has logged. The second condition is the last clause of (Tr) on the base page, which the earlier sections do not use.

**Lemma 3 (preconditions hold).** Take the assumptions of Lemma N for every type of wallet proof on every branch. Let records be made by honest code. Let every copy of the files, and the witnesses, requests and log entries of unlent plans, stay unseen, and let seeds stay secret, though $vr$ may be disclosed. Allow any servers and roots, any forks above the checkpoint, and branches across which Theorem A′ extends (Section 4), which keep the timing, the depths, room and the spans. Then a chain that mines a recorded plan meets the plan's preconditions. It holds the listed roots and, in or below the plan's version, the outputs listed as mined. It holds no version of a dead plan, not both of two sharing plans, and no other spend of a clean member within the range.

This holds through any wipe, rollback or copying, with three provisos. Case (b), dropped plans, and case (c) for unlent plans need a host that is always intact and never copied. Whatever is read as final needs (Ag). An output that is a loan's own or is inherited as mined from its maker needs that no host be malicious; for a fat one, the chain still holds a fat output on the same channel. For $N_w$ plans, the error is that of Theorem A′ and Lemma N, plus $`2^{39}N_w(T/W^{*}+2^{-96})`$.

Collisions aside, the last term is $2^{-57}$ per lent plan, or $2^{-20}$ at $2^{37}$ plans.

*Proof.* Let $C$ be the chain. We argue as in Theorem A′, with witnesses for all versions of $C$ and with the hosts' tests among the clear calls, so that steps (i) to (iv) hold and Thf does not occur. Each $fr$ has 32 fresh unseen bytes, so Lemma N applies to unlent plans. The hash in $fr$ fixes the record, so every copy that proves or lends a plan has its list and tests it. We use induction along $C$. Let $V$ be a version with the $a$ of a recorded plan $q$.

If $q$ is unlent, $V$ has the statement of a release. That release's roots are those of $C$, and each precondition verified under them or was inherited. If $q$ is lent and has preconditions, it has a real input, so $V$ has the same inputs by step (ii) and a logged $m$. Each precondition was then inherited, met by sharing or by a fat output of $q$, or read as final. Checkpoints are prefixes of $C$. Under (Ag) an agreed root comes from a true server, so a final one is a prefix of $C$ too. Call all these roots *true*. Descending from a true root gives true block roots, pairs, span roots and gaps, and $\mu$ fixes the part, $a$, $j$, the fee and the nullifier.

*Roots and outputs.* A listed root is a prefix of a true root. A pair rebuilt whole under a true root is that output, mined below $V$. For a checkpoint this holds because its blocks were posted before the release. For a loan's checkpoint or final root it holds outside the event bounded in case (c), read with that root at the positions under it: a plan is drawn only once its preconditions hold, so the root was fixed before $fr$. An output in the version itself is in $V$, if $V$ is a release. For a loan's fat output we argue as at the end of this proof.

*Case (a).* A version $W$ of $C$ with another $a$ spends the input, by step (iv) on the nullifier or by step (ii) on the $a$ of pair 0. A version of $\pi$ would spend it too, against step (iii).

*Case (b) and dropped plans.* A version of $\pi$ on $C$ is a release, by Lemma N. The host is alone, records each root before the release leaves, and makes none after the erasure. So the root is one of those tested. It is a root of $C$, and two roots of one chain agree below both lengths. A dropped plan had no release, and can have none.

*Case (c).* A version of $\pi$ with anchor $l'$ is mined in a block $t$ with $`l'\le t<l'+4096`$, where it puts $a$ into the span tree, and $`l'\le l_{\mathrm{max}}`$ by clause 3. If $\pi$ is unlent the version is a release, and the host never goes below the first $l$ that it recorded. So $t$ lies in the range. If $\pi$ is also far and erased, $l'$ is one of the recorded anchors, as in case (b), and $t$ lies within 4,096 blocks of it.

If $\pi$ is lent, or counts as lent, $t$ can only lie below the fork point. Then $`cm'_0`$ has a path, at one of $2^{38}$ positions, to a root that was fixed before $fr$ was drawn, and by step (ii) and clause 3 it is the plan's change at that version's fee. This event can be tested in the clear. Fix $\pi$ and the position. If the event occurs, rerun from just before $fr$ until it recurs, which takes mean time $2T$ in all. Either two calls collide on $\omega$ bytes, or both runs have the same $`cm'_0`$, $ow_0$, $pk$ and $bl$. Over the whole procedure the latter has probability at most $2^{-95}$. For $bl$ is a value of $G$ on $r$, and if $p_x\le 2^{-96}$ is the probability of the event with $r=x$, and $P$ is their sum, then the runs share $r$ with probability $`\sum_xp_x^2/P\le 2^{-96}`$. The sum over plans and positions is the last term.

*Case (d).* By steps (i) and (ii), a version of $\pi$ needs the input's leaf, which was made by a version with the maker's $a$. If the maker is dead there is none, by induction on the order of records. If it was mined at another fee, that version is the only one with its $a$, as the proof of step (iii) shows, and its change is another commitment.

*Sharing.* Two plans with a common note or nonzero $id$ have it in all their versions, by step (ii), so step (iii) or (Tr) applies.

*Clean members.* If a true pair shows the spend, there is no other, by step (iii). For a coin, $\mu$ fixes $\lambda_0$ and so the transparent part, and (Tr) applies, as it does to a final spend outside the pool. A spend of a note files its nullifier of the block's epoch, and a spend of a coin its name, in the span tree of that block. It comes after the birth, which a path or finality fixes. So absence from the trees excludes a spend within the range. In a sweep $V$ itself spends the member.

*Inheritance.* Evidence under a checkpoint is evidence under a true root, and does not mention $V$. Otherwise an input of $q$ is the change of a recorded plan $p$, so $C$ has a version with the $a$ and inputs of $p$ below $V$. By induction $C$ meets what $p$ lists; a plan that was off by sharing with $p$ is not mined, since $p$ is. If $p$ spends the note in question, step (iii) excludes any other spend. If $p$ has a real input, that version's $m$ is logged. So under any host it has fat outputs on the channels of $p$, by Theorem A′(b). If no host is malicious, the only approved request with this $a$ is that of $p$, and it has all the outputs of $p$. ∎

**Theorem 4 (funds).** Under the hypotheses of Lemma 3, and with its error, the following hold. The first sentence of 4.1 needs only the assumptions of Theorem A′.

**4.1 (a scan finds the payments).** In versions whose $m$ is logged, and whatever the host, Resync finds the change and the fat and covered outputs to honest strings. If the host runs honest code and the requests are as it recorded them, Resync finds all their outputs to honest strings, through any wipe, rollback or copying. A lent repeat also needs (Ag). Twins of deposits, which only the transparent signatures bar, are left out.

**4.2 (a session finds them).** Let payer and payee be intact, with (Ag), true tables, replies that are accepted, and $vr$ and $dk$ undisclosed. Let each string be paid by one account and persona and by nobody else, with no repair, and let no address be parked. Then a full session sees the wallet's change and all notes from such payers up to the previous session's tip, as lowered by any rewind. Their credit may wait for the asks. The further error is $\Delta'+\varepsilon'+T/W'$, and $M^22^{-49}$ for each address at which $M$ tags are used or asked.

**4.3 (what is displayed is true).** Under true roots, the wallet's credits are Resync's, and a note that it calls spent has a filed nullifier. The next session shows the spend of any note worth at least $v_0$ whose nullifier for the spend's epoch is a need at the session's start, at a height no greater than the spend's block. That leaves out new and parked notes, and a spend that a false table has omitted, which waits for an Audit. For this the table, rows included, must be true and not refused, and both it and the root read must cover the spend's block.

**4.4 (paying once).** Take a host that is alone on its seed, is never wiped, rolled back or copied, and does not shorten the list. The list that the user answers for a plan $\pi'$ shows every plan that was recorded before the list was shown and not dropped, and $\pi'$ and a plan $\pi$ that it names are not both mined.

**4.5 (paying once after a wipe).** Let the wipe be noticed, let (Ag) hold before and after it, and let no other host act on the seed. Let a doubted request be made as a single plan $\pi'$, and let $\pi$ be a lost plan that is not far. Leave out twins of deposits. Then both are mined only if the list of $\pi'$ showed $\pi$, or $\pi$ has no input in the wipe set.

Let moreover the restored post be true, $vr$ and $dk$ be undisclosed, payers, strings, repairs, parking and replies be as in 4.2, and both servers have been read up to $t_w$ since the last rewind below it. If both plans are mined, then with the further error of 4.2 the set listed by $\pi'$ holds every input of $\pi$ worth at least $v_0$ that is a coin or a *found* note. These are the notes in the post, the notes paid above its cursor as in 4.2 to addresses $`u<u^{+}+2^{18}`$, and the change of any version above the cursor that spends a found note or a coin of the wallet.

Now take one debt and one noticed wipe, which loses all files for good. Keep (Ag), and again leave out twins of deposits. Let the host otherwise be as in 4.4, before the wipe and after it. Let each try of the debt be a single plan, and let all pay the same string. Let the user name all its earlier plans on each list, stop when a list shows the debt as mined, and after the wipe mark its requests as doubted until one is recorded. Then two of its plans are both mined only if one of them is lost, and is far or has no input in the set that the other lists.

*Proof of 4.1.* The first sentence says that Lost′ does not occur. For the second, the version's $m$ is logged, and the logged request is a recorded plan, whose $a$ and parts it has. Parent lists each thin output's first contact as mined, so by Lemma 3 the chain holds a fat output on its channel, rebuilt whole or made by the device, and the output is covered. This precondition is verified, inherited from a maker of the fat output or read as final, so only the proviso on (Ag) applies. ∎

*Proof of 4.2.* By Corollary 2 we may read credits from $\mathcal{F}'$. There a head on such a string is seen only at an output of the payer's own plans: a closed key is credited nowhere else, and nobody else pays the string. Outside the last term the tags at an address differ. We first use Lemma 3 for the payer, on any valid chain.

1. *One note per head.* The heads in a plan differ. Of two plans on one $(z,\tau)$, the later lists the earlier as off, or the earlier was dropped. The persona has one channel for each $z$.
2. *Ancestors.* A mined number $\tau>0$ has, in or below its block, the first contact and numbers that rise from 0 by steps of at most $g$ to one that is at least $\tau-g$. This follows by induction from the parents that each plan lists.
3. *No number comes late.* Let plans on $\tau$ and on $`\tau'\ge\tau+8`$ both be mined. If the plan on $\tau$ was recorded later, it lists the other as dead. So the two are one plan, or it was recorded earlier. Then the other lists it as mined or dead, and it is mined below the other's version. Hence the late display never applies to these notes.

Now take the reader. We show that two things hold after each of its steps, on the chain in view. First, a need whose head has an unseen note lies at or below that note's block. Second, every unseen note has a *guard*: a need for its own head or an ancestor's, at or below the note's block.

The second follows from the first. By step 2, the first unseen member among a note's ancestors and itself is a label or is at most $g$ past the top. It has not been dropped: a number is dropped only if it is 8 below a seen top and unhit past the top's block, and by step 3 no chain that holds this block has or gains a note on it. So it is a need, except for a label whose address was issued since the last lookup, which becomes one at the next.

For the first, a note that is mined after a lookup lies above all heights. A true table raises a need only past blocks with no hit, a hit keeps its height until it is read, and a position or row that fails passes the height on to the next one with this head. A new label starts at the start of the table, below the last tip, and its address was issued after that tip was read. A new number starts no higher than the other needs at its address and the row just read. One of these was the guard of any unseen note on that number, and an ancestor's row lies at or below the note. A fork below the greatest height read changes the root kept for it, so the next lookup rewinds. Below the first changed block the chains agree, and all needs now lie at or below it, those that the rewind restores included.

After a full session no need lies below the previous tip. Its table reaches down to the tip before that, as lowered, so it covers every need. Batches grow to fit. The round repeats while a need lies below the previous tip. Each repeat raises those needs to the table's end or reads a row, of which there are finitely many, and the numbers that it adds by doubling $g$ lapse if they are not hit. An unseen note below the previous tip would have its guard there.

For change, each plan has a recorded input or, as in step (iii), a nonzero $id$. It is a need from the plan's record on, at a height no greater than the greatest read by then. The version is mined later, and so above that height, unless a fork reaches below it and the next lookup rewinds. The hit gives a pair with the plan's $a$, and the wallet reads its pair 0. ∎

*Proof of 4.3.* A credit that Resync lacks is the event Fake, which Theorem A′ bounds. The wallet calls a note spent on the evidence of a path to its nullifier. Under a true root the path descends to a true leaf, and the nullifiers that validators put into a $\mu$ or a tree are filed ones. A span tree also holds the names of plans and of transparent inputs, but these come from other domains, so a match with one would be a collision. Conversely, every filed nullifier is in the $\mu$ of some pair. If it is a need at or below that pair's block, the session asks for it there, and a true table returns that pair's row. ∎

*Proof of 4.4.* Records are kept for good unless dropped, and $\pi'$ is recorded only if no plan has been recorded since the list was shown, in one step with that test. It lists each named plan as off, which a loan may not read as final. So Lemma 3 applies without (Ag), and the host meets its first proviso. ∎

*Proof of 4.5.* Under (Ag), each length that the lost host took as agreed was that of a true server. Two of the three lengths read for $t_w$ are true and current, the median is at least the lesser of them, and a true length falls by at most $\varphi$. So every anchor $l$ that the lost host took is below $t_w$.

Let $C$ mine both plans, and let $\pi$ have an input $o$ in the set, which $\pi'$ lists as clean. The version of $\pi$ spends $o$, by step (ii) or, for a coin, because its $m$ is the logged one. The input $o$ is not clean by a sweep, since $\pi'$ would then spend it too, against Lemma 3. If it is clean by a spend, that spend is the only one, by Lemma 3, and so it is this version. It is not a version of a plan recorded since the wipe, as these have other names, nor a spend outside the pool. So it is a shown version, whose pair is on the list of $\pi'$ even if the precondition was inherited. It was shown whole, since $\mu$ fixes each part and $\lambda_0$ the shape. If $o$ is clean by absence, the range ends 6,144 blocks after $t_w$ rounded down to a span, or later. But $`l_{\mathrm{max}}`$ of $\pi$ is at most 2,048 above that span's start, so its version is mined within the range, against Lemma 3.

For the second claim, $C$ holds the listed root at $t_w$, by Lemma 3. The inputs of $\pi$ are born under it: they were final, or lie under the root of a release, which is a root of $C$ below $t_w$. The rows that stand after the last rewind below $t_w$ lie under prefixes of the listed root, so they are true. One of the two servers has true tables. It gives all the coins, and has been asked for every need up to $t_w$. A true post gives the notes, channels and seen numbers as of its cursor, below which nothing was unseen, and all needs start there. So every unseen note has a guard, and the argument of 4.2 runs on that server's heights, since a new need starts on both servers by the same rule. Induction on height gives the found notes. The change of shown versions only adds members.

For the third claim, take two plans that were recorded on the same side of the wipe. The later names the earlier, as in 4.4. The first proviso of Lemma 3 serves only to show that the host records each root before a release leaves, never goes below the first $l$, and makes no release after an erasure or a drop. A wipe keeps these facts, since it leaves no $fr$ and no witness from which to release a lost plan. So the two are not both mined. The first plan recorded after the wipe is marked and keeps its line, so each later request names it, and all are doubted. Let such a plan $\pi'$ and a lost plan $\pi$ both be mined, outside the two exceptions. The first claim holds for any $t_w$ that was read after the loss, and so also if Wipe has started anew. Hence the list of $\pi'$ showed the version of $\pi$, as mined. It did so whole, and with its payee, value and text, since its channel, whatever the persona, is among the $2^{18}$ tried. So the user stopped, and $\pi'$ was never recorded. ∎

### Where it pays twice, and where it waits

An unnoticed rollback, a copied host, or a retry after a wipe that the user does not mark as doubted can each pay twice. So can a doubted request, for example in these ways.

- The lost plan was mined below the post's cursor, so that it is never shown and its inputs are not in the set, or it is a far plan that the user has forgotten.
- The lost plan's inputs are missing from the wipe set. The set lacks small notes, and notes that Restore misses, such as one whose memo a payer's short fork has spoiled. A sweep does not help. Waiting two hours before spending a received note may be a partial cure for the short fork.
- The payee has supplied a new string, so the lost payment is shown without a payee and the user may not recognize it.
- A sweep is split over several plans, so that one part does not spend what another sweeps.

How long can a request wait for an earlier plan? Take an intact host and (Ag). Since the domains differ, only a version of a plan can put that plan's name into a span tree. So a sent plan that is never mined dies by case (c), at the end of a span at most $2048+4096$ blocks after its record. The span's root takes 128 more blocks to enter the tree, and we add 11 for the anchor and $\varphi$ for finality. That makes 6,383 blocks, or 5.5 days. For a far plan the count starts when it is stopped, with $4096+1024$ blocks, and comes to 5,359. These counts do not bound every wait: under our rules, a repeat that is queued behind a sent payment that dies can wait until the user asks again.

**Open problem 4.6 (a bound on waits).** Add the rule that Parent is applied anew at each try, and take an intact host, (Ag), a true clock and archives. Does a funded request then wait only for inputs, history, agreement, and each plan in its preconditions or locks, for at most these counts and one answered session per plan? With daily sessions, 6,383 becomes 7,535 blocks.

**Remark 4.7 (longer waits).** By the same count Wipe takes $\varphi$ blocks more, and a rewind starts it again. A retry of a doubted request waits as that request does. Queued requests and withheld retries add their waits, and can pass KEEP's 8,192 blocks. There is no bound behind a live far plan, or a transparent coin spent in a version that the host does not read as its own, or for a host that cannot prove and lacks a precondition. A fifth first contact waits for a new string, and whoever holds $vr$ can use up the $J$ addresses.

### The wallet's privacy

Two more terms enter. The first is for the private lookups.

**(Pir)** For every table and batch size that the wallet reads, with replies that are either true or missing, $\mathsf{pir}$ bounds the advantage in distinguishing an upload for any list of indices the batch can hold from an upload for the empty list, when the distinguisher also sees further uploads under the same client key if that key is reused, plus the probability that a true reply fails to be decoded and accepted.

The *checked pass* in Section 5 of [the page on pruned epochs](../sets/pruned-epoch-nonspend.md) gives this term a value. It reads a table of *entries*, each masked by public pads, under a secret that is used once, and its Theorem 9 needs a bound on the norm of the padded table. We use it as Section 8 of the recursive wallet does. A fixed rule, which reads only the table, cuts it into *pieces* of $2^{15}$ to $2^{18.3}$ entries, in a multiple of 2,048, and fills up a small one with entries that hold only pads. The wallet reads every piece with the full batch, and each pass is one upload. A pass takes a number of items that the rule fixes, at most 64. An entry has one slot of rows for each item, and its slots must fit in 64 blocks of 2,048 rows, so long entries are read fewer to a pass. The pads are hashed from the header of the last block covered, the table's name and the number of the piece.

**Lemma (private lookups).** Let all private reads be such passes, at the parameters of that section, against true digests that are fixed before the query. Model their hashes as random oracles. Let a header bind its block and the header before it, and let there be at most $2^{40}$ padded pieces over all valid headers. Then, outside one event of probability below $2^{-62}$, (Pir) holds with $\mathsf{pir}$ the sum of: twice the advantage against key-dependent Ring-LWE, with $2^{70}$ more time; $2^{-118}$; the probabilities of breaking a hash's binding and of guessing the seed of the pass or its input; and the rate at which true replies are refused.

*Proof.* Heads, positions, rows with their paths, span trees and epoch trees are functions of the blocks, and so is their cut. So the header fixes each piece before its pads are drawn. The proof of Lemma 10 there reads a table only as a matrix under such pads, with a shape in this range. So it bounds the norms of all $2^{40}$ pieces together, except with probability $2^{-126}+2^{-63}$. Theorem 9 is stated for up to eight items. In the letters of that page, their number $m$ sets the slots of an entry, which count among the piece's rows, and otherwise enters the proof only through the margin $\Delta/2-m$ of the client's test, where $\Delta$ is about $2^{24}$. That margin absorbs the wrap of a sum of $m$ digits, which is at most $m/2$, so the proof serves for 64. No secret is reused, and the number of passes on a piece depends only on the batch. ∎

Under the lemma's hypotheses, Theorem 5 below holds with this $\mathsf{pir}$ and with $2^{-62}$ added once. The $2^{40}$ pieces include those under headers that a miner makes and withholds. Without that cap, at most $T$ pieces have a pad that anyone hashes, and each of the three bounds in the proof of Lemma 10 fails with probability at most $2^{-168}$ per piece. The added term is then below $T2^{-166}+2^{-63}$, or about $2^{-54}$ at $T=2^{112}$. For the wallet of Section 8, [every table](../../code/systems/flat-ledger-memos/prices.out) fits one piece in this range. The noise estimate of the page on pruned epochs, run on these shapes at the same parameters, puts the rate of refusals below $2^{-32}$ per pass.

The second term is for accidents in short fields. A hit is *false* if a need whose value the attacker does not know matches an entry of the index by chance. Let $\mathsf{fh}$ bound, for each upload, the probability that false hits outnumber the eight extra positions, or that one goes on to a row. For the wallet of Section 8 we [compute](../../code/systems/flat-ledger-memos/bounds.py) that these probabilities sum to $2^{-24}$ over the uploads of a session, or $2^{-14}$ over a year. Most of it comes from false hits on nullifiers, which have no check. The extra positions matter: the recursive wallet has none, and its matching term sums to 0.7 over a year (its Theorem 10.6).

A need that the attacker knows, such as a nullifier of a withheld version or a tag of an open channel, can be hit on purpose. The index is addressed by a hash of the root, so the miner of a table's last block can try roots. At the sizes of Section 8 one root in $2^{28}$ gives a hit on a given nullifier or tag, which [comes to](../../code/systems/flat-ledger-memos/bounds.out) about $2^{49}$ hashes in all. So we do not count such hits as accidents, and let the attacker choose them.

A *script* fixes the user's requests and instructions, the times of approvals and sessions, the tree of blocks, the notes, whose head each part bears or copies, which of the tests in a trial it passes, and which entries of an index match needs that the attacker knows. The user and the attacker may write it as the run goes, each from what it has been shown. Marks stay static, so a Tell takes only a note that was marked open at its first use. A script is *calm* if every request is funded from final notes and has a label left; if there is no fork, withheld or stopped payment, instruction, reused string, Tell or session due; if the wallet's own versions have been read and lie under $l$; and if, at each request, history has been answered up to $e$, also for its inputs worth less than $v_0$. The theorem leaves out transport, proving time and lookups of transparent coins.

**Theorem 5 (privacy of the flat wallet).** Assume (Pir). Take one intact host that never lends, with $vr$ and $nk$ undisclosed, true servers, a true clock and forks within $\varphi$. Everyone else may be malicious. Fix in advance which strings and keys $dk$ the observers hold, and let all other marks be closed unless the script has a Tell. Run the rules on a script, with $N_q$ uploads and with $N_w$ counting fillers as well as plans. The following hold up to an advantage of

```math
\Delta'+\varepsilon'+T/W'+N_q(\mathsf{pir}+\mathsf{fh})+3\,\mathsf{prf}+N_w^22^{-95}+T^22^{-231}.
```

- (a) *Reads.* Let no instruction override a wait for history. Then no asked nullifier is shown in a version, and the joint view of all servers can be simulated without keys. For tables the simulator needs times, sends, tips, audits, stretches, File moves, and the sizes and numbers of rounds. These last show bursts, and the logarithms of the numbers of needs, hits, copies, own rows and plans not finally mined or dead. For history it needs the time, tree and size of each ask and pass, as in Theorem 8.1 of the recursive wallet.
- (b) *Credits.* As long as reads end before the tick, the time at which a pair that someone else paid to an issued address is displayed depends only on tips, forks, days, audit heights, answered sessions (those that a send forces included) and asks, the owner's Audits, and the instructions, heads and notes on that address.
- (c) *Sends.* If the script is calm throughout, the views of the chain, the mempool, payers, payees and holders can be simulated from each request's times, branch, fee, $vbal$, transparent part, lengths, class and kind. The class follows from the largest final notes, and a part is fat exactly when the string is new to the account or its numbers have run out. Parties also get the notes, texts, $\Gamma$, $\tau$ and labels on the strings whose $dk$ they hold, the address, $z$ and $\Gamma$ of first contacts to strings that they have seen, and the dates and sizes of posts. A coalition pools its members' lists, and can match them by time.

*Proof.* With true servers (V) holds. The wallet gets its heads, nullifiers, fingerprints and random values by Peek, sifts positions by Peek's test of a check, and uses keys otherwise only in Plan, Release, File, (Cr) and rebuilds. So Corollary 2 takes us to the ideal world, where all its plans are closed. There $\mathcal{F}'$ and Sim make only calls that the game $\mathsf{L}$ makes, so the reductions below run in time $T$.

*The wallet follows the script.* Let $\mathsf{M}$ be the machine that runs the rules on the script, with symbols for values. By induction on the host's steps, its state is that of $\mathsf{M}$ until false hits move a size or a true reply is refused. Credits and rebuilds come from the books of $\mathcal{F}'$. A nullifier is in a tree or a $\mu$ exactly when its note is marked spent (Lemma P5), and a plan's name exactly when the plan is mined (Lemma P2). All other tests read public bytes, and hits on needs that the attacker knows are in the script. A false hit that is absorbed leaves no trace in the state. This step costs $N_q\,\mathsf{fh}$, and the part of $N_q\,\mathsf{pir}$ that pays for refusals.

*Uploads.* What the wallet does with a true reply is now what $\mathsf{M}$ does, so a reduction needs no reply. We swap the private uploads for empty ones, one at a time, at the rest of $\mathsf{pir}$ each. After that, the bytes of a nullifier are computed only for an ask or for a release.

*Asks.* A version at anchor $l$ shows the nullifiers of epochs $e$ and $e+p$. The host never goes below the $l$ first recorded or above $`l_{\mathrm{max}}`$, so these were reserved when the plan was recorded or, for a far plan, before the later version. A nullifier is reserved only if it was never asked, since otherwise the payment waits, and it is never asked afterwards. So the $y_f$ of an asked nullifier is never told. With $nk$ closed every $y_f$ is planted. One $\mathsf{prf}$ makes these values uniform again, and another makes the names of the untold ones uniform on their 254 free bits. The third does the same for the planted $ak$, $ow$, $cm$ and $B$. An ask is thus a list of fresh prefixes that look like decoys, or a replay. Its verdict is a public test under $R_f$, and a hit would need the 231 free bits that the prefix does not show, since one of a name's two fixed bits is its top bit.

(a) What is left of a session is its time, its server, its range and its sizes. The range follows from tips, rewinds, stretches and audits. Each size is a base batch times the least power of two that fits the count listed. Asks are written from their trees and sizes, and passes are empty uploads. All steps so far act on the whole run, so the simulation is joint.

(b) Batches fit all needs, so no address crowds out another, and reading a whole table changes only how the entries arrive. The labels of an issued address are needs whatever $u^{+}$ is. The height of a new need, the top, the dropping of numbers, the repeats of a round and the doubling of $g$ in them read only the needs and rows of that address, tips and rewinds. So these fix the session in which a pair passes (Cr). Its display waits for that session's tick, for an audit's height if it came after a number 8 higher, and for asks, which follow sessions and public days.

(c) In a calm script every earlier plan is mined under $l$ and has been read. So nothing is named or locked, the next number lies just above a mined one, and all preconditions verify at once. No payment waits for history, which has been answered up to $e$. Nor does one wait for an asked nullifier, since asked epochs lie below the index of an earlier agreed anchor, and without forks anchors rise, so that all epochs from $e$ on are unasked. So each request has one plan and one release, at the listed time, with $l$ the public length less 10. The choice of inputs reads only values. No note is spent twice, each label and number is new, and posts have new names. Unless two $\iota$ or two $`[a]_{12}`$ agree, which costs $N_w^22^{-95}$, $L'$ has no equal symbols and Sim is given no entry of a map twice. Its open values are those on strings that the observers hold. So we can write $L'$ from the lists, with fresh symbols, and run Sim on fresh randomness. ∎

Lines 1 to 3 of the leak in Section 5 remain, and late ticks add to them. So does line 5, without the expiry: a retry whose anchor would lie past $`l_{\mathrm{max}}`$ is a new plan. Line 4 does not arise, because this host never lends. When the script is not calm, the steps of the proof up to the uploads stand, and so does the one on asks if no instruction overrides a wait for history. Observers then learn what $\mathsf{M}$ does toward them. That includes the equalities in $L'$, whether a request is funded, session times, and which of the plans that it depends on are unread or not final. Some such leak is forced: under their hypotheses, Lemmas 10.1 and 10.2 of the recursive wallet show this for waits behind a parent and for counts of rows. A loss of files adds the leaks of Corollary 1 and of that page's Theorem 8.2, with the dates of notes, Wipe's passes, new first contacts and the size of a sweep. The theorem does not extend to a host that lends, even to a courier, who sees strings and posted keys, or to two lying servers, who can learn asked nullifiers.

The table gives cases in which the wallet falls short of each of the five games.

| Game | Where it falls short |
|-|-|
| FIND | Without (Ag), a borrower can hide a repeat. A wallet that has slept can credit late at the turn of an epoch. After a wipe, change from small inputs waits for an Audit |
| KEEP | The waits of 4.6 and 4.7 |
| TRUE | Servers that lie. The spend of a small or parked note shows only at an Audit |
| ONCE | The doubted requests that pay twice |
| QUIET | Even Theorem 5(c) goes beyond the game's "tight list" of what each observer may learn. Its "wide list" still does not admit a second account's first contact to one payee, a lender's waits, a wait 8 numbers past one withheld payment, planted notes credited at an Audit, a new string at a fourth wipe, or credits from a session forced by a send, which date that send |

## 7. Quantum attackers (a sketch)

Two variants of the base ledger come with safety reductions against quantum attackers. The variant that sends pins with each proof is handled by Theorem A1 of [the quantum reductions](../quantum-proofs/quantum-ledger-reductions.md). The variant with an encrypted witness, carried for the extractor's use, is handled by Theorem A2 of that page and by Theorems K3 and E of [its supplement](../quantum-proofs/quantum-ledger-reductions-set.md). Every statement in either variant contains $zid$, an oracle digest of the chain's history. [A separate page](../quantum-proofs/quantum-ledger-privacy.md) treats privacy. It proves Theorem B1, for a reader who becomes quantum once all moves are made, and sketches Proposition V and Theorem B2, for queries that are quantum from start to finish. Here is a sketch of how these results carry over.

For safety, $zid$ and the history that the reduction measures must also list each $\mu_j$, each $`\Omega_{\varsigma}`$ and the ends of blocks. The new truncations of $h$ join the 254-bit collisions, the bound on Miss stands, and $r$ keeps each $\eta$ new.

Privacy takes one more $\mathsf{prf}$, and $\mathsf{cca}$ against quantum adversaries. The proof counts named keys, treats $og$ like $hk$, and also redraws $dg$ at blind hits. Private lookups are a new hop, and so is the test for a closed $ek$. A superposed query cannot simply be inspected, so that test becomes a *punctured oracle*, which measures only whether a query falls in a given set. This puts $\mathsf{km}$ and the terms of later hops and halts, times the query depth, under a square root. The 56-bit term bounds a halt, so it is one of these: at the counts of Section 5 it is $2^{-18}$, and the root reaches 1 at a depth of $2^{18}$. The 90-bit term gets no better.

Against quantum attackers these problems are open: hidden outputs, Peek by a reader who turns quantum later, Lemma N with a disclosed $vr$ or false roots, Theorem B″, Section 6, and the device of S5, which proves instead of signing.

## 8. Costs

[One program](../../code/systems/flat-ledger-memos/prices.py) prints the figures of this section. Its inputs are the measured sizes of proofs and the models cited below.

### On chain

Take the payment of Section 1, with no loan. With no memo it takes 908 bytes in a full block, as on the base page. A repeat adds 58: a thin part of 40, 16 more in part 0, whose encrypted value the 908 already count, and 2 for lengths. A first contact adds a further 77 bytes, for its label and its entry in the seal, and the 1,088 of the ciphertext. Each ciphertext would be 320 bytes shorter with ML-KEM-512, and 480 longer with ML-KEM-1024.

| Bytes per payment | Stateless memos | Channel memos |
|-|-|-|
| Repeat, 910 per block | 2,076 (2,038) | 966 (928) |
| First contact, 910 per block | 2,076 (2,038) | 2,131 (2,093) |
| Repeat, 75 per block | 5,103 (3,566) | 3,993 (2,456) |
| Repeat, varying blocks | 2,206 (2,115) | 1,096 (1,005) |
| The same with a third input | 4,734 (4,644) | 1,370 (1,280) |

"Varying" blocks have no cap on their sizes, which are exponentially distributed with mean 910, and one of more than 1,024 payments takes several block proofs. A third input puts a payment in class 4, where stateless memos must also give each filler a ciphertext. For its share of the block proof, that row takes class 2 on a chain twice as old, whose circuit is as large. The figures in parentheses use the shorter proofs of [set W](../quantum-proofs/quantum-ledger-reductions-set.md), a parameter set for the variant with an encrypted witness. They rest on the sketch of Section 7, on [the polynomial-multiplier test](../short-proofs/reed-solomon-polynomial-multipliers.md), and on the count at the Johnson radius in set W's Lemma S16.1(j).

In a full block, a repeat thus takes 53% less than a stateless payment, and with one first contact in five the mean payment takes 1.2 kB. Posts cost extra, since each is a payment of its own, with its own approval. With a post each month and a send each day, they add 49–66 bytes per send with 0.5–1 kB of state, or 83–100 with another kilobyte for channel keys. With the larger posts, that mean payment saves 38%. A weekly sender with the same posts pays seven times as much for them per send, and saves 11%.

With the same 58 bytes of memo, [our model of Tachyon's sizes](../../code/shared/tachyon-sizes/) gives a merged payment about 0.83 kB in a full block, or 1.0 kB if it makes a third new note. So channels bring the flat design within about a sixth of Tachyon on the same shape. At 75 per block Tachyon takes about 1.05 kB, and a repeat takes nearly four times as much.

None of this shrinks the proofs. Depending on how old the chain is, a wallet still uploads 644–841 (334–430) kB. Our estimate for Tachyon is about 7.0 kB, for [a payment with its 6.2 kB proof](../../conventions.md#tachyons-sizes), whether or not the proof is to be merged.

### What a wallet reads

The table is for ten payments per second, or 750 per block. The flat wallet has one account, 30 channels and twelve notes, and runs three sessions per day. Its sends and Audits come on top.

| | Stateless memos | Flat wallet |
|-|-|-|
| A day | 1.2–2.3 GB | 9.0 MB |
| A scan from the seed, on a chain ten years old | 4.5–8.3 TB | 82 GB |

The stateless figures follow S9 of [the supplement](flat-ledger-theorems-details.md). They run from a wallet that trusts the miners, with ML-KEM-768, to one that validates, with ML-KEM-1024. A day's reads fall about 140 times below the low end, but the flat wallet believes its servers.

We price private lookups with [the model](../../code/wallets/file-keeping-wallet/light_wallet_reads.py) made for the recursive wallet, whose Section 12 describes it. A session on 1,024 blocks takes 2.7 MB: 0.3 for the top bits of the labels, 0.4 for twelve positions, and 2.0 for 128 tags and nullifiers, two first contacts and four rows. History and block roots add 0.3 MB per day, and the passes on span trees 0.6. A send adds 1.3 MB, for a lookup of the wallet's own nullifiers and the block roots of two servers, and may force a full session. An Audit of two rounds takes 0.8 GB per year of chain. Headers of 1,500 bytes would add 1.7 MB per day.

The flat wallet's figures count both directions: 3.4 of the 9.0 MB are queries and keys that it uploads. They leave out the servers' work. With slots and pads, the four tables that a session on 1,024 blocks reads privately take 4.7 GB, and a server builds them again at each tip.

To find its rows, the scan reads only the heads, the lengths and the 16 bytes by which an account recognizes its own payments, which are $`[a]_{12}`$ and the four bytes of part 0. With one first contact in five that is 26 bytes per payment, or 8 GB per year of chain. To check these against the roots it must read all that the note tree hashes, 536 bytes per payment or 169 GB per year. A wallet that restores from a post avoids the scan, but shows the server when its notes were born, unless it fetches rows from every period of the chain. [The page on keeping state](../wallets/file-keeping-wallet.md) sets the main figures beside the recursive design's.

### Validators, and floods

At 910 payments per block, each span tree costs validators 89 MB and about two million hash calls, and archives grow by 37 GB more per year. A flood can be aimed at one victim. If a day's 2 MB blocks are filled with first contacts to one account, its owner has 3 GB of rows to fetch, and about $10^{11}$ more tags to try at every later Resync.

## 9. Why keep state, and related work

Could our wallets have channels and still keep no files? The chain itself would then have to decide whether a part is thin or fat. A proof would read the first contact's leaf, and a channel would have a minimum credit and a lifetime. But the kind of a part is public, and it would now depend on facts that should be secret. An attacker withholds a fat release, mines one other payment, and waits for the retry. The retry is thin exactly when the two payments had the same account and payee.

The idea of one KEM ciphertext per channel, with tags derived from its key and wallet state posted on chain, comes from [Tachyon](../../01-tachyon.md)'s payment flow. Finding notes by trial decryption goes back to Zerocash, by [Ben-Sasson et al.](https://eprint.iacr.org/2014/349), and Zcash's Sapling and Orchard combine it with many diversified addresses per account. The fuzzy message detection of [Beck, Len, Miers and Green](https://eprint.iacr.org/2021/089) and the oblivious message retrieval of [Liu and Tromer](https://eprint.iacr.org/2021/1256) hand that search to a server instead, with no channels. [Chapter 9](../../09-delivery.md) compares such routes, and [the recursive wallet's page](../wallets/stateful-light-wallet.md) names other relatives of channels. In Lelantus Spark, [Jivanyan and Feickert](https://eprint.iacr.org/2021/1173) derive a coin's masks from a nonce, much as we derive $rcm$. Our labels follow SIV, the deterministic authenticated encryption of [Rogaway and Shrimpton](https://eprint.iacr.org/2006/221).

Several of our pieces do not depend on this ledger: the digest $sa$, labels, masks and checks, the seal, KEM randomness from the seed and the string, and the use of Peek in a privacy proof. The second leaf, the subtree for each block and part 0 may be useful with stateless memos too.

## 10. Models

We ran the design in [small models](../../code/systems/flat-ledger-memos/), with ideal signatures and KEM and, unless we say otherwise, ideal proofs. They test the logic of the rules, and no hop, probability or running time.

**Privacy.** A symbolic model runs the real and ideal worlds of Section 5 side by side, and checks that Sim has a whole witness for each open plan. The worlds matched in all 300 random scripts, and in 150 more with unsound proofs. Of 95 deliberate changes to the scheme or the model, 88 caused a mismatch within 100 scripts, and two more under scripted attacks. The other five drop a hash input or halt that another backs up. The runs cannot see a leak in anything that the ideal world copies from the real one. The leak of Section 9, for example, would not show.

**Funds.** A model with real hashes and the layout of Section 3 faced malicious hosts, forks, lies, wipes and copies. It showed no fault in 1,000 scripts, and every attempt to recover a hidden output succeeded.

**The reader.** A symbolic model has one channel, a payer that follows Parent, withheld versions, forks, and a reader with needs, heights, rounds and rewinds. It missed none of 4,306 notes in 200 runs, as 4.2 says. Eight of nine changes to the rules made it miss notes. One of them tests for forks at the last tip, and not at the greatest height read.

**The sender.** This model has the rules Meet and Parent and the four cases of dead plans on real bytes, and reads by a true scan. Wipe appears only in aimed traces. A post is only a length, a server's only fault is to omit rows, and the model has no private lookups, history or passes. In random play with forks within $\varphi$, none of 3,006 payments was paid twice, hidden or frozen. Deeper forks hid a payment in 3 of 96 scripts. Random play misses the ways to pay twice that Section 6 lists, so we also aimed traces at single rules. A doubted request whose wipe set lacked the lost plan's inputs paid twice in 19 of 90 runs, and in all 90 with a sweep. A canceled doubted request, asked again, paid twice in none of 40 runs, in all 40 if the mark was not passed on, and in 20 if a dropped plan lost its line. The other traces paid twice only when a rule was removed.

The sender's model also shows how much Theorem 5(c) owes to calm. We compared pairs of worlds that differ in a payee, an account or whether a payment has a payee at all. Undisturbed, they all looked alike. With withheld payments, retries and forks, about two thirds could be told apart, most of them because a repeat waited for its parent in one world and not in the other.
