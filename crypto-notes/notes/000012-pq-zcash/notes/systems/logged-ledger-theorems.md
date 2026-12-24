# A shielded ledger whose proofs strangers can merge, with no oracle in any circuit

[Tachyon](../../01-tachyon.md), the proposed next protocol for Zcash, lets anyone merge the proofs of many payments into one. It does so by recursion, in which a circuit verifies earlier proofs and so computes the hash that derived their challenges. That takes us out of the random-oracle model, which has no succinct proofs about its own oracle, as [Barbara, Chiesa and Guan](https://eprint.iacr.org/2024/728) show. So recursive designs usually [assume that witnesses can be extracted](../../07-recursion.md). A ledger can merge proofs without that assumption, if a few digests of every proof stay on chain.

Validators then query the oracle themselves, and no circuit has to. [The logged design](logged-design.md) is a shielded ledger built on this idea. Here we specify it and prove it safe against classical attackers, given ideal oracles, a collision-resistant hash and correct circuits. The digests, ten of 60 bytes, cost 0.6 kB per payment, and the bound on creating value from nothing is 120 bits, or 111 once merging is switched on.

## 1. The ideas and the results

### Five ideas

**Leave the digests on chain.** In each round of a hash-based proof, the prover hashes what it has sent to a digest, and the oracle turns the digest into a challenge. We split such a proof into its digests, the *stub*, and everything else, the *body*. Validators derive the challenges from the stub. Checking the body against them takes only arithmetic and an ordinary collision-resistant hash, so a circuit can do it. A block holds the stubs and a *block proof* that all the bodies pass, and the bodies are thrown away.

**Make each merge show a little of its witness.** A stranger, who shares no secret with any payer, can likewise prove that four bodies pass. This *merge proof* has a stub and a body of its own, so it can be merged again. The difficulty is extraction. The Merkle trees in these proofs use no oracle, so the extractor has to rerun the attacker many times and collect openings. But a child's openings lie inside its parent's witness, which takes many reruns in turn, and the cost multiplies at every level.

So a merge proof arranges its witness as a matrix $\Omega$ and publishes one field element, $a\Omega a'$, for vectors $a,a'$ that the oracle chooses. Each rerun in which the attacker tells the truth gives another linear equation in $\Omega$, and enough equations give $\Omega$ itself. They can be read off the chain with no help from any parent. Reruns therefore nest only two deep, however tall the tree of merges is.

**Keep short values away from the reruns.** An attacker that does work $T$ may be rerun from each of its queries, so the extractor does about $T^2$. The hashes that it meets must resist that much work, which is why ours have 60 to 64 bytes. Nullifiers, the values that mark a coin (a *note*) as spent, can still have 32. A proof computes a 64-byte value, the chain shows a 32-byte *name* for it, and the block proof connects the two. No circuit ever verifies a block proof, so it can use an oracle throughout and be extracted with no reruns. Names then have to resist only work $T$.

**Sign by opening one commitment twice.** A *device* holds the user's seed and approves payments, and an untrusted *host* drives it and does the heavy proving. The public key is a 47-byte image of a 32-byte secret key. The host proves that a commitment contains one of the account's public keys, and the device's *approval proof* shows that the same commitment contains the image of some secret key. Neither proof reads the other, so once the payment and its signers are fixed they can be made in either order. In the security proof we swap the public key for a random string, which almost surely is the image of nothing. A forger then has to prove a false statement.

**Add up round a ring.** Hash commitments cannot be added, as Tachyon's value commitments can. So the pieces of a large transaction form a ring, and each passes a hidden running sum to the next. The ring closes only if the transaction balances. It also counts the signers of a shared account.

### What we prove

The ledger has two stages. In the *first stage*, block proofs check the payments' bodies directly. A one-way upgrade starts the *second stage*, in which strangers can also merge proofs, and can *cut* a payment out of a merge with no new proof.

Theorem M (Section 4) is the extraction theorem, and Theorem A (Section 6) turns it into safety. Suppose that an attacker, even one who knows every seed, creates value, spends a note twice, or keeps an approved payment's transaction id while altering the payment beyond the fee cap and deadline that the device allowed. Then either it was very lucky with the oracles, or our extractor can use it to find a collision.

Theorem A's second part covers victims who are fixed in advance, keep their seeds secret and use devices that follow the specification. Their notes cannot be spent without enough approvals or be frozen, and their wallets do not miss an approved payment. This also rests on a PRF, AES and the correctness of a KEM, and it holds however often the devices sign, as long as that work is counted in $T$. Both parts hold across upgrades of caps, prices and proof types, within rules fixed before genesis.

Privacy (Theorem B, Section 7) comes with a proof sketch, which loses a factor of $2^{73}$ on the KEM. Against quantum attackers, the first stage has a proved bound on creating value and a sketched one on theft (Section 8). With ideal values and without the KEM's term, they reach 1/2 near $2^{63}$ and $2^{60}$ queries, and they are vacuous once honest work, such as wallets' scans, reaches $2^{79}$ steps. Both end, for all notes, when the second stage begins, and a quantum bound for the second stage is an open problem.

In the table, "120 bits" means that our bound reaches 1/2 at $2^{120}$ work. We take the oracles, the PRF and AES as ideal, and collisions to cost $2^{240}$ on the wide hashes and $2^{127.5}$ on names. The bound on theft is for $2^{30}$ keys. The bound on missed payments, which has no row, adds a term for the KEM's failures that leaves 68.9 to 86.9 bits with shared accounts, depending on the KEM. Section 9 has these and other readings. The sizes are for a payment with two inputs, a payee and change, on a chain that is 10 to 20 years old. The bytes on chain and after merging come from [a model of a block's bytes](../../code/systems/logged-design/bytes/tables.py), fitted to the block proofs of a prototype on a toy chain. The uploads are [the prototype's](../../code/systems/logged-design/chain/times.out), and 910 of them make the 171 MB.

| | First stage | Second stage |
| --- | --: | --: |
| Bound on creating value | 120 bits | 111 bits |
| Bound on theft from victims fixed in advance | 114 bits | 111 bits |
| On-chain bytes per payment, at 910 per block | 946 | 902–1,030 |
| The same, at 75 per block | 1,615 | 1,230–1,353 |
| The same, at 16 per block | 3,602 | 2,380–2,477 |
| A wallet's upload, of which the device makes 30 kB | 188 kB | 186 kB |
| Sent to the maker of the block proof, for 910 payments | 171 MB | 1.3–54 MB |

The on-chain bytes include a share of the block proof, which has 22 to 90 kB for up to 910 payments. The ranges run from one merger for the whole block to one for every four payments. The mergers still have to receive all the uploads, and in a large block they add to the total proving work. [Tachyon keeps](../../code/shared/tachyon-sizes/tachyon_sizes.py) 775 bytes of the same payment at 910 per block. The sizes leave out the encrypted memos through which our wallet finds its notes. These [add](../../code/systems/approval-count-bounds/lengths.py) 902, 1,222 or 1,702 bytes with ML-KEM-512, -768 or -1024.

### The price

Stubs on chain make a proof recognizable, and the tree of merges is public. A proof stays bound to its bytes and to the state of the chain that it cites. The host itself proves that its note is unspent, for each past epoch of 28 days, so uploads grow with the chain's age, and our largest circuit lasts until year 40.

A transaction has one host and spends from one account, and it partly shows how many members signed. Sums and signatures are checked only through proofs. The device has to run a prover, and a fault that makes it reuse its randomness leaks its key (Section 5). A skipped instruction can also [alter the txid that the device shows](logged-design.md#the-device-in-emulation) for approval. Wallets keep no state, so at 910 payments per block they [scan](../../code/systems/logged-design/scan/scan.py) 2 to 3 GB per day, and some of their addresses can be linked. [Our relay policy](../wallets/pool-relay-flooding.md) does not relay strangers' merges, so a miner chooses its mergers.

## 2. Model and assumptions

Three supplements continue this page, and we cite their sections by number: [S1](logged-ledger-theorems-soundness.md#s1-formats-and-constants) (formats), [S2](logged-ledger-theorems-soundness.md#s2-the-group-proof-and-the-merge-proof) (group and merge proofs), [S3](logged-ledger-theorems-soundness.md#s3-the-approval-proof) (approval proofs), [S4](logged-ledger-theorems-soundness.md#s4-the-block-proof) (block proofs), [S5](logged-ledger-theorems-soundness.md#s5-oracles-from-one-block-calls) (oracles), [S6](logged-ledger-theorems-pruning.md#s6-running-the-ledger) (pruning, upgrades and coins), [S7](logged-ledger-theorems-pruning.md#s7-devices-hosts-and-wallets) (devices, hosts and wallets), [S8](logged-ledger-theorems-pruning.md#s8-privacy-a-sketch-of-theorem-b) (privacy), [S9](logged-ledger-theorems-stages.md#s9-the-first-stage-and-quantum-attackers) (the first stage and quantum attackers), [S10](logged-ledger-theorems-stages.md#s10-parameters-classical-bounds-and-costs) (parameters and costs) and [S11](logged-ledger-theorems-stages.md#s11-what-is-forced) (what is forced).

### Oracles, work and collisions

$G,G',G''$ are independent random oracles, tagged by use, with answers of 32 bytes or more. $G$ gives challenges and derives keys, $G'$ serves block proofs, and $G''$ gives constants and is never programmed. $H$ is a fixed sponge with 64-byte output, and AES is a fixed cipher. Circuits may compute these last two. No relation, circuit, KEM or signer of the *transparent pool* (Zcash's public coins) calls an oracle, or the cipher from which the oracles are built.

$T$ is a strict bound on the total work of all parties, precomputation included, on a classical machine with free memory. A unit is one permutation call, query or parsed field, so the numbers of queries to $G$ and $G'$ satisfy $Q+Q'\le T$. A long answer is filled in on demand, once for all the reruns that start after it was drawn.

Since $H$ is fixed, some program simply prints a collision. Following [Rogaway](https://eprint.iacr.org/2006/281), we therefore build explicit collision *finders*, which take no advice, from the attacker. A finder has *work factor* $W$ if it succeeds with probability at most its expected time over $W$. We write $`W,W^{*},W_d,W'`$ for the work factors of collisions of $H$ on 64 bytes, on 62 bytes, on the $d$ bytes of a digest (here 60), and on 255 bits. The last is one finder for all the calls that are cut to 32 bytes: it compares bits 1 to 255 of their outputs, which for a name are its free bits. Suppose that repeating a finder for $L$ steps, with one restart at a uniform step, succeeds with probability at most 1/2. We call $L$ a *level*, and $L/\sqrt{2}$ is then a work factor, by Lemma 4 of [the ledger theorem without merging](ledger-theorem-no-oracle.md).

### Interactive oracle proofs

Our proofs are compiled from interactive oracle proofs (IOPs). An instance has a statement $x$ and *ports*, values that the proof shares with its parent and that stay off chain. The prover first commits to $\ell$ columns, and its later messages are read whole. A uniform challenge $\rho_i$ follows message $i\le r$, and the last one names the columns that the verifier reads. We write $\mathrm{cov}(j)$ for the largest probability that they all lie in a given set of at most $j$ columns.

A *bad set* for $\rho_i$ holds the challenges on which a cheater gets lucky. It has density at most $\varepsilon_i$, and is fixed by the instance, the columns, the messages up to $i$ and the earlier challenges. We use three properties.

- **(K), knowledge.** Suppose that no $\rho_i$ with $`i<r`$ is bad, and that the accepted $\rho_r$ have density above $\varepsilon_r$. Take any columns at distinct positions, each opened by an accepted transcript with these messages and challenges, among which the committed columns outnumber the others by at least $\bar{k}$. From them and the messages, a decoder finds a witness. This is (CK+) in Section 1 of [the page on rewinding extraction](ledger-theorem-extractor.md).
- **(S), soundness.** There are bad sets for all rounds, outside which acceptance implies that a witness exists.
- **(Z1), simulation.** The messages and opened columns can be sampled with their honest distribution from the instance and the challenges, in the prover's time on every input.

### Assumptions

Every statement here and in the supplements is made under [the list of assumptions](logged-design-premises.md), which spells out the following and fixes the exact reading of encodings, ranges and rules.

**The oracles are ideal.** S5 builds them from one-block BLAKE2b calls, in the weakly ideal cipher model of [Luykx, Mennink and Neves](https://eprint.iacr.org/2016/827) (their Theorem 1). A rerun then takes time $4T$, and we call the figures that pay for this *bridged*. Using a real function remains a heuristic, whose limits [Bartusek et al.](https://eprint.iacr.org/2019/997) and [Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118) explore. Two features of our proofs bear on it. Our relations compute the hash with which they are committed, and block proofs leave the inner rounds of its permutation uncommitted, a shape that the second paper treats (S4).

**The hash.** $H$ is TurboSHAKE256. From Claim 1 of [Bertoni et al.](https://eprint.iacr.org/2023/342) we take, with no margin, the levels $2^{255.5}$, $2^{248}$ and $2^{240}$ for 64, 62 and 60 bytes, and $2^{127.5}$ for names. This is the *full* reading, and the *capped* reading takes $2^{240}$ for all three widths. The term $\mathsf{prf}$ is the advantage against $H$ as a PRF under up to $T$ uniform 32-byte prefixes (see [Daemen et al.](https://eprint.iacr.org/2024/1618)).

**AES and the KEM**, for Theorems A(b) and B. The term $\mathsf{prp}$ is the advantage in time $T$ against AES-256 on three or seven fixed blocks. The KEM is ML-KEM, with the properties of Section 7, whose games are stated after S7.5.

**The circuits are correct.** Their constraints hold exactly when the stated relations and tests do, and the check of each body can be expressed in the merge proof's gates. This comes down to a finite, mechanical check of the circuits' tables, which the theorems take as a hypothesis. Programs test it on the prototype's own tables. They read those of [the group and approval proofs](../../code/systems/logged-ledger-theorems-soundness/tables) in both stages and those of [the slots of merge proofs](../../code/systems/logged-ledger-theorems-soundness/slots) on one record of each kind, at all three capacities, and they compare [the items of block proofs](../../code/systems/logged-design/chain/seal) with their tests on sampled records. Part of the check on group proofs is sampled too (S2).

**The system.** The transparent pool is sound and the firmware is deterministic, as (Tr) and (Bd) say below. One set of genesis choices is tried, and an upgrade's name stands for one set of rules. Seeds are uniform. Screens, archives and the stores that hold a shared account's members are truthful, and wallets validate the chain. For privacy, users decide when they create a key or a value whether they may later disclose it. There are no faults and no timing leaks.

The four proof systems, with parameters of our own choosing, are in Section 5 and S2 to S4. They rest on [the polynomial-multiplier test](../short-proofs/reed-solomon-polynomial-multipliers.md), [the random-modulus proof](../short-proofs/random-modulus-rows.md), the [block proof](../short-proofs/flat-block-proof.md) and [theorems](flat-ledger-theorems.md) of the flat design (the ledger without merging that this one extends), and Part 9 of [an instance of the merge proof](../recursion/merging-cutting-proofs-instance.md).

## 3. The ledger

Notes, nullifiers, anchors and mints follow the Zerocash of [Ben-Sasson et al.](https://eprint.iacr.org/2014/349) and Sapling. Actions and bundles follow Orchard.

### Hash calls, keys and notes

$`H_{\mathrm{tag}}(y,y';i)`$ is one call of $H$ on two 64-byte words, a number $`i<2^{51}`$ and a tag, which stands last. Short fields are filled with zeros, encodings are injective, and secrets come first. Tree nodes have 64 bytes, and their calls name the tree and the height. Some tags take longer inputs, whose lengths are fixed by the type or the number, or give longer output (S1). We write $`[y]_j`$ for the first $j$ bytes of $y$. Its name, $\mathrm{name}(y)$, is $`[H_{\mathrm{nm}}(y)]_{32}`$ with bit 0 set to the complement of bit 1, so that it is never all zeros or all ones.

The 31-byte *parameter id* $pid$ digests all choices made at genesis. A *branch* names the rules in force from one upgrade to the next (S1). A proof's *type* ty is a $G$-digest of $pid$, the branch, the proof's role, its IOP and all its tables. Types come from a finite trusted family, those of S2 to S4 at the parameters of S10. A dot, as in $G(y,\cdot)$, stands for a role that is used nowhere else.

$F(z)$ is AES-256 under the key $z$ on three fixed blocks, with the last output byte set to 0. $P(k)$ is the same on seven blocks, with every byte kept. Let $`\mathbb{K}=\mathbb{F}_{2^{128}}`$, and let $M\in\mathbb{K}^{7\times 3}$ be the Hankel matrix on nine elements of $G''(pid)$. The commitment that device and host share is

```math
\mathrm{Com}(y;k)=P(k)\oplus My.
```

Correct circuits must contain this very $M$. With a zero matrix the commitment would ignore the key, and nothing would prevent theft. So whoever loads the circuit files must recompute $M$ and refuse files that name any other matrix, as [the Lean validator](lean-validator-trust.md) does.

- The *key* named $kid$ is $ask=G(\text{seed},\cdot,pid,kid)$, with public key $vk=F(ask)$ and *leaf* $`H_{\mathrm{kd}}(H_{\mathrm{vk}}(\mathrm{alg}\Vert vk),\mathrm{uw})`$. Here $\mathrm{alg}$ is a constant, and $\mathrm{uw}$ is the *upgrade word*, a field reserved for a later change of signature scheme. Devices and hosts set it to 0, and validators do not test it.
- An *account* is given by a *policy*: a threshold $t$, the leaves of $N\le 16$ keys at *seats* $`ps<N`$, and a *viewing root* $vr$, from which the account's viewing keys and addresses derive. The leaves lie in a tree of depth 4 under the tag pn, filled up with *pads* $`H_{\mathrm{pp}}(0,0;ps)`$. With its root $rt'$ and $hv=G(vr,\cdot)$, the account's digest is $`kd=H_{\mathrm{po}}(rt',hv;2^t-1)`$. A *solo* account has $t=N=1$ and takes $vr$ from the seed. A *shared* one has $t\ge 2$ and is founded as in S7.
- An *address* hides $kd$ behind a blind $bl$ and adds a nullifier key $nk$. It has $`ak=H_{\mathrm{ak}}(bl,kd)`$ and $`pk=H_{\mathrm{pk}}(ak,H_{\mathrm{nk}}(nk,pid))`$.
- A *note* of value $v$ and randomness $rcm$ has the owner $`ow=H_{\mathrm{ow}}(rcm,pk)`$ and the commitment $`cm=[H_{\mathrm{cm}}(ow,\psi\Vert j\Vert pid;v)]_{62}`$. The string $\psi$ identifies what made the note and the byte $j$ says which output it is, so that no two notes are equal. The 64-byte word $\mathrm{wd}(cm,\beta)$ appends a birth epoch $`\beta<2^{12}`$ and a class, always 1. Put $cw=\mathrm{wd}(cm,0)$.
- As in Tachyon, a note has a different *nullifier* in each epoch $`f<2^{10}`$, which lets validators [forget old ones](../../05-sets.md). With $`mk=[H_{\mathrm{k}1}(nk,cw)\oplus H_{\mathrm{k}2}(rcm,cw)]_{32}`$ and $`y_f=H_{\mathrm{nf}}(mk\Vert pid,cw;f)`$, it is $nf_f=\mathrm{name}(y_f)$. A *dummy* input, which spends nothing, takes $`y_f=H_{\mathrm{dm}}(s\Vert pid,0;f)`$ for a string $s$.

The values $ask,vr,k,bl,nk,rcm,s,\psi,\theta$ have 32 bytes, as do keys and digests of $G$ whose size we do not give. Both $hv$ and $\mathrm{uw}$ have 64.

### Time and state

Block $h$ lies in the *epoch* $\mathrm{ep}(h)=\lfloor h/E\rfloor$, where genesis is block 0 and $E=2^{15}$, or 28 days at 75 s per block. A payment is proved against an *anchor* $l$, the state after $l$ blocks, and can be mined in the blocks $`l\le h<l+\Lambda`$. The anchor's *index* is $e=\lfloor\max(l-\gamma,0)/E\rfloor$. We take $\gamma=512$ and $\Lambda=4096$. The bit $p$ is 1 if block $l+\Lambda-1$ lies past epoch $e$, and 0 otherwise. As $\gamma+\Lambda\le E$, we have $e\le\mathrm{ep}(h)\le e+p$. So an input proves that it was unspent before epoch $e$, and shows validators its nullifier $nf^0$ for that epoch and, if $p=1$, its nullifier $nf^1$ for the next.

The note tree has depth $25+15$, with one subtree for each block, empty leaves 0 and root $rt_l$. The notes that a block's coinbase makes are its *mints*. The subtree of block $h$ is filled first with the mints of block $h-100$, and then with the outputs of block $h$. A new commitment $cm'$ enters as the leaf $\mathrm{wd}(cm',\mathrm{ep}(h))$.

$`\mathcal{N}_f`$ is the set of nullifiers inserted in epoch $f$. Its *epoch tree* sorts them as integers, with 0 put before them and $2^{256}-1$ after, two values that no name takes. A leaf holds four entries of this list, hashed under a tag of its own, and adjacent leaves share one, so every gap between neighbors lies inside a leaf. The last leaf is filled with $2^{256}-1$, and is followed by pad leaves that contain no gap. When the epoch closes, validators fix $rec_f$, which lists the *subroots*: the nodes at height 19 that are not all padding. These are chained as $hist_0=G(pid)$ and $`hist_{f+1}=G(f,hist_f,G(rec_f))`$.

The first stage admits no merge proofs, and adds two things that serve only its quantum bound (S9). One is clause 6 below. The other is $zid_l$, a $G'$-digest of all leaves below $l$ and of $`\mathcal{N}_0,\ldots,\mathcal{N}_{e-1}`$, which goes wherever $rt_l$ is hashed or listed. The branch that starts the second stage drops both for good.

### Bundles

A *bundle* is a whole transaction. It has $`2\le n<2^{12}`$ *actions*, each with an input, an output and an opaque *part* of the memo. The actions are indexed $(g,j)$ with $`j<2`$, and fill a *ring* of $C=\lceil n/2\rceil$ *groups*. Output $(0,0)$ is the change. If $n$ is odd, action $(C-1,1)$ is *off*. It has no bytes, and the validator V fills in its output and nullifiers from $ow=v=s=0$; of the tests below, only clause 3, Tie and block proofs read them.

A bundle may also have a transparent part $tp$. The amount $vbal$ leaves the shielded pool if it is positive, and enters if it is negative. The word $id$ identifies the first transparent input injectively, and is 0 exactly when there is none.

Each group commits to what it does in a *descriptor*, which the next group will open. Let $w$ be the value of the group's output 0 before the fee, $cap$ the largest fee allowed, and $`l_{\mathrm{max}}`$ the last anchor allowed. Let $`ow^{*}`$ be the change's owner $ow_0$ if $g=0$, and 0 otherwise. Five chained calls hash these with $id$, the two inputs and the account:

```math
D_g=H_{\mathrm{D}}(H_{\mathrm{D}}(H_{\mathrm{D}}(H_{\mathrm{fe}}(H_{\mathrm{fe}}(ow^{*},w\Vert cap\Vert l_{\mathrm{max}};0),id;1),cw_0;1),cw_1;2),kd;3).
```

The descriptor adds a blind $\theta$ and the state that travels round the ring. That is a 64-bit running sum $\sigma$, a 16-bit set $acc$ of the seats that have signed, and a 16-bit countdown $rem$ of the signers still needed:

```math
B_g=H_{\mathrm{B}}(\theta\Vert\sigma\Vert acc\Vert rem,D_g;n+2^{12}g),\qquad a_g=\mathrm{name}(B_g).
```

The chain shows $a_g$. The group's outputs take $`\psi_g=[H_{\mathrm{bn}}(H_{\mathrm{bn}}(a_0,\ldots,a_{C-1};C);g)]_{32}`$, where S1 gives the exact numbers that bn takes.

The message that devices approve is the *txid* $m$, a 32-byte hash under the tag tx. It covers $pid$, the branch, $n$, the number $R$ of approval proofs, $vbal$, all $a_g$ and all outputs $cm'$ but the change. It also covers $`\mu=[H_{\mathrm{fm}}(\text{part})]_{32}`$ for every part, and the fm digest of the expiry and of $tp$ less its signatures. The anchor, the fee, the change and the nullifiers are left unsigned. So a host can prove again at a later anchor or a higher fee, up to $`l_{\mathrm{max}}`$ and $cap$, with no new approval.

A bundle's *core* replaces each part by its $\mu$ and its length, and drops the signatures. Proofs read only cores. A *plan* is the signed data with openings of all the $B_g$.

The coinbase is not a bundle, and makes notes without proofs. *Mint* $`i<2^{10}`$ of block $h$ is $(ow,iv,v)$, with $iv$ opaque and $`v<2^{51}`$. Its note has $`\psi=[H_{\mathrm{bn}}(h;\lfloor i/256\rfloor)]_{32}`$ and $j=i\bmod 256$. The balance $pool$ is the sum of all mints listed, less $\sum(vbal+\mathrm{fee})$.

### What a group proves

The statement of group $g$ is $x=(\text{core},rt_l,hist_e)$, with the $rec_f$ that $hist_e$ names, and $g$. The fee and $vbal$ read as 0 if $g>0$. A prime on $g,\theta,\sigma,acc,rem,B$ or $a$ marks the previous group, $g-1\bmod C$, and one on $cm$ or $v$ marks an output.

The ports are $y_j^0,y_j^1,B,B'$ and the commitment $rk$. A test outside this proof, *Tie*, connects them to the chain: $nf_j^i$, $a_g$ and $a'$ are the names of $y_j^i$ (for $i\le p$), $B$ and $B'$, and $y_j^1=0$ if $p=0$. Everything else is witness, including a bit that says whether each input is *real*. The relation has these clauses.

1. *Inputs.* $`\beta<2^{12}`$. A real input has a $cm$ computed on $kd$, a path from $\mathrm{wd}(cm,\beta)$ to $rt_l$, and $`y^i=y_{e+i}`$ for $i\le p$. A dummy has $v=0$ and $cw=0$, and computes its $y^i$ under dm.
2. *History.* For a real input and each $`\beta\le f<e`$, the nullifier $nf_f$ lies strictly between neighbors in a leaf that climbs to one subroot, either of $rec_f$ or over pads only. A type of *capacity* $K\ge e$ always makes $2K$ such reads, and those that are not needed are idle (S1).
3. *Value.* Each $`cm'_j`$ is computed from $`ow_j,\psi_g,j,v'_j`$, where $`v'_0=w-\mathrm{fee}`$. All values lie in $[0,2^{51})$, $\mathrm{fee}\le cap\le w$ and $`l\le l_{\mathrm{max}}<2^{56}`$. The running sum is $`\sigma=\sigma'+v_0+v_1-v'_1-w-vbal\bmod 2^{64}`$.
4. *Ring.* $B=B_g$, and $`B'=H_{\mathrm{B}}(\theta'\Vert\sigma'\Vert acc'\Vert rem',H_{\mathrm{D}}(D^{*},kd;3);n+2^{12}g')`$ for some $`D^{*}`$. The $id$ in $D_g$ is the one that V computes from $tp$. So neighbors agree on the account.
5. *Seat.* $`kd=H_{\mathrm{po}}(rt',hv;tm)`$ for an odd $`tm<2^{16}`$, and $rk=\mathrm{Com}(vk;k)$. The pair $(acc,rem)$ is one step on from $(acc',rem')$. Group 0 instead steps from $(0,tm)$, and requires $rem'=0$.
6. *Encrypted witness*, in the first stage only. Further ports $\nu,tg,ce$ hold a short form of the witness, encrypted under a 32-byte key $ke$ that the prover keeps to itself. They are there for the extractor of S9.

There are two kinds of step. A group that *takes no seat* copies $acc$ and $rem$. A group that *takes a seat* has $`g<R`$ and a path to $rt'$ from the leaf of $vk$ and $\mathrm{uw}$, at a seat $`ps<16`$. It turns bit $ps$ of $acc$ from 0 to 1 and halves $rem$, rounding down.

For example, with $t=2$ the countdown starts at binary 11. It takes two halvings to come back to group 0 as zero, and $acc$ stops one member from supplying both. In the same way $\sigma$ comes back to where it started only if the groups' net values cancel.

![A ring of three groups, two of which take a seat and have an approval proof](figures/logged-ledger-theorems-1.svg)

*A ring of three groups (five or six actions) with two signers.*

### Group proofs and approval proofs

A *group proof* is the seven-round IOP of [the random-modulus proof](../short-proofs/random-modulus-rows.md), applied to this relation (S2). Its columns are hashed behind 32-byte salts into a Merkle tree, and $`cr=H_{\mathrm{rt}}(rk\Vert\text{64 subroots of that tree})`$. We call $rk$ an *inner* port, since it lies inside $cr$. With $nx=G(\text{core},rt_l)$ and a 32-byte blinding key, the prover chains its messages:

```math
\hat{d}_1=H(\text{key}\Vert nx\Vert\text{other ports}\Vert cr;1),\qquad\hat{d}_i=H(\hat{d}_{i-1},H_{\mathrm{ms}}(nx\Vert\text{message }i;i);i).
```

Groups $8\bar{g},\ldots,8\bar{g}+7$ form an *octet*, which has one prover and shares one stub. Each $`\hat{d}_i`$ climbs a tree of depth 3 from position $g\bmod 8$. The siblings are unconstrained, and an honest prover puts 0 for absent groups. The top call holds a nonce, and its first $d$ bytes are the digest $d_i$. The stub is the list of the $d_i$.

The query of round $i$ is $`q_i=(\mathrm{ty},i,nx,hist_e,\bar{g},d_1,\ldots,d_i,lk_{i-1})`$, ordered as in S1. The answer $G(q_i)$ gives $b_i$ *grinding bits*, which must be zero, a 32-byte *link* $lk_i$, which forces the queries into order, and the octet's challenge $\rho_i$. The prover takes the least nonce below $2^{b_i+11}$ that grinds and gives a *plain* challenge, a condition of the random-modulus proof that nearly all challenges meet. V tests neither this choice of nonce nor plainness, though it refuses some challenges that are not plain (S1).

Verification splits in two, and the whole design rests on the split.

- *Derive* queries $G$ and runs the tests that read only its answers. It returns the *record*: the type, statement, stub, challenges and last link. Validators run it.
- *Check* takes a record, $g$ and a body, and runs the rest of the verifier. The only hash that it calls is $H$, so circuits can run it.

A body's *head* is the part that opens the first digest: the key, the ports other than $rk$, and $cr$, the siblings and the nonce. *Open* tests a head's lengths and its climb from position $g\bmod 8$ to $d_1$. With the head alone, a block proof can tie names to ports after the body has been merged away.

Each group $`g<R`$ also has an *approval proof*, a three-round IOP with one type per branch (S3). Its statement is $(m,g)$, its one port is $rk$, and its witness is a pair $(z,k')$ with $rk=\mathrm{Com}(F(z);k')$. It is compiled in the same way, with $m$ for $nx$ and $g$ for $\bar{g}$. It has $`d_i=[\hat{d}_i]_d`$ and $b_i=0$, and no $hist$, nonce or head.

Group proofs and approval proofs are the *leaf proofs* of the tree of merges. The *content* of $g$ is its group's record, together with that of approval proof $g$ if $`g<R`$. The predicate $\varphi$ says that the two have the same $rk$. A *release*, which is what a wallet sends out, is the bundle with its stubs and bodies. It is identified by $wid=G(\text{core, stubs, signatures})$.

### Merge proofs and block proofs

A merge proof follows [the page on merging and cutting](../recursion/merging-cutting-proofs.md), with the changes of S2. It is a *node* of the tree, and has four *slots* and eight rounds, or one slot and six rounds. A slot holds a content or another node, or is *void*. For each slot, the node proves that there are bodies that pass Check and $\varphi$. It has no port, anchor or secret.

The node's header $hd$ describes every slot $c$ by three things. Its *kind* is void, the types of a content, or a node type, and ty names the kinds that are admitted. Its *size* $\pi_c$ measures how much lies below it, for the extractor's sake. Its *label* is $G$ of the last links below it, with $g$ for a content and the native values for a node (S1).

The node reads the records in slot $c$ only through one *native value* $nv_c\in\mathbb{K}$, which V computes outside the circuit and which is part of the node's own record. That is what makes cutting free. A *cut* slot keeps its kind, size, label and $nv_c$, and everything below it is dropped, while the node's record and body stay as they were. A slot that is neither cut nor void is *live*.

To save bytes, a *batch* of nodes can share its digests. A node's $d_i$ is a triple of a 64-byte root, a depth of at most 8, and a position. The untruncated hash of its messages $1,\ldots,i$, the first being the subroots of its columns, climbs to that root inside the body. Anyone can be the *keeper* who builds these roots. The node's queries are $q_1=(\mathrm{ty},1,hd,d_1,\text{nonce})$ and $`q_i=(\mathrm{ty},i,lk_{i-1},d_i,\text{nonce})`$, and $q_3$ also holds the *evaluation* $\omega\in\mathbb{K}$ of its witness.

What strangers pass around is an *object*. It has cores, stubs, heads, a log of nodes, their roots, and the bodies of its *tops*, which are the contents and nodes that lie in no slot. Anyone may *join* two objects, cut slots, or *unite* two different cuts of one top, all with no proof. Anyone may *merge* tops under a new node, after which the groups' bodies shrink to heads.

Finally a *block prover* closes the object with block proofs (S4). Each is one proof over $G'$ for a list of *items*, of three sorts.

- A *full* item proves Check, $\varphi$ and Tie for a content. This is the *direct* path.
- A *head* item proves Open and Tie for a group that has been merged.
- A *top* item proves Check for a node.

A block's log and block proofs together are its *cover*.

![A block proof over a merge proof with three live slots and one cut slot, and over one payment on the direct path](figures/logged-ledger-theorems-2.svg)

*A cover. Blocks keep the shaded parts. The sizes are the prototype's.*

### The validator

To check block $h$, V first appends the mints that are due. It then runs V1 to V5 on each bundle in turn.

- **V1 (form).** The formats (S1), branch and expiry are right, $\min(C,2)\le R\le\min(C,16)$ and $`|vbal|<2^{51}`$. Also $`0<\mathrm{floor}\le\mathrm{fee}<2^{51}`$, where the minimum fee $\mathrm{floor}$ is the branch's price times the bytes of the bundle and its stubs. V computes $\mu,m,id,\psi_g,e,p$ and the type of least capacity $K\ge e$.
- **V2 (anchor).** $`l\le h<l+\Lambda`$, and the roots and tables are V's own.
- **V3 (nullifiers).** Input by input, V tests $`nf^i\notin\mathcal{N}_{e+i}`$ for $i\le p$, and inserts $nf^{\mathrm{ep}(h)-e}$ in $`\mathcal{N}_{\mathrm{ep}(h)}`$.
- **V4 (outputs).** V then appends the outputs.
- **V5 (challenges).** V runs Derive on all stubs, with the statements that it built itself.

It runs the other rules on every block, even one with no bundle.

- **V6 (cover).** V builds the content of every $`g<C`$ of every bundle. Each content is one full item, or else it has one head item, on its record, $g$ and $p$, and lies in one live slot on a live path to a top item. A live node has one parent or is one top item. Nothing else is live.
- **V7 (nodes).** V works upward through the log.
  - Types are the branch's. A slot's kind is admitted, is not void if the slot is cut, and is the child's if it is live. V recomputes labels, native values, queries and grinding bits. Challenges, depths and positions are in range, and a node's nonces are below $2^{b_i+8}$.
  - The size $\pi_c$ is 0 for a void slot and 8 over a content. It is $S'+\lceil S'/32\rceil$ over a live node whose sizes sum to $S'$, and at least 9 over a cut node. Each node's sum lies in $[8,2^{14}]$.
  - A live path has at most 16 nodes. Each node has a live content below it, and no two nodes have the same $q_1$.
- **V8 (roots).** Each pair of root and depth is listed once, and is used. No verdict reads another block's cover, except through the parent's header (V12).
- **V9 (block proofs).** All block proofs verify, on nonempty lists that fit their table of shapes (Section 5). The block's items are those on these lists.
- **V10 (room).** The inputs and appended mints number less than $2^{14}$. If the block has bundles or lists mints, then $h+100$ is below $2^{25}$ and lies in an epoch below 1,023. Bytes, groups, block proofs, nodes, items and checking time are within their caps (S1).
- **V11 (money).** (Tr) holds for each bundle and for the coinbase, in block order. The coinbase has no negative output, and with its mints it takes at most the subsidy and the fees, less what is burnt (the minimum fees, and a price for mints; S1). Also $pool\ge 0$.
- **V12 (header).** The header names its height and parent, covers all bytes, and holds $rt$ and $hist$ for anchor $h+1$.

**(Tr)** is what we ask of the transparent pool. It takes each input at most once ever, and only if the coin is unspent and mature and the input gives its true date. That date, which $id$ includes for the first input, is the coin's height, counted from 1, if its maker took no coin, and 0 otherwise (S1). The transparent pool pays out exactly $vbal$ more than it takes, in outputs that are never negative, and each owner authorizes $m$ after the tests of Approve below. It reads no nullifier, stub or cover, and reads other transactions' data only through its own state. It passes an empty coinbase, and it passes a bundle with no $tp$ exactly when $vbal=0$.

V prunes. It picks a depth $\delta$, keeps the data listed in Lemma 3 (S6) for $\delta$ blocks longer than it needs them, and never undoes a block at or below its highest adopted height less $\delta$.

### Device, host and wallet

The device is a function of its seed and a request, and S7 lists all its tests. *Addr* shows an address. On the user's approval, *Key* gives out $vk$, and pairing with a host gives that host $vr$.

*Approve* takes one policy and rebuilds every group of the plan. The inputs must be distinct and, like the change, lie on the policy's keys. Each other output is built from a whole address string, or is a *filler* with $v'=0$. Exactly $t$ seats are taken, the device's own in group $g$. The device tests its firmware id $bid$, the ranges, the balances and V1 on the signed data, and it shows the user what it hashed.

If the user approves, which our games log, the device *replies* with the stub and body of its approval proof. The prover's random tape comes from $H$ under the key $G(tn,\mathrm{ty},ask,k,m,bid,G(\text{request}),kid,g)$, where $tn=G(\text{seed},\cdot,pid,kid)$. So one firmware gives the same reply to a repeated request, and uses fresh randomness for any other. A bundle with no real input uses the $kd$ of a throwaway account, whose approval proof the host makes (S6 has an exception).

Two different programs on one tape could leak the key, so we assume **(Bd)**: among all programs that ever read these roles of the seed, $bid$ names one deterministic program, which runs this prover on disjoint blocks of the tape.

The host and the wallet are outside consensus (S7). They are *stateless*, in that their files are only a cache. Each is a function of the policy, Key's answers, the chain, the user's *intent*, 32 fresh bytes $fr$ ($fr'$ for a proof) and its *build*, a hash of its code. The host makes approval proofs on throwaway keys for the groups below $R$ that take no seat. For a dummy's $s$ it takes the first try $tr$ whose nullifiers are not yet inserted. It may also *lend* a plan to another prover.

An address comes from a 16-byte *locator* $lb$. This gives $bl$, $nk$, a value $sa$ that belongs to this address alone, and one of eight KEM key pairs $(dk,ek)$, which many addresses share. The address *string* is $(par,pk,ek,lb,sa)$, where $par$ names a released wallet format, and its fingerprint is $fp$. Mints are paid to a *handle* $(ow,iv)$ instead.

Part $J=2g+j>0$ of the memo is for the payee. It holds a KEM ciphertext $ct$ and, masked, the value, a text and $lb$. The note's $rcm$ comes from a secret $ss$, derived from the KEM's shared key and a digest of $ct$ and the string. Part 0 is for the payer. It holds $iv$ and, masked, $w$ and the *send records*, which say who was paid; their digest $\eta$ gives the change's $rcm$. *Scan* finds notes by *trials* of decryption under every $par$, and a *rebuild* tests a string against a send record.

## 4. Extraction under covers

A block shows no bodies, and a merged payment's body may never have reached the block prover. Theorem M says that we can nevertheless reason as if the attacker had handed over the witnesses of its groups. It adapts Theorem 1 of [the merging page](../recursion/merging-cutting-proofs.md) to octets, heads, shared roots and one evaluation for all slots. The letters $a,c,e,n,s,t,u,v,w,z,F,X$ are local to this section and follow that page, and $t$ bounds the number of columns read.

### What we need of the proofs

Each leaf type has (K) or (S). Under (K) the extractor will gather $v$ columns, of which $e$ may be wrong. So fix integers $v>e\ge 0$ with $v-2e\ge\bar{k}$ and $\mathrm{cov}(v-1)\le\varepsilon_r$, and put $\hat{w}=1+v/(e+1)$. Under (S) put $v=0$ and $\hat{w}=1$.

A node must be sound slot by slot, since the attacker chooses the native values of cut slots.

**(N)**, for a node type with $\bar{c}$ slots. The challenge $\rho_2$ holds a *point* $(a,a')$, uniform in $\mathbb{K}^{k_1}\times\mathbb{K}^{\bar{c}k_2}$ and independent of the rest of $\rho_2$ and of the other challenges. A *word* is a matrix $`\Omega=(\Omega_1|\ldots|\Omega_{\bar{c}})`$ with a $k_1\times k_2$ block for each slot. The block $\Omega_c$ parses into hints and a *slice*, a would-be body, for each record of slot $c$. It is *valid* if the slices pass Check and $\varphi$. For each $c$ there are bad sets for all rounds, which may depend on these records, and a word $\Omega$ fixed by the same data as the bad set for $\rho_2$. Outside the bad sets, acceptance with the right $nv_c$ and *any* other native values implies that $\Omega_c$ is valid and $\omega=a\Omega a'$.

Block proofs must be extractable with no reruns.

**(Se)** A deterministic *reader* of the log of queries to $G'$ returns bodies and heads that pass the tests of all items of accepted block proofs. This holds for any $G$, programmed or not, except with probability $`\varepsilon_{\mathrm{s}}\mathbb{E}Q'+2(T+1)^22^{-256}`$.

### The game

A *main line* $\mathcal{M}$ is a program that runs all parties, V and the readers, and tests all items on what the readers return. The readers *succeed* if all pass. $T$ bounds each run together with one decoding. At the end $\mathcal{M}$ outputs any list of *views* that pass V5 to V7 and V9. A view is a block of any fork or branch, or an object, whose heads and bodies are tested in place of block proofs. The views have $`N^{*}\le 2^{46}`$ slots, groups, approval proofs and items in all. On a few chains V10 gives this bound, and beyond that it is an assumption.

The proofs of Theorems A and B simulate honest provers by programming $G$, so we allow that, within limits. The *stem* of a leaf proof's query is the list of fields of its $q_1$.

**(Pg)** $\mathcal{M}$ decides whether to sample a new query before drawing the answer, and draws the grinding bits first. It programs only new queries of leaf proofs, sets the whole answer at first touch, and makes the link uniform given the past. It never programs on a stem that a sampled query holds. These rules cover every attempt of a simulator at a proof, including those that it discards.

A *pointer* is an answer of $G$ that later queries quote: a link, a label (nested ones too), ty, $nx$, or $hist$ and its parts. A *clash* is a newly drawn pointer that equals either an earlier pointer or a field already parsed as one. A run is *good* if nothing clashes and the readers succeed.

We cannot hope for the witness of a simulated proof, so the game says which proofs it wants explained. For a leaf proof, let $\tau_1$ be all that $`\hat{d}_1`$ and $cr$ hash, and let $\tau_i$ add message $i$. For a node, $\tau_i$ is messages $1,\ldots,i$. A record is *touched* if a query on its stem was programmed. Among the leaf records of full items and of live contents, a rule of the run *selects* some untouched *spots* $(q_1,g)$. It may also *recall* touched records in their contents, provided that $\mathcal{M}$ has held their $\tau_1$ and climb since it touched them.

An *explanation* gives each selected spot a witness under (K), or the existence of one under (S). It does so for one assignment of ports to all selected and recalled records, with three properties.

- The ports agree with every head that was read or given, counting the head inside a full item's body.
- Inner ports are equal wherever $\varphi$ ties two of these records beside a selected group.
- A recalled record has the ports that $\mathcal{M}$ held.

An event Win is *witnessed* outside an event Short if, on good runs in Win and not in Short, *any* explanation gives a collision on 62 bytes. The algorithm that finds it may take time $T$, plus $T$ per witness, and must keep to that time on every input. In Section 6, for instance, Win is that value has been created, and Short includes a collision of names. So the ledger's proof argues given witnesses, and Theorem M says what it costs not to be given them.

### Why nodes declare sizes

The extractor reads a slot's word from the evaluations in reruns, and the attacker may lie in some of them. The probability of misreading a truthful run is then at most about $\alpha_c$ times the probability of a lie, where more reruns buy a smaller $\alpha_c$. A lie can be caught, as a collision or a bad challenge, if we have the node's body. But that body comes from reading the parent, so a misread slot can hide lies all the way down. We therefore give each slot a weight $w_c$, which exceeds by a margin the weight $\Psi_c$ of all that it could hide. The sizes of V7 fix these weights in the header, before any challenge is drawn, and their growth by 1/32 at each level is the margin.

**Lemma 1 (sizes).** Fix $\alpha_0>0$. Put $w_c=1+\alpha_0\pi_c$ for a slot and $w=1$ for a leaf proof. Put $\Psi_c=0$ over a content, and otherwise $\Psi_c=\alpha_0S^{\circ}$, where $S^{\circ}$ is the largest integer with $S^{\circ}+\lceil S^{\circ}/32\rceil\le\pi_c$. Define $\alpha_c$ by $1+\alpha_c=w_c/(1+\Psi_c)$. Then $\alpha_c>0$ on slots that are not void. A live slot has $\Psi_c\ge\sum(w'-1)$, summed over the weights $w'$ of all slots of its child, however nodes are cut.

*Proof.* A slot that is not void has $\pi_c\ge 8$, so $`\Psi_c<\alpha_0\pi_c`$. A node's $q_1$ holds all its sizes, and a slot's label fixes the child's $q_1$ (step 1 below), so cutting changes none of them. Over a live node $S^{\circ}=S'$, and the sum is $\alpha_0S'$. Over a content it is 0. ∎

### The theorem

The bound is easiest to read as a *charge* for each query. A query of round $i$ survives grinding with probability $2^{-b_i}$. It then has probability $\varepsilon_i$ of a bad challenge, and it costs our finders some reruns, each of which adds $T$ over a work factor.

The cost of reading a word has some free parameters. Put $k_3=k_1k_2$. For each slot and $j\le 3$, take integers $l_j\ge k_j$ and $\nu_j\ge 6$ such that, with $\varpi_j=l_j/(l_j-k_j+1)$,

```math
\sum_j\frac{0.84\,\varpi_j}{\nu_j-3}\le\alpha_c,\qquad\text{and put}\qquad n_c=\sum_jl_j\nu_j,\qquad\zeta_c=\sum_j\frac{\varpi_j\nu_j^2}{2|\mathbb{K}|}.
```

Here $n_c$ bounds the mean number of reruns in one reading, and $\zeta_c$ the probability of an accident in the field. Let $\bar{w}$ bound all $w_c$ and $\hat{w}$, and let $[i=1]$ be 1 if $i=1$ and 0 otherwise. Round $i$ of a leaf proof whose stub serves up to $c'$ groups (8, or 1 for approval proofs) is charged

```math
c'\Big(\varepsilon_i+\frac{T}{W_d}+[i=1]\frac{\hat{w}\ell T}{W}+[i=r]\frac{(v+1)T}{W^{*}}\Big).
```

The terms pay for a bad challenge, for comparing two openings of a digest, for comparing columns, and for gathering a witness. Round $i$ of a node is charged

```math
\sum_{c\text{ not void}}\Big(w_c\Big(\varepsilon_i+\frac{T}{W}+[i=1]\frac{\ell T}{W}\Big)+[i=2]\big((1+\Psi_c)\zeta_c+n_cTX_c\big)\Big),
```

where $X_c$ counts the finders that need the slot's word in order to open its child. With the child's $r$ and $t$, it is $(F_c+\Psi_c)(r+t+3)/W$ over a node of $F_c$ slots. Over a content it is a sum over the content's records:

```math
X_c=\frac{1}{W^{*}}+\frac{1}{W_d}+\sum\Big(\frac{r+1}{W_d}+\frac{(t+2)\hat{w}}{W}+\frac{v}{W^{*}}\Big).
```

**Theorem M (extraction under covers).** Take the assumptions of Section 2, (K) or (S) for each leaf type, (N), (Se) and (Pg). Use one $\alpha_0$, and the least $d$, over all types ever admitted; types that no slot admits enter no $X_c$. Let the work factors hold for the five finders of the proof (two for Val, and one each for Col, ports and Win). Then an event that is witnessed outside Short has probability at most $\Pr[\mathrm{Short}]+\varepsilon_M$, where

```math
\varepsilon_M=\frac{4.25(T+1)^2}{2^{256}}+2N^{*}T\Big(\frac{\bar{w}}{W}+\frac{1}{W_d}\Big)+\frac{2T}{W^{*}}+T\max(\varepsilon_{\mathrm{s}},\ 2^{-b_i}\cdot\text{charge}).
```

The maximum is over rounds, over headers that V7 allows, over the node types of the branches on which Win is read (none, if only chains of the first stage count), and over the leaf types that the rule may select. Queries to $G'$ enter only through $`\varepsilon_{\mathrm{s}}`$. The last term may be replaced by $`\varepsilon_{\mathrm{s}}\mathbb{E}Q'`$ plus the mean number of sampled $q_i$ times the rest of the maximum, with $T$ unchanged inside the charges.

For a feel of the size, take the first round of an approval proof, which has no grinding and 1,024 columns, and has $\hat{w}=1$ under (S). With both work factors at $2^{239.5}$ it contributes about $`1025\,T^2/2^{239.5}`$, which reaches 1/2 near $T=2^{114}$. That is the first stage's bound on theft.

*Proof.* We first recall the extractor from Section 3 of the merging page.

*Reruns.* A *fork point* is a vertex $s$ of the tree of runs at which the $b_i$ grinding bits of a new sampled $q_i$, linked down to an allowed $q_1$, have just vanished. A *draw* is a rerun through $s$. The extractor works on the *needed* spots $u$, each a leaf's $(q_1,g)$ or a node's $(q_1,c)$, which that page calls items. A needed spot has a record, a parent (a slot, or none), and one *site* $(s,c)$ in each round.

*Opening.* The procedure *Read*, at a site of round 2, redraws with the point on lines through the run's point, and decodes the evaluations of the draws that need the site. It opens no body. The body of $u$ is the reader's, or else its slice of Read at the parent, if that passes Check. Then $u$ is *opened*, and its *value* at round $i$ is $\tau_i$. A *probe* is a draw with one Read to get its value, so reruns nest two deep.

*Catching.* Each site has a tape of independent probes. The first value on it is *listed*, the first columns form the *table*, and together they fix a *candidate* prefix of the transcript, on which bad sets can be defined. An opened spot is *caught* if one of its values is not listed (Val), if a column differs from the table (Col), or if a challenge is bad for the candidate (Bad). On the merging page Val is called Dev, a name that Section 6 uses for a different event. *Fill* gathers $v$ columns from the last tape and decodes them. Their positions fix the last bad set, except that it is all accepted challenges if these have density at most $\varepsilon_r$.

Let $N_i[z]$ be the sum of $\Pr[s]z$ over the sites of round $i$, and $\mathrm{Op}[z]$ the mean time spent opening, weighted by $z$. We use four lemmas of the merging page.

- Its Lemma 2, by the same proof in the mean, gives $\sum N_i[z]\le\mathbb{E}Q\cdot\max 2^{-b_i}\sum_cz$.
- For its Lemma 4, let $`\Omega^{*}`$ be fixed by $s$ and the tapes, and call a run *true* if $`\omega=a\Omega^{*}a'`$. The run is true and Read *misses* $`\Omega^{*}`$ with probability at most $\alpha_c\Pr[\text{needed, false}]+\zeta_c$, and Read makes at most $n_c$ draws on average.
- By its Lemma 5, the mean weight of the spots in Bad is at most $\sum N_i[w\varepsilon_i]$. For Val it is at most $`N^{*}\bar{w}T+T\sum N_i[w]+\mathrm{Op}[(r+1)w]`$, and for Col, with the weights $\hat{w}$, at most $`N^{*}\bar{w}T+TN_1[\ell\hat{w}]+\mathrm{Op}[(t+2)\hat{w}]`$, each over its work factor. On nodes $\hat{w}=w$.
- By its Lemma 6, Fill fails on at most $`\mathbb{E}\sum_{\mathrm{Col}}(\hat{w}-1)`$ uncaught leaves on average, and costs at most $TN_r[v]+\mathrm{Op}[v]$.

A false spot is caught, or has a false or missed parent. So by our Lemma 1, as in the proof of that page's Theorem 1, the mean number of misses is at most $`\mathbb{E}\sum_{\mathrm{caught}}(w-1)+N_2[(1+\Psi)\zeta]`$. Seven steps differ here.

1. *Order.* By (Pg) each pointer is uniform when it is drawn, so clashes cost $2.25T^22^{-256}$. A label leads to last links, and these lead down to ty. So a node's $q_1$ fixes the records below it, programmed or not, and they were complete before it was asked. Untouched queries were sampled, in order.
2. *Need.* On good runs, a spot is needed if it is selected, or is a live slot on a live path to a selected spot. Take its record at the first such occurrence, whose parent is then needed too. The lemmas use only that the run decides this.
3. *Digests.* Records at one site share their type, earlier digests, depth and position, so their hash calls have one shape. Two different values therefore give a collision at $cr$, in a hashed string, or at a step of the chain or the climb. We use one finder for leaves, with work factor $W_d$ and $\bar{w}=1$, and one for nodes, with work factor $W$.
4. *Read.* Let $`\Omega^{*}`$ be the candidate's word if $`\Omega_c^{*}`$ is valid, and none otherwise. Move $a'$ only along slot $c$. The three stages of Lemma 4 then read $`\Omega^{*}a'`$, $`a\Omega_c^{*}`$ and $`\Omega_c^{*}`$, and the last is what Read has to find.
5. *Leaves.* Fill's columns come from bodies that pass Check on one prefix, and outside Col they equal the table. If at most $e$ of them differ, the others outnumber those by the $\bar{k}$ of (K). Under (S) nothing is decoded, since an uncaught leaf is accepted on its table with no bad challenge.
6. *End.* Suppose that the run is good, nothing is caught or missed, and all Fills are right. From the tops down, every needed slot is true and is read correctly. So the selected leaves are opened, $\varphi$ holds on the slices, and step 5 applies.
7. *Ports.* A head, a held opening, a second slice or a full item climbs to the same $d_1$ as the first body. If its ports differ from that body's, we have a collision on $d$ bytes, which is seen once the Reads over contents are done.

It remains to add up. Nodes have no ports, so only the Reads over contents and the Fills feed the finder for Win, whose work factor is $`W^{*}`$. Its time of $T$ per witness is the 1 in $v+1$, as each selected spot has one site in round $r$. Opening a child costs one Read at its parent, and the children of a slot weigh at most $F_c+\Psi_c$, which gives $X_c$. The reader's error is paid only on the main run. A draw in which a reader gives up is not good, so it needs no spot, and its time lies within its $T$. Only sampled $q_i$ give fork points, and $\mathbb{E}Q+\mathbb{E}Q'\le T$ puts the last terms under one maximum. ∎

The extractor learns heads in time $T$, and witnesses much later. With merges, witnesses [take](../../code/systems/logged-ledger-theorems-stages/bits/reruns.py) $2^{12.9}QT$ to $2^{15.8}QT$ on average. This is why the ledger lets witnesses meet only wide hashes, and leaves it to heads to tie names to ports. A [toy extractor](../../code/systems/logged-ledger-theorems/README.md) runs the argument on small trees, against attackers who can open a digest in two ways at will.

## 5. Four proofs, one commitment

The ledger uses four proof systems. Given correct circuits, [S2](logged-ledger-theorems-soundness.md#s2-the-group-proof-and-the-merge-proof), [S3](logged-ledger-theorems-soundness.md#s3-the-approval-proof) and [S4](logged-ledger-theorems-soundness.md#s4-the-block-proof) show that they have the properties that Theorem M asks for, and that honest parties can make them.

- **Group proofs** (S2). At statements that V builds, bits that meet the constraints give a witness of the clauses, and an honest host's witness gives such bits (Lemma S2.2). The five edits of S2.1 keep (K) of the random-modulus proof, with $\bar{k}=6{,}593$. On plain challenges they also keep (Z1) and completeness.
- **Merge proofs** (S2). Suppose that Check of each admitted kind can be expressed in the gates of S2, in one layout shared by all kinds, which is part of the mechanical check. Then, with slots laid out as in Lemma S2.4, (N) holds and merge proofs are complete.
- **Approval proofs** (S3). (S), (Z1) and completeness hold for all challenges, and a simulated proof passes for any $rk$. A body, honest or simulated, travels in a packed *wire form*. All parties run Check on the unpacked body, and block proofs also test that it has this shape.
- **Block proofs** (S4). Suppose that the constraints hold exactly when the items' tests do, and that the circuit's public inputs are fixed by bytes that the proof hashes first. S4 calls these (EQ) and (Bind). Then (Se) holds, and [we compute](../../code/systems/logged-design/seal-shapes/certify.py) $`\varepsilon_{\mathrm{s}}=2^{-133}`$ for each of the 105 sizes in our prototype's *table of shapes*. V refuses a list that does not *fit* this table. A list that fits and passes has a block proof, except with probability $Q'2^{-369}$, and the honest one is a function of the list, the bodies, public data of the branch and chain, and $G'$.

An approval proof acts as a signature because of the commitment $\mathrm{Com}(y;k)=P(k)\oplus My$. It hides, since under a secret $k$ the mask $P(k)$ looks uniform ($\mathsf{prp}$). It binds by counting, as [Naor](https://doi.org/10.1007/bf00196774)'s commitment does. Opening it to two different values needs $M(y\oplus y')=P(k)\oplus P(k')$. For a given $y$ and $y'$, a random $M$ makes the left side uniform on 896 bits, while the right side takes at most $2^{512}$ values. That leaves enough room for $y'$ to range over every image of $F$.

**Lemma 2 (binding).** Fix any maps $F$ and $P$ of these sizes, and let the nine elements of $M$ be uniform. Let each of $vk_1,\ldots,vk_U$, where $U\le 2^{128}$, consist of three distinct uniform blocks with the last byte set to 0, independently of the others and of $M$. Except with probability $U2^{-119}$, no $\mathrm{Com}(vk_i;k)$ equals any $\mathrm{Com}(F(z);k')$, or any $`\mathrm{Com}(vk_{i'};k')`$ with $i'\ne i$.

*Proof.* A given $vk_i$ lies in the image of $F$ with probability at most $1.01\cdot 2^{256-376}$, and equals a given $`vk_{i'}`$ with probability at most $2^{-375}$. Otherwise the two committed values differ, and for a Hankel matrix and $y\ne 0$ the product $My$ is uniform on 896 bits. There are $2^{768}$ triples $(k,k',z)$, and $2^{512}$ pairs $(k,k')$ for each $i'$. A union bound gives less than $2^{-119}$ for each $i$. ∎

So once we have simulated the honest approval proofs and made $vk_i$ uniform, a new approval proof for that key proves a false statement. Soundness is then enough. We rewind approval proofs but never decode them, they carry no encrypted witness, and the classical bound does not count them. The main line draws $M$ first and keeps it in reruns, so our bounds are averages over the matrix that $pid$ gives.

Once $m$ and the signers are fixed, host and device can prove in either order, and a host that proves again reuses the approval proofs. The price is fragility. A fault that makes our device answer two different sets of challenges on one tape [leaks](../../code/systems/logged-design/chain/approval/reuse.cpp) $ask$, much as in the attacks of [Groot Bruinderink and Pessl](https://eprint.iacr.org/2018/355) on deterministic lattice signatures.

## 6. Safety

Six things could go wrong. Value could be created, a note spent twice, or an approved payment altered. A payment could be invisible to its payee, and a note could be stolen or frozen. We define each as an event in one game.

Pruning plays no part. By Lemma 3 (S6), V gives the verdicts of a validator that keeps everything, above the height that it never undoes, and $`\mathcal{N}_f`$ is complete at every anchor of index above $f$.

### The game

The attacker plays everyone but the devices and V, so it runs every host. It gets every viewing root $vr$, and calls devices of any conforming $bid$ without limit. Clones, restores and rollbacks are just repeated calls.

Seeds are independent strings of 32 uniform bytes, read only through $G$. Some, fixed in advance, are never revealed, and the attacker may reveal the others at will. The set $\mathcal{K}$ holds the $U$ keys ever called on the former seeds. (It may instead hold only those named in advance, with the other keys running unchanged throughout the proof.)

The user approves whatever is asked. Each call of Approve, including one for $tp$, logs an *entry* under its key, made of the request and the plan. The events compare the chain with this log. So theft means a spend with too few logged approvals, and whether an approval was meant depends on the user's reading of the screen. Unless short hashes collide, two address strings that show the same 32-byte $fp$ are equal.

An *opening* $o=(kd,bl,nk,rcm,v,\psi,j)$, with all fields in range, describes a note and determines its $cm,cw,mk,y_f$ and $nf_f$. It is *live* if some $\mathrm{wd}(cm,\beta)$ is a leaf of the note tree and $`nf_f\notin\mathcal{N}_f`$ for all $f\ge\beta$.

To name a policy, the attacker gives $1\le t\le 16$, $vr$ and 16 leaves, among which pads are not seats. A seat is *held* if its leaf is that of a key in $\mathcal{K}$, with $\mathrm{uw}=0$. For a given action and $cw$, a held seat is *clean* if its key has no entry with that bundle's $m$ and with this $cw$ at that action. Every other seat is *dirty*: we either gave it up to the attacker or saw it approve this very spend.

The attacker outputs a chain that V accepts from block 0, and wins by naming one of the following. Actions are mined and not off, and the bundles and $cm$ of the first five events are mined too.

- **Sup** (supply integrity). Distinct live openings whose values sum to more than $pool$, less the mints not yet appended.
- **Dbl** (double spending). Two actions that show nullifiers of one opening, two bundles with one $m$, or two equal $cm$.
- **Dev** (deviation). A bundle with a logged $m$ that departs from the entry. It departs if it has other signed data, $\mathrm{fee}>cap$, $`l>l_{\mathrm{max}}`$ or a change output other than the note that the entry's $ow_0$ and $\psi_0$ give at the value $w-\mathrm{fee}$. It also departs if, for some $o$ and action, exactly one of "the entry has $cw(o)$ there" and "the action shows nullifiers of $o$" is true, or if the entry has the $cw$ of an opening that is still live.
- **Lost.** A note that its owner's Scan does not credit at its value and with the logged memo text. The note is the entry's change, or an output to a whole string from Addr, in a bundle with a logged $m$; or it is an appended mint on a handle from Addr. A shared account scans on the *roster*, or list of members, of that call.
- **Thf** (theft). A policy, an opening $o$ on its $kd$, and an action that shows a nullifier of $o$, such that fewer than $t$ seats are dirty for this action and $cw(o)$.
- **Frz** (freezing). An entry of a key in $\mathcal{K}$, with a real input, whose own policy has fewer than $t$ seats that are not held. With it come data as below whose guard holds, and yet the game fails to make the payment or V refuses its block.

Freezing takes more words, because it says that something stays possible. The attacker picks an approved payment and the rest of the next block, and the game tries to complete that block honestly. The attacker's data are an anchor $`l\le l_{\mathrm{max}}`$ that passes V2, a fee of at most $cap$, $fr$, the signatures, the replies, and a set $\mathcal{Y}$ of other bundles with their covers. They must meet three conditions.

- Each real input $o$ is a leaf under $rt_l$, and is in no entry of $\mathcal{K}$ whose $m$ is mined.
- Each seat that the entry takes has a reply. For a held seat, it is that key's reply to a logged request on $(m,g)$, with its $k$, the key's own $vk$ and $\mathrm{uw}=0$. For any other seat, it is a $vk$ and $\mathrm{uw}$ that open the leaf, a $k$, and a stub and wire form that pass the next block's Derive and Check on $(m,g,\mathrm{Com}(vk;k))$.
- No bundle of $\mathcal{Y}$ shows a nullifier of an input $o$. Each item that no block proof of $\mathcal{Y}$ covers comes with data on which its tests pass.

The block consists of $\mathcal{Y}$, the entry's bundle, an empty coinbase and new block proofs, on nonempty lists that the attacker names and that fit. The bundle's contents and other unmerged ones are full items, and merged objects appear as heads and tops. The *guard* rules out dull failures, such as an overfull block. It says that V accepts this block, with the new block proofs at their longest, if it skips exactly these tests: V3 and V5 on the entry's bundle, V9 on the new block proofs, and $pool\ge 0$.

The game then tries each dummy's $s$ until the nullifiers are distinct, not yet inserted and not in $\mathcal{Y}$. It proves the groups, makes the other approval proofs below $R$ on throwaway keys of its own, and makes the block proofs.

### The theorem

We take the assumptions of Section 2, Theorem M and Section 5. We also assume that items within the caps of V10 can be split into lists that fit, and that each $par$ has the layout of S7. Let $\mathsf{cor}$ be the largest failure rate, on a uniform key and randomness, of the KEM in any released wallet format. The work $T$ includes Scan, $2^{12}$ calls per opening and $2^{31}$ tries per dummy.

Part (d) needs a little of S7. A shared account is founded under an *account name*, from which each member's seed derives its key. Its roster gives that name and $t$, and lists the members' leaves in increasing order.

**Theorem A (safety).** Put $\varepsilon_0=\varepsilon_M+T/W'$.

(a) Sup, Dbl or Dev occurs with probability at most $\varepsilon_0$, even if all seeds are known. In the first stage the bound of S9.2 also holds. If (Tr) is the instance in S6, then the transparent coins plus $pool$ always rise by at most the subsidy in each block.

(b) Let $\varepsilon_0$ range over the types of approval proofs too. In both stages (S9.1), and on any mix of direct and merged paths, the probability that any of the six events occurs is at most

```math
\varepsilon_0+4\,\mathsf{prf}+U(\mathsf{prp}+2^{-119})+\mathsf{miss}+\frac{T}{W_d}+T^2(2^{2-8d}+2^{-254}).
```

Here $`\mathsf{miss}=8U'T\,\mathsf{cor}`$, where $U'$ counts the pairs (account, $par$) of all seeds, or $\mathsf{miss}=T^2\mathsf{cor}$ if there are shared accounts. Only Lost on strings needs this term. It may be replaced by $`Q_kQ_e\,\mathsf{cor}`$, where $Q_k$ and $Q_e$ bound the distinct queries to $G$ in the two roles of S7 that give a KEM key pair and the randomness of an encapsulation. If all accounts are solo, $Q_k=8U'$ will do.

(c) Outside the same error, a named spend on a policy with fewer than $t$ seats not held lies in a bundle whose change and send records the policy's Scan credits as they were logged.

(d) Now let the attacker reveal any seed. Treat each solo key as an account name of its own, with $N=t=1$. Call a seat held if its leaf is that of a key on the policy's own account name and one of its seeds, with $\mathrm{uw}=0$, and that seed is unrevealed at the end. In Frz and its data, the held keys stand for $\mathcal{K}$. Suppose that each account name's $N$ seeds and $t\le N$ are fixed before its first call. Suppose also that every named policy, including a named entry's own, is solo or comes from a roster that has its account name's $t$ and $N$ and has its leaves in increasing order. Then the bound of (b) holds for Thf, Frz and (c) with $U=16$, once every term but $T/W'$ is multiplied by a bound, fixed in advance, on $\sum\binom{N}{t-1}$ over the solo keys and account names that are called.

Part (c) says that a wallet restored from its seed can see where its money went. Part (d) lets the attacker choose its victims late, at the cost of guessing them. In every part, the number of approvals matters only through the work that they add to $T$.

*Proof.* Each event is a test, in time $T$, on the chain, the logs and what the attacker names. For (b) we first take the honest keys out of the game. One application of Theorem M then hands us all the witnesses, and five facts about them rule out the events.

*Removing the honest keys.* Group proofs stay real throughout these three hops.

1. Make the answers of $G$ under the unrevealed seeds uniform, and then those under $tn$, indexed by the key and the input less $tn$ and $ask$. Then make the tapes uniform ($\mathsf{prf}$). A tape's key reads the whole request, so by (Bd) each tape meets one statement, port and witness, and a repeated request gets the same reply.
2. Simulate these approval proofs from $(m,g,rk)$, and store each under its input, as in Lemma 7 of [the ledger theorem without merging](ledger-theorem-no-oracle.md). That is, draw the challenges, program the new queries, make the hashes of unopened columns uniform ($\mathsf{prf}$, on the salts) and apply (Z1). End the game at a *stale* try, one whose first digest was queried before or repeats. To bound this, give each proof's blinding key a shadow key, never shown, and evaluate both on the same inputs. The two have the same distribution, so the shadow hits first half the time, and it is used only as a secret prefix of $H$. This gives $`2\,\mathsf{prf}+T^22^{2-8d}`$.
3. Now $ask$ is read only in $vk$. Make each $vk_i$ from distinct uniform blocks, in order of first call ($\mathsf{prp}$ for each).

*Extracting.* Let $`\mathrm{V}_0`$ be V without the test $pool\ge 0$. Apply Theorem M to the chain and, for Frz, to the next block if $`\mathrm{V}_0`$ takes it. Select all groups. They are untouched, and they are distinct, since a repeated $x$ would show an inserted nullifier that is still tested. For (a), select no approval proof. For (b), go to the named bundle, or for Frz the first mined bundle that shows a nullifier of one of the entry's real inputs, and there select the untouched approval proofs and recall the others. By V6, every content has ports, Tie and $\varphi$.

The *clear calls* of $H$ are those that we see without rewinding: the calls of $`\mathrm{V}_0`$, Tie, devices, wallets, the honest prover, and named openings and policies. Let **(Sc)** be the event that two clear calls on distinct inputs, under the tags nm, tx, fm, bn, en or ch (S1), agree on bits 1 to 255. For (a), Short is (Sc) alone, and no query is programmed. For (b), it consists of (Sc), the event of Lemma 2, a stale try, and Miss and Stop below. Outside Short, take any explanation, and suppose that no two distinct calls agree on 62 bytes. We show that no event occurs, which means that the events are witnessed.

*(i) Inputs exist, and were unspent in past epochs.* Descend an input's path from $rt_l$. Its $\mathrm{wd}(cm,\beta)$ is a true leaf, and by its class not an empty one. The leaf's maker, a witness or a mint's clear call, has a call under cm with the same output, so the two agree on $ow,\psi,j,v$. Likewise $hist_e$ fixes V's $rec_f$, and below a subroot lies a true leaf. No inserted nullifier lies between its neighbors, and pads have no gap, so $`nf_f\notin\mathcal{N}_f`$ for $`\beta\le f<e`$. Openings with one $cm$ are equal, through the calls under cm, ow, pk, ak and nk.

*(ii) A ring has one plan, and balances.* Among bundles and entries, one $m$ gives one input of tx, and through fm the same parts, expiry, $tp$ and $id$. By Tie and outside (Sc), one $a_g$ gives one port, which is $B$ in group $g$ and $B'$ in group $g+1$. All who compute it agree on $\theta,\sigma,acc,rem,n,g,D_g$, and then on $kd$, so a ring has one $kd$. Witness $g$ and the devices also agree on $`ow^{*},w,cap,l_{\mathrm{max}},id`$ and both $cw$. One $\psi$ gives one list $(a_g)$ and one $g$, or for a mint one $(h,\lfloor i/256\rfloor)$. An off action meets V's own calls, so it has $v=v'=0$.

Now sum clause 3 round the ring. The running sums cancel, so the inputs equal the outputs plus the fee and $vbal$, modulo $2^{64}$. They are equal as integers, since both sides lie below $(n+1)2^{51}\le 2^{63}$.

*(iii) Leaves differ, and none is spent twice.* Take the first violation in V's order. Two equal $cm$ have one $(\psi,j)$. They are not mints, as a height has one list of mints. So two bundles have the same $(a_g)$, and the same $cw$ at each action. If an input is real, its second spend is an earlier violation, because V3 precedes V4. If none is, then $`vbal\le-\mathrm{fee}<0`$, so the same $id\ne 0$ is taken twice, against (Tr).

A repeated input has one opening and one leaf, of some epoch $\beta$. Let the first spend insert its nullifier in epoch $f\ge\beta$, and let the second have index $e$. If $`f<e`$, then (i) and Lemma 3 say that $`nf_f\notin\mathcal{N}_f`$, which is false. Otherwise $e\le f\le e+p$, so the second spend shows $nf_f$, and V tests it after its insertion.

*(iv) A nullifier identifies its note.* If an action shows $nf_f(o)$ as $nf^i$, then its port is $y_f(o)$. The witness computes that port under nf or dm, and so under nf. The input is therefore real, its opening is $o$, and $f=e+i$.

*(v) A spend takes $t$ seats, and the held ones approved it.* Let a ring lie on a named policy's $kd$. All its groups open $kd$ to the policy's $rt'$ and $tm$. The countdown falls from $2^t-1$ to 0 with one halving per seat, so at least $t$ seats are taken, in groups below $R$. They are distinct by $acc$, they are true leaves by descent from $rt'$, and by their tags they are not pads.

At a held seat, $\varphi$ gives approval proof $g$ the port $\mathrm{Com}(vk_i;k)$. If that proof were selected it would have a witness, against Lemma 2. So it is recalled, and has the port of a simulated try on $(m,g)$. By Lemma 2 again the try belongs to key $i$, whose device logged $m$ and opened all the $B_g$.

*Sup.* By (i) to (iii), after each block $pool$ is the total value of the leaves that have not been inputs, plus the mints not yet appended. So it is never negative, and $`\mathrm{V}_0`$ is V. A leaf that has been an input has an inserted nullifier, and is not live. For the last claim of (a), the coins gain $\sum vbal$ and the coinbase's outputs, $pool$ gains the coinbase's mints less $\sum(vbal+\mathrm{fee})$, and V11 bounds the total.

*Dbl and Dev* are excluded by (i) to (iv) and clauses 1 and 3. Two bundles with one $m$ have the same $n\ge 2$ and the same signed outputs. Output $(0,1)$ is signed and is never off, so they append equal $cm$ there, against (iii). A spent leaf is older than the insertion of its nullifier, so its opening is not live.

*Lost, and (c).* By (ii), the parts, $\psi$ and $cm'$ are the device's, and the masks invert. Let Miss be a wrong decapsulation at such a part. Outside Miss, the owner's trial repeats the calls of the device or of Addr, and so passes. Two passes at one leaf share $bl,nk,rcm$, and therefore the value and memo text. The change's $cm'$ fixes $\eta$, and with it the send records. For (c), facts (iv) and (v) show that the spend's $m$ is logged.

*Thf.* By (iv) the ring lies on $kd$. Fewer than $t$ seats are dirty, so one of the seats in (v) is clean. Yet its key logged $m$, and by (ii) the entry has $cw(o)$ at that action.

*Frz.* By (iv), (v) and (ii), a bundle that showed a nullifier of an input $o$ would put $o$ in an entry with a mined $m$, so none is inserted. Nullifiers are neither 0 nor $2^{256}-1$, and V10 keeps the trees from overflowing, so the paths and reads exist. The tests of Approve give distinct inputs and clauses 3 to 5, where by (ii) a held seat's reply is for the entry's plan. Clause 6 can always be met. Distinct pairs $(o,f)$ and distinct $s$ have distinct nullifiers, so each refused $s$ is a repeat or uses up a name that is in $`\mathcal{N}_e`$ or $`\mathcal{N}_{e+1}`$, shown in $\mathcal{Y}$, or shown by this bundle. By V10 these number less than $2^{30}+2^{15}+2^{13}$, so one of $2^{31}$ tries succeeds.

Let Stop be the event that an $s$ repeats, that two nonces of a round give one digest, that all nonces fail, or that the block prover fails on a list that fits and passes. Outside Stop the contents pass, and the new block proofs exist and are no longer than the guard allowed for. No nullifier of ours is in $\mathcal{Y}$, the argument for Sup gives $pool\ge 0$, and the guard gives everything else.

*Paying for Short.* The finders rerun the last game. (Sc) costs $T/W'$, and we have already bounded stale tries and the event of Lemma 2. Two nonces with one digest are a collision seen in the run, which costs $T/W_d$. Hop 1 needs that no query holds an unrevealed seed or its $tn$, which costs $T^22^{-255}$. With the rest of Stop, which S6 counts ($T^22^{-257}$ for repeats of $s$, and less for failed nonces and block proofs), the total is below $T^22^{-254}$. For Miss, the attacker must find an answer of $G$ that makes an encapsulation fail under one of $8U'$ keys. In a shared account the last member to join can also grind $vr$, and so the keys, which gives $T^2\mathsf{cor}$. For the form that counts queries, number the new queries in each of the two roles, or for solo accounts number the keys by account, $par$ and index. A wrong decapsulation needs an answer in each role, asked at the latest by Addr and by Approve. The two are independent and uniform. Both queries read the payee's $par$, so the format is fixed before the first answer is drawn. Each of the $Q_kQ_e$ pairs therefore fails with probability at most $\mathsf{cor}$.

For (d), pay for (Sc) once. Let $B$ be the bound, and draw $r<B$ uniformly before the run. Take the solo keys and account names in order of first call, where the $i$th has weight $\binom{N_i}{t_i-1}$. If $r$ falls in the $i$th interval, it picks a set $\mathcal{G}$ of $N_i-t_i+1$ of that name's seeds, just before the first call on the name is answered. Let $\mathcal{K}$ be their keys on that name, and stop if one of these seeds is revealed. This is an attacker for (b) with $U\le 16$, whose proof needs only that each key of $\mathcal{K}$ is declared before its first call and that its seed is never revealed. Now let the event occur. For Thf at least $N-t+1$ seats are clean, and some $\mathcal{G}$ lies among them. For Frz at least $N-t+1$ seats are held, the entry's key among them, and some $\mathcal{G}$ lies among them and holds that key. For (c), any $\mathcal{G}$ among the held seats will do. A held seat outside $\mathcal{G}$ has a device's reply, which meets the condition on other seats: by V1 it has the next block's approval type, it has no grinding, and it passes Check by completeness. That $\mathcal{G}$ is drawn with probability $1/B$, and then the game of (b) shows the same event, as only $t-1$ seats lie outside it. ∎

## 7. Privacy

A merge proof has no secret, and makes no attempt to hide its witness. It has no need to. The wallets' bodies below it are already zero knowledge, and once we simulate those, every merge proof and block proof is a public function of simulated bytes. What a merge adds to the leak is its shape, and with it the releases that were cut from it or merged in the same batch.

We state privacy by comparing the real ledger with an ideal one. The exact model is in Section I.1 of [the page on the last step of the proof](../zero-knowledge/privacy-theorem-last-step.md), and we describe it here in outline. Theorem B has a proof sketch: that page proves its last step on one branch, and S8 sketches the hops and the bounds on halts. The theorem is about this model, which fixes the tests that wallets and mergers make and what those tests read. A real wallet can leak more, for instance by making other tests.

### The two worlds

In the real world, an environment $\mathcal{Z}$ picks every move and sees every answer. It plays payers, payees, corrupt accounts, relays, keepers of roots, miners and the transparent pool. It also directs the honest accounts, whose hosts and devices run the code of S7 and talk to each other unseen. A corrupt host or member, or anyone who reads a request to the device, makes an account corrupt. *Carriers* are honest mergers and block provers, which $\mathcal{Z}$ is free not to use.

In the ideal world, a functionality $\mathcal{F}$ keeps the books, with abstract *symbols* in place of strings, and a simulator Sim writes all the bytes and answers the oracles. A value is *told* when $\mathcal{F}$ gives it to Sim, in a TELL or as the argument of a question, an ASK. Sim's randomness is a uniform function $\Xi$ of symbols, which it reads only at told symbols. So a repeated symbol gets the same bytes again, as it would from a stateless wallet.

The moves are these.

- *Paying.* Addr makes an address or handle, Plan lays out a payment from an intent, and Release proves it. Job lends a plan to an outside prover, and Reply gives that prover a device's reply. A Job, or a Release to $\mathcal{Z}$, tells the leak Lk below. A Release to a carrier tells nothing yet.
- *Carrying.* A carrier can Take bytes from $\mathcal{Z}$, and can Merge, Cut, Join, Unite and Seal (make a block proof). The *history* $\mathcal{X}$ of an object is the least set that holds it and, with any member, that member's inputs, cut ones too, and its batch. Publish tells the *shape*, which is the carriers' moves in $\mathcal{X}$ with their arguments, and the Lk of every release in $\mathcal{X}$. So does a Unite whose outcome $\mathcal{F}$ cannot decide from symbols alone.
- *Mining.* Post asks Sim whether a block is valid, and which case each bundle is in: (a) it has the core and roots of a told Release; (b) it has the $m$ of a told open plan, and keeps within $cap$ and $`l_{\mathrm{max}}`$; or (c) it is foreign.
- *Reading and disclosing.* Scan and Peek let a wallet read its own data, and tell nothing. Show discloses an address string, View a KEM key pair, Pak a pair $(ak,nk)$, Key a $vk$ and Handle a handle. List discloses a note's $nf_f$, and Tell its $(pk,v,rcm)$.

Disclosure is static. Each account, plan and disclosable secret gets a *mark* when it is made, *open* or *closed*, and keeps it for good. Show, View, Pak, Tell and Job give out only open values, so an open plan is one that can be lent. An output is *open* if its string is not an honest one, or if both $dk$ and $sa$ are open. It is *half* if only $dk$ is, and otherwise *closed*. In the half case a viewing key [serves for detection](../../goals.md#r37). Its holder recognizes the part and reads its locator, but cannot read the value or memo text.

**The leak Lk** has three layers.

- *Numbers*, which Sim gets as they are: the branch, $n$, $R$, $vbal$, the expiry, $tp$, the fee, $l$, the roots $rt,hist,zid$, and the length and KEM of each part.
- *Symbols*, which Sim can only compare. There is one for the plan and one for the release. Each action has one for each epoch $e\le f\le e+p$, which is (note, $f$) for a real input and (plan, action, $tr,f$) for a dummy.
- *Open values*, which follow the marks. For example, an input shows its note exactly when $nk$ and $rcm$ are both open, an address with an open $bl$ shows its account, and an open plan shows its values and seats. Section I.1 lists them all.

### The theorem

We take the assumptions and the $\varepsilon_0$ of Theorem A(b), less the clause of (Tr) on authorizing. We also need complete merge proofs, (Z1), and that each build is one conforming program. The KEM has seeded key generation and encapsulation, a decapsulation that always answers, and fixed lengths.

Let $U$ bound the keys and the pairs (account, $par$), $N_g$ the groups of plans, and $N_p$ the parts made or posted. Let $N_c$ bound the total of plans, parts, keys, addresses and rebuilds, and let $T$ include all trials. The KEM's secrecy enters through

```math
\mathsf{spr}=8UN_c(\mathsf{cca}+\mathsf{wano}+\mathsf{wcpr}+N_p\,\mathsf{sm}).
```

The first three terms are distinguishing advantages, in games stated after S7.5. They say that the shared key looks random (IND-CCA), that a ciphertext hides its public key (wANO-CCA), and that decapsulating it under another key gives a random-looking result (WCPR-CCA). The last, $\mathsf{sm}$, is the largest probability of any one ciphertext under an honest key.

Some events in the real world have no counterpart in the ideal one, such as a closed plan that is mined at an anchor or fee that its host never proved. S8 and Section I.2 list these as *halts*.

**Theorem B (privacy; sketch).** Take the model of Section I.1, on one branch, or on a schedule of branches as in S6.4(a) that is fixed before the run and meets the assumptions of Section I.7. There is one Sim such that $|\mathrm{Real}-\mathrm{Ideal}|\le\Delta+\varepsilon$ for all $\mathcal{Z}$, where

```math
\Delta=7\,\mathsf{prf}+N_g(\mathsf{prp}+21\cdot 2^{-128})+\mathsf{spr}+8UN_c\,\mathsf{cor}+N_c^2(\mathsf{sm}+2^{-127})+\frac{T}{W'}+\frac{T}{W_d}+\frac{2T}{W^{*}}+T^22^{-251},
```

```math
\varepsilon=\varepsilon_0+U(\mathsf{prp}+2^{-119})+8\,\mathsf{prf}+\frac{5T}{W^{*}}+T^2(2^{2-8d}+2^{-255})+N_c^22^{-128}.
```

The real world meets a halt with probability at most $\Delta+\varepsilon$. Up to the first halt the views are within $\Delta$, with no assumption on soundness.

*Proof sketch.* Digests are keyed and columns salted, so (Z1) lets us simulate bodies, and Sim runs the carriers' own code on the result. Ciphertexts under closed KEM keys move to fresh keys, and random functions replace $H$ under closed keys. We then *plant* each value that has become uniform, such as a hidden note's $y_f$, as an output of $H$ under a tag that no relation uses. These hops cost $\Delta$.

A foreign bundle that showed a planted value would need a witness that computes it under another tag, which is a collision. So Theorem M bounds such bundles, and with the other halts this costs $\varepsilon$. S8 has the hops and halts, and the page on the last step compares the final game with the ideal world. ∎

On a full chain we take $N_c=2^{40}$, $N_p=2^{39}$ and $U=2^{30}$. The two terms in $N_c^2$, for repeats and guesses of 16-byte values, sum to $1.5\,N_c^22^{-127}$. They keep the bound at $2^{-46}$ at best, even with an ideal PRF and AES. At $T=2^{78}$, for scans, $\varepsilon_0$ [adds](../../code/systems/approval-count-bounds/tables.py) $2^{-47}$. The bound passes $2^{-20}$ near $N_c=2^{53}$ and is vacuous near $2^{63}$, where $N_c$ counts parts posted by anyone on any fork. [Wider random values](approval-count-bounds.md) push these limits out.

The KEM's three advantages are multiplied by $2^{73}$, and $\mathsf{sm}$ by $2^{112}$. To see what the first factor asks, read each advantage as $T/2^{\lambda}$. The three terms then [reach 1/2](../../code/systems/logged-ledger-theorems/kem_terms.py) at $\log_2T=\lambda-75.6$. The key searches on AES that define [the categories](../../conventions.md#standard-sets) of ML-KEM-512, -768 and -1024 have $\lambda=128$, 192 and 256, which gives 52, 116 and 180 bits. The first is below the $2^{68}$ of honest work (Section 9), so on this reading the bound is vacuous for ML-KEM-512 on a full chain. For ML-KEM-768, [the core-SVP estimate](../../conventions.md#the-two-formulas) at block size 625, or $\lambda=182.5$, gives 106 bits, below the 110 to 119 at which the other terms reach 1/2 (S10). These are losses of the proof and not attacks.

ML-KEM encapsulates from 32 random bytes, so $\mathsf{sm}\ge 2^{-256}$, with equality if different seeds give different ciphertexts. The term in $\mathsf{sm}$ is then $2^{-144}$. At the failure rates of FIPS 203, which are heuristic estimates (see [Barbosa et al.](https://eprint.iacr.org/2025/1562)), the term in $\mathsf{cor}$ is $2^{-65.8}$, $2^{-91.8}$ or $2^{-101.8}$ for ML-KEM-512, -768 or -1024.

The theorem gives the familiar form of privacy, in which two behaviors with the same leak look alike. Call the part of $\mathcal{Z}$ that directs the honest accounts the *user*. A user *passes on* an answer whenever what it visibly does next depends on what a move returned, such as a Scan, a verdict, a carrier's answer or a nullifier from Peek. Refusing to pay and picking another input are both ways of doing so.

**Corollary (two users; given Theorem B).** Take two users, with randomness separate from that of the rest of $\mathcal{Z}$. Consider their leaks, the answers that they pass on, and all else that they hand on, including signatures. Suppose that these have the same distribution for both, jointly with the oracles and with $\Xi$ at told symbols, whatever Sim answers and whatever the rest sends or posts. Then the rest's views of the two are at most $2(\Delta+\varepsilon)$ apart. If the distributions agree only until a handle's $iv$ or a locator repeats, add $N^22^{-97}$ for $N$ handles and $N^22^{-129}$ for $N$ locators.

*Proof.* The ideal views depend on nothing else. For the last claim, couple $\Xi$ until the first repeat. ∎

The hypothesis asks more than it may seem to. An attacker can fork a note out of the chain, or spoil its part while keeping the roots equal. Whether the user then goes on with a payment tells the attacker whether that payment spends the note.

### What leaks in practice

Here are the main consequences of Lk and the shape.

1. **Bundles.** Nullifiers and outputs can be told apart, and $n$ is exact. A bundle has one account, so one known input identifies the owner of all. A nullifier stays in use for 4 to 32 days, and links two plans that spend its note in that time. Linked plans, or a changed $tr$, reveal which inputs are dummies. Old nullifiers under a new $m$ reveal a wiped wallet, a clone or a hasty second payment.
2. **Covers.** The chain keeps the anchor, 600 bytes of digests, the block proofs' lists, and any block proof that a wallet made alone. In the second stage it also keeps paths, batches and cut labels, against which a dropped release can be tested forever. Block provers choose how much shows, and given Theorem B the assured bound is what the mempool sees (S8).
3. **Lending.** An outside prover sees the account, the signed data, each note's address, all notes of a handle, $t$ and $N$, and who signs or drops out. Others can plant notes for it to trace. A note that will be lent counts as open from birth.
4. **Retries.** A new signer, $bid$ or branch, an exhausted $cap$ or a passed $`l_{\mathrm{max}}`$ forces a new, linked plan, and a wait shows in $l$. A fork that changes block boundaries or mints below $l$ voids a release.
5. **Addresses.** Two strings of one account share $ek$ one time in eight. A $dk$ shows an eighth of the arrivals and opens those whose string is known, and $vr$ opens past sends. Mints show their height and value, and equal handles. Lengths distinguish wallet formats and KEMs.
6. **Signers.** $R$ shows, and with it any $t>2$. An account with $t>1$ never pays with $n=2$ or with a transparent input. Bodies determine $vk$ and $ask$ for good. So against someone who keeps them, unlinkability rests, given Theorem B, on AES and the PRF, as does spend authority if they also hold viewing keys. In the first stage, bodies also hold the witness under $ke$.

Outside the model lie marks chosen adaptively, timing, network addresses, choices and refusals steered by dust or retries, faults, wallets that query servers, and malicious firmware, which has the 180 on-chain bytes of an approval proof's stub as a channel.

## 8. Further results

### The ledger in use

The supplements carry Theorem A into the life of a chain.

- **Operations** (S6.1). Objects that pass together can be joined, and merged up to about 1,740 groups and 16 levels. Whole bundles can be cut out if the rest stays valid, and the result can be closed under block proofs within V10. After that, nothing can be cut.
- **Restoring** (S6.2, S7.1). A seed and the chain's archives restore a solo account. A shared one needs $t$ seeds and a stored roster.
- **New validators** (S6.3). A newcomer runs V1–V4 on its own roots and tables, V11 less the clauses of (Tr) on authorization and signatures, and V10's bounds on $h$ and room. It can then accept any covers that pass, each over bundles of one branch, if together they hold every group of its chain. If (Se) holds for every block proof it may accept, $T$ includes its work, and $`N^{*}\le 2^{46}`$ counts its covers too, then the bounds on Sup, Dbl and Dev (with memos compared by their digests $\mu$) and on Thf hold for it. It may accept a block whose own cover was bad, or a theft of transparent coins, and neither the bounds on Lost and Frz nor Theorem B apply to it.
- **Upgrades** (S6.4). Theorem A holds, at the worst type ever admitted, across branches that change only what S6.4(a) allows, such as caps, prices and the choice among our proof types. In particular they keep the timing, the tree's depth, the room of V10 and the parameters of S10. Their rules must be fixed before genesis, and their dates announced in time and never moved. Payments stop in year 40 without a type of larger capacity, and in year 80 without longer epochs and a deeper tree. Theorem A is for the three capacities of S1 and for one timing. Where the timing moves, under the rules in Part 3 of the list of assumptions, S6.4(b) with Theorem M bounds Sup, Dbl and Dev. This needs a schedule fixed in advance, $d=60$, S10's types, V7's sizes and one verifier of block proofs. The bound is that of Theorem A-L in that list, under its five hypotheses and five further conditions.
- **Liveness** (S6.5, S6.6). A miner who has the bodies can close valid payments, within the caps, whatever strangers do. If miners reserve unpaid room for old payments in enough blocks, then the older backlog bounds the wait of a small bundle that has no rival. At a full backlog this takes over half of the blocks. Merging is unpaid too. [Our relay policy](../wallets/pool-relay-flooding.md) passes on no merged objects, and does not stop an attacker who floods from many network addresses.
- **Paying once** (S7.4). Take a solo user with an honest host, who suspects that its state is lost and knows a height that bounds every anchor sent, proved or planned so far, on any host and any fork. Before a retry, the user waits until its own host has scanned all the seed's accounts to an anchor at least 6,144 blocks (5.3 days) past that height. That host proves the retry, only on roots that extend the scanned one, and nobody else sees its plan. If an older spend of the same seed, with the default $`l_{\mathrm{max}}`$, is mined beside that retry, then the user was shown the older spend before retrying. The same holds for an older signed deposit from the transparent pool, if it has that default and nobody else saw its plan.
- **Transparent coins** (S6.7). Outside (Sc), an instance meets (Tr) for coins made by bundles and coinbases, apart from the clause on authorization and S1's rule against a second set of signatures. For owners whose keys lie in $\mathcal{K}$, with at most $2^{64}$ signatures per key, theft of such a coin has probability at most the bound of A(b) plus $U$ times the advantage of a forger of its signatures, in the scheme's deterministic mode. Coins in it belong to solo accounts.

Whether a payment is included is up to miners. A dummy's nullifier is not signed, so someone who holds the request can race it. A transparent coin can be taken only on a route that the branch admits (rule C2 of S6), so one paid to an address with no such route waits for a branch that admits one.

### Quantum attackers

For the first stage, S9.6 proves a bound on Theorem A(a) against quantum attackers who call devices classically, on chains whose upgrades meet S6.4(a), are dated in advance, and keep clause 6, the layout of its key and $zid$. It sketches one on (b) and (c), with Lost on strings for solo accounts. It adapts [the quantum reductions for a ledger without recursion](../quantum-proofs/quantum-ledger-reductions.md) and [their supplement](../quantum-proofs/quantum-ledger-reductions-set.md), with ideal oracles. The reduction searches for the key $ke$ of clause 6, so $H$ must stay collision resistant and collapsing (the quantum analogue of binding) for longer than that search takes, which is over $2^{129}$ quantum calls. That is asked only of outputs of 60 bytes or more.

With ideal values for $H$ (from Section 8 of those reductions), the PRF and AES, and without the KEM's term, [the bound](../../code/systems/logged-ledger-theorems-stages/quantum_digits.py) reaches 1/2 near $2^{63}$ queries for supply integrity and $2^{60}$ for theft. It charges for all parties' time, so honest work weakens it. These figures allow for $2^{44}$ approvals, and the bound is vacuous from about $2^{61}$ approvals ([another page](approval-count-bounds.md) sketches other ways of counting). They leave out mining and scans. A billion accounts [scan](../../code/systems/approval-count-bounds/honest_work.py) for $2^{78}$ steps in forty years of full blocks, and for $2^{83}$ on a chain filled to its caps. The low end cuts $2^{63}$ to $2^{54}$, and from $2^{79}$ steps the bound is vacuous.

The quantum extractor needs each group's body from the block proof, and a merged group leaves only its head there. One false bundle can create value, so the first block of the second stage ends the bound for all notes. A quantum bound on safety with merging is an open problem, on which [a related page](../quantum-proofs/logged-pcd-quantum-bound.md) gets as far as extracting one leaf, under a different merge proof.

For privacy, S7.5 sketches Theorem B for an attacker who acts classically and reads its records with a quantum computer later. The PRF, AES and KEM games must then hold against such programs. In the first stage, S9.7 sketches it for an attacker who is quantum throughout and receives every release itself, though that bound says something only if $\mathcal{Z}$ runs most accounts.

## 9. Figures and prototype

The table gives $\log_2T$ at which the bound reaches 1/2, and in parentheses $2^{-20}$, rounded down. [A script](../../code/systems/logged-ledger-theorems-stages/bits/table.py) evaluates $\varepsilon_0$ term by term and searches over the free parameters $e,\alpha_0,l_j,\nu_j$. It takes the parameters of S10 at the worst type up to $K=512$. It leaves out $\mathsf{miss}$ and the other terms that A(b) adds to $\varepsilon_0$. Take $U=U'=2^{30}$ and the ideal values $T^22^{-256}$ for $\mathsf{prf}$ and $T2^{-255}$ for $\mathsf{prp}$, or four times these when bridged. The other terms then [add](../../code/systems/logged-ledger-theorems/kem_terms.py) less than $2^{-14}$ at the figures for 1/2 and $2^{-42}$ at those for $2^{-20}$, which shifts no figure by 0.001. The bridged rows put $4T$ over each work factor and add $2^{-69}$ (S5).

| Reading | First stage, A(a) by S9.2 | First stage, A(b) | Second stage, both |
| --- | --: | --: | --: |
| Capped | **120.2** (106.8) | **114.2** (104.5) | **111.1** (101.4) |
| Capped, bridged | 119.2 (104.9) | 113.2 (103.4) | 110.1 (100.4) |
| Full | 124.0 (106.8) | 119.2 (104.9) | 116.4 (104.9) |
| Full, bridged | 122.8 (104.9) | 118.2 (104.1) | 115.5 (104.0) |

S9.2 uses an extractor made for chains with no merges, and Theorem M alone gives 117.2 for its 120.2. Once the second stage begins, its figures apply to older notes too. In the same script Theorem B (a sketch), less its KEM terms and at $N_c=2^{40}$, comes within 0.7 bits of A(b).

**Honest work** counts in $T$. [We estimate it](../../code/systems/approval-count-bounds/honest_work.py) at $2^{68}$ on a full chain, apart from scans and mining, so the bounds [start](../../code/systems/approval-count-bounds/tables.py) at $2^{-59}$ to $2^{-57}$ before the attacker does anything.

**Many victims.** With no limit on the number of keys ($U=T$), the terms in $U$ alone cap A(b) at 117 (98) bits, so the capped figures at 1/2 fall by less than 0.1. Choosing the victim late costs more. By [the same program](../../code/systems/approval-count-bounds/tables.py), among $2^{30}$ solo keys, A(d) gives 94 (75) bits and starts at $2^{-27}$. It starts above $2^{-20}$ if $T$ includes a billion accounts' scans, or $2^{57}$ to $2^{63}$ approvals depending on how they are charged, unless we [use the form of Theorem M that counts queries](approval-count-bounds.md). Among $2^{26}$ accounts that each need 9 of 16 members, it gives 84 bits and starts above $2^{-20}$.

**Lost payments.** For Lost on strings we must add $\mathsf{miss}$, a union bound over all the encapsulations that an attacker could try. At the failure rates of FIPS 203, this term alone reaches 1/2 at the following $\log_2T$, so in four of the six cases it decides what we can prove.

| | ML-KEM-512 | ML-KEM-768 | ML-KEM-1024 |
| --- | --: | --: | --: |
| $\mathsf{cor}$ | $2^{-138.8}$ | $2^{-164.8}$ | $2^{-174.8}$ |
| Solo accounts, $`2^{33}T\,\mathsf{cor}`$ | 104.8 | 130.8 | 140.8 |
| Shared accounts, $T^2\mathsf{cor}$ | 68.9 | 81.9 | 86.9 |

Honest work counts here too. With shared accounts, the $2^{68}$ of a full chain [starts](../../code/systems/approval-count-bounds/tables.out) the term at $2^{-2.8}$, $2^{-28.8}$ or $2^{-38.8}$. Scans of $2^{78}$ steps make it vacuous for ML-KEM-512, and of $2^{83}$ for ML-KEM-768 as well. The form of $\mathsf{miss}$ that counts queries avoids this, since scans only repeat the queries for an account's keys. With $2^{33}$ honest key pairs and $2^{40}$ honest parts and rebuilds, it starts at $`2^{73}\,\mathsf{cor}`$, which is $2^{-65.8}$, $2^{-91.8}$ or $2^{-101.8}$. The table then [holds](../../code/systems/logged-ledger-theorems/kem_terms.py) with $T$ read as the attacker's own queries.

**The prototype** runs proofs of full size on a toy chain. A payment of one group [uploads](../../code/systems/logged-design/chain/times.out) 156 kB until year 10, 186 kB until year 20 and 248 kB until year 40, plus 1.4 kB in the first stage. S10 has the bytes on chain, and [the design's page](logged-design.md) the times. In a block of 910 payments, the direct path keeps fewer bytes than mergers who take sixteen payments each, or fewer.

For comparison, [the recursive design](recursive-design.md), which assumes extraction, uploads 81 or 128 kB. On chain it keeps a body of 352 bytes and a share of a block proof of 60 or 107 kB, 472 or 567 bytes at its cap of 500 per block, against 902 to 1,030 here at 910, all without memos.

## 10. What is forced, related work and Lean

**What is forced.** Corollaries 4 to 6 of [the barriers for steps that leave no trace](../zero-knowledge/untraceable-steps-barriers.md) limit rerandomizing, sync services and hiding the number of signers, each for a restricted class of schemes. S11 compares those classes with this design.

**Related work.** Nullifiers that change by epoch and capped fees come from Tachyon, and its documentation has the idea of moving spend authority into the proof. Leaving the oracle's inputs with the verifier is how [Chalkias, Garillot, Kondi and Nikolaenko](https://eprint.iacr.org/2021/350) half-aggregate Schnorr signatures, and how [Aardal et al.](https://eprint.iacr.org/2024/311) aggregate Falcon signatures. [Chen](https://eprint.iacr.org/2025/1905) builds a SNARK from folding that likewise keeps Fiat–Shamir out of its circuits.

Our approval proof proves the relation that [Bellebaum](https://eprint.iacr.org/2025/1193) uses to blind keys with symmetric primitives. Its commitment, and the switch to a key that makes forgeries false, follow the analysis of FAEST by [Baum et al.](https://eprint.iacr.org/2026/164), who build on Naor and on [Katz and Wang](https://doi.org/10.1145/948109.948132). S11 has further references. Appendix C of [the design](logged-design.md) and Section 7 of [the merging page](../recursion/merging-cutting-proofs.md) have those on deriving challenges outside the circuit and on merging.

**Lean.** The [Lean development](../../lean/systems/logged-ledger-theorems) models the ledger, the four proof systems and the extractor, with lazily sampled oracles. Theorem A-L in [the list of assumptions](logged-design-premises.md) states its results and hypotheses in words, and `Join/Statements.lean` lists the statements.

| On this page | In Lean | Bits at 1/2, capped | Hypotheses |
| --- | --- | --: | --- |
| Lemma 2 | `short_real` | | None |
| Theorem M with A(a), merges admitted | `both_tied`, `both_read` | 111.1 | Circuits, block proofs, formats, size, finders |
| The same, no merges | `sealed_tied` | 112.7 | The same |
| A(a) by S9.2 | `stage1_tied`, `stage1_read` | 120.2 | The same, less size. As in S9.2, there are no merge proofs, each octet has one stub, and the finders are that lemma's two |
| Thf in A(b) | `both_raid`; `thief_bytes` | 111.1; 114.2 | Circuits, block proofs, formats, size and finders, up to three gaps for the PRF and AES. `both_raid` adds $U2^{-119}+T^2(2^{-479}+2^{-256})$. `thief_bytes` drops size and needs $U\le 2^{50}$, no merge proofs, and each record with all groups of its octet on one stub; its finders are the two of S9.2 and one that searches a run for a collision under first digests. Both take approvals under one type, made with fresh true randomness |
| The last claim of A(a) | `block_le`, `Led.issued` | | The rules on coins in Theorem C-L |

The hypotheses are that a group's constraints imply its clauses, that the approval proof's tables compute $F$ and $P$, that merge proofs use the weights that Lean lists and leaf proofs fit their gates, that $H$ is a sponge whose permutation those gates compute, that block proofs run the protocol of S4 on tables whose constraints imply the items' tests, that formats are as in S1, that $`N^{*}\le 2^{46}`$, that the finders keep to their work factors, and that (Sc) has probability at most $T2^{-127}$. The events count on chains that take no transparent input twice and give every deposit one. For A(a) at the level 1/2 and one timing, the bound on $`N^{*}`$ can go at $T\le 2^{111}$ (`both_unsized`).

The two tied bounds hold for any reader of block proofs that is sound round by round, as Theorem S4.3 shows of ours. They take an oracle whose challenges are exactly uniform, and `both_refused` and `stage1_refused` carry them to one that answers in bytes and redraws or refuses the challenges that a type bars. For theft that step is argued and not checked. The decoders of bodies and witnesses are parameters. The bounds `both_read` and `stage1_read` fix them to given cells and given forms of degree at most 4, which we take from the circuits. Lean counts queries, the pointers in them and reruns, and we read each run as time $T$, which includes the $2^{12}$ calls per opening.

The figures differ for these reasons. Lean's Theorem M decodes every approval proof, where ours uses (S), so without merges it gives 112.7 against our 117.2 for supply. The 120.2 comes from the extractor of S9.2, and `thief_bytes` reaches 114.2 along the same route. With merges, round 2 of the merge proof dominates in both, at 111.1. In the full reading Lean's slightly larger constants give 123.9 and 116.3 for our 124.0 and 116.4. The $2^{112}$ of [the flat design](flat-ledger-theorems.md) is another ledger's, with 52-byte digests.

The instances are toys; those that mine take exactly uniform challenges. In `paid_120` and `paid_111` all hypotheses of `stage1_tied` and `both_tied` hold at $T=2^{120}$ and $2^{111}$, and V accepts a payment that spends a mint. In the second, a one-slot merge proof carries the group and its approval proof, and the extractor reads them from its word. `paid_read_120` and `paid_read_111` do the same with the decoders fixed to cells. In `spent_114` the hypotheses of `thief_bytes` hold while a named note is spent under the device's approval.

Other toys test the rules. If any one of [47 clauses](../../lean/systems/logged-ledger-theorems/README.md#witnesses) of the model is dropped (four of them together with a clause that repeats or implies them), some chain with witnesses and no collision among calls in range breaks a guarantee or leaves a note without a path. Six of these chains use a number that overflows its field. The steps given witnesses for Sup, Dbl, Dev and Thf [hold without eight further clauses](../../lean/systems/logged-ledger-theorems/fewer-rules/), including $2\le n$, $`w<2^{51}`$ and $y_j^1=0$ for $p=0$.

Lean also proves one part of the mechanical check. For the merge proof as Lean lays it out, a slot's tables ask Check of its children and $\varphi$, and no more, given that the group proof's tests fit the gates (`lists_tabled`). Two other pages give reductions for first-stage validators written in Lean, one for [supply integrity](lean-supply-reduction.md) and one that [adds theft](lean-validator-trust.md).
