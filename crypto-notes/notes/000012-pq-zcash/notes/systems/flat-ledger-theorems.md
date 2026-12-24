# A pruned shielded ledger with no Fiat–Shamir hash in any circuit

[Tachyon](../../01-tachyon.md), the proposed next protocol for Zcash, is built on proofs that verify other proofs. A circuit that verifies a proof must compute its Fiat–Shamir hash, and a hash that a circuit computes is no longer a random oracle. So recursive designs assume that witnesses can be extracted. How much of Tachyon can we keep if we insist on proving extraction instead?

Our answer is [the flat design](flat-design.md), which has no recursion. Each payment has one hash-based *wallet proof*, which leaves one digest per round on chain. Validators derive the challenges from those digests themselves, outside any circuit. The rest of the verification needs only an ordinary hash, and a *block proof* does it for all the payments in a block.

The ledger keeps nullifiers that change with time, validators that discard old state, and signing devices that hold only a seed. We prove it safe and private against classical attackers in the random-oracle model, without assuming extraction. ([Another page](../quantum-proofs/quantum-ledger-reductions.md) adapts it for quantum attackers.) In exchange, wallets upload most of a megabyte per payment and read the whole chain.

## 1. The ideas and the results

### A spend proves its own history

A *note* is a shielded coin, and its *nullifier* is the value that marks it as spent. A Zerocash validator must remember every nullifier forever. [Bowe and Miers](https://eprint.iacr.org/2025/2031) propose evolving nullifiers: a note has a different one in each *epoch*, so validators can forget the old ones. Our epochs last about a month. When one ends, validators sort its nullifiers into a Merkle tree, the *epoch tree*, and a few days later they keep only the root.

Suppose that a note made in epoch 3 is spent in the middle of epoch 7. The payment shows the nullifier for epoch 7, which validators can look up. Its proof shows that the nullifiers for epochs 3 to 6 are absent from their trees, by opening the two neighbors between which each would have been sorted. Had the note been spent in epoch 5, that gap would not be there.

We call one such proof of absence a *read*. To hide a note's age, every input pays for the same number $K$ of reads, whether or not it needs them. $K$ rises as the chain ages, from 128 for a chain of ten years to 512 for one of forty.

### Short names on chain, wide words in witnesses

Our extractor finds witnesses by rewinding the attacker, which roughly squares the work. An attacker who cheats in $2^{112}$ steps gives us a collision in about $2^{224}$. For a 32-byte hash that says nothing, since anyone can find a collision in $2^{128}$. So every hash that the safety proof compares on witnesses is wide, with 57 or 64 bytes.

Nullifiers can still be short on chain. The wallet computes a 64-byte word and sends it in the clear with its proof. Such a value, public but left off the chain, is a *port*. The chain holds only the port's 32-byte hash, its *name*, and the block proof ties the two together. The block proof's own extractor needs no rewinding. So two ports with one name are a collision found in the attacker's own time, and for that 32 bytes are enough.

### A theft hands over its forgery

The *device* holds the seed and signs. The *host*, the untrusted computer that drives it, hides the signature and its key inside the wallet proof. To turn a thief into a forger, we could rewind and extract the signature. But that forger would take the squared time, and would ask for new signatures in every replay.

Instead, the ports include the signature, encrypted so that it can be read with the secrets of any note that the payment spends. In our security game, a thief wins by opening the note that was stolen. That opening decrypts the signature, and the reduction has its forgery after a single run. Rewinding is needed only to show that what it decrypts is a valid signature.

### What we prove

We model two hashes as random oracles, and a third, TurboSHAKE256, as a fixed function that circuits may compute. We assume that the circuits express the stated relation, which for ours rests on a lemma and on tests, and that the ledger's public coins, the *transparent pool*, are sound.

**Safety (Theorem A).** Take an attacker who creates shielded value, spends a note twice, or alters a payment that a device approved, while keeping its transaction identifier. (An approval deliberately leaves three things open: the chain state that the proof refers to, the fee up to a cap, and the nullifiers of padding inputs.) Except with small probability, this attacker yields a collision of truncated TurboSHAKE256. For payments with two inputs, ideal oracles and the designers' security claim for that hash, our bound on the attacker's success reaches 1/2 at about $2^{112}$ total work.

Theft and freezing have a second bound. A note is frozen if its owner, given the whole chain, can no longer make a valid spend of it, although the $K$ in force covers the chain's age. Except with small probability, an attacker who steals or freezes a note without its owner's seed yields a collision or a forged signature.

**Privacy (Theorem B).** Take wallets that validate the chain and keep no state. The bytes that they send can be simulated from a listed leak, even when payments are dropped, wallets are cloned or restored, and the chain reorganizes. Whether a secret may be disclosed is fixed when it is first used. This theorem also assumes a PRF, and encryption whose ciphertexts cannot be told from dummy ones, even with a decryption oracle.

The 112 bits are for inflation, double spending and altered payments. The bounds on theft, freezing and privacy are stated in terms of the security of the signature scheme, the KEM and the PRF. The terms for the first two carry factors that count accounts, addresses and memo entries. With many users and the prototype's signature and cipher, these bounds give well under 112 bits (Section 9).

### What it costs

The table is for a payment with two inputs, a payee and change. Our figures come from a prototype with synthetic epoch trees (Section 7). Its on-chain bytes are [computed](../../code/systems/flat-design/costs.out) for $K=256$, and its ranges run from $K=128$ to 512.

| | Flat design | Tachyon ([our estimates](../../code/shared/tachyon-sizes/), December 2026) |
| --- | --- | --- |
| On chain without memo, at 910 payments per block | 908 bytes | 0.77 kB |
| The same, at 75 per block | 3.9 kB | 0.99 kB |
| Upload | 644–841 kB | about 7.0 kB, whether or not the proof is to be merged |
| The device's reply | 17 kB | 64 bytes per spend |
| Proving, after the device has signed | 0.44–0.66 s | |

Our payments must also carry a *memo*, the ciphertext that tells the payee about the note. It adds 1.2 kB, for 2.1 kB in all at 910 per block. At 12 payments per second, every wallet reads 2.2 GB per day. Nobody can merge proofs on the way to a block, no service can take over the proof of a note's history, and a payment must be signed before it is proved. Section 8 has the full list of losses.

## 2. From proofs to witnesses

We use the compiler and the main theorem of [the ledger theorem with no oracle in any circuit](ledger-theorem-no-oracle.md), and restate them here. Every result on this page is stated under [the ledger's assumptions](flat-ledger-premises.md), which fix encodings, ranges and the duties of each party, and which we cite by item. Sections S1 to S9 are in [the supplement](flat-ledger-theorems-details.md).

### The model

$G$ and $G'$ are independent random oracles, with a tag for each use. Wallet proofs take their challenges from $G$, block proofs take theirs from $G'$, and no relation calls either. The hash that circuits do compute is $h$, a fixed sponge with a 1,600-bit state and 64 bytes of output. We take $h$ to be [TurboSHAKE256](https://eprint.iacr.org/2023/342), Bertoni et al.'s sponge on twelve rounds of Keccak. The prototype uses BLAKE3 for $G$ and BLAKE2b for $G'$, and no circuit or signer uses BLAKE.

By "oracle" we mean only $G$ and $G'$. Memos are encrypted with a KEM, whose security proof has oracles of its own, among them SHAKE256, which our circuits compute when they check a signature. Here the KEM's properties are assumptions (S8, with Theorem S8.1).

Time is a strict bound on the total work that all parties ever do, precomputation included, on a classical machine with free memory. Its unit is one call of the sponge's permutation. A query passes a long prefix by pointer, and the bytes of an oracle's answer count with their query and are filled in when first read.

Some program simply prints a collision of $h$, so we cannot assume that none does. Following [Rogaway](https://eprint.iacr.org/2006/281), we consider explicit programs that take no advice, and build from the attacker an explicit collision *finder*. A problem has *work factor* $W$ for a finder if the finder's probability of success is at most its expected time divided by $W$.

If collisions on $n$ bits are found with probability at most 1/2 in $2^{n/2}$ steps, then $W=2^{(n-1)/2}$ is a work factor (Lemma 4 of the ledger theorem's page). The designers' Claim 1 for TurboSHAKE implies this for $n\le 509$ (Section S9 of [a supplement to the quantum reductions](../quantum-proofs/quantum-ledger-reductions-segments.md)).

### The interactive proof

A wallet proof starts as an interactive oracle proof (IOP). Its instance is a *statement* $x$ together with the ports. The prover's first message is a table of $\ell$ *columns*, of which the verifier will see only a few, and its later messages are read whole. Challenge $\rho_i$ follows message $i$. The last challenge, $\rho_r$, names the columns to open, at least one. We need two properties, which Section 6 proves for our IOP.

**(CK), column knowledge.** For $`i<r`$, challenge $\rho_i$ has a *bad set* of density at most $\varepsilon_i$, fixed by the instance, the table, the messages up to $i$ and the earlier challenges. There is a decoder with the following property whenever no challenge is bad. For every set of columns, if the accepted $\rho_r$ that open only columns in the set have density above $\varepsilon_r$, then the decoder finds a witness from the instance, the messages, the earlier challenges and those columns.

The point of (CK) is that the decoder can work from part of the table. Rewinding shows the extractor only the columns that the prover is willing to open.

**(Z1), zero knowledge.** Given the instance and the challenges, the messages and opened columns can be sampled with their honest distribution, in the prover's time.

### Compiling it

The prover hashes each column behind a 32-byte salt into a Merkle tree of fixed shape under $h$. Each round then ends in a *digest*, a truncated value of $h$. The first, $d_1$, hashes a 32-byte key, the ports, the top nodes of the tree and a nonce. Each later $d_i$ hashes the untruncated $`d_{i-1}`$, message $i$ and a nonce. Columns, nodes and the inputs of digests are encoded injectively. The oracle sees only the statement and the digests:

```math
G(\mathrm{ty},i,x,d_1,\ldots,d_i,lk_{i-1})=(g_i,lk_i,\rho_i).
```

Here ty, the proof's *type*, is a $G$-*digest*, meaning a 256-bit hash under $G$, of the ledger's identity, the IOP and all the tables that define its circuit. Types come from a finite, trusted family. The challenge $\rho_i$ is uniform, and the 256-bit *link* $lk_i$ forces the queries to come in order. The $b_i$ bits of $g_i$ are for *grinding*: the prover must try nonces until they are all zero. It takes the least nonce that works, up to $2^{b_i+11}$, however it splits the search. The nonce has a fixed place in the digest's last permutation call.

The digests $(d_i)$ are the *stub*, which stays on chain. The key, ports, messages, nonces, opened columns and paths are the *body*, which does not. Verification splits in the same way.

- *Derive* queries $G$ on the stub, refuses unless every $g_i=0$, and returns the *record*: ty, $x$, the stub and the challenges. Every validator runs it.
- *Check* tests a body against a record. It calls only $h$, so it can go in a circuit.

A block proof shows that every record in a list has a body that passes Check and *Tie*, a predicate of the statement and ports. It comes with a deterministic *reader*, which recovers those bodies from the log of queries to $G'$, except with probability $\kappa$. S2 gives our block proof.

### The extraction theorem

Theorem C lets us reason as if every proof on the chain came with its witness. To state it, we pack a whole security game into one program, the *main line*. It runs all parties, the validator, the reader, and the tests and selection below. It takes time $T$ and samples $Q\le T$ answers of $G$.

The main line may also program $G$, as the privacy proof does. A proof is *untouched* if no query that holds its triple $(\mathrm{ty},x,d_1)$ is programmed. In a query, two parts of $x$ may be replaced by their $G$-digests, which the validator computes. Neither these nor the types are ever programmed, and the main line asks for the types first. A new $G$-digest *clashes* if it equals an earlier one, or one of the three fields of an earlier proof query that hold such digests: ty and the two parts of $x$.

A run is *clean* if the reader succeeds, the queries of untouched proofs came in order, and no $G$-digest clashes. A rule of the game *selects* untouched proofs with distinct triples. On an accepted clean run, each selected proof must be a record from Derive with a body that passes Check.

Let Win be an event of accepted runs, and Short another event, which will collect the failures that can be seen without rewinding. Win is *witnessed* outside Short if, on every clean run in Win and not in Short, any witnesses for the selected proofs give a collision of $h$ truncated to $\omega\le 62$ bytes. On every input, the search for this collision must take time at most $T$, plus $T$ for each witness with its decoding.

**Theorem C (extraction).** Let every type have (CK), let $T\ge 4$, and let $i$ run over the rounds of all types in the family, which is fixed in advance. Let $W_i$ be a work factor for collisions of digest $i$, and $`W^{*}`$ one for collisions of $h$ on $\omega$ bytes, for the finders of [the ledger theorem](ledger-theorem-no-oracle.md). Put $`\chi_i=(\ell+1)/W^{*}`$ in first rounds and $\chi_i=0$ in the others. Then an event that is witnessed outside Short has probability at most $\Pr[\mathrm{Short}]+\varepsilon_C$, where

```math
\varepsilon_C=\kappa+\frac{2.25\,T^2}{2^{256}}+Q\max_i2^{-b_i}\left(\varepsilon_i+\frac{T}{W_i}+\chi_iT\right)+\sum_i\frac{T}{W_i}+\frac{2T}{W^{*}}.
```

*Proof.* This is Theorem 2 of that page, with ordinary collisions and no labels, carried to our format by Section 3(a)–(c) of [its supplement](ledger-theorem-extractor.md). Two features of the first digest need a word. Its key is part of what it hashes, like the nonce. Its top nodes stand for the root: they sit at one height, each column lies under a fixed one of them, and two different columns with paths to the same top node give a collision of $h$. The second term covers a clash and queries out of order. Step $j$ of a run has at most $4(j-1)$ values to clash with, so clashes cost at most $2T^22^{-256}$. Queries out of order cost $Q2^{-256}\le T^22^{-258}$. ∎

The finder behind $\chi_i$ and the last term has expected time at most $T(2+(\ell+1)N)$, where $N$ is the expected number of first-round queries that pass the grinding test. The 2 pays for one run and for the fixed part of the search. Each selected proof has such a query of its own, which pays for $\ell$ replays on average and, with the last unit of $\ell+1$, for one witness with its decoding. The finder runs the search once, after all its replays. So a search whose fixed part takes $T_s$ longer adds $`T_s/W^{*}`$ to the bound.

The squared work is the product $QT$ in the third term: the extractor may replay the whole run from each query that passes the grinding test. A replay repeats the run up to that query. It shares the answers to all earlier queries, including bytes not yet read, and draws everything later anew, starting with that query's link and challenge.

### From oracles to real hashes

[Luykx, Mennink and Neves](https://eprint.iacr.org/2016/827) and [Gunsing](https://eprint.iacr.org/2022/283) analyze the step from a compression function to an oracle. That step charges for a simulator's time, so it changes the figures. With ideal oracles, Theorem A's first bound [reaches](../../code/systems/flat-ledger-theorems-details/sizing/payment_proof.out) 1/2 at $2^{112.1}$ work and $2^{-20}$ at $2^{93.5}$. (We round such figures down.) If both oracles are [chains of one-block BLAKE2b calls](../quantum-proofs/chained-blake2b-oracles.md), with BLAKE2b's cipher modeled as weakly ideal, [we compute](../../code/quantum-proofs/chained-blake2b-oracles/bits.out) $2^{111.1}$ and $2^{93.5}$. For $G$ the prototype instead calls BLAKE3 under public keys, and [we assume](hash-modes.md) that such calls act as a random oracle.

Fiat–Shamir with a real hash remains a heuristic, even when no circuit is meant to compute that hash. [Bartusek et al.](https://eprint.iacr.org/2019/997) give contrived Merkle-tree proofs that are unsound under any Fiat–Shamir hash, and our relation does compute $h$, the hash of the proof's own Merkle tree. [Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118) attack a proof system that leaves the inner layers of a computation uncommitted, as our block proof does. Our circuits are fixed and their uncommitted part is one permutation deep. Whether this suffices is open.

## 3. The ledger

A payment is fixed in two stages. The device approves a *plan*, which says which notes are spent and who is paid. The host then makes a *version* of the payment, by choosing a fee and an *anchor*, a recent state of the chain, and proves it. If that version is never mined, the host can make another under the same approval, within limits that the plan sets.

### Building blocks

We write $h^{\mathsf{t}}(y,y';\iota)$ for one permutation call on two 64-byte words, an integer $`0\le\iota<2^{51}`$ and a tag $\mathsf{t}$, which stands last. Short fields are filled with zeros. The tags vk, tx and en take longer inputs, and st gives a longer output. Calls are encoded injectively, lengths included, and so are oracle inputs, each under a role. All numbers are unsigned, except the amount $vbal$ below.

$`[y]_j`$ is the first $j$ bytes of $y$, and $\omega=57$. A word's name, $\mathrm{name}(y)$, is $`[h^{\mathsf{nm}}(y)]_{32}`$ read as a little-endian integer, with bit 255 cleared and bit 0 set. That leaves 254 free bits, and puts every name strictly between 0 and $2^{256}-1$. The values $bl,nk,rcm,s,\theta,ok,hk,ec,k$ and $\nu$ below have 32 bytes.

A 31-byte identifier $pid$ binds the network, $h$, $\omega$, the tags, the formats of calls, the timing at genesis, the signature and encryption schemes, and the number $J$ of addresses in an account. A *branch* names the rules and types in force between two upgrades.

The signature scheme (Gen, Sign, Ver) is stateless and deterministic, has context $pid$, and uses a hash that does not instantiate $G$ or $G'$. The prototype's is SLH-DSA-128f.

The encryption scheme (Enc, Dec) composes a KEM with a symmetric cipher, the DEM, and neither calls $G$ or $G'$. The DEM adds $t_D$ bits and is deterministic, correct and *tidy*: under each key it accepts only one ciphertext for each plaintext. On keys that pass a public test, Enc always succeeds and has a fixed length. Its randomness is $G(ec,ek,\text{plaintext})$, for a seed $ec$ that the payer chooses.

### Keys, notes and nullifiers

An **account** has a signing key with verification key $vk$, and a *view root* $vr$. The randomness of Gen and $vr$ are both of the form $G(\text{seed},\text{role},pid,\text{account})$. Two more keys are values of $G(vr,\cdot)$: $ok$ recovers change, and $hk$ supplies the host's randomness. The account's key digest is

```math
kd=h^{\mathsf{kd}}(h^{\mathsf{vk}}(vk),uw).
```

The *upgrade word* $uw$ is a field reserved for a later change of signature scheme. Devices and hosts set it to 64 zero bytes, so here it only holds a place, and the relation leaves it free. [Posted approvals](../wallets/wallet-options.md) use that place for a group's policy.

An **address** $`u<J`$ takes $bl$, $nk$ and a KEM key pair $(dk,ek)$ from $G(vr,\cdot,u)$. The blinding value $bl$ hides the account, and $nk$ is the nullifier key. The address is $(pk,ek)$, and address 0 receives change:

```math
ak=h^{\mathsf{ak}}(bl,kd),\qquad pk=h^{\mathsf{pk}}(ak,h^{\mathsf{nk}}(nk,pid)).
```

A **note** of value $v$ with randomness $rcm$ has an owner word and a commitment,

```math
ow=h^{\mathsf{ow}}(rcm,pk),\qquad cm=[h^{\mathsf{cm}}(ow,a\Vert j\Vert pid;v)]_{\omega}.
```

Here $a$ names the plan that made the note, and $j$ is its index among that plan's outputs. These two keep even a malicious payer from making the same note twice. We write $c$ for the word $cm\Vert 0\Vert 1$.

The note's **nullifier** for epoch $f$ comes from a key $kx$, which takes both $nk$ and $rcm$ to compute:

```math
kx=[h^{\mathsf{k}1}(nk,c)\oplus h^{\mathsf{k}2}(rcm,c)]_{32},\qquad y_f=h^{\mathsf{nf}}(kx\Vert pid,c;f),\qquad nf_f=\mathrm{name}(y_f).
```

A *dummy* input pads a payment and spends nothing. It has $c=0$ and $y_f=h^{\mathsf{dm}}(s\Vert pid,0;f)$, for a seed $s$.

### Plans and versions

A **plan** of *class* $`n\in\{2,4,8,16\}`$ has $n$ inputs and $n$ outputs. Output 0 is the change, and outputs $1,\ldots,n-1$ are for payees. A chain of tagged calls hashes these fields into a digest $D$:

- the change's owner word $ow_0$, and its value $w$ before the fee;
- the highest fee $cap$ and the last anchor $`l_{\mathrm{max}}`$ that a version may use;
- $id$, a nonzero word that names the first transparent input injectively, or 0 if there is none;
- the inputs $c_1,\ldots,c_n$.

The plan's word is $B=h^{\mathsf{B}}(\theta,D;n)$, where the random $\theta$ hides $D$, and its name is $a=\mathrm{name}(B)$.

The **memo** has an *entry* $\mathrm{Enc}(ek;v,rcm,\text{text})$ for each output $j>0$. The change needs only seven bytes, $`w\oplus[h^{\mathsf{pd}}(ok,a)]_7`$, because its owner can recompute the rest: $`rcm_0=[h^{\mathsf{ch}}(ok,\eta)]_{32}`$, where $\eta$ is the hash under en of the DEM part of entry 1.

The **signed data** are $pid$, the branch, $n$, $vbal$, an expiry height, the transparent part without its signatures, the payees' commitments $`cm'_1,\ldots,cm'_{n-1}`$, the memo and $a$. The amount $vbal$ leaves the shielded pool if it is positive. The first 32 bytes of the hash of these data under tx are $m$, which is both the transaction identifier and the message that the device signs.

A **version** adds unsigned data: an anchor $l$, the fee, the change's commitment $`cm'_0`$, and for each input a name $nf_i^0$, with a second name $nf_i^1$ exactly when the bit $p$ below is 1. A second identifier covers these data and the stub. Transparent signatures lie outside the version.

### Epochs and anchors

Block $t$ lies in epoch $\mathrm{era}(t)=\lfloor t/E\rfloor$. *Anchor* $l$ is the state after $l$ blocks, and a version that cites it can be mined in blocks $`l\le t<l+\Lambda`$. The anchor's *index* is $e=\lfloor\max(l-\gamma,0)/E\rfloor$, which is the epoch as it stood $\gamma$ blocks earlier. The wallet proof covers the epochs before $e$, and the validator covers the rest.

We take $E=2^{15}$, which is 28.4 days at 75 s per block, with *lag* $\gamma=512$ and *life* $\Lambda=4096$.

Near the end of an epoch, a wallet cannot know in which epoch its version will be mined. So we put $p=1$ if block $l+\Lambda-1$ lies past epoch $e$, and $p=0$ otherwise, and the version shows names for epochs $e$ to $e+p$. Since $\gamma+\Lambda\le E$, these suffice: $e\le\mathrm{era}(t)\le e+p$.

### The validator

The **note tree** has depth $10+29$, with a subtree for each epoch, and its root at anchor $l$ is $rt_l$. A leaf is $cm\Vert\beta\Vert 1$, where $`\beta<2^{12}`$ is the epoch of the block that added it. Empty leaves are 0.

$F_f$ is the set of names that validators *file* in epoch $f$. Its **epoch tree** has depth 28 and root $R_f$. It lists the names in order between the sentinels 0 and $2^{256}-1$, four to a leaf. Neighboring leaves share one value, so that every gap lies within a leaf. The last leaf and the padding leaves are filled with $2^{256}-1$. Every leaf is hashed, under a tag that nodes do not use. In both trees a node has 64 bytes, its call names the tree and the height, and paths have full depth.

A rule called *room* makes both trees fit. It allows at most $2^{14}$ inputs per block and 1,023 epochs, and also caps a weight that counts a block's bytes and the lists that its proofs cover. The class $n$ fixes the memo's length.

At block $t$ the validator takes the versions in order, and does the following for each.

- It computes $m,id,e,p$, and the one type that the branch, $n$ and $l$ fix. That type's *capacity* $`K<1023`$, the number of epochs that it can read, must be at least $e$.
- It tests formats, anchor, expiry, branch and room, and that $`0<\mathrm{fee}<2^{51}`$ and $`|vbal|<2^{51}`$.
- Input by input, it requires $nf^0\notin F_e$ and, if $p=1$, $`nf^1\notin F_{e+1}`$. It files the name for the block's own epoch, $nf^{\mathrm{era}(t)-e}$.
- It appends the $`cm'_j`$ to the note tree, and runs Derive on the stub.

It then verifies the block proofs, whose lists of records must partition the block. The header covers all the block's bytes and the roots, and the validator tests it.

We treat the transparent pool of the same chain as an interface, with its signature scheme as a parameter (item 10). Coinbase issuance and fees are paid there and no theorem counts them, so *supply* means that of the shielded pool. We assume the following.

**(Tr).** The transparent pool takes each input once, and no input's name recurs on the chain. It reads no nullifier, stub or proof. It pays out $vbal$ more than it takes in, and never less than 0. Last, each input's owner authorizes $m$ after running the tests of Approve (below), and logs it, with one such party to a version.

The last clause only says what it means for a deposit to have been approved. The bounds hold without it.

### The relation

All types prove one relation. The statement is the version, $rt_l$ and $`R_0,\ldots,R_{e-1}`$. The ports are the nullifier words $y_i^0,y_i^1$, the plan's word $B$, and the encrypted signature: a ciphertext $ct$, a nonce $\nu$ and a wrapped key $wr_i$ for each input. Tie says that the names shown and $a$ are the names of their ports, and that $y_i^1=0$ if $p=0$.

A witness holds $vk$, $uw$, the signature $\sigma$, a key $k$, the plan's $`\theta,w,cap,l_{\mathrm{max}}`$, and each output's $ow_j$ and value $`v'_j`$. For each input it holds a bit *real*, the note's $bl,nk,rcm,v,a,j$ and $\beta$, a seed $s$, a path and reads. It must meet five clauses.

1. A real input has $cm$ computed from $vk$, $uw$ and its own fields, a path from $cm\Vert\beta\Vert 1$ to $rt_l$, and $`y^d=y_{e+d}`$ for $d\le p$. A dummy has $v=0$, $c=0$, and these $y^d$ computed under dm. For both, $y^1=0$ if $p=0$.
2. For a real input and each epoch $`\beta\le f<e`$, the name $nf_f$ lies strictly between two neighbors in a leaf under $R_f$.
3. The outputs are $`cm'_j=[h^{\mathsf{cm}}(ow_j,a\Vert j\Vert pid;v'_j)]_{\omega}`$, with $`v'_0=w-\mathrm{fee}`$. The limits hold: $`\mathrm{fee}\le cap\le w<2^{51}`$ and $`l\le l_{\mathrm{max}}<2^{56}`$. The values balance in the integers: $`\sum v=\sum_{j>0}v'_j+w+vbal`$.
4. $B$ is computed as above, and $\mathrm{Ver}(vk,m,\sigma)=1$.
5. $ct=\sigma\oplus h^{\mathsf{st}}(k)$, and each real input $i$ has $`wr_i=k\oplus[h^{\mathsf{w}1}(kx,\nu;i)\oplus h^{\mathsf{w}2}(bl,\nu;i)]_{32}`$.

Clause 5 lets anyone who knows $kx$ and $bl$ of a real input recover $k$, and with it the signature. The capacity $K$ is a public step function of the chain's age, and every payment proves $nK$ reads, idle or not.

### Devices, hosts and strangers

The **device** is a function of its seed and a request, and has two calls. *Addr* shows an address and its account number. A payee compares the address with the one that they hand out, and the number with one that they keep off the host.

*Approve* recomputes the payment. It derives the inputs on its own keys, and the outputs and entries from whole addresses, their randomness and $ec$. An unused output is a *filler*, with $v'=0$, any $ow$ and any entry of the fixed length. It then computes the change, the memo, $B$, $a$ and $m$. It tests $pid$, the branch, formats, lengths, each $ek$, ranges, $`cap\le w<2^{51}`$ and balance. It shows the user the account, the payees with their values and texts, $vbal$, the transparent part, $cap$ and the last height at which the payment can be mined. It signs $m$ and nothing else.

The **host** keeps no state either. It is a function of $vk$, $vr$, the chain, the user's intent, a string $fr$ that may supply fresh randomness, and the name of its software, $\text{build}$. All its randomness comes from $G$, in three steps.

- $ck_0=G(hk,\text{branch},\text{build},fr,\text{intent})$ gives the plan's randomness, $ec$ included, which completes the request.
- Dummy $i$ takes as its $s$ the first value of $G(hk,\theta,m,i,\cdot)$ whose names are not in $`F_e,F_{e+p}`$ and differ from the version's other names.
- $ck_1=G(hk,\mathrm{ty},\text{build},fr,x,\text{witness less }k)$ gives $k$, $\nu$ and the dummies' $wr$. With the ports and the witness it also gives the prover's *tape*, whose disjoint blocks are the IOP's masks, the salts and the first digest's key.

The witness bits that the host commits to are fixed by its build, $x$ and the witness. It tests the relation before proving and runs Check afterward, and sends nothing if either fails. For a payment with no real input the host signs under a throwaway key, and Approve still logs the request.

To find its notes, a host runs *Scan*. It tries Dec on each entry under each $dk_u$, taking $pk_u$ as the owner. It also runs the *change trial*, which recomputes $rcm_0$ and $w$ from $ok$ and tests $`cm'_0`$. Scan *credits* a leaf exactly when a trial opens it with fields in range.

A *release* is a version with its stub and body. **Strangers**, who share no secret with the wallet, relay releases after testing Derive, Check, Tie and the validator's rules. They can join or shorten lists of releases without proving anything. Anyone who holds all the bodies of a list can be its **block prover**.

## 4. Safety

### Pruning changes no verdict

A validator needs the names of an epoch only until the last anchor of that index expires, $\gamma+\Lambda$ blocks or about four days after the epoch ends. It keeps them $\delta$ blocks longer, so that it can undo blocks when the chain reorganizes.

**Lemma 1 (pruning).** Within the shielded state, verdicts read $F_e$ only below height $(e+1)E+\gamma+\Lambda-1$, and read anchors only $\Lambda$ deep. $F_f$ is complete at every anchor of index above $f$.

Let a pruned validator keep these sets and anchors $\delta$ blocks longer. Let it also keep the roots of all epoch trees, the note tree's frontier, recent header hashes, the transparent pool's state, and the data needed to undo blocks, as listed in item 11. Suppose that any consensus rules on mining work or time read only headers, which it keeps as needed, and a clock that validators share. If it never undoes below its greatest height less $\delta$, it gives the same verdicts as a validator that keeps everything and undoes no deeper.

*Proof.* An anchor of index $e$ has $`l<(e+1)E+\gamma`$ and serves no block after $l+\Lambda-1$. Versions of index $e-1$ may also read $F_e$, but they expire earlier. If $`f<e`$ then $(f+1)E\le l$, so epoch $f$ has ended at the anchor. Finally, the state is a function of the list of blocks, so the two validators agree on all that a verdict reads. ∎

### The game

An *opening* is a tuple $o=(kd,bl,nk,rcm,v,a,j)$ with every field in range. It determines $cm$, $c$ and $kx$, and $y_f$ and $nf_f$ for all $`f<2^{10}`$. It is *live* if $cm(o)$ is a leaf and $nf_f(o)\notin F_f$ for every $f$ from that leaf's epoch on. A *slot* is an input position of a mined version. The shielded pool's balance is $pool=-\sum(vbal+\mathrm{fee})$, summed over mined versions.

There are $U$ honest accounts. Their numbers are fixed in advance, and no call names any other. Their seeds are 32 uniform bytes, independent of each other, the oracles and the adversary, and are read only through $G$.

The adversary plays every host, prover, payer, relay, block prover and miner, and gets each account's $vk$ and $vr$. It may call Addr and Approve, for at most $2^{64}$ messages per key. Approve *logs* the request, the signed data and the opening of $B$. At any time the adversary may call *Reveal* to learn a seed. Devices have no state, so cloning one, restoring it or rolling it back only repeats calls.

The adversary outputs a chain that is accepted from block 0, and names the openings and other data of one of six events. In the first five, versions and commitments are counted by their places in that chain.

- **Sup** (inflated supply). Distinct live openings have values that sum to more than $pool$.
- **Dbl** (doubling). Two slots show names of one opening, or two versions have one $m$, or two commitments are equal.
- **Dev** (deviation from an approval). A version and a log entry have the same $m$, and one of three things holds, with $c_i$, $cap$, $`l_{\mathrm{max}}`$ and the change taken from the log. The version has other signed data, $\mathrm{fee}>cap$, $`l>l_{\mathrm{max}}`$ or another change. Or, for some opening $o$ and some $i$, just one of "$`c(o)=c_i`$" and "slot $i$ shows the names of $o$" is true. Or some live $o$ has $c(o)=c_i$.
- **Lost** (a lost output). A version has a logged $m$, and one of its outputs is missed by its owner's Scan. That output is the change, or one that the logged request pays to an answer of Addr.
- **Thf** (theft). An opening $o$ has the $kd$ of an unrevealed account, with any $bl$ and $nk$. Slot $i$ of a version shows a name of $o$, but the account has no log entry with that version's $m$ and with $c_i=c(o)$.
- **Frz** (freezing). An honest attempt to spend fails, as follows.

For Frz the adversary names an unrevealed account, a request that it approved, and an anchor $`l\le l_{\mathrm{max}}`$ that the next block may cite and that *has a type*, meaning that the branch and $n$ fix one for it whose capacity is at least the anchor's index. The request's real inputs $o_i$ must be distinct leaves under that anchor, and none may appear in a log entry of the account whose $m$ is mined. The adversary also chooses $`0<\mathrm{fee}\le cap`$, any $fr$, and further releases that together pass all tests. The game then makes the wallet proof and the block proof honestly.

Frz holds if the new release shares no name with the others and passes room, expiry, branch and (Tr), and yet proving fails or the next block is refused. The definition has two guards: these tests, and the conditions on the anchor. Without them, a request left stale by an upgrade would count as frozen. A schedule that lets $K$ fall below the index stops every spend, and Frz does not count this.

Every request that the device accepted counts as approved, so the user must compare everything that Approve shows with what they meant to pay.

### The theorem

We assume (Tr), that Ver accepts whatever Sign makes, and the following. S8 says where each assumption comes from.

- *One timing.* $E$, $\gamma$, $\Lambda$, the depths and room never change. Branches may change the types, $K$ and the block proof, at heights fixed before the run (Lemma B(a) of S3). Lemma B(b) there extends the theorem to upgrades that change the timing, under further conditions.
- *Correct circuits.* Each type has (CK) and perfect completeness, for constraints that can be met exactly when the relation holds (Section 6, and Lemma R of S1).
- *The block proof* has reader error $\kappa$. In every branch, an honest block prover succeeds on lists that pass Check and Tie unless it runs out of nonces, which has probability at most $\exp(-256)$ per query to $G'$ (Theorem S2.2).
- *Mining.* In Frz, the next block is granted its proof of work and any consensus rule on timestamps (item 12). The validator of Section 3 has no rule on timestamps.

Let $W'$ be a work factor for collisions on the 254 free bits of a name, and on the same bits of $m$. Let $\mathsf{euf}$ be the success of the forger in the proof, which takes time $T$ and attacks one key under chosen messages. Put $`\mathsf{del}=T\,\mathsf{cor}`$, where $\mathsf{cor}$ is the probability that the KEM decapsulates to a wrong key, on uniform randomness. The time $T$ also covers Scan, Ver, making the keys of all $U\le T$ accounts, and $2^{12}$ hash calls for each opening that the adversary names.

**Theorem A (safety).** Under these assumptions, put $\varepsilon_0=\varepsilon_C+T/W'$. Even if the adversary holds every seed,

```math
\Pr[\mathrm{Sup},\mathrm{Dbl}\text{ or }\mathrm{Dev}]\le\varepsilon_0.
```

The probability that any of the six events holds is at most

```math
\varepsilon_0+U\,\mathsf{euf}+UJ\,\mathsf{del}+\sum_i\frac{T}{W_i}+\frac{2T^2}{2^{256}}.
```

For one victim fixed in advance (in Lost, the owner who scans), we may take $U=1$.

*Proof.* We apply Theorem C to each bound. Nothing is programmed, and every mined version is selected. Their triples are distinct, since a repeated statement would repeat a name that the validator still tests.

A *clear call* is a tagged call of $h$ made by the validator (replayed without pruning), by Tie, a device, Scan or the honest host (its search for dummies' seeds included), or in evaluating an opening that the adversary names. All of these are known at the end of one run. The event (Sc) is that two clear calls under nm or tx, on distinct inputs, agree on the 254 bits. For the first bound, Short is (Sc). For the second, it is the union of (Sc) with Forge, Miss and Stop, which we define as they arise.

Outside Short, take any witnesses. Suppose that no two distinct tagged calls, clear or in witnesses, agree on $\omega$ bytes, since otherwise we have the collision that Theorem C asks for. We draw four conclusions, and then show that none of the events holds.

*(i) Inputs are leaves, and gaps are real.* Descend from $rt_l$ along a real input's path. Equal nodes have equal children, so $cm\Vert\beta\Vert 1$ is a true leaf. The witness of the version that made this leaf has a call under cm with the same output, so the two agree on the value. Descending from $R_f$ in the same way ends at a true leaf of the epoch tree. No filed name lies between its neighbors, and padding has no gaps, so $nf_f\notin F_f$ for $`\beta\le f<e`$. Likewise two openings with one $cm$ are equal, through the calls under cm, ow, pk, ak and nk.

*(ii) An identifier fixes the plan.* Among versions and log entries, one $m$ means one string of signed data, and so one $a$. By Tie, and since (Sc) fails, one $a$ means one $B$. So it means the same $`n,c_i,ow_0,w,cap,l_{\mathrm{max}}`$ and $id$.

*(iii) Leaves differ, and none is spent twice.* Each of these claims needs the other, so take the first violation of either in the validator's order.

Suppose that it is a repeated $cm$. The two calls that made it agree in $a$ and $j$, so they belong to two versions with one plan. If that plan had a real input, the second version would repeat it, which is an earlier violation. If it has none, balance gives $`vbal\le-w\le-\mathrm{fee}<0`$. So the plan has a transparent input, and its $id\ne 0$ repeats, against (Tr).

Suppose that it is a repeated input. Both slots have one opening and one leaf, of epoch $\beta$. Let the first be filed in epoch $f\ge\beta$. Let the second have index $e$ and be mined in epoch $f'\ge f$. If $`f<e`$, then $F_f$ is complete at the second's anchor by Lemma 1, and $nf_f\in F_f$ contradicts (i). Otherwise $e\le f\le f'\le e+p$. Then the second slot shows $nf_f$, and the validator tests it against $F_f$ after the filing, and refuses.

*(iv) A name fixes the note.* Let slot $i$ show $nf_f(o)$ as its $nf^d$. By Tie, and since (Sc) fails, its port is $y_f(o)$. The witness computes this port under nf or dm, so it makes the same call as $o$ does, under nf on $(kx,c,f)$. Hence input $i$ is real, its opening is $o$, and $f=e+d$.

*Sup.* By balance, (i) and (iii), $pool$ is the total value of the leaves that are not inputs. A leaf that is an input has had a name filed, so its opening is not live.

*Dbl.* By (iv), two slots that show names of one opening repeat an input. By (ii), two versions with one $m$ repeat a commitment. Step (iii) excludes both kinds of repeat.

*Dev.* By (ii) the version has the logged signed data and plan, and clause 3 then bounds its fee and anchor and fixes its change. By (i), (iv) and clause 1, slot $i$ shows the names of $o$ exactly when $c(o)=c_i$. That note's one leaf precedes the filing of its name, so it is not live.

*Lost.* The memo's entries and the change are those that the device made, and Scan tries them all. So it finds the output unless Dec gives a wrong answer on such an entry, which is the event *Miss*.

*Thf.* From $o$ and the ports, compute $`k^{*}`$ and $`\sigma^{*}`$ by clause 5. *Forge* is the event that the account is unrevealed, $`\mathrm{Ver}(vk,m,\sigma^{*})=1`$, and the account never signed $m$. It is decided within the run. By (iv) the witness has the opening $o$, so it has this $kd$ and this $vk$. Clause 5 then gives $`\sigma=\sigma^{*}`$, and clause 4 says that it verifies. So outside Forge the account logged $m$, and (ii) gives $c_i=c(o)$.

*Frz.* Test Forge at the first slot that shows a name of some $o_i$. Outside Forge there is no such slot, since its $m$ would be mined and logged with that input. Names lie strictly between the sentinels, the trees fit and $e\le K$, so the paths and reads exist. Distinct pairs $(o_i,f)$ and distinct seeds $s$ have distinct names. So each $s$ that the host passes over uses up a name already taken, and its search ends. *Stop* is the event that two seeds $s$ are equal, that two nonces of a round give one digest, that all the nonces of a round fail, or that the block prover runs out of nonces. Outside Stop, every test passes.

*The probability of Short.* (Sc) is a collision found in one run, so it has probability at most $T/W'$. For Miss, sum over the $UJ$ keys and the queries for Enc's randomness.

For Stop, two nonces with one digest are a collision, which costs $\sum_iT/W_i$. The digests of a round's nonces are fixed by one sponge state of 1,600 bits, and $2^{b_i+11}$ distinct queries all fail with probability at most $\exp(-2048)$. That is small enough to sum over every state and the $Q$ prefixes that are asked.

For Forge, the forger guesses the account and takes its $vk$ from the signature game. It gives up if that account is revealed or its seed is queried. It forwards each new $m$ to the signing oracle once, and runs the game once. The finders that rewind are different programs, which hold all the seeds, so their replays sign freely and meet no limit on messages.

The last term of the bound covers a queried seed ($UT2^{-256}$), a repeated $s$ ($T^22^{-257}$) and the two ways to run out of nonces. ∎

### Restoring from the seed

The bound on Frz also says that a wallet that has lost all its files can still spend. It scans the chain and sweeps its notes into a change output.

**Restore.** Let $l$ be an anchor that the next block may cite and that has a type for class $n$, and let the device and the host's build list that branch and type. Take at most $n$ distinct notes of one account that are credited, live and under $rt_l$, with total value $`0<v<2^{51}`$. Consider the request that spends them, with fillers for all payees, $vbal=0$, $w=v$, $`0<\mathrm{fee}\le cap\le v`$, $`l\le l_{\mathrm{max}}<2^{56}`$ and an expiry that has not passed. Suppose that its version passes the tests of formats, room and (Tr). Then the device approves this request, and making it needs only the seed, the account number and the chain. While the account is unrevealed, and unless Dev holds, it is one of the requests that the adversary may name for Frz. So outside Dev and Frz it can be proved, and an honest next block that holds only this release is accepted.

*Proof.* Scan recovers the openings from the account's keys and the chain. The request is in range and balances, so Approve accepts it. If one of its inputs appeared in a log entry whose $m$ is mined, that live note would be an instance of Dev. ∎

"The chain" here includes every name filed since a note's birth, and validators drop those four days after each epoch. So a wallet that has been away for longer needs an archive, and we assume that one exists.

### The limits of safety

Safety needs no PRF. A miner may leave any payment out. Someone who holds a request can also race to file a dummy's name first.

The game trusts the device to compute without faults and to show what it signs. A device sees no chain, so heights and credits are the host's word, and after a chain split the host chooses which of the two chains pays. A note sent to an address made under another $pid$ is lost without any of our events (item 17). The game takes the transparent pool as (Tr) describes it, and has validators that start from genesis. Not paying a debt twice after losing state is [a separate problem](../wallets/paying-once.md).

## 5. Privacy

Suppose that Alice releases a payment, nobody mines it, and she releases it again with a higher fee. A stranger has now seen more than a megabyte from her wallet. We want this to tell them no more than a short summary would: public numbers such as the two fees and anchors, and the fact that both releases come from one plan. We call the summary the *leak*, and prove that a simulator can imitate her bytes from the leak alone.

Two things make the full statement longer. Users give secrets away on purpose, for instance to a hired prover, and the leak must grow accordingly. And a wallet reacts to the chain. If an attacker could copy a name from Alice's dropped release into a mined payment of its own, her wallet would take her note for spent. So privacy leans on soundness, and its proof ends with Theorem C.

Our model is given in full in Section II.1 of [the last step of the privacy proofs](../zero-knowledge/privacy-theorem-last-step.md).

### The wallet

An *intent* is what the user wants done. It fixes $n$, the inputs' openings, the outputs (each an address, a value and a text of fixed length), $vbal$, the expiry, the transparent part, $w$, $cap$ and $`l_{\mathrm{max}}`$. The user names an input by its leaf, and the wallet fills in the opening. Besides Scan, the wallet has two calls. Each is made on a *tip*, the last block of a valid chain.

*Plan* tests that the inputs are distinct, live and credited to the account, and that the intent passes the tests of Approve (item 16). These include Enc's test on each $ek$, which honest keys pass. The call names a device and a build, and both must list the branch. Their lists and the schedule of branches are fixed in advance. From $ck_0$ the host draws $\theta$, the $rcm$, uniform orders for the inputs and outputs, the fillers and any throwaway key. The device then approves.

A filler has a uniform $ow$, and its entry is a *sample* from a distribution $\mathsf{S}$: an encapsulation to a fresh KEM key, which is thrown away, with a uniform DEM part. Uniform bytes throughout would not do, since ML-KEM ciphertexts can be told from them (Section 2.4 of [Günther, Stebila and Veitch](https://eprint.iacr.org/2024/1086)).

*Release* makes a version of a plan and proves it. It tests the anchor $l$, the fee and the next block's branch, and that the build lists the validator's type. It also tests that $m$ is unmined, and that the inputs are credited, live and under $rt_l$. The witness's paths, reads and idle values are canonical.

The string $fr$ may be fresh, repeated or malicious. Since the wallet has no state, accidents need no rules of their own. Cloning, restoring or rolling back a wallet only repeats or omits calls. A dropped payment is a release left off the chain, and a reorganization is another tip.

### The game

An environment $\mathcal{Z}$ chooses every move and sees every answer. It plays payers, payees, relays, block provers, miners, and the transparent pool, whose signers see only releases. It also plays any *corrupt* account, one whose $vr$ is disclosed or whose tests of Approve are not run by its own device. No move corrupts an account, so each is honest or corrupt for the whole run. Unlike the safety game, this one has no Reveal, and Theorem B does not cover the earlier payments of an account whose seed or $vr$ leaks later.

| Move | What it does |
| --- | --- |
| Post | Posts a block |
| Plan, Release, Scan | Run the wallet on a posted tip. Plan answers one bit. Scan answers the credited leaves, each with its $u$, value and text, and whether it is live |
| Show | Discloses an address $(pk,ek)$ with $u>0$ |
| View | Discloses a viewing key $dk$ |
| Pak | Discloses an address's $(ak,nk)$ |
| Tell | Discloses $(pk,v,rcm)$ for a credited note, or for an output of a plan after its Release or Job |
| List | Discloses a name $nf_f(o)$ of a credited note |
| Job | Hires a prover. It has the inputs and tests of Release, and discloses the plan's signed data and its witness, less $k$, the paths and the reads |

Disclosure is *static*. Each $rcm$, $nk$, $bl$, $dk$, account key and plan is *marked* open or closed at its first use, and moves disclose only open values. All the keys of an account are marked at the first move that names it, but no move discloses $ok$, which is closed in every honest account. The marks obey four rules.

- Randomness is open if $\mathcal{Z}$ draws it, if it is drawn for one of $\mathcal{Z}$'s addresses (any string but an honest pair), or if it lies under an open $dk$.
- An open plan needs open $rcm$ and $bl$ on all its inputs, and an open $bl$ needs an open $nk$ and account key. So a wallet that will hire a prover is open from birth.
- An owner word $ow$ is open if its $rcm$ or its plan is.
- Marks go by origin, so a copy keeps its mark. What Dec returns on an entry that no honest plan made for that key is open. The $rcm$ of a change trial is closed if its $\eta$ comes from no plan of that account, and then so is its $ow$.

### The ideal world

In the ideal world, a functionality $\mathcal{F}$ keeps the honest users' books. It stands for each plan or secret by a *symbol*, a label that can only be tested for equality. At each move that passes its tests, other than Post, Plan and Scan, it gives the leak $L$ to the simulator Sim, which writes the bytes that $\mathcal{Z}$ sees. Sim also answers $\mathcal{Z}$'s queries to $G$ and $G'$. The leak has three parts.

- *Numbers.* A Release or Job gives the branch, $n$, $vbal$, the expiry, the transparent part, the fee, $l$ and the roots.
- *Symbols.* A plan has the symbol of (account, branch, build, intent, $fr$), and a release that of (plan, $l$, roots, fee, build, $fr$). For each epoch $f=e,\ldots,e+p$, slot $i$ has the symbol of $(o,f)$ if it spends $o$, and of (plan, $i$, $f$) if it is a dummy. Show, View, Pak, Tell and List give the symbols of what they disclose, with their marks. An address is *shown* once $L$ has given its symbol.
- *Open values.* An address comes with its marks, and with its account if $bl$ is open. Tell gives the note, as does any output with open $rcm$, change included. The text comes too exactly when the payee is $\mathcal{Z}$ or $dk$ is open. An input or a List gives the note and $f$ exactly when $nk$ and $rcm$ are both open. An open plan gives the tip, the move's build, the change address, $w$, $cap$, $`l_{\mathrm{max}}`$ and the values by index.

$\mathcal{F}$ does no cryptography, so Sim gives it a *reading* of each block, once and after the block's parent. Only then does the block count as posted. The reading says whether the block is valid, gives the fees, and sorts the versions into three kinds:

- **(a)** those with the statement of an earlier Release that passed its tests;
- **(b)** those with the $m$ of an open plan already in $L$, within its $cap$ and $`l_{\mathrm{max}}`$, such as a hired prover makes;
- **(c)** foreign ones.

$\mathcal{F}$ heeds a block only if it and its ancestors are read as valid. It *refuses* a version of kind (a) or (b), which ends the run, unless on that chain the plan is unmined and its inputs are unspent. Then, on that chain, it marks the inputs spent and credits the plan's outputs to honest addresses. Any other output is credited as Sim *reports* it: to a shown address, or on an open $ow$ at any value, with a text or the word "copied". $\mathcal{F}$ answers moves from these books and from the heights, anchors, roots and order of leaves in the posted blocks. It draws the orders of inputs and outputs itself.

A few rules keep one note from having two descriptions. For $\mathcal{F}$, a note is a tuple (address, $rcm$, $v$, $a$, $j$) of symbols or strings. Sim registers the string of each address symbol at its first use, and equal strings map to that symbol. It reports a string that it drew for a symbol as that symbol, and an open $ow$ by its plan and $j$. $\mathcal{F}$ fills in the rest, and credits no filler. A $cm$ keeps the tuple of its first credit, $\mathcal{F}$'s own credits included, while the credit itself and its text are recorded block by block.

### The theorem

We keep the assumptions of Theorem A, less the last clause of (Tr), and add (Z1). The reader error $\kappa$ holds for every program, whether or not it programs $G$, because the block proof hashes whole records (S2). Two more advantages appear, both for explicit programs of time $T$.

- $\mathsf{prf}$ is the advantage against $h$, with long output, as a PRF under up to $T$ independent uniform 32-byte prefixes. All salts and all keys of $h$ and $G$ have at least 32 bytes. The signature scheme's 16-byte seeds enter only through $\mathsf{euf}$.
- $\mathsf{spr}$ is the advantage in telling Enc from $\mathsf{S}$, over all honest keys and entries, with a decryption oracle that bars an entry only under its own key. For $N$ entries, it is at most $UJN$ times the advantage for one key and one entry, a notion known as SPR-CCA (S8).

Put $\mathsf{sp}=2^{-t_D}$, and let $|d_1|$ be the least length in bits of any type's first digest. A key signs at most $2^{64}$ messages. $T$ also covers $UJ$ trials for each entry made or posted, $2^{12}$ hash calls for each credited note, and the shadow keys of the proof.

**Theorem B (privacy).** Under these assumptions there is one simulator Sim such that every $\mathcal{Z}$ tells the real world from the ideal one with advantage at most $\Delta+\varepsilon$, where

```math
\Delta=6\,\mathsf{prf}+\mathsf{spr}+UJ\,\mathsf{del}+T\,\mathsf{sp}+\frac{T}{W^{*}}+T^22^{-252},
```

```math
\varepsilon=\varepsilon_0+U\,\mathsf{euf}+2\,\mathsf{prf}+\frac{5T}{W^{*}}+T^2\left(2^{2-|d_1|}+2^{-255}\right).
```

In the real world a stray chain appears with probability at most $\Delta+\varepsilon$. Up to the first halt the two views are within $\Delta$, with no assumption of soundness.

The proof defines halts and stray chains. Roughly, a chain is stray when somebody has misused an honest wallet's words, as with Alice's copied name. $T$ bounds the work of $\mathcal{Z}$ and the honest wallets in the real world and in the games of the proof. Sim is the program given in the last step of the proof, and its work, which is $O(T\log T)$, is not counted. No time could help it, since it sees only $L$, its own draws and the bytes of $\mathcal{Z}$, and $L$ holds closed values as symbols.

Theorem B implies that strangers cannot change the anchor or the fee of a closed plan. They can invalidate it only through a transparent input, another release or Job on a shared note, a fork, or delay. A statement may have more than one valid stub.

### What an observer learns

To compare two users, split $\mathcal{Z}$ into a *user*, who drives the wallets, and a *viewer*, each with its own randomness.

**Corollary.** Suppose that two users give the same joint distribution to their leaks, the answers that they pass on, whatever else they hand over, their posted blocks, their transparent signatures and the oracles. Suppose that this holds under every answer of Sim (readings, reports, strings and bytes) and all that the viewer sends or posts, as long as $\mathcal{F}$ refuses nothing. Then the viewer tells them apart with advantage at most $2(\Delta+\varepsilon)$.

*Proof.* Couple the two ideal worlds move by move, so that the viewer sees the same in both until $\mathcal{F}$ refuses in one of them. It refuses only where the last game of the proof below halts. That proof bounds the probability of an output bit in the first real world by $\Delta+\varepsilon$ plus the probability that the first ideal world gives it with no halt. In that case the second ideal world gives the bit or halts, which has at most $\Delta+\varepsilon$ more than the bit's probability in the second real world. ∎

Take inputs whose $nk$ or $rcm$ is closed, and set the numbers and open values aside. A release of a plan that had no Job then shows only which of its symbols have been seen before: in a List, in other releases of the same plan, or in releases of other plans. In particular, its bytes do not tell a payer that it spends the note they paid. Releases of two plans share a symbol only if they spend one note and show a common epoch, which cannot happen at anchors $E+\gamma+\Lambda$ or more apart. A shared symbol shows that the slot is real and that the plans have one account.

A wallet's refusals, its later choices of inputs and its verdicts on blocks all count as answers passed on. So an attacker can test whether a plan spends a given note, by showing the wallet a fork without that note, or one with the same roots in which the note's entry is spoiled.

Every version shows its fee, the value leaving the pool, its expiry and its transparent part. Beyond these, we know of seven *lines of leak*.

1. **Retries are linked.** A dropped release has shown names that stay current for 4 to 32 days, 18 on average. A retry that shows two epochs' names carries the link into the next epoch. If a new plan spends the same notes while those names are current, the slots that do not match are its dummies.
2. **The shape shows.** Names can be told from commitments. The class $n$ is visible, and is set by the number of inputs or of payees plus one, whichever is larger. A payment has at most 16 inputs, all from one account.
3. **A release can be recognized on chain.** The chain keeps its anchor, its stub, and whatever the block proof opens of it.
4. **A hired prover learns a lot.** It sees the account, the signed data and the signature before release. It keeps $nk$ and $bl$ of the inputs' addresses, which may include the change address. For any note there whose $rcm$ it knows, it can recognize the later spend and read its signature. It can learn $rcm$ from a payer or from a Job that is never mined, or by paying the wallet a copy of an input's entry. (A copy of change under a new plan name succeeds with probability $2^{-56}$ per version.) It can also fund notes for payees whose addresses it has not seen.
5. **Approvals expire,** at their expiry height or after block $`l_{\mathrm{max}}+\Lambda-1`$ at the latest. So a late retry is a new plan.
6. **Addresses are reused.** An account has $J$, and one takes all its change. If $fr$ repeats, equal intents are also seen to be equal.
7. **Entries can be replayed.** Whoever is told a note, or proves the payment that makes it, can fund a new note with a copy of its entry. The payee credits it with the original text, even if that text is closed.

The list describes consequences of $L$ and of Sim's powers, which alone define the leak. Line 7, for example, is nowhere in $L$, and comes from Sim's power to report credits. Section S17 of [a supplement on memos](../quantum-proofs/quantum-ledger-reductions-memos.md) sketches a repair that binds each entry to its payment, and removes most of that line when viewing keys are closed and payers are honest.

### Proof of Theorem B

We go from the real world to a last game in five hops. Every game *halts* at the same five bad events, whose tests take time $T$ and never read a closed key. The real world gives an output bit with at most the probability that the first game gives it or halts. The hops change that probability by at most $\Delta$, and the last game is the ideal world until it halts. So we pay for halts only once, in the last game, where their probability is at most $\varepsilon$.

**The halts.** Before it answers a move, each game scans all valid posted chains under all the keys of the honest accounts named so far. Some of the words that it evaluates are *terms*, which foreign versions should never show. They are $y_f(o)$ for $o$ credited on any of these chains, $B$ and the dummies' $y_f$ of closed plans, and every $cm$ under a closed $ow$, those of trials included.

- *Stray.* On some chain, a version not of kind (a) shows a term or its name as its $nf$, $a$ or $cm'$, other than an open plan's inputs under that plan's $m$. Or such a version deviates from an approval (Dev, over credited $o$ and the names of epochs $e+d$), or its plan lists an input that is not a leaf under the version's $rt_l$. Or a $cm$, a plan or the spend of a credited note repeats on a chain.
- *Meet.* A term or its name equals that of another symbol, or a $cm'$, $y_f$, $B$ or name that the other symbol has shown or is about to show in this answer. (A trial whose inputs are those of no plan counts as a symbol of its own.) Or an open $ow$, of a filler or under a closed $rcm$, equals the open $ow$ of another output of a plan, or of a credit on an entry that no honest plan made for that address.
- *Collision.* Two calls of the last game, on distinct inputs that read no closed key, agree on $\omega$ bytes, or on 254 bits under nm or tx. Calls under the tag pl of hop (5) are left out.
- *Stale.* In a new release of a closed plan, the first digest of a *try* (one nonce tried while grinding) is already in a query, or equals that of an earlier try.
- *Blind.* Dec credits an address in a block posted before the address was shown, on an entry that no honest plan made for it. Or an intent that passes Plan holds the $pk$ of an address not yet shown, which is tested again when an account is named.

**Hop (1): uniform randomness.** The values of $G$ under seeds, $vr$, $hk$, $ck_0$, $ck_1$, $ec$ and the tapes' keys become uniform, and are indexed by symbol. For an open plan, $ck_1$ is indexed by symbol and $x$. An index names a note by its $cm$, since two openings would give the finder of hop (2) a collision.

The devices' tests pass, so we drop them. We drop the host's too, except for the cap on nonces: until a halt, a closed plan's first $s$ serves, and the tests of Release imply a witness as they did for Frz. A release that runs out of nonces fails alike in all games, and counts as released, also for kind (a).

For any $ek$, an entry's DEM part is injective in a fresh $rcm$, and a sample's is uniform. So a plan's DEM parts and $\eta$ are new, and appear in no block posted before the plan is in $L$. Short of a Collision under tx, no version then holds the $m$ of a plan not yet in $L$. After testing the halts, all games stop if a DEM part is not new in this sense, or if two open $\theta$, two open $nk$, two values of $h^{\mathsf{nk}}$ or two $\nu$ agree at distinct indices. These stops, repeats of other random values (paid for here and not tested later) and queries that hit a hidden key cost less than $7T^22^{-256}$.

**Hop (2): entries.** An entry between honest parties is read from a table under its own key, at the cost of $\mathsf{del}$. Beside its own $cm$ it credits nothing under other keys, or else $h$ collides. If its $dk$ is closed, we replace it by a sample, at the cost of $\mathsf{spr}$. Other keys now refuse samples, at the cost of $\mathsf{sp}$.

**Hop (3): proofs.** We simulate the proofs of closed plans from their statements and ports, once per release, as in Lemma 7 of [the ledger theorem's page](ledger-theorem-no-oracle.md), with the halt Stale in place of its stop. After hop (1) the prover's tape is uniform and nothing else reads it. Let the prover draw in advance the challenge $\rho_i$ that ends each round. It programs each new query with uniform $g_i$ and $lk_i$, and with $\rho_i$ if $g_i=0$. Every query holds the first digest of a try, so until Stale each is new or repeats one of the prover's own failed tries, and nothing changes. The opened positions are now known before the salts. The salt of an unopened leaf is read once, as a prefix of $h$, so these leaves can be made uniform, for one $\mathsf{prf}$. The witness then enters only the messages and the opened columns, which (Z1) samples exactly.

**Hop (4): keyed hashes.** Each closed key is now read only as a prefix of $h$, so we replace $h$ under it by a random function. Keys derive from keys, so this takes four layers, at one $\mathsf{prf}$ each:

1. $ok$;
2. $bl$, $nk$, $rcm$, $s$ and $\theta$, which is used once, so that $D$ drops out;
3. closed $ow$, and each $kx$ with a closed half, which is uniform for each $c$;
4. the $k$ of a closed plan, if each real input has a closed $kx$ or $bl$, since then all the $wr_i$ are uniform.

For any other plan, the account is open or the signing key is a throwaway. Sim drew that key, and signs $m$ itself.

**Hop (5): planting.** A witness for a uniform word would only be a preimage, and Theorem C wants a collision. So we give each such word a preimage of our own. Every uniform term, every $ak$ under a closed $bl$, and every open $ow$ of a filler or under a closed $rcm$ becomes $`h^{\mathsf{pl}}(s^{*})`$, cut to $\omega$ bytes for a $cm$, with $`s^{*}`$ fresh and pl a tag that no relation uses. This costs the sixth $\mathsf{prf}$.

**The last game is the ideal world.** Sim draws keys for symbols, draws the open randomness, and proves open plans honestly. Under each shown key, it runs Dec on all entries except samples, those in the key's table, and honest ones beside their own $cm$. It recognizes copied entries, and runs the change trial where $ow_0$ is open. All other trials fail. A credited note's name is filed exactly by the versions of kinds (a) and (b) that spend it, so live means unspent. Theorem II of [the page on this step](../zero-knowledge/privacy-theorem-last-step.md) proves this move by move, and checks the constants of the $T^2$ terms.

**The probability of a halt.** At a blind hit, the attacker's bytes are independent of the random value under $ak$. Redrawing that value until the hit recurs gives a collision, which costs $`5T/W^{*}`$ (S8).

For stale tries we cannot use the PRF directly, because a body shows its first digest's key. So we draw the grinding bits first, and beside each such key we ask a secret *shadow* key the same inputs, testing its answers against its own tries and the queries made before the release, which include the tries of earlier releases. The real key is tested in just this way, and given the past the two keys have one distribution. So at the first hit by either, the shadow hits at least half the time, and the PRF does apply to shadows.

Two planted words have the same $`s^{*}`$ with probability at most $T^22^{-257}$. For the rest we apply Theorem C once to the last game, stopped at its first halt. Win is that this halt is a Stray, a Collision, or a Meet with no repeated $`s^{*}`$. Short is the union of Forge and (Sc), now for the calls of the last game, which accounts for $U\,\mathsf{euf}$ and for the $T/W'$ in $\varepsilon_0$. Outside (Sc), such a Collision or Meet is a collision on $\omega$ bytes between two calls of the run, those under pl included, so it is witnessed with nothing selected.

At a Stray, select all versions of the chain that are not of kind (a). They are untouched, since a programmed triple holds a released statement. Take the first stray, or the first real input $c$ that two selected witnesses share.

- Suppose that the version uses a planted word. A planted $y$ or $B$ equals its port, and a planted $cm$ equals a commitment in its statement or witness. So the witness computes that word under nf, dm, B or cm, which collides on $\omega$ bytes with the call under pl.
- If it shows an open name, step (iv) of Theorem A gives the note's opening. Under a closed $bl$ its $ak$ is planted, which again gives a collision. Otherwise the argument for Thf gives Forge, or the $m$ of a plan. If that plan is closed, its $B$ is planted. If it is open, the next case applies.
- Suppose that it has the $m$ of an open plan. The plan's calls are clear, so by step (ii) the witness has the plan's fields. Clause 3 then bounds the fee and the anchor and fixes the change. By steps (i) and (iv), each real input is the plan's, is a leaf under $rt_l$, and shows its names for the epochs $e+d$. So the version does not deviate.
- A repeated open $cm$ repeats $a$. Step (iii) excludes a repeated plan or spend. For a release, which has no witness here, the wallet's own tests replace the reads, since equal roots mean equal epoch trees. ∎

### The limits of privacy

Theorem B is about idealized wallets that validate the chain and ask no server for paths, reads or the status of a payment. S9 sketches it for wallets that trust miners but still scan the whole chain, and [the page on channel memos](flat-ledger-memos.md) proves a weaker form for light wallets on a changed ledger.

Disclosure is static, parties compute without faults, the viewer sees bytes and not timing or network addresses, and $E$, $\gamma$, $\Lambda$, the depths and room stay fixed. Privacy against an observer who later gets a quantum computer, and whose quantum work feeds into no move, is [proved separately](../quantum-proofs/quantum-ledger-privacy.md).

## 6. The wallet proof

It remains to give an IOP with (CK) and (Z1). Letters are local to this section.

The witness is mostly Keccak states: at $K=256$, about 170,000 *rows* of 1,664 bits. As in Ligero, the prover encodes the rows with a Reed–Solomon code, and the verifier opens a few columns. A sumcheck of three rounds reduces all the constraints to a test on one vector $v$, a combination of the rows with coefficients in a 128-bit field. The prover sends $v$, and the problem is to check it against the columns.

To keep columns short, we pack 128 rows into each polynomial, over a 16-bit field. An opened value then mixes 128 rows, each of which needs its own large coefficient. Our way out is to multiply by polynomials. Read a row as a binary polynomial $w(Y)$, and let $\theta$ be a random generator of the large field over $`\mathbb{F}_2`$. Every coefficient is then a binary polynomial in $\theta$. If the row's coefficient is $\theta^3+1$, say, then $(Y^3+1)w(Y)$ is still binary, is hardly longer than the row, and has the value that we want at $Y=\theta$. A second multiplier picks the row out of its packing. Adding over all rows gives one polynomial $z$, which the verifier can test on the opened columns, and from which it can read $v(\theta)$.

### Packing

Let $`\mathbb{K}=\mathbb{F}_{2^{128}}`$ and $q=|\mathbb{K}|$, with $`\mathbb{F}_2`$-basis $`\zeta_0=1,\ldots,\zeta_{127}`$. Let $`\mathbb{B}=\mathbb{F}_{2^{16}}`$ have a basis $e_u$ with trace dual $`e_u^{*}`$, and let $\mathbb{F}\supset\mathbb{B}$ have degree $s$ and basis $\kappa_p$. For $\theta\in\mathbb{K}$ of degree 128, let $`m_{\theta}`$ be its minimal polynomial, and $`[y]_{\theta}\in\mathbb{F}_2[Y]_{<128}`$ the polynomial with value $y$ at $\theta$.

Put $Y=\sigma(X)$, with $\sigma$ binary and monic of degree $\mu\ge 2$, and put $k=\mu k_0$. We read a vector of length $k_0$ as a polynomial in $Y$, with entry $I$ on a fixed binary basis element of degree $I$. Every $`f\in\mathbb{B}[X]_{<k}`$ can be written in exactly one way as

```math
f=\sum_{u,\,p<\mu}e_uX^p\varphi_{up}(Y),
```

with binary *components* $`\varphi_{up}`$. So $f$ packs $16\mu$ rows. We call $p$ a component's *phase*.

To unpack, let $\mathrm{rd}$ take the coefficient of $X^{\mu-1}$ over $\mathbb{B}[Y]$, and then take traces. This map is $`\mathbb{F}_2[Y]`$-linear. That coefficient of $X^{p+p'}$ forms an antitriangular matrix with ones on the antidiagonal. So there are binary polynomials $\beta_p$ of degree below $\mu$, with $`\beta_{\mu-1}=1`$, such that

```math
\mathrm{rd}(e_u^{*}\beta_pf)=\varphi_{up}.
```

Any nonzero $`\mathbb{F}_2`$-linear form may replace the trace, with the $`e_u^{*}`$ dual under that form, and any binary basis with one element of each degree may replace the $X^p$.

### Constraints

A witness has a row $w_a$ for each *cell* $a\in D_1\times D_2\times D'$, and a type may fix some rows to 0 and leave them uncommitted. We add a node for a mask, $`D_3=D'\cup\{\nu\}`$, and call $D_1\times D_2\times D_3$ the *grid*. Here $D_i\subset\mathbb{K}$ has $m_i\ge 3$ elements, and we put $d_i=5(m_i-1)$.

The *row functions* $S(w,c)$ are fixed polynomials of joint degree at most 4 in a row $w$ and a public row $c$. The type fixes a public row $c_a$ for each cell. No row function reads the set $H$ of entries $`I<t'`$, which we keep for masks. Equation $\iota$ is

```math
\sum_a\langle\Gamma_a^{\iota},S(w_a,c_a)\rangle=y_{\iota},
```

where the statement fixes $\Gamma^{\iota}$, and $`y_{\iota}`$ is affine in the bits of the ports. Up to 128 equations on bits share one $\iota$, under $`\mathbb{F}_2`$-independent weights. That no two of them share both their weight and their monomial $`\lambda_{\iota}`$ (below) is a mechanical check of each type's tables. Degree 4 lets twelve rounds of Keccak fit in four rows, by running two rounds forward from one row and one round back from the next (S1).

### Masks

A *wide row* $\sum_b\zeta_bN_b$ has entries in $\mathbb{K}$, and is committed as its 128 rows $N_b$. One wide row $N$ will hide $v$. Wide rows $Q^0$ and $Q^{i,e}$, for $i\le 3$ and $1\le e\le 5$, will hide the sumcheck. They use only their first $\Delta\le k_0$ entries, which we partition into three *ranges* $`\{(i,d):d<m_i-1\}`$.

Write $L$ for Lagrange polynomials on the $D_i$, choose nodes $o_i\in D_i$, and put $`\Lambda_i=\prod_{i'\ne i}L_{o_{i'}}(Z_{i'})`$. The masked witness and the sumcheck's mask come from

```math
w(Z)=\sum_aw_a\prod_iL_{a_i}(Z_i)+L_{\nu}(Z_3)N,\qquad w^0(Z)=Q^0+\sum_{i,e}Z_i^eQ^{i,e},
```

```math
\Psi(Z;v)=\sum_i\Lambda_i\sum_dZ_i^{5d}v_{(i,d)}.
```

### The protocol

There are six rounds, of which step 2 has three. All the verifier's draws are independent, and $r_i,\theta,\xi$ lie in $\mathbb{K}$.

1. *Commit.* The table holds the values of polynomials $`f_1,\ldots,f_M,U_0,\ldots,U_{s-1}`$, of degree below $k$, at $\ell$ points of $\mathbb{B}$. Each row is its own component of some $f_i$ with $`i<M`$, and the other components are *free*. The verifier draws $\alpha$ uniform in $\mathbb{F}^M$, and weights $`\lambda_{\iota}`$ that are distinct nonconstant monomials of degree at most 8 in uniform elements of $\mathbb{K}$. Let $\Gamma(Z)$ and $c(Z)$ interpolate $`\sum_{\iota}\lambda_{\iota}\Gamma_a^{\iota}`$ and $c_a$ on the cells, and 0 at $\nu$. Whatever the rows, $\Phi=\langle\Gamma,S(w,c)\rangle+\Psi(Z;w^0)$ has degree at most $d_i$ in $Z_i$.
2. *Sumcheck.* For $i=1,2,3$, the prover sends $`P_i(Z)=\sum\Phi(r_{<i},Z,\cdot)`$, summed over the later axes of the grid, and the verifier draws $r_i$ uniform outside $D_i$. With $P_1$ the prover also sends $g=\sum_p\kappa_pU_p+\sum_i\alpha_if_i$, which will show that the table is close to the code.
3. *Evaluate.* The prover sends $v=w(r)$ and $v_0=w^0(r)$, which has $\Delta$ entries, the rest being read as 0. The verifier draws $\theta$ uniform of degree 128, and $\xi$ uniform. Let $`\gamma_{iup}`$ be the coefficient in $w(r)+\xi w^0(r)$ of the row in component $(u,p)$ of $f_i$, or 0 if that component is free.
4. *Open.* With $`R_i=\sum_{u,p}e_u^{*}\beta_p[\gamma_{iup}]_{\theta}`$, the prover sends $`z=\sum_{i<M}R_if_i+m_{\theta}(Y)f_M`$. The points are partitioned into $t$ equal *strata*, with disjoint images under $\sigma$, and the verifier opens the column at a uniform point of each.

The verifier makes these checks.

- (0) $`g\in\mathbb{F}[X]_{<k}`$, $\deg P_i\le d_i$, $`z\in\mathbb{B}[X]_{<k+128\mu}`$, $v\in\mathbb{K}^{k_0}$ and $v_0\in\mathbb{K}^{\Delta}$.
- (1) $`\sum_{D_1}P_1=\sum_{\iota}\lambda_{\iota}y_{\iota}`$.
- (2) $`\sum_{D_i}P_i=P_{i-1}(r_{i-1})`$ for $i=2,3$.
- (3) $P_3(r_3)=\langle\Gamma(r),S(v,c(r))\rangle+\Psi(r;v_0)$.
- (4) $\mathrm{rd}(z)(\theta)=(v+\xi v_0)(\theta)$.
- (5) Each opened column *fits* $g$ and $z$: the equations that define them hold at its point.

In the compiled proof, $\alpha$ is raw output of $G$. The $r_i$ and $\theta$ are drawn by rejection from an answer that is read as far as needed, so they are exactly uniform.

The honest prover keeps the wide rows in $f_i$ of their own, in phases above 0. One of these, $f'$, holds only $N_0$, in component $(0,\mu-1)$. We require $t\le\mu t'$, $t'\le k_0$ and $t\le k_0-128$. The prover draws the following uniformly, and sets all other bits outside the witness to 0:

- the entries $H$ of every component of the $f_i$ that hold cells;
- $N$, each $Q^{i,e}$ on range $i$, and $Q^0$ on all three ranges, subject to $`\sum_{\mathrm{grid}}\Psi=0`$;
- phase 0 of the $f_i$ that hold wide rows, and all the free components of $f'$;
- $f_M$ and the $U_p$.

### The coding step

The test on $g$ works within the radius of unique decoding, and needs one result from the literature. A word *fits* the code on a set of points if it agrees there with a codeword.

**The cited step** (Theorem 4.1 of [Ben-Sasson et al.](https://eprint.iacr.org/2020/654)). Take the Reed–Solomon code of degree below $k$ on $\ell$ points of any field, and $\delta\le(1-k/\ell)/2$. If $u+yu'$ is $\delta$-close to the code for more than $\ell$ values $y$, then some pair of codewords differs from $(u,u')$ on at most $\delta\ell$ points.

The first claim of Lemma 2 is *mutual correlated agreement*, here for uniform multipliers. [Arnon, Chiesa, Fenzi and Yogev](https://eprint.iacr.org/2024/1586) introduce the notion, and in their Section 4.2 derive it within unique decoding from results such as the cited step.

**Lemma 2 (bad multipliers).** Let $2A\ge\ell+k$, and fix words $u_0,u_1,\ldots$ over $\mathbb{F}$. Call $\alpha$ *bad* if $u_0+\sum_i\alpha_iu_i$ fits the code on a set of at least $A$ points on which some $u_i$ does not. The bad $\alpha$ have density at most $\ell/(|\mathbb{F}|-1)$, and at most one tuple of codewords agrees with the words on $A$ columns.

*Proof.* Start with a line $u+yu'$, and suppose that more than $\ell$ values $y$ are bad. The cited step, at $\delta=1-A/\ell$, gives codewords $(v,v')$. For a bad $y$, the fitted codeword and $v+yv'$ share $2A-\ell\ge k$ points, so they are equal. The set on which it fits holds a point with $(u,u')\ne(v,v')$, and that point determines $y$. So at most $\ell$ values are bad after all.

We pass from lines to spaces as in Lemma 7.1 of [Bordage, Chiesa, Guan and Manzur](https://eprint.iacr.org/2025/2051). Write $\alpha=\alpha'+yd$, with $\alpha'$, $y$ and $d$ uniform. For a bad $\alpha$, some $u_i$ with $i\ge 1$ does not fit on its set, since otherwise $u_0$ would fit too. So the $d$ for which $\sum_id_iu_i$ fits there form a proper subspace. So with probability at least $1-1/|\mathbb{F}|$, a bad $\alpha$ makes $y$ bad on a line, an event of probability at most $\ell/|\mathbb{F}|$. Finally, two tuples that each agree on $A$ columns share $k$ columns, and are equal. ∎

### Knowledge and zero knowledge

**Theorem L (the wallet proof).** Let $2A\ge\ell+k$, $A\ge k+128\mu$ and $`d_i<q`$. The protocol is perfectly complete, and has (Z1) for all challenges. It has (CK), with a decoder that interpolates $k$ fitting columns, and errors

```math
\varepsilon_1=\frac{\ell}{|\mathbb{F}|-1}+\frac{8}{q},\qquad\varepsilon_{1+i}=\frac{d_i}{q-m_i}\quad(i=1,2,3),
```

```math
\varepsilon_5=\frac{k_0-1}{q-2^{64}}+\frac{1}{q},\qquad\varepsilon_6=\left(\frac{A-1}{\ell}\right)^t.
```

*Proof of (CK).* Let $\varphi$ be the tuple of codewords over $\mathbb{B}$ that agrees with the table's $f_i$ on $A$ columns, if there is one. A star marks a true value, computed from $\varphi$. Unless $\varphi$ holds a witness, $`\sum_{\mathrm{grid}}\Phi^{*}-\sum_{\iota}\lambda_{\iota}y_{\iota}`$ is a nonconstant polynomial in the variables of the $`\lambda_{\iota}`$, since a dishonest mask can change only its constant term.

The bad challenges are the $\alpha$ of Lemma 2 and, if $\varphi$ exists and holds no witness, the following:

- the roots of that polynomial;
- the $r_i$ at which $P_i$ and $`P_i^{*}`$ agree, if they are different polynomials;
- the $(\theta,\xi)$ with $`(v-v^{*}+\xi(v_0-v_0^{*}))(\theta)=0`$, if $(v,v_0)$ is false.

These have the stated densities, since $q-2^{64}$ elements have degree 128, and none depends on the decoder's set of columns.

Now let no challenge be bad, and let the accepted last challenges within some set of columns have density above $\varepsilon_6$. Then checks (0) to (4) hold, and by the AM–GM inequality over the strata, at least $A$ columns of the set fit. As $\alpha$ is not bad, the table agrees with codewords on these columns. Those codewords are over $\mathbb{B}$, because the points and values are. So they are $\varphi$, and the decoder finds it.

Both $z$ and its true value have degree below $A$ and agree on these columns, so they are equal. Apply rd and evaluate at $\theta$. Check (4) then makes $v$ and $v_0$ true, (3) makes $P_3$ true, (2) makes $P_2$ and $P_1$ true, and (1) makes $\varphi$ a witness. ∎

*Proof of completeness and (Z1).* An honest view passes the checks by construction. We show that it is uniform among the views that do, so the simulator need only draw one of them. Each step maps fresh randomness affinely onto what the checks leave free, and keeps the values of the earlier steps.

*(i)* The entries of $N$ outside $H$ give $v$ outside $H$.

*(ii)* The $Q$ give the $P_i$ and $v_0$. Write $\Psi=\sum_i\Lambda_i\pi_i(Z_i)$ with $`\pi_i=\sum_dZ^{5d}\chi_{id}`$. The $`\chi_{id}`$ are free polynomials of degree at most 5, and entry $(i,d)$ of $v_0$ is $`\chi_{id}(r_i)`$. If each $\pi_i$ sums to 0 on $D_i$, then $P_i$ gains a nonzero multiple of $\pi_i$, plus terms in the earlier ones. This reaches all $P_i$ that (1) and (2) allow. Two more moves leave $\Phi$ unchanged. Adding $`y_iL_{o_i}`$ to $\pi_i$, with $\sum_iy_i=0$, moves the values $\pi_i(r_i)$ over the hyperplane that (3) leaves. Adding $y_dZ^5$ to $`\chi_{id}`$ and $y_d$ to $`\chi_{i,d+1}`$ fills the rest of $v_0$.

*(iii)* The entries $H$ span $`\mathbb{B}[X]_{<\mu t'}`$, so they give the $t$ openings of each $f_i$ that holds cells.

*(iv)* The entries of $N$ in $H$ give the rest of $v$.

*(v)* Phase 0 gives the openings of each wide $f_i\ne f'$, since the opened points have distinct images under $\sigma$.

*(vi)* Modulo $`m_{\theta}`$, rd is a $\mathbb{K}$-linear form, whose value on $z$ is fixed by (4). The free components of $f'$, times its multiplier $R$, span the kernel of this form. So they give $`z\bmod m_{\theta}`$.

*(vii)* In phase 0, their quotients by $`m_{\theta}`$ give the openings of $f'$, since $t\le k_0-128$.

*(viii)* $f_M$ gives the quotient of $z$ by $`m_{\theta}`$, and the $U_p$ give $g$. Check (5) then determines their openings. ∎

Other coding steps are possible, and S1 sketches two. The cube-root bound (Lemma 4 of [the coding step at three radii](../short-proofs/self-verifying-proof-coding.md)) goes beyond unique decoding, but changes the upload by less than 5%. A seven-round variant on [the polynomial-multiplier test](../short-proofs/reed-solomon-polynomial-multipliers.md) about halves it. Sections S14 and S21 of [a supplement to the quantum reductions](../quantum-proofs/quantum-ledger-reductions-set.md) analyze and implement another variant on that test, with uploads of 334–430 kB.

## 7. Numbers

### Parameters and the bound

For $n=2$ we take $\ell=2^{16}$, $\mu=8$, $k_0=1664$, $A=39{,}424$, $t=128$, $s=7$ and axes of $m_1=64$, $m_2=32$ and $m_3\le 128$ points, in the letters of Section 6 (S1 has the rest). Each round leaves a digest of 52 bytes, and $\omega=57$.

| Round | 1 | 2 | 3 | 4 | 5 | 6 |
| --- | --- | --- | --- | --- | --- | --- |
| Error, $-\log_2\varepsilon_i$ | 96.0 | 119.7 | 120.7 | 118.7 | 117.3 | 93.9 |
| Grinding bits $b_i$ | 19 | 18 | 18 | 18 | 18 | 20 |

The block proof's rounds have error $2^{-116}$ after grinding. S2 [computes](../../code/systems/flat-ledger-theorems-details/sizing/block_levels.out) parameters that meet this for every block that room admits. With ideal oracles, [we compute](../../code/systems/flat-ledger-theorems-details/sizing/payment_proof.py) that $\varepsilon_0$ reaches 1/2 at $T=2^{112.1}$ and $2^{-20}$ at $T=2^{93.5}$, so about 112 bits. This counts up to $2^{10}$ types, and other classes keep the bound if their types match these errors. We use the designers' claim for $h$ at $2^{208}$ steps for digests, $2^{228}$ for wide words and $2^{127}$ for names.

$T$ includes running the reader on every block proof of the chain. For the fullest chain that room permits, we allow $2^{73}$ steps (S2). Our figures count every step as a query ($Q=T$). On that count, the allowance keeps the bound from falling below about $2^{-41}$, however small the attacker.

### The prototype

Our prototype makes [wallet proofs](../../code/systems/flat-ledger-theorems/) as in Sections 2 and 6 and [block proofs](../../code/shared/keccak-block-proof/) as in S2, at full size for $n=2$, with the SHAKE variant of SLH-DSA-128f. Both provers have the caps on nonces of those sections, and on true witnesses they stop only when a round reaches its cap. The theorems reach this code only through tests that it follows the specification. Around the proofs, it departs from the model in four ways.

- *Oracles.* $G$ is keyed BLAKE3 and $G'$ is BLAKE2b (Section 2).
- *Measured payments.* They are made up, with synthetic trees and random bytes for memos.
- *The chain.* A toy chain runs both proofs at $K=64$, with one branch, $E=16$, $\gamma=2$ and $\Lambda=4$. Its device is a function that applies Approve's tests, so items 16 and 17 on screens fall to the implementer.
- *The transparent pool.* Its signatures are ideal, and the block proof hashes them with each record, though they lie outside the version. A statement has 32 bytes for $id$, and a coin's name is a tag byte and 31 bytes of a value of $G$. So names recur only by a collision on 248 bits, which (Tr) excludes and our bounds do not count.

The table gives [uploads](../../code/systems/flat-ledger-theorems/payment-proof/test-sizes.out), [the wallet's times](../../code/quantum-proofs/chained-blake2b-oracles/bench.out), and the block proof's [sizes](../../code/shared/keccak-block-proof/means.out) and [times](../../code/shared/keccak-block-proof/times.out). Times are medians of warm runs on one core of a Xeon Platinum 8488C, from a ready witness, and the wallet's include the mean time of grinding. The last row takes the least of nine runs.

| | $K=128$ (10 years) | $K=256$ | $K=512$ (40 years) |
| --- | --- | --- | --- |
| Upload (the proof's body) | 644 kB | 710 kB | 841 kB |
| Making the wallet proof | 0.44 s | 0.52 s | 0.66 s |
| The same with AVX2 alone, without the GFNI instructions for binary fields | 1.08 s | 1.27 s | 1.62 s |
| A relay's Check | 3.0 ms | 3.1 ms | 3.1 ms |
| Block proof for 910 payments | 307 kB | 311 kB | 316 kB |
| Making it, per payment | 44 ms | 50 ms | 63 ms |
| Deriving the records and verifying it, per payment | 0.28 ms | 0.29 ms | 0.32 ms |

A first, cold wallet proof takes 0.4–0.7 s, or up to 1.6 s with AVX2 alone. The blocks repeat 32 payments, and every slot is proved and verified in full. At $K=256$ the whole block proof takes 46 s. A miner who remakes it every 15 s as payments arrive does about three times that work per block (S4).

An emulated device [signs](../../code/shared/slh-signer/run.out) in 1,890 million cycles, computing the signature twice, or in 327 million with the SHA-2 variant. That variant (S7) has the same sizes, and its wallet proof takes 25–40 ms longer.

### Bytes on chain

At $K=256$ and 910 payments per block, a payment without its memo takes [908 bytes](../../code/systems/flat-design/costs.out), against [our estimate](../../code/shared/tachyon-sizes/tachyon_sizes.out) of 0.77 kB for Tachyon with the same two new notes. The version takes 254 bytes on average, the stub 312, and its share of the block proof the rest. That proof shrinks slowly with the block, so at 75 per block a payment takes 3.9 kB.

If blocks and payments arrive at random, with a mean of 910 per block, a payment takes about 1.0 kB (S4).

Stronger coding bounds shorten the block proof at about the same proving time, as the last two columns below show. S2 argues their soundness in outline, and for the last column it adapts [a proof written for another format](../recursion/masked-wallet-aggregation.md). The 112 bits are for the first column.

| At $K=256$ | Unique decoding | Cube-root bound | Polynomial-multiplier test |
| --- | --- | --- | --- |
| Block proof for 16 payments | 189 kB | 128 kB | 91 kB |
| For 75 | 253 kB | 189 kB | 135 kB |
| For 910 | 311 kB | 213 kB | 152 kB |
| On-chain bytes per payment at 910, without memo | 908 | 800 | 733 |

The memo adds 1,168 bytes for each output but the change, with ML-KEM-768, 24 bytes of text and $t_D=128$. That makes 2.1 kB per payment, or 1.8 kB with ML-KEM-512 and 2.6 kB with ML-KEM-1024. [A variant for stateful wallets](flat-ledger-memos.md), which rely on their files, sends a KEM ciphertext only at first contact. A repeat payment then takes [966 bytes](../../code/systems/flat-ledger-memos/prices.out). But that variant leaks more, and weakens Restore and the bound on Lost.

A third input or a second payee moves a payment to class 4, which takes 4.6–6 kB with its memos (ML-KEM-768 to ML-KEM-1024) and uploads up to 1.1 MB. For classes 8 and 16, [we compute](../../code/systems/flat-ledger-theorems-details/sizing/payment_proof.out) uploads of up to 1.7 and 2.7 MB on the grid of S1.

At 12 payments per second, [we compute](../../code/systems/flat-design/costs.out) that a pruned validator holds 2.2 GB of names, or 4.4 GB in class 4. Without pruning, class 2 would reach 245 GB in year 10 (S3).

## 8. What it loses, and what is hard to avoid

### Against Tachyon

- **Merging.** In Tachyon, [anyone can merge proofs](../../goals.md#r26), and a proof can be moved to a newer anchor or rerandomized. Our strangers can only join and shorten lists. A block prover needs every body, and a release can be recognized on chain.
- **The sync service.** Tachyon lets [a service prove a note's history](../../goals.md#r23), after which a spend's cost does not depend on the note's age. Here every payment proves all of history, in a shape that grows with the chain. Relays carry more for that history than pruning saves validators. What epochs do buy is names that expire, and small validators that read only blocks.
- **Light wallets.** At 12 payments per second, [we compute](../../code/systems/flat-ledger-theorems-details/sizing/wallet_reads.out) that every wallet reads 2.2 GB per day, or 1.8–2.7 GB over the three sets of ML-KEM. Restoring in year 10 reads ten years of this, 7–10 TB, or 4.2–7.3 TB if the wallet trusts miners (S9). Beside the bytes, Scan runs $J$ decapsulations per account on each of a million entries per day, and the wallet builds each epoch tree for its reads, at about 40 million hash calls. A restore in year 10 [does this](../../code/systems/flat-ledger-theorems/many_users.py) for 3.8 billion entries and 128 trees. Unless it trusts miners, it also checks the proofs, for about 12 days of one core at the rate of Section 7. A hundred payments per second is out of reach. [Another page](../wallets/file-keeping-wallet.md) prices lighter wallets that rely on their files.
- **Freedom in building a payment.** One proof follows one signature. So we lose [signing and proving in either order](../../goals.md#r6), and splitting a proof among provers. We also lose shielded coinbase, and checks of signatures and balance outside the circuit. Nor do we have [threshold custody](../../goals.md#r12) or jointly funded payments, which we infer that Tachyon allows. A device that proves instead of signing gives back either order (S5), and [padded signatures](flat-design.md) and threshold signers (S6) are sketched routes to shared custody.
- **Some privacy.** Names stay current for weeks, spends and outputs look different, and addresses are reused (lines 1, 2 and 6). Memos are no longer optional.
- **Small proofs.** Our upload is about 90 to 120 times larger than Tachyon's, which is about 7 kB whether or not the payment is to be merged (Section 1). For 910 payments its block proof takes [17.7 kB](../../code/shared/tachyon-sizes/tachyon_sizes.out) and ours 311 kB. Beside it, each payment leaves 32 bytes there, and a stub of 312 here.

### What is hard to avoid

Some of these costs have lower bounds in models close to ours.

*A query for each payment.* Suppose that a payment is one message with one proof, which is simulated by programming fresh points of the oracle. Suppose also that its public data can be sampled with no witness, unnoticed by the payee and by those who audit the supply without the wallets' keys, and that the block prover holds no key. Then a forger with no witness for one payment is accepted, except with small probability, unless honest parties query one of that payment's points (Theorem 8 of [the page on audits of supply](../commitments/named-spends-nizk.md)).

*A stub to name the point.* For proofs simulated in this way, and statements that are hard on average and visible before the message, [the stub has a lower bound](../recursion/stub-batching-barriers.md) (Theorem 2 there). Let the verifier derive its points from one statement and stub in eight queries. Then 128-bit hiding, from attackers limited only in their queries, needs a stub of about 124 bits, against our 2,496. Whether this carries over to shielded payments is open.

*Wide digests.* Call a round *critical* if a prover who saw its challenge in advance could cheat. At work $2^{\lambda}$ and $b$ grinding bits, a black-box reduction to the birthday level of an ideal digest needs $2(2\lambda-b)-11$ bits in such a round (Proposition 1 of [the ledger theorem's page](ledger-theorem-no-oracle.md)). If our rounds are critical, our digests have only about 15 to 19 bits to spare. Assuming more of the hash, such as a bound on collisions at every running time (Lemma 5 there) or on multicollisions, allows shorter digests.

*A read for each epoch.* This one is a sketch. If names hide a note's age and expire within time $\tau$, then in a model of lookups a spend should need $\text{age}/\tau-1$ reads (compare Theorem 2 of [the page on non-spend over pruned epochs](../sets/pruned-epoch-nonspend.md)). A short state should also force old witnesses to be updated, as [Christ and Bonneau](https://eprint.iacr.org/2022/1478) show for stateless blockchains, and [Bonneau, Chen, Christ and Karantaidou](https://eprint.iacr.org/2025/234) for accumulators.

### A later step to recursion

This is a sketch, for classical attackers. Notes, names and epoch trees do not depend on the proof system, and the signed $m$ covers no proof. So at some height a flat ledger could switch to recursive proofs of clauses 1 to 4 and Tie, and keep its notes. It would drop ports and stubs, and could add merging or a sync service. A service whose proofs identify the note by $(kx,c)$ learns all of its names, which gives up the oblivious synchronization of [Bowe and Miers](https://eprint.iacr.org/2025/2031). The step cannot be combined with a device that proves, or with [the logged design](logged-design.md), which adds merging through a public log.

The rules at genesis must fix the step's height and proof system, and make five choices. The prototype's rules do not prepare for the step.

- $G$ derives users' keys, so it is fixed for life, and like $G'$ it must be a hash that the new circuits do not compute. For [the recursive design's](recursive-design.md) circuits, which compute BLAKE3, we would take BLAKE2b, domain-separated from $G'$.
- $pid$ binds only the tags assigned at genesis. Later rules may assign each spare tag once, but never the tag pl of hop (5) in Section 5, and they read no word that the relation leaves free.
- Rules and types are named by branch and height together. A step that keeps the branch keeps approvals and firmware valid, but one approval can then pay on both sides of a chain that splits at the step.
- Validators keep the balance $pool$, and from the step on they test $pool\ge 0$, so even false proofs cannot take out more than went in.
- The word $id$ is injective, as Section 3 asks.

Theorem C finds witnesses, and the rest of Theorem A's proof hardly cares where they came from. So we would rewind for versions below the step, and assume for the others an explicit extractor of strictly bounded time that reads one run, but not the devices' secrets, and asks for no signatures. The $y$, $B$ and $\sigma$ in its witnesses are known after that run, so they serve as ports did. All of the new system's soundness is in that assumption, and the extractor's time is added to that of the finders and the forger. From the step's first block, then, supply rests on assumed extraction, for old notes as well as new. The bound on freezing gains a term for the new system's completeness.

After the step, payments with different anchors could share one root, that of a tree over the chain's $rt_l$, which the block names. Each must still show its $l$ and obey $`l\le t<l+\Lambda`$, or it could be mined after the last height that the device showed. Unless proofs can be moved to a later root, a payment proved under one cannot share a block with a spend of a newer note. The bound on freezing then counts only further releases under the block's own root, which must cover the honest spend's anchor.

Theorem B ends at the step, since its proof extracts from flat proofs, or earlier, at a wallet's first proof, Job or cached history in the new system. [The quantum reductions](../quantum-proofs/quantum-ledger-reductions.md) need ports, so they end at the step too.

The step is one-way. A single accepted version with no witness can add a note of any value, repeat a commitment, depart from an approval, hide a change output from Scan or freeze a note by filing its name, and flat proofs on the same trees cannot undo that. Theft is different. Its part of the proof reads no root, no set $F_f$ and no witness but the thief's own. So stepping back to flat proofs that meet Theorem A's assumptions, at a height fixed before the run, restores the bound on theft for versions mined before the step or from the return on, but none of Theorem A's other bounds, and not Theorem B.

## 9. Related work, assumptions and Lean

### Related work

Notes, nullifiers and anchors come from Ben-Sasson et al.'s [Zerocash](https://eprint.iacr.org/2014/349) and its descendants Sapling and Orchard. Zerocash proves a whole payment system secure, as [Fuchsbauer, Orrù and Seurin](https://eprint.iacr.org/2018/1039) do for Mimblewimble and [Cremers, Loss and Wagner](https://eprint.iacr.org/2023/321) for Monero. Our pruning follows the evolving nullifiers of [Bowe and Miers](https://eprint.iacr.org/2025/2031). Serial numbers that change with the period go back to [Camenisch et al.](https://eprint.iacr.org/2006/454) and appear in [Bünz, Agrawal, Zamani and Boneh](https://eprint.iacr.org/2019/191)'s Zether. In [O'Grady, Meier and Policharla](https://eprint.iacr.org/2026/1987)'s Bonsai, validators store no nullifiers at all.

Keeping first messages, so that the verifier can query the oracle itself, is how [Chalkias, Garillot, Kondi and Nikolaenko](https://eprint.iacr.org/2021/350) half-aggregate Schnorr signatures, and how [Chen](https://eprint.iacr.org/2025/1905)'s Symphony keeps Fiat–Shamir out of its circuits. [Beullens and Seiler](https://eprint.iacr.org/2022/1341) and [Belling, Soleimanian and Bégassat](https://eprint.iacr.org/2022/1072) use related ideas.

[Fiore and Nitulescu](https://eprint.iacr.org/2016/112) show how delicate extraction is beside a signing oracle. The problem recurs in signature aggregation ([Aardal et al.](https://eprint.iacr.org/2024/311); [Drake, Khovratovich, Kudinov and Wagner](https://eprint.iacr.org/2025/055)). [Kosba et al.](https://eprint.iacr.org/2015/1093) extract without rewinding by encrypting the witness, as we do for the signature alone.

The wallet proof takes its encoded rows from [Ames, Hazay, Ishai and Venkitasubramaniam](https://eprint.iacr.org/2022/1608)'s Ligero, and packs bits into binary fields as [Diamond and Posen](https://eprint.iacr.org/2023/1784) do. Before them, [Gvili, Scheffler and Varia](https://eprint.iacr.org/2021/121)'s BooLigero and [Cascudo and Giunta](https://eprint.iacr.org/2021/694) packed several bits into each of Ligero's symbols. Its masks are related to those of [Feneuil and Rivain](https://eprint.iacr.org/2025/1085)'s SmallWood and [Xie et al.](https://eprint.iacr.org/2019/317)'s Libra.

### Where the assumptions come from

For $h$, the work factors come from [its designers' claim](https://eprint.iacr.org/2023/342), which covers single-stage games. [Daemen et al.](https://eprint.iacr.org/2024/1618) treat it as a PRF under a secret prefix, and S8 gives the bound that we assume for $\mathsf{prf}$.

[Hülsing and Kudinov](https://eprint.iacr.org/2022/346) and [Barbosa et al.](https://eprint.iacr.org/2024/910) prove SPHINCS+ unforgeable. We take SPR-CCA from [Xagawa](https://eprint.iacr.org/2021/1323), [Maram and Xagawa](https://eprint.iacr.org/2022/1696) prove it of Kyber, and we count decryption failures as [Hofheinz, Hövelmanns and Kiltz](https://eprint.iacr.org/2017/604) do. These results are for one key. We assume the same notions of SLH-DSA, and of ML-KEM with our samples $\mathsf{S}$. Theorem S8.1 composes the KEM with the cipher, assuming also Xagawa's strong smoothness, and many keys cost a factor of their number.

The bounds keep $\mathsf{euf}$ and $\mathsf{spr}$ as terms. For ML-KEM-768, FIPS 203 gives $\mathsf{cor}=2^{-164.8}$, a heuristic estimate ([Barbosa et al.](https://eprint.iacr.org/2025/1562)), so that $\mathsf{del}=2^{-52.8}$ at $T=2^{112}$. The rates for ML-KEM-512 and ML-KEM-1024 [give](../../code/systems/flat-ledger-theorems/many_users.py) $2^{-26.8}$ and $2^{-62.8}$. So with ML-KEM-512, $UJ\,\mathsf{del}$ passes 1/2 at this $T$ once there are $2^{26}$ addresses.

With many users, two more terms reach 1/2 well before $\varepsilon_0$ does. The first is $U\,\mathsf{euf}$. SLH-DSA-128f has 16-byte seeds, so $\mathsf{euf}$ cannot be put much below $T2^{-128}$, the chance of a key search. Then the term reaches 1/2 by about $T=2^{127}/U$, which is $2^{97}$ for $2^{30}$ accounts. The factor $U$ is the proof's guess of the victim, and [another page](../signing/hash-signer-many-keys.md) studies it for a signer of our own.

The other term is $\mathsf{spr}$ in Theorem B. For the prototype's cipher, S8 bounds a forged tag only by $2^{-100.7}$ per try. At most $T/(UJ)$ entries are posted, so over $UJN$ hybrids this part of our bound on $\mathsf{spr}$ is $NT2^{-100.7}$. It reaches 1/2 at $T=2^{69.7}$ for $N=2^{30}$ entries, about three years at 12 payments per second. The factor $N$ comes from replacing one entry at a time, though a posted entry tries its tag only against the key in its own KEM part. By contrast, $T\,\mathsf{sp}$ is $2^{-16}$ at $T=2^{112}$ and $t_D=128$.

### Lean and code

[The Lean development](../../lean/systems/flat-ledger-theorems/) proves Lemma 1 for the shielded state (`pruned_reads`, `prune_agree`), Lemma 2 and the step that it cites (`bad_multipliers`, `line_gap_step`), Theorem L for the packed equations and apart from the simulator's time (`payment_proof_ck`, `payment_proof_zk`), and the supplement's Lemma R with the constraints read as equations on words (`rows_sound`, `rows_complete`). It proves Theorem A's first bound at the sizes of Section 7 (`ledger_bound_real`), on top of [the extraction theorem](../../lean/systems/ledger-theorem-no-oracle/) behind Theorem C (`ledger_bound_form`). In the second bound it follows Lost and Thf as far as Miss and Forge, and Frz as far as the host's witness and the validator's rules (`ledger_bound_second_form`).

These bounds take as hypotheses the reader error $\kappa$, the finders' bounds, a bound on clashes, (Tr), exactly uniform challenges, and the compiler's encodings and tables. At these sizes they are met by a run in which honest provers make a deposit and a spend that are accepted (`kit_paying`). Its hash, constraints, signatures and encryption are toys, and it speaks for the first bound alone. Time is only a number in Lean, so a finder's bound expresses hardness only if the reader and parsers can be computed in the time counted. Key derivation, $\mathsf{euf}$, $\mathsf{del}$, Stop, the block proof, headers, transparent state, Restore as a single claim and Section 5 are proved or assumed on paper. Section 2 of [the ledger's assumptions](flat-ledger-premises.md) puts the Lean statement in words.

Beside the prototype, [the code](../../code/systems/flat-ledger-theorems/) has a symbolic model of Section 5, which treats hashes as free terms and finds no mismatch between the two worlds in 8,500 random malicious scripts. It tests the last step of the proof, from the last game to the ideal world, in a model close to Section 5 that leaves out the hops, collisions and stale tries.
