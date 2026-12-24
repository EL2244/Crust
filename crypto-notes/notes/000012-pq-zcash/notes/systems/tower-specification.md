# The tower design: a hash-based shielded ledger under four fixed levels of proof

[Tachyon](../../01-tachyon.md), the protocol proposed for Zcash, uses elliptic curves to balance a payment, to authorize it and to merge its proof with others. What does such a ledger look like if consensus checks only hashes and hash-based proofs? This page specifies one, rule by rule.

It keeps several of Tachyon's features. A note's nullifier changes in every *epoch*, a run of 4,096 blocks, and validators remember only two epochs of them. The fee can change after signing, up to a cap, and the signature covers an opaque memo. In place of recursion to any depth, the proofs form a *tower*, a fixed stack of four levels. The main price is that nobody can merge proofs on their way to the miner, although two variants in §20 allow it.

A payment with two inputs, a payee and change takes 348 bytes on chain, without a memo. Its wallet also uploads 145 kB of proofs. The miner replaces these by one proof for the block, which takes 101 kB for 910 payments.

Lean proves that the ledger is safe up to hash collisions, excluded preimages, forged signatures and stolen keys, given a witness for every accepted proof and that no transparent identifier recurs (§19). The step from proofs to witnesses takes a heuristic at each level, and these assume nearly as much as they give: for supply integrity against a classical attacker, counted in hash calls at success probability 1/2 and under three assumptions, they lie within 1.7 bits of the conclusion (§20). Privacy is proved only in a symbolic model.

## The idea

A transaction's shielded part, its *bundle*, is a list of *actions*, each of which spends or creates a note. We cut the list into *groups* of four, and publish one hash that commits to each group, its *descriptor*. Proofs that open the descriptors do the work of value commitments and rerandomized keys.

Take balance. Hashes cannot be added, so each descriptor hides a running total, and each group's proof opens the previous descriptor as well as its own. Ignoring the fee, suppose that the first of two groups spends 5 more than it creates, and the second creates 5 more than it spends. The payer picks a random start, say 30, and hides 35 in the first descriptor and 30 in the second. The first group treats the last as its predecessor and proves $30+5=35$, and the second proves $35-5=30$. The total has come back to its start, so the bundle balances.

Spend authority goes through the same hash. A *device* holds the seed and, once the user approves, signs a digest of all the descriptors. The signature is never published. Instead the *host*, the untrusted computer that drives the device, proves that the account hidden in each descriptor has signed. So a group has two statements: $V$, about notes and their values, and $S$, about the signature. Only $V$ mentions the state of the chain or the exact fee, so within limits that the user signs, it can be proved again without a new signature.

Since validators forget old nullifiers, the spender must vouch for them. Suppose that a note is born in epoch 5 and spent in a bundle of epoch 8. The bundle shows its nullifiers for epochs 8 and 9, which validators test. Epochs 5, 6 and 7 have each left behind a sorted Merkle tree, an *epoch tree*, and a *history proof* shows that the note's nullifier for that epoch falls between two neighbors in it.

This gives four levels, each of which verifies the one below.

| Level | Made by | Shows | Its challenges come from |
|-|-|-|-|
| Block proof | the miner | that valid batches cover the block's groups | BLAKE2b |
| Batch | the miner | that the wallet proofs of many groups pass | BLAKE3 |
| Wallet proofs | the host | $V$ and $S$, for one group | SHAKE128 |
| History proof | the host | absence from the epoch trees | BLAKE3 |

With the depth fixed, we can analyze one level at a time, and [the end-to-end analysis](tower-design-end-to-end.md) adds up the losses. [A simplified form of this ledger](hash-signature-ledger.md) has the ledger's proofs on paper, and credits its ingredients to Zerocash, Sapling, Orchard, Zexe and Tachyon, among others. [The recursive design](recursive-design-specification.md) keeps the same notes, statement $V$ and wire format, under proofs that anyone can merge. [Chapter 11](../../11-designs.md) sets all the designs side by side. [A Rust library](../../code/systems/tower-specification/) implements the rules below. It [agrees with the Lean model](../../code/systems/tower-specification/compare.out) on test chains, and runs [ten years of chain](../../code/systems/tower-specification/chain_10_years.out), with real proofs at all four levels except in the blocks that only fill the epoch trees. The theorems of §19 are about the model, and not about this code.

## 0. Notation

A *word* is 32 bytes, compared as a little-endian integer. We write $\langle a,b,c,d\rangle$ for the word with these 64-bit limbs, lowest first, where missing limbs are 0. Bits that are read as a number also come lowest first. Inside the statements, numbers have 64 bits, sums are modulo $2^{64}$ and comparisons are unsigned. Validators and devices compute in the integers, with $\mathsf{vbal}$ (§5) signed.

Each use of the hash has a tag $t$, numbered in §18:

```math
H_t(x_1,\dots,x_k)=\text{BLAKE3-256}(\langle \mathsf{prefix},0,t,\mathsf{network}\rangle \Vert \mathsf{chainid} \Vert x_1 \Vert \dots \Vert x_k).
```

The prefix is the eight bytes `pq-hash\0`, and $\mathsf{chainid}$ identifies the ledger. It is given in §16, with the values of the parameters. We assume that nobody finds a collision, within or across tags, or a preimage of the word of all zeros or all ones. We also assume that $H$ is a PRF when any one input word is secret, as an ideal hash would be.

The Merkle root $`\mathsf{root}_t^d(l)`$ of a list $l$ is 0 if the list is empty, and otherwise its first member if $d=0$. In all other cases it is $H_t$ of two roots of depth $d-1$, that of the first $2^{d-1}$ members and that of the rest. We write $`\mathsf{tree}_t(l)`$ for the root at the least $d$ with $\lvert l\rvert\le 2^d$. A path lists pairs (bit, sibling) from the leaf up. To follow it, $`\mathsf{climb}_t(x,\mathsf{path})`$ steps from $x$ to $H_t(x,\text{sibling})$ on bit 0, and to $H_t(\text{sibling},x)$ on bit 1.

A check carries its label in the Lean model, which is a name such as [dNet] or a number such as (71). The recursive design shares these labels. Four parts of the design are replaceable *slots* (§15). One of them is the *transparent pool*, Zcash's public coins.

## 1. Keys

An address holds a blinded hash of one *account key* $\mathsf{avk}$, so it needs no signing key of its own. The account's seed $\mathsf{sk}$ (§7) stays on the device. It gives $\mathsf{avk}$ (§15) and the *view root* $`\mathsf{vr}=H_{\mathsf{key}}(\mathsf{sk},\langle 4\rangle,0)`$, both of which the host holds. A shared account derives $\mathsf{vr}$ as in §7 instead. Address $j$ has

```math
\beta=H_{\mathsf{key}}(\mathsf{vr},\langle 1\rangle,\langle j\rangle),\qquad \mathsf{nk}=H_{\mathsf{key}}(\mathsf{vr},\langle 2\rangle,\langle j\rangle),
```

```math
\mathsf{ak}=H_{\mathsf{ak}}(\mathsf{avk},\beta),\qquad \mathsf{pk}=H_{\mathsf{pk}}(\mathsf{ak},H_{\mathsf{nk}}(\mathsf{nk})).
```

Notes are paid to $\mathsf{pk}$, which depends on the nullifier key $\mathsf{nk}$ only through its hash. The prover of a spend needs $\mathsf{pak}=(\mathsf{ak},\mathsf{nk})$, and the proofs do not check how $\beta$ and $\mathsf{nk}$ were derived. A last key, $`\mathsf{hk}=H_{\mathsf{key}}(\mathsf{vr},\langle 3\rangle,0)`$, goes into the wallet's randomness (§14).

## 2. Notes

A note $(\mathsf{pk},v,\psi,\mathsf{rcm})$ has an owner, a value, a nonce and a blinding word. We commit to it in two steps, so that an output's prover needs only $\kappa$, and not the owner:

```math
\kappa=H_{\mathsf{own}}(\mathsf{rcm},\mathsf{pk}),\qquad \mathsf{cm}=H_{\mathsf{cm}}(\kappa,\psi,\langle v\rangle).
```

Two notes with the same $\kappa$ and $\psi$ would share their nullifiers, and only one could be spent. So that wallets need not watch for this, [consensus makes the nonce unique](../../goals.md#r42) (§5, §12). An output's $\psi$ is its pad (§4), and the change from the fee takes the last group's descriptor (§6). The transparent pool can also create a note in the clear. Such a *mint* $(\mathsf{id},\kappa,v)$ has a single-use identifier, and $`\psi=H_{\mathsf{mint}}(\mathsf{id})`$.

## 3. Nullifiers

Each note has a key $\mathsf{mk}$, which gives its nullifier in every epoch $e$:

```math
\mathsf{mk}=H_{\mathsf{mk}}(\mathsf{nk},\mathsf{ak},\mathsf{rcm},\psi),\qquad \mathsf{nf}_e=H_{\mathsf{nf}}(\mathsf{mk},0,\langle e\rangle).
```

The zero word fills a BLAKE3 block, so that each further epoch costs only one compression (§13).

## 4. Tachygrams

Each action publishes an ordered *pair* of words $`(\mathsf{tg}_0,\mathsf{tg}_1)`$, its *tachygrams*. A bundle has one epoch $e$, and we say that $`\mathsf{tg}_0`$ is *dated* $e$ and $`\mathsf{tg}_1`$ is dated $e+1$. The dates let validators store only one word of each pair (§13).

A spend shows $`(\mathsf{nf}_e,\mathsf{nf}_{e+1})`$. An output shows $(\mathsf{cm},\psi)$, and the secret $\kappa$ hides the relation between these two words. The second of them, the *pad*, is $`\psi=H_{\mathsf{pad}}(\rho,s)`$, where $s$ is fresh and $\rho$ descends from one of the payer's inputs (§5).

## 5. Actions and bundle

A bundle's $n$ actions fill $c=\lceil n/C\rceil$ groups of $C=4$ *positions*, in their order on the wire. An action is fixed by a word $\alpha$, which is $`H_{\mathsf{spend}}(\theta,\mathsf{cm})`$ or $`H_{\mathsf{output}}(\theta,\mathsf{cm})`$ for a fresh $\theta$. Group $j$, for $`0\le j<c`$, publishes the descriptor $A_j$:

```math
\begin{aligned}A_j&=H_{\mathsf{cell}}(\mathsf{rk},\mathsf{rest}),\\ \mathsf{rk}&=H_{\mathsf{rk}}(\gamma,\mathsf{ak}_1,\dots,\mathsf{ak}_C),\\ \mathsf{rest}&=H_{\mathsf{link}}(B,\rho,\langle\sigma,\mathsf{owed},e_{\max}\rangle),\\ B&=H_{\mathsf{acts}}(\alpha_1,\dots,\alpha_C,\alpha_{\mathsf{fee}}).\end{aligned}
```

Despite its name, $\mathsf{rk}$ is a commitment. It covers the keys of all $C$ positions, used or not, under a blinding word $\gamma$. In $B$ an unused position has $\alpha_i=0$, and every group but the last has $`\alpha_{\mathsf{fee}}=0`$ (§6). The number $`e_{\max}`$ is a hidden bound on the bundle's epoch.

The *opening* of $A_j$ is $`(\mathsf{rk},B,\rho,\sigma,\mathsf{owed},e_{\max})`$. Each group's proof opens its predecessor's descriptor $`A_{j-1}`$. For group 0 this means $`A_{c-1}`$, which is its own if $c=1$. Two things travel around this ring.

**Balance.** The total $\sigma$ starts from a uniform mask, and adds each group's inputs less its outputs. Group 0 also subtracts $\mathsf{vbal}$, the public value that the bundle sends to the transparent pool, which is negative for a deposit. The last group also subtracts the value $w$ of the fee note (§6). Around the ring,

```math
\text{inputs}-\text{outputs}-w=\mathsf{vbal}.
```

This holds in the integers as well as modulo $2^{64}$, because there are at most $`n_{\max}`$ actions, no amount exceeds $\mathsf{MAX}$ in size, and §16 requires $`(n_{\max}+2)\cdot \mathsf{MAX}<2^{64}`$.

**Uniqueness.** Pads come from $`\rho=H_{\mathsf{rho}}(\tau,g)`$, where $\tau$ is fresh and the *ground* $g$ is something that only one bundle can use. It is either the $\mathsf{cm}$ of a note that the bundle spends, or $`u=H_{\mathsf{lane}}(\mathsf{id})`$ for the single-use identifier $\mathsf{id}$ of a transparent input. A bundle with no transparent input has $\mathsf{id}=u=0$.

A group with outputs need not hold the ground, so the bit $\mathsf{owed}$ carries that debt forward. A group keeps its predecessor's $\rho$ or, if nothing is owed, may start a new one. The bit is then 1 until some group's proof exhibits the ground. Group 0 must start a new $\rho$, so the last group owes nothing, and every bundle has a ground.

**The bundle.** The *effecting data*, which are signed, are $n$, $\mathsf{vbal}$, the *branch* (the number of the consensus rules in force), an expiry height, $\mathsf{id}$, the *transparent digest* (§15), the descriptors and a memo of opaque words. The *proving data* are $e$, the pairs, $\mathsf{fee}$ and $`\mathsf{cm}_{\mathsf{chg}}`$ (§6). One choice of proving data is a *version* of the payment, and the two kinds of data together are its *body*.

## 6. Fee

The user signs a cap $\mathsf{feemax}$, and the host picks the fee later. The fee comes out of a *fee note* of value $w\ge \mathsf{feemax}$, and what is left becomes a new note. Since $w$ may exceed the cap, a wallet can fold its ordinary change into this note (§14). With $`\kappa_{\mathsf{chg}}`$ for the note's $\kappa$,

```math
\alpha_{\mathsf{fee}}=H_{\mathsf{fee}}(\kappa_{\mathsf{chg}},\langle w,\mathsf{feemax}\rangle),\qquad \mathsf{cm}_{\mathsf{chg}}=H_{\mathsf{cm}}(\kappa_{\mathsf{chg}},A_{c-1},\langle w-\mathsf{fee}\rangle).
```

The bundle's *outflow* from the shielded pool is $\mathsf{vbal}+\mathsf{fee}$.

## 7. Authorization and device

Hash-based signatures are long and cannot be rerandomized, so one hidden signature covers a whole *range* of groups, $`\mathsf{lo}\le j<\mathsf{hi}`$. A bundle normally has one range, but several payers can take one each. All the $`\mathsf{ak}_i`$ of a group open to one $\mathsf{avk}$, which signs

```math
\mathsf{msg}=H_{\mathsf{msg}}(\mathsf{txid},\langle \mathsf{lo},\mathsf{hi}\rangle),
```

where $\mathsf{txid}$ hashes the effecting data (§8).

### Requests

The device is a function of its seed, the table of branches (§16) and the request. It has no state, clock or randomness, and it makes no proof.

A request holds the effecting data, $\mathsf{lo}$ and the $\mathsf{hi}-\mathsf{lo}$ groups of the range. For each group it gives the actions (kind, note and $\theta$), the words $\beta_1,\dots,\beta_C$, a random word $\zeta$, and $\rho$, $\sigma$, $\mathsf{owed}$ and $`e_{\max}`$. A group may also have a fee note $(\mathsf{pk},\mathsf{rcm},w,\mathsf{feemax})$, which gives its $`\alpha_{\mathsf{fee}}`$. Finally, the request may hold a one-time key $\mathsf{avk}'$ of the host's, which replaces $\mathsf{avk}$.

Let $\mathsf{net}$ be the range's inputs less its outputs and $w$, where the fee note that counts is that of group $\mathsf{hi}-1$, and $w=0$ if it has none. The device refuses a branch that it does not know, and it refuses unless all of the following hold.

- [dCell] It can recompute each $A_j$ of the range, with $`\mathsf{ak}_i=H_{\mathsf{ak}}(\mathsf{avk},\beta_i)`$ and $`\gamma=H_{\mathsf{range}}(\zeta,\langle \mathsf{lo},\mathsf{hi}\rangle)`$. Since $\gamma$ names the range, a group lies in only one signed range.
- [dSome] The range is not empty, and each group has $C$ words $\beta_i$.
- [dLen] There are fewer than $2^{16}$ descriptors, and fewer than $2^{16}$ words of memo.
- [dTmp] With $\mathsf{avk}'$, every action is an output.
- [dNet] $\mathsf{net}\le 0$ if there is no fee note, and $\mathsf{net}\le \mathsf{vbal}$ if there is one. If $\mathsf{id}\ne 0$, a range with no fee note must meet both bounds. Only the last group has a fee note (§10), so no signed range pays into another, and a deposit has only one payer.
- [dVirt] The payment protocol (§14) accepts the memo and any virtual actions (§15), of which there are none if that slot is empty.
- (71) That protocol gives a *line* for each output and for the fee note. A line holds the address's fingerprint and a text, and says whether this is a first contact and whether the note is *kept* as the account's own. The protocol must make sure that fingerprints bind $\mathsf{pk}$ and that kept notes can be recovered.
- (5) The request lists no output of another payer.

The device shows $\mathsf{txid}$, $\mathsf{lo}$, $\mathsf{hi}$, $c$, the effecting fields, the inputs and outputs, $\mathsf{net}$, $\mathsf{feemax}$ and the lines. It shows the change from the fee note as it would be at fee 0, with $`\psi=A_{\mathsf{hi}-1}`$, and the last epoch in which the bundle can be mined, which is the least $`e_{\max}`$ plus 1. It also counts what is *unshown*: $n$ less the request's actions (at least 0), plus 1 if there is no fee note. On the user's approval it signs $\mathsf{msg}$. Under $\mathsf{avk}'$ the host signs instead.

### Accounts

Every account is a quorum, in which $t$ of the members' keys must sign (§15), under the signature scheme numbered $\mathsf{alg}=1$. Let $\mathsf{seed}'$ be a cSHAKE256 child of the device's seed, other than the child that keys the transparent pool, and let $`\mathsf{sub}(k,\dots)=H_{\mathsf{acct}}(\mathsf{seed}',\langle k\rangle,\dots)`$. Let $\mathsf{lz}$ be a digest of the account's transparent keys. A member's $\mathsf{sk}$ gives its signing key, which is generated from $`H_{\mathsf{key}}(\mathsf{sk},\langle 5\rangle,\langle \mathsf{alg}\rangle)`$. It also gives the *upgrade word* $`\mathsf{uw}=H_{\mathsf{kw}}(\mathsf{sk})`$, a field reserved for a later change of signature scheme.

- A *single* account has a number $`i<256`$ (67), the label $\langle i\rangle$ and $\mathsf{sk}=\mathsf{sub}(0,\mathsf{label})$, from which the transparent pool derives $\mathsf{lz}$, by a function of its own choice. It has $t=1$, and its one member takes *seat* 0 in the list of keys.
- A *shared* account has a label, a threshold $t$, and for each member a pair $(\mathsf{key},\mathsf{uw})$ and a *share*. A member has $\mathsf{sk}=\mathsf{sub}(1,\mathsf{label})$ and the share $\mathsf{sub}(2,\mathsf{label},\mathsf{lz},\langle t\rangle,\text{leaves})$, with the key leaves of §15. The view root is $`\mathsf{vr}=H_{\mathsf{vr}}(\mathsf{label},\mathsf{lz},\text{shares})`$.

Exporting a key, a share or $\mathsf{vr}$ needs the user's approval.

A device *enrolls* an account before using it. For a shared account it checks that $`0<t\le r`$, and that there are from $\max(t,2)$ to $2^d$ members with one share each (65), for the $r$ and $d$ of §15. The keys must rise and the upgrade words be distinct (66). The device's share must have the same seat as its pair (68), and $\mathsf{lz}$ must be 0 or be opened by the transparent pool's rules (74). The device shows all of $\mathsf{avk}$, which the members compare away from the host.

The device cannot remember the enrollment, so it hands the host a tag by which it will recognize the account:

```math
\mathsf{tag}=H_{\mathsf{acct}}(\mathsf{sub}(3),\langle 3\rangle,\langle\text{1 if single}\rangle,\mathsf{avk},\mathsf{label},\langle\text{members}\rangle,\langle\text{seat}\rangle,\mathsf{key},\mathsf{lz}).
```

Later requests carry this tag (69), which never expires, and its fields. In place of $\mathsf{avk}$ they give $t$, the root of the key tree and, for a shared account, $\mathsf{vr}$. Screens name the accounts in use. A shared account signs only if nothing is unshown (75). With $\mathsf{id}\ne 0$ or $\mathsf{avk}'$, only the single account of the transparent key has its notes shown as kept (70).

A shared account's label must not be reused, but nothing enforces this. Its pairs and shares can be rebuilt from all the members' seeds, with the label, $\mathsf{lz}$ and $t$. With fewer seeds they must come from a copy. §19 says what can go wrong on both counts.

Lemma 7 of [the signer's analysis](../signing/stateless-hash-signer.md) bounds forgery for keys that are derived from one seed. Section 5 of [the end-to-end analysis](tower-design-end-to-end.md) extends it to this derivation, with the transparent pool's child of the seed and $\mathsf{uw}$. For $\mathsf{lz}$ it asks that the transparent pool use $\mathsf{sk}$ only as the first word of hashes under the tag key or its own tags (§18), and never use the word that generates the signing key.

## 8. Transaction identifiers

Effecting and proving data are hashed as trees, so that a light wallet can check one group, or one chunk of memo, by a path. Let $M$ be the memo's length in words. Its *chunks* are $`H_{\mathsf{chunk}}`$ of each eight words, where the last may have fewer.

```math
\begin{aligned}\mathsf{txid}=H_{\mathsf{txid}}(&\langle n,\mathsf{vbal},\mathsf{branch},\mathsf{expiry}\rangle,\langle c,M\rangle,\mathsf{id},\text{transparent digest},\\ &\mathsf{tree}_{\mathsf{memo}}(\text{chunks}),\mathsf{tree}_{\mathsf{cells}}(A_0,\dots,A_{c-1})).\end{aligned}
```

A second identifier names the version. With $P_j$ for $`H_{\mathsf{pairs}}`$ of the tachygrams in the used positions of group $j$,

```math
\mathsf{wtxid}=H_{\mathsf{wtxid}}(\langle e,\mathsf{fee}\rangle,\mathsf{cm}_{\mathsf{chg}},\text{stamp digest},\mathsf{txid},\mathsf{tree}_{\mathsf{proving}}(P_0,\dots,P_{c-1})).
```

For a byte string $y$, let $\mathsf{words}(y)$ be its length as a word, followed by $y$ in zero-padded words. The digest of a stamp (§11, §17) is $`H_{\mathsf{stamp}}(\langle\text{count}\rangle,\mathsf{words}(y))`$, where $y$ is its flag byte, anchors and evidence, without the evidence's length. A body that is mined, or stripped of its stamp, takes 0 in place of this digest. A version in the mempool with a nonempty transparent witness $y'$ takes $`H_{\mathsf{witness}}(\text{stamp digest},\mathsf{words}(y'))`$.

For a block, let $W$ list the $\mathsf{wtxid}$ of each body, and let $R$ list the stamp digests and then the $\mathsf{cm}$ of each mint. The header holds the new anchor (§9), a digest of the transparent pool's bytes, and

```math
H_{\mathsf{head}}(\langle\lvert W\rvert,\lvert R\rvert,\text{the block's leaf count}\rangle,\mathsf{tree}_{\mathsf{block}}(W\Vert R)).
```

## 9. Anchor and trees

An *anchor* is a digest of the ledger after some block. It holds three roots, so that hash paths can show that a note exists (under $\mathsf{rt}$), that a nullifier is absent from a past epoch (under $\mathsf{hist}$, §13), and that a recent anchor lies on the same chain (under $\mathsf{span}$).

Blocks count from 0, and block $h$ lies in epoch $\lfloor h/E\rfloor$, where $E=2^{\mathsf{lgE}}$. Anchors change epoch $\mathsf{lag}$ blocks late, 512 by default, which gives an epoch time to settle before they commit to its tree. The chain of $\ell$ blocks has

```math
\mathsf{anchor}_\ell=H_{\mathsf{anchor}}(\langle x\rangle,\mathsf{rt},\mathsf{hist},\mathsf{span}),\qquad x=\mathsf{ep}(\ell)=\lfloor\max(\ell-1-\mathsf{lag},0)/E\rfloor.
```

A block's *leaves* are, bundle by bundle, the $`\mathsf{tg}_0`$ of every action and then $`\mathsf{cm}_{\mathsf{chg}}`$, followed at the end by the $\mathsf{cm}$ of each mint. The block's root is $`\mathsf{root}_{\mathsf{node}}^{\mathsf{dI}}`$ of its leaves, which is 0 for an empty block, and $\mathsf{rt}$ is $`\mathsf{root}_{\mathsf{node}}^{\mathsf{dH}}`$ of all the blocks' roots. So a path to a note has $\mathsf{dI}+\mathsf{dH}$ steps, and it spells out the note's block. Its bits from $\mathsf{dI}+\mathsf{lgE}$ up are the note's *birth epoch* $b$.

The root $\mathsf{span}$ is $`H_{\mathsf{span}}`$ of two roots, each a $`\mathsf{root}_{\mathsf{span}}^{\mathsf{lgE}+1}`$. The first covers all the anchors of epoch $x-1$, and the second the earlier anchors of epoch $x$. At genesis, $`\mathsf{anchor}_0`$ has $\mathsf{rt}=\mathsf{hist}=\mathsf{span}=0$.

## 10. Statements

The two statements of a group are separate, so the prover of $V$ sees $\mathsf{pak}$ but not $\mathsf{avk}$. Since $V$ does not read $\mathsf{txid}$, it can be proved before the user approves. Since $S$ reads no anchor, its proof stays good when $V$ is proved again.

### The value statement

The public inputs of $V_j$ are the anchor, $e$, $u$, $`A_{j-1}`$ and $A_j$, with three bits: $\mathsf{first}$ for $j=0$, $\mathsf{last}$ for $j=c-1$ and $\mathsf{hasU}$ for $\mathsf{id}\ne 0$. The first group also has $\mathsf{vbal}$, and the last has $\mathsf{fee}$ and $`\mathsf{cm}_{\mathsf{chg}}`$; elsewhere these are 0. Each position has a bit $\mathsf{on}$ and its pair, all 0 if it is unused.

The witness has a fixed shape. It holds:

- the anchor's contents $e'$, $\mathsf{rt}$, $\mathsf{hist}$ and $\mathsf{span}$, and an opening $\mathsf{prev}$ of the predecessor;
- $\gamma$, $\rho$, $\tau$, $g$ and $`e_{\max}`$, with a bit $\mathsf{new}$ (this group starts a $\rho$) and a bit $\mathsf{byU}$ (the ground is $u$);
- the fee note's $`\kappa_{\mathsf{chg}}`$, $w$ and $\mathsf{feemax}$, and the history evidence of §13;
- for each position, the bits $\mathsf{spend}$, $\mathsf{byCm}$ (this note is the ground) and $\mathsf{virt}$ (§15), then $v$, $\mathsf{ak}$, $\theta$, a path and three words. These are $(\mathsf{nk},\psi,\mathsf{rcm})$ for a spend, and an output uses the first two for $(s,\kappa)$.

From these, each position's $\mathsf{cm}$, $\alpha$, pad and nullifiers follow §1 to §5, at epoch $e'$. Its $\mathsf{mk}$ and $b$ are computed from the three words and the path, whatever its kind. Let $\mathsf{clear}$ mean that $\mathsf{byU}$ is set, or that some position has $\mathsf{on}$, $\mathsf{spend}$ and $\mathsf{byCm}$ all set. Then

```math
\mathsf{owed}=(\mathsf{new}\lor \mathsf{prev}.\mathsf{owed})\land\lnot \mathsf{clear}.
```

The total $\sigma$ is $\mathsf{prev}.\sigma-\mathsf{vbal}$, plus the values of the used positions that spend, less those of the other used positions, and less $w$ in the last group. The checks are these.

- *Openings.* [anc] The anchor is $`H_{\mathsf{anchor}}(\langle e'\rangle,\mathsf{rt},\mathsf{hist},\mathsf{span})`$, and [xe] $e=e'$. [link] $\mathsf{prev}$ opens $`A_{j-1}`$, and [cell] $A_j$ is the descriptor of this witness, computed with $`\alpha_{\mathsf{fee}}=0`$ unless $\mathsf{last}$ is set.
- *Passing on $\rho$.* [new1] The first group sets $\mathsf{new}$. If $\mathsf{new}$ is set, [newOk] $\mathsf{prev}.\mathsf{owed}=0$, and otherwise [keep] $\rho=\mathsf{prev}.\rho$.
- *The ground.* [rho] If $\mathsf{clear}$, then $`\rho=H_{\mathsf{rho}}(\tau,g)`$. If $\mathsf{byU}$, then [clrU] $g=u$ and [hasU] $\mathsf{hasU}$ is set. [clr] A position with $\mathsf{on}$, $\mathsf{spend}$ and $\mathsf{byCm}$ has $g=\mathsf{cm}$.
- *Epoch and fee.* [x1] $`e'\le e_{\max}`$, [fee] $\mathsf{fee}\le \mathsf{feemax}$, [capw] $\mathsf{feemax}\le w$ and [wmax] $w\le \mathsf{MAX}$. [cmF] In the last group, $`\mathsf{cm}_{\mathsf{chg}}`$ is as in §6.
- *Each position.* [rng] $v\le \mathsf{MAX}$. If it is used, [g0] $`\mathsf{tg}_0`$ and [g1] $`\mathsf{tg}_1`$ are as in §4, and if it also spends, [path] $`\mathsf{climb}_{\mathsf{node}}(\mathsf{cm},\mathsf{path})=\mathsf{rt}`$. If $\mathsf{virt}$ is set, [kind] it does not spend and [vzero] $v=0$.
- *History.* The check of §13 passes on $\mathsf{hist}$, $e'$ and each position's $(\mathsf{on}\land \mathsf{spend},\mathsf{mk},b)$.

### The signature statement

The public inputs of $S_j$ are $A_j$, $j$, $\mathsf{txid}$ and $`A_{j-1}`$. The witness holds $\mathsf{avk}$, $\gamma$, $\mathsf{rest}$, the $\beta_i$, $\mathsf{lo}$, $\mathsf{hi}$ and the evidence of authority (§15). The checks are that [sOpen] $A_j$ opens to this account,

```math
A_j=H_{\mathsf{cell}}(H_{\mathsf{rk}}(\gamma,H_{\mathsf{ak}}(\mathsf{avk},\beta_1),\dots,H_{\mathsf{ak}}(\mathsf{avk},\beta_C)),\mathsf{rest}),
```

that [sLo] $\mathsf{lo}\le j$ and [sHi] $`j<\mathsf{hi}`$, and that [sSig] $\mathsf{msg}$ is signed as the policy of $\mathsf{avk}$ demands.

### Lifts and items

To *lift* a proof is to move it to a newer anchor. We count $V$ as true at an anchor $a$ if it is true at $a'$, where [liftAn] $`a=H_{\mathsf{anchor}}(\langle e''\rangle,\mathsf{rt}'',\mathsf{hist}'',\mathsf{span}'')`$ and [liftIn] $`\mathsf{climb}_{\mathsf{span}}(a',\mathsf{path})=\mathsf{span}''`$ for a path of $\mathsf{lgE}+2$ steps. Lifts can be chained.

A proof sees its public inputs hashed into one word, an *item*. Let $\mathsf{bits}$ be $`(\mathsf{first},\mathsf{last},\mathsf{hasU},\mathsf{on}_1,\dots,\mathsf{on}_C)`$ read as a number, and let $X(k)$ be the words

```math
\langle \mathsf{bits},k,\mathsf{vbal},\mathsf{fee}\rangle,\ A_{j-1},\ A_j,\ u,\ \mathsf{cm}_{\mathsf{chg}},\ \langle e\rangle,
```

followed by all $2C$ tachygrams. A group has the two items $`H_{\mathsf{item}}(H_V(X(0)),\mathsf{anchor})`$ and $`H_S(A_j,\mathsf{txid},\langle j\rangle,A_{j-1})`$. If one proof covers both statements, its item is $`H_{\mathsf{item}}(H_{VS}(\mathsf{txid},X(j)),\mathsf{anchor})`$.

## 11. Stamps and aggregation

A *stamp* is evidence for the items of a list of bodies, taken group by group with $V$ before $S$. The kind of evidence depends on the proof system, or *back end* (§20). A stamp stands beside its bodies on the wire (§17), so the rules that tie stamps to bodies hold by encoding.

As far as the back end allows, anyone may lift, merge, cut or strip, and none of these changes a body. A lift moves a whole stamp to one later anchor, of the same epoch or the next. A merge takes the union of stamps, whose lifts may wait for the block. A cut keeps a sublist, and stripping leaves a body without its stamp.

## 12. Consensus rules

Validators test tachygrams against a *window* of two epochs. Let $F_f$ be the set of stored words dated $f$, and let $\exp(e)$ be the last height at which a bundle of epoch $e$ can be mined. By default this is the end of epoch $e+1$ (§13).

Bytes that do not parse (§17), or do not match the header's digests, are simply not this block, and do not make the header invalid. Block $h$ must name only anchors that the validator holds, each by its chain length. Its evidence must fit one size limit, and its other shielded bytes a second. It must also be sorted (1), which hides the order of merges: $\mathsf{txid}$ rises within each stamp, and the first $\mathsf{txid}$ rises from stamp to stamp. Then each of these steps runs over the whole block.

1. [mint] Every mint has $v\le \mathsf{MAX}$. [room] $`h+1<2^{\mathsf{dH}}`$, and the block has at most $\mathsf{room}$ leaves. [one] Each stamp names one anchor.
2. Each bundle has [count] $`1\le n\le n_{\max}`$, with $n$ pairs and $c$ descriptors, and [nodup] its tachygrams and $`\mathsf{cm}_{\mathsf{chg}}`$ are distinct. It has [vbal] $\lvert \mathsf{vbal}\rvert\le \mathsf{MAX}$ and [branch] the current branch. It is still live: [expiry] $\mathsf{expiry}=0$ or $h\le \mathsf{expiry}$, and [age] $h\le\exp(e)$. Its anchor $\ell$ has [idx] $e\le \mathsf{ep}(\ell)$ and [known] is held.
3. Action by action, [p0] $`\mathsf{tg}_0\notin F_e`$ and [p1] $`\mathsf{tg}_1\notin F_{e+1}`$, and then the action is stored as §13 says. Neither $`\mathsf{cm}_{\mathsf{chg}}`$ nor a mint is stored.
4. The back end's $\mathsf{Check}(\text{items},\text{evidence})$ passes on every stamp, so that each group has [coverV] $V$ and [coverS] $S$ proved. The header's anchor matches the new state.
5. The transparent pool (§15) accepts $h$, its own bytes, whose size it caps, the mints, and each bundle's $\mathsf{txid}$, transparent digest, $\mathsf{id}$, $\mathsf{vbal}$ and $\mathsf{fee}$.

The validator then adds $`\mathsf{anchor}_{h+1}`$. It drops each anchor $\ell$ with $\exp(\mathsf{ep}(\ell))\le h$, and each set $F_f$ with $\exp(f)\le h$. Besides anchors and sets, it holds the frontiers of its trees, the root of the last epoch's anchors, the last records of §13 and the data to undo recent blocks.

A validator checks every stamp since genesis, since a trusted checkpoint or since its own last block, so archives keep the stamps. Under the default window, one that trusts a header can rebuild the state there from headers, openings of anchors and the pairs of the two held epochs.

**Why a note is spent once.** Take the default window, in which an action stores the word dated with its block's epoch. A note's first spend is mined in some epoch $y\ge b$, and puts $`\mathsf{nf}_y`$ in $F_y$. Suppose that a later spend has epoch $e$. If $`y<e`$, it must prove that $`\mathsf{nf}_y`$ is absent from $F_y$, which is false. Otherwise $y$ is $e$ or $e+1$, because the later spend is mined by the end of epoch $e+1$. Then it shows $`\mathsf{nf}_y`$ while $F_y$ is still held, and step 3 refuses it. Theorem 1 of [the page on pruned epochs](../sets/pruned-epoch-nonspend.md) proves this for both of the windows in §13.

**Why a nonce is used once.** Within a bundle, [nodup] keeps the pads apart. Equal nonces in two bundles would mean that a ground, either a note or a transparent input, was used twice. So a note has only one birth epoch, as the last argument needed, and induction along the chain gives both facts. It follows that no $\mathsf{txid}$ is mined twice. Without virtual actions it also follows that nobody can burn a mined note, by showing its nullifier without spending it, or make step 3 refuse a waiting bundle without using one of its inputs.

## 13. History evidence and sync

### The window

There are two rules for the window. The default stores one word of each pair. The other stores both, so that an odd epoch's tree serves two epochs and a spender needs about half as many paths. In the table, $x_0$ is the earliest birth epoch that needs no path under an anchor of epoch $x$, and $`\mathsf{lo}_f`$ is the earliest that needs no tree older than that of $F_f$. The margin $L$ is fixed in §16. The names $\mathsf{lo}$, $s$ and $u$ are local to this section.

| Rule | An action stores | $\exp(e)$ | $x_0$ | $`\mathsf{lo}_f`$ |
|-|-|-|-|-|
| One-word (default) | the word dated with its block's epoch | $(e+2)E-1$ | $x$ | $f$ |
| Two-word, with $\mathsf{lag}=0$ | both words | $(e+2)E-1-L$ | $\max(x-1,0)$ | $f-(f\bmod 2)$ |

Once the chain is past block $\mathsf{lag}$, a version stays minable for at least $E-\mathsf{lag}$ and at most $2E-\mathsf{lag}-1$ blocks from its anchor, depending on where that anchor falls in its epoch. Under the two-word rule the margin $L$ takes the place of $\mathsf{lag}$ (Theorem 1(v) of [the page on pruned epochs](../sets/pruned-epoch-nonspend.md)).

### Epoch trees

These trees have their own hash, the TurboSHAKE128 of [Bertoni et al.](https://eprint.iacr.org/2023/342), which uses the twelve-round Keccak permutation. Let $G(k,Q,p,\delta)$ be 32 bytes of its output, with domain byte $\delta$, on a word $k$, a block $Q$ of four words and a number $p$ in 7 bytes. We assume that nobody finds a collision or a preimage of 0, and put

```math
\begin{aligned}H_{\mathsf{leaf}}(Q)&=G(\mathsf{chainid},Q,4\cdot 2^{48},\mathtt{0x2B}),\\ H_{\mathsf{quad}}(Q)&=G(\mathsf{chainid},Q,5\cdot 2^{48},\mathtt{0x2B}),\\ H_{\mathsf{record}}(k,f,\mathsf{lo},\mathsf{fmt},Q)&=G(k,Q,f+2^{24}\mathsf{lo}+2^{48}\mathsf{fmt},\mathtt{0x2C}).\end{aligned}
```

When $F_f$ is complete, sort it as $z_1,\dots,z_s$, with $z_0=0$ and $z_i=2^{256}-1$ for $i>s$. Leaf $a$ is $`N(0,a)=H_{\mathsf{leaf}}(z_{3a},\dots,z_{3a+3})`$. Consecutive leaves overlap in one word, so any two neighbors share a leaf. Above them, $`N(l+1,a)=H_{\mathsf{quad}}(N(l,4a),\dots,N(l,4a+3))`$. But at every level, $N(l,a)=0$ if $a\cdot 4^l>s'$, where $s'=\lfloor s/3\rfloor$.

The trees are chained by *records*. With $`c_{-1}=0`$ and the least $\lambda$ for which $`s'<4^{\lambda+1}`$, the record of epoch $f$ is

```math
c_f=H_{\mathsf{record}}(c_{\mathsf{lo}_f-1},f,\mathsf{lo}_f,0,(N(\lambda,0),\dots,N(\lambda,3))).
```

Anchors of epoch $x$ have $`\mathsf{hist}=c_{x_0-1}`$.

### The history check

A *read* opens one record, down to two neighbors that enclose a nullifier. A note needs a *run* of reads that follows the records from $\mathsf{hist}$ back to its birth. All its nullifiers come from one value $`\mathsf{ka}=H_{\mathsf{ka}}(\mathsf{mk})`$, the chaining value of $`H_{\mathsf{nf}}`$ after $(\mathsf{mk},0)$. Writing $`H_{\mathsf{fin}}`$ for the rest of that hash, we have the *split* $`\mathsf{nf}_f=H_{\mathsf{fin}}(H_{\mathsf{ka}}(\mathsf{mk}),f)`$.

The evidence has $K$ reads, which the history proof covers, and $m$ *ports*, the values that it shares with $V$. A port $(\mathsf{ka},\mathsf{lo},\mathsf{use})$ with $\mathsf{use}=1$ claims that a run under $\mathsf{ka}$ reaches a record with this $\mathsf{lo}$. Each position has $m$ bits with which to pick ports. [cover] A spend with $`b<x_0`$, for $x=e'$, must pick one. A picked port has $\mathsf{use}=1$ (16), $`\mathsf{ka}=H_{\mathsf{ka}}(\mathsf{mk})`$ (17) and $\mathsf{lo}\le b$ (18).

A read holds $\mathsf{ka}$, a record's fields $\mathsf{prev}$, $f$, $\mathsf{lo}$ and $\mathsf{fmt}$, and blocks $`Q_0,\dots,Q_{D+1}`$ from the leaf up. It has indices $`q_0,\dots,q_D<4`$ for the path, and an index $u$ in the leaf, given by two bits as 2 if the second is set and as the first otherwise. Its flags are $\mathsf{live}$ (the read is in use), $\mathsf{go}$ (it continues a run), $`\mathsf{pass}_1,\dots,\mathsf{pass}_D`$ (a short tree skips this level; $`\mathsf{pass}_0=0`$) and $`\mathsf{out}_1,\dots,\mathsf{out}_m`$ (it answers this port).

- Every read has $`f,\mathsf{lo}<2^{24}`$ and $`\mathsf{fmt}<2^8`$ (19), and $`Q_{l+1}=Q_l`$ wherever $`\mathsf{pass}_l`$ is set (10).
- With $\mathsf{go}$, the read before is live (11) and [gapMk] has the same $\mathsf{ka}$. The read before the first counts as all 0.
- [gapAt] In a live read, $`H_{\mathsf{record}}(\mathsf{prev},f,\mathsf{lo},\mathsf{fmt},Q_{D+1})`$ is the $\mathsf{prev}$ of the read before if $\mathsf{go}$ is set, and $\mathsf{hist}$ otherwise.
- [gapIn] In a live read, for each $l\le D$ without $`\mathsf{pass}_l`$, the hash of $Q_l$ is word $q_l$ of $`Q_{l+1}`$. That hash is $`H_{\mathsf{leaf}}`$ for $l=0$ and $`H_{\mathsf{quad}}`$ above.
- In a live read, $`H_{\mathsf{fin}}(\mathsf{ka},f)`$ is [gapLo] greater than word $u$ of $Q_0$ and [gapHi] less than word $u+1$.
- If port $j$ is in use, some read sets $`\mathsf{out}_j`$ (12). Such a read is live (13), and has the port's $\mathsf{ka}$ (14) and $\mathsf{lo}$ (15).

Idle reads fill the evidence up to $K$. So as long as a group's reads fit and the proof of $V$ hides its witness, its bytes do not reveal the notes' ages, though the proving time can.

### Sync

The wallet proves absence itself, and keeps no proof from a sync service. It fetches what it needs from one table per epoch, by lattice-based private information retrieval (PIR): its note's path, one read per epoch tree since the birth, and the subtree root and record. An honest server sees epochs and counts. A lying one can also learn a bit from each visible reaction. For example, it can withhold one note's entry and watch whether the wallet pays from other inputs. This is a leak that [the page on pruned epochs](../sets/pruned-epoch-nonspend.md) and [abort-safe PIR](../delivery/abort-safe-linear-pir.md) take up.

## 14. Wallet and default policy

Each step of the wallet is a function of its keys, the request, fresh randomness and the chain. So the wallet can be copied, restored or rolled back, with one hazard that ends this section.

**Plan** lays a payment out for approval, and refuses spent inputs and unbalanced requests. Its random words are $`H_{\mathsf{coin}}(\mathsf{ck},\cdot)`$, where

```math
\mathsf{ck}=H_{\mathsf{ck}}(\mathsf{hk},\text{a fresh word},H_{\mathsf{view}}(\text{parameters},\text{request},\text{the tip's epoch})).
```

Outputs and unused positions get a random $\beta$. An output has $`\mathsf{rcm}=H_{\mathsf{rcm}}(\text{seed},\psi)`$, with a fresh seed from the payment protocol, and the fee note has a random $\mathsf{rcm}$. The actions are shuffled uniformly. The ground is $u$ if $\mathsf{id}\ne 0$, and otherwise the first spend. By default $w=\mathsf{feemax}$, while *folding* adds to $w$ any outputs to the fee note's $\mathsf{pk}$. A range that has only outputs goes under $\mathsf{avk}'$.

**Prove** works at any epoch or fee, from the plan, $\mathsf{nk}$ and either the signature or the proof of $S$. Losing these costs one more approval. It tests the inputs and $V$ before it releases a proof, and its randomness is a hash of fresh bytes, $\mathsf{hk}$, the statement and the whole witness.

A delegated prover gets the $V$ witnesses of a whole range, and never a history proof on other notes. Delegating only absence or only outputs would still show a whole group. The witness for one mint gives the nullifiers of all mints to that address, so a plan that spends a mint is never delegated. The witness for any spend holds its address's $\mathsf{pak}$, so a prover who colludes with a payer gets the nullifiers of every note from that payer to that address. Private channels are post-quantum, padded and uncompressed.

**Accept** credits a note exactly when [wPk] its $\mathsf{pk}$ is the address's, [wLeaf] its $\mathsf{cm}$ is a leaf, and [wSpent] no mined bundle of any epoch $f$ has $`\mathsf{tg}_0=\mathsf{nf}_f`$. Receipts ignore the last test. A *light* host, which lacks the blocks, checks a path, the history check, [p0] and [p1] at the tip's anchor.

Delivering notes is the job of a separate layer, the *payment protocol*. It must also deliver change and mints, and find notes again after a restore. For mints, the transparent pool, the device and the scan must share one rule for addresses. We have two such protocols: the default memo of [the recursive design](recursive-design-specification.md), and [the two-action wallet](../wallets/forgetful-wallet-payments.md), which uses short memos, one range and folding.

**Defaults,** without virtual actions, are these.

- A payment has one range, $\mathsf{expiry}=0$, and $`e_{\max}`$ two above the tip's epoch. Its first version has $`e<e_{\max}`$, and later ones have epoch at most $e+1$.
- The anchor lies at a fixed depth below the tip at release, so a slow approval needs a new $V$. Release waits for a fixed delay plus a random one.
- A live version is resent, or its fee raised, on the same anchor, or in the same epoch if that anchor is lost. An unlinkable retry takes a new plan, and waits until the anchor's epoch is at least two above that of every version released, so that it repeats no nullifier (§4).
- The host turns to its user 40 blocks after the last try, and refuses a tip that is 30 minutes old.
- Until $`\exp(e_{\max})`$, a retry spends one of the same inputs, or else they stay locked.

Locks and last tries are only cached. So for days after a payment, a restored host can *pay twice*, settling one debt with two valid payments.

## 15. Slots and what each owes

The four slots are history, authority, virtual actions and the transparent pool. Whatever fills one owes the duties below.

**History** is filled by §13. If two accepted actions show pairs of one $\mathsf{mk}$, and the earlier has anchor $\ell$, the later one's check must fail for every $b\le\lfloor(\ell-1)/E\rfloor$. The window may refuse an action only past $\exp(e)$, or for a word already shown. Every absent word, other than all zeros or all ones, must have a read, and the evidence must have one shape for all ages within its capacity.

**Authority** supplies $\mathsf{avk}$, stateless many-time signing, and checks in $S$ which imply that $\mathsf{msg}$ was signed as the policy of $\mathsf{avk}$ demands. These have one shape for all admitted signers. Our instance is a *quorum* of $t$ among up to $2^d$ keys, with $r$ signature checks, numbered from 0.

- (57) $`\mathsf{avk}=H_{\mathsf{policy}}(\langle t,\mathsf{alg},d\rangle,\mathsf{root},H_{\mathsf{hv}}(\mathsf{vr}))`$. Here $\mathsf{root}$ is $`\mathsf{root}_{\mathsf{member}}^d`$ of the members' leaves $`H_{\mathsf{keyleaf}}(\mathsf{key},\mathsf{uw})`$.
- (58) Each check has a signature on $\mathsf{msg}$, under a key whose leaf climbs to $\mathsf{root}$. In $S$, $\mathsf{uw}$ is a free word.
- (59) For $`0<k<t`$, check $k$ has a higher seat, as read from its path, than check $k-1$. Later checks may repeat a key.
- (60) $t\le r$.

A variant allows signing and proving in either order. There $S$ checks $\gamma$ as the device does. The $S$ item of group $\mathsf{lo}$ is signed in the clear under a one-time key, modeled as $`H_{\mathsf{shift}}(\mathsf{avk},\text{random word},\text{item})`$, and aggregation absorbs that signature. Later groups open $`A_{j-1}`$ to the same $\mathsf{avk}$ and range (40).

**Virtual actions** are valueless positions that a payment protocol may add. By default there are none, and $\mathsf{virt}$ reads as 0; the two-action wallet has two kinds. From $`\mathsf{ak}_i`$, $e'$ and its own evidence, the slot supplies $\alpha$, a pair, a leaf with a bit, and $(\mathsf{mk},b)$ with a second bit. Where $\mathsf{virt}$ is set, these replace the position's own values, except in [clr]. The first bit acts like $\mathsf{spend}$ in [path], and the second acts like it in the history check and in showing the nullifiers of $\mathsf{mk}$. The slot's own checks follow [vzero], and apply if $\mathsf{on}$ and $\mathsf{virt}$ are set. It uses its own tags, which bind its parameters, and it never supplies a ground.

**The transparent pool** is built on hash-based signatures in §15.1 of Appendix A of [the recursive design's specification](recursive-design-specification.md). It starts empty at genesis, and keeps a counter of the value in the shielded pool. A transaction's transparent part is its *section*.

- (2) A bundle's transparent digest and $\mathsf{id}$ are those of its section and that section's first input. With no section, both are 0 and so is $\mathsf{vbal}$. No input has $\mathsf{id}=0$.
- [lnFund] A section pays out at most its inputs plus $\mathsf{vbal}$. The exception is the coinbase, the last section, which has no input and no bundle, and pays what the issuance rules fix.
- (6) Inputs sign $\mathsf{txid}$, or the section's digest if there is no bundle. A payment with no spend rests on these signatures alone.
- (7) Inputs have their true value, and only issuance is new. [lnPool] A block's outflow is within the counter.
- [lnOnce] Identifiers never recur. (3) The block's mints are those of its sections, in order.
- (4) The pool's bytes end with a digest of its new state, for validators that join later.

A device that is given the fee note, or asked for a transparent account, opens the section as in (2) or refuses (73). It shows the section, with its inputs plus $\mathsf{vbal}$ less its payouts, or 0 if there is none. Transparent keys sign only for a section read in this way, and no section's digest is 0 (76).

**The back end,** though not a slot, owes extraction of a witness for every item, at a held anchor. Its proofs must hide their witnesses, have a shape fixed by public data, and leave neither earlier anchors nor the tree of merges on chain.

## 16. Parameters

Notes outlive upgrades, so some parameters are fixed at genesis. The ledger's identifier binds five of them:

```math
\mathsf{chainid}=\text{BLAKE3-256}(\langle \mathsf{prefix},2,0,\mathsf{network}\rangle\Vert 0\Vert\langle \mathsf{pid},\mathsf{lgE},\mathsf{dI},\mathsf{dH}\rangle\Vert\langle \mathsf{MAX}\rangle).
```

The 2 keeps this input apart from those of $H$, which have 0 there. We take $\mathsf{lgE}=12$, $\mathsf{dI}=25$, $\mathsf{dH}=32$ and $`\mathsf{MAX}<2^{51}`$. The number $\mathsf{pid}$ names the window rule, $L=512$ and the format of the epoch trees. Also fixed, though not bound, are $\mathsf{lag}$ (512, or 0 under the two-word rule), $d=4$, the tags, key generation, and the definitions of a note, $\mathsf{mk}$, $\mathsf{nf}$ and $\mathsf{avk}$.

A new branch may change the rule [one], the proof system and its layout, and the signer, though we prove nothing about a change of signer. It may also change the values below, of which the last four can only rise.

| Parameter | Value | Meaning |
|-|-|-|
| $C$; $`n_{\max}`$ | 4; 4,095 | Positions in a group; most actions in a bundle |
| $\mathsf{room}$ | $2^{16}$ | Most leaves in a block |
| Size limits | $2^{21}$ bytes each | At 75 s per block, [80 payments per second](../../code/systems/tower-specification/tests.out), or [12](../../code/systems/recursive-design-specification/bytes.out) with the recursive design's default memo |
| $r$ | 2 | Signature checks in $S$ |
| $m$ | 8 | Ports |
| $K$ | 4,096 | Reads, enough for four notes almost ten years old. Almost forty years take [16,384 reads](../sets/pruned-epoch-nonspend.md#growing-past-ten-years) |
| $D$ | 13 | Depth of a read |

A *table of branches* gives each branch's parameters, back end, cap on the groups in a stamp, and *circuit digest*, a hash of the circuit files and programs. A validator starts only if these match its own and the table obeys the rules above. The starting heights must rise from 0, and each entry must have a new branch number and satisfy

```math
(n_{\max}+2)\cdot \mathsf{MAX}<2^{64},\qquad n_{\max}<2^{16},\qquad n_{\max}\le C\cdot\text{cap},
```

```math
0<C\le\min(m,60),\qquad 2n_{\max}<\mathsf{room}\le 2^{\mathsf{dI}},\qquad 3\cdot 4^{D+1}>\mathsf{room}\cdot E.
```

Without the first bound, a bundle's outputs could add up to $2^{64}$, which the running total would count as 0 (§5). The bounds on $C$ leave a port for each position (§13) and keep $\mathsf{bits}$ within one limb (§10). The last bound makes a read deep enough for an epoch of full blocks, and under the two-word rule it has $3E-L$ in place of $E$.

## 17. Wire format

Encodings are little-endian and canonical. A node must bound every count and length that it reads, those in a header included, or a stranger can halt it with a short message. The numbers in parentheses here are sizes in bytes.

- *Body:* $n$ (2), flags (1, below 8), $\mathsf{vbal}$ (8, two's complement), branch (4); then expiry (4), $\mathsf{id}$ (32) and transparent digest (32), present and nonzero exactly if flag bit 0, 1 or 2 respectively is set; then descriptors ($32c$), the memo's length in words (2), memo; then $e$ (3), pairs ($64n$), $\mathsf{fee}$ (8), $`\mathsf{cm}_{\mathsf{chg}}`$ (32).
- *Stamp:* count (4, not 0), bodies; then a flag byte 1 and one anchor, or a flag byte 0 and one anchor per body, not all equal; then the evidence's length (4), evidence. An anchor is given by its chain length, in $\lceil \mathsf{dH}/8\rceil$ bytes.
- *Block:* count (2), stamps, count (4), mints (32, 32 and 8 each).

An action has no value commitment, key or signature of its own, so a body takes only $60+32c+64n$ bytes, apart from its memo and optional fields. With a payee and change, that is 284 bytes for one input and 348 for two, or 220 and 284 with the change folded.

Adding its share of the block proof, the 348-byte payment [comes to](../../code/systems/tower-specification/blocks.out) 0.46 kB in a block of 910, against [our estimate](../../code/shared/tachyon-sizes/) of 0.97 kB for Tachyon with the same three new notes. In a block of 75, whose proof still takes 95 kB, the order is reversed, at 1.6 kB against 1.18 kB.

## 18. Domain tags

The tags in each line count up from the number given.

| From | Tags |
|-|-|
| 1 | ak, nk, pk, own, cm, mk, nf, ck, pad |
| 10 | spend, output, fee, rk, acts, link, cell, anchor, node, span |
| 20 | msg, txid, chunk, lane, VS, V, S, item, gap, hist |
| 30 | range, key, coin, view, rho, port, rcm, cells, memo, mint |
| 54 | witness, ln, lb, stamp, head, pairs |
| 60 | proving, block, state, wtxid, leaf, quad, record, ka, fin |
| 192 | policy, member, keyleaf, kw |
| 208 | acct, vr, hv |
| 250 | shift |

Tags 64 to 68 name the functions of §13, and gap, hist, port, state, ln and lb serve only the Lean model's games and tests. We reserve 128 to 191 for virtual actions, 196 to 207 for signing in either order, and 216 to 249 for the transparent pool and memos. The recursive design uses the same numbers and adds its own.

## 19. Claims and trade-offs

### Safety

[The Lean model](../../lean/shared/recursive-ledger/README.md) takes an accepted chain with a witness for every item, and assumes that every branch obeys §16 and that no transparent identifier recurs. The hash can be any function with the split of §13. Then the following hold, unless an explicit list of hash calls contains a collision or an excluded preimage, or a signature has been forged or a key stolen.

- *Supply integrity.* The unspent notes and the outflows add up to the value minted. No note is spent twice, and no $\psi$ is made twice (`Fam.Ok.ledger`; from bytes and with BLAKE3, `Safe.bytesQuad`). With our transparent pool, the counter covers the mined notes of accounts until their nullifiers appear (`whole_N`).
- *Spend authority.* A note is spent only under its account's signatures, given for a request that lists the note and agrees with the bundle (`Fam.authority`).
- *Non-malleability.* A $\mathsf{txid}$ fixes the effecting data, the inputs and the outputs (`Cx.same_id`).
- *State.* After undoing blocks, a validator has the state that a replay would give (`Nd.run`). Under the default window and once the newest anchor's epoch is past 0, one that joins at a trusted header can rebuild the shielded pool's state from the recent anchors, openings of two of them and the blocks of the last two epochs (`join_hGap`, `join_hQuad`).
- *Bytes.* A block's shielded bytes are canonical, given those of its proofs (`bytes_canon`), and its header fixes them (`rootOf_bind`).

These hold whether a classical or a quantum attacker made the chain and its witnesses. Except for `Safe.bytesQuad` and `whole_N`, they cover two history slots, that of §13 and a variant with binary trees, and any filling of the other three slots that meets §15. Those two fix the history slot of §13 under the default window, the quorum, and either no virtual actions or those of the two-action wallet. For our transparent pool, `lane_break` and `paid_fresh` give the duties on identifiers, funding, the counter and values, given that pool's own tests and the issuance rules, and up to a collision or a zero preimage of SHA-256. They do not cover (4), or show that the two kinds of message in (6) stay apart. Short chains inside the first epoch meet the hypotheses on the shielded pool with the real hashes, at the recursive design's settings (`ledger_std`, `endQuad_std`). The other instances have toy settings or a model hash.

With the history slot of §13 under the default window and the quorum, the design is also complete (`whole_live`) if there are no virtual actions, the provers are complete and the signer is correct. This means that, under the same assumptions, an honest, unexpired payment that spends unspent inputs mined under its anchor, has $\mathsf{id}=0$ or an $\mathsf{id}$ that no mined bundle has, and does not exceed the history proof's capacity passes the shielded pool's checks as the only bundle of the next block, if that block has space for it. [The circuits express the statements](proof-tower-machine-checks.md) (`rowsV`, `rowsS`, `rowsH`). The first two assume that the circuit files pass a mechanical check. [Our files](../../code/systems/tower-specification/circuits/) pass that check in [a compiled run](../../code/systems/proof-tower-machine-checks/), so in their case the claim trusts compiled code.

### Privacy

We prove privacy in a symbolic model, where hashes are formal terms and the proofs, reads, delivery and shuffle are ideal. There two ledgers look alike if they agree in their public data, such as action counts, transparent fields, fees, memo lengths and anchors, and in what they pay the attacker. Notes stay private in the same sense, also when they are delivered out of band. This is for plain runs: one chain of sorted blocks, one payment in each honest block, fresh randomness, note seeds and memos, proofs at the tip's anchor, and no folding, retry, merge, co-payer, delegation or refusal. The conclusion is also weaker than equal distributions of the attacker's view. Part 4 of [the simplified ledger's supplement](hash-signature-ledger-games.md) names the Lean theorems.

With real proofs, privacy is open. A simulator would program the hash of the wallet proofs, but the batches prove those very hash calls, so allowing this would assume the conclusion. Pseudorandomness alone hides only which witness was used.

Some things leak in any case. An anchor names a block, a host can link an account's addresses, and the prover of $S$ sees the account. A bundle with $n\le C$ has only one account. The kinds of the actions stay hidden only if memos are padded to $n$. A light host takes the open window on a server's word, and its reads are only as private as the PIR. A host's traffic and delays grow with the notes that it holds, so [dust sent to an address](../sets/pruned-epoch-nonspend.md) can link it to the host. With the two-action wallet, a bundle shows its number of inputs, retries of a first payment are linked, copies of a wallet can clash, and whoever holds an unpaid address can invalidate a pending payment to it.

### What the design gives up

- By default $S$ is proved after signing, so we lose [signing and proving in either order](../../goals.md#r6).
- Miners need a prover. Except under the recursive back end, a mempool stamp grows with its payments. Under the tower, at the 80 payments per second of §16, a block takes [about 33 core-seconds](../short-proofs/short-tower-block.md) to prove, and every relay takes in 12 MB of wallet proofs per second.
- Approvals lapse, and so do withdrawals to the transparent pool. The lag shortens the life of a version, so that some cross no epoch boundary, and new notes must wait to reach the anchor's depth.
- A wallet cannot hand a list of nullifiers to a sync service. Its work grows with the age of its notes, and $K$ must grow with the age of the chain. Validators must hash each closed epoch.
- Memos are capped, and each payer of a shared bundle can fund only its own range.

### Losses that the rules allow

The theorems say that the ledger obeys its rules and that spends were approved. A user can still lose money or privacy in these ways.

- *A lost copy.* A shared account's key hashes every member's leaf, and its view root every member's share (§7, §15). Devices store nothing, so these words are kept by hosts, which are untrusted. Members who lose their copy can rebuild it only from all the seeds. Until then no quorum can spend, and a single member who withholds a share or the last copy holds the funds to ransom. [The recursive design](recursive-design-specification.md) adds rules for writing and handing out the copy, since a member could otherwise have a host overwrite it. An implementation of this design needs such rules for its copy, unless [founding by a setup payment](../wallets/paying-once.md) puts it on the chain instead.
- *A reused label.* A member's key depends only on its seed and the label, so two accounts with one label show which members they share. A member's share depends only on these and on $\mathsf{lz}$, $t$ and the leaves. So an impostor who knows those fields of an account can present them to each member as a new founding. If each approves the export, the impostor has all the shares, and with them $\mathsf{vr}$. A stateless device cannot tell that a label is old.
- *Paying twice.* A restored host can do so (§14), and so can a host that reads blocks without checking their stamps. A payee who holds a released version knows its nullifiers, and can mine a short fork in which an unproved bundle shows them. A host that follows this fork counts the inputs as spent and pays from other notes, while the first version can still be mined on the valid chain ([test](../../code/systems/tower-specification/tests.out)). So a host must validate blocks in full (§12), stamps included, or follow a validator that it trusts. Even then, a private fork of valid blocks has the same effect if it mines an earlier released payment of another debt that spends one of the same inputs.
- *A split chain.* If the chain splits and both sides keep the branch number, a version whose anchor precedes the split can be mined on both, until it expires. And since a header does not name its branch (§8), a block with no bundle is valid on both sides of an upgrade, so miners on the old branch can split the chain. The recursive design puts the branch in the header, and an implementation of this design should do the same.

## 20. The back ends

The [wallet proofs](../../code/shared/wallet-proof/) are separate proofs over binary fields. That of $V$ takes 73 kB, with the history proof hidden inside it, and that of $S$ takes 72 kB. On one core each [takes](../../code/systems/tower-specification/times.out) about 0.1 s to make, and [the history proof](../sets/pruned-epoch-nonspend.md#the-proofs) adds 0.3 s for one ten-year-old note and [0.6 s](../../code/sets/pruned-epoch-nonspend/child/times.out) for two.

Members sign with [our stateless SPHINCS+C variant](../signing/stateless-hash-signer.md) on BLAKE3, for up to $2^{64}$ uses. A fault can make our signer reuse a one-time key (Section 9 of that page), as in the attack of [Castelnovi, Martinelli and Prest](https://eprint.iacr.org/2018/102). Our defense is only partial, and a single skipped instruction can make the firmware send its seed. A ledger can instead choose [shifted lattice keys](../keys/either-order-signing.md) at genesis, which allow signing and proving in either order. That page gives the host's further duties and the faults that threaten those keys. It leaves open how their block proof composes with the theorems of §19.

Blocks take no bare wallet proofs. The branch picks one of three back ends, over the same statements $V$ and $S$. Their sizes below, from [the page on the block proof](../short-proofs/short-tower-block.md), compare with [17.7 kB](../../code/shared/tachyon-sizes/) for the proof of a merged Tachyon block, or 47 kB at 910 payments with the 32 bytes that each merged payment adds.

| Back end | Levels | Merging in mempools | Block proof for 910 payments |
|-|-|-|-|
| Tower | four | none | 101 kB |
| Ranked merges | eight | two deep | 62 kB |
| Recursive | unbounded | any depth | 60 kB |

**Tower.** A mempool stamp is a set of wallet proofs. The miner proves batches of them, and then the block proof, which is masked to hide its witness and also does the lifting. For each group, $\mathsf{Check}$ reads $H_V(X(0))$ and the $S$ item. It also reads a table of anchors, among which each $V$'s own is hidden. The table lists the anchors held before the block, oldest first, from the epoch of the least $e$ up to the stamp's least anchor.

The number of groups in a stamp is from 1 to the branch's cap, and their words must be distinct and nonzero. The evidence is the byte 1, a 32-byte salt, and a proof in the least size class that fits them. The proof is under $2^{18}$ bytes, with none left over.

**Ranked merges.** One masked step lifts, merges and cuts. Above the batches come a base proof, three ranks of merges (two of them in mempools) and the block proof, in the formats of Section 2 of [the page on final proofs](../recursion/terminal-proof-joins.md). For circuit files that pass a mechanical check, Lean proves extraction at each level, with that level's hash ideal (`imageU_named`). [Our files pass it](../../code/short-proofs/recursive-backend-block-proof/ranked/image.out) in a compiled run.

**Recursive.** In [the recursive module](../recursion/tower-recursive-module.md), masked proofs of one shape pay, lift and merge at any depth. It assumes extraction through recursion.

### What the levels rest on

A circuit that verifies a proof must compute that proof's hash, so we cannot treat all the hashes as random oracles at once. Instead we [idealize each level's hash in turn](../recursion/short-proof-tower.md). With one level's hash ideal, a theorem extracts the proofs or witnesses below it, assuming that satisfying assignments of that level's circuit decode to them.

Each passage from a real hash to an ideal one takes a heuristic, and the levels' hashes overlap. The wallet proofs compute BLAKE3, the hash of the batches. The history proof computes BLAKE3, which is its own hash, and the epoch trees' TurboSHAKE128, whose permutation is 12 of SHAKE128's 24 rounds. We grant the heuristic only for the tower's own fixed circuits, on two grounds (Section 5 of [that page](../recursion/short-proof-tower.md)). They interpret no program, and whatever the witness, no circuit, and no test of a level's interactive verifier, computes its own level's hash on the inputs that are set aside for that level's proofs. These grounds are not known to suffice. Section 2 of [the end-to-end analysis](tower-design-end-to-end.md) says what these two rest on.

These heuristics assume nearly as much as they give. For supply integrity against a classical attacker, counting only hash calls and at success probability 1/2, the four together are within 1.7 bits of the conclusion itself. At probability $2^{-20}$ the gap is 8.1 bits. Appendix A of [the page on the graded tower](../short-proofs/graded-tower-seal.md), where ours is the *short tower*, proves this under three assumptions. The four extraction theorems add a check of each level's parameters.

The end-to-end analysis is classical, and carries only guarantees that can be stated without witnesses. So it has supply integrity only for notes that the attacker names with their keys, and not as §19 words it. For one set of circuits, with round errors from our own Reed–Solomon theorems and no charge for the reductions' time, its sums reach 1 at $2^{127.1}$ hash calls for supply integrity and at $2^{126.4}$ for spend authority. The second takes a fifth heuristic, which treats the signer's functions as random although $S$ computes its hash. The page on the block proof adds weak quantum bounds.
