# The recursive design: a hash-based shielded ledger whose proofs merge at any depth

In [Tachyon](../../01-tachyon.md), Zcash's proposed next protocol, elliptic curves let a validator check two things in public. Value commitments add up, so it can see that a payment creates no money without seeing the amounts. Keys can be shifted, so it can verify the owner's signature without recognizing the owner. Hashes do neither. How much of Tachyon survives if its ledger is built from hashes alone?

**The idea is to put what curves showed in public under a hash, and to check it inside a recursive proof.** A typical payment publishes one 32-byte hash, its *descriptor*, in place of all its value commitments, keys and signatures. Two proofs open that hash. One shows that the spent notes (the coins) exist and that the amounts balance. The other shows that their owner signed. The hash binds, so both proofs speak of the same payment, and they are separate, so the first can be made before the owner approves. The signature can be long, because it never reaches the chain.

A good deal survives. A note's *nullifier*, the value that marks it as spent, still changes with each *epoch*, a fixed run of blocks, so validators can forget old ones. The owner still signs a cap on the fee rather than the fee itself. Anyone can still merge payments' proofs into one, and merge the results again. A payment that spends two notes and creates three takes 352 bytes on chain before its memo and proof, against 0.9 kB in Tachyon. The price is paid in proofs: a block's proof takes 60 kB against 17.7 kB, and about half of a wallet's proving has to wait for the signature. We also add a Merkle tree of notes, and Tachyon's outsourced syncing loses most of its benefit.

The ledger's rules create no money, let no note be spent twice, and pass only approved spends, short of a hash collision or preimage, a forged signature or a lost or malicious key, if upgrades are trusted and transparent ids never recur. Lean proves this for [the full specification](recursive-design-specification.md), of which this page is the short form, and Appendix B carries it over to the rules as they are worded here. The theorems take the witness behind each accepted proof as given. That such witnesses can be extracted is an assumption, as is usual for recursion at any depth. That assumption, and the results on privacy and extraction below, are for classical attackers. [Chapter 11](../../11-designs.md) sets the design beside eleven others, including [hash-node](hash-node-design.md) and [cell](cell-design.md), which also use hash-based recursion.

## A payment, and what it costs

A wallet has two parts. The *device* holds the seed, shows the payment to the user, and signs on their approval. The *host* is the untrusted computer that drives it and makes the proofs. The host sends out the payment's *body*, which will stay on chain, and a *mergeable proof*, which will not. Strangers, who share no secret with the wallet, can merge that proof with others. A miner finally wraps the result in a smaller *block proof*, which cannot be merged again.

![The life of a payment. The host proves the actions, the device signs, and the host proves the signature. Strangers and the miner then change only the proof that travels beside the body.](figures/recursive-design-2.svg)

The design has two main variants, named for the size of the mergeable proof: the *81 kB variant* and the *128 kB variant*. They differ in the coding theorem that sizes the proof, and [one program](../../code/shared/recursive-proof/) proves and verifies both. Figures on this page are for the first, with the second in parentheses. In both columns the payment has two inputs and three new notes: one for the payee, one for change, and one that returns unused fee. Tachyon's sizes are [those of 1 December 2026](../../code/shared/tachyon-sizes/).

| | This design | Tachyon |
| --- | --- | --- |
| Body without a memo | 352 bytes | 0.9 kB |
| Proof that the wallet sends | [81 kB](../../code/recursion/self-verifying-proof-format/levels.out) ([128](../../code/short-proofs/self-verifying-proof-coding/search.out)) | 6.2 kB |
| Block proof | 60 kB (107) for up to 4,095 such payments | 17.7 kB for up to about 1,800 payments, plus 32 bytes for each |
| The device's reply | 29 kB, after 6–9 s on an emulated device | 64 bytes per spend |
| The host's proving, for new notes | 0.67 s (1.5) | |
| The part of it that follows approval | 0.33 s (0.76) | all proving can come first |
| The host's proving, for ten-year-old notes | 1.2 s (2.2) | |

Our wallet's proof is 13 (21) times the size of Tachyon's. It keeps that size however often it is merged, whereas in Tachyon a merged proof can be merged further only before it is compressed, when it takes 145 MB. On chain, shorter bodies gradually pay for the longer block proof. With one proof per block and memos of equal length, the two break even near 70 (150) payments per block. If our wallets carry their own memos and Tachyon only a short unpadded one, that moves to 290 (610) at best, and our relay rules allow 500 (Appendix D5).

The proving times are [measured](build-timings.md) on one core in a warm process, and leave out fetching data, building Merkle paths and signing (Appendix D3). With AVX2 rather than AVX-512, new notes need 1.2 s (2.8–2.9); [a separate page](arm-wallet-runs.md) lists the times on an Arm core. The device is slower than the host: [we compute](../../code/systems/recursive-design/figures.py) 6–9 s (6–10) from approval to a finished proof, plus the time on the cable. So the table prices the cryptography, and a wallet's own work comes on top of it. The host's times are for its provers alone, and [our runs of the specification's wallet program](../../code/systems/recursive-design-specification/wallet-games/) use ideal proofs in place of real ones.

## Keys, notes, nullifiers, tachygrams

A *word* is 32 bytes. $`H_{\mathsf{tag}}`$ is BLAKE3 with a domain tag, applied to words and 64-bit integers. We assume that nobody can find a collision, even across tags, or a preimage of zero, and that $`H_{\mathsf{tag}}`$ is a PRF when any one word is secret, jointly over all the tags under which that word is hashed. An epoch has $E$ blocks, which is 4,096 blocks or 3.6 days at our parameters.

An account has one long-lived word $\mathsf{avk}$, a hash of its signing policy, and a secret $\mathsf{vr}$ derived from the seed. Together they form the full viewing key. Each address draws from $\mathsf{vr}$ a blind $\beta$ and a nullifier key $\mathsf{nk}$. It needs no signing key of its own, only a blinded hash of the account's. [Bellebaum](https://eprint.iacr.org/2025/1193) studies keys blinded in this way, by a commitment that a proof opens.

| Value | Definition |
| --- | --- |
| Blinded account key | $`\mathsf{ak}=H_{\mathsf{ak}}(\mathsf{avk},\beta)`$ |
| Address key | $`\mathsf{pk}=H_{\mathsf{pk}}(\mathsf{ak},H_{\mathsf{nk}}(\mathsf{nk}))`$ |
| Commitment to a note of value $v$, nonce $\psi$ and randomness $\mathsf{rcm}$ | $`\mathsf{cm}=H_{\mathsf{cm}}(k,\psi,v)`$, with $`k=H_{\mathsf{k}}(\mathsf{rcm},\mathsf{pk})`$ |
| The note's own key | $`\mathsf{mk}=H_{\mathsf{mk}}(\mathsf{nk},\mathsf{ak},\mathsf{rcm},\psi)`$ |
| Its nullifier for epoch $e$ | $`\mathsf{nf}_e=H_{\mathsf{nf}}(\mathsf{mk},e)`$ |

The commitment has two stages, as in Zerocash ([Ben-Sasson et al.](https://eprint.iacr.org/2014/349)), so whoever proves an output needs only $k$ and does not learn the payee. The nonce $\psi$ will be public, so $\mathsf{mk}$ also hashes the secret $\mathsf{rcm}$. Barring a collision, a spendable $\mathsf{cm}$ fixes $\mathsf{ak}$ and $\mathsf{mk}$, and with them the note's owner and all its nullifiers. This is Lemma 2 of [the base ledger](hash-signature-ledger.md), a simpler relative on which several of our arguments are first made.

An *action* spends a note or creates one. Either way it publishes an ordered pair of words, its *tachygrams* $`(\mathsf{tg}_0,\mathsf{tg}_1)`$, so the two kinds look alike. It also has a hidden digest $\alpha$, which fixes its kind and its note under a fresh blind $\theta$.

| Action | $`(\mathsf{tg}_0,\mathsf{tg}_1)`$ | $\alpha$ |
| --- | --- | --- |
| Spend, proved for epoch $e$ | $`(\mathsf{nf}_e,\mathsf{nf}_{e+1})`$ | $`H_{\mathsf{spend}}(\theta,\mathsf{cm})`$ |
| Output | $(\mathsf{cm},\psi)$ | $`H_{\mathsf{output}}(\theta,\mathsf{cm})`$ |

## Bundle and anchor

A *bundle* is the shielded part of a transaction. Its $n$ actions fill $c=\lceil n/4\rceil$ *groups* of four slots, in wire order, so that circuits have one shape. The payment priced above is one group. Where Tachyon would publish four value commitments, four keys and four signatures, group $j$ publishes the descriptor

```math
D_j=H_{\mathsf{desc}}\big(\mathsf{rk},\ H_{\mathsf{link}}(B,\rho,\sigma,p,e_{\mathrm{max}})\big).
```

Its left half says who must sign. Despite the name, which it takes from Tachyon's randomized key, $\mathsf{rk}$ is a commitment, under a fresh blind $\gamma$:

```math
\mathsf{rk}=H_{\mathsf{rk}}(\gamma,\mathsf{ak}_1,\ldots,\mathsf{ak}_4).
```

Its right half says what happens. It holds a hidden expiry $`e_{\mathrm{max}}`$, the last epoch for which the bundle may be proved. It holds three values $\sigma$, $\rho$ and $p$ that pass from group to group, which the next two sections explain. And it holds the actions and the terms of the fee:

```math
B=H_{\mathsf{acts}}(\alpha_1,\ldots,\alpha_4,\alpha_{\mathsf{fee}}),\qquad\alpha_{\mathsf{fee}}=H_{\mathsf{fee}}(k_{\mathsf{chg}},w,\mathsf{feemax}).
```

The payer approves a cap $\mathsf{feemax}$ and sets aside an amount $w\ge\mathsf{feemax}$. The actual fee is chosen when the proof is made, and the remaining $w-\mathsf{fee}$ returns as a new note $`\mathsf{cm}_{\mathsf{chg}}`$, whose owner is given by $`k_{\mathsf{chg}}`$. Since $w$ may exceed the cap, ordinary change can be folded into this note.

A bundle can also exchange value with the *transparent pool*, the chain's public coins. The amount $v^{\mathsf{bal}}$ that it sends there is public, and is negative for a deposit; all other integers are unsigned. The identifier of the first transparent input is $\mathsf{id}$, or 0 if there is none.

The transaction identifier, or *txid*, covers $n$, $v^{\mathsf{bal}}$, the consensus branch, a public expiry height, all $D_j$, the memo, the transparent part's digest and $\mathsf{id}$. It leaves out the bundle's epoch $e$, the pairs, $\mathsf{fee}$ and $`\mathsf{cm}_{\mathsf{chg}}`$, which are filled in at proving. So one signed payment can be proved again in a later epoch or at another fee.

A proof refers to the chain through an *anchor*, a digest of its state. After $\ell$ blocks the anchor is

```math
\mathsf{anchor}_{\ell}=H_{\mathsf{anchor}}(x,\mathsf{rt},\mathsf{hist}_x,\mathsf{span}),\qquad x=x(\ell)=\lfloor\max(\ell-1-\mathsf{lag},0)/E\rfloor.
```

Its epoch $x$ trails the chain by $\mathsf{lag}$ blocks, which lets an epoch settle before proofs depend on it. Each of the other three parts turns a question about the chain into a path of hashes (Appendix A has the encodings).

- *Does this note exist?* $\mathsf{rt}$ is the root of a tree with one subtree per block. The leaves are, bundle by bundle, every $`\mathsf{tg}_0`$ and then $`\mathsf{cm}_{\mathsf{chg}}`$. Validators cannot tell spends from outputs, so nullifiers become leaves too, but their tag makes them unspendable.
- *Was it spent long ago?* $`\mathsf{hist}_x`$ chains the records of the epochs before $x$.
- *Is that older anchor on this chain?* $\mathsf{span}$ commits to the earlier anchors of epochs $x-1$ and $x$.

## Balance

With curves, as in Sapling and Orchard, the value commitments add up and a binding signature shows that the values cancel. Within one group we need nothing of the kind, since its proof sees all four values and can add them. The question is how several groups balance when each is a separate statement and none may reveal its total.

We pass a masked running sum around a ring. Each descriptor hides a number $\sigma$. The proof for group $j$ opens the descriptor before its own, adds its group's spends, subtracts its outputs, and shows that the result is the $\sigma$ in its own descriptor. Group 0 opens the last descriptor, which closes the ring. A lone group opens its own.

Take two groups. The first spends 7 more than it creates. The second has an output of 5 and sets aside $w=2$ for the fee. The payer picks any starting number, say 40, and hides it in $D_1$. Group 0 opens $D_1$, finds 40, and shows that $D_0$ holds 47. Group 1 opens $D_0$, finds 47, and shows that $D_1$ holds 40. Had the output been 6, group 1 would need $D_1$ to hold 39, while group 0 has opened it to 40. Two such openings are a hash collision.

In general, let $\mathsf{net}$ be a group's spends less its outputs. The first group also subtracts $v^{\mathsf{bal}}$, and the last subtracts $w$. Unless neighbors exhibit a collision, they open each descriptor alike, and the sums telescope to

```math
\sum\mathsf{net}-w=v^{\mathsf{bal}}.
```

The ring works modulo $2^{64}$, but the equation holds in the integers. Every amount is at most $\mathsf{MAX}$ in size, a bundle has at most $`n_{\mathrm{max}}`$ actions, and we require $`(n_{\mathrm{max}}+2)\mathsf{MAX}<2^{64}`$ (Lemma 3 of [the base ledger](hash-signature-ledger.md)).

Nothing is circular, since no descriptor hashes another. The payer draws the starting number $`\sigma_{c-1}`$ uniformly, so the sum that a group's prover receives tells it nothing by itself. The ring costs a group two hash calls and no bytes. [Ruffing and Moreno-Sanchez](https://eprint.iacr.org/2017/238) use masked sums in a related way, to mix confidential transactions.

Two things are lost. Curve commitments hide an action's value perfectly, and a descriptor hides it only computationally. And a ring has to be laid out as a whole, so nobody can add up values that separate parties committed to. Our devices go further, by choice, and refuse any bundle that several accounts fund; [another page](../wallets/co-funded-bundles.md) explores allowing them.

## Unique nonces under pruning

In the *Faerie Gold* attack, a payer sends two notes that share a nullifier. The payee counts both but can spend only one. A wallet that may lose its files cannot reliably watch for repeats, so we want [consensus to make notes unique](../../goals.md#r42). Barring a collision, it is enough that the nonce $\psi$ never repeats. But validators prune, and cannot compare a new nonce with all the old ones.

The way out is to derive the nonce from something that is already used only once: an input. Orchard takes the nullifier of the spend in the same action. Our nullifiers change with the epoch, so we take the spent note's commitment instead, and blind it:

```math
\rho=H_{\mathsf{rho}}(\tau,g),\qquad\psi=H_{\mathsf{pad}}(\rho,s).
```

Here $g$ is the $\mathsf{cm}$ of a note that the bundle spends, or $`u=H_{\mathsf{in}}(\mathsf{id})`$ for its transparent input, and $\tau$ and $s$ are fresh. Equal nonces in two bundles would then mean that one input was used twice. Within a bundle, validators can simply look. An output needs a second word anyway, a *pad* to make it resemble a spend, and we let the pad be $\psi$ itself and forbid a bundle to repeat a word. The pair $(\mathsf{cm},\psi)$ still looks random, thanks to $\tau$, $s$ and the secret $k$. The fee's change note takes the last descriptor as its nonce, and the same argument covers it, since a descriptor hashes $\rho$.

The input may sit in a different group from the output, so $\rho$ travels around the ring with the sum. The bit $p$ travels with it as a debt: it stays 1 until some group opens $\rho$ to an input. A group may start a new $\rho$ only if its predecessor owes nothing, and group 0 must start one. So the last group owes nothing, and every $\rho$ has been opened.

![A ring of three groups. Each action proof opens the descriptor before its own, and passes on the sum and the source of nonces. Each authorization proof opens only the keys.](figures/recursive-design-1.svg)

Notes are unique because inputs are spent once, and we shall see that inputs are spent once because notes are unique. One induction along the chain proves both, and also that no transaction is replayed, provided that transparent ids never recur (Theorems 1 and 2 of [the base ledger](hash-signature-ledger.md); Theorem 1 of [the specification](recursive-design-specification.md)).

The price is that every bundle needs an input. Sapling instead binds a nullifier to the note's position in the tree. Would that stop Faerie Gold here too, with no need for an input? Our proof that nobody can block another's payment, Theorem 2(b) of the specification, uses the input, so it does not cover that alternative.

## History of old notes

Validators keep two epochs of nullifiers, so a spender must prove that the note was not spent before that. Tachyon does this by opening polynomial commitments, with help from a *sync service*, which extends the proof without holding the note's keys. [Bowe and Miers](https://eprint.iacr.org/2025/2031) propose both the evolving nullifiers and such services. We use the familiar gaps in sorted Merkle trees, and one observation that halves what validators store.

Think of the two words of a pair as *dated*: $`\mathsf{tg}_0`$ is dated $e$ and $`\mathsf{tg}_1`$ is dated $e+1$. A bundle proved for epoch $e$ can be mined in either of those epochs. When an action is mined in epoch $y$, validators store only its word dated $y$, in a set $T_y$.

Say a spend shows $`(\mathsf{nf}_7,\mathsf{nf}_8)`$ and is mined in epoch 8, so that $`\mathsf{nf}_8`$ is stored. A second spend proved for epoch 7 or 8 shows $`\mathsf{nf}_8`$ again, and validators see it. One proved for epoch 9 or later must prove that $`\mathsf{nf}_8`$ is absent from $T_8$, and cannot. One proved for an earlier epoch has expired. So there was no need to store $`\mathsf{nf}_7`$.

The general argument is the same (Lemma 6 of [the base ledger](hash-signature-ledger.md)). Let $`e_{\mathsf{incl}}`$ be the epoch in which the note entered the tree. The first spend stores $`\mathsf{nf}_y`$, and $`y\ge e_{\mathsf{incl}}`$ because its path points to a block below its anchor. A unique note has one leaf, so a second spend cannot claim a later birth. A second spend for epoch $e>y$ must prove $`\mathsf{nf}_y`$ absent. If $e\le y$, it is mined between epochs $y$ and $e+1$, so it shows $`\mathsf{nf}_y`$ while $T_y$ is still held.

When epoch $f$ closes, validators sort $T_f$ into a 4-ary *epoch tree* and extend the chain of records by $`\mathsf{hist}_{f+1}=H_{\mathsf{rec}}(\mathsf{hist}_f,f,\text{top nodes})`$. These hashes are TurboSHAKE128, under the same assumptions on collisions and zero. A spender walks down the chain for $`f=e-1,\ldots,e_{\mathsf{incl}}`$. At each epoch it opens $`\mathsf{hist}_{f+1}`$, descends to a leaf, and shows a *gap*: adjacent words with $`z<\mathsf{nf}_f<z'`$.

All of a group's gaps go into one *history proof*, made with [a second proof system](../short-proofs/recursive-inner-proofs.md) and verified inside the group's proof. It has a fixed size, a table of 16,384 rows with one gap to a row and the last row unused. That is about 160 note-years, or four notes of nearly 40 years each, and our wallets stop there. If the outer proof is zero knowledge, a payment's bytes reveal nothing about ages in that range, although its proving time does. This is Theorem 8 of [the page on non-spend proofs](../sets/pruned-epoch-nonspend.md), which holds for a table of any size and is evaluated there at 4,096 rows, or four notes of ten years each. It takes epoch trees of depth at most 14, nullifiers that are not yet shown and are neither 0 nor all ones, and a prover that derives its masks as the theorem prescribes, which for our prover rests on tests and inspection (Appendix C). That honest history proofs pass, unless their prover stops, is argued in Section III.5 of [the privacy and liveness proofs](../zero-knowledge/recursive-privacy-liveness.md), given that the programs follow the protocols (Assumption (Lv) there).

The anchor's lag keeps ages from showing when an epoch turns. With no lag, anchors would move to epoch $f+1$ as soon as $f$ closed. A wallet with older notes would then have to wait for its gaps in the new tree, or show the old epoch, while one that spent only newer notes could show the new epoch at once. With the lag, every payment in the first 511 blocks of $f+1$ is proved for epoch $f$, which needs no gap in $T_f$. That includes spends of notes born in those blocks, for which condition 9 below asks nothing. So the epoch that a payment shows depends only on its anchor's height, as long as wallets can get their gaps within those 10.6 hours.

Someone has to keep the old blocks, and here that falls to unpaid archives. A wallet finds its gaps by streaming all bodies, which is 72 GB per year of chain at one payment per second, or by lattice-based private information retrieval (PIR) with cached proofs. The design also has a keyless sync service, whose hash links we assume collision-free as well. It saves little (Appendix D6), and whether it learns nothing is open.

## Action statement, one for each group

The *action statement* collects all of this. Primes mark the contents of the previous descriptor. The bit $\mathsf{new}$ says that this group starts a new $\rho$, and $\mathsf{shown}$ that it opens $\rho$ to an input.

**Public:** $\mathsf{anchor}$; $e$; bits $\mathsf{first},\mathsf{last}$; $`D_{j-1}`$ (indices mod $c$) and $D_j$; $`u=H_{\mathsf{in}}(\mathsf{id})`$ (0 if $\mathsf{id}=0$); $v^{\mathsf{bal}}$ (0 unless first); $\mathsf{fee}$ and $`\mathsf{cm}_{\mathsf{chg}}`$ (0 unless last); and for each slot $`(\mathsf{on},\mathsf{tg}_0,\mathsf{tg}_1)`$, all zero if the slot is unused. Validators derive all but the anchor from the body.

**Witness:** $\mathsf{rt},\mathsf{hist},\mathsf{span}$; $`(\mathsf{rk}',B',\rho',\sigma',p',e'_{\mathrm{max}})`$; $`\gamma,\rho,\tau,g,e_{\mathrm{max}}`$; bits $\mathsf{new},\mathsf{shown}$; $`k_{\mathsf{chg}},w,\mathsf{feemax}`$; and for each slot its kind and $v,\mathsf{ak},\theta$. A spend adds $\mathsf{nk},\psi,\mathsf{rcm}$, a path and its gaps. An output adds $k,s$.

1. **Anchor.** $`\mathsf{anchor}=H_{\mathsf{anchor}}(e,\mathsf{rt},\mathsf{hist},\mathsf{span})`$.
2. **Link.** The primed tuple opens $`D_{j-1}`$.
3. **Descriptor.** $D_j$ is computed from the witness, with $\alpha_i=0$ on unused slots, $`\alpha_{\mathsf{fee}}=0`$ unless last, $p=(\mathsf{new}\vee p')\wedge\neg\mathsf{shown}$, and $\sigma=\sigma'+\mathsf{net}-v^{\mathsf{bal}}-\mathsf{last}\cdot w$ mod $2^{64}$, where $\mathsf{net}$ is spends less outputs over used slots.
4. **Nonce source.** $\mathsf{first}\Rightarrow\mathsf{new}$; $\mathsf{new}\Rightarrow p'=0$; $\neg\mathsf{new}\Rightarrow\rho=\rho'$. If $\mathsf{shown}$, then $`\rho=H_{\mathsf{rho}}(\tau,g)`$, where $g$ is either the $\mathsf{cm}$ of a used spend of this group or $u\ne 0$.
5. **Ranges.** Every $v\le\mathsf{MAX}$; $\mathsf{fee}\le\mathsf{feemax}\le w\le\mathsf{MAX}$; $`e\le e_{\mathrm{max}}`$.
6. **Fee change.** If last, $`\mathsf{cm}_{\mathsf{chg}}=H_{\mathsf{cm}}(k_{\mathsf{chg}},D_j,w-\mathsf{fee})`$, so its $\psi$ is $D_j$.
7. **Pairs.** A used spend shows $`(\mathsf{nf}_e,\mathsf{nf}_{e+1})`$, for the note computed from that slot's $\mathsf{ak}$. A used output shows $(\mathsf{cm},\psi)$, with $`\psi=H_{\mathsf{pad}}(\rho,s)`$.
8. **Inclusion.** Each used spend's path leads from $\mathsf{cm}$ to $\mathsf{rt}$. Its upper bits give the block $h$, and $`e_{\mathsf{incl}}=\lfloor h/E\rfloor`$.
9. **Past exclusion.** For each used spend and $`f\in[e_{\mathsf{incl}},e)`$, $`\mathsf{nf}_f`$ is absent from epoch $f$ under $\mathsf{hist}$.

The witness holds $\mathsf{pak}=(\mathsf{ak},\mathsf{nk})$ for each spend, but never $\mathsf{avk}$. So a wallet can hire out this proof without naming its account. The hired prover does see the whole group. It can link addresses that are spent together, to each other and to a transparent input, and it can find the bundle that made each spent note. Corollary A2 of [the privacy proofs](../zero-knowledge/recursive-privacy-liveness.md) argues that the account stays hidden, in a model with a random oracle, ideal proofs, fresh randomness, no malicious member and no account key shown. That model's memos are public, and our devices do not sign such memos.

## Authorization

With curves, as in Sapling and Orchard, each action shows a shifted key $\mathsf{rk}=\mathsf{ak}+[\alpha]\mathcal{G}$ and a public signature under it, made before or after proving. A hash-based key cannot be shifted, so we hide both key and signature, and check them in a second statement on each descriptor. Tachyon's documentation also considers signatures inside proofs, and Zexe ([Bowe et al.](https://eprint.iacr.org/2018/962)) separates authorizing a transaction from proving it.

An account's policy is a threshold $t$ and a tree of up to 16 keys, with depth $d$ and root $\mathsf{root}$. A position in the tree is a *seat*, and the constant $\mathsf{alg}$ names the signature scheme. A signature covers the txid and a range of groups, from $\mathsf{lo}$ up to $\mathsf{hi}$. The *authorization statement* opens only the left half of the descriptor.

**Public:** $D_j$, $j$, txid and $`D_{j-1}`$.

**Witness:** $\mathsf{avk},\gamma,\mathsf{rest},\beta_1,\ldots,\beta_4,\mathsf{lo},\mathsf{hi},t,\mathsf{root},\mathsf{hv}$, and a list of keys, each with a word $\mathsf{tk}$, a path and a signature.

1. $`D_j=H_{\mathsf{desc}}(\mathsf{rk},\mathsf{rest})`$, with $\mathsf{rk}$ computed from $\gamma$ and $`\mathsf{ak}_i=H_{\mathsf{ak}}(\mathsf{avk},\beta_i)`$; and $`\mathsf{lo}\le j<\mathsf{hi}`$.
2. $`\mathsf{avk}=H_{\mathsf{policy}}(t,\mathsf{alg},d,\mathsf{root},\mathsf{hv})`$, where $\mathsf{hv}$, unopened here, hashes $\mathsf{vr}$.
3. Every listed key signed $`H_{\mathsf{msg}}(\mathsf{txid},\mathsf{lo},\mathsf{hi})`$, and $`H_{\mathsf{keyleaf}}(\mathsf{key},\mathsf{tk})`$ has a path to $\mathsf{root}$. The list has at least $\max(t,1)$ keys, the first $t$ at strictly rising positions.

The *token key* $\mathsf{tk}$ and $`D_{j-1}`$ serve only options in Appendix A of [the specification](recursive-design-specification.md).

The device holds nothing but a seed, and does not trust the host. It recomputes every $D_j$, checks the balance and the memo, displays the payment, and signs once. It signs only whole bundles, so $(\mathsf{lo},\mathsf{hi})=(0,c)$.

To see why this protects an owner, follow the hashes from a spent note. The note fixes $\mathsf{pk}$, which fixes $\mathsf{ak}$. The action statement puts that $\mathsf{ak}$ under $\mathsf{rk}$, and the authorization statement must open $\mathsf{rk}$ alike, so it reaches the note's own $\mathsf{avk}$ and its policy. Barring collisions and forgeries, each of $t$ seats of that account either signed a txid that fixes all the descriptors, or holds a lost or malicious key (Theorem 9 of [the recursive ledger](recursive-pruned-ledger.md)). The theorem counts seats, and one device may fill several (Corollary 5(d) there).

Splitting the statements gives each some freedom. The action proof reads no txid or signature, so it can precede approval. The signature reads no anchor, epoch or fee, so it stays good when the payment is proved again at any fee within the cap. It lapses at the public expiry (by default 39 to 46 blocks ahead in the scanning wallet below, and unset in the channel wallet), at the end of epoch $`e_{\mathrm{max}}+1`$, or at a network upgrade, whichever comes first. A $t$-of-16 policy stays hidden inside the proof, and its members need no rounds of interaction to sign.

There are four costs. Whoever proves this statement sees $\mathsf{avk}$, which links all the account's addresses; this is partly our choice of one key per account. A threshold of $t$ signers takes $t$ recursive proving steps, except that two signers take three. To mask how long signing and proving took, our wallets send a payment 45–105 s after its approval. And a shared account is delicate to found. Devices remember nothing, so the only lasting record of who shares it passes through untrusted hosts, where a malicious member can replace it, or withhold it and hold the funds to ransom, unless the members keep duties that nothing enforces. No theorem covers the founding (Appendix I of the specification).

### Choosing the signer

The statement works with any signature scheme that a circuit can verify. We use the *hash signer*, [our own stateless variant](../signing/recursive-hash-signer.md) of the SPHINCS+C of [Kudinov, Hülsing, Ronen and Yogev](https://eprint.iacr.org/2022/778). [Standard ML-DSA-87](../signing/stock-mldsa-proof.md) can take its place, and so can [a lattice key that can be shifted](../keys/either-order-under-recursion.md). This table is for the 81 kB variant, and those three pages have the sources of its figures.

| | Hash signer | ML-DSA-87 | Twice-shifted lattice key |
| --- | --- | --- | --- |
| The device's reply | 29 kB | 7.3 kB | 4.7 kB |
| Device cycles, emulated | [317 million](../../code/signing/recursive-hash-signer/device_wallet.out), with the device's checks | [66 million](../../code/signing/stock-mldsa-proof/device/run.out), with the same checks | [51 million](../../code/shared/shifted-key-device/whole.out), with the device's checks |
| Proving after approval | 0.33 s | [twice as long](../../code/signing/stock-mldsa-proof/cycle/times.out) | none on a fresh anchor, else one step |
| Merging time, relative to the hash signer | 1 | 1.2 for two payments, 1.4–1.5 for many | [2.0 for two payments, 3.4 for 64](../../code/keys/either-order-under-recursion/prototype/times.out) |
| Relayed beside the body | 81 kB | 81 kB | 95 kB |
| Most signers | 16 | 16 | 2 |

The hash signer needs no lattice assumption and less proving than ML-DSA, in return for a longer and slower reply. It is unforgeable for an ideal hash and up to $2^{64}$ signatures per key, a limit that nothing enforces (Theorem B′ of its page). For $2^{30}$ keys that bound gives 152 classical bits, and 75 against quantum attackers whose signing queries are classical. These count, as on that page, the work at which the bound reaches 1. But the messages are 32-byte hashes, whose collisions hold the ledger to about 128 classical bits.

For BLAKE3 itself we have a reduction on paper to several properties of the hash, two of them for maps of our own, given a counting hypothesis that cannot be tested. With each property taken at 128 bits, it gives 124 classical bits for one key and 94 for any of $2^{30}$. The drop is the proof's loss over the keys, and not an attack. The second figure is vacuous past about $2^{77}$ signatures in all (Theorem A′ there).

Like its relatives, our signer is fragile under faults. One fault can make a one-time key sign two values, the attack of [Castelnovi, Martinelli and Prest](https://eprint.iacr.org/2018/102), and [we compute](../../code/signing/recursive-hash-signer/figures.py) that a forgery then takes $2^{63}$ tries in the median case, and $2^{54}$ in one case of a hundred. Faults can also give away the seed. Two valid implementations that sign differently can also reuse one-time keys, so all must agree bit for bit (Appendix C).

The third column restores Tachyon's freedom to [sign and prove in either order](../../goals.md#r6). In essence, the host shifts the public key $\mathbf{b}$ to $\mathbf{b}+A\mathbf{r}$, for a shared matrix $A$ and a bounded $\mathbf{r}$, and proves that the shifted key belongs to the account. (The full scheme shifts twice, first by a short vector and then by a wider one.) That proof needs no approval. The signature then travels in the clear until a merger absorbs it into a proof, and the column prices two such signatures per payment. Given witnesses, ideal hashes and a uniform $A$, forging one reduces to Module-LWE and SelfTargetMSIS, the assumptions behind ML-DSA. In the same model, the public signatures hide their key under Module-LWE, as long as the randomness of the shift and the witness of that proof stay secret. The step to a ledger assumes extraction, and that SHAKE can stand in for the ideal hashes and expand $A$. Both lattice columns also need the circuits for ring arithmetic to be correct, and [the page on the lattice options](recursive-lattice-authority.md) shows how to keep a bug in checking them from creating money. The prototype of the shifted key has both of that page's measures, a split fold and typed outputs. Our circuits for ML-DSA type their outputs but do not split the fold, so there the supply also rests on folding and evaluating the claims about ring arithmetic.

[A hash-based route](../signing/signer-proof-payments.md) to the same freedom has the device make a small proof (Appendix C). [Chapter 3](../../03-keys.md) surveys lattice keys that can be shifted for each action, as Tachyon's are.

## Stamps

A *stamp* is a proof together with what it covers. Tachyon combines stamps by multiplying and dividing polynomials that encode sets, and its proof system, Ragu, folds the proofs and rerandomizes them. Our stamp says something plainer: *every statement in this list holds at this anchor, or at an earlier anchor of the same chain*. Validators hash each bundle's statements to a word, chain the words together and add the anchor. The result is the proof's whole public input.

Each recursive *step* verifies child proofs in its circuit. It may keep, join or open the hashes that they vouch for, or add a statement that it proves itself, and it may do nothing else. That is enough for everything a stranger needs to do.

- **Merge** walks two chains into one sorted chain. It takes [two steps](../../code/shared/recursive-proof/routes.out) for up to 896 bundles, and more beyond that.
- **Cut** drops words from the chain. A block proof can be neither merged nor cut, so nodes keep mergeable proofs for as long as a reorganization is possible.
- **Lift** moves a stamp to a newer anchor, by opening that anchor and following a path from the old one to its $\mathsf{span}$. A lift may cross an epoch boundary, and each bundle keeps its $e$. The old anchor is then hidden, although the default expiry still gives it away.
- **Rerandomize** proves the same list again, in any step that masks its witness.

If the steps' witnesses can be extracted and hold no collision, these moves turn true lists into true lists (Lemmas 8 and 9 of [the recursive ledger](recursive-pruned-ledger.md)).

A merge of two stamps runs in 0.7 s (1.6). Steps with many children are far cheaper per payment: they bring 75 payments into a block proof at 50 ms (76) per payment, plus about 10 ms to check each incoming proof ([the timings](build-timings.md)).

Being able to merge does not mean that merges get used. Under our relay rule a miner saves only proving, since it still fetches and checks every payment's proof, and one cheap rival payment spoils a stranger's whole merge (Appendix D2).

### The proof system

The proof is [a Reed–Solomon and sumcheck argument of our own](../recursion/self-verifying-proof-format.md), over binary fields. Those suit BLAKE3: xor is addition and a rotation only renames bits, so in one compression only the 336 additions modulo $2^{32}$ need products. [Another page](recursive-design-exchanged-parts.md#the-recursion-over-a-prime-field) describes the same recursion with Poseidon2 over a prime field.

Verifying a proof takes two evaluations of its circuit's large matrices, and a step defers them. It takes the two values on trust, and folds the claim that they are right into a 1.3 kB accumulator, whose evaluation point is masked. Validators settle the accumulated claim outside the circuit. A whole check, with this part, takes about 10 ms. Deferring in this way goes back to Halo, by [Bowe, Grigg and Hopwood](https://eprint.iacr.org/2019/1021), and [Bünz, Chiesa, Mishra and Spooner](https://eprint.iacr.org/2020/499) formalize it as accumulation. Fractal, the earlier post-quantum recursion of [Chiesa, Ojha and Spooner](https://eprint.iacr.org/2019/1076), has no curves either, and preprocesses the circuit instead.

A proof of this kind spot-checks a codeword. The farther from the code our analysis can follow a cheating prover, the fewer checks it needs and the shorter it is ([Chapter 6](../../06-short-proofs.md)). We have [sized the same recursion in four ways](../short-proofs/self-verifying-proof-coding.md).

| The analysis reaches | Mergeable proof |
| --- | --- |
| Half the code's distance | 270 kB |
| The cube-root radius (Lemma 4(i) of that page) | 128 kB |
| The Johnson radius | 104 kB |
| Beyond it, by the polynomial-multiplier test (result 1 below) and [a count of bad folding challenges](../short-proofs/folded-tower-openings.md) | 81 kB |

The specification and [the end-to-end argument](recursive-design-end-to-end.md) take the 81 kB variant. The 128 kB variant is the smallest whose coding bound has a proof of a few lines, and it is the one that [our self-contained Lean theorem on the design](recursive-design-theorem.md) treats.

With ideal challenges and true claims about the matrices, each round of either variant has error at most $2^{-132}$, of which 14–21 bits come from *grinding*, a proof of work before a challenge. That error is what fixes the sizes (Appendix D1). It leaves four bits of margin over [profile P1](../../conventions.md#profiles-p1-and-p2), whose 32-byte digests we use. A generic search [needs](../../code/systems/recursive-design/figures.py) about $2^{132}$ classical queries or $2^{66}$ quantum ones for a lucky challenge, and about $2^{128}$ or $2^{85}$ for a collision. The round error describes one proof in an ideal model, and gives no security level for the recursion.

### What a stamp hides

Rerandomizing works because a step's witness is its children. If a masked step is *witness indistinguishable*, meaning that it looks the same whichever valid witness was used, then it forgets where it came from. What it releases depends only on the list and the anchor, provided that its children were checked and no intermediate proof fails. The malleable SNARKs of [Chakraborty et al.](https://eprint.iacr.org/2025/311) have the same aim, that a derived proof should look like a fresh one.

Corollary 10 of [the page on what a step hides](../zero-knowledge/proof-cycle-node-hiding.md) shows this for the 81 kB variant, for a prover with true randomness, under three assumptions on the circuits and provers (Appendix C). That takes 25.7 MB of randomness for each attempt, so our provers expand theirs from a secret seed. Given a fourth assumption on the provers, and that the hash behind the seed is a PRF and resists collisions, they hide computationally, with no concrete bound, and if the system's random bytes repeat, an observer can see which requests were repeated (Theorem 11 there). Proposition B of [the coding page](../short-proofs/self-verifying-proof-coding.md) carries these results to the 128 kB variant, on paper and with the same assumptions made of that variant's circuits and provers.

The technique of [Feige, Lapidot and Shamir](https://doi.org/10.1137/s0097539792230010) turns witness indistinguishability into zero knowledge. The circuits contain a 64-byte constant, and a step accepts any list from a prover who knows a preimage of it: a 32-byte key under which BLAKE3, on a fixed message, outputs the constant. Such a key is the *simulation trapdoor*. Nobody generates such a secret. The constant is public, and a uniformly drawn one almost surely has no preimage at all. A simulator plants one, and nobody notices as long as this use of BLAKE3 is a pseudorandom generator. For a drawn constant this gives computational zero knowledge, up to the same failures (Theorem 12 there). Our circuits do not draw the constant, but derive it from public data with a different hash, SHAKE256, so for them the argument is a heuristic. Whoever found a BLAKE3 preimage could forge any proof, so the ledger's safety assumes that nobody does.

Block proofs are not masked. A miner must rerandomize first, or anyone who holds the proof inside will recognize it, and nothing enforces this.

## Consensus rules

Block $h$, counted from 0, lies in epoch $y=\lfloor h/E\rfloor$. A bundle proved for epoch $e$ can be mined until the last block of the next epoch, $\mathsf{end}(e)=(e+2)E-1$.

1. Every bundle lies in one stamp. Each stamp has bundles and names one $`\mathsf{anchor}_{\ell}`$, with $\ell\le h\le\mathsf{end}(x(\ell))$. Txids rise strictly within a stamp, and so do first txids across stamps. The block has at most $\mathsf{room}$ leaves, a fixed cap.
2. Each bundle has $`1\le n\le n_{\mathrm{max}}`$, $2n+1$ distinct words in its pairs and $`\mathsf{cm}_{\mathsf{chg}}`$, $|v^{\mathsf{bal}}|\le\mathsf{MAX}$, the current branch, expiry 0 or at least $h$, $e\le x(\ell)$ and $h\le\mathsf{end}(e)$.
3. Action by action, $`\mathsf{tg}_0\notin T_e`$ and $`\mathsf{tg}_1\notin T_{e+1}`$; then the word dated $y$ is stored in $T_y$. $`\mathsf{cm}_{\mathsf{chg}}`$ is never stored there.
4. Each stamp proves both statements of every group it covers. The header holds $`\mathsf{anchor}_{h+1}`$ and names the current branch, since otherwise a block with no bundle would be valid on both sides of an upgrade.
5. The transparent rules of Appendix A hold. Transparent coins have SLH-DSA-128f keys (17 kB per spend), ids are used once, notes can be *minted* in the clear, and a counter tracks the total shielded value.

After block $h$, nodes drop $T_f$, and the anchors with $x(\ell)=f$, once $\mathsf{end}(f)\le h$. To undo blocks they keep what they dropped, and any replaced tree words, for as long as a reorganization is possible.

The pruned state accepts exactly what the unpruned rule would (Theorem 4 of [the specification](recursive-design-specification.md)). Thanks to the dates, it holds four of the nine words that a payment publishes. A block's $2^{21}$ bytes of bodies admit about 12 payments per second with the scanning wallet's memos (below). At that rate two epochs [come to](../../code/systems/recursive-design/figures.py) 0.94 GB, against 2.1 GB for all nine words. That is not a cap, since consensus does not require those memos. Blocks full of the channel wallet's 896-byte bodies would store 2.5 GB, and blocks of large bundles without memos, at 72 bytes per action, 7.6 GB. Tree frontiers, anchors, undo data and the transparent state are extra.

## Delivery

A payee still has to learn of a note. Tachyon uses no curves for this: it delivers with ML-KEM, where Sapling and Orchard use Diffie–Hellman to put [many addresses under one key](../../goals.md#r20). Our ledger leaves delivery to wallets, and the specification has two.

The *channel wallet* gives each sender an address and keeps the state of an ML-KEM channel with them, so only a first contact needs a ciphertext. It relies on its files. The *scanning wallet* treats its files as a cache. Every payment to it carries a ciphertext, and it tries to decrypt them all. Both use ML-KEM-1024. The reads in the table come from [our model of daily reads](daily-reads.md), at ten payments per second, although our relay rules stop at 6.7 (Appendices D2 and D6).

| | Channel wallet | Scanning wallet |
| --- | --- | --- |
| [Body with its memo](../../code/systems/recursive-design-specification/bytes.py) | 896 bytes, or 2,464 at a first contact | 2,272 bytes |
| Addresses | fresh for each sender, up to a cap | eight reusable keys, linkable |
| Daily reads | 18–53 MB by padded PIR, with the data for its proofs | 2 GB |
| Restoring from the seed after ten years | 10 GB, or 450 GB if it was dormant | 7 TB |

So a repeat payment between channel wallets takes, with its memo, about what Tachyon's body takes without one. A scanning wallet's takes 2.5 times that, and a third input adds a whole group of 2.1 kB, against 0.2 kB in Tachyon.

The scanning wallet's device checks the memos, so that a malicious host cannot make a payment unreadable to the payee whose address the device displayed, apart from decryption failures (Theorem 10 of [the recursive ledger](recursive-pruned-ledger.md)). The host influences the randomness of encryption, so the average failure rate of FIPS 203 does not directly bound those, and we assume that the host cannot cause one.

But **both wallets can pay twice**, settling one debt with two valid payments. For example, a wallet restored from its seed knows nothing of a payment that is still waiting to be mined. If the user tries again and the wallet picks other notes, both payments are valid. Appendix I of [the specification](recursive-design-specification.md) has further ways that need no malicious host, and [Chapter 10](../../10-wallets.md) takes up the problem.

## What is proved, and where it stops

The arguments above combine into Theorems 1–3 of [the specification](recursive-design-specification.md). [A companion page](recursive-safety-statements.md) gives their exact wording and conventions, and says which clauses Lean proves.

**Ledger safety.** Take a chain that validators accepted from genesis, on which upgrades are trusted and transparent ids are used once. Suppose that we are given witnesses for every stamp. Then either those witnesses, together with the chain, the owners' keys and notes, and the devices' runs, exhibit a hash collision, a preimage of zero or the simulation trapdoor, or the following hold.

- *Supply integrity.* The unspent notes are worth exactly what has publicly entered the shielded pool, less what has publicly left it.
- *Single spending.* No note is spent twice, and the chain shows a mined note's nullifier only if that note is spent.
- *Spend authority.* Unless a signature was forged, each of $t$ seats of a spent note's account signed the spending transaction or holds a lost or malicious key.

Collisions exist, of course, so this constrains an attacker only if someone could efficiently find those witnesses.

**Assumption (extraction).** For every efficient classical attacker there is an efficient extractor that recovers the witnesses beneath accepted proofs, at any depth and including history proofs, except with small probability. It reads the provers' randomness and the signatures that honest devices have given, but has no honest seed and gets no new signature. The hash is real BLAKE3.

A circuit that computes its own challenge hash leaves the random-oracle model, and [Barbara, Chiesa and Guan](https://eprint.iacr.org/2024/728) show that succinct arguments cannot prove calls to the oracle itself. Assuming an extractor for single proofs also falls short. As those authors recall, each extractor may take time polynomial in that of the one before, so the analysis covers only constant depth. So we have no reduction for our assumption and no figure for its strength ([Chapter 7](../../07-recursion.md)). Nor are *efficient* and *small* asymptotic terms, since BLAKE3 has one fixed size. A collision found through the theorems costs the attacker's time, the extractor's, and the time to hash and compare the calls of the validator and of all the chain's witnesses.

The assumption also carries more here than in Tachyon, because sums and signatures are inside the proofs, and that brings it close to the conclusion. What the theorems add is that the rules suffice: pruning, merging and splitting a payment among several proofs leave no gap between true statements and a sound ledger. [The end-to-end page](recursive-design-end-to-end.md) follows the argument through for the 81 kB variant, assuming also that the circuits and code follow the rules, and Appendix D takes the assumption apart clause by clause.

History proofs leave some of their wires uncommitted, which puts them in the class of protocols for which [Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118) attack Fiat–Shamir. Our recursive steps commit to all their wires. We assume that no such attack applies to either, and no theorem here guards against one.

Where we model BLAKE3 as a random oracle, the model has to cover the way it is called. Both variants call it under public keys and counters and read up to 64 bytes from it, and we [assume that such calls act as a random oracle](hash-modes.md). Plain, unkeyed calls can replace most of these (Appendix C).

**Lean.** The [Lean development of the specification](../../lean/shared/recursive-ledger) proves the three guarantees from witnesses of the two statements (`Fam.Ok.ledger`, `Fam.Ok.noBurn`, `Fam.authority_seats`), as well as pruning (`chain_accepts`). A short chain with a deposit, a mint and a payment from a shared account meets the hypotheses, at the specified settings and with BLAKE3 (`account_std`, `ledger_std`). For a spend across epochs, one example uses these settings with a model hash and signatures taken as given (`late_spend`), and another uses BLAKE3 with toy settings (`endQuad_ex`). The ring and the dated words have short proofs of their own [for the base ledger](../../lean/systems/hash-signature-ledger) (`ring_balance_clean`, `spend_window_case`). The rules on this page are a little simpler than Lean's, and Appendix B argues on paper that they match. That the circuits express the rules is proved for Lean's own model of the verifier, given extraction and a mechanical check of the circuit files. The check runs as compiled code, so this link trusts Lean's compiler (Appendix C).

**Privacy** is less complete. Theorem 6 of [the base ledger](hash-signature-ledger.md) gives it up to a stated leak, with ideal proofs, one payer, public memos and a random oracle. Its error is at most $QZ/2^{256}$, where $Z$ counts the honest parties' secrets and hashes and $Q$ all hash answers and other values in play. For telling two matched sequences of payments apart, with accounts, hostile merging and no malicious member, the bound is $2(QZ+Q^2)/2^{256}$. At $Z=2^{40}$ that is $2^{-55}$ for $Q=2^{100}$, and vacuous for $Q=2^{128}$ (Theorem 12(c) of [the recursive ledger](recursive-pruned-ledger.md)).

[The privacy proofs](../zero-knowledge/recursive-privacy-liveness.md) carry the argument further on paper: to accounts, to encrypted memos, and, assuming extraction and hiding, to the 81 kB variant's circuits with a drawn trapdoor constant. The result for encrypted memos gives only indistinguishability, for an abstract KEM, and excludes hired provers, malicious members, cloned or corrupted wallets, and payee keys crafted to repeat ciphertexts. All of these concern model wallets and give no security level, so privacy for the specification's two wallets is open. The same page treats liveness of proving, from assumptions close to its conclusion.

The design also reveals more than the target in Appendix C of [the specification](recursive-design-specification.md). Among other things it shows the order within a pair, anchors, mints, padding, and that one account funds each bundle, and hosts see the account behind all its addresses (Appendix H there). In a symbolic model, refusing bundles with no input is already enough to fail each of [Tachyon's four privacy notions](../../goals.md#r13), as our games word them (Theorem 8(a) there). Nor does the design pass [our game for those notions](../zero-knowledge/privacy-game.md) as it stands. We argue that it does once the attacker is restricted in four ways (counted for encrypted memos, and payments with no expiry or fee cap), in ideal models, for a simplified wallet and single-signer accounts, and with the game's heights shifted by the time that an epoch takes to settle.

Finally, the cap of 500 payments per block is a relay rule, which binds only honest miners. A malicious miner's valid block can take up to 8.7 MB, if the issuance rules fix no more than 4,096 outputs of the coinbase (part 5 of *Wallet and policy*, in Appendix A of the specification).

## Two results behind the proofs

The proof system relies on two results that apply outside ledgers as well, and each is treated on a separate page. The first shortens the proofs of the 81 kB variant and of a *bounded-depth variant* described in Appendix C. That variant and our masked steps also follow the second in how they hash their Merkle leaves, but with seeded randomness, a case that the second result's bound does not cover.

### 1. Polynomial multipliers make a spot check worth more

In a proof of the Ligero type, the prover commits to rows $U_i$ of $n$ values each, which should be the evaluations of polynomials of degree below $k$. The verifier picks random multipliers $z_i$ from a field $K$, receives the combination $g=\sum z_iU_i$ in full, and checks it at a few points.

It is tempting to analyze this by a union bound. On any set of points where some row is not such a polynomial, the combination is one with probability at most $1/|K|$. But there are far too many sets, and each further factor of $1/|K|$ costs another combination of $k$ symbols.

The idea is to let the multipliers be polynomials, as [Frigo and shelat](https://eprint.iacr.org/2026/2481) do in Polygero. Our test concludes less than theirs, and in exchange takes the error far below $1/|K|$. If the multipliers have degree at most $r$, the response grows by only $r$ symbols. But a set of $k+2r+1$ points now puts $r+1$ independent conditions on them, unless the rows there are fractions with a small common denominator. Over a large enough field, one response pays for the whole union bound.

**Result 1 (the polynomial-multiplier test).** Fix the rows, and draw uniform $z_i\in K[X]$ of degree at most $r$. Except with probability $\binom{n}{k+2r+1}|K|^{-(r+1)}$, the following holds. Wherever a polynomial $g$ of degree below $k+r$ equals $\sum z_iU_i$ on $k+2r+1$ points, we have $\Delta U_i=P_i$ on those points, for one $\Delta\ne 0$ of degree at most $r$ and polynomials $P_i$ of degree below $k+r$.

So the rows come out as fractions rather than polynomials, and the protocol around the test has to be sound for those. Three kinds of linear final check are, at the cost of $r$ more points, provided that the rounds before them are sound; the third asks more of those rounds. At rate $k/n=1/557$ and $|K|=2^{64}$, a spot check then earns 8.3 bits, against 4.6 at the Johnson radius, with no conjecture. That figure is for multipliers built from powers of a few random elements, which need $k+3r$ points. It takes $r=105$ at $k=414$ and $n=230{,}685$, so the response is a quarter longer. A large $r$ is needed: at those sizes the bound of result 1 [exceeds 1](../../code/systems/recursive-design/figures.py) up to $r=93$, and first falls below $2^{-128}$ at $r=96$. [The page on the test](../short-proofs/reed-solomon-polynomial-multipliers.md) has the proof, which Lean checks (`basic_uniform_form`, `basic_powers_form`), the list of our protocols that it covers, and the work that it builds on.

### 2. A proof can hide its witness whatever the hash

A hash-based proof is usually shown to be zero knowledge by programming the random oracle. Once a circuit computes the hash, there is nothing to program. For witness indistinguishability, two observations let us do without.

The first is that Fiat–Shamir is just one more verifier. If the prover's messages have the same distribution for every witness at each fixed choice of challenges, then it does not matter how the challenges are chosen. The second deals with what remains, the digests of Merkle leaves that are never opened. Give each leaf a salt much longer than the digest, and mix the salt into the leaf with a random affine map. By leftover hashing, the digest is then nearly independent of the leaf, for any hash that is fixed before the map is drawn.

**Result 2 (hiding for every hash).** Take an interactive oracle proof whose view is distributed independently of the witness at each choice of challenges outside a public set, on which the prover aborts. Any other abort must be public too. Let $h$ have $\mu$-bit digests, and hash each leaf $u$ as

```math
h(u+b+Ms,\ s).
```

Here $s$ is a uniform $\ell$-bit salt, fresh for each leaf. The matrix $M$ and the shift $b$ are uniform and public, $M$ fresh for each attempt and $b$ for each round, and $h$ reads neither them nor the transcript. All provers compute the same functions, down to the order in which they search for a grinding nonce. Then for every $h$, the statistical advantage in telling two witnesses apart, from $Q$ proofs of $N$ leaves and at most $R$ attempts each, is at most $\sqrt{2QRN2^{\mu-\ell}}$. The attacker is unbounded and chooses statements and valid witnesses adaptively, but its requests are classical and it does not see running times. A proof that masks a deferred claim seals the mask in one more leaf, and counts $N+1$.

No oracle appears, so the argument survives recursion: two proofs of one statement look alike, whichever valid children they were made from. The prover needs true randomness, and must mask the point of its deferred claim. It must also check each child against the circuit's own constraints, and the rest of the step must ignore any field that a child's maker chose, or else the maker could mark its proof by making the step fail. [The page on unlinkable re-proofs](../zero-knowledge/unlinkable-reproofs.md) has the proof, with these conditions and one more on the circuit's structure, a form of it in Lean (`wi_game_bound`, and `circuit_wi_rows` for re-proofs), and the method's precedents. The condition on structure is proved for a simple recursive circuit, and tested on a prototype. The result concerns hiding alone, and does not show that the recursion is sound.

## Related pages

**Improving the parts.** Further coding lemmas [shorten both proofs](../short-proofs/shorter-proofs-priced.md). [A signature that proves knowledge of an AES-256 key](../signing/aes-proof-signature.md) takes a quarter of the hash signer's bytes. But its bound for an ideal hash gives 127 classical bits against 152, inside a circuit its security is assumed, and emulated faults give its key. [A stateful wallet](../wallets/stateful-light-wallet.md) has much shorter memos, on paper. It needs two or three servers, and a copied or wiped one can pay twice. The Lean theorems above cover none of these.

**Proving extraction.** If validators record every merge in a log and compute the challenges themselves, no circuit ever queries the oracle, and extraction can be proved at any depth. There are two routes: [a log that shows the tree](../recursion/merging-cutting-proofs.md), which [the logged design](logged-design.md) builds on, and [one that does not](../recursion/blind-log-rewinding.md). Both results are stated for dedicated merge proofs, with ideal oracles, a collision-resistant hash in the circuits and classical attackers, and their extractors are very slow. Their security levels assume a cap on the log, and the first's also assumes that constraints of the size counted can express a real spend (its Assumption P). For zero-knowledge steps, the second assumes the soundness property that it needs and the final proof. The second leaves the tree unnamed only if whoever issues the shared challenges is honest. It only sketches supply integrity and spend authority, leaves the ledger's privacy open, and under it a cloned prover can leak its witness, with any key in it. The verifier loses succinctness, and neither result makes any claim about the recursion that this page uses.

**Limits.** Two asymptotic results, both against attackers with unlimited computation and both vacuous at real sizes, suggest why the prices are what they are. A stateless signature from a random oracle alone [needs many verifier queries](../signing/plain-signature-floors.md). And a random oracle that no circuit calls [can extend a proof, but has trouble merging](../recursion/random-oracle-incremental-proofs.md), given a circuit lower bound. That barrier does not cover merges that prove hash calls, as ours do.

## Appendix A. Encodings, transparent rules, names

### Words and trees

Words, txids included, compare as little-endian integers. A body has exactly $n$ pairs, $c$ descriptors and a memo of fewer than $2^{16}$ words. Txids and statements are hashes of a unique encoding that includes lengths, and tags name the network (Appendix A of [the specification](recursive-design-specification.md), §0, §8 and §17). A stamp with a single bundle uses that bundle's word as it is, without chaining. All sums are in the integers, except the running sum of condition 3.

$`\mathsf{Tree}_{\mathsf{tag}}^{\delta}(l)`$ is the root of a binary Merkle tree of depth $\delta$ on the list $l$, in which empty subtrees are zero. That is, it is 0 if $l$ is empty, and otherwise the first member of $l$ if $\delta=0$. In the remaining case it is $`H_{\mathsf{tag}}`$ of two trees of depth $\delta-1$, one on the first $2^{\delta-1}$ members and one on the rest.

A path lists pairs (bit, sibling) from the leaf up. It steps to $`H_{\mathsf{tag}}(\text{node},\text{sibling})`$ on bit 0, and to $`H_{\mathsf{tag}}(\text{sibling},\text{node})`$ on bit 1. Its bits, lowest first, are the leaf's position.

**Notes.** Each block's leaves form a $`\mathsf{Tree}_{\mathsf{node}}^{d_I}`$, and $\mathsf{rt}$ is $`\mathsf{Tree}_{\mathsf{node}}^{d_H}`$ of the list of these roots, in which an empty block is a member 0. Block $h$ needs $`h+1<2^{d_H}`$. A path has exactly $d_I+d_H$ steps, and its last $d_H$ bits are the block's height.

**Anchors.** Let $R_i$ be $`\mathsf{Tree}_{\mathsf{span}}^{\log_2E+1}`$ of the earlier anchors with $x(\ell)=i$. Then $`\mathsf{span}=H_{\mathsf{span}}(R_{x-1},R_x)`$, and the path in a lift has exactly $\log_2E+2$ steps. Nodes must keep $`R_{x-1}`$ after they drop its anchors. In $`\mathsf{anchor}_0`$ we have $\mathsf{rt}=\mathsf{hist}=\mathsf{span}=0$.

**Keys.** An account's $\mathsf{root}$ is $`\mathsf{Tree}_{\mathsf{member}}^d`$ of its key leaves, and paths have $d$ steps. Our two statements leave the token key $\mathsf{tk}$ free. Only the specification's hash-based option for signing in either order opens it. Devices hash $(\mathsf{lo},\mathsf{hi})$ into $\gamma$ and recompute $\mathsf{hv}$, and a slot without a spend takes a fresh $\beta$. Any authorization statement that a consensus branch admits can open every account, which is why upgrades are trusted.

**Epoch trees.** Sort $T_f$ as $z_1,\ldots,z_m$, put $z_0=0$, and continue the list with all-ones words. A leaf holds four words and shares its last with the next leaf, so that every gap lies within a single leaf. Node $a$ of level $l$ is

```math
N(0,a)=H_{\mathsf{leaf}}(z_{3a},\ldots,z_{3a+3}),\qquad N(l+1,a)=H_{\mathsf{quad}}\big(N(l,4a),\ldots,N(l,4a+3)\big),
```

except that $N(l,a)=0$ whenever $a4^l>m'$, where $m'=\lfloor m/3\rfloor$ is the index of the last leaf. The top nodes are $N(\lambda,0),\ldots,N(\lambda,3)$, for the least $\lambda$ with $`m'<4^{\lambda+1}`$. The chain of records starts from $`\mathsf{hist}_0=0`$. The hashes $`H_{\mathsf{leaf}}`$, $`H_{\mathsf{quad}}`$ and $`H_{\mathsf{rec}}`$ are TurboSHAKE128.

The witness of condition 9 for one spend has a gap for each $`f=e-1,\ldots,e_{\mathsf{incl}}`$ in turn. A gap opens the current record, which is $\mathsf{hist}$ at first, as $`H_{\mathsf{rec}}(\mathsf{prev},f,\text{four words})`$, and passes $\mathsf{prev}$ on to the next gap. It then picks one of the four words and opens it, by $`H_{\mathsf{quad}}`$ to four more words, any number of times, and last by $`H_{\mathsf{leaf}}`$. Two adjacent words of that leaf have $`z<\mathsf{nf}_f<z'`$.

### Parameters

The rules need $E$ to be a power of two, $`\mathsf{lag}+1<E`$ and $`2n_{\mathrm{max}}<\mathsf{room}\le 2^{d_I}`$. These are our values.

| Parameter | Value |
| --- | --- |
| Blocks per epoch, $E$ | 4,096 |
| The anchor's $\mathsf{lag}$, in blocks | 511 |
| Depths of the note tree, $d_I$ and $d_H$ | 25 and 32 |
| Depth of the key tree, $d$ | 4 |
| Most actions per bundle, $`n_{\mathrm{max}}`$ | 4,095 |
| Most leaves per block, $\mathsf{room}$ | $2^{16}$ |
| Largest amount, $\mathsf{MAX}$ | below $2^{51}$ |

### Transparent rules

The shielded pool asks only a few things of the transparent one. A *transparent part* has inputs, outputs and mints. Its inputs have nonzero ids, and their true total is $`v_{\mathsf{in}}`$.

- A mint $(\mathsf{id},k,v)$ is a note made in the clear, with $v\le\mathsf{MAX}$ and $`\psi=H_{\mathsf{mint}}(\mathsf{id})`$. Its $\mathsf{cm}$ is not stored in $T_y$. Mints come last among a block's leaves, in the order of their parts, with the parts of bundles first.
- A part serves at most one bundle, and a bundle's digest and $\mathsf{id}$ must match its part. For a bundle with no part, the digest, $\mathsf{id}$ and $v^{\mathsf{bal}}$ are 0.
- Except in the coinbase, outputs and mints total at most $`v_{\mathsf{in}}+v^{\mathsf{bal}}`$. The coinbase has no input or bundle, and pays out at most the block's issuance, fees and surpluses. A part with no inputs may not mint a note of value zero.
- Inputs sign the txid. A part without a bundle has $v^{\mathsf{bal}}=0$ and signs its own digest. The two kinds of signed message must be kept apart.
- No input id ever recurs, nor does any mint id. An id hashes its transaction, as a Bitcoin outpoint does.
- The counter of shielded value starts at 0. It must cover a block's $\sum(v^{\mathsf{bal}}+\mathsf{fee})$, and it loses that sum before it gains the block's mints.

These rules give a part without a bundle no expiry or branch, so under them alone a retry could pay twice. The specification's transparent pool has both. It also hashes with tagged SHA-256, and refuses zero values. Lean proves that its ids are used only once (`lane_break`), starting from the empty state and given the pool's own checks and the issuance rules, barring a collision or a preimage of zero. That it keeps the two signed messages apart is argued on paper, assuming that no txid equals its own transparent digest (§15.1 there).

The specification's Appendix A covers bytes, size caps, the coinbase, device screens, relay and upgrades. Convention C4 of [the safety statements](recursive-safety-statements.md) lists what a node needs to undo a block.

### Other names

The specification, its companion pages and the Lean code have some names of their own.

| Here | There |
| --- | --- |
| Action statement; authorization statement | V; S |
| $D$; $k$ | $A$; $\kappa$ |
| $p$; $\mathsf{shown}$; $g$ | *owed*; *clear*; the *ground* |
| $T_f$; $`\mathsf{hist}_{f+1}`$ | $F_f$; $c_f$ |
| The recursion; gap | the *cycle*; *read* |
| Group; transparent pool | *cell*; *lane* (in Lean and hash tags) |
| Bounded-depth variant; scanning wallet; channel wallet | A; B; C |

## Appendix B. The short rules and the full ones

Lean's theorems are about the statements $V$ and $S$ and the consensus rules in Appendix A of [the specification](recursive-design-specification.md), §10 to §15. Read with the names above, conditions 1 to 3 and 5 to 8, the first three clauses of condition 4, lifts, and authorization conditions 1 and 2 are the same checks there. Three things differ, because the full form has a fixed shape that suits a circuit. It marks the input behind $\rho$ by a bit $\mathsf{byCm}$ on a slot, or by a bit $\mathsf{byU}$, which needs the public bit $\mathsf{hasU}$ for $\mathsf{id}\ne 0$. It pools a group's gaps in $K$ *reads* of one depth $\Lambda$ (its $D$), which reach the spends through $m\ge 4$ *ports*. A read has bits that say whether it is live, goes on from the read before ($\mathsf{go}$), feeds port $i$ ($`\mathsf{out}_i`$) or skips a level ($\mathsf{pass}$). And it has exactly $r$ signature checks. Labels in square brackets name its checks. Apart from these, it has a slot for *virtual actions*, valueless actions for later use, which is empty at genesis.

**Proposition (the two forms agree).** Take the parameters of Appendix A, no virtual actions, and $r=2^d$.

- (a) Let $`e\le 2^{24}`$. A witness of the action statement with at most $K$ gaps, each opening at most $\Lambda$ times by $`H_{\mathsf{quad}}`$, gives a witness of $V$ on the same public values. A witness of the authorization statement gives one of $S$ under the quorum of §15. The new witnesses have the same notes, keys, amounts and signed messages.
- (b) Conversely, a witness of $S$ under that quorum is one of the authorization statement. A witness of $V$ whose $\mathsf{hist}$ is the chain's $`\mathsf{hist}_e`$ gives one of the action statement, unless its calls and the validator's hold a collision or a preimage of zero.

*Proof.* (a) Fill the fields that a slot's kind does not use with zeros, which no check reads. If $\mathsf{shown}$ is 0, set no bit. If $g$ is the $\mathsf{cm}$ of a used spend, set $\mathsf{byCm}$ at one such slot. Otherwise $g=u\ne 0$, so $\mathsf{id}\ne 0$ and $\mathsf{hasU}$ is set, and we set $\mathsf{byU}$. In each case $\mathsf{clear}=\mathsf{shown}$, so the descriptors are the same, and [rho], [clr], [clrU] and [hasU] hold.

The birth epoch $b$ is read from the same bits of the path as $`e_{\mathsf{incl}}`$. For a used spend in slot $i$ with $`b<e`$, let port $i$ be in use, with the spend's key and $\mathsf{lo}=b$, and let slot $i$ pick it alone. Lay its gaps on consecutive live reads, with $\mathsf{go}$ set on all but the first and $`\mathsf{out}_i`$ on the last. The read for epoch $f$ takes $f$ and 0 for the record's fields $\mathsf{lo}$ and $\mathsf{fmt}$, since $`H_{\mathsf{rec}}(\mathsf{prev},f,Q)`$ is the specification's $`H_{\mathsf{record}}(\mathsf{prev},f,f,0,Q)`$. If a gap opens $\lambda\le\Lambda$ times by $`H_{\mathsf{quad}}`$, its read copies the top four words upward, with $\mathsf{pass}$ set at the levels above $\lambda$. All other reads and ports are zero. Then [gapAt], [gapIn], [gapLo] and [gapHi] are the gap's own equations, [19] holds since $`f<e`$, and the remaining checks of §13 hold by the layout.

The first $t$ listed keys have strictly rising positions below $2^d$, so $t\le r$. Keep the first $\max(t,1)$ keys and repeat the last of them, up to $r$ in all.

(b) The $r$ checks of $S$ are a list of at least $\max(t,1)$ keys, by [60], and [58] and [59] are condition 3. For $V$, put $\mathsf{shown}=\mathsf{clear}$. If $\mathsf{byU}$ is set then $\mathsf{id}\ne 0$, so $u\ne 0$ unless it is a preimage of zero. A used spend with $`b<e`$ picks a port in use, with its key and $\mathsf{lo}\le b$. Some live read feeds that port, and the bits $\mathsf{go}$ lead back from it to a read that opens $`\mathsf{hist}_e`$, through live reads on the same key. Without a collision each record opens as the validator made it, and $`\mathsf{hist}_0=0`$ does not open. So these reads have $f=e-1,e-2,\ldots$ down to the port's $\mathsf{lo}$, each with $\mathsf{lo}=f$ and $\mathsf{fmt}=0$. Keep the first $e-b$, and drop the levels that have $\mathsf{pass}$ set. What is left are gaps. ∎

**The theorems carry over.** Rules 1 to 4, with Appendix A, make the tests in steps 1 to 4 of §12, apart from its limits on bytes. Of step 5, the theorems use only that ids never recur and that the block's mints are those listed, which rule 5 supplies. An anchor is *held* there exactly when rule 1 admits it. Theorems 1 to 3 of the specification hold however large $K$ and $\Lambda$ are (`stdFour_dials`), and their hypothesis in Lean (`Fam.Ok`) reads neither the limits on bytes nor the caps [85] on stamps and groups. So take a chain that these rules accept, with witnesses for its statements, and choose $K$ and $\Lambda$ above what those witnesses use. Rule 2 gives $`e\le x(\ell)<2^{20}`$ for every bundle. By (a) every group has witnesses in the full form, and ledger safety follows. The full form also hashes the fields and reads that (a) fills with zeros. Those calls are computed from the given witnesses, so a collision among them is still one that the witnesses exhibit.

In the other direction, take a chain that is witnessed in the full form, under the quorum and the fixed parameters of Appendix A, with one anchor per stamp and no virtual actions. Up to a collision, each witness of $V$ opens an anchor of the chain after its lifts, as in the proof of Theorem 1(b) there. So its $\mathsf{hist}$ is $`\mathsf{hist}_e`$, and by (b) the statements on this page have witnesses too.

The specification writes the nullifier as $`H_{\mathsf{nf}}(\mathsf{mk},0,e)`$, and splits it in two so that reads can share the first half. Its theorems count a nullifier as one call.

**Tests.** [A small model](../../code/systems/recursive-design/) has both forms, the two maps, lifts, epoch trees and the consensus rules, at toy parameters and with ideal proofs and signatures. It accepts 659 random honest bundles on twelve chains, and the 922 groups in them map to the full form and back. Of 55,320 witnesses with one field changed, those that still pass one form pass the other after the map. It refuses 37 attacks, each of which succeeds once one check is switched off. One of these is easy to overlook: numbers must be unsigned, or outputs of $+5$ and $-5$ pass the range check and create money. The model leaves out the device, merging, cutting and the size caps.

## Appendix C. Further limits

### From bytes to ledger

The ledger theorems start from witnesses of the two statements, but a validator sees only the bytes of a block. For the 81 kB variant, Lean follows the whole way from those bytes (Theorem 5(c) of [the specification](recursive-design-specification.md); `rec_chainP`). It takes four hypotheses. Witnesses can be extracted, through a collision-free list of the provers' hash calls, from each step, every history proof and every proof of the sync service. The descent from a proof to its children ends. Each fold of deferred claims is sound. And the circuit files pass a mechanical check.

The conclusion is about public events. Chiefly, barring a collision, a preimage of zero or the simulation trapdoor, an honest note in the tree is backed by the pool while unspent, is spent at most once, and is signed for when it is, apart from forged or lost keys. The theorem makes no claim about a single bundle's balance, non-malleability or liveness. In it, supply integrity also rests on five circuits that serve the sync service and the *cache*, the steps with which a wallet proves a note's absence ahead of time.

The theorem is for keyed hash calls and for Lean's own verifier, against which [our Rust verifier](../../code/shared/recursive-proof/) is [tested](../../code/systems/recursive-machine-checks/agree.out). It covers one test network with the specification's transparent pool, and one line of blocks from genesis, at constant issuance and without upgrades. Its blocks hold a digest of each block proof, which the validator fetches. At that network's parameters, which have a lag of 511 and up to 16 signers as on this page, all four hypotheses [are met](../../code/systems/recursive-machine-checks/instance.out) on a chain that uses the 16 circuits, with the hash calls of honest provers in place of an extractor's and no device's run listed. The test runs as compiled code, so the verdict trusts Lean's compiler (Section 3 of [the page on these checks](recursive-machine-checks.md)).

The theorem also holds for the 128 kB variant (Section 6 of [the coding page](../short-proofs/self-verifying-proof-coding.md)), where [the same test passes](../../code/systems/recursive-machine-checks/instance-cube-root.out). For that variant there is also [a self-contained statement](recursive-design-theorem.md) (`ReadStatement.mainClaim`). It too is for keyed calls, and it leaves out the transparent pool. It assumes extraction and *true folds*, meaning that the deferred claims about the matrices are true in every accepted fold beneath an accepted proof.

### Plain calls

Our proofs call BLAKE3 under public keys in two ways. They read 64 bytes to draw spot checks, and within history proofs and the sync service's proofs. They read 32 bytes in Merkle trees. [Gunsing](https://eprint.iacr.org/2022/283) analyzes BLAKE3 over an ideal cipher, and we apply that analysis only to unkeyed calls. To stay closer to it, [a variant](../short-proofs/plain-hash-calls.md) uses whole, unkeyed calls and reads 32 bytes from each.

This costs no bytes, and mostly changes [the times](../../code/short-proofs/plain-hash-calls/prover/times.out) by a few percent. The real cost is room in circuits, since checking a history proof takes 27% more hash calls. In the 81 kB variant a cache step covers only a quarter as many epochs, and the bounded-depth variant's verifier no longer fits.

For one proof with true claims about the matrices, checked outside any circuit, our count of round errors then gives extraction at 127.9 bits, with no bound on the extractor's time. That figure models the hash as a random function independent of all circuits, and it is 127.1 bits on an ideal cipher. Our circuits do compute that hash, and a proof checked inside a circuit gains nothing.

The Lean theorems on bytes and the mechanical checks do not carry over to plain calls, and neither does our evidence for the hiding assumptions below. Plain calls also bring assumptions of their own, such as that two calls on the simulation trapdoor look uniform. And a few uses stay on our own modes, among them part of the nullifier's derivation and one long read in the signer (row 7 of [the page on hash modes](hash-modes.md)).

### Hiding

Hiding depends on three assumptions: the circuits never access a mask, they have the stated shape, and they accept the honest values of provers that compute as specified. With seeded randomness a fourth is needed: a listed set of inputs determines a prover's attempts. Our evidence for them is tests, inspection and [a proved check of the circuit files](../../lean/zero-knowledge/proof-cycle-node-hiding/circuit-files/), run as compiled code.

Under the first three, and with true randomness, one step of the 81 kB variant on checked children hides which valid witness it used, up to an advantage below $2^{-116}$. The bound grows with the square root of the number of steps, as in result 2, so over $2^{40}$ steps it is below $2^{-96}$. This is Theorem 9 of [the page on what a step hides](../zero-knowledge/proof-cycle-node-hiding.md), which Lean proves for a model of the protocol and classical attackers. Lean takes the three assumptions as hypotheses, and only toy circuits are shown to meet them in that form. For the prototype's circuits, the check of the files replaces the hypotheses on circuits.

The bound ignores timing, which leaks (Section 10 there). A host must release after a delay that does not depend on its work. A process that keeps the work of checking a proof until it folds that proof must serve only one trust domain, since whoever shares the process can learn by timing which proof was folded, whatever the delay. The bound also ignores failures of provers below the last step. The challenges on which each of these provers aborts are counted on [the page about honest-prover failures](honest-prover-completeness.md). The history prover keeps its tables in static memory, so two history provers that share a process can return incorrect proofs, and [our prover](../../code/shared/recursive-proof/inner/src/prove.rs) makes all inner proofs on one thread.

### Faults in our signers

Two implementations of the hash signer can both be valid, and yet search differently for the counters in its one-time signatures. They then reuse one-time keys. If both sign the same messages and the signatures are seen, [we compute](../signing/recursive-hash-signer.md) that the median key keeps under 58 bits after one message, and 43.4 after $2^{32}$.

A device can check its work and refuse to answer after a fault. But the refusal then tells an attacker whether the fault had an effect, as in the statistical ineffective-fault attacks of [Dobraunig et al.](https://eprint.iacr.org/2018/071) On the emulator, 256 such faults, one in each approved run, [give the hash signer's seed](../signing/recursive-hash-signer.md#other-faults). The firmware around a signer is a target too, since it holds the seed while it draws the screen and waits for approval. In ours, [one skipped instruction or flipped bit](../../code/signing/recursive-hash-signer/device_faults.out) can send out words of the seed. The pages on [our smaller SPHINCS+C variant](../signing/stateless-hash-signer.md) and on [a guarded firmware for our AES signer](../signing/aes-signature-residue-tail.md) inject such faults on an emulated core. Our theorems assume devices without faults.

### Other signers and other shapes

**A device that proves.** On [this route](../signing/signer-proof-payments.md) the device signs by making a small proof of two hash calls, whose unforgeability we assume. That proof travels with every payment, adds 11.6 kB in the 81 kB variant, and makes merging dearer. The freedom that it buys is limited to single signers, begins once the txid is fixed, and by default lasts 33–40 blocks.

**Standard SLH-DSA-128f** [also runs inside the proof](recursive-design-exchanged-parts.md). Its signature takes 17 kB against our 29 kB, with 16-byte hashes where ours has 24, and proving after approval [takes](../../code/systems/recursive-design-exchanged-parts/slh-recursion/times.out) 1.05 s (1.6), about three (two) times as long. Hiding carries over under hypotheses that we assume of these circuits, but the prover's time depends on the signature.

**The bounded-depth variant** of [the specification](recursive-design-specification.md) replaces the recursion with three fixed layers: history proofs, the two statements, and the block proof. A payment relays 158 kB of proofs, on keyed calls. Strangers can make block proofs, but cannot merge. Fixing the depth does not remove the assumption of extraction. These proofs leave wires uncommitted, and our sketch of the passage from one layer to the next assumes nearly its conclusion.

### Wallets

The specification's hosts check proof of work and anchors, but no proof or signature, so the notes that they credit rest on honest mining. Both wallets can pay twice after losing their state, and part of that difficulty belongs to the ledger. Take a single signer, let nobody whom its wallet can ask recall a lost payment, and count a debt as paid when its payment is mined. To pay exactly once, the wallet must either outwait the lost payment, or have a transaction mined, no later than its retry, that can be linked to it. This is the link-or-wait theorem of [the page on paying once](../wallets/paying-once.md).

An approval signs no anchor, so nothing ties it to one fork. One could put a block hash in the signed data and have nodes check it, much as in Bitcoin's BIP 115. That would need no change to the circuits, but it would date the approval, and a deeper fork would void it. The same page treats a hidden form of this idea, which adds conditions to the action statement. With it, a scanning wallet that follows that page's rules, gives every payment a short expiry, waits after every start, validates the chain and lists its mined payments never pays a debt twice to one address, even after losing its state. That takes the premises of ledger safety, accounts with no co-signers, one honest host that is never cloned, a bound on how much shorter its view of the chain can be at a restart, and a user who counts the listed payments against the debts.

## Appendix D. The extraction assumption by clause, and notes on the figures

To say that witnesses can be extracted is to assume several things at once. Here are seven clauses, with what it would cost to narrow each.

1. **Any depth.** An efficient extractor, reading all provers' randomness since genesis, can descend from a proof to its children, and the descent ends. We need this because merges, lifts, rerandomizing and caches all add depth. The evidence is [a conditional proof](../recursion/proof-cycle-twins.md) for relatives of our recursion that are not succinct. [Capping the depth](../recursion/bounded-depth-merging.md) ensures that the descent ends, although extraction remains a heuristic. It gives up cuts, lifts, rerandomizing and caches, and six pairs of stamps in ten, at uniform lengths, can no longer merge.
2. **One proof.** Our own proof system is extractable. Our theorems about it are in ideal models, so they are only evidence. The 128 kB variant rests that evidence on a simpler coding bound than the 81 kB one (D1), for 47 kB more and over twice the time. The assumption itself is the same.
3. **The challenge hash.** Real BLAKE3, [called as we call it](hash-modes.md), acts as a random oracle. Plain calls make this more conventional for most uses, with the losses of Appendix C.
4. **Sums and signatures.** Both are checked inside proofs, so the extractor must work while honest devices sign, without their seeds or any new signature. That is a real condition: [Fiore and Nitulescu](https://eprint.iacr.org/2016/112) show that extraction fails beside some signature schemes. We also rely on a signer of our own, with its unenforced limit of $2^{64}$ signatures. Choosing SLH-DSA at genesis would make the signer standard, at the cost of more circuits and on an argument that is partly a sketch. The clause and the limit would stay.
5. **Old epochs.** [History proofs](../short-proofs/recursive-inner-proofs.md) are extractable although they leave their Keccak rounds uncommitted. This assumes that no attack like that of [Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118) applies. The clause extends to the five circuits for the cache and the sync service. A history proof could commit to those rounds, at a cost in proving time, but no theorem says that committing first is enough.
6. **The simulation trapdoor.** Nobody finds a preimage of our hashed constant. Privacy needs, in addition, a second instance of extraction and the assumptions on hiding. A uniformly drawn constant has a preimage with probability at most $2^{-256}$, but whoever does the drawing could plant one. The bounded-depth variant needs no trapdoor, and cannot merge. On paper, [privacy can be had without one](../zero-knowledge/ideal-real-privacy-lifting.md) by a simulator that searches for collisions, if 256-bit PRFs withstand $2^{151}$ to $2^{186}$ classical queries, for $2^{30}$ proofs and according to what else is assumed. That argument is for a simplified wallet on another ledger, and assumes extraction, hiding and completeness of our proofs, and that honest wallets find their witnesses.
7. **Circuits.** The circuits and code follow the rules: the code runs repeatably, and nothing that should be bound is left unbound. [The self-contained Lean theorem](recursive-design-theorem.md) narrows this for the 128 kB variant on keyed calls, given witnesses and true folds, since its validator runs a mechanical check of the circuit files itself. A node that runs that validator still trusts Lean's compiler. In taking every accepted fold as true, it assumes more than [the end-to-end page](recursive-design-end-to-end.md), which treats the 81 kB variant.

So several clauses can be made plainer, by separate changes that mostly bring assumptions of their own. Sums and signatures stay inside the proofs, and the trapdoor stays as long as we merge. None of the changes proves extraction, gives a security level, or guards against attacks on Fiat–Shamir.

### D1. Sizing

The count that gives each round an error of $2^{-132}$ is our own, as are the masks and the proofs that chain the rounds together.

The 128 kB variant rests on the cube-root bound, Lemma 4(i) of [the coding page](../short-proofs/self-verifying-proof-coding.md), which counts the bad folding challenges, and on Theorem A there, which turns that count into the error of each round. The 81 kB variant needs result 1, and [a count of bad folding challenges](../short-proofs/folded-tower-openings.md) up to the Johnson radius, a range that [Dao, Kominers and Thaler](https://eprint.iacr.org/2026/2056) also treat. Applying only published coding bounds, in the way that Section 6 of the page with that count describes, we compute 31–43 bits per round for the variant's last levels by unique decoding, or 38–43 with those authors' bound, against 132. A finer argument of ours on top of that bound gives 44–47. These are weaker guarantees for the same protocol.

### D2. Relay

Merging is what lets payments fit. If each came with its own block proof, 2 MB [would hold](../../code/systems/recursive-design/figures.py) 33 (18) payments without memos, against about 280 in Tachyon. A block may have up to 32 stamps, but its $2^{21}$ bytes for proofs hold only 19 in the 128 kB variant.

Under the relay rule of Appendix G of [the specification](recursive-design-specification.md), a node takes a stranger's stamp only over payments that it already holds and would mine next. So a miner still fetches and checks every payment's proof, and what a merge saves it is proving. At the cap of 500 payments per block, where each costs less than at 75, proving them all [takes](build-timings.md) 12 s (22) of the block's 75, so the saving is at most a sixth (three tenths) of a core. A stamp must also match its bodies exactly. An attacker who has a payment in it sends a rival that spends the same note, at twice the least fee, and the stamp is useless until someone cuts it. And nobody pays the mergers.

The trouble lies in the relay rule rather than in the proofs, which allow any payment to be dropped. [A page on relaying merged proofs](../wallets/merged-proof-relay.md) tries this rule and two others on a simulated network, and all three fail. Finding a good rule, or showing that none exists, is open.

### D3. Proving

[The timings](build-timings.md) give each step, and the cost of starting a prover. The table above is for one that is already running.

The action proof cannot always be made ahead. One made before approval serves as long as its anchor and fee stand. A raised fee or a lost anchor needs a new one, and then a new step for the signature, though no new approval. A delegated payment is proved wholly after approval. The specification's wallet program asks for a proof only once a payment is signed, so proving early falls to the host's code around it (Appendix F there).

### D4. Devices

[We compute](../../code/systems/recursive-design/figures.py) the device's seconds from the mean of its cycles on an emulated Cortex-M4 (Appendix F of the specification). We assume 64 MHz and flash with no wait states, and add a margin of 12%, which gives 5.6 s. Slow flash takes 1.6 times as long, which gives 8.8 s. Time on the cable is extra.

### D5. Bytes

With memos of equal length, the break-even is the block proof's extra bytes, about 42 kB (90), divided by what a payment saves. That is 0.6 kB: Tachyon's body and the txid that its stamp lists, less our body. [The count](../../code/systems/recursive-design-specification/bytes.py) gives 70 (150) payments per block, or about 105 (220) if they have one input, since our group is padded. If both sides fold the change into the fee's note, [it gives](../wallets/file-keeping-wallet.md) 90 (190). Smaller proofs or bodies in Tachyon would move the break-even later.

The memos need not be equal, since their sizes are our own choices. With a short memo a Tachyon body takes 1.0 kB, against 896 bytes for the channel wallet. On so slim a lead we would need some 290 (610) payments per block, and almost nothing is left of the lead once we count the channel wallet's *state posts*, the backups that it writes to the chain, at 138 bytes per payment.

Padding also eats into what validators save by storing one word per action. With its groups padded to full, a payment with one input stores 4 words and one with three stores 8. Unpadded payments of those shapes publish 7 and 11.

### D6. Reads, old notes, restoring

At ten payments per second, [we estimate](daily-reads.md) that the channel wallet reads 11 MB per day, or 18 MB with its reads padded. That counts the data for its proofs. If it keeps a year's worth of change notes from fees, the padded figure rises to 53 MB. For a like comparison, leave out the data for proofs. It then reads 16 MB padded, against 11 MB for a *baseline wallet*, which runs Tachyon's delivery flow on the same ledger.

The sync service serves only the channel wallet. When that wallet wakes from a long sleep, most of what it fetches is headers, memos and paths rather than gaps, so the service, which takes up to eight notes, saves [at best 6–9% of the bytes](../../code/systems/recursive-design-specification/channel_costs.py). With [circuits that can extend and merge proofs of absence](../sets/absence-proof-merging.md), we compute 8–10%. Nearly all of that comes from showing the service expired nullifiers in place of reading privately.

To restore from its seed, the scanning wallet rereads the chain, which grows by 717 GB per year at this rate. On a ten-year chain the channel wallet reads 1.7 GB of state posts, if its latest is two weeks old, and about 8 GB more. Of those 8 GB, 6.3 GB are headers, which a checkpoint might spare it. If it lay dormant for the ten years, it has to search about 430 GB of posts ([the costs of syncing](../sets/absence-proof-merging.md)).
