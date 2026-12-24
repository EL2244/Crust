# The thin ledger: about 110 bytes per payment

Every validator downloads every payment. [Tachyon](../../01-tachyon.md), Zcash's proposed next protocol, lightens that load by merging the payments' proofs, and [we count 775 bytes](../../code/shared/tachyon-sizes) for a merged payment with two inputs, a payee and change. If signatures and sums are checked inside the proof as well, how little has to remain?

Here we design a hash-based ledger of hidden accounts, on which a payment is one debit, one credit and one 256-bit word that can later be pruned. Together they take about 110 bytes, or 80 after pruning. We specify the rules and prove, under the assumptions given below, that they protect the supply and the owners' funds, and what they hide. A wallet's proof takes a quarter to a third of a second on one core.

## Debits that cannot be left out

The owner of an account can show that they can afford a payment by adding up their credits and debits inside a proof. Nobody gains by leaving out a credit. The difficulty is to stop them from leaving out a debit, on a ledger that does not say whose debits are whose.

So we give each debit a place where it has to go. Time is divided into *epochs* of 3.6 days. An account has a *slot* $(e,n)$ for each epoch $e$ and counter $n$, and each slot has a *tag*, a pseudorandom string derived from the account's keys. To make its debit number $n$ during epoch $e$, the account *files* a *record* under the tag of $(e,n)$. The record holds the amount, encrypted. Validators refuse a tag that they have already seen in that epoch.

Before it may file, the account must *walk* to that slot from its first one. If there is a record under the current slot's tag (a *hit*), it decrypts the amount, adds it to its debits and moves to the next counter. If the epoch has closed without that tag (a *miss*), it moves to the next epoch. Suppose that Alice opened her account in epoch 5 and has received 100. She paid 30 in epoch 5, and 20 in the current epoch, 7. Ignoring fees, her walk is this:

| Slot | Under its tag | Debits so far | Next slot |
|-|-|-|-|
| $(5,0)$ | a record of 30 | 30 | $(5,1)$ |
| $(5,1)$ | nothing, and the epoch is closed | 30 | $(6,1)$ |
| $(6,1)$ | nothing, and the epoch is closed | 30 | $(7,1)$ |
| $(7,1)$ | a record of 20 | 50 | $(7,2)$ |
| $(7,2)$ | nothing yet | 50 | none |

She can now pay up to 50, at $(7,2)$. She never has a choice of step, so she cannot go around a debit. Nor can she stop early with only 30 counted, because epochs 5 and 6 are closed and the tag of $(7,1)$ is taken.

The walk never asks who filed a record. If Bob's record lands under a tag on Alice's walk, she decrypts it to some amount and is charged that. Such a *foreign record* hurts Alice, but it cannot create money. So the supply is safe with tags of any width, and the width only has to protect accounts from one another. Tags also depend on a *beacon*, a block hash fixed shortly before each epoch. To attack an account that exists by then, one has to match a tag that is already determined, which is much harder than finding any two tags that agree. Our tags are *full*, of 256 bits. Against classical attackers alone, *short* tags of 152 or 160 bits would do, and would save 13 or 12 bytes.

Walking from the start for every payment would be slow, so a wallet saves its progress as a *fact*: "my walk reaches $(7,2)$ with debits of at most 50, and my credits are at least 100". The ledger only grows, so a true fact stays true. An old balance would have to be revoked, but an old fact merely leaves more to walk. Each payment publishes a commitment to its new fact, the *state word*, for the next payment to start from. Since a wallet can rebuild its fact by walking again, validators may prune that word.

Last, one more proof, the *seal*, sits above the merged wallet proofs and shows that their public statements reduce to the thin records in the block. It keeps some details off the chain, such as which recent ledger state each wallet used. In bytes its gain is modest, about 4.5 per payment by our estimate, for three to five more levels of recursion. Against classical attackers it could do more. A credit is mostly a 256-bit word like the state word, and the seal's key lets us halve both, if we also rely on the random-oracle heuristic for supply integrity (Section I).

The walk has several close relatives. In Intmax2, by [Rybakken et al.](https://eprint.iacr.org/2023/1082), a balance proof may leave out credits but must include every debit, and the chain lists each block's senders in the clear so that none is omitted. Our tags do the same job with the senders hidden. [Goldberg et al.](https://eprint.iacr.org/2026/474) keep a hidden write-once chain on the credit side, so that payees on Starknet can find their *notes*, or shielded coins. Daix-Moreux and Zhang, in [PlasmaFold](https://eprint.iacr.org/2025/1300) and [PlasmaBlind](https://eprint.iacr.org/2026/634), count debits with a nonce so that a balance proof cannot omit them. [Bowe and Miers](https://eprint.iacr.org/2025/2031) prove absence epoch by epoch for each note, as our misses do for an account.

## What we prove

The first three results take the witness of each accepted proof as given.

- **No value is created** (Theorem 2). At any tag width, the balances that accounts can open add up to no more than the shielded pool holds, unless the attacker finds a hash collision.
- **Only approved spends are charged** (Theorem 3). A record on an honest account's walk matches something that its owner approved, unless the attacker finds a collision, forges a signature or lands a foreign record.
- **Foreign records are hard to make** (Section F). With full tags, one yields a collision, whenever the account was made. With $\tau$-bit tags and a random oracle, $q$ queries make one with probability at most $qT/2^{\tau}+2q^2/2^{256}$, if the targets are $T$ slots per epoch in accounts fixed before the beacon (Theorem 5).
- **Recursive proofs can stand in for the witnesses** (Theorem 4), with losses that only add up from level to level. This assumes that the circuits are correct and that the checks which merges defer are combined soundly. Nobody may find a collision, or a hash preimage of the public constant zero, which would let its finder forge wallet proofs (B.6). It also assumes the random-oracle heuristic: each level stays sound when its oracle is replaced by the hash that circuits compute. That comes close to assuming the level's conclusion (Section E).
- **Statements hide the rest** (Theorem 6). A wallet's statements and proofs reveal nothing beyond a stated list of leaks, to an attacker who holds none of the account's keys and files the account's entries unchanged or not at all. This assumes that the keyed uses of the hash are pseudorandom against non-uniform attackers, that the circuits accept every witness of either branch, that wallet proofs use the proof system's hiding shapes, with fresh true randomness for each attempt, and that such a preimage of zero exists. Headers and memos need a further assumption on delivery, and the theorem does not say that a block proof hides what sealers see (Section I).

Lean proves the accounting behind Theorem 2. Theorems 2, 3 and 6 and the bound for full tags also hold against quantum attackers whose requests to the game, such as those for signatures, are classical. Theorems 4 and 5 cover classical attackers. Theorem 4 is needed even by a validator that checks every wallet proof, so against quantum attackers we show supply integrity and spend authority only given witnesses.

Under short tags, Grover's search would nominally find a foreign record in $2^{57}$ to $2^{63.6}$ steps, depending on how many slots count as targets. With no limit on depth, that is below the $2^{64}$ quantum queries that the other parameters are sized for, which is why we take full tags. Our bound on spend authority still falls short of $2^{64}$, because inside a circuit the quantum bound for [the signature that we price](../signing/ladder-hypertree-signatures.md) reaches 1 at $2^{62.4}$ queries (B.2).

## What it costs

We [compute](../../code/systems/thin-ledger/sizes.py) these bytes for a payment with one payee and no memo. An account needs no change output.

| Payments per second | In a new block | With its share of the block proof | After pruning |
|-|-|-|-|
| 100 | 111.4 | 118–120 | 79.7 |
| 50,000 | 112.3 | 112.3 | 80.3 |

One *block proof*, of 52–67 kB, covers a block's payments. The recursion that we specify gives 67 kB. The lower ends of the ranges here, 118, 182 and 811 bytes, are for one more level that shrinks it to 52 kB (Section H). The proof system, like the way payees learn of payments, is taken from [the registry design](registry-specification.md), another of our hash-based ledgers, but with the delivery header shrunk from 16 bytes to 9 or 10. Paying someone for the first time also calls for an ML-KEM handshake: 1.0–1.8 kB in total, depending on the parameter set, and a wait of 10 to 17 blocks. Should 3% of payments carry one, the 79.7 bytes grow to 110–134.

Only a busy ledger is thin, because the block proof must be split among a block's payments. Including its part of that proof, a payment occupies 182–202 bytes at ten payments per second, near the load behind our figure of 775 for Tachyon. Drop the rate to one per second and the size climbs to 811–1,010, compared with 992 for Tachyon.

The walk supplies only the last part of the saving. With the same seal and tags, we count about 142 bytes for a ledger of notes and nullifiers, against our 111.4. An account with an evolving identifier and state takes 116, none of which can be pruned (Section H).

Validators hold the current epoch's tags, the *window*. That is 0.98 GB or 492 GB at the table's two loads, before compression, and early in an epoch they also hold 0.1 GB or 46 GB of prefixes from the one before. By comparison, a ledger of notes that [holds two epochs of commitments and nullifiers](../sets/healing-exposed-nullifiers.md), at an estimated 0.3 kB per payment, needs about 18 GB or 9 TB.

Around 1,900 BLAKE3 compressions are checked in a wallet's proof, and signatures account for two thirds of them. Payments with one and two outputs share one size of circuit. With [our circuits](../../code/systems/thin-ledger/circuits), proving takes 0.23 s or 0.33 s at the two loads, and the proof is 89 or 87 kB. The times are for a prover that expands a seed, and drawing the true randomness of Theorem 6 in advance takes 1.5 s or 2.6 s more (Section H). These are not the only costs to a wallet.

- Spends come one at a time, 10 to 17 blocks apart, unless value was reserved in advance.
- A wallet that has been idle for over 50 days needs extra proofs to catch up. We estimate that this affects 18% of spends if the mean gap between them is 30 days. A wallet also needs such proofs if it never fetches the Merkle path of its state word in the 3.6 days before pruning.
- A foreign record can wipe out an account for good. With short tags, someone who knows the keys and can choose the account after seeing the beacon finds one by a birthday search, in $2^{76}$ or $2^{80}$ trials. So jointly chosen accounts would wait up to two epochs before their first spend.
- A wallet's files are [not quite a cache](../../goals.md#r39). A restore needs each account's first epoch as well as the seed, and the way it finds its credits is a sketch. Restores, long idling and rollbacks can all show to an observer (Section I).

## A. The kernel

The reason that an account cannot overspend has nothing to do with hashes, so we first prove it without them. The walk becomes a partial function that takes each slot to the next, along a *link* whose weight is the amount charged.

One feature remains to be added. So that it can make several payments at once, an account may reserve *vouchers*: a record can declare $k$ *child slots*, each good for one payment of at most $B$ before the epoch ends. If Alice's record of 20 had reserved four vouchers of 5, its final weight would be somewhere between 20 and 40. Once she has used one voucher to pay 3, it is between 23 and 38, and if the epoch then closes it is exactly 23. So a link has a lower weight that can only rise and an upper weight that can only fall. We will show that what an account has spent stays under the lower weight of some path whose upper weight stays under its credits.

**Definition (view).** Fix a set of *slots*, a set of *links* and a genesis slot $s_0$. A *view* is $v=(\mathsf{nx},\mathsf{lo},\mathsf{up},\mathsf{cr})$. Here $\mathsf{nx}$ is a partial function from slots to pairs (slot, link), the weights $\mathsf{lo}\le\mathsf{up}$ are functions from links to natural numbers, and the credit total $\mathsf{cr}$ is a natural number. A *path* of $v$ from $s$ to $s'$ is the list of links met by applying $\mathsf{nx}$ finitely often from $s$, ending at $s'$. Weights add along a list. A path is *maximal* if $\mathsf{nx}$ is undefined at its end.

**Definition (growth).** We write $v\le v'$ if $\mathsf{nx}'$ extends $\mathsf{nx}$, $\mathsf{lo}\le\mathsf{lo}'$, $\mathsf{up}'\le\mathsf{up}$ and $\mathsf{cr}\le\mathsf{cr}'$. Growth is transitive, and a path of $v$ is a path of $v'$.

**Definition (history).** A history is a sequence of pairs $(v,\mathsf{out})$, where $\mathsf{out}$ is the total spent and starts at 0. Each step goes from $(v,\mathsf{out})$ to $(v',\mathsf{out}+o)$ with $v\le v'$, and is of one of three kinds.

- *Idle* (the ledger grows and the account spends nothing): $o=0$.
- *Extend* (it spends at the end of its walk): $l$ is a maximal path of $v$ from $s_0$ to $s$, $\mathsf{nx}'(s)=(s',x)$, $o\le\mathsf{lo}'(x)$ and $\mathsf{up}'(l)+\mathsf{up}'(x)\le\mathsf{cr}'$.
- *Raise* (it spends a voucher): $l$ is a path of $v$ from $s_0$ that contains the link $x$, $\mathsf{lo}(x)+o\le\mathsf{lo}'(x)$ and $\mathsf{up}'(l)\le\mathsf{cr}'$.

The results of this section are [proved in Lean](../../lean/systems/thin-ledger), under the names given with each.

**Lemma 1 (paths do not fork; `Path.cmp`, `end_unique`).** Of two paths of one view from one slot, one is a prefix of the other. If a maximal path from that slot exists, it is unique, and every path from the slot is a prefix of it.

*Proof.* Induct on the shorter length. An empty path is a prefix of any other. Two non-empty paths begin with the same value of the function $\mathsf{nx}$, so what remains of them again starts at one slot. A maximal path cannot be a proper prefix of another path, since $\mathsf{nx}$ would then be defined at its end. So every path is a prefix of it, and two maximal paths are equal. ∎

Lean states the first sentence of the lemma (`Path.cmp`) and, of the second, only that maximal paths from one slot have the same end (`end_unique`).

**Theorem 1 (kernel; `kernel`).** At every point of a history, (a) $\mathsf{out}\le\mathsf{cr}$, and (b) $\mathsf{out}\le\mathsf{lo}(l)$ for the maximal path $l$ from $s_0$, if it exists.

*Proof.* We keep the invariant that some path $m$ from $s_0$ has

```math
\mathsf{out}\le\mathsf{lo}(m)\le\mathsf{up}(m)\le\mathsf{cr}.
```

It gives (a) at once, and (b) because $m$ is a prefix of the maximal path. The middle inequality holds in every view. At the start, the empty path will do.

After an Idle step the same $m$ serves: it is a path of $v'$, with $\mathsf{out}\le\mathsf{lo}(m)\le\mathsf{lo}'(m)$ and $\mathsf{up}'(m)\le\mathsf{up}(m)\le\mathsf{cr}\le\mathsf{cr}'$.

After an Extend take $`l\,x`$, which is a path of $v'$. The rule checks its upper weight. By Lemma 1, $m$ is a prefix of $l$, so $`\mathsf{out}+o\le\mathsf{lo}(l)+\mathsf{lo}'(x)\le\mathsf{lo}'(l\,x)`$.

After a Raise take the longer of $m$ and $l$, and call it $m'$. It has both as prefixes, so it contains $x$, and $\mathsf{lo}'(m')\ge\mathsf{lo}(m')+o\ge\mathsf{lo}(m)+o\ge\mathsf{out}+o$. If $m'=l$, the rule gives $\mathsf{up}'(m')\le\mathsf{cr}'$. If $m'=m$, the argument for Idle does. ∎

The path in a Raise need not be maximal, so a voucher can be spent without knowing of any later debit. Vouchers are also the only way, under these rules, to spend more than once from one snapshot of the ledger.

**Proposition 2 (concurrency inside these rules; `one_extend`, `raises_le`).** Take steps of one history that come after a view $v$ and whose paths $l$ are all paths of $v$. At most one of them is an Extend. The Raises on a link $x$ total at most $`\mathsf{up}_v(x)-\mathsf{lo}_v(x)`$.

*Proof.* The path of such an Extend is maximal in $v$ or in a later view, and hence in $v$. By Lemma 1 all of these paths have the same end $s$, and after the first Extend $\mathsf{nx}(s)$ is defined forever. Each Raise on $x$ increases $\mathsf{lo}(x)$ by at least its $o$, and no step lowers it. So if $v'$ is the last view, the total is at most $`\mathsf{lo}'(x)-\mathsf{lo}_v(x)\le\mathsf{up}'(x)-\mathsf{lo}_v(x)\le\mathsf{up}_v(x)-\mathsf{lo}_v(x)`$. ∎

This limit belongs to a single chain of slots. A ledger of notes escapes it by giving each owner, in effect, many chains.

## B. The construction

A payment passes through several hands. A *device* holds the seed and signs what its user approves. An untrusted *host* makes the wallet proof. The proofs of many payments are merged, a *sealer* proves the seal over them, and a miner puts the result in a block.

From here on, a pair such as 152 [160] gives a value for 100 payments per second and then, in brackets, for 50,000, with a block every 75 seconds. Digests and keys have 256 bits, as in [our profile P1](../../conventions.md), which is sized for about $2^{64}$ quantum queries. The exception is the signature scheme priced in Section H, whose labels and roots have 128 bits. Tags are full unless we say otherwise, and where short tags change a layout we give it. The ledger has one asset, which is issued as transparent (public) coins and then moved into the shielded pool.

### B.1 Hashes and trees

We write $`h_{\mathsf{t}}(k;m)`$ for one BLAKE3 compression with a tweak $\mathsf{t}$, a 32-byte key $k$, a 64-byte block $m$ and a 32-byte output. One evaluation proved in a circuit is a *hash call*. Every use below has its own tweak, named by its subscript.

Longer inputs go through a chain $`H_{\mathsf{d}}(x)`$, which starts from a constant key and absorbs the zero-padded blocks of $x$ under the tweaks $(\mathsf{d},i,\text{last})$, where $i$ is the block number. The length of $x$ is fixed by the domain $\mathsf{d}$ or by block 0. Outside circuits we also use personalized BLAKE2b-256, written $\mathrm{B}2$. We write $`[z]_r`$ for the first $r$ bits of $z$, and put $`\mathsf{nil}=h_{\mathsf{nil}}(0;0)`$.

A *collision* is a pair of different inputs (tweak, key, block) of $h$ with one output, or a collision of $\mathrm{B}2$. The attacker may choose the key, so for $h$ we need free-start collision resistance. $\mathrm{Adv}^{CR}$ is the probability that the stated reduction outputs a collision.

One compression takes in three digests, so most of our Merkle trees are *ternary*, with a fixed depth and nodes $`h_{\mathsf{t},j}(c_0;c_1\Vert c_2)`$ at height $j$. A path gives the siblings and the base-3 digits of a position. Integers are range-checked, and sums are 64-bit values with overflow and underflow rejected.

**Lemma 3 (hashes bind).** (a) Two evaluations of chains with $`H_{\mathsf{d}}(x)=H_{\mathsf{d}'}(x')`$ and $(\mathsf{d},x)\ne(\mathsf{d}',x')$ give a collision, and so do equal outputs of calls under different tweaks. (b) If a path hashes a leaf's content at position $\pi$ up to the root of a tree that validators computed, then their tree has that content at $\pi$, or the path gives a collision.

*Proof.* (a) Compare the last calls. If their inputs differ, they collide. Otherwise the domain, block number and block agree, and the keys are equal outputs of the previous calls, so we repeat the argument back to block 0. If no collision appears, the padded strings agree, the domain or block 0 fixes one length, and $x=x'$. (b) Descend from the root. At each height the path and the validators' tree each give an input for the same output. The inputs collide or are equal, and in that case the digit selects the same child in both. ∎

In the proofs from here on, "equal" means "equal, or we have found a collision". Both evaluations are always at hand: in a witness, in the attacker's openings, in the challenger's log or in the ledger's own data.

### B.2 Constants, keys and slots

An epoch has $E=4096$ blocks, and $e(t)$ is the epoch of block $t$. The beacon $\beta_e$ is the hash of block $eE-256$. A height below 0 is read as 0, and block 0 holds no payments (rule V2 in B.9). Sixteen epochs make an *interval*, $I(e)=\lfloor e/16\rfloor$.

The tag length is $\tau$ bits: 256 for full tags and 152 [160] for short ones. All values are less than $2^{51}$. A fee is one of 64 multiples of a unit, which lets it be encoded in six bits. Level $4s+m$, where $`m<4`$, denotes the multiple $`\varphi_{4s+m}=m`$ if $s=0$ and $(4+m)2^{s-1}$ otherwise; every such multiple is below $2^{17}$. Each epoch is assigned a *fee unit* $`0<\mathsf{un}_e<2^{34}`$, which is fixed by height $eE-256$.

**Accounts.** An account is $`a=H_{\mathsf{acct}}(kr,\mathsf{pol},e_0)`$, where $e_0$ is its first epoch. It has a key $nk_I$ for each interval $`I<729`$. Intervals are counted from block 0, so these keys cover the ledger's first 11,664 epochs, or 113 years, whatever $e_0$ is. The value $kr$ is the root of the account's *key tree*, a ternary tree of depth 6 over the values $`H_{\mathsf{nk}}(nk_I)`$. The policy $`\mathsf{pol}=H_{\mathsf{pol}}(ak_1,ak_2)`$ commits to the signature keys of two co-signers, which are equal for a single signer. An address is $`pk=H_{\mathsf{pk}}(d,a)`$, with a diversifier $d$. An account is paid with a note of value $v$, whose commitment is $`cm=H_{\mathsf{cm}}(v,rcm,pk)`$.

A wallet takes $nk_I$ as leaf $I$ of a GGM tree, whose root is a hash, keyed by the view seed, of (network, parameter set, $e_0$) and the account index. It derives each of its own keys $ak$ from (spend seed, network, parameter set, signature scheme id, index, $e_0$), so no two accounts share one. It derives $d$, the commitment randomness $r$, the $rcm$ of notes to itself, and salts from the seed, under labels that contain $a$. The $rcm$ of a note on a channel comes from the channel's key (B.3). These are rules for wallets, and no soundness proof uses them.

**Slots.** A *main slot* is $s=(e,n)$ and a *child slot* is $s=(e,n,c)$ with $`c<64`$; their encodings are distinct. The *nonce* of a slot is what remains without the epoch, $n$ or $(n,c)$. A slot's tag, and the pad that encrypts its amount, come from a key for the epoch that mixes in the beacon:

```math
\kappa_I=H_{\mathsf{k}}(nk_I,a),\qquad mk_e=h_{\mathsf{mk}}(\kappa_{I(e)};\beta_e\Vert e),
```

```math
\mathsf{tag}_a(s)=[h_{\mathsf{tag}}(mk_e;s)]_{\tau},\qquad\mathsf{pad}_a(s,\nu)=[h_{\mathsf{pad}}(mk_e;s\Vert\nu)]_{48}.
```

Here $\nu$ is a 32-bit digest of public data in the payment (B.3).

The 48-bit plaintext $pt$ holds an amount $`D<2^{51}`$, as a 36-bit mantissa and a 4-bit exponent. Then come one bit reserved for a second asset, two bits for the number of vouchers $`k\in\{0,4,16,64\}`$, and five bits $j$ for their budget $B=2^{j+13}$. Every 48-bit string decodes, so the walk can read a foreign record too. Amounts above $2^{36}$ base units are rounded up, and the excess, under $2^{-35}D$, stays in the pool.

**Signatures.** Copies of a wallet and repeated approvals sign several messages for one nonce. So the signature scheme must be stateless, with a budget that covers all of the account's approvals, and $\mathrm{Adv}^{SIG}$ is the forgery advantage under this requirement. Section H prices [ladder hypertree signatures](../signing/ladder-hypertree-signatures.md), which need no counter and have a forgery bound for $2^{30}$ keys at $2^{64}$ messages each. Inside a circuit, that bound rests on hash properties specific to the scheme, and even for random functions it has an additive term of $2^{-79.2}$. That term grows as the square of the number of keys. At 50,000 payments per second Section H estimates $2^{36.9}$ active accounts, and at one key each the term is about $2^{-65.4}$. Against quantum queries, the bound for random functions stays below 1 only up to $2^{62.4}$ queries, at either count.

### B.3 Parts, units and batches

What a block holds for an ordinary payment is one *part*. It consists of the debit's record, a delivery header and a *credit word* $f$ for the payee, and the state word $g$. The general format adds further outputs, transparent coins, and payments that stand or fall together.

**Parts.** A part has $`\omega\in\{1,2,8,32\}`$ outputs and one of two modes: a *pay* part spends from an account, and a *fund* part brings transparent coins into the pool. Its *layout* is $\mathsf{lay}=(\mathsf{first},\mathsf{last},\mathsf{fund},\mathsf{ext},\mathsf{bk},\omega,w)$. The first five fields are flags. The last is the number $w\le 511$ of *work statements* that precede the part, which prove stretches of a walk too long for one proof (B.6). Its *body* holds the following, and absent fields count as zero.

- For pay: the record $\mathsf{rec}=(\mathsf{tag},y,\mathsf{lv})$, with a 48-bit ciphertext $y$ and a fee level $`\mathsf{lv}<64`$, and the state word $g$. If $\mathsf{bk}=1$ there is also a string $\mathsf{back}$ of 48 [56] bits, which serves spends early in an epoch (B.6).
- For fund: two digests $\mathsf{eff}$ and $\gamma$, which the transparent inputs sign.
- If $\mathsf{ext}=1$: the value $\mathsf{pub}$ that leaves the pool as transparent coins, negative if it enters, and data $X$ for transparent inputs and outputs.
- In every part: $\omega$ *credits* $`(\mathsf{hdr}_o,f_o)`$, each a delivery header and a credit word, and any memos.

Headers and memos are opaque to the ledger. We allow 9 [10] bytes for a header delivered on channels as set out in Section 10 of [the registry design](registry-specification.md). The header carries a detection tag of 32 [40] bits, derived by payer and payee from their channel key and a counter, and the value in the 40-bit amount format, encrypted with a pad from the output key that the channel gives at that counter. The note's $rcm$ comes from that output key too, as in the registry design. There are no check bits, as the payee recomputes the credit word. For that, the payer must give the note a value that the format holds exactly. Any tag a payee watches runs into a false match in one epoch out of 140 [72]. The header native to the registry design is 16 bytes long and would add some 7 [6] bytes to each payment.

The small fields cost a single byte in the common case. It holds the three low bits of the fee level, $\omega$, a *memo class* for the memos' length, and an extension bit. Two extension bytes, with four flags, the three high fee bits and $w$, are sent exactly if they differ from the default.

Circuits see the opaque data only as a digest. Validators compute

```math
\mathsf{bd}=\mathrm{B}2(\text{shape},\text{headers},\text{memos},\mathsf{pub},X),\qquad\nu=[\mathsf{bd}]_{32},
```

where the *shape* is (mode, $\omega$, memo class, $\mathsf{ext}$), and $X$ is taken with its input amounts and without its signatures.

**Units and batches.** Parts that take effect together form a *unit*: a run of consecutive parts from one with $\mathsf{first}=1$ to the next with $\mathsf{last}=1$, with no other such flag inside. A *batch* is a list of units, together with a *grid height* $\bar{b}$ (a block height that is a multiple of 8), a key $\sigma$ and a root $\rho_g$ for its state words. All parts of a unit share $\mathsf{bk}$, and a batch lists the units with and without that flag separately. A *sealed* batch comes with a proof of the seal. A block may also have one small *open* batch, for which validators run the seal themselves (B.9).

The seal reads a batch in steps that we call *seal slots*. A part takes $w+1+\lfloor\omega/2\rfloor$ of them: one for each work statement, one for its *head*, and continuation slots that take its further outputs two at a time. So the layouts fix the index $i$ of each part's head, the index $ci$ of its first credit, and the batch's number $N_s$ of seal slots.

Credit words and state words are commitments $z$, hashed with their place in the batch and kept at the full 256 bits:

```math
\mathsf{W}_{\sigma}(\mathsf{kind},i,z)=h_{\mathsf{w}}(\sigma;\mathsf{kind}\Vert i\Vert z),\qquad\mathsf{kind}\in\{f,g\}.
```

**The batch digest.** Validators reduce a batch to one digest $\Theta$, which is what the seal's proof must match. First, each part has a digest $u$, a chain of calls. Two calls, with the mode in their tweak, absorb $\mathsf{pub}$, $\mathsf{bd}$, $f_0$ and either $\mathsf{rec}$ and $\mathsf{back}$ (for pay) or $\mathsf{eff}$ and $\gamma$ (for fund). To make room, the first call carries data in its key as well as its block. One more call follows for each pair of further credit words. Then, over all parts $j$ and with $\mathsf{epd}$ and $\mathsf{AH}$ from B.4,

```math
\theta_0=\mathsf{nil},\qquad\theta_j=h_{\theta}(\theta_{j-1};\mathsf{lay}_j\Vert u_j),\qquad\Theta=H_{\Theta}(\mathsf{epd},\mathsf{AH},N_s,\sigma,\theta,\rho_g),
```

where $\theta$ is the last $\theta_j$.

Two batches may hold records with the same tag, and only one can be filed. To spare the other batch from being sealed again, the miner may *cut* the unit in conflict, which then has no effect (rule V1). A cut part is sent as (index, $\mathsf{lay}$, $u$) and its $g$, which is enough to compute $\Theta$.

### B.4 Ledger structures

Validators compute everything in this subsection outside the circuit. The map $R_e$ takes each tag filed in epoch $e$ to its *entry* $(y,\mathsf{lv},\nu)$. The rest lets a wallet prove that something is on the ledger, or that it is not.

**Presence.** Each batch has four trees.

- The *debit tree*, of depth 9, has two entries (tag, $y$, $\mathsf{lv}$, $\nu$, filed bit) to a leaf. With short tags it has three to a leaf and depth 8. Each part has one entry. The filed bit is 1 for an uncut pay part, and the entries of other parts and empty places are all zero.
- The *credit tree*, of depth 8, has six words to a leaf, hashed as two triples and one joining call. Empty places and the credits of cut parts are 0.
- The *$`g`$ tree*, with root $\rho_g$, has the same shape and holds a list $g[0..]$ indexed by seal slot. Its layout follows the seal's proofs, which cover 54 seal slots each and merge eight at a time (B.8). Seal slot $54\pi+r$ lies in subtree $`\pi<512`$ of depth 2, and each base-8 digit of $\pi$ uses eight of the nine places of two ternary levels. The ninth holds the constant for all-zero words.
- The *mask tree* assigns one bit to each place of the $g$ tree, set to 1 if and only if that place belongs to the head of an uncut pay part. A subtree of 54 places occupies a 64-bit word, a leaf is nine words, and the four levels above mirror those of the $g$ tree. The bits under a ninth place are 0, so no Load passes through one. A cut leaves the part's state word in the $g$ tree, hence the mask.

Their roots make the batch node $`h_{\mathsf{b}}(\sigma;h_{\mathsf{b}'}(\text{debit};\text{credit}\Vert\text{mask})\Vert\rho_g)`$.

The *forest* gathers all batch nodes under one root. From the bottom, it has a block tier of depth 4 [6], an epoch tier of depth 8, the epoch leaf $`h_{\mathsf{e}}(\beta_e;\text{root}\Vert\mathsf{un}_e\Vert e)`$, and a top tier of depth 13. Unused batch and epoch places hold $\mathsf{nil}$. A forest path thus yields $\sigma$, $e$, $\beta_e$ and $`\mathsf{un}_e`$. For a credit it also yields the *position* $p$, an integer that the path's digits determine and that increases strictly with (epoch, block, batch, index) in lexicographic order.

**Absence.** Once epoch $e$ has closed, its tags are sorted into a list $0=k_0,k_1,\ldots$, padded with $2^{\tau}-1$. The *epoch tree* $K_e$ is a ternary tree of depth 16 [22] over this list. Leaf $i$ holds $`k_{mi},\ldots,k_{mi+m}`$, where $m=2$. (Short tags allow $m=4$ [3] and depth 15 [21].) Consecutive leaves overlap in one value, so any two neighbors in the list share a leaf, and one path shows that nothing lies between them.

The *directory* lists the epoch trees, in a ternary tree of depth 9. Its leaf $e$ is $\mathsf{nil}$ until height $(e+1)E+16$, which leaves validators 16 blocks to build $K_e$. From then on it is the chain of seven calls $`h_{\mathsf{dir},r,e'}(\text{previous};\text{root of }K_{e'}\Vert\beta_{e'})`$ for $r=0,\ldots,6$, where $e'=e-6+r$. The chain starts from $\mathsf{nil}$, and for $`e'<0`$ the block is zero and the tweak has $e'+2^{16}$. So one directory path serves seven consecutive epochs, and each epoch's number is read from its tweak.

**Anchors.** A wallet proves against an *anchor*, a digest of the ledger after the block at some grid height $b$:

```math
an_b=H_{\mathsf{an}}(b,\text{forest root},\text{directory root}).
```

A batch may use the last 729 anchors up to its height $\bar{b}$. The value $\mathsf{AH}$ is the root of the ternary tree of depth 6 over them, with the first anchor repeated if there are fewer. The current epoch's constants form the *epoch digest* $`\mathsf{epd}=H_{\mathsf{ep}}(\text{branch},e,\beta_e,\beta_{e-1},\mathsf{un}_e)`$, where the *branch* names the network, the profile and the set of consensus rules.

### B.5 Facts and their rules

An account $a$ *reads* an entry $(y,\mathsf{lv},\nu)$ at a slot $s$ of epoch $e$ by decoding $`y\oplus\mathsf{pad}_a(s,\nu)`$ to $(D,k,B)$ and adding the fee: $`\mathsf{cost}=D+\varphi_{\mathsf{lv}}\mathsf{un}_e`$.

A *fact* is a tuple

```math
F=(a;\ \mathsf{from},\mathsf{fr},\mathsf{hold},\mathsf{D};\ p_0,p_1,\mathsf{C}),
```

with commitment $`st=H_{\mathsf{st}}(r,H_{\mathsf{F}}(F))`$. Its *walk half* $(\mathsf{from},\mathsf{fr},\mathsf{hold},\mathsf{D})$ says that walking from the main slot $\mathsf{from}$ to the main slot $\mathsf{fr}$, the frontier, charges at most $\mathsf{D}$. (This total is set in sans serif, unlike the amount $D$ of one record.) Its *credit half* $(p_0,p_1,\mathsf{C})$ says that the account's notes at positions in $[p_0,p_1)$ are worth at least $\mathsf{C}$.

Vouchers are charged in full when the walk passes the record that reserves them, and what they did not use is refunded later, one child at a time. The $\mathsf{hold}$ keeps track of this for one record. It is either empty or $(e,n,k,B,c_0)$, which says that the record at $(e,n)$ reserved $k$ vouchers of $B$ and that the first $c_0$ have been settled.

A wallet proof opens $a$ and its anchor, and gives a path to $kr$ for each $nk_I$ that it uses. It then applies these rules to facts of $a$.

- *Init* makes an empty fact: $\mathsf{from}=\mathsf{fr}$, $p_0=p_1$, an empty hold and $\mathsf{D}=\mathsf{C}=0$.
- *Load* opens a commitment $st$ to a fact of $a$ that was proved before. Either a word of a $g$ tree with mask bit 1 equals $`\mathsf{W}_{\sigma}(g,i,st)`$, or a nonzero credit word equals $`\mathsf{W}_{\sigma}(f,i,st)`$, with $\sigma$ given by the forest path to that word. The index $i$ is not checked, since the word itself binds it (Section D). Or else $st=\mathsf{port}\ne 0$, where the *port* is the commitment handed on, off chain, by the preceding work statement.
- *Hit* applies if $\mathsf{fr}=(e,n)$ and a forest path shows a filed entry of epoch $e$ with tag $`\mathsf{tag}_a(e,n)`$, which $a$ reads as $(\mathsf{cost},k,B)$. Set $\mathsf{fr}=(e,n+1)$ and add $\mathsf{cost}+kB$ to $\mathsf{D}$. Keep the hold, or set it to $(e,n,k,B,0)$.
- *Miss* applies if $\mathsf{fr}=(e,n)$, a directory path gives $\beta_e$ and the root of $K_e$, and a leaf of $K_e$ has adjacent keys $`k_i<\mathsf{tag}_a(e,n)<k_{i+1}`$. Set $\mathsf{fr}=(e+1,n)$.
- *Settle* applies if $\mathsf{hold}=(e,n,k,B,c_0)$ with $`c_0<k`$, in two cases. If a filed entry of epoch $e$ has tag $`\mathsf{tag}_a(e,n,c_0)`$, read its $\mathsf{cost}$ and subtract $B-\min(B,\mathsf{cost})$ from $\mathsf{D}$. If that tag is absent from $K_e$, as in Miss, subtract $B$. In both cases, add 1 to $c_0$.
- *Claim* applies if a nonzero credit word at a position $p\ge p_1$ equals $`\mathsf{W}_{\sigma}(f,i,cm)`$, with $\sigma$ and $i$ as in Load, where $cm$ opens to $(v,rcm,pk)$ and $pk$ opens to $(d,a)$. Add $v$ to $\mathsf{C}$ and set $p_1=p+1$. Positions only increase, so no note is counted twice, and notes need no nullifiers.
- *Join* combines $F$ with a loaded fact $`F^{*}`$. The new walk half is that of either fact or, if one ends where the other starts, their concatenation, with the totals $\mathsf{D}$ added and either hold. The new credit half is that of either fact, or $`(p_0,p_1^{*},\mathsf{C}+\mathsf{C}^{*})`$ if $`p_1\le p_0^{*}`$, or the same with the two facts exchanged.

### B.6 Statements and the inner relation

A wallet proof has one of three modes. A *work proof* only advances a fact. A *pay proof* advances a fact and then spends against it. A *fund proof* turns transparent coins into notes. Their statements $x$ share one format, which begins with six head blocks of 64 bytes.

| Block | Fields | Those not met before |
|-|-|-|
| 1 | class, mode, $\omega$, flags, $b$, $\mathsf{pub}$, $\mathsf{back}$, $y$, $\mathsf{lv}$, $\mathsf{epd}$ | The class is a circuit constant, which no rule here reads. |
| 2 | $an$, $\mathsf{tag}$ | |
| 3 | $st'$, $\mathsf{port}$ | $st'$ commits to the resulting fact. |
| 4 | $\gamma$, $`\mathsf{eff}^{*}`$ | These tie together the parts of a unit. |
| 5 | $\mathsf{bd}$, $z_0$ | $z_o$ is the commitment behind the credit word of output $o$. |
| 6 | $`z_{in}`$, 0 | $`z_{in}`$ is a note received from the previous part of the unit. |

Then $\lfloor\omega/2\rfloor$ blocks hold $`z_1,\ldots,z_{\omega-1}`$ in pairs. The fields $\mathsf{tag}$, $y$ and $\mathsf{lv}$ together are the record $\mathsf{rec}$ of B.3. Unused fields are zero, and the statement's digest is $`d_x=H_{\mathsf{stmt}}(x)`$.

The *inner relation* $\mathcal{R}$ says what a witness for $x$ is. In every mode, it opens $an$ to the height $b$ and $\mathsf{epd}$ to $`(\text{branch},e,\beta_e,\beta_{e-1},\mathsf{un}_e)`$.

**Work.** The rules give a fact $F'$, and $st'$ commits to it. All fields but class, mode, $b$, $\mathsf{epd}$, $an$, $st'$ and $\mathsf{port}$ are zero. Nothing is signed.

**Pay.** The rules give a fact $F'$ that starts at the account's first slot, $\mathsf{from}=(e_0,0)$. The witness has a plaintext $pt=(D,0,k,B)$ and a slot $s$ of the current epoch $e$, with $`\mathsf{tag}=\mathsf{tag}_a(s)`$ and $`y=pt\oplus\mathsf{pad}_a(s,[\mathsf{bd}]_{32})`$. Put $`\mathsf{fee}=\varphi_{\mathsf{lv}}\mathsf{un}_e`$ and $\mathsf{cost}=D+\mathsf{fee}$. If $`z_{in}=0`$, put $`v_{in}=0`$. Otherwise $`z_{in}`$ opens as a note commitment of value $`v_{in}`$, whose $pk$ opens to $a$.

At the start of an epoch, the previous epoch's tree is not yet under an anchor, so a wallet cannot prove its last Miss. It hands that check to the validators instead, by publishing a prefix $\mathsf{back}$ of the tag that has to be absent (rule V3). The flag $\mathsf{bk}$ is 1 exactly if $`b<eE+64`$. In a spend that does not need this check, $\mathsf{back}$ is unconstrained. Wallets then randomize it if $\mathsf{bk}=1$, and otherwise leave it zero, because the part omits it (B.3).

The slot $s$ is of one of two kinds, and in each case the account must be able to afford the spend.

- *Main*, $s=(e,n)$. Either $\mathsf{fr}=s$, or else $\mathsf{bk}=1$, $\mathsf{fr}=(e-1,n)$ and $\mathsf{back}$ is the prefix of $`\mathsf{tag}_a(e-1,n)`$. The new fact $F''$ is $F'$ with the updates of a Hit at $s$ for $(\mathsf{cost},k,B)$, and its total satisfies $`\mathsf{D}''\le\mathsf{C}+v_{in}`$.
- *Child*, $s=(e,n,c)$. The hold of $F'$ is $`(e,n,k^{*},B^{*},c_0)`$, and $`c<k^{*}`$, $k=0$, $`\mathsf{cost}\le B^{*}`$ and $`\mathsf{D}\le\mathsf{C}+v_{in}`$. The new fact is $F''=F'$ or, if $c=c_0$, it may be $F'$ with the updates of a Settle for $\mathsf{cost}$.

In both cases $st'$ commits to $F''$. Each output $z_o$ has one of three kinds.

- A *note*: $z_o$ opens to $(v_o,rcm,pk)$ with $`v_o<2^{51}`$.
- A *fact*: $z_o$ commits to $F''$, or $z_o=\mathsf{port}\ne 0$. This saves a fact in a credit word, which is never pruned.
- A *carrier*: $`z_o=H_{\mathsf{car}}(\mathsf{bd})`$. This marks the part's data, such as the handshake of a first contact, so that later proofs can point to it.

The amount covers the outputs: $\mathsf{pub}\ge 0$ and $\sum v_o+\mathsf{pub}\le D$.

The *carrier rule* lets a device insist that its payee's handshake is on chain. Each note comes with a pair $(zc,ec)$, and if $zc\ne 0$, then a nonzero credit word of epoch $ec-1$ or $ec$ equals $`\mathsf{W}_{\sigma}(f,i,zc)`$, with $\sigma$ and $i$ as in Load.

Last comes the owner's approval, which sets a cap on the fee and an expiry epoch $e_x$. The relation checks $\mathsf{fee}\le\mathsf{cap}$ and the *expiry test* $`e\in\{e_x-1,e_x\}`$. It forms the *effect digest* and the message

```math
\mathsf{eff}=H_{\mathsf{eff}}(\text{mode},\omega,\text{salt},pt,\mathsf{cap},e_x,\mathsf{bd},\text{kinds},z_o\text{ for notes and carriers},\text{all }(zc,ec)),
```

```math
\mathsf{msg}=H_{\mathsf{msg}}(a,\text{nonce},\mathsf{eff},\gamma,\text{branch}),
```

and verifies signatures on $\mathsf{msg}$ under $ak_1$ and $ak_2$. The input of $`H_{\mathsf{eff}}`$ has a place for $z_o$ and for $(zc,ec)$ at every output, zero where unused, so $\omega$ fixes its length. The message names no anchor and no fact, so until it expires the host can prove the payment again with newer ones. The *group digest* $\gamma$ is 0 for a part that stands alone, and is otherwise a hash of all the effects in the unit. That is for the seal to check, so the statement has $`\mathsf{eff}^{*}=\mathsf{eff}`$ if $\gamma\ne 0$, and $`\mathsf{eff}^{*}=0`$ if not.

**Fund.** All outputs are notes, and $\sum v_o=-\mathsf{pub}$. The carrier rule and the expiry test hold, and $`\mathsf{eff}^{*}=\mathsf{eff}`$, formed with $pt=\mathsf{cap}=0$. The flag $\mathsf{bk}$ is set as for pay, and the fields $\mathsf{rec}$, $\mathsf{back}$, $st'$, $\mathsf{port}$ and $`z_{in}`$ are zero.

**The proof.** A wallet proof for a digest $d$ shows a pair $(x,\text{witness})\in\mathcal{R}$ and one of two things: $d=d_x$, or $`H_{\mathsf{td}}(s^{*})=0`$ for some $`s^{*}`$ that the prover knows. The second branch is a *simulation trapdoor*, in the manner of [Feige, Lapidot and Shamir](https://doi.org/10.1137/s0097539792230010), and serves only the argument for privacy. Nobody generates a secret for it, since the target 0 is a public constant. Whoever found a preimage $`s^{*}`$ could forge proofs, and we call finding one the break TD. The string has 64 bytes, so for a random function a preimage exists except with probability about $\exp(-2^{256})$, and $q$ classical queries find one with probability at most $(q+1)/2^{256}$.

A circuit begins from an Init and proceeds through a fixed sequence of steps, any of which can be left out. *Short* steps are Misses and Settles of absent children. *Long* steps are Hits, Settles of filed children, Claims, and Loads with a Join. The pay circuit lays out 1 long step, ordinarily loading the last fact, followed by 7 short steps, 2 long, 7 short and 1 long, and it opens two keys $nk_I$. The work circuit devotes one step to its port, follows it with 76 [73] steps of any rule, and opens seven keys. The soundness proofs never rely on the order of the steps.

### B.7 The seal

The wallet proofs are merged into one proof for a Merkle root $\rho$ over the digests of their statements. But a block does not carry the statements of a sealed batch. It carries the parts, from which validators compute $\Theta$. The seal connects the two: it is a machine that reads statements from under $\rho$, derives each one's part, and hashes the parts as validators do. On the way it checks what no wallet proof can check alone, that anchors are on the ledger, that ports connect and that units are whole.

The machine has a context $\mathsf{cx}=(\mathsf{epd},\mathsf{AH},\rho,\sigma)$ and a state

```math
(i,ci,\ \chi,\theta,\ \mathsf{port},w,\ \gamma,\mathsf{acc},z^{-},\ \mathsf{run},d,\mathsf{left},u,\mathsf{lay}).
```

It counts seal slots in $i$ and credits in $ci$, and hashes the batch's commitments into $\chi$ and its parts into $\theta$. The next two fields follow a run of work statements, the next three a unit, and the last five the part being read. Initially $\chi=\theta=\mathsf{acc}=\mathsf{nil}$ and all else is zero. Each slot emits one word of the $g$ tree and adds 1 to $i$.

A *head slot* is allowed only if $\mathsf{left}=0$. It takes six head blocks, a digest $d$, a path of at most 16 binary nodes $`H_{\mathsf{sn}}`$ from $d$ to $\rho$, and a path from $an$ to $\mathsf{AH}$. It sets $\mathsf{run}$ to the value of the chain $`H_{\mathsf{stmt}}`$ after the six blocks. It checks that the statement's $\mathsf{epd}$ is the context's and that its $\mathsf{port}$ is the state's.

For a work statement, it then checks $\mathsf{run}=d$, sets $\mathsf{port}=st'$, adds 1 to $w$ and emits 0. For a pay or fund statement it does the following.

1. Check that $\mathsf{first}=1$ exactly if the state's $\gamma$ is 0.
2. If $\mathsf{first}=\mathsf{last}=1$, check that the statement has $\gamma=0$. Otherwise the unit has several parts, and the rest of this step applies. Check that the statement's $\gamma$ is nonzero and, unless the part is first, equal to the state's. Then store it and set $`\mathsf{acc}=h_{\mathsf{grp}}(\mathsf{acc};\mathsf{eff}^{*})`$. If the part is last, check $\mathsf{acc}=\gamma$ and reset both.
3. Check that $`z_{in}=0`$ if the part is first, and that $`z_{in}\in\{0,z^{-}\}`$ if not. Set $z^{-}=z_0$.
4. Start $u$ from the statement's fields and $`\mathsf{W}_{\sigma}(f,ci,z_0)`$. Set $\mathsf{lay}$ from the flags, the mode, $\omega$ and $w$. Absorb $(st',z_0)$ into $\chi$, under a tweak that contains $(i,ci)$ and the kind of slot.
5. Add 1 to $ci$, and set $\mathsf{left}=\omega-1$ and $\mathsf{port}=w=0$. Emit $`\mathsf{W}_{\sigma}(g,i,st')`$ for pay and 0 for fund.

A *continuation slot* comes exactly if $\mathsf{left}>0$. It takes $\min(2,\mathsf{left})$ values $z$, and absorbs them into $\mathsf{run}$ and $\chi$ and their credit words into $u$. The tweak for $\chi$ contains $(i,ci)$, the kind of slot and the number of values. It advances $ci$ and lowers $\mathsf{left}$ by their number, and emits 0.

Whenever a pay or fund head or a continuation ends with $\mathsf{left}=0$, the part is complete. The machine then checks $\mathsf{run}=d$ and sets $`\theta=h_{\theta}(\theta;\mathsf{lay}\Vert u)`$.

A state is *final* if $\mathsf{left}$, $\mathsf{port}$, $w$ and $\gamma$ are zero and $`\sigma=h_{\mathsf{fin}}(\chi;i\Vert ci)`$. A *run* goes from the initial state to a final one and outputs $`H_{\Theta}(\mathsf{epd},\mathsf{AH},i,\sigma,\theta,\rho_g)`$, where $\rho_g$ is the root of the $g$ tree of the emitted words. No proof before Section I uses $\chi$ or the check on $\sigma$. They make the key $\sigma$ a function of the batch's commitments, which the variant with 128-bit words needs (Section I).

### B.8 The typed tower

The proofs form a *tower*, a fixed stack of levels in which each proof verifies only proofs of lower levels. What travels up it is a *stamp*, (id, level, root, accumulator, proof). The id names a circuit, and the root is a digest of what has been proved. The accumulator stands for costly checks on the proofs below, which merges defer by folding them into one claim. A fixed table of circuits, the *registry*, gives each id a type, its levels and the types of its children. Children have lower levels. The hashing that a level-$`\ell`$ proof does for its own commitments and challenges, its *proof calls*, uses tweaks that contain $\ell$.

There are four types of stamp.

- *Payload* stamps, at levels 0 to 5, gather wallet proofs. Level 0 is a wallet proof, with root $d$. Above it are merges, whose root is that of the complete binary $`H_{\mathsf{sn}}`$ tree over the children's roots.
- *Seal* stamps, at levels 6 to 9, prove that the machine goes from a state $\mathsf{in}$ to a state $\mathsf{out}$, with $`\mathsf{in}.i<\mathsf{out}.i`$. The root is $`H_{\mathsf{S}}(\mathsf{cx},\mathsf{in},\mathsf{out},\text{subroot})`$, where the *subroot* is that stretch's node in the $g$ tree. Level 6 has no children: it runs 1 to 54 seal slots and hashes the emitted words, padded with zeros. A level $j\ge 7$ has 1 to 8 children $c=0,1,\ldots$ of level $j-1$, all with its context, and checks the inequality for each. The first starts at $\mathsf{in}$, each ends where the next starts, and the last ends at $\mathsf{out}$. Child $c$ starts at $i=\mathsf{in}.i+54\cdot 8^{j-7}c$. The subroot hashes the children's subroots, with the constant for all-zero words at missing places.
- A *bind* stamp, at level 10, joins the two. It has one payload child with root $\rho$, and one level-9 child whose root opens to the context $(\mathsf{epd},\mathsf{AH},\rho,\sigma)$, the initial state, a final state and $\rho_g$. Its root is the output $\Theta$ of that run.
- *Top* stamps, at levels 11 and up, gather batches. They are merges of bind or top stamps, with $`H_{\mathsf{sn}}`$ roots as for payload, or *wraps*, which verify one such stamp and copy its root. The *block proof* is a top stamp of level 13 [15]. A *cover*, one proof for 32 blocks, has level 17 [19].

### B.9 Block rules

The open batch lets a unit reach the chain without a sealer. Beside its parts, the block carries *evidence*: the statements themselves, some payload stamps, and a path from each statement's digest to the root of one of them. Validators check the stamps and run the seal, with these paths in place of paths to $\rho$, and the run must output the batch's $\Theta$. Whoever later proves a cover can seal the batch, and then the evidence can go.

Block $t$ is valid if it follows six rules.

- **V0 (sizes and proofs).** The block files at most 14,000 [7,600,000] tags, and none of its batches is empty.
  - It has at most 8 [512] sealed batches, each with at most $2^{14}$ parts and 20,736 seal slots. The $\Theta$ of each is a leaf under the root of the block proof, and a cover of the block has that root under its own.
  - It has at most one open batch, of at most 1,024 seal slots. The evidence has at most 64 stamps, and no more stamps than head slots. Their levels are at most 3 and the paths have at most 10 nodes, so that merges of arity 8 at levels 4 and 5 can bring everything under one root $\rho$. The evidence is pruned only under a cover that has this batch's $\Theta$ as a leaf.
  - A validator that receives a batch's state words recomputes $\rho_g$. The words may be dropped after $E$ blocks, and $\rho_g$ stays.
- **V1 (cuts).** The miner may cut whole units of sealed batches, at most one part in eight, and burns $`\mathsf{un}_e`$ for each part cut. A cut part files nothing and credits nothing, and its $X$ is not applied.
- **V2 (filing).** Every batch uses the $\mathsf{epd}$ of epoch $e(t)$ and has $`\bar{b}<t-1`$. The uncut pay parts are taken in order. The tag of each must be absent from $`R_{e(t)}`$, and is then filed there.
- **V3 (back strings).** An uncut pay part with $\mathsf{bk}=1$ is allowed only if $`t\bmod E<576`$ and no tag of $`R_{e(t)-1}`$ has the prefix $\mathsf{back}$.
- **V4 (minimum fee).** The fees of an uncut unit are at least $`\mathsf{un}_e\sum(1+\omega+\lceil\mu/64\rceil+2w)`$, where the sum is over its parts and $\mu$ counts the bytes of memos and of $X$. Half of this minimum is burned. In the open batch, the other half goes to the block that brings the cover, or is burned too.
- **V5 (transparent coins).** The pool starts at 0 and may not go negative.
  - In a pay part, $X$ has only outputs, which sum to $\mathsf{pub}$. The pool falls by $\mathsf{fee}+\mathsf{pub}$.
  - In a fund part, $X$ has at least one input, and each input signs $(\mathsf{eff},\gamma,\text{branch})$. The fee is inputs minus outputs plus $\mathsf{pub}$, and may not be negative. The pool rises by $-\mathsf{pub}$.
  - An output in $X$ is named by $\mathrm{B}2(e,\mathsf{tag},\mathsf{bd})$ and its index. Names are unique, by V2 for a pay part and because $\mathsf{bd}$ hashes the spent inputs for a fund part.

The caps in V0 make everything fit in the trees of B.4. A Miss would be unsound if an epoch tree could overflow, but $`14{,}000\,E<2\cdot 3^{16}`$ and $`7.6\cdot 10^6\,E<2\cdot 3^{22}`$, and the trees for short tags are large enough too. A batch has at most 39,034 credits for the $6\cdot 3^8=39{,}366$ places of its credit tree, $2^{14}$ entries for the $2\cdot 3^9$ of its debit tree, and $20{,}736$ seal slots in 384 of the 512 subtrees of its $g$ tree.

## C. Games

On a ledger of hidden accounts, neither counterfeiting nor theft need be visible. So we ask the attacker to exhibit them, by opening the accounts concerned. We take care that the two winning events mention no proof and no witness. Section E can then trade proofs for witnesses, level by level, while the event stays the same.

The attacker plays every host, prover, sealer and miner. The challenger plays the honest signing devices, and makes no proof calls. At the end the attacker outputs three things: a *skeleton*, evidence for each of its batches, and the openings that exhibit the event. A skeleton is a chain that has been stripped of its stamps, its state words and the open batches' statements and paths, and passes every check that does not need them. The attacker's evidence takes their place, in a form that depends on the game. We call a value *the ledger's* if it is the one that validators compute for this chain.

### Witnesses as evidence

The most direct evidence for a batch is a statement and a witness behind each part. The statements have to be the right ones: they must say what the parts say, and fit together as the seal would demand.

**Definition (match).** Fix a batch and a list $g[\cdot]$ whose $g$ tree has the root $\rho_g$. An uncut unit with parts $j=1,\ldots,m$ is *matched* by statements $x_j$ and work statements $`x_{j,1},\ldots,x_{j,w_j}`$ if the following hold.

- (M1) Each statement has the ledger's $\mathsf{epd}$, and an anchor listed in $\mathsf{AH}$.
- (M2) The statement $x_j$ has the mode, flags, $\omega$, $\mathsf{pub}$ and $\mathsf{bd}$ of part $j$. It also has the $\mathsf{rec}$ and $\mathsf{back}$ of a pay part, or the $\mathsf{eff}$ and $\gamma$ of a fund part. Every credit word is $`f_o=\mathsf{W}_{\sigma}(f,ci_j+o,z_o)`$, and for a pay part $`g[i_j]=\mathsf{W}_{\sigma}(g,i_j,st')`$.
- (M3) In the sequence $`x_{j,1},\ldots,x_{j,w_j},x_j`$, the first port is 0, and each later port is the $st'$ of the statement before.
- (M4) If $m=1$, then $\gamma=0$. Otherwise all the $x_j$ share a nonzero $\gamma$, which is the $`h_{\mathsf{grp}}`$ chain of $`\mathsf{eff}_1^{*},\ldots,\mathsf{eff}_m^{*}`$, starting from $\mathsf{nil}$. The value $`z_{in}`$ is 0 in $x_1$, and in a later $x_j$ it is 0 or the $z_0$ of $`x_{j-1}`$.

In the game $`G_{-1}`$, the evidence for each batch is such a list $g[\cdot]$, matching statements for all uncut units, and a witness in $\mathcal{R}$ for each statement. Section E defines the games $`G_{\ell}`$ for $\ell\ge 0$, in which the evidence consists of proofs.

### An account's view of the ledger

We now say which view, in the sense of Section A, an account has. A *ledger state* $\Lambda=(\mathsf{now},(R_e),\mathsf{Cr})$ consists of the current epoch, the entries filed so far and the list $\mathsf{Cr}$ of notes credited by uncut parts. Given the keys $nk_I$ of an account $a$, we define $\mathsf{nx}$ at a main slot $s=(e,n)$ with $e\le\mathsf{now}$.

- If $`\mathsf{tag}_a(s)\in R_e`$ and $a$ reads the entry as $(\mathsf{cost},k,B)$, then $\mathsf{nx}(s)=((e,n+1),x)$, with the *hit link* $x=(e,n,\mathsf{cost},k,B)$.
- If the tag is absent and $`e<\mathsf{now}`$, then $\mathsf{nx}(s)=((e+1,n),\mathsf{null})$, and both weights of the null link are 0.

Everywhere else, and in epochs beyond the key tree, $\mathsf{nx}$ is undefined.

The weights of a hit link $x$ depend on its vouchers. Its child $`c<k`$ is *settled* at the value $`\min(B,\mathsf{cost}_c)`$ if the tag of $(e,n,c)$ is in $R_e$, with an entry whose cost $a$ reads as $`\mathsf{cost}_c`$. It is settled at 0 if the tag is absent and $`e<\mathsf{now}`$. For a settled child, $`\mathsf{lo}_c`$ and $`\mathsf{up}_c`$ are both its value, and for any other they are 0 and $B$. Then

```math
\mathsf{lo}(x)=\mathsf{cost}+\sum_{c<k}\mathsf{lo}_c,\qquad\mathsf{up}(x)=\mathsf{cost}+\sum_{c<k}\mathsf{up}_c.
```

The account's *genesis* is its first slot, $(e_0,0)$. Its *walk* $l_a$ is the maximal path from the genesis, if there is one. (With very narrow tags there may not be, since every tag of an epoch can be taken.)

### Creating value

The attacker has created value if it can display balances that add up to more than the pool holds. For each account it shows some credits, and we subtract what that account's walk has been charged so far.

**Event SUP.** The openings name distinct accounts $a$. Each comes with its opening, and with paths to $kr$ for the keys of all epochs from $e_0$ to $\mathsf{now}$ that lie inside the key tree, and its walk $l_a$ exists in the final state. For each account the attacker also opens nonzero credit words at distinct positions, as in a Claim, of total value $C_a$. The event is that

```math
\sum_a\max(0,\ C_a-\mathsf{lo}(l_a))>\text{pool}.
```

### Spending without approval

For theft we need honest accounts and a record of what their owners approved. The challenger answers three kinds of query.

- *List*$`(a,J_a,\mathcal{E})`$ records $a$ as an honest account for a set $\mathcal{E}$ of epochs. The challenger checks the account's opening, and its keys $nk_I$ against $kr$. At least one of its signature keys $ak$ must be one that the challenger generated and keeps. The attacker may choose everything else, and knows every $nk_I$. The number $J_a$ says how far beyond the end of its walk the account's slots are protected in each epoch. Later queries may add epochs, with the same $J_a$.
- *Approve* takes a listed $a$, a nonce, a branch, and a preimage of $\mathsf{eff}$ with openings of its notes. It also takes either $\gamma=0$ or the preimages of a list $`\mathsf{eff}_1,\ldots,\mathsf{eff}_m`$ whose $`h_{\mathsf{grp}}`$ chain from $\mathsf{nil}$ is $\gamma$. The challenger logs all this and signs $\mathsf{msg}$. Honest keys sign nothing else.
- *Beacon*, which the game for SUP does without, is a random function from chain prefixes to 256-bit strings. Its value on the prefix up to height $eE-256$ serves as $\beta_e$. The check on proof of work is dropped, which only helps the attacker.

A part filed at a slot $s$ of $a$, in epoch $e$, *agrees* with a logged approval for $a$ and the nonce of $s$ if it does what was approved:

- the debit is right, in that $`y\oplus\mathsf{pad}_a(s,\nu)=pt`$, $\mathsf{fee}\le\mathsf{cap}$ and $`e\in\{e_x-1,e_x\}`$;
- the ledger's branch and the part's $\mathsf{bd}$ and $\omega$ are the logged ones, and its credit words for notes and carriers open to the logged $z_o$;
- it stands alone if $\gamma=0$, and otherwise its unit has $m$ parts, whose modes, $\mathsf{bd}$, $\omega$ and credit words for notes and carriers are those of the logged list, in order.

**Event OWN.** The openings name a listed account $a$ and a slot $s$ with epoch $e$ and counter $n$, which meet three conditions.

1. The account was listed for $e$ before the query to Beacon that first returned $\beta_e$.
2. The counter satisfies $n_a\le n\le n_a+J_a$, where $n_a$ is the counter at the end of the account's walk in the prefix behind $\beta_e$.
3. The tag $`\mathsf{tag}_a(s)`$ is in $R_e$.

The event is that the part filed there agrees with no logged approval.

The first two conditions fix a limited set of target slots before their tags can be known, which is what short tags need (Theorem 5). Full tags need neither (remark (3) of Section F). To count the targets, let $T_0$ be a bound, for every epoch $e$, on $\sum_a(J_a+1)$ over all accounts ever listed for $e$. Put $T=T_0$ if only main slots count in the event, and $T=65T_0$ if their 64 child slots count too.

Both events read only the skeleton, the openings and the challenger's log.

## D. Security given witnesses

We will show that the ledger, as any one account sees it, is a history in the sense of Section A. Most of the work is to show that every fact in a witness is true. Once that is known, the check that a pay proof makes on its fact gives the condition for an Extend or a Raise, and Theorem 1 does the rest.

Fix an output of $`G_{-1}`$ in which no two of the evaluations at hand collide. By Lemma 3, each account $a$ then has at most one opening. Comparing two paths to one position shows likewise that each pair $(a,I)$ has at most one key opened to $kr$. Where none is opened, put $nk_I=0$. This fixes $`\mathsf{tag}_a`$ and $`\mathsf{pad}_a`$ as functions. We use no property of these functions in this section, which is why supply integrity holds at every tag width.

The part after that step is accounting, and [Lean proves it](../../lean/systems/thin-ledger) for arbitrary tags and readings. The Lean model assumes that entries, credits and saved facts are read correctly; in the written argument, that assumption is Lemma 4(b) together with the first half of the proof of Lemma 6. Lean names stand beside the statements.

We go through the chain in *small steps*. The start of a block sets $\mathsf{now}$. An uncut pay part first files its entry, and then appends its notes to $\mathsf{Cr}$. An uncut fund part only appends its notes. We write $\Lambda_b$ for the state after block $b$, and say that a pay part is *of* $(a,s)$ if its witness has that account and slot.

A note enters $\mathsf{Cr}$ as (position, owner, value). Its owner is $a$ if some witness or opening opens its $pk$ to $a$, and is otherwise a dummy account. Let $`\mathsf{cr}_a`$ be the total value that $a$ owns in $\mathsf{Cr}$, and $`\mathsf{rng}_a(p_0,p_1)`$ the share of it at positions in $[p_0,p_1)$.

### Every fact is true

First, whatever a witness reads from the ledger's trees is really there, and stays there.

**Lemma 4 (views grow, and reads are sound).** (a) (`step_grows`) For each $a$, the view $`(\mathsf{nx},\mathsf{lo},\mathsf{up},\mathsf{cr}_a)`$ grows at every small step. No $`\mathsf{lo}_c`$ falls and no $`\mathsf{up}_c`$ rises. (b) In a witness with anchor height $b$, a Hit or Miss is a step of $\mathsf{nx}$ in $\Lambda_b$, a Settle subtracts $`B-\mathsf{up}_{c_0}`$ for a child that is settled in $\Lambda_b$, and a Claim reads a note $(p,a,v)$ of $\mathsf{Cr}$ in $\Lambda_b$.

*Proof.* (a) By V2 a filed entry never changes, and $R_e$ is constant once $`e<\mathsf{now}`$. So a hit stays a hit with the same reading, a miss stays a miss, and a settled child keeps its value, which lies in $[0,B]$. Notes are only appended.

(b) By (M1) the anchor is the ledger's $an_b$, so the roots opened from it are the ledger's.

For a Hit, Lemma 3 gives the ledger's epoch leaf, batch node and debit entry. (The path cannot run through an unused place, since $\mathsf{nil}$ has a tweak of its own.) The filed bit makes this the entry of $R_e$ under that tag, and it is read with the ledger's $\beta_e$ and $`\mathsf{un}_e`$.

For a Miss, the directory leaf is opened as a $\mathsf{dir}$ call. So it is not $\mathsf{nil}$, and was set after all seven of its epochs had closed. Following its chain back gives the ledger's $\beta_e$ and root of $K_e$. By the cap in V0, that tree holds all of $R_e$ in order, so a tag strictly between adjacent keys is absent. A Settle is one of these two cases, at a child slot.

For a Claim, the word is the ledger's word at $p$, and $\sigma$ is the key of its batch. It is nonzero, so its part is uncut, and by (M2) it equals $`\mathsf{W}_{\sigma}(f,ci_j+o,z_o)`$ for a $z_o$ of the matched statement. The two inputs of $`h_{\mathsf{w}}`$ are equal, so $i$ is the ledger's index and $cm=z_o$. That $z_o$ is an output of $`H_{\mathsf{cm}}`$, $`H_{\mathsf{st}}`$ or $`H_{\mathsf{car}}`$, according to whether it is a note, a fact or a carrier. (This includes a fact that copies the port, which by (M3) is the $st'$ of a work statement.) So it is a note, and the two openings are equal. ∎

For a fact to be true, its $\mathsf{D}$ should be at least the upper weight of its path. If it has a hold, then $\mathsf{D}$ must also leave room for the refunds that are still to come. Alice's record of 20 with four vouchers of 5 has upper weight 38 once the first voucher has paid 3. But a fact that holds this record and has not yet settled that voucher must count 40, because it can still subtract 2. In general, a fact that has settled the first $c_0$ children of its held link $x$ must count

```math
U(x,c_0)=\mathsf{cost}+\sum_{c<\min(c_0,k)}\mathsf{up}_c+(k-\min(c_0,k))B,
```

and $\mathsf{up}(x)\le U(x,c_0)\le\mathsf{cost}+kB$.

**Definition (true fact).** A fact is *true* in $\Lambda$ if both its halves are.

- The walk half is true if some path $l$ from $\mathsf{from}$ to $\mathsf{fr}$ has $\mathsf{up}(l)\le\mathsf{D}$. If the hold is $(e,n,k,B,c_0)$, then $l$ must also split as $`l_1\,x\,l_2`$, where $x$ is a hit link with these $e$, $n$, $k$ and $B$, and $\mathsf{up}(l_1)+U(x,c_0)+\mathsf{up}(l_2)\le\mathsf{D}$.
- The credit half is true if $p_0\le p_1$ and $`\mathsf{C}\le\mathsf{rng}_a(p_0,p_1)`$.

By Lemma 4(a), a true fact stays true in all later states. That is why the ledger never has to consume one.

**Lemma 5 (rules keep truth; `der_true`).** In a state $\Lambda$ where the reads of Lemma 4(b) hold, every rule other than Load maps true facts to a true fact.

*Proof.* For Init, take the empty path.

For a Hit or Miss, append the link $x$. The total $\mathsf{D}$ grows by $\mathsf{cost}+kB\ge\mathsf{up}(x)$, or by 0 for the null link. So a hold that is kept stays true, with $`l_2\,x`$ in place of $l_2$. A new hold is true with $l_1=l$, because $U(x,0)=\mathsf{cost}+kB$.

For a Settle, $`U(x,c_0+1)=U(x,c_0)-(B-\mathsf{up}_{c_0})`$. So both sides of the hold's inequality fall by the same amount, and that inequality implies $\mathsf{up}(l)\le\mathsf{D}$.

For a Claim, the ranges $[p_0,p_1)$ and $[p,p+1)$ are disjoint, both lie in $[p_0,p+1)$, and the second holds the value $v$.

For a Join, the two halves are independent. To concatenate walks, add their inequalities and extend $l_2$ or $l_1$ by the other path. To add credits, observe that the two ranges are disjoint and lie in $`[p_0,p_1^{*})`$. ∎

That leaves Load, which takes its fact from an earlier statement, and so calls for an induction over the chain. The same induction shows that a main spend is made at the very end of the walk. As in B.6, $F'$ is the fact that the rules give and $F''$ is the fact after the spend. We write $\mathsf{D}'$ and $\mathsf{D}''$ for their totals.

**Lemma 6 (saved facts are true; given the reads, `reach` and `at_end`).** Let a statement belong to an uncut unit of block $t$, in a batch with grid height $\bar{b}$. Then its $F'$ is true in $`\Lambda_{\bar{b}}`$. For a pay part, $F''$ is true in the state just after the part files. If it files at a main slot $s$, then in the state just before there is a maximal path $l$ from the genesis to $s$, and $\mathsf{up}(l)\le\mathsf{D}'$.

*Proof.* Induct on $t$ and, within a part, along the sequence of (M3). The anchor height satisfies $`b\le\bar{b}<t`$, and reads that hold in $\Lambda_b$ still hold in $`\Lambda_{\bar{b}}`$. So by Lemma 5, $F'$ is true if every loaded fact is. A loaded commitment $st$ has one of three sources.

- A nonzero port is the $st'$ of the work statement before, which commits to that statement's $F'$.
- A nonzero credit word lies in a block up to $b$, and as in Lemma 4(b), $st$ is a $z_o$ of kind fact. So it commits to the $F''$ of an uncut part, or to the $F'$ of that part's last work statement.
- For a word of a $g$ tree, again in a block up to $b$, apply Lemma 3 twice. The tree of the list in the evidence shows that the word is some $g[i']$, and the ledger's mask tree shows that $i'$ is the head of an uncut pay part. By (M2), $i=i'$ and $st$ is that part's $st'$, which commits to its $F''$.

In each case the two openings are equal, and the fact is true by induction.

Now let $\Lambda$ and $\Lambda'$ be the states before and after the filing. By (M1) the witness uses $e=e(t)$ and the ledger's $\beta_e$, $`\beta_{e-1}`$ and $`\mathsf{un}_e`$. By (M2) the entry filed is $`(y,\mathsf{lv},[\mathsf{bd}]_{32})`$, under $`\mathsf{tag}_a(s)`$. So $a$ reads it at $s$ as the $(\mathsf{cost},k,B)$ of the witness.

Suppose that $s=(e,n)$ is a main slot. If $\mathsf{fr}=(e-1,n)$, then V3 shows that $`\mathsf{tag}_a(e-1,n)\notin R_{e-1}`$, so a Miss to $s$ is a step of $\mathsf{nx}$ in $\Lambda$. Otherwise $\mathsf{fr}=s$ already. Either way, a true fact runs from the genesis to $s$ with total $\mathsf{D}'$. By V2 the tag of $s$ is not yet in $R_e$, and $e=\mathsf{now}$, so the path is maximal in $\Lambda$. In $\Lambda'$ the Hit at $s$ is a step of $\mathsf{nx}$.

If instead $s=(e,n,c)$ is a child slot, then in $\Lambda'$ that child is settled at $`\min(B^{*},\mathsf{cost})`$. For both kinds of slot, Lemma 5 now shows that $F''$ is true in $\Lambda'$. ∎

### No value is created

Let $`\mathsf{out}_a`$ be the sum of $\mathsf{cost}$ over the filed parts of $a$. This is what the account has really spent, whereas its walk may also charge it for foreign records.

**Theorem 2 (supply integrity).** Let tags have any width $\tau\ge 1$, and let $\mathsf{back}$ have at most $\tau$ bits. In $`G_{-1}`$ all of the following hold, except with probability $\mathrm{Adv}^{CR}$, for a reduction that runs the game once and sorts the evaluations.

- (a) At all times, every account has $`\mathsf{out}_a\le\mathsf{cr}_a`$.
- (b) After each part, $`\text{pool}\ge\sum_a(\mathsf{cr}_a-\mathsf{out}_a)`$.
- (c) SUP does not occur.
- (d) No two filed parts of one account have the same nonce.

Given the reads, the four parts are `solvent`, `pool`, `no_sup` and `once` in Lean.

*Proof.* (a) By Theorem 1(a), it is enough to show that the small steps form a history for $a$. Every step is Idle except the filing of a part of $a$, which takes a state $\Lambda$ to a state $\Lambda'$.

At such a filing, Lemma 6 gives $`\mathsf{C}\le\mathsf{cr}_a`$ already in $`\Lambda_{\bar{b}}`$. If $`z_{in}\ne 0`$, then by (M4) it is the $z_0$ of the previous part of the same uncut unit. So it is a note of value $`v_{in}`$, owned by $a$, that was appended in block $t>\bar{b}$ before this filing. Hence $`\mathsf{C}+v_{in}\le\mathsf{cr}_a`$ in $\Lambda$.

A filing at a main slot is an Extend. With $l$ from Lemma 6 and the new link $x$, we have $\mathsf{cost}\le\mathsf{lo}'(x)$ and

```math
\mathsf{up}'(l)+\mathsf{up}'(x)\le\mathsf{D}'+\mathsf{cost}+kB=\mathsf{D}''\le\mathsf{C}+v_{in}\le\mathsf{cr}_a.
```

A filing at a child slot is a Raise. The path $l$ of $F'$ starts at the genesis, contains the held link $x$, and has $`\mathsf{up}'(l)\le\mathsf{D}'\le\mathsf{cr}_a`$. By V2 the child $`c<k^{*}`$ is unsettled in $\Lambda$, and in $\Lambda'$ it is settled at $`\mathsf{cost}\le B^{*}`$. So $\mathsf{lo}(x)+\mathsf{cost}\le\mathsf{lo}'(x)$.

(b) Both sides start at 0. A pay part lowers the pool by $\mathsf{fee}+\mathsf{pub}$, and by (M2) these are the values that were proved. It changes the sum by $\sum v_o-D-\mathsf{fee}\le-\mathsf{pub}-\mathsf{fee}$. A fund part raises both sides by $-\mathsf{pub}$, and a cut part changes nothing.

(c) The keys in the attacker's openings are those that we fixed above, so $l_a$ is the maximal path, and $`\mathsf{out}_a\le\mathsf{lo}(l_a)`$ by Theorem 1(b). As in Lemma 4(b), the opened words are distinct notes of $\mathsf{Cr}$ owned by $a$, so $`C_a\le\mathsf{cr}_a`$. With (a), this gives $`\max(0,C_a-\mathsf{lo}(l_a))\le\mathsf{cr}_a-\mathsf{out}_a`$. Now sum over the named accounts and use (b), whose other terms are not negative.

(d) We use the kernel again, with weights that count the uses of a nonce. Fix $a$ and $n$. Keep $\mathsf{nx}$, put $\mathsf{cr}=1$, and let $\mathsf{up}(x)$ be 1 if $x$ is a hit link with counter $n$, and 0 otherwise. Along a path the counter never falls, and it rises at each hit link, so every path has $\mathsf{up}\le 1$.

For the nonce $n$, put $\mathsf{lo}=\mathsf{up}$. A filing with this nonce is then an Extend with $o=1$. For the nonce $(n,c)$, put $\mathsf{lo}(x)=\mathsf{up}(x)$ if the tag of child $c$ of $x$ is filed in the epoch of $x$, and $\mathsf{lo}(x)=0$ otherwise. By V2, a filing with this nonce is then a Raise with $o=1$. All other steps are Idle, so Theorem 1(a) bounds the number of such filings by 1. ∎

An approval names a nonce, so by (d) it is used at most once, however many versions of the spend the host proves.

The theorem compares balances with the pool as V5 counts it. For that count to be backed by transparent coins, we need one thing from the transparent layer, whose scripts and signature scheme we leave unspecified (compare Section 7 of [the registry design](registry-specification.md)).

**Assumption (transparent inputs).** Each transparent input is spent at most once.

### Only approved spends are charged

A part can come to lie under an account's tag in two ways. If its witness has that account and slot, then it also has the account's signatures. If not, it is a foreign record.

**Definition (foreign record).** FO is the event that the three conditions of OWN hold for $(a,s)$, and the part filed under $`\mathsf{tag}_a(s)`$ is not of $(a,s)$.

**Theorem 3 (spend authority).** In $`G_{-1}`$,

```math
\Pr[\mathrm{OWN}]\le\mathrm{Adv}^{CR}+\mathrm{Adv}^{SIG}+\Pr[\mathrm{FO}],
```

where $\mathrm{Adv}^{SIG}$ is the advantage against multi-user existential unforgeability under chosen messages.

*Proof.* Outside FO, the part is of $(a,s)$. Its witness opens $a$ to the listed $\mathsf{pol}$ and keys, so it holds a signature on $\mathsf{msg}$ under an honest key. The reduction forwards the signing queries, and outputs this signature if $\mathsf{msg}$ was never signed.

Otherwise a logged approval has the same account, nonce, branch, $\mathsf{eff}$ and $\gamma$, and the two preimages of $\mathsf{eff}$ are equal. The inner relation, with (M1) and (M2), then gives the clauses of agreement that concern this part alone.

If $\gamma=0$, the part stands alone by (M4). Otherwise, follow back both the chain of (M4) and the logged chain. Both start at $\mathsf{nil}$, which is not the output of a $\mathsf{grp}$ call, so they have equal lengths and equal entries. Each $x_j$ has $`\mathsf{eff}^{*}=\mathsf{eff}`$, so its preimage equals the logged one, and (M2) gives the clauses for part $j$. None of these parts is cut, because V1 cuts only whole units. ∎

The reductions in Theorems 2 and 3 run the game once, forward the signing queries, and search the output, witnesses included, for a collision or a forgery. They never rewind the attacker or look at its hash queries. So by [the one-run lift](../../12-quantum-proofs.md), both theorems hold against quantum attackers that make the three kinds of query of Section C classically, with $\mathrm{Adv}^{CR}$ and $\mathrm{Adv}^{SIG}$ taken against such attackers.

In the game the challenger's keys are independent, and it never opens one. A wallet derives its keys from a seed (B.2), which adds the advantage against that derivation as a multi-user PRF. Take a random oracle and $U$ uniform 256-bit seeds that enter only its inputs. The advantage is then at most $qU2^{-256}+U^22^{-257}$ for $q$ classical queries. For quantum ones the first term becomes $2q\sqrt{U}2^{-128}$ by [one-way to hiding](../quantum-proofs/quantum-oracle-kit.md), which is below $2^{-44}$ at $q=2^{64}$ and $U=2^{37}$. The ladder hypertree's game derives its keys from seeds, so its theorems already count this step.

Suppose next that the attacker may open seeds during the game, and that OWN counts only accounts with a key whose seed stays closed. The same reduction then needs unforgeability under adaptive corruptions. The ladder hypertree has it with random oracles, but its theorem for fixed functions, the one that a circuit needs, is static. To use a static bound, guess the seed behind the forgery and generate the others, which gives $U$ times the bound for one seed. With one key for each of $2^{30}$ seeds, [Section F of that page](../signing/ladder-hypertree-signatures.md) computes $2^{-96.8}$ per classical query this way, and no useful quantum bound.

Theorem 3 speaks of one slot, within $J_a$ counters of where the walk stood at the beacon. An owner cares about the whole walk. That is covered too, if they approve few enough payments that the walk cannot outrun the protected slots.

**Corollary 7 (what an honest account keeps).** Let $a$ be listed, for each epoch $e\ge e_0$, before the query to Beacon that first returned $\beta_e$. Suppose that for each such $e$, at most $J_a$ main nonces have approvals with $`e_x\in\{e-1,e,e+1\}`$. Suppose also that OWN holds for no main or child slot of $a$. Then the walk $l_a$ exists, every hit link and filed child on it agrees with an approval, the nonces of these approvals are distinct, and $\mathsf{lo}(l_a)\le\sum(D+\mathsf{cap})$, summed over them. Outside SUP, the pool covers the opened credits less this sum, for all such accounts together.

*Proof.* Suppose that some hit link on a path from the genesis agrees with no approval, and take the first, at $(e,n)$. We show that $n_a\le n\le n_a+J_a$, so that OWN holds for this slot, a contradiction.

By V2, the view of $a$ grows from the prefix behind $\beta_e$ to the final state. In that prefix $\mathsf{now}=e-1$, so its paths have links only of epochs below $e$. (For $e=0$ the prefix files nothing, and its paths are empty.) By Lemma 1, those from the genesis are prefixes of the path to $(e,n)$. So the walk in the prefix exists, and $n_a\le n$.

That walk ends in epoch $e-1$, or at the genesis if $e_0=e$. The hit links with counters in $[n_a,n)$ come after its end, so they lie in epochs $e-1$ and $e$. They agree with approvals, which therefore have distinct nonces and $`e_x\in\{e-1,e,e+1\}`$. Hence $n-n_a\le J_a$.

The same count covers the children of a link at $(e,n)$. Hit links have distinct counters and there are finitely many approvals, so the walk ends. Finally, a part that agrees with an approval is read at a cost of at most $D+\mathsf{cap}$. ∎

These results concern the messages that were signed. We do not model a device's screen, which would have to show everything in them (Section I). A fund part is signed by its transparent inputs, and by (M2) the $\mathsf{eff}$ and $\gamma$ that they sign are those of its statement. So if those signatures are unforgeable, the argument of Theorem 3 fixes its notes, its $X$ and its unit.

One more guarantee is for the payee. When a device insists on a handshake through the carrier rule, that handshake really is on chain.

**Lemma 8 (carrier).** In $`G_{-1}`$, outside collisions, let an uncut part have a note with $`zc=H_{\mathsf{car}}(\mathsf{bd}^{*})\ne 0`$, where $`\mathsf{bd}^{*}`$ is the $\mathrm{B}2$ hash of known data. Then an uncut part of epoch $ec-1$ or $ec$ carries exactly these data on chain.

*Proof.* As in Lemma 4(b), $zc$ is a $z_o$ of an uncut part of one of those epochs, and its domain shows that it is a carrier. So $`\mathsf{bd}^{*}`$ is the $\mathsf{bd}$ of that part's statement, which is the ledger's by (M2). ∎

## E. The seal and the transfer to proofs

Validators never see a witness, and for a sealed batch they need not even see the statements. This section closes both gaps. Lemma 9 recovers the statements from a run of the seal. Theorem 4, which covers classical attackers, recovers that run and then the witnesses by taking the tower apart one level at a time. As before, a value in brackets is for 50,000 payments per second.

### From a run of the seal to statements

The digest $\Theta$ is computed twice, by validators from the parts and by the seal from the statements. If the results agree, then so does everything that went into them.

**Lemma 9 (seal).** Take a run of the seal whose output is the ledger's $\Theta$ for some batch, and let $g[\cdot]$ be the words that it emits. For each head slot, let the statement $x$ be its six blocks followed by the blocks of its continuation slots. Outside collisions, the $g$ tree of $g[\cdot]$ has the batch's root $\rho_g$, every uncut unit is matched by these statements, and each statement has a path from $d_x$ to $\rho$.

*Proof.* The two preimages of $\Theta$ are equal, so $\mathsf{epd}$, $\mathsf{AH}$, $N_s$, $\sigma$, $\theta$ and $\rho_g$ are the ledger's. Follow both $\theta$ chains back. They start at $\mathsf{nil}$, so the two lists of pairs $`(\mathsf{lay}_j,u_j)`$ are equal.

A head needs $\mathsf{left}=0$, a continuation is forced while $\mathsf{left}>0$, and the run ends with $\mathsf{left}=w=0$. So for $j=1,2,\ldots$ the run has $w_j$ work heads, one pay or fund head and $\lfloor\omega_j/2\rfloor$ continuations, after which it absorbs one pair into $\theta$. Hence $i$ and $ci$ at the head of part $j$ are the ledger's $i_j$ and $ci_j$. The check $\mathsf{run}=d$ after a statement's last block gives $d=d_x$. It remains to check the match.

- (M1) Each head checks $\mathsf{epd}$, and Lemma 3(b) applies to its path to $\mathsf{AH}$.
- (M2) The flags and $\omega$ are in $`\mathsf{lay}_j`$. For an uncut part, validators compute $u_j$ from the body and the run computes it from $x_j$, by chains of equal length, so all the absorbed fields and words are equal. The word $g[i_j]$ is emitted at the head of part $j$.
- (M3) The state's port is 0 at the start and after each pay or fund head, and is $st'$ after a work head.
- (M4) At the first part of a unit the state has $\gamma=0$, and hence $\mathsf{acc}=\mathsf{nil}$, since the two are set and reset together. Work heads and continuations touch none of $\gamma$, $\mathsf{acc}$ and $z^{-}$. So the checks at the heads of the unit's parts are the clauses of (M4). ∎

A cut part enters $\theta$ only through $(\mathsf{lay},u)$, which is why a miner can cut it and leave $\Theta$ and every stamp valid.

### One level at a time

A hash-based proof is shown to be sound by treating its proof calls as a random oracle, and reading the witness off the prover's queries. But a merge computes its children's proof calls in a circuit, and that takes us out of the random-oracle model ([Barbara, Chiesa and Guan](https://eprint.iacr.org/2024/728); [Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118)). So, as is usual for recursive proofs, we have to assume something.

We follow [the tower theorem](../recursion/tower-theorem.md) for the registry design. Each level has its own tweaks, so its proof calls are computed only by relations of higher levels. At the highest level we can therefore make those calls an oracle, and extract the stamps' children, which verify under the real $h$. The attacker and the extractor together are then an attacker on a tower one level shorter, and we repeat.

There is one complication, which is that a parent does not finish verifying its children. The costly step of verification is to evaluate two weighted sums over a list $M$ of all the circuits' matrices. A circuit takes the two values on trust, and so is left with two *claims* that they are right. An accumulator is one more claim of this kind. The parent *folds* all its children's claims into its own accumulator, by a random combination and a sumcheck.

A stamp is *accepted* if its proof verifies with the true values and its accumulator, if it has one, is true. A *FOLD break* is an opened fold (the data needed to rerun one) that turns a false claim into a true accumulator. So the children of an accepted stamp should be accepted too, unless we have found a FOLD break. The last subsection makes these notions exact.

As the levels come off, the evidence for a batch passes through three forms. *Evidence of level* $\ell\ge 0$ has one of them for each batch, and all its stamps are accepted and have level at most $\ell$.

- *Top form* is a bind or top stamp, with an $`H_{\mathsf{sn}}`$ path from $\Theta$ to its root.
- *Seal form at level* $`j\in\{6,\ldots,9\}`$ has a context, a final state and a root $\rho_g$ that together hash to $\Theta$, a payload stamp with the context's root $\rho$, and a list of level-$`j`$ seal stamps. Stamp $r$ of the list comes with its root opened and a position $\pi_r$, and has $`\mathsf{in}_r.i=54\cdot 8^{j-6}\pi_r<\mathsf{out}_r.i`$. The stamps share the context, and their states chain from the initial one to the final one. Their subroots, at their positions and with the constants for all-zero words elsewhere, hash to $\rho_g$.
- *Match form* is a list $g[\cdot]$ and matching statements, as in $`G_{-1}`$, and for each statement a payload stamp with a path from $d_x$ to its root.

Fix an event $`\mathsf{Ev}\in\{\mathrm{SUP},\mathrm{OWN}\}`$ and a bound $N$. The attacker wins the game $`G_{\ell}`$ if it causes $\mathsf{Ev}$ with a skeleton of at most $N$ seal slots and evidence of level $\ell$. It also wins if it outputs a *break*: a collision, a preimage for the simulation trapdoor (TD), or a FOLD break. The game $`G_{\ell}[O]`$ is the same, except that a random oracle $O$ answers the proof calls of level $\ell$. All relations keep the real $h$.

For OWN, fix also $T_0$ and bounds on the number of honest keys and of approvals per key, and let the challenger refuse queries beyond them. Otherwise a counterpart below could list more accounts than the attacker did, and the terms of Theorems 3 and 5 would not be for the attacker's counts.

We need two hypotheses, one to go from $`G_{\ell}[O]`$ down to $`G_{\ell-1}`$ and one to go from $`G_{\ell}`$ to $`G_{\ell}[O]`$. The first speaks of a stamp's *registered relation*, which is what its id's circuit proves: the conditions of B.6 or B.8, with the verification of any children. It also involves the *round error* $\varepsilon=2^{-132}$, which bounds the probability that any one challenge rescues a cheating prover.

**Hypothesis X (one-level extraction).** In $`G_{\ell}[O]`$, let the attacker and the verifier together make $Q$ queries to $O$. Except with probability

```math
\kappa(Q)=Q\varepsilon+\frac{Q^2}{2^{257}},
```

an algorithm reads from the oracle's table, without rewinding and in time $t_X$ per stamp, a witness of the registered relation for every accepted stamp of level $\ell$. Each child in that witness is accepted, or the algorithm outputs a break.

**Hypothesis $`\mathrm{IH}_{\ell}`$ (the random-oracle heuristic at one level).** Each attacker considered in $`G_{\ell}`$ has a counterpart in $`G_{\ell}[O]`$ that takes no more time, and whose advantage is smaller by at most $`\delta_{\ell}`$.

We derive X from the correctness of the circuits at the end of this section. The other hypothesis remains a heuristic. For a fixed hash we read it for programs that someone can write down, since among all programs there is one that simply prints a collision. It is also close to its conclusion: given X and the hardness of $`G_{\ell-1}`$, it is equivalent, up to $`\kappa+\delta_{\ell}`$, to the hardness of $`G_{\ell}`$ (compare N3 of the tower theorem). What the proof below adds is that an attack which treats one level's proof calls as a black box yields an attack on the level below, and that the losses add up over the levels rather than multiply.

**Theorem 4 (transfer).** Let a classical attacker $A$ of time $\mathcal{T}$ try to cause $\mathsf{Ev}$ on a chain of at most $N$ seal slots that a validator accepts. Let the top level $L$ be

- 17 [19], if the validator skips a block proof under a cover, and the evidence of an open batch under a cover that has the batch's $\Theta$ as a leaf;
- 13 [15], if it checks the proofs in every block;
- 0, if it saw all state words, and matching statements for every uncut unit with an accepted wallet proof for each.

Assume X and $`\mathrm{IH}_0,\ldots,\mathrm{IH}_L`$. Then there is an attacker $A'$ of time $\mathcal{T}'=\mathcal{T}+(L+1)Nt_X$ with

```math
\Pr[\mathsf{Ev}]\le\mathrm{Adv}^{G_{-1}}(A')+\mathrm{Adv}^{CR}+\mathrm{Adv}^{TD}+\mathrm{Adv}^{FOLD}+(L+1)\kappa(Q)+\sum_{\ell\le L}\delta_{\ell}.
```

The first four terms are the probabilities that $A'$ causes $\mathsf{Ev}$ in $`G_{-1}`$ and that it outputs each kind of break. The number $Q$ is that of the oracle queries affordable in time $\mathcal{T}'$, plus $2^{12}N$ for the verifier. For $L=0$ there are no folds, so we do not count FOLD among the breaks, in $`\mathrm{IH}_0`$ or in the bound.

*Proof.* We first show that $A$ wins $G_L$. A sealed batch has top form under its block proof. Under a cover, we extend the path by the cover's path to the root of the block proof, or for an open batch take the cover's path to $\Theta$. For any other open batch, the validator ran the seal with the given stamps in place of $\rho$, and the argument of Lemma 9 gives match form. For $L=0$ the validator has match form by assumption.

To go from level $\ell$ to $\ell-1$, pass to $`G_{\ell}[O]`$ at a loss of $`\delta_{\ell}`$. The reduction simulates $O$ by a table and relays messages to the challenger, which makes no proof calls. The skeleton, openings, event, breaks and stamps of lower level do not involve $O$, and are passed on. The reduction applies X to the stamps of level $\ell$, at a loss of $\kappa(Q)$, and rewrites the evidence as follows.

- *A merge or wrap, of type top or payload.* Descend from the root along both the evidence's path and the witness's tree. Their inputs are equal at each depth. If the path ends inside the tree, then $\Theta$ or $d_x$ equals an output of $`H_{\mathsf{sn}}`$, which is a collision. Otherwise we reach one child, of a type that the registry allows. Keep that child with the rest of the path, and the form is unchanged.
- *Level 10.* A stamp in top form at this level is a bind stamp. Its root is an output of $`H_{\Theta}`$, so the path is empty. The witness is seal form at level 9, with one stamp at position 0, which ends at $i=N_s>0$ because no batch is empty.
- *Levels $j=9,8,7$.* The witness of each seal stamp opens its root to the same context, states and subroot as the evidence does. Replace the stamp by its children, and give child $c$ of position $\pi$ the position $8\pi+c$. That child starts at $54\cdot 8^{j-6}\pi+54\cdot 8^{j-7}c$, as required, and the parent checks that it ends later. The states chain, and the tree for $\rho_g$ is refined by two ternary levels.
- *Level 6.* The witnesses concatenate to one run of the seal, with output $\Theta$. The stretch at position $\pi$ starts at seal slot $54\pi$, so the word emitted at seal slot $i$ sits at place $i$ of the $g$ tree, and all other places hold 0. Lemma 9 gives match form, with the one payload stamp serving for every statement. That stamp has level at most 5, and has not yet been opened.
- *Level 0.* The witness gives a preimage $`s^{*}`$, which is the break TD, or else a pair $(x',\text{witness})\in\mathcal{R}$ with the root $`d_{x'}`$. In that case the path is empty and $x'=x$.

The evidence never holds more than $N$ stamps of any one level. Top form has one stamp per batch, and no batch is empty. Seal form has one payload stamp, and each stamp of its list advances $i$, which ends at $N_s$. Match form has at most one stamp per head slot. So each level extracts at most $N$ times. After level 0, a win is a win of $`G_{-1}`$ or a break. ∎

This count is the reason that the seal's levels lie above the merges of wallet proofs. Opening the seal first tells us the paths to the statements that matter, so in each merge we follow only those. In the other order we would have to extract every child of every merge, whether or not anyone had paid for it.

Theorems 2 and 3 bound the first term. For OWN this brings in $\Pr[\mathrm{FO}]$ for the real $h$, which the circuits evaluate. Theorem 5 bounds that probability with $h$ an oracle in $`G_{-1}`$, where no proof is left, so to use its bound here is one more appeal to the random-oracle heuristic.

A validator can avoid relying on recursion altogether by checking every wallet proof, which is the case $L=0$. At 89 [87] kB per payment, that takes 8.9 MB [4.35 GB] per second.

### Extraction from correct circuits

Hypothesis X follows from the lemmas of [the tower theorem](../recursion/tower-theorem.md). They read a stamp's id and level in the clear, and do not depend on what else its relation computes. So we only have to give our tower a layout that they cover.

From Section 1 of that page we take the hash calls, the list $M$, the registry's digest $\mathsf{reg}$, the verifier $V^{\circ}$ that leaves two claims, accumulators, the fold in layout S, and opened folds with their verifier $FV$. A *geometry* is a set of proof parameters. In this subsection $k$, $n$ and $c$ refer to a stamp's children, and $\mathsf{acc}$ is its accumulator. We make four changes.

- *More levels.* A proof tweak has five bits for the level and three for the registry's number, which is a constant. Its other fields stay the same, and $`P_{\ell}`$ is the set of calls under proof tweaks of level $\ell$. The hash $`H_{\mathrm{agg}}`$ is a chain as in B.1, with its own domain. This chain, the fold's calls and all other uses of $h$ in Section B, signatures included, have tweaks of other families.
- *Childless stamps at level 6.* The registry's table gives each id a type, a geometry, its levels (within the type's range in B.8) and an arity $`k\in\{0,1,2,4,8,16\}`$. A seal id has one level and $k\le 8$, and a bind id has $k=2$. An id has $k=0$ exactly if it has level 0 or 6, and this is then its only level. The geometry determines whether $k=0$. A stamp with $k=0$ has no accumulator, and its *public digest* is $\mathsf{pd}=\mathsf{root}$. For any other, $`\mathsf{pd}=H_{\mathrm{agg}}([\mathsf{id},\ell]\,\Vert\,\mathsf{reg}\,\Vert\,\mathsf{root}\,\Vert\,\mathsf{acc})`$, with one input length. The first call of the Fiat–Shamir transcript has the key $\mathsf{reg}$ and the block $[1,\mathsf{pd},\mathsf{id},\ell,0]$.
- *Children of different kinds.* For each *place* $`c<k`$, the table gives a set $\mathsf{ch}(\mathsf{id},c)$ of registered pairs (id, level). These have type payload under a payload merge, type seal and level $j-1$ under a seal id of level $j$, and type bind or top under a top id. Under a bind id they have type payload at place 0, and type seal and level 9 at place 1. The verifier $FV$ checks the stamp at each place against its set. In the order of places, it takes two claims from a childless stamp and three from any other.
- *Unused places.* Every place holds a stamp, which is verified and folded. Stamps may repeat, so a prover fills free places with copies. The witness of a seal merge has a count $1\le n\le k$, and its children in the sense of B.8 are those at the places $`c<n`$. For the other types, $n=k$.

In this layout, a stamp is accepted if $(\mathsf{id},\ell)$ is registered, $V^{\circ}$ accepts $\mathsf{pd}$ with the true values of its two claims, and its accumulator, if any, is true. A FOLD break is an opened fold with a false input claim on which $FV$, run with the real $h$, returns a true accumulator.

For $k=0$, the registered relation on $\mathsf{pd}$ is that of B.6 or B.8, with $\mathsf{root}=\mathsf{pd}$. For $k\ge 1$, a witness holds values $\mathsf{reg}'$, $\mathsf{root}'$ and $\mathsf{acc}'$, a stamp and two claimed values for each place, the fold's messages and the openings of B.8. It must satisfy four conditions.

1. $`\mathsf{pd}=H_{\mathrm{agg}}([\mathsf{id},\ell]\,\Vert\,\mathsf{reg}'\,\Vert\,\mathsf{root}'\,\Vert\,\mathsf{acc}')`$.
2. At each place, $`(\mathsf{id}_c,\ell_c)\in\mathsf{ch}(\mathsf{id},c)`$ and $`\ell_c<\ell`$. Under $\mathsf{reg}'$ and the real $h$, and with the two claimed values, $V^{\circ}$ accepts the digest $`\mathsf{pd}_c`$ formed with $\mathsf{reg}'$.
3. The fold under $\mathsf{reg}'$ returns $\mathsf{acc}'$.
4. The clause of B.8 for the stamp's type holds with $\mathsf{root}'$.

The proofs are those of [our proof system over a binary field](../zero-knowledge/hiding-binary-iop.md), and the sections named in the next assumption are on its page.

**Assumption FC (correct circuits).**

1. The registry of B.8 has the layout above, within the ranges of the tweak's fields, and a stamp that passes the validators' check is accepted.
2. For each registered $(\mathsf{id},\ell)$, a linear-time decoder maps every assignment that is valid (Section 3.3) for the public words $(1,\mathsf{pd},\mathsf{id},\ell,0)$ to a witness of the registered relation for the real $h$.
3. The verifier $V^{\circ}$ makes fewer than $2^{12}$ hash calls, and if it accepts with true values, then so does the verifier of Section 3.4.
4. Every geometry meets Rule T, on how digests feed one another, and the side conditions of Sections 3.3, 3.5 and 4.1. The round errors that Theorem 1 of that page gives for it are at most $\varepsilon$.

Those round errors rest on a bound for Reed–Solomon codes, Theorem 5.12 of [Dao, Kominers and Thaler](https://eprint.iacr.org/2026/2056).

**Lemma (typed tower).** (a) For every $h$ that meets Assumption FC, Hypothesis X holds at every level. The witness has the root of the stamp, or a collision is output. In the tower theorem's cost model, $t_X$ is the time to run $V^{\circ}$, read one transcript from the oracle's table, extract, decode, and evaluate at most three claims per place.

(b) Fix $M$, the registry's table and $\mathsf{reg}$. Let one random oracle answer the fold's calls, the chain $`H_{\mathrm{agg}}`$ and, at all levels, the transcript calls with squeeze counter 0 (all but those that extend a long challenge). It answers them in $FV$ too. Then $Q$ classical queries, counting those of $FV$, find a FOLD break with probability at most $47Q/2^{192}+Q^2/2^{257}$.

*Proof.* Lemmas D, X, F0 and F and Rule T′ are those of the tower theorem. They read an oracle's table backward. Certain fields of an input, called *windows* there, name the tweak of the call whose answer they should hold. Following these fields from a call reaches the earlier entries on which it depends, and those determine a *bad set* of answers that would help a cheating prover. We check that our four changes leave this intact.

(a) Run $V^{\circ}$ on each level-$`\ell`$ stamp of the evidence, and let $\Gamma$ be the final table of $O$ on $`P_{\ell}`$. In Lemma X, what each field names is read from the geometry, kind and position in the tweak. The tweak's encoding matters only in being injective, so the extra bit for the level changes nothing.

The bad set of a call is a function of the entries reached from it, of $\mathsf{reg}$, of the registry's table and of $M$. It reads the id and level from the first block, and takes $\mathsf{pd}$ as four public 64-bit words that name nothing, so it does not matter how $\mathsf{pd}$ is formed. Places and counts change only the table and $M$, which are fixed before the game. By FC, each bad set has density at most $\varepsilon$.

So by Lemma D, except with probability $\kappa(Q)$, no two entries of $\Gamma$ share a tweak and a digest, and no answer lies in its bad set. Lemma X then gives a valid assignment for every accepted stamp among these, and the decoder turns it into a witness. For $k=0$ its root is $\mathsf{pd}$ and there is no child.

Let $k\ge 1$. The stamp and the witness give two inputs of $`H_{\mathrm{agg}}`$ with the output $\mathsf{pd}$, under the real $h$. By Lemma 3(a) they give a collision, or $(\mathsf{reg}',\mathsf{root}',\mathsf{acc}')=(\mathsf{reg},\mathsf{root},\mathsf{acc})$. In the second case the witness contains an opened fold, over all $k$ places, on which $FV$ returns $\mathsf{acc}$. (The relation, $FV$ and the definition of acceptance all derive the form of $`\mathsf{pd}_c`$ and the number of claims from $`\mathsf{id}_c`$ in the same way.) This run reads the fold's calls, $`H_{\mathrm{agg}}`$ and proof calls of levels below $\ell$, and so never $O$.

The claim $\mathsf{acc}$ is true, since the stamp is accepted. Now evaluate the claims of any place $c$. If one is false, the opened fold is a FOLD break. Otherwise the two values are the true ones and the child's accumulator, if any, is true. So the stamp at $c$ is accepted, has a lower level, and has a type and level that B.8 allows.

(b) One field changes in the proof of Lemma F. In the first transcript call, $\mathsf{pd}$ names the last tweak of $`H_{\mathrm{agg}}`$ if the geometry in the tweak has $k\ge 1$, and nothing otherwise. This is a function of the input, so Rule T′ holds with the same ranks. The fold's call for place $c$ already reads the child's id and level from its own input, so places may differ in geometry. Copies only give a tweak several parents, which the rule allows. A complete set of reached entries fixes all the ids, hence the list of at most $3k\le 48$ claims, and each claim as in Lemma F. Lemma F0 gives at most 47 bad values among the $2^{192}$ for each challenge, and Lemma D gives the bound. ∎

By (a), Theorem 4 holds under Assumption FC and $`\mathrm{IH}_0,\ldots,\mathrm{IH}_L`$. Its term $\mathrm{Adv}^{FOLD}$ is for the real $h$, so applying (b) to it takes the random-oracle heuristic once more.

The tower theorem takes $t_X=2^{31}$ compressions, above its count for 255 circuits of the registry design's largest size, with three claims evaluated per stamp where (a) has $3k$. That figure still serves for $\mathcal{T}'$, because the proof of Theorem 4 needs to evaluate claims only for the children that it keeps. There are none at levels 0 and 6, at most $2N$ at level 10 and at most $N$ at each other level, so at most $(L+1)N$ in all.

Time is counted in [that page's cost model](../recursion/tower-theorem.md#the-cost-model): in compressions, on a RAM with free memory, with a query charged no less than it costs to simulate. So $A'$ may hold a table of up to $Q$ entries for each level, and the first four terms of Theorem 4 are taken at that memory. Since $N$ counts the seal slots of the whole chain, a century of payments makes $(L+1)Nt_X$ about $2^{73.4}$ [$`2^{82.5}`$] under covers, which is small beside $2^{125}$.

It would not be small against quantum attackers. The quantum form in Section 8 of the tower theorem counts this time among the queries. At $L=14$ its bound for supply passes 1/2 by extraction alone at $2^{27}$ parts, which here are 16 days [45 minutes] of payments. [The quantum tower theorem](../quantum-proofs/tower-quantum-theorem.md) treats longer histories of the registry design, with separate quantum and classical budgets.

Everything above is about soundness. That honest provers can climb the tower is shown in Section G.

## F. Foreign records and replay

Theorem 3 leaves one term to bound, the probability of FO, that somebody else's record lands on an honest account's slot. We bound it here, and then show that a wallet which has lost its facts can rebuild them and spend.

The attacker knows the keys behind every tag, and can make as many accounts of its own as it likes. If it could vary the victim's account too, a birthday search would match two tags in about $2^{\tau/2}$ trials. The beacon takes that side of the search away. Nobody can compute an epoch's tags before its beacon exists, and by then the listed accounts are fixed. So each trial is compared with at most $T$ tags, the bound of Section C. A miner can try another beacon, but that changes the tags on both sides, so trials under different beacons cannot be combined.

**Theorem 5 (foreign records).** Let $h$ be a random oracle, independent of Beacon. In $`G_{-1}`$, let all parties together make at most $q$ distinct classical queries to the two, counting a final check that evaluates the witnesses and the tag named in the event. Then, over all epochs together,

```math
\Pr[\mathrm{FO}]\le qT/2^{\tau}+2q^2/2^{256}.
```

*Proof.* Let Bad be the event that a fresh 256-bit answer equals an earlier answer, or one of the three aligned 32-byte fields of an earlier query to $h$. Query number $i$ has at most $4(i-1)$ values to avoid, so $\Pr[\mathrm{Bad}]\le 2q^2/2^{256}$.

Fix an epoch $e$. An *$`e`$-point* is an input $(\mathsf{tag},mk,s)$ of $h$ whose slot $s$ has epoch $e$. Condition on all oracle values outside the $e$-points. When an $e$-point is first queried, look for the earliest prior query $`h_{\mathsf{mk}}(\kappa;\beta\Vert e)`$ with answer $mk$, and if there is one, *label* the point with its $\beta$. The point is a *target* if the following also hold.

- An earlier query to Beacon returned $\beta$ on a prefix up to height $eE-256$. Take the earliest.
- $\kappa$ is the key $`\kappa_{I(e)}`$ of an account $a$ that was listed for $e$ before that query.
- The counter of $s$ lies in $[n_a,n_a+J_a]$, and $s$ is a main slot if only those count.

The number $n_a$ depends only on the prefix and on tags of epochs below $e$. So labels and targets are fixed by the transcript and the conditioning, and the fresh answer is uniform and independent of them. Each label has at most $T$ targets.

Call a pair of $e$-points *relevant* if they have the same label and one of them is a target. If $q_e$ of the queries are to $e$-points, there are at most $q_eT$ relevant pairs. In each, the later answer agrees with the earlier one on $\tau$ bits with probability $2^{-\tau}$. So some relevant pair agrees with probability at most $`T\,\mathbb{E}[q_e]/2^{\tau}`$, and the sum over $e$ is at most $qT/2^{\tau}$.

It remains to find such a pair when FO holds for $(a,s)$ and Bad does not. Let the filed part be of $(a',s')\ne(a,s)$. By (M1) and V2, its tag uses $\beta_e$ and $s'$ has epoch $e$. Without Bad, each $mk$ was the answer to a unique query before it appeared as a key, so both points carry the label $\beta_e$. Likewise Beacon returned $\beta_e$ before any query had it as a field, so the point of $(a,s)$ is a target. The two points differ: otherwise $s=s'$, and equal $mk$ would give equal $\kappa$ and hence $a=a'$. So they form a relevant pair with equal tags. ∎

### Remarks

As before, a value in brackets is for 50,000 payments per second.

**(1) What a foreign record does.** Queries help only between a beacon and the end of its epoch, about 3.8 days. An attacker who succeeds and knows the keys can steer the charge by varying $\nu$. On a main slot it can charge more than the whole supply, which burns all of the account's present and future credits, or almost nothing, which voids the approvals for that nonce. On a child slot the loss is at most $B$. The attacking part needs no funds of its own, since another part of its unit can pay the fee.

**(2) With short tags, accounts must be fixed before the beacon.** Someone who knows the keys and can choose the victim's account after seeing $\beta_e$ gets the birthday search back. It takes about $2^{\tau/2}=2^{76}$ [$`2^{80}`$] trials of four to six hashes each, within the 3.8 days. For example, a co-owner can abort the enrollment of a shared account after learning the others' contributions, which their seeds will repeat, and vary its own in the next attempt. Under our two-of-two policy a co-signer can freeze the account anyway, so the search matters for a party that supplies only view keys, and for policies with several quorums.

The remedy is to wait. An account to which someone else contributes takes $e_0$ exactly two above the epoch of its enrollment. It is then fixed before its first beacon, provided that the chain holds an honest block mined after the enrollment and below height $e_0E-256$. It can receive at once, and spend after one to two epochs.

An account derived from one seed alone need not wait. It takes as $e_0$ the first epoch of the current interval. The seed and index thus fix one candidate account per interval in advance, and the user merely names one of them. In the game, each candidate is listed at the start for the epochs $e_0$ to $e_0+16$, and for all later epochs when it is named. So each seed and index adds at most two unnamed candidates to $T_0$.

Either way $e_0$ is a date, and the device has no clock. The user must check the date that it shows, against the calendar at enrollment and against the backup at a restore, because an $e_0$ far in the future freezes all credits until then. Also, two copies of a wallet, or a wallet and its rollback, that name one index in different intervals make two accounts, and a restore with one date misses the credits of the other. For an account derived from one seed, a restore that lacks the date can try every past interval (6.4 per year, at most 729), which multiplies its search for credits and tags by their number.

**(3) Full tags need no oracle.** At $\tau=256$ a foreign record gives a collision, since the two inputs of $`h_{\mathsf{tag}}`$ differ as at the end of the proof, or else an earlier hash collides. So $\Pr[\mathrm{FO}]\le\mathrm{Adv}^{CR}$, whatever the beacon and whenever the account was listed. This reduction too runs the game once and searches its output, so by [the one-run lift](../../12-quantum-proofs.md) the bound holds against the same quantum attackers as Theorems 2 and 3. Full tags cost 13 [12] more bytes per payment.

With full tags, the first two conditions of OWN can go altogether. Let OWN′ be the same event with the third condition kept and, in place of the other two, only that $a$ was listed for $e$ at some time. Neither the proof of Theorem 3 nor the argument above uses more, so in $`G_{-1}`$ we have $\Pr[\mathrm{OWN}']\le\mathrm{Adv}^{CR}+\mathrm{Adv}^{SIG}$, where one reduction outputs whichever collision arises.

Corollary 7 then needs no $J_a$ and no early listing. If $a$ is listed for every epoch from $e_0$ on and OWN′ holds for none of its slots, then every hit link and filed child on a path from the genesis agrees with an approval, and the last paragraph of that proof gives the rest. Theorem 4 applies to OWN′ as it does to OWN, with its hypotheses taken for this event. Nothing is asked of Beacon either, so this game can do without it, as the game for SUP does, and read $\beta_e$ from the chain. By the one-run lift, the bound on OWN′ then holds against quantum attackers that make only their List and Approve queries classically, and compute block hashes in superposition.

**(4) Short tags are too short for quantum attackers.** We prove no quantum bound below full width, but Grover's search for one of $T$ targets nominally takes $(2^{\tau}/T)^{1/2}$ steps. With the values of $T$ from Section H, that is about $2^{63.6}$ [$`2^{63.1}`$] if there are as many targets as an epoch has payments, $2^{60.5}$ [$`2^{60.0}`$] for the main slots of all active accounts, and $2^{57.5}$ [$`2^{57.0}`$] with their child slots. All three are below the $2^{64}$ quantum queries for which P1 is sized, and far below the $2^{85}$ of a generic quantum search for a 256-bit collision.

These counts take the steps one after another, and look up the $T$ tags in superposition at no cost. But the 3.8 days of remark (1) have only $2^{48.2}$ nanoseconds. At one step per nanosecond the search must be split over many machines, and we estimate its total at $2^{\tau}/(2^{48.2}T)$ steps. That is $2^{78.9}$ [$`2^{77.9}`$], $2^{72.8}$ [$`2^{71.9}`$] and $2^{66.8}$ [$`2^{65.8}`$] in the three cases. P1, however, counts queries without a limit on depth, and no bound of ours for short tags uses one. So short tags serve only against classical attackers.

**(5) A planted prefix only delays.** The string $\mathsf{back}$ has just 48 [56] bits. A tag with that prefix, planted in $`R_{e-1}`$, invalidates by V3 the one spend that relies on it. That spend waits until $`K_{e-1}`$ is under an anchor ($b\ge eE+16$), and then uses a Miss.

### Replay

We have let validators prune state words on the ground that a fact is only a cache. To justify this we show that a wallet can *replay*: walk again from its first slot, claim its credits and pay, using no state word and no earlier fact. Unless its history is very long it needs no sealer either, because the result fits in the open batch.

**Proposition 10 (replay).** Let $b\ge eE+16$ be a grid height of an epoch $e\ge e_0$. Suppose that the walk $l$ of $a$ in $\Lambda_b$ exists and ends inside the key tree, and that no absent tag on it, main or child, is $0$ or $2^{\tau}-1$. Let the wallet hold the keys, the chain data that remains after pruning, and openings of nonzero credit words of $a$ in blocks up to $b$, with total value $C$. Suppose that $C$ and the sum of $\mathsf{cost}+kB$ over the hit links of $l$ are below $2^{63}$. Let $N_r$ count one step for each link, each child of a link in a closed epoch, and each of these credits.

(a) Init and $N_r$ steps give a fact from $(e_0,0)$ to the end $(e,n)$ of $l$, with $\mathsf{C}=C$ and

```math
\mathsf{D}=\mathsf{lo}(l_{<})+\sum(\mathsf{cost}+kB),
```

where $`l_{<}`$ consists of the links of closed epochs and the sum is over the links of epoch $e$.

(b) If $N_r$ is at most 38,836 [37,303], these steps fit in $w\le 511$ work statements.

(c) In $`G_{-1}`$ outside collisions, suppose in addition that $b\ge eE+64$, and that the wallet has signatures under both keys for the nonce $n$, with $\gamma=0$, on an effect with $k=0$ that meets the rules of B.6 for outputs, carriers and expiry, and whose $X$ is as V5 requires. Take a fee level that is within the cap and meets V4, and suppose that $\mathsf{D}+\mathsf{cost}\le C$ for this payment. Then the work statements and one main pay part form a unit. It is valid in the open batch, with $\bar{b}=b$, of any block $t>b+1$ of epoch $e$ that has room for it and in which $`\mathsf{tag}_a(e,n)`$ is free.

*Proof.* (a) Every tree but the $g$ trees is a function of the data that remains, and the roots $\rho_g$ remain. Follow $l$. A hit link has a forest path. A null link has an epoch $`e'<e`$, whose directory leaf is set because $(e'+1)E+16\le b$. Its tag is absent and lies strictly between $0$ and $2^{\tau}-1$, so some leaf of $`K_{e'}`$ has it between adjacent keys. After a Hit in a closed epoch, take the new hold and settle all $k$ children in order. Each is filed or absent, so the link contributes $\mathsf{up}=\mathsf{lo}$. The walk cannot end in a closed epoch. Then claim the credits by increasing position, from $p_0=0$. No sum overflows, by the bounds on the two totals.

(b) Cut the steps into groups of 76 [73]. A group touches at most 76 consecutive epochs, and hence at most six intervals, whose keys the work circuit can open. Chain the groups by ports, choosing $r$ so that $st'\ne 0$.

(c) The pay part loads the last port. The unit has at most $511+1+16$ seal slots, and $\mathsf{bk}$, its flag, equals 0. The pool test of V5 is not used in the proofs of Theorem 2(a) and (b), and those proofs are thus valid for the chain extended by this unit. Part (b), applied before the filing, yields $`\text{pool}\ge\mathsf{cr}_a-\mathsf{out}_a`$, and part (a), applied after it, yields $`\mathsf{out}_a+\mathsf{cost}\le\mathsf{cr}_a`$. Hence the pool contains $\mathsf{cost}\ge\mathsf{fee}+\mathsf{pub}$ and the test succeeds. By assumption, V2 and V4 hold, as do the other conditions of V5. ∎

To turn this unit into a payment, the wallet needs a complete proof system (Proposition 13) and a miner who will include it. The miner keeps none of the minimum fee for the open batch, so it has to be offered more. One stamp of level 3, with arities 16, 8 and 8, holds all of the wallet's proofs. Under Corollary 7, $\mathsf{D}$ is at most the approved amounts and fee caps plus the current epoch's reservations, so what the wallet loses is the fee for its work statements, $2w$ fee units at the minimum. A history too long for (b) needs another funded account, whose pay part saves the last port as a fact output for the next unit to load.

## G. Paying for the seal, and making its proofs

Every seal slot takes work to prove, and a cut part takes room in a block although its fee is never collected. The block rules put a price on both.

**Lemma 11 (seal slots and cuts are paid for).** In $`G_{-1}`$ outside collisions, every seal slot of an uncut unit is covered by one fee unit paid from credits or transparent inputs, and every cut part by one fee unit burned by the miner.

*Proof.* A part has $w+1+\lfloor\omega/2\rfloor\le 1+\omega+2w$ seal slots. Apply V4, Theorem 2(a) and V1. ∎

The sealer's work on cut parts remains unpaid. An attacker can cause such work, and force cuts on the miner, by sending conflicting spends to many sealers and paying only for the one that is filed. Routing spends by their tags limits how far this goes.

**Lemma 12 (cuts under a sealer policy).** Suppose that a unit of a single part without $X$ goes only to the $r$ sealers of its tag's prefix, that all other units have at most four parts and go to the same $r'$ further sealers, and that each sealer makes one conflict-free batch per block. Then one tag filed from these batches forces at most $r-1+4r'$ cut parts in its block.

*Proof.* The tag occurs in at most one unit of each of these $r+r'$ batches, and one of those units is filed. The others have at most $r-1+4r'$ parts if the filed unit came from the first $r$ sealers, and at most $r+4(r'-1)$ otherwise. ∎

At $r=r'=2$ the bound is nine cuts for one fee, which an attacker reaches if the miner files the single part. Rule V1 allows one part in eight to be cut, so as little as 1.4% of a block's fees can then fill that allowance, and beyond it batches must be dropped or sealed again. Redundancy has a cost without any attacker too. The honest sealers of one prefix hold nearly the same payments, so one batch wins and the sealing is done $r$ times. Whether miners would choose to seal at all is an open question.

### The tower is complete

A circuit verifies each child in a single fixed geometry, and the registry therefore needs an id for every combination that occurs. Six geometries suffice: wallet proofs use two, $s$ and $l$; level 6 uses one, $q$; merges use one, $M$; and the two wraps that shorten a proof use $W$ and $F$. Altogether the table holds 21 ids.

| Type | Levels | Geometry | Children |
|-|-|-|-|
| Pay and fund for each $\omega$, and work (9 ids) | 0 | $s$ or $l$ | none |
| Payload (2 ids) | 1 | $M$ | 16 of geometry $s$, or 16 of $l$ |
| Payload | 2 to 5 | $M$ | 8 payload stamps of geometry $M$ |
| Seal | 6 | $q$ | none |
| Seal (3 ids) | 7, 8, 9 | $M$ | 8 seal stamps of the level below |
| Bind | 10 | $M$ | a payload and a seal stamp of geometry $M$ |
| Top | 11 and up | $M$ | 8 bind or top stamps of geometry $M$ |
| Top | 11 and up | $M$ | 8 of geometry $F$ |
| Wrap (2 ids) | 12 and up | $W$, $F$ | one of geometry $M$, or one of $W$ |

**Proposition 13 (the tower is complete).** Assume that, for each id, every witness of the registered relation encodes to a valid assignment in that id's geometry, and that the proof system yields an accepted proof for every valid assignment. Then one can make the stamps below from accepted stamps and the statements behind them.

- (a) A bind stamp for any nonempty list of statements with wallet proofs on which the seal has a run of at most 20,736 seal slots.
- (b) A block proof of level 13 [15] over any number of bind stamps from 1 to 8 [512]. (There is no block proof for a block with no sealed batches.)
- (c) A cover of level 17 [19] over the block proofs of 32 blocks and the $\Theta$ of their open batches, if at least one of these exists.

*Proof.* If the children of a stamp are accepted, then every input claim of its fold is true, and running the sumcheck honestly returns a true accumulator. Hence a parent can be proved whenever its children carry the ids and levels given in the table and the clause of B.8 holds. Copies fill any free places.

(a) Since the seal reads each statement by a separate path, the order under $\rho$ is free. We sort the wallet proofs by geometry and then merge groups of 16. Two geometries cost at most one group more than one would, so the result is at most $20{,}736/16+1\le 8^4$ stamps of geometry $M$, which levels 2 to 5 gather under one root, and no path in that tree is longer than $4+4\cdot 3=16$ nodes. Split the run into stretches of 54 seal slots, all full except possibly the final one. There are at most $384\le 8^3$ of them, and levels 7, 8 and 9 join them. Each child begins where B.8 says it must, since all the children before it are full.

(b) A stamp of geometry $M$ at level 11 [13] comes from one level [three levels] of merges, and then the two wraps are applied.

(c) The evidence of an open batch contains at most 64 stamps, none above level 3. Those at level 0 are merged at level 1, grouped by geometry. This leaves the count of stamps no larger, puts every stamp in geometry $M$, and keeps paths at 10 nodes or fewer. Levels 4 and 5 bring them to one root, from which the construction of (a) continues up to a bind stamp. The bind stamps, of which there are at most 32, are merged into at most four stamps of level 11, and the block proofs into at most four of level 14 [16]. A merge at level 15 [17] combines all of them, and the two wraps come after. ∎

For the sizes behind the first hypothesis, see Section H. The ten circuits without children are built and [fit their geometries](../../code/systems/thin-ledger/circuits/counts.out), and so do the wraps and the merges of payload and top stamps. A seal merge or a bind adds openings of at most 121 calls, which is within the room that a merge of eight leaves unused.

## H. Costs and bounds

The counting for this section, and for the figures in B.2 and Sections D to F and I, is done by [a script](../../code/systems/thin-ledger/sizes.py), which works from the [hash calls](../../code/systems/thin-ledger/circuits/counts.out) and [times](../../code/systems/thin-ledger/circuits/bench_times.out) of our circuits. Timings are on one core of a Xeon 8375C. Every proof has a round error of $2^{-132}$. As earlier, a pair of figures is read as the value at 100 payments per second followed, in brackets, by the value at 50,000. An epoch then contains $N_e=2^{24.9}$ [$`2^{33.8}`$] payments, and we set the batch size to 7,500 [14,648] parts. Tags are full except where noted.

### Bytes

A payment with one output and no memo takes these bytes in a new block.

| Item | Bytes |
|-|-|
| Tag, 48-bit ciphertext and the byte of small fields | 39 |
| Delivery header | 9 [10] |
| Credit word and state word | 64 |
| A fact output on one payment in 64, which the wallet picks pseudorandomly | 0.64 [0.66] |
| The string $\mathsf{back}$, in 76 of an epoch's 4,096 blocks (64 anchors, 9 blocks of age and 3 of delay) | 0.11 [0.13] |
| Saved by sorting a batch's units by first tag, with Elias–Fano coding | −1.36 [−1.48] |
| Total | 111.4 [112.3] |

Pruning drops the state word, and leaves each payment its share of $\rho_g$ and of a 67 kB cover for every 32 blocks. The next table varies the widths. The second and third rows serve only against classical attackers (Sections F and I), and the third also rests on Lemma 14. For P2 we have only counted bytes, and slightly too few, since the constants in [the quantum bounds](../../conventions.md) call for digests of about 50 bytes where we count 48.

| Profile | Tag bits | Word bits | In a new block | After pruning | Compressed window, GB |
|-|-|-|-|-|-|
| P1 | 256 | 256 | 111.4 [112.3] | 79.7 [80.3] | 0.90 [430] |
| P1 | 152 [160] | 256 | 98.4 [100.3] | 66.7 [68.3] | 0.50 [246] |
| P1 | 152 [160] | 128 | 66.1 [68.1] | 50.4 [52.1] | 0.50 [246] |
| P2 | 384 | 384 | 159.7 [160.6] | 112.6 [112.6] | 1.4 [676] |

The figures for a new block leave out the block proof, which has 67 kB, or 52 kB if one more level of recursion is spent on shrinking it. Its share is 7–9 bytes at 100 payments per second and about 700–900 at one per second. The smaller proof takes three wraps, 3.7 s in all, against 1.2 [1.1] s for two. It needs two geometries that Section G does not list, so Proposition 13 and the levels of B.8 and Theorem 4 are for the larger one.

The figures also leave out the two extension bytes of spends with work statements, about 0.4 on average, and cut parts, each of which takes 36 bytes (2 for its index, 2 for its layout and 32 for $u$) and its state word.

The open batch can cost far more. When full, it adds about 24 bytes to every payment at 100 per second if it comes with one stamp, a merge of 177 kB. With 64 unmerged wallet proofs it adds about 760, so that as little as 128 fee units can put 5.7 MB into a block. Nearly all of these bytes are stamps. A statement's commitments can be sent in place of its part's words, and validators can compute the paths, so we count only 4.5 extra bytes per statement, as for the walk without the seal below.

Checking the stamps also consumes time. A wallet proof needs 5 ms to check, and a merge or block proof roughly 60 ms. Checking 64 wallet proofs therefore needs 0.3 core-seconds, and checking 64 merges about 4.

A first payment to someone needs a carrier part with a handshake of 816, 1,136 or 1,616 bytes and a 120-byte token, as in Section 10 of [the registry design](registry-specification.md). That is 1.0, 1.3 or 1.8 kB in all, where [Tachyon](../../09-delivery.md) posts an ML-KEM ciphertext of 0.8–1.6 kB. On a ledger this thin, handshakes soon dominate the bytes after pruning, shown here at 100 payments per second.

| Payments that are first contacts | 1% | 3% | 10% | 50% | 100% |
|-|-|-|-|-|-|
| ML-KEM-512 | 90 | 110 | 181 | 588 | 1,095 |
| ML-KEM-768 | 93 | 120 | 213 | 748 | 1,415 |
| ML-KEM-1024 | 98 | 134 | 261 | 988 | 1,895 |

The carrier is a pay part of its own, with its own approval and proof. With its bytes counted as memos, V4 asks 17, 22 or 30 fee units for it, which the fee levels of B.2 round up to 20, 24 or 32. A plain payment takes 2. Under the carrier rule the carrier must lie under the payment's anchor, so the payment follows it by 10 to 17 blocks, with or without vouchers.

### Where the saving comes from

The registry design takes 342 bytes for a payment with two inputs and two outputs. To see how much of the way from there to 111.4 is due to the walk and the seal, we count the bytes of three nearer designs, with our widths of tag, header and word. Our theorems do not cover these designs.

- *Notes and nullifiers, with our seal.* Two tags, a credit and a change output take about 142 bytes. Spends do not wait for one another, and there is no need for vouchers or replay.
- *An account that consumes its state, with our seal.* It publishes an evolving identifier in place of the tag, and needs five further bytes of state but no fact outputs. That makes 115.8 [116.7] bytes, none of which can be pruned. Against it, the walk saves 4.4 bytes in a new block and 36 after pruning, the latter at the price of replay at a restore.
- *The walk without the seal.* Parts publish $cm$ and $st'$ directly. Each merge hashes a second tree over the $st'$, and the ledger keeps its root and the mask, so the $st'$ can still be pruned. That makes 115.9 [116.8] bytes in a new block and 84.2 [84.8] after pruning. It has no seal levels and no resealing. If the second tree is binary, like the one under $\rho$, a Load climbs up to 16 nodes where the $g$ tree takes 10 calls, which adds up to 24 calls to the four long steps of a pay proof.

So with 256-bit words the seal is worth about 4.5 bytes per payment, and 36.5 per work statement, which would also have to publish its $st'$. Those 4.5 bytes are the anchor (10 bits), the class (2 bits), and up to 3 bytes of the map that locates a part in the tree of merges (Section 7 of the registry design).

Designs that deliver payments off chain post less. [Nick, Eagen and Linus](https://eprint.iacr.org/2025/068) need 64 bytes in Shielded CSV, and [Daix-Moreux and Zhang](https://eprint.iacr.org/2025/1300) about 4 in PlasmaFold, where senders are public. Their wallets rely on data that is not on the chain. We keep amounts and delivery on chain so that a wallet can be restored from it, though our restore too needs more than the seed, and part of it is a sketch (Section I).

### Storage and validation

Sorted and compressed, a tag in the window takes $(\tau-\log_2N_e+2)/8$ bytes, which is 29 [28] for full tags and 16 for short ones. The table above gives the window at mean load, and the caps of V0 allow about twice as much. Uncompressed it is 0.98 [492] GB. For the first 576 blocks of an epoch, validators also hold 0.1 [46] GB of compressed prefixes from the epoch before.

For a one-output part, validators compute around six hashes: one for $\mathsf{bd}$, two for $u$, one for $\theta$, and the part's share of the trees. They must also build $K_e$ within 16 blocks of the close of an epoch, a job of $2.3\cdot 10^7$ [$`1.2\cdot 10^{10}`$] hashes. The registry design's prototype builds its sorted trees at [13 million keys per second](../../code/systems/registry-specification/tile_bench.out), a rate at which this work occupies 2 [1,200] core-seconds.

The archive grows by 0.25 [127] TB per year. Servers that supply wallets with paths also hold one epoch of state words, 1.0 [492] GB, and the epoch trees. These can be rebuilt from the archive, and take one compressed tag per payment, or an index of 3.1 [4.2] bytes. Our fees pay for none of this service.

### The wallet proof

Apart from signatures, a wallet proof is mostly Merkle paths. A forest path takes 38 [40] hash calls: 10 in the batch's tree with its leaf, 2 for the batch node, and 4 [6], 8, 1 and 13 for the tiers above. A long step adds 9, of which 5 read the mask and 4 are shared among the rules. A short step takes 4 calls and a path in $K_e$, so 20 [26], and a run of seven shares one directory path of 9.

| Part of a pay proof with one output | Hash calls |
|-|-|
| Four long steps, at 47 [49] each | 188 [196] |
| Two runs of seven short steps, at 149 [191] each | 298 [382] |
| The carrier rule | 39 [41] |
| Statement, account, two key paths, tag, new fact, $`z_{in}`$, output, effect and trapdoor | 49 |
| Two [ladder hypertree signatures](../signing/ladder-hypertree-signatures.md), at 640 each | 1,280 |
| Total | 1,854 [1,948] |

Any unforgeable signature scheme satisfying B.2 could replace this one. A second output requires 43 [45] additional calls, and short tags would save 14. Section G's geometries are as follows.

| Geometry | Room, in calls | Holds | Calls used | Proving | Proof |
|-|-|-|-|-|-|
| $s$ | 1,951 [2,175] | pay, two outputs | 1,897 [1,993] | 0.23 [0.33] s | 89 [87] kB |
| $l$ | 3,711 | work | 3,692 [3,699] | 0.85 [0.88] s | 90 kB |
| | | pay, 32 outputs | 3,176 [3,332] | | |
| $q$ | 1,951 | 54 seal slots | 1,934 | 0.22 s | 89 kB |
| $M$ | 25,087 | 16 wallet proofs | 24,208–24,544 | 1.2–1.4 s | 177 kB |
| | | 8 merges | 23,461 | 1.9 [1.8] s | |
| | | 8 block proofs | 12,053 | 1.4 s | |
| $W$ | 3,231 | one merge | 2,998 | 0.6 s | 92 kB |
| $F$ | 1,663 | one wrap | 1,616 | 0.6 [0.5] s | 67 kB |

These times are for provers that expand a seed, which adds a PRF term to Theorem 6. The true randomness that the theorem assumes comes to 13 [23] MB per attempt in geometry $s$ and 76 MB in $l$. At the 9 MB per second that [the proof system's page](../zero-knowledge/hiding-binary-iop.md) measures for RDSEED, drawing it takes 1.5 [2.6] s and 8.4 s, which can be spent in advance. Variant (e) on that page draws 382 kB in place of 13 MB at its main shape, and adds $2^{-127}$ per attempt to the advantage.

### The seal

A seal slot uses 35 hash calls, mostly for the statement (6) and for the paths to $\rho$ (16) and $\mathsf{AH}$ (6). A proof of 54 seal slots also spends 31 on its portion of the $g$ tree and 13 on its states. A merge at levels 7 to 9 opens the roots of eight children and hashes its own, at 13 calls apiece, and joins their subroots with 4 calls, for a total of 121 calls, not counting its children's verifiers.

Merging wallet proofs 16 at a time and then 8 at a time uses 94 [101] core-ms per payment. If each merge of the seal is counted as a full one, a seal slot costs 7 core-ms, an extra 8% [7%]. With that accounting, sealing a block's payments once needs roughly 54 [28,000] core-seconds.

### Catching up

A wallet anchors at the latest grid height lying more than 8 blocks below the tip, and a main spend requires the previous one to sit under its anchor. The next grid height falls 0 to 7 blocks after that spend, the tip has to be 9 blocks past it, and the new spend enters the block following the tip. Main spends are therefore 10 to 17 blocks apart.

The pay circuit's fourteen short steps cover 14 idle epochs, or 50 days. Beyond that a spend needs a work proof, which doubles its minimum fee and the number of proofs to merge. An idle year takes two work proofs and 103 paths. If the gaps between spends are exponential with a mean of $\mu$ days, we estimate that idling calls for a work proof with probability $\exp(-14.5\cdot 3.556/\mu)$, an epoch being 3.556 days. An account's first spend fares worse, because its walk starts at $e_0$, up to 15 epochs before the account was named.

| Mean gap | 14 days | 30 days | 90 days |
|-|-|-|-|
| First spends that need a work proof | 30% | 50% | 77% |
| Later spends that need one | 2.5% | 18% | 56% |

These rates count idling only, and assume that the wallet fetches the path of each state word in the 3.6 days before it is pruned. After one missed fetch it starts from the fact before, and repeats that spend's steps with one more Hit. A wallet that never fetches in time needs work proofs on almost every spend, or a server that keeps state words, or a fact output on every spend, which raises the bytes after pruning to 120 [122].

Once its state words are gone, a restored wallet replays from its last fact output, fetching the paths privately. That output is 63 debits back on average, and 292 at the 99th percentile. With one debit and one credit per week, the average takes four work proofs. The wallet can open the output only if its randomness $r$ was derived from the seed and the fact, and the host built the fact as specified. Otherwise it replays from its first slot. For $10^4$ debits and $10^4$ credits over ten years, that takes 277 [289] work proofs, about four minutes of proving and 554 [578] fee units.

### Bounds

We give each bound in bits, as $\log_2$ of the number of classical queries at which it reaches 1/2 in the random-oracle model. To read these figures for BLAKE3 is to assume that [its calls under our keys and tweaks](hash-modes.md) act as a random oracle. With full tags, a foreign record is a collision, at 128 bits. In Theorem 3 the term for [the signatures](../signing/ladder-hypertree-signatures.md) is then the larger one. For random functions and $2^{30}$ keys, the scheme's games inside a circuit contribute $2.22\cdot 2^{-128}$ per query, or 125.8 bits, plus the additive term of B.2. Under short tags, Theorem 5 gives the following.

| Targets | $T$ | Bits |
|-|-|-|
| One account with $J_a=3$, and its child slots | 260 | 127.0 |
| As many main slots as an epoch has payments | $N_e$ | 125.8 [125.1] |
| The main slots of all active accounts | $67.5N_e$ | 120.1 [119.1] |
| The same with their child slots | $65\cdot 67.5N_e$ | 114.0 [113.1] |

The factor 67.5 is an estimate. A mean gap of 30 days between spends makes $8.44N_e$ active accounts, and we give each $J_a=3$ and one unnamed candidate, or eight main slots in all. The last row is the one that Corollary 7 needs to protect them all, and the signatures' term $\mathrm{Adv}^{SIG}$ comes on top of it.

The true $T$ may be larger, at a cost of one bit for each doubling. Named accounts stay listed, so $T_0$ grows with all accounts ever made. In the first epoch of an interval two unnamed candidates can be listed (remark (2) of Section F), which makes twelve main slots and costs 0.6 bit. And $J_a$ is fixed for an account's life, while Corollary 7 counts three epochs. With exponential gaps of mean 30 days and one approval per spend, about 31% of accounts exceed $J_a=3$ at least once in ten years, and the corollary then no longer covers them. Taking $J_a=7$ costs one bit and lowers this to $4\cdot 10^{-6}$. An account that spends every ten blocks needs $J_a$ near $3E/10\approx 1{,}200$. Full tags need no $J_a$ (remark (3) of Section F).

On the other hand, the game hands the attacker every account's keys $nk_I$. Whether only the tags that have been shown count as targets when the keys stay secret is an open question.

For supply integrity, take Theorem 4 with no loss for the random-oracle heuristic ($`\delta_{\ell}=0`$), and with a generic term $Q^2/2^{257}$ for each of $h$, B2, the block hash and, if $L>0$, the fold. At $\varepsilon=2^{-132}$ this gives 127.0 bits for a validator that checks every wallet proof ($L=0$), 125.6 [125.5] for one that checks every block's evidence, with $L$ at 13 [15], and 125.4 [125.3] for one that relies on covers, with $L$ at 17 [19]. The seal's levels cost little, since the same count gives 125.6 for the registry design's tower, which has $L=14$ and no seal.

## I. Short words, privacy and limits

### Short words

The two words are 64 of a payment's bytes, so it is tempting to halve them. A bare 128-bit commitment can be opened in two ways after about $2^{64}$ hashes. But a word is keyed by $\sigma$, which the seal derives from all of the batch's commitments through the chain $\chi$ (B.7). Changing a commitment changes the key, so an attacker must settle on the first value behind a word before it can search for a second. [Aguilar-Melchor et al.](https://eprint.iacr.org/2023/492) similarly shorten the digests in a batch signature's Merkle tree by salting it.

Truncate words to $n$ bits, and make two changes. Load, Claim and the carrier rule get the index $i$ from the path, and the evidence for a batch opens $\sigma$ too. A chain $\chi$ from $\mathsf{nil}$ is *well formed* if its tweaks assign each pair $(\mathsf{kind},i)$ at most one value. The evidence lists the inputs of a well-formed chain with $`\sigma=h_{\mathsf{fin}}(\chi;i\Vert ci)`$, a chain that assigns the $st'$ and $z_o$ of each matching statement to its index. The chain of any run of the seal has this form, and hence the list is carried through Lemma 9 and Theorem 4. At $L=0$ the validator must see it.

**Event SW.** Among the evaluations at hand are a well-formed chain behind some $\sigma$ that assigns $z$ to $(\mathsf{kind},i)$, and a value $z'\ne z$ with a word $`\mathsf{W}_{\sigma}(\mathsf{kind},i,z')`$ that coincides on $n$ bits with the word of $z$.

In Section D, only Lemmas 4(b), 6 and 8 and Theorem 2(c) rely on two words being equal. They do so to move from an opening to the value in a matching statement. The step is sound unless SW occurs, which means that Theorems 2 and 3 hold for short words with $\Pr[\mathrm{SW}]$ added.

**Lemma 14 (short words).** Assume that $h$ is a random oracle, and that all parties between them make at most $q$ distinct classical queries, counting among them a final check that evaluates everything named in the event. Then $\Pr[\mathrm{SW}]\le q/2^{n}+2q^2/2^{256}$.

*Proof.* Reuse the event Bad from the proof of Theorem 5, and condition on every oracle value other than those at inputs with tweak $\mathsf{w}$. At the first query to such an input $(\sigma,\mathsf{kind},i,z')$, search the earlier queries for a well-formed chain behind $\sigma$, choosing for each answer the earliest query that returned it. If there is one, and it assigns some $z\ne z'$ to $(\mathsf{kind},i)$, pair the input with $(\sigma,\mathsf{kind},i,z)$. The transcript and the conditioning determine the pairs, of which there are at most $q$. Within each pair the later answer matches the earlier one on $n$ bits with probability $2^{-n}$. If Bad does not occur, each link of a chain, and after it $\sigma$, is returned as the answer to a unique query before any query takes it as a key. Hence in SW the chain is already complete before either word is queried, and the two inputs end up paired. ∎

The bound equals 1/2 at $2^{126.3}$ queries when $n=128$. The circuits compute $h$, so applying the lemma invokes the random-oracle heuristic. Supply integrity then depends on this joint second-preimage property in addition to collision resistance. A second value falls to Grover's search after around $2^{64}$ steps, and the search has no deadline, because a credit word remains on chain. Short words are thus, like short tags, adequate only against classical attackers. A payment with both shortenings comes to 66.1 [68.1] bytes.

### What statements hide

A sealer has a wider view than the chain: it sees every statement, and the wallet proof that goes with each. We prove that these reveal nothing that is not on a list of leaks. The attacker knows none of the keys $nk_I$ of the accounts concerned and operates none of their hosts. It is free to pay them, to be paid by them and to build the chain, and it chooses what they do.

**The game.** The challenger maintains honest accounts whose keys $nk_I$ are uniform and independent. The attacker chooses each account's $e_0$ and is given $a$, $kr$ and $\mathsf{pol}$. It makes adaptive queries of two kinds. An *address* query gets back $`H_{\mathsf{pk}}(d,a)`$ for an account that it names and a new uniform $d$. A *statement* query hands over a list of blocks, and the challenger computes the structures of B.4 from them by itself. The query also specifies an anchor, an account, the rules to apply, each with the places on the chain that it reads, and the spend and its outputs. The query refers to the strings $d$, $r$, $rcm$ and salt by number, with each kind numbered separately, and the challenger samples each uniformly when it is first named. Alternatively, the attacker can give the value of such a string outright. The field that the string hides is then *open*. Each unused $\mathsf{back}$ with $\mathsf{bk}=1$ is drawn by the challenger, which answers with the statement and a wallet proof.

The attacker is *passive*, in this sense: under any tag that the challenger has shown, its blocks contain only entries $(y,\mathsf{lv},\nu)$ that the challenger made for that tag. This lets the challenger decide, as a wallet would, whether to answer, without consulting values that it has not shown. A Hit or Settle of a filed entry has to read one of its own entries for that account, slot and beacon, at the plaintext it logged. A tag is treated as absent if it has never been shown, or if it has been shown, is not in $R_e$ and is neither $0$ nor $2^{\tau}-1$. Comparisons of words, ports and notes go through the shown values and the logged openings. The challenger refuses a query that fails any check when read in this way, and it stops if it accepts one whose witness is invalid. Let $N$ be the number of proof attempts, $n_s$ the number of times across all queries that an unshown tag is treated as absent, and $n_R$ the largest number of tags in an epoch.

**The leakage** of a sequence of queries is this function of the queries and of the answers given so far:

1. The set of queries that get an answer. For every statement, its class, mode, $\omega$, flags, $b$, $an$, $\mathsf{epd}$, $\mathsf{pub}$, $\mathsf{lv}$ and $\mathsf{bd}$, which of its outputs are carriers, and which of $\mathsf{port}$, $\gamma$ and $`z_{in}`$ are zero. For every open field, its input, in which a value of item 2 is named by its class.
2. Which of the other values share an input. The values in question are the addresses, the full tags $`h_{\mathsf{tag}}(mk_e;s)`$ behind every $\mathsf{tag}$ and every $\mathsf{back}$ in use, and the digests in $st'$, $\mathsf{port}$, the $z_o$ of notes and facts, $`z_{in}`$ and $`\mathsf{eff}^{*}`$, with the lists of effects behind each $\gamma$.
3. The XOR of the plaintexts of any two records that share account, beacon, slot and $\nu$.

The *simulator* $\mathsf{Sim}$ holds, as advice, a preimage $`s^{*}`$ such that $`H_{\mathsf{td}}(s^{*})=0`$, and for each circuit one fixed pair in $\mathcal{R}$, made with its own account and chain. It builds each $kr$ over uniform leaves and each $\mathsf{pol}$ from signature keys of its own. It draws a uniform string for each class of equal inputs in item 2, each unused $\mathsf{back}$ with $\mathsf{bk}=1$, and the first $y$ of each class in item 3. The remaining values of $y$ follow by XOR, each carrier from $\mathsf{bd}$, each open field from its input and each $\gamma$ from its list. $\mathsf{Sim}$ proves every digest through the trapdoor branch, with the fixed pair.

**Assumption PRF.** The following are multi-user PRFs against non-uniform attackers: $`(H_{\mathsf{nk}},H_{\mathsf{k}})`$ keyed through $nk$; $`h_{\mathsf{mk}}`$ keyed by $\kappa$; $`(h_{\mathsf{tag}},h_{\mathsf{pad}})`$ keyed by $mk$; and $`H_{\mathsf{pk}}`$, $`H_{\mathsf{st}}`$, $`H_{\mathsf{cm}}`$ and $`H_{\mathsf{eff}}`$ keyed through $d$, $r$, $rcm$ and the salt. $\mathrm{Adv}^{PRF}$ denotes the sum of the seven advantages.

All these keys have 256 bits, and a generic quantum search for one of $U=2^{40}$ keys takes about $2^{108}$ queries. Against non-uniform attackers an advantage cannot be as small as that of a key search. With $U$ keys and $S$ bits of advice, [a generic test](../signing/preimage-proof-signature.md#one-wayness) reaches about $`0.4\sqrt{US/2^{256}}`$. The reductions below add only $`s^{*}`$ to the attacker's own advice, since the fixed pairs can be computed.

**Theorem 6 (statements hide the rest).** Assume that $`s^{*}`$ exists, that witnesses of either branch encode to valid assignments, that the wallet geometries $s$ and $l$ are hiding shapes, and that provers draw fresh true randomness for each attempt. Then no passive attacker can distinguish the challenger's answers from those of $\mathsf{Sim}$, run on the leakage, with advantage greater than

```math
\sqrt{2N\kappa_{\mathrm{wi}}}+\mathrm{Adv}^{PRF}+n_s(n_R+2)/2^{\tau-56},
```

where $`\kappa_{\mathrm{wi}}`$ is the largest bound on relative entropy (the $\kappa$ there) given by Theorem 4 of [the proof system's page](../zero-knowledge/hiding-binary-iop.md) over wallet geometries.

*Proof.* An answered query has a valid witness except when some tag treated as absent without having been shown lies in $R_e$ or equals $0$ or $2^{\tau}-1$. Let Bad be this event. Bad is the challenger's only reason to stop, and we leave the test for it in place until the end. To begin, have the challenger prove each digest the way $\mathsf{Sim}$ does. As long as Bad has not occurred, both assignments are valid for the same id and digest. Theorem 4 of that page then bounds the change by $`\sqrt{2N\kappa_{\mathrm{wi}}}`$ for any $h$. The signatures are now unused, and the secrets appear only in the fields of statements and in the test for Bad.

Next, replace the seven families by random functions one at a time, with $\mathsf{Sim}$'s advice at hand. Start from $nk$. Since each $nk_I$ goes only into $`H_{\mathsf{nk}}`$ and $`H_{\mathsf{k}}`$, the leaves of the key trees and the values $\kappa_I$ become independent and uniform. A key $\kappa_I$ is used only by $`h_{\mathsf{mk}}`$, and a key $mk_e$ in turn only by $`h_{\mathsf{tag}}`$ and $`h_{\mathsf{pad}}`$. A hidden $d$, $r$, $rcm$ or salt feeds nothing but the hash that it keys. Once the last family is replaced, each value of item 2 is a uniform string that depends on nothing but its class. Each pad is likewise uniform and depends on nothing but its class in item 3. This is the distribution $\mathsf{Sim}$ samples from, and the choices of whether to answer look only at the queries and these strings. At this stage an unshown tag has $\tau-56$ or more bits independent of the attacker's view. The probability of Bad is thus at most the last term, and that term covers dropping the test. ∎

Each reduction runs the attacker just once, and the first step is statistical. Hence the theorem extends to quantum attackers that query the challenger classically, with $\mathrm{Adv}^{PRF}$ measured against such attackers. A reduction also does the challenger's work, which includes $N$ proof attempts and the trees of every list of blocks.

For our geometries the first term is at most $`2^{-117.4}\sqrt{N}`$, set by $l$. With $n_R$ at the cap of V0, the last term is at most $`n_s2^{-174}`$ [$`n_s2^{-165}`$] for full tags and $`n_s2^{-70}`$ [$`n_s2^{-69}`$] for short ones.

A Claim reveals nothing besides the decision to answer. It follows that a payer does not see its note being claimed.

Headers and memos are taken as given by the theorem, which also treats a hidden $rcm$ as independent of them. Hiding their contents calls for a delivery assumption such as DEL in Section 13 of [the registry design](registry-specification.md), with a KEM that is IND-CCA and anonymous. Seeds that derive the keys, and the prover's randomness, contribute separate PRF terms.

The leakage is considerable. The chain shows each part's fee level, layout (including $\omega$ and $w$), memo class, $\mathsf{pub}$ and $X$, its unit and its batch. It shows which credits go with which debit, the carriers, and the layouts of cut parts. Sealers also see the class, the anchor, the ports and the links made by $`z_{in}`$, and the evidence of an open batch shows them to everyone. The proofs above level 0 are computed from what sealers see, so they reveal no more than that. But merges do not hide, and Theorem 6 does not say that a block proof keeps these details from readers of the chain.

Two versions of one spend in the same epoch share their tag, and if they also have the same $\nu$, sealers learn the XOR of their plaintexts. As $\nu$ has 32 bits, a repeat can be forced. It takes about $2^{32}$ hashes for someone who has seen one version and can predict the other's $\mathsf{bd}$ while choosing part of it. The payee of a payment without a memo can do so by naming the amount. The string $\mathsf{back}$ links a spend to its unfiled version from the epoch before. A host sees an account's totals and two to seven intervals of its debits.

What a wallet chooses to send depends on its walk, and three leaks come from that.

1. *An account stalls.* Shortly after seeing a payment, an observer can ask the account that it suspects for more than its vouchers cover. If the guess is right, the answer is a delay or the same tag (Proposition 2), which gives one bit about the whole account.
2. *Credits take work.* A sender of many small credits can force a visible $w$ on the spend that claims them.
3. *Work shows.* A nonzero $w$ marks a wallet that idled for over 14 epochs, needed more than three long steps after its Load, reserved $k\ge 16$ vouchers or was restored.

### Sketch: devices and the recovery of credits

Theorem 3 speaks of signed messages. For it to protect a user, the device must show what a message means. Such a device holds only the seed, opens every effect of a unit, builds the headers, commitments and memos, and derives all randomness from the seed and the request. It shows the account, $e_0$, the nonce, the amount $D$, the fee cap, the reservation $kB$, the payees, the transparent outputs and the expiry. Even then, a false report that a payment failed can lead a user to approve it twice.

Proposition 10 in turn assumes that a wallet can open its credits. With such a device at the payer's end, Lemma 8 puts the handshake on chain in a carrier. From it the payee's seed recovers the key of the channel between the two. The payee then scans a bounded range of the channel's counters, and accepts a note if it matches the credit word $f$. This assumes the registry design's delivery rules, with the header of B.3, and the correctness of the KEM.

### What a wallet has to remember

Facts, holds and counters are caches (Proposition 10), and the next nonce can be read from the ledger, which accepts each nonce only once (Theorem 2(d)). So as far as funds go, losing, rolling back or copying a wallet's files costs only fees and time, provided that the wallet can find its credits and knows the $e_0$ of every account.

The seed alone is [not quite enough](../../goals.md#r39). The user has to back up and check $e_0$ (remark (2) of Section F), and a shared account also needs a record of what the other owners contributed. A balance below the fee for its replay is stuck, and a history too long for Proposition 10(b) needs another funded account.

Privacy depends on state as well. Restores and idling show in $w$, a rollback repeats delivery counters, which links the payments and shows the XOR of their encoded values (B.3), and two copies of a wallet collide on one tag in the mempool. Paths in $K_e$ must be fetched privately, or else the host has to keep track of the queries that it has shown, as in the registry design.

### Other limits

Vouchers expire with their epoch, and each costs a later step to settle. Co-signers and second hosts all compete for one main slot. A payment has no stable identifier, and it must be proved again if its fee changes or the epoch ends. An account is tied to its key tree and to the ledger's widths and depths, and it cannot spend once its key tree has run out. All key trees run out together, at epoch 11,664. Before then the rules must admit accounts with a deeper or shifted key tree, and funds have to move to them. Quantum versions of Theorems 4 and 5 are open problems. [The page on swaps](consensus-checks-swaps.md) adds a second asset.

## J. Lean, code and related work

[The Lean model](../../lean/systems/thin-ledger) formalizes Section A and the accounting of Section D. Tags and the readings of entries are arbitrary functions in it, and it has no hashes, trees, proofs or signatures. It assumes that entries, credits and saved facts are read correctly (Section D). It runs the page's examples, one of them until the account has spent all its credits, and exhibits an overspend when rule V2 is removed. Lemmas 3, 4(b), 8 and 9, Theorems 3 to 6, Corollary 7 and the remainder of Sections E to I are argued on paper.

[The circuits](../../code/systems/thin-ledger/circuits) implement pay, work, fund and level 6 of the seal, with full tags. Their tests run a history that exercises every rule of B.5 and B.6. They also construct signed witnesses that each violate a single rule, and each such witness is rejected by that rule's check and by no other. Further tests check a run of the seal against the validators' digest, and alter each word of the statements, digests and paths that a sealer supplies. The merges and wraps that we time are those of the registry design's tower, and for levels 7 to 10 we count the further calls (Section H). [A fuzzer](../../code/systems/thin-ledger/fuzz.py) exercises the ledger's rules on random payments with ideal proofs, under cuts and reorganizations, and with tags of 1 to 40 bits. It leaves out signatures, privacy and jointly chosen accounts. Across 4,800 runs it reports no violation, and for each of 44 weakened rules it does find one.

Of the works named at the start, the closest is that of [Goldberg et al.](https://eprint.iacr.org/2026/474): our Extend rule and carrier rule are their sequential index enforcement and channel marker. Our note commitments are those of [Ben-Sasson et al.](https://eprint.iacr.org/2014/349) in Zerocash, and our diversified addresses follow Zcash's Sapling and Orchard.

Tags indexed by a counter or a period have a long history. [Camenisch, Hohenberger and Lysyanskaya](https://eprint.iacr.org/2005/060) derive the serial numbers of e-cash from a counter. [Camenisch et al.](https://eprint.iacr.org/2006/454) renew such serial numbers every period, and [Bünz, Agrawal, Zamani and Boneh](https://eprint.iacr.org/2019/191) give Zether's accounts one nonce per epoch. In PEReDi, by [Sarencheh, Kiayias and Kohlweiss](https://eprint.iacr.org/2022/974), auditors follow an account's tags by counter until one is missing.

The idea of deriving a party's state from the ledger, so that nothing can be left out, appears in zkLedger, by [Narula, Vasquez and Virza](https://eprint.iacr.org/2018/241), and with pruning in MiniLedger, by [Chatzigiannis and Baldimtsi](https://eprint.iacr.org/2021/869). In zk-promises, [Shih, Rosenberg, Kailad and Miers](https://eprint.iacr.org/2024/1260) have anonymous users prove that they have scanned a public board, as do [Kim et al.](https://eprint.iacr.org/2025/767) in ALPACA.

Among private account designs, Platypus, by [Wüst, Kostiainen, Delius and Capkun](https://eprint.iacr.org/2021/1443), reveals one identifier for each update of an account. So does Shielded CSV, and [Liu, Wang and Zhang](https://eprint.iacr.org/2025/569) study how to keep the off-chain data of such designs available. In Bonsai, by [O'Grady, Meier and Policharla](https://eprint.iacr.org/2026/1987), validators hold one commitment per account and no nullifiers. BlockMaze, by [Guan, Wan, Yang, Zhou and Huang](https://eprint.iacr.org/2019/1354), debits an account and lets the payee claim a hidden receipt later, as our Claim does. Its account addresses are public, and a published serial number stops a second claim. In PulpoPay, [Wang et al.](https://eprint.iacr.org/2026/2199) let an account set coins aside to pay concurrently, as our vouchers do. Tracking reserved value by a lower and an upper bound is older still, from the escrow method in databases.
