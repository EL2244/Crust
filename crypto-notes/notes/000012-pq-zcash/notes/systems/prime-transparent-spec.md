# A transparent pool without scripts for the prime design

Beside its shielded *notes*, Zcash has a *transparent pool* of public *coins*, which are spent with elliptic-curve signatures. What could that pool look like without curves? Here we write one for the [prime design](prime-design.md), which keeps the layout of [Tachyon](../../01-tachyon.md) on hash-based recursive proofs. A coin is a value and the hash of a threshold policy. To spend it, the owner opens the hash and signs, and validators check the signatures outside the circuit.

The two pools depend on each other. Coins and notes both take their identity from the id of the transaction that creates them, its *txid*. Validators keep no list of old txids. What stops a payment from being mined again is that it uses up a coin or a note, so the argument against double spending seems to run in a circle. One induction resolves it, for a chain under one set of rules, assuming that witnesses can be extracted from the shielded proofs and that no hash collides or gives zero.

The price is mostly the signature. Each coin spent puts 17 kB on chain with SLH-DSA-128f, or 3.8 to 7.3 kB with ML-DSA. Moving a coin into the shielded pool, or *shielding* it, also costs a fee and some privacy, and a coin with several owners cannot be shielded directly.

## 1. Coins

A transaction has transparent inputs and outputs, and perhaps a shielded part, its *bundle*. Each *action* of the bundle spends or creates a note, and the bundle as a whole moves $\mathsf{vBal}+\mathsf{fee}$ out of the shielded pool. So $\mathsf{vBal}$ is negative for shielding and positive for unshielding. Validators track the shielded total in a *pool counter*. They also keep the set of unspent coins, which we call *held*.

A *word* is 32 bytes, and $\mathsf{B2}$ is BLAKE2b with a one-word output and a separate tag for each use. Labels in W, K, A, S, N, C, P and U are those of the design's [ledger rules](prime-design-rules.md), and labels in V and G are those of its [device specification](prime-device-spec.md). The ledger rules have T labels of their own, and a bare T label means a rule below.

### Rules for validators

**T1 (ids).** An id is the word $\mathsf{B2}(\mathsf{kind},\mathsf{data})$. Output $j$ of a transaction has kind 1 and data $(\mathsf{txid},j)$. Kind 2 takes a block height as its data and serves as the coinbase's input, so that a miner cannot repeat a coinbase. An input names an id of either kind.

**T2 (outputs).** An output is an *owner word* $w\ne 0$ and a value $v\ge 1$, 40 bytes in all. Sums are at most the largest amount, $`\mathsf{MAX}<2^{51}`$. The owner word hides a policy:

```math
w=\mathsf{B2}(b,\mathsf{pol},\mathsf{uw}),\qquad \mathsf{pol}=\mathsf{B2}(\mathsf{alg},t,n,\text{least height},\text{key digests}).
```

The policy asks for signatures in the scheme $\mathsf{alg}$ by $t$ of $n$ keys, with $1\le t\le n\le 16$, and allows no spend below the least height. The word $b$ is a salt, and the [upgrade word](../../conventions.md#terms) $\mathsf{uw}$ is reserved for a later change of signature scheme. There are no scripts, no data outputs and no hash locks for swaps. Any minimum value against dust is left to relay policy.

**T3 (digests).** A transaction has a txid and a single *sighash* $m$, the digest for signing:

```math
\mathsf{txid}=\mathsf{B2}(\text{format, network, branch, lock, expiry; input ids; outputs; bundle commitment}),
```

```math
m=\mathsf{B2}(\mathsf{txid};\ \text{kind, amount and owner word of each input}).
```

The bundle commitment covers $\mathsf{vBal}$, the memo, a word $\mathsf{fcw}$ that caps the fee, and for each action a word $\mathsf{rk}$ that commits to what it does. Later formats must still bind these and the ids (C9). The txid covers no new note's $\mathsf{cm}$, $\mathsf{pad}$ or $\psi$ (defined below), which leaves notes free to hash it.

As in Zcash's ZIP 244, the sighash covers the input amounts. This protects the *device*, which holds the seed and approves payments, from the *host*, the untrusted computer that drives it. A host that understates an amount gets a signature that validators refuse.

**T4 (records).** Each input carries a *record*, outside the txid. It holds the amount, the opening of $w$, and $t$ signatures on $\mathsf{B2}(m,\mathsf{id})$ at increasing *seats*, or positions in the policy's list of keys. Signing the id matters when an owner has two coins in one transaction: if the host passes off the second as someone else's, it stays unsigned.

**T5 (the coin set).** Inputs must be held before the block, mature, distinct, and stated with their true kind, amount and owner. They are then removed. A new id is refused while the same id is held. So no coin is spent in the block that makes it, and this test does not depend on how the block's transactions are sorted.

**T6 (balance).** A transaction's *balance*, $\text{inputs}+\mathsf{vBal}+\mathsf{fee}-\text{outputs}$, must be nonnegative. Its expiry is either 0, for none, or at least the block's height (C1), and unshielding needs no expiry. A transaction with an action or an output must have an input or $\mathsf{vBal}+\mathsf{fee}>0$ (C1a).

The design fixes no fee rule. Our prices count a record as 5 fee units (U6), or 50,000 base units at an assumed 10,000 each.

**T7 (coinbase).** The block at height $h$ begins with its coinbase, which has the input id $(2,h)$, no action and no fee. Its outputs sum to exactly the subsidy plus the balances of the other transactions. They mature at height $h+\mathsf{DEEP}$, where $\mathsf{DEEP}=100$ (U0). The coinbase is exempt from T4 to T6, and its input has amount 0 and owner 0 in $m$.

**T8 (coinbase outputs).** The coinbase pays transparent outputs only. Once mature, they are spent like other coins.

**T9 (the pool counter).** Each bundle lowers the counter by $\mathsf{vBal}+\mathsf{fee}$, so value that leaves as a fee counts too. The counter must be nonnegative after each block (C8). Validators need not test its sum with the held coins, which Lemma (supply) bounds.

**T10 (block size).** Transaction bodies, proofs and records share 2 MB. Rule C2a also caps the words that a block's bundles publish.

Our [recursive design](recursive-design.md), a hash-based ledger with a layout of its own, allows more (§15.1 of [its specification](recursive-design-specification.md)). It outlines hash locks, and it lets a public payment create a *mint*, a note that validators compute in the clear. Here mints are only an option for a later upgrade. Without them, someone who is paid in public must spend the coin to shield it, at the cost of a record and a fee.

### Rules for devices

**Da (one owner).** The device has one coin key per account, and derives each owner word's salt from an index (V2, V5, V7). The index does not go on chain, so the addresses that the device shows have indices below $2^{16}$, the range that a restored wallet scans (G7).

**Db (several owners).** Coins with several keys follow the device specification's annex Keys, which is optional and off by default. Another list of keys cannot claim the coin without a collision of $\mathsf{B2}$, since its owner word would differ.

**Dc (shielding shared coins).** That annex allows no bundle, so a shared coin is shielded by passing it through one member's key.

A record approves the whole transaction, through $m$. So whoever adds a coin to a transaction that someone else has laid out must check where the value goes. A device does this before it signs (V6–V8). A wallet that signs in software has the same duty (G7), and no validator can test that it was kept.

At the price assumed in T6, a coin of 50,000 base units costs its whole value to spend. A payer could settle a debt in such coins, and one who mines can skip the relay's minimum. So toward a debt, hosts count a coin net of the fee for spending it, and not at all if it is worth less (G6).

### The signature

Each policy names its scheme, and the theorem and lemma below hold whichever it is. Like the recursive design, the prime design explores a ledger built from hashes. Its ledger rules keep to that with the same hash-based scheme, SLH-DSA-SHA2-128f (their T1a), and the prices on this page follow them. Of the schemes below, ML-DSA has the smallest records at each of its sets.

| Scheme | NIST category | Record with one signer, bytes | Records per block |
| --- | --- | --- | --- |
| SLH-DSA-SHA2-128f | 1 | 17,201 | 109 |
| SLH-DSA-SHA2-128s | 1 | 7,969 | 235 |
| [Our SPHINCS+C variant](../signing/recursive-hash-signer.md), the shielded signer | – | 29,549 | 63 |
| ML-DSA-44 | 2 | 3,813 | 486 |
| ML-DSA-65 | 3 | 5,342 | 349 |
| ML-DSA-87 | 5 | 7,300 | 256 |

The category is that of the signature alone. Txids, sighashes and owner words have 32 bytes, so a collision of $\mathsf{B2}$ is enough for theft. A host that finds two transactions with one txid has one approved and the other mined. A co-owner who picks a key last can seek a policy of their own with the same owner word. Either search takes about $2^{128}$ classical queries or $2^{85}$ quantum ones. Against these attackers no row rises above category 2, which is defined by collisions in a 256-bit hash.

The rules leave the framing of bytes open, and [the sizes](../../code/systems/prime-design-rules/bytes.out) are those of our validator's format. There a record is the key, the signature and 81 bytes for the amount, the salt, the upgrade word, the least height and five small fields. A block also holds its coinbase, one shielded payment with its proof, and an id and an output for each record. With the first scheme, a 2-of-3 record has two signatures, three keys and one more byte for the second seat, or 34,354 bytes.

The price assumed in T6 is low for that space. The 109 records of the first scheme that fill a block add 545 fee units, while the 1,020 merged payments with ML-KEM-768 memos that would fill it pay 2,040. The price also ignores the number of signers, though a 16-of-16 record takes 274 kB.

The set 128s halves the record of 128f, but its signer builds seven trees of 512 leaves where that of 128f builds 22 trees of 8, and so hashes about 20 times as much. On an emulated Cortex-M4, [signing twice and comparing](../../code/shared/slh-signer/run.out) takes 6,779 million cycles against 327. Section 9 of [our AES proof signature](../signing/aes-proof-signature.md) compares the cycles that these schemes take on a signing device. SLH-DSA and our variant allow $2^{64}$ signatures per key, a limit that no rule enforces.

### Ids and single spend

We need a little of the shielded pool, where $H$ is the hash that circuits compute. A note's commitment is $`\mathsf{cm}=H_{\mathsf{cm}}(\mathsf{rcm},\mathsf{pk},v,\psi)`$, and its last field $\psi$ is the txid that creates it (K5). The chain is divided into *epochs*, and the note has a different *nullifier* $`\mathsf{nf}_e`$ to mark it as spent in each epoch $e$. A bundle is covered by a *stamp*, a proof made against a recent digest of the chain called its *anchor*.

Each action publishes two words, its *tachygrams*. An output publishes $\mathsf{cm}$ and a filler $\mathsf{pad}$, and a spend anchored in epoch $e$ publishes $`\mathsf{nf}_e`$ and $`\mathsf{nf}_{e+1}`$. Each bundle also sets aside a *fee note* to pay its fee, and publishes a commitment $`\mathsf{cm}_{\mathsf{chg}}`$ to the remainder, the *fee change*. Validators refuse a tachygram that repeats one from the current or previous epoch (C6). For older epochs, the stamp proves that a spent note's nullifiers are absent, starting from the epoch that published its commitment.

Now suppose that Alice unshields. She spends a note and pays Bob a coin, in a transaction with no transparent input. Bob spends the coin, and validators forget it. If Alice's transaction could be mined again, the coin would return under the same id, and Bob's old record would fit it.

It cannot be, because its txid fixes Alice's note, and a note is spent only once. But that in turn needs the note's commitment to be published only once. Otherwise Alice could start her proof of absence from a later copy, and skip the epoch of her first spend. The commitment hashes a txid, so we now need that earlier transaction to be unique. Perhaps it shielded a coin, and we are back to asking whether a coin can return.

Each turn of this circle moves to an earlier block, which suggests an induction on the height. It needs every transaction that makes a coin or an output note to use something up, and that is the job of rule C1a in T6. Without it, a transaction with no input, no fee and one output note of value zero could be proved afresh and mined again two epochs later.

**Setting.** A validator follows one chain from genesis, with no coin held at the start. It applies T1 to T7 above and, from the ledger rules, Sections 1 to 4, 6 and 7 (with "Formats and checks") and the tests of their T1 to T4. It keeps no list of past ids, and their T6, which takes ids never to recur, is not assumed. The proof steps and the txid formula are the same at all heights, and there are no mints. We make two assumptions.

- *Extraction.* Every statement $\mathsf{Stamp}(\mathsf{anchor},Y)$ that C5 accepts has a finite derivation by the proof steps S1 to S24. This combines the [usual assumption for recursive proofs](../../07-recursion.md) with the assumption that the circuits are correct, Assumption (slots) of the ledger rules. A derivation may also fuse several steps into one, and their Lemma (expansion of fused steps) reduces that to this case.
- *No collision or zero (W3).* Let $Q$ hold the calls to $H$ and $\mathsf{B2}$ made by the validator and the derivations, read as tagged tuples. For fused steps, include both the fused derivation and its expansion. No call in $Q$ gives 0, and no two give the same output. So a word has at most one preimage in $Q$, and we say that it *fixes* that preimage.

A *commitment* is an output of an $`H_{\mathsf{cm}}`$ call in $Q$. A block *publishes* the tachygrams of its bundles, in its epoch, and a transaction *makes* the ids of its outputs.

**Theorem (ids and single spend).** In this setting, assuming extraction and W3, on an accepted chain:

- (a) no id serves twice as an input;
- (b) each spend consumes a commitment that an earlier block publishes as an output note or fee change, with the same opening, and no two actions spend one commitment;
- (c) a txid with an action, an input or an output occurs once;
- (d) no id is made twice;
- (e) no commitment is published twice.

Extraction speaks of one stamp at a time, and the theorem adds that these things never repeat along the whole chain. The first three steps of the proof work out what an accepted stamp means, following the table of steps in the ledger rules. Step 4 is the induction. From here on $w$ is the fee note's value (K8), $n$ is the number of actions, and $b$ is an anchor.

*Proof.* **Step 1: a note has one sequence of nullifiers.** A note's secrets enter a derivation in a Secret statement, which only S6 makes. Its $\mathsf{cm}$ fixes $(\mathsf{rcm},\mathsf{pk},v,\psi)$, and its $\mathsf{pk}$ fixes the keys $(\mathsf{ak},\mathsf{nk})$. So all Secrets with one $\mathsf{cm}$ derive their nullifiers from one key $\mathsf{mk}$ (K6), and we may write $`\mathsf{nf}_i(\mathsf{cm})`$. Likewise $\mathsf{rk}$ fixes $(\alpha,\mathsf{au})$, and the tag of the preimage of $\alpha$ tells a spend from an output (K7). A spend's $\mathsf{rk}$ fixes its $\mathsf{cm}$.

**Step 2: a real anchor implies a real history.** A prover may invent anchors, so we work backwards from one that the validator computed. By A5 to A8, epoch $e$ starts at the anchor $\mathsf{entry}(e)$. The anchor moves to a *stamp state* after each stamp, and to $`b=H_{\mathsf{zb}}(T)`$ after each block with stamps, where $T$ is a Merkle tree of the epoch's anchors so far. The epoch ends at the anchor $\mathsf{final}(e)$, and then

```math
\mathsf{shut}(e)=H_{\mathsf{ez}}(\mathsf{final}(e),e,\mathsf{File}(e),\mathsf{entry}(e)),\qquad \mathsf{entry}(e+1)=H_{\mathsf{ep}}(\mathsf{shut}(e),e+1).
```

The *epoch tree* $\mathsf{File}(e)$ is a Merkle tree whose leaves are the pairs of neighbors among the epoch's sorted tachygrams, with 0 before them and the all-ones word after.

Fix a height $h$. Call a word *genuine for $e$* if the validator computes it before block $h$ as $\mathsf{entry}(e)$, as a stamp state or a $b$ of epoch $e$, or as $\mathsf{shut}(e)$. The word fixes $e$: the tree of a $b$ has $\mathsf{entry}(e)$ as its first leaf, and the other kinds hash $e$. We prove four claims.

(i) *If a lift (S11), which moves a statement to a newer anchor, takes $a$ to a word $a'$ that is genuine for $e$, then $a$ is genuine for $e$.* If $`a'=H_{\mathsf{zb}}(T)`$, then $a'$ is a $b$ and $T$ is its tree. The 20 nodes of the path follow that tree, since an empty subtree is not the hash of a node. They end at a nonempty leaf, which is genuine for $e$. Otherwise $`a'=H_{\mathsf{ez}}(a,\ldots)`$, so $a'=\mathsf{shut}(e)$ and $a=\mathsf{final}(e)$.

(ii) *If a proof of absence or membership for $x$ (A9) gives $(e,\mathit{lo},\mathit{hi})$ with $\mathit{hi}$ genuine, then $\mathit{lo}=\mathsf{entry}(e)$, $\mathit{hi}=\mathsf{entry}(e+1)$, epoch $e$ ends before $h$, and the proof is right about whether $x$ is published in $e$.* By its tag $\mathit{hi}$ is an entry, and it is not the first, whose argument is 0. So it is $\mathsf{entry}(e+1)$, which fixes $\mathit{lo}$ and the root $\mathsf{File}(e)$. The path follows that tree down to a leaf, a pair of neighbors $(g,g')$. Absence tests $`g<x<g'`$, and nothing strictly between them is published. Membership tests $x=g\ne 0$, and $g$ is 0 or published.

(iii) *In each $\mathsf{Seg}(\mathit{as},\mathit{es},\mathit{en},\mathit{an},s)$ we have $`\mathit{es}<\mathit{en}`$, and $s$ is the hash chain (A4) of words $x_i$ for $`\mathit{es}\le i<\mathit{en}`$, by calls in $Q$. If $\mathit{an}$ is genuine, then $\mathit{as}=\mathsf{entry}(\mathit{es})$, $\mathit{an}=\mathsf{entry}(\mathit{en})$, the epochs below $\mathit{en}$ end before $h$, and no $x_i$ is published in epoch $i$.* Use induction on the derivation. For S1 this is (ii). In S2, (ii) covers the new epoch and makes the child's last anchor genuine. In S3, the right child's first anchor is genuine and equals the left child's last, and the words appended are the right child's. Segs may also be stored in a Range, whose root is 0, the leaf hash of a derived Seg, or the node hash of two such roots. S4, S24 and RangeSub preserve this, so RangeOpen returns a derived Seg. By S7, the claim carries over to $\mathsf{Clear}(\mathsf{cm},\mathit{as},\mathit{es},\mathit{en},\mathit{an})$ with $`x_i=\mathsf{nf}_i(\mathsf{cm})`$.

(iv) *If $\mathsf{Live}(\mathsf{cm},e,a)$ is derived and $a$ is genuine, then $a$ is genuine for $e$, and a block before $h$ publishes $\mathsf{cm}$ in some epoch $e_0\le e$. For $`e_0\le i<e`$, epoch $i$ ends before $h$ and does not publish $`\mathsf{nf}_i(\mathsf{cm})`$.* Five steps make a Live.

- In S8, $a$ is a stamp state of $e$. It fixes the list of that stamp's tachygrams (A5, C4), and the path shows $\mathsf{cm}$ in it. Take $e_0=e$.
- In S9, apply (ii) and (iii), with $e_0=\mathit{es}$.
- In LiveExtend, (iii) makes the child's anchor genuine and adds the epochs of the Clear.
- In LiveCross, with the child at epoch $e$, (iii) gives $\mathit{an}=\mathsf{entry}(e+1)$ and adds epoch $e$. This is not the first entry, so the child's anchor is $\mathsf{shut}(e)$.
- In a lift, apply (i).

**Step 3: an accepted bundle opens.** The statements Act, Bun, Auths and Stamp each name a list by its Merkle hash. Every such name has a whole opening in $Q$, and any other opening or path agrees with it. Induction on derivations shows what the lists hold, where a *root* is the hash of one claim about a bundle.

- An Auths holds only approval roots (K11).
- An Act holds the roots $d$ (K9) of a multiset of spends and outputs (S13, S14), whose signed values sum to its net value modulo $2^{72}$. Lifts lead from each spend's anchor to the Act's.
- A Bun holds such a multiset, approval roots, and one fee root $f$ (K10). The values sum to the $\mathsf{vBal}+w$ of that $f$ modulo $2^{72}$ (S16), or there are none and $\mathsf{vBal}+w=0$ (S17).
- Each member of a Stamp is the word $`H_{\mathsf{wd}}(A)`$ of a derived Bun with list $A$. Lifts lead from that Bun's anchor to the Stamp's.

Take a bundle of block $h$, in epoch $y$. Exactly one stamp covers it (C2), and its anchor is genuine for an epoch $e\in\lbrace y-1,y\rbrace$ (C3). By C5 the bundle's word is a member of $Y$, so the list that the validator builds for it is the list of a derived Bun. Tags differ and this list has no repeat. So the multiset has exactly one spend or output for each of the bundle's $n$ actions, with that action's $\mathsf{rk}$, txid and pair of tachygrams, and $f$ has the validator's arguments. Three facts follow.

- Each spend comes from a Live whose anchor is genuine for $e$, by (i). So its epoch is $e$ and (iv) applies. Its pair is $`\lbrace\mathsf{nf}_e(\mathsf{cm}),\mathsf{nf}_{e+1}(\mathsf{cm})\rbrace`$, which contains $`\mathsf{nf}_y(\mathsf{cm})`$.
- Each output's pair is a pad and $`H_{\mathsf{cm}}(\mathsf{rcm},\mathsf{pk},v,\mathsf{txid})`$. The fee change is $`\mathsf{cm}_{\mathsf{chg}}=H_{\mathsf{cm}}(H_{\mathsf{cg}}(\mathsf{rcm},e),\mathsf{pk},w-\mathsf{fee},\mathsf{txid})`$, with $\mathsf{fee}\le w$.
- The values spent, less the values of the output notes, equal $\mathsf{vBal}+w$ over the integers, since $n\le 4095$ and $`\mathsf{MAX}<2^{51}`$ keep both sides below $2^{63}$ in size.

So a published commitment is an output note or fee change, and its $\psi$ is the txid that publishes it. Steps 2 and 3 hold at every accepted height.

**Step 4: induction on the height.** Let (a) to (e) hold below $h$, and let block $h$, in epoch $y$, be accepted.

(a) Only ids that were made are ever held. The coinbase's id $(2,h)$ differs from them and from the coinbase ids of other heights, and only the coinbase names it. The block's other inputs are distinct and held before it (T5). If an earlier block used one of them, that id was made before the earlier block and removed in it. To be held again it must have been made twice below $h$, against (d).

(b) The first part is (iv) with Step 3. For the second, let an action of block $h$ spend $\mathsf{cm}$ at an anchor of epoch $e$, and let another action spend it in a block $h'\le h$ of epoch $y'$. By (iv), each relies on a publication of $\mathsf{cm}$ below $h$. By (e) it is the same one, in an epoch $e_0\le y'$. The second action publishes $`\mathsf{nf}_{y'}(\mathsf{cm})`$ in epoch $y'$. If $`y'<e`$, this contradicts (iv) for the first action. Otherwise $y-1\le e\le y'\le y\le e+1$, so both pairs contain $`\mathsf{nf}_{y'}(\mathsf{cm})`$, and $y'$ is $y-1$ or $y$. If one stamp covers both, C4 refuses the repeat. If not, C6 does, since it tests and inserts tachygrams one at a time.

(c) Txids within a block are distinct (C2), so let a txid of block $h$ occur earlier. The two transactions share their input ids, outputs, $\mathsf{vBal}$ and words $\mathsf{rk}$ (T3). An input would contradict (a). With no input, an action or output forces $\mathsf{vBal}+\mathsf{fee}>0$ in block $h$ (C1a). Then there is a bundle, and it spends at least $\mathsf{vBal}+w\ge\mathsf{vBal}+\mathsf{fee}>0$. So some $\mathsf{rk}$ is a spend, and by Step 1 it spends the same commitment in both transactions, against (b).

(d) An id fixes its txid and $j$, and a txid with an output occurs once, by (c).

(e) Let block $h$ publish a commitment that is also published at another place, in epoch $y'\le y$. If $y'\ge y-1$, then C4 or C6 refuses it. Otherwise $\psi$ gives the two bundles one txid, which by (c) has no action, so both words are fee change. The commitment fixes $`H_{\mathsf{cg}}(\mathsf{rcm},e)`$, so the two stamps have the same anchor epoch $e$. Then $y-1\le e\le y'\le y-2$, which is impossible. ∎

**Corollary (nullifiers).** Add to $Q$ a holder's calls for $\mathsf{pk}$, $\mathsf{cm}$, $\mathsf{mk}$ and $`\mathsf{nf}_i(\mathsf{cm})`$, and assume W3 of the larger set. Then two notes share no nullifier, and a nullifier is published only in the one spend of its note.

*Proof.* A nullifier fixes $\mathsf{mk}$, which fixes $\mathsf{cm}$, so notes with different commitments share none. A published $`\mathsf{nf}_i(\mathsf{cm})`$ is not a commitment or a pad, by its tag. So by Step 3 it lies in the pair of a spend, which has the same $\mathsf{mk}$ and so the same $\mathsf{cm}$. By (b) there is only one such spend. ∎

That this spend was approved is a separate property (P3), which the theorem does not use. For coins, (a) shows that a record on $(m,\mathsf{id})$ is mined at most once on a chain, and the txid keeps it off any chain with another network or branch.

For a transaction with no input, like Alice's, part (c) rests on the shielded proofs. The recursive design instead makes such a transaction expire, and remembers it until then.

The theorem takes the witnesses as given, so it gives no numerical bound against any attacker, classical or quantum. It does not cover forks, undoing blocks, validators that prune or join late, later txid formats, or mints.

### Supply

Bounding the coins and the pool counter is plain accounting. That the unspent notes are worth what the counter says is a separate property (P1), which rests on extraction.

**Lemma (supply).** On an accepted chain from genesis, with no mints, the pool counter and the values of held coins sum to at most the issuance so far.

*Proof.* The sum starts at 0. A transaction other than the coinbase removes its inputs, which are held, distinct and true in amount (T5). It adds its outputs, and lowers the pool counter by $\mathsf{vBal}+\mathsf{fee}$ (C8). So it lowers the sum by its balance (T6). The coinbase removes no coin, and has no fee and no action, so its $\mathsf{vBal}$ is 0 (C1). It adds the subsidy plus the other balances (T7). A block therefore raises the sum by at most its subsidy. ∎

## 2. What the rest of the design needs

The design's other theorems assume four things of a transparent pool (T6 of the ledger rules). Ids must never recur, which is the theorem above in its setting. A transaction must pay out no more than its inputs and bundle provide, and the coinbase must issue exactly the subsidy. Our T6 and T7 test these two, taking the subsidy as given.

Finally, owners must approve each $(m,\mathsf{id})$. That is T4, and it is the one place where we assume anything of the signature scheme: it must be unforgeable under chosen messages when many keys are attacked at once (as in Assumption 3, Section S8 of [the AES signature's supplement](../signing/aes-proof-signature-quorums.md)).

To see that this suffices, let keys for coins sign only records, and assume W3 with the owners' calls added to $Q$, those for key digests among them. Then the owner word fixes the policy and its keys, and $\mathsf{B2}(m,\mathsf{id})$ fixes $(m,\mathsf{id})$. So if fewer than $t$ seats hold compromised keys, an accepted record has a signature under a safe key, which is a forgery unless that key approved this $(m,\mathsf{id})$.

The generic reduction from one key multiplies the advantage by the number of keys. If that advantage is $T/2^{128}$ for work $T$, as for a search over the 16-byte seeds of SLH-DSA-128f, the bound [reaches 1/2](../../code/systems/logged-design/losses/losses.out) at 97 bits for $2^{30}$ keys.

## 3. Privacy

As in the recursive design, records show their policy's scheme, threshold and number of keys, and they link an account's coins. Unshielding shows its amounts. Shielding without mints shows when the owner did it and which coins they merged. In return the values of the new notes stay hidden behind the net amount, whereas a mint shows its value.

A subtler leak appears in our [privacy game](../zero-knowledge/privacy-game.md). There the attacker gives honest wallets a pair of *plans*, or payments laid out for approval, and guesses which side was run. If only one side can be carried out, the failure gives the answer away. So the game has *clauses* that bar such pairs, and each clause that a design must add concedes a leak. The prime design already needs *One owner*: the notes spent on one side have at most one owner if and only if those on the other side do.

Now let both plans shield the same coin, which belongs to wallet $c$. Two pairs meet the game's own clauses (P, W1, W2 and J) and One owner, and still tell the sides apart.

- The payer is $c$ on one side and $c'$ on the other, and no note is spent. Only the first side can sign for the coin.
- The payer is $c$ on both sides, and spends a note of $c$ on one and a note of $c'$ on the other. Our device gives only *whole approval* (V6), in which one account must answer for every action. So again only the first side is signed.

In other words, shielding shows that the coin's holder took part in the payment and, under whole approval, owns every note that it spends. By the second pair, the new clause must then tie the coin to the notes' owners as well as to the payer.

We use the notation of the game's Appendix A. A payment $u$ has a plan $P_d$ with payer $w_d$ on each side $d$, the challenger keeps a book $K_d$ of who owns what, and the transparent data are a string $\mathsf{info}$ that both sides share. Pay makes a payment, Redo proves it again, and Build merges payments or puts them in a block. A query is *seen* if the attacker gets its result, and *unseen* if it is run for one side out of sight. In that game the transparent data belong to the attacker, so we must first give coins to honest wallets.

**Definition (Funder).** Extend the game by a query $\mathsf{Coin}(c)$, which names one wallet $c$ with an unshared account, the same for both sides. The attacker gets an owner word of $c$, and both books enter $c$ as its holder. The query has no unseen form.

The *funders* $F(\mathsf{info})$ are the holders of the owner words that $\mathsf{info}$ states for its inputs. The algorithms Pay and Redo hold the payer and the owners of the notes spent, and no other wallet. The upload carries the funder's records, and the attacker supplies those of other inputs.

Let $O_d$ be the set of owners, in $K_d$, of the notes that $P_d$ spends. The plan $P_d$ is *served* if $F(\mathsf{info})=\lbrace c\rbrace$ for one wallet $c$, this $c$ is $w_d$ or lies in $O_d$, and $O_d$ has no member but $c$. The last condition is for whole approval, and is dropped under the device's annex Joint, which allows co-payers. A plan that has a funder and is not served fails, which is a listed loss under the game's S3.

The clause *Funder* requires, for each $u$ that is seen or named in a Build (counting the new query), that if $F(\mathsf{info})$ is not empty, then $P_0$ is served if and only if $P_1$ is.

The query takes no pair of wallets because records link an account's coins, so the game does not test which coins share a wallet. Coins bring other failures too. Validators refuse malformed outputs (T2), immature or unmined coins (T5) and oversized transactions (T10), and devices refuse shared funders. These are the same on both sides, so they need no clause.

We expect Funder to be the only new clause, in a setting simpler than the device's defaults. Memos are *opaque*, or hashed by the device unread, and plans are *undated*, with no expiry or last epoch. The wallet is the game's *plain* one, which keeps all its state and proves from the whole chain.

**Conjecture (Funder suffices).** Take opaque memos, undated plans with no fee cap, whole approval, and ideal proofs, oracles and signatures. Take the plain wallet, which signs once per plan and proves at the anchor after the height that Pay or Redo names, taken in that height's epoch. As G4 asks, it tests no coin against the chain, and keeps that anchor even while C3a bars it. Then a classical attacker has negligible advantage in the extended game under two clauses, One owner (for each $u$ as above) and Funder. For dated plans with a capped fee note, the same holds under the design's [two other added clauses](prime-lean-checks.md) as well, which keep new proofs within a payment's hidden last epoch and restrict its fee.

[Lean proves a simplified form of this](../../lean/zero-knowledge/privacy-game-proofs/README.md) (`PrimeOpaque.funder_counted`). There each input comes labeled with the wallet that must sign it, so the model has no Coin query, owner words or records, and devices enter only through their refusals. The model also lets anchors lag behind blocks. It then counts epochs on a clock shifted by that lag, or takes a further clause.

### A sketch: coins without records

Shielded signatures never reach the chain, because the stamp checks them. It could check approvals for coins too, if their outputs were marked for it. An account would add each coin's owner word and id to the chain of words that it signs (K13). The 17 kB record would disappear, no key or threshold would show, and shared accounts could shield, though the fee and the clause Funder would stay.

The catch is that such coins would rest on the shielded proofs while lying outside the pool counter. They could not be spent without a bundle, and someone else's coin would count as a second owner. Spend authority (P3), whole approval and the circuit that masks proofs (N7) would need new arguments.

## 4. The model in Lean and the code

The theorem and the lemma are proved above, on paper, for the rules of Section 1 as written. [The design's Lean model](prime-lean-checks.md) has a simplified form of this pool. It has no maturity, bounds the coinbase only from above, and treats a whole policy as one key. At the design's parameters, given extraction and barring a collision or a zero output, the parts `Safe`, `Free` and `Coined` of `PrimeDesign.main` prove the counterparts of the theorem and the lemma ([sources](../../lean/systems/prime-lean-checks/README.md)). `Safe` is about a validator that remembers every input id. `Free` shows that this validator accepts any chain that passes the coin set and a validator with no such memory. Lean's kernel evaluates runs that meet the hypotheses of all three at those parameters, with a toy hash and tests of signatures and proofs that accept everything.

[Our validator](../../code/systems/prime-design-rules/) for the design implements T1 to T10, and is [tested against attacks](../../code/systems/prime-design-rules/attacks.out) on them. On the same blocks, the Lean model [refuses nothing that the validator accepts](../../code/systems/prime-design-rules/lean.out).
