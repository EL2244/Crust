# Hiding a little more in the logged design: piles, sorted covers and shorter histories

The [logged design](../systems/logged-design.md) is a shielded ledger in the manner of [Tachyon](../../01-tachyon.md), Zcash's proposed next protocol, with hash-based proofs. It leaves a few digests of every proof on chain, so that validators derive the challenges and no circuit has to compute a random oracle. Those digests also let anyone who has held a proof recognize it in a block. [An overview](logged-design-hiding.md) asks what such a ledger can still hide. This page continues it with three additions.

- **Piles** (Sections 1 and 2). A block lists its nullifiers and outputs in sorted piles, apart from the payments that made them, and one more proof shows that the piles hold the right values. In a full block this costs almost no bytes. It should hide which values go together, but only from those who did not see the payments relayed.
- **Sorted covers** (Section 3). Mergers follow one fixed rule, so that a block's proofs depend on which payments it holds, rather than on who merged them and when.
- **Half steps** (Section 4). Two inputs share the work of proving that they are unspent. Uploads shrink, and the payments that do not fit reveal something of their age.

The three are alternatives, each with its own local notation, and each is analyzed alone. We prove the main claims for sorted covers and half steps. For piles we prove the matching, check a prototype's circuit with a compiled program, sketch safety and conjecture hiding. Section 5 remarks on why posting a sync service's proofs on chain gains little. The prototypes, scripts and toy models are in [one folder](../../code/zero-knowledge/logged-design-hiding-proofs).

## The logged design in brief

We call the unmodified design the *base*, and follow the notation of [its specification and theorems](../systems/logged-ledger-theorems.md).

**Payments.** A transaction, or *bundle*, has $n$ *actions*, each with an input note, an output note and a *part* of the memo. The actions are paired into $C=\lceil n/2\rceil$ *groups*, and if $n$ is odd an empty *off* action fills the last group. The groups form a *ring*, around which they pass a running sum of values. The *host*, an untrusted computer, lays out a *plan* of the payment and makes a *group proof* for each group. The *device* that holds the seed approves the plan with an *approval proof*. An account may be shared, with a key in each of several *seats* and a *threshold* of them needed to approve. A proof's *ports* are values that it shares with the proofs above it, off chain. Where the chain must refer to a port, it shows the port's *name*, a 32-byte hash of it.

**Epochs.** Block $h$ lies in *epoch* $\mathrm{ep}(h)$, and a note has a different nullifier in each epoch. When an epoch closes, its nullifiers are sorted into an *epoch tree*. A bundle is proved against an *anchor*, the state after $l$ blocks, whose epoch index is $e$. This fixes the root $rt_l$ of the note tree and a digest $hist_e$ of the epoch trees. For each epoch before $e$ since a note's birth, the spend proves that the note's nullifier is absent from that epoch's tree; each such proof is a *read*. The bundle may be mined in epoch $e$ or, at the *seam*, in epoch $e+1$. So each input has ports $y^0$ and $y^1$, whose names are its nullifiers for these two epochs, and the validator V inserts the one for the current epoch. With *late second nullifiers* (Lemma L4 of [lifting anchors](../sets/anchor-lifting.md), where the symbols are $yc$ and $sy$), a group's two ports $y^1$ give way to one salted port $Y_1=H(s',y^1)$, opened only at the seam.

**Proofs.** The digests $d_1,d_2,\ldots$ of a proof's rounds are its *stub*, which stays on chain. The rest is its *body*, and the piece of the body that opens $d_1$ to the ports is its *head*. A wallet hands the network a *release*: a bundle with its stubs and bodies, identified by a digest $wid$. In the design's *first stage*, a *block prover* makes a *block proof* that checks every body, as a *full item*. In the *second stage*, any *merger* may first check bodies in the *slots* of a *merge proof*, and anyone may later *cut* a slot, leaving a digest in its place. The block proof then needs only an item for the *top* of each merge tree and one for each group's head. A block's merge trees and block proofs are its *cover*.

**Theorems.** Circuits compute a hash function $H$, while $G$ is a random oracle and $T$ counts work. The base's Theorem M extracts witnesses from a cover. Its Theorem A uses them, in steps (i) to (v), to bound six events: inflation (Sup), a double spend (Dbl), a mined payment that differs from the approved one (Dev), an output that its owner cannot find (Lost), theft (Thf) and freezing (Frz). In the last, an approved payment cannot be completed although a stated condition, its *guard*, holds. Part (a) of the theorem bounds Sup, Dbl and Dev even if all seeds are known, and part (b) bounds all six for secret seeds. Part (c) adds that a payer recovers its change and its *send records*, which say who was paid, and part (d) lets the attacker choose victims adaptively. Theorem B simulates an observer's view from a functionality $\mathcal{F}$ and its leak Lk. It is a sketch, and so is everything here that extends it.

The specification also has the validator's rules V1 to V12 and clauses 1 to 6 of the group relation. There $pid$ and the *branch* name the chain and its current rules. Its supplements hold sections [S1 to S5](../systems/logged-ledger-theorems-soundness.md), [S6 to S8](../systems/logged-ledger-theorems-pruning.md) and [S9 to S11](../systems/logged-ledger-theorems-stages.md), and Lemma 3 is the pruning lemma of S6.

We take over [the base's assumptions](../systems/logged-design-premises.md), with each addition's own proof types, fields and constants. They include correct circuits, whose constraints express the stated relations. Attackers are classical and oracles ideal unless we say otherwise, and "120 bits" means that our bound reaches 1/2 at work $2^{120}$, if collisions on 60 bytes or more cost $2^{240}$. A figure "at 910" is for a full block of 910 payments, and 75 per block is one per second.

## 1. Blocks as piles

Suppose that Alice pays Bob. In the base, Bob finds his output inside Alice's bundle, and so he sees what else is there: her fee, her anchor, her nullifiers and her other outputs. We would like him to find it in a pile with everyone else's.

Homomorphic commitments make this natural. Mimblewimble, analyzed by [Fuchsbauer, Orrù and Seurin](https://eprint.iacr.org/2018/1039), merges many transactions into one, and [Engelmann, Kerber, Kohlweiss and Volkhov](https://eprint.iacr.org/2022/1002) do so for shielded transactions in Zswap. The first paper credits merging without interaction to Saxena, Misra and Dhar. With hashes, we can prove a shuffle instead.

Take a block with three payments of one group each. Each group proof commits, under a salt, to its two nullifiers and its pair of outputs. The block lists the stubs, then six nullifiers in sorted order, then three pairs in sorted order. A zero-knowledge *pile proof* opens the three commitments and shows that their contents, once permuted, are exactly these lists. V checks the nullifiers and appends the outputs as before, without learning which payment made which.

Whoever makes the pile proof needs the openings, so these travel with each payment as its *ticket*. That is the limit of the idea, since anyone who collects the tickets from the network can undo the shuffle.

Piles serve both stages and must be in force from block 0. They put no oracle in any circuit, but supply integrity now rests on the pile proof's circuit too. We prove the matching itself (Lemma N), and sketch safety and hiding.

### 1.1 The construction

**The block.** Each payment leaves a *record*. It holds $n$, with $2\le n\le 1{,}024$, the number $R$ of approval proofs, the anchor $l$, the fee, the stubs, and the payer's masked send records $sr$. A record is *clear* if the payment moves a value $vbal$ to or from the transparent pool, has a transparent part $tp$, or has an expiry. A clear record also shows these and the word $mc'$ below, from which V computes the approved message. Clear records keep the order that the transparent pool requires.

A pile proof $P$ serves up to 512 groups, and comes with three strictly sorted piles:

- the nullifiers to insert;
- the nullifiers that are only tested, which are those of epoch $e$ for records at the seam;
- the *pairs* $`(\psi,cm'_0,\mathrm{part}_0,cm'_1,\mathrm{part}_1)`$. Each holds one group's output commitments and memo parts, with the value $\psi$ that makes those commitments unique. If the second action is off, there is only one output.

V itself decides whether a record is at the seam, from $e=\mathrm{ep}(h)-1$. So the base's flag $p$, which says whether a bundle can reach the seam, goes, and clause 1 always computes both $y^0$ and $y^1$.

**The group proof.** In the base, public values hold a bundle together. Neighboring groups share the name of a *descriptor* $B$, which commits to one group's share of the plan and to the running sum. The device approves a transaction id that covers the outputs. Such values would now give the grouping away, so the ring has to compute their replacements in private. Group $g$ takes $ch'$ and $mc'$ from the previous group and extends two hash chains,

```math
ch=H(B,ch'),\qquad mc=H(B,mc',cm'_0,cm'_1,\mu_0,\mu_1),
```

where $\mu_j$ is the digest of part $j$. Group 0 starts both chains from a secret blind $`\theta^{*}`$, which it hashes first in place of $ch'$ and $mc'$. It also leaves out $`cm'_0`$, the change, which depends on the fee. Since the groups form a ring, what group 0 receives are the ends of the two chains. From them it defines

```math
\mathsf{A}=ch',\qquad \mathsf{M}=H(mc',pid,\mathrm{branch},n,R,vbal,\text{digest of }(tp,\text{expiry}),\mu(sr)).
```

The word $\mathsf{M}$ replaces the transaction id as the message that the device approves. The word $\mathsf{A}$ identifies the plan, and gives each group its $\Psi=H(\mathsf{A};g)$ and $\psi=\mathrm{name}(\Psi)$.

With a nonce $\nu$ common to the ring and a salt $sa$, each group then computes

```math
\mathit{out}=H(\nu,B,ch,mc,\mathsf{A},\mathsf{M}),\qquad \mathit{in}=H(\nu,B',ch',mc',\mathsf{A},\mathsf{M}),
```

```math
oc=H(\psi,cm',\mu,\text{off bit}),\qquad k=H(\Psi,oc),
```

```math
pt=H(sa\Vert y^0,Y_1,k,\mathit{in},\mathit{out};\ n,g,e).
```

Here $B'$ is the previous group's descriptor, and $cm'$, $\mu$ and $y^0$ each stand for the values of both actions. The ring is consistent if each $\mathit{out}$ equals the next $\mathit{in}$. The word $k$ commits to the group's pair, and $pt$ is the salted commitment of our example. All these hashes have 64 bytes.

The word $pt$ is the group's only outer port. The rest of the first round goes into a hash $cr$: the digest key, the statement's digest $nx$, the roots of the committed columns, and two inner ports, $\mathsf{M}$ and the key commitment $rk$. As in the base, $H(cr,pt)$ then *climbs* a small Merkle tree, shared by up to eight groups, to the digest $d_1$. This now has 62 bytes.

The statement is $g$ and $(\text{record},rt_l,hist_e)$. Its digest is $nx=G(\text{record},rt_l)$, without the stubs and with $\mu(sr)$ for $sr$. For a clear record V also supplies $vbal$, the id of the first transparent input, one digest of $tp$ and the expiry together, and $mc'$ for group 0. For other records the first three are 0, 0 and the digest of the empty string.

Clauses 1 to 5 stand, with $cm'$, $\mu$ and $\psi$ moved into the witness and with $\mathrm{fee}>0$ tested in group 0. The group leaves $\psi$ unconstrained, and $P$ will check it against $\Psi$. The constraints derive from $(n,g)$ whether an action is off, and if so they force V's dummy values, $\mu=0$ and the off bit. At two 64-byte words per call, all this adds 22 hash calls to a group: one each for $ch$, $\Psi$ and $k$, two each for $\mathsf{M}$, $oc$ and $Y_1$, three each for $mc$, $\mathit{in}$ and $\mathit{out}$, and four for $pt$.

An approval proof takes $\mathsf{M}$ as an inner port and leaves it out of its oracle queries. Its digest key still comes first in its first digest. The test $\varphi$ that ties it to a group proof equates both $rk$ and $\mathsf{M}$. Signers of $tp$ sign $\mathrm{name}(\mathsf{M})$.

**The ticket** holds the pairs, the words that open $pt$ and $k$, the hash $cr$, the siblings and nonce of the climb, and a seed $tl$ from which $G$ derives $sa$. It includes $s'$ and $y^1$ only if the payment's life crosses the seam. The host derives $`\theta^{*}`$ from the plan's key $ck_0$ (S7), and includes it in the plan and in requests to devices. It derives $tl$, $s'$ and $\nu$ from the release's key $ck_1$, which does not depend on them.

**The pile proof** uses the same seven-round proof system as a group, with the same grinding bits. Its statement $x$ lists $\mathrm{ep}(h)$, each record's $(d_1,n,e)$, each nullifier $nf$ of the piles, and each pair's $\psi$ and $oc$, which V computes. It has one *line* for each group, and checks three things.

1. Each line's $pt$, numbered $(n,g,e)$, climbs to its record's $d_1$. Its $\mathit{out}$ is the next $\mathit{in}$ around the ring, and at the seam its $Y_1$ opens to $y^1$.
2. Three permutation networks (Section 2) carry the lines' words to the piles. The word $k$ goes to the pairs and $y^0$ to the nullifiers to insert. At the seam $y^1$ goes there instead, and $y^0$ to the tested pile.
3. The word that arrives at an entry matches it. For a nullifier, $\mathrm{name}(y)=nf$. For a pair, $H(\Psi,oc)=k$ and $\mathrm{name}(\Psi)=\psi$, under a call number of its own.

$P$ has one port, a digest of all the $y$ and $\Psi$ in pile order, and a block proof of the same block opens it. The reason is that Theorem M finds witnesses by rewinding, which is too slow to rely on the collision resistance of 32-byte names. The words behind the names must come from the block proof, which is read without rewinding.

The key for $P$'s randomness is the XOR of $G(tl_i,\cdot,i,\mathrm{ty},\mathrm{build},x)$ over its tickets $i$, where ty is the proof type and the build names the prover's code. So one unseen ticket keeps that key secret.

**The validator** changes as follows. An entry is *live* if it has not been cut.

- V1 runs on records. The minimum fee counts live records, stubs, nullifiers and pairs, and is tested on the block's total.
- V3 tests nullifiers one at a time, over the whole block. V counts each pile against the records under its $P$, and refuses a block in which two pairs have the same $\psi$. V4 appends all pairs in order of $\psi$. V2 and V5 stand.
- **V6′.** A group proof, with its approval proof, is a full item or lies on a live path to a top item. It needs no head. Each $P$ is derived and covered in its own block, by a full item or by a head and one live slot. It has the least size that fits, each of its groups has a line, and each line that is not idle is a live group.
- A ring lies under exactly one $P$ of its block, or else is *open*. An open ring lists, by position, its $n$ nullifiers ($2n$ at the seam), its $C$ pairs and, if $C>1$, its $C$ words $\mathit{out}$, which pay no fee. One item of the block proof for each group then makes the checks that $P$ would have made.
- V10 allows $2\lceil\text{groups}/512\rceil$ pile proofs and 16 open groups.

Block proofs hash the piles and the open rings' words along with their lists of items. What is relayed before mining carries tickets, which peers test outside the circuit, and must meet the minimum fee ring by ring.

### 1.2 Safety

Without a transaction id, the events of Theorem A need new wording. A plan fixes a change $w$ before the fee, a fee cap and a last anchor. Say that it is *mined* in block $h$ if its $C$ pairs are live there, byte for byte and with change $w-\mathrm{fee}$, beside a record that has its $n$, $R$ and $sr$ (and its $\mathrm{name}(\mathsf{M})$, if clear) and respects its fee cap and last anchor. Sup is unchanged. Lost, Frz and part (c) of Theorem A use this sense of mined. The guard of Frz counts a new $P$ or open ring against V10's limits and skips V5 on that $P$, which the game makes from its own tickets. The event Stop, an honest prover's failure, counts the nonces of $P$ too. The other three events become these.

- **Dbl.** Two nullifiers of one note are inserted; or one is tested in a block that inserts none of that note's; or one is inserted outside its own epoch; or a commitment or a pair's $\psi$ repeats.
- **Dev.** A $\psi$ of an approved plan appears in block $h$, yet one of the plan's inputs has no nullifier inserted there or remains unspent, or no record fits its fee cap, last anchor and change. Or an approved $\mathrm{name}(\mathsf{M})$ stands on a record, and the plan is not mined.
- **Thf.** A note's nullifier appears in block $h$ although its account's threshold is not met. That is, the attacker's seats in the account fall short of it, alone and together with those that approved any one plan that spends the note and is mined in $h$.

These events promise a little less than the base's. If all seeds are known, part (a) of Theorem A binds the outputs, the parts, $R$ and the expiry only for clear records.

**Theorem A-P (safety with piles; sketch).** Assume Theorem M, correct circuits, and the conditions (EQ) and (Bind) of S4 for the block proof's new items. Assume also that $P$ is a proof type of S2 with a group proof's errors (Section 2). Then parts (a) to (d) of Theorem A hold for these events, with the same bounds. For part (a) this gives 111.1 bits in the second stage and 117.2 in the first.

*Proof sketch.* By Lemma L5 of [lifting anchors](../sets/anchor-lifting.md), Theorem M can also return everything that a selected proof hashes into $d_1$, and a group with no head takes the ports of its first extracted body. Select all group proofs and pile proofs and, for part (b), all approval proofs of the *disputed* block that were not simulated. That is the block that the attacker names. For Frz it names an approved plan instead, and we take the first mined block that shows a nullifier of one of the plan's real inputs.

The game reads the words of $P$'s port from the block proof and computes their names itself, in time $T$. These calls are clear, so the base's event (Sc), a collision among names, covers them. Suppose that there is no collision, short or wide.

First we rebuild the bundles. A line of $P$ and the body of its group climb to one $d_1$, so they share $pt$, and hence $Y_1$ and $k$. Through $k$, the group's witness shares the inputs of $oc$ with V. By Lemma N the piles hold exactly the lines' words. For an open ring, the block proof's items make $P$'s checks on words that the game reads from them, and the items climb to the same $d_1$ as the groups' bodies. So the witnesses sort the block back into bundles whose nullifiers are the names of their ports. No group proof repeats, since that would repeat $pt$ and so a nullifier that V still tests.

Steps (i) and (iv) of the base's proof now stand. In step (ii), the equalities $\mathit{out}=\mathit{in}$ give each group its predecessor's descriptor and chains, and give the ring one $\mathsf{A}$ and one $\mathsf{M}$. One $\psi$ determines $\Psi$, then $(\mathsf{A},g)$, then every descriptor. One $\mathsf{M}$ determines the descriptors, the approved outputs, the parts, $sr$ and $tp$.

In step (iii), V sets the seam from $e$, so it inserts each nullifier in its own epoch, and a group whose $y^0$ is only tested inserts its $y^1$. A second spend at another anchor fails by the cases of Lemma L4. A pair and a mint have different $\psi$ outside (Sc), since these come from clear calls under the tags nm and bn, and two mints differ as in the base. So a repeated commitment or $\psi$ means two rings with the same descriptors. If they have a real input, the second ring spends it again. At another anchor this fails as above. At the same one it shows a nullifier that was inserted before, because epoch $e+1$ has no nullifiers until the seam and $Y_1$ has only one opening. If they have none, then $`vbal<0`$ and a transparent input is taken twice.

In step (v), a seat of an honest key must carry one of the approval proofs that the game simulated, on some $(\mathsf{M},g)$. Their first queries $(\mathrm{ty},g,d_1)$ no longer hold a transaction id, but the digest key keeps them fresh. By step (ii) and the rebuilding, that plan is mined in $h$ and spends the note. ∎

Two toy ledgers with ideal hashes and proofs ([one](../../code/zero-knowledge/logged-design-hiding-proofs/pile_ledger.py), [the other](../../code/zero-knowledge/logged-design-hiding-proofs/pile_rules.py)) find no violation under these rules.

In its first stage the base has two sharper results (S9), and both should survive piles. The first is Lemma S9.2. As a proof type of S2, $P$ has the property (CK) that the lemma uses, and its rounds are charged no more than those of eight groups that share a stub. Rebuilding the bundles meets only collisions on 62 and 64 bytes, besides those among names. So part (a) should keep 120.2 bits. Part (b) should keep the 114.2 bits that Theorem M gives it. Selecting the approval proofs of a whole block, in place of one bundle, costs nothing, since the charges are per query and already count every approval proof. That figure is read as in S10: for $2^{30}$ keys, with ideal values for the PRF and AES, and without the KEM's failure term, which only Lost pays.

The second is a bound against quantum attackers, proved for supply integrity and sketched for theft. Its reduction finds witnesses by searching for keys, since each group proof of the first stage carries its witness encrypted (clause 6). A group's ciphertext gains the new words, the ports of clause 6 go under $cr$, and $nx$ also hashes S9's digest of the history below the anchor. $P$ is a full item with the $y$ and $\Psi$ as plain ports, and encrypts the rest of its witness likewise, in 424 to 458 bytes per line. The key and salt of that ciphertext come from the key for $P$'s randomness, and cost B-P below one of its PRF terms, as in Lemma S9.1(i). [We compute](../../code/zero-knowledge/logged-design-hiding-proofs/pile_price.py) that 512 groups then take 57,000 rows, or 81,000 at the seam, within the bounds of Lemma Sz. A statement no longer shows a nullifier, by which V3 would refuse a repeat, so V refuses a repeated $P$, and a $d_1$ that stands on an earlier record. Finding the group that made an output takes one more search than in the base, through $P$, and a forged approval is sought among those of a block, in place of a bundle. If S9's argument goes through, the bound hardly moves. With up to $2^{13}$ groups and 32 pile proofs in a block, and 2% more honest work, [we compute](../../code/zero-knowledge/logged-design-hiding-proofs/quantum_bits.py) from S9's formulas, with ideal values for the hash function, that it reaches 1/2 at $2^{63.7}$ quantum queries for supply integrity and at $2^{60.7}$ for theft, as without piles. Both figures leave out the time spent on approvals, scans and mining, and S9 shows that enough such work makes the bound vacuous. The second is for $2^{44}$ approvals, and leaves out the KEM's failures.

We expect the base's operational results to carry over, with a few changes. Proofs are joined, merged and cut as before, and $P$ is made last. A new validator (S6.3) must test records and piles at their own height, against that block's $P$ and items. Upgrades (S6.4) must keep $pt$, the relation of $P$ and V6′. Liveness (S6.5) needs tickets as well as bodies, and a miner that proves nothing can take two piles for every 512 groups, and 16 open groups in all, where the base allows 64 block proofs. Lemma S7.2, that a private plan reaches the chain only as its own host released it, is read on $\psi$, with further PRF terms for the new blinds and salts.

### 1.3 Hiding

Someone who only reads the chain has nothing to link, since every nullifier and output is opaque to them. Piles matter against a reader who recognizes one value: a payee, or someone who knows a note's nullifiers. Such a reader no longer sees which record, and which other entries, go with that value. Tachyon [accepts that an observer sees](../../goals.md#r14) a payment's $n$, its fee and which two values form an action. Piles add at most that a payee cannot tie these to its output.

Much remains visible, and it depends on who is looking ([figures](../../code/zero-knowledge/logged-design-hiding-proofs/pile_crowds.py)).

- **A payee** still sees every record, its own pair (whose shape may show that $n\ge 3$), and whatever a rare anchor, fee, $vbal$, memo or late seam picks out.
- **Small blocks** are small crowds. Suppose that payments and blocks arrive at random, blocks of up to 16 groups are left open, and a pile holds up to 512 groups, which is 390 payments at our assumed mix of sizes. Take a random nullifier and guess which pair came from its group. We compute that the guess is right with probability 0.21 at 0.2 payments per second, against 0.021 at one and 0.0025 at twelve.
- **A listener** on the network, who may be a payee, groups every payment whose ticket it saw, and those that it missed hide only among each other. If peers serve tickets on request, it misses none.
- **Two piles** that share payments, as after an orphaned block or a fee bump, reveal their differences and their intersection. This undoes the shuffle for whatever moved between them.
- **Repeated payments** give the payer away to a payee who colludes with a server that knows who sent each payment. Take a million users of Zipf-distributed activity and 390 payments per pile. We compute that one payment leaves 296 other suspects on average, and two leave 37. Among users at most ten times as busy as the mean, these figures are 135 and 0.1.
- **Those who handle a payment** see its grouping as in the base: the holder of its viewing key, its hired prover, and whoever makes $P$ or the block proof.

To state what is hidden, call a plan *shut* if it is marked so when it is made, its account is honest, it has no transparent input, only honest mergers and block provers hold its tickets, and it is never open or cut.

**B-P (privacy with piles; sketch).** Theorem B should extend so that, for shut plans, $\mathcal{F}$ no longer leaks each release as a whole. It gives four unrelated multisets for each $P$: the records, the inserted nullifiers, the tested nullifiers and the pairs. The rest of its leak, such as the shape of the cover, remains.

The simulator would simulate each $P$ that has a shut member from its statement and port. This costs a few more PRF terms. It also gains one way to halt, when a pile departs from the simulated lines, which is charged to Theorem A's bound. The open problem is to define $\mathcal{F}$ for piles in full, and to prove Theorem B's lemmas without a public transaction id and descriptor names.

**Conjecture H-P (groupings are indistinguishable).** Given B-P, take two runs that differ only in how shut plans are grouped, none of these being open even in an orphaned block. Suppose that the runs agree, symbol by symbol, in the four multisets and in all else that $\mathcal{F}$ leaks or is told, including covers, repeats and verdicts on blocks. Then they are at most $2(\Delta+\varepsilon)$ apart, where $\Delta+\varepsilon$ is the bound of B-P, that is, Theorem B's with the added PRF terms.

Our evidence is a [symbolic observer](../../code/zero-knowledge/logged-design-hiding-proofs/pile_rules.py) of two payments, which cannot tell when we exchange their payees or inputs. It notices an exchange of payees as soon as either of two rules is dropped. No order or identifier may depend on which pairs and nullifiers a payment has, so $wid=G(\text{record},\text{stubs},\text{signatures})$. And default fees must depend on $n$ alone. The largest gain, that a payee cannot tie its output to a transparent part, is open.

Piles give up the [stable transaction id](../../goals.md#r9), and [released proofs stay linkable](../../goals.md#r18) as in the base. They also slightly weaken three goals: a [core that is blind to payments](../../goals.md#r22), [aggregation by anyone](../../goals.md#r26) and [free stripping of proofs](../../goals.md#r27).

Since tickets are the weakness, a wallet might encrypt its release and ticket to just one server, which piles a batch and hands on only the result. That server still knows the grouping. Suppose that all wallets take part, and that a batch takes 470 on-chain bytes and 2 s to publish. In [simulation](../../code/zero-knowledge/logged-design-hiding-proofs/pile_crowds.py), with twelve payments per second and three servers that each publish every 10 s, the median crowd is 41, at 12 more bytes per payment and a wait of 7 s. The block prover must then combine piles whose grouping it does not know, and drop payments from them. The toy ledgers of Section 1.2 find no violation under [one set of rules for this](../../code/zero-knowledge/logged-design-hiding-proofs/README.md), but safety, hiding and how to pay the servers are open. A server's pile proof would commit to lists that stay off chain, so the argument for the quantum bound in Section 1.2 would not cover a chain that admits it.

### 1.4 Wallets

A payee identifies a payment by the digest of $(\psi,j,cm',\mu)$, where $j$ is the output's position in its pair. Memo masks and note randomness are derived with $(\psi,j)$. The change's part no longer holds $sr$, so a payer who has found its change tries each record of that block to recover $sr$ and the fee. This search must not show in the wallet's timing. To check $sr$ against a payee's address, the payer tries every copy of the ciphertext in the block and uses each pair only once.

### 1.5 Price

In our prototype (Section 2), a pile proof for 512 groups takes 158 kB. Only its stub of 428 bytes stays on chain. In the second stage it can even pay for itself. The base's block proof opens a head for each group, at 11 hash calls. With piles it opens only $P$'s port, at two calls or fewer per line, and so it shrinks.

The table gives the change from the base with late second nullifiers. These save [8 or 9 bytes](../../code/sets/anchor-lifting/late_names_price.py) per payment, so with one merger the second stage takes 894 on-chain bytes per payment at 910, in place of S10's 902, and about 1,220 at 75. We [compute](../../code/zero-knowledge/logged-design-hiding-proofs/pile_price.py) the bytes from measured lengths of block proofs, and estimate the work by interpolating [the times of the design's prototype](../../code/systems/logged-design/chain/run_times.out). In the second stage, the low end has $P$ in a spare slot of a merge proof and a port that opens in 1.42 calls per line. The high end has it as a full item, with the prototype's port of two calls per line. In the first stage each $P$ is a thin full item, for which we charge 328 bytes as for a lift proof (Section 7 of [lifting anchors](../sets/anchor-lifting.md)). We estimate that checking it takes 4,000 hash calls for 512 groups away from the seam, most of them to hash its plain ports and encrypted witness, and assume that the block proof has room for it.

| Payments per block | 910 | 300 | 75 | 17 |
|-|-|-|-|-|
| Second stage, bytes per payment | −9 to 0 | −23 to −5 | −24 to +37 | −38 to +264 |
| First stage, bytes per payment | +4 | +5 | +14 | +57 |
| Second stage, block prover's work as a multiple of the base's | 0.44 to 0.69 | 1.0 to 1.24 | 1.1 to 1.4 | 1.3 to 1.8 |

At 910 the estimate is 1.8 to 2.9 core-seconds with piles and 4.2 without, a one-slot top included. Either is small beside the 78 core-seconds that merging such a block takes. The table takes payments of one group, so a block of 910 has two pile proofs, and the column at 17 uses our estimate for a pile proof of size 32, below the prototype's sizes. It leaves out the seam and the 64 bytes of $mc'$ in clear records.

Besides the pairs, a ticket holds seven words of 64 bytes, three siblings, a nonce and a seed. That is 0.7 kB per group, beside an upload of 186 kB in years 10 to 20.

## 2. Piles: matching by swap networks

A pile proof has to show that two lists are permutations of each other. Matching by random sums, as in [the masked proof over the merge tree](masked-merge-tree.md), takes extra rounds. A network of switches takes none, and so keeps $P$ within the proof system that the base already analyzes. Ben-Sasson et al. use such networks to check memory accesses, in [SNARKs for C](https://eprint.iacr.org/2013/507) and [its successor](https://eprint.iacr.org/2013/879).

A *switch* takes two words $a,b$ and a secret bit $s$, and outputs $a+s(a+b)$ and $b+s(a+b)$, where addition is XOR. It passes its words straight through or swaps them, provided that the same $s$ acts on all their bits. A *Beneš network* on $2^j$ wires has $2j-1$ layers of switches, and can realize every permutation. On eight wires, for example, the $2^{20}$ settings of its twenty switches give all 40,320 orders and no other map.

A pile proof of size $N$, a power of two, has lines $0,\ldots,N-1$ in V's order of records. Its networks have $2N$ wires for the nullifiers to insert, $N$ for the pairs and, if any record is at the seam, $2N$ for the tested nullifiers. Public bits feed each input wire either a line's word, which makes it a *live source*, or the *pad*, which is the hash of a fixed string under a tag of its own. Off actions and idle lines supply pads, as do lines away from the seam in the tested network. (The constraints also fix an off action's $y^0,y^1$ to V's dummy words, and all spare cells to 0.) Output wire $t$ ends at entry $t$ of the sorted pile. Past the end of the pile, each output must equal the pad on all 64 bytes.

**Lemma N (matching).** Suppose that V counts as many entries in each pile as it has live sources. Then any switch bits that satisfy the constraints give, for each pile, a bijection from live sources to entries with equal words. Conversely, every such bijection is realized by some bits.

*Proof.* A switch permutes its two words for either value of $s$, so a network's outputs equal its inputs as a multiset. The inputs are the live words and some pads, and the outputs are the entries' words and, by the count, equally many pads. Cancel the pads. This needs no assumption on $H$, even if a live word happens to equal the pad. For the converse, the looping algorithm routes any permutation through a Beneš network. ∎

The honest prover uses the [looping algorithm's](../../code/zero-knowledge/logged-design-hiding-proofs/swap_networks.py) bits, so the statement and tickets determine its witness.

A switch needs only an AND and linear constraints, which the group proof already has, so merge proofs can check $P$ with the gates that they have. Given a correct circuit that passes the checks of Lemma S2.1, $P$ is one more proof type of S2, with the knowledge properties (K) and (CK) and the zero-knowledge property (Z1). The next lemma says how large a circuit can be before S10's round errors move.

**Lemma Sz (sizes).** Take the group proof of S2 at S10's parameters, on any circuit that passes the checks of Lemma S2.1. Its round errors are at most S10's if the table has at most 255 sets of eight polynomials, and the grid has sides 64, 32 and $m_3\le 1{,}081$. The number of equations does not matter.

*Proof.* Rounds 1, 6 and 7 take their errors from Theorem 2 of [the random-modulus page](../short-proofs/random-modulus-rows.md), which reads the table only through the degree of the monomials that weight its sets. By Lemma S2.1(2) that degree is below 256 for up to 255 sets. Round 2 has error $8/q$ for any distinct nonconstant monomials of degree at most 8. A sumcheck round along a side of $m$ points has error $5(m-1)/q$, which is $2^{-119.7}$, $2^{-120.7}$ and at most $2^{-115.6}$ for the three sides. ∎

A polynomial packs 64 rows. [The prover](../../code/shared/group-proof) admits up to 1,920 polynomials besides its masks, or 122,880 rows, and $m_3\le 125$. It weights the equations that join distant rows by a product of two challenges, with one more challenge for each further 64 equations.

Our [prototype](../../code/zero-knowledge/logged-design-hiding-proofs/pile-proof) proves the second stage's relation, for records away from the seam. It treats a pad as one more word, whose name V lists, and hashes an eighth, unconstrained word into $pt$. In its witness table a hash call takes four rows, and a switch 4/3. The [times](../../code/zero-knowledge/logged-design-hiding-proofs/times.sh) are medians on one core of a Xeon 8375C.

| Groups | Switches | Rows | Proof | Time to prove | Hash calls to check it |
|-|-|-|-|-|-|
| 128 | 2,752 | 11,584 | 108 kB | 0.19 s | 1,069 |
| 512 | 14,080 | 50,304 | 158 kB | 0.31 s | 1,442 |

[A mechanical check](../../code/zero-knowledge/logged-design-hiding-proofs/pile-proof/relation.h) shows that its constraint tables express this relation, for all statements and witnesses of a given size. It is the check that Lemma S2.2 describes. It treats each bit as a formal term in the bits of the statement and the witness, and finds that every bit that is read is a witness bit or the one unknown of an equation on earlier bits. The equations that remain are tests. It then writes the relation out again, as hash calls and switches, and finds that the tests are exactly those of the relation, together with some that fix unused bits of the statement. The check is a compiled program, which compares terms by 64-bit fingerprints. Tables that lack a test pass only if its fingerprint meets one of fewer than $2^{22}$ others, so we estimate that chance at $2^{-42}$. The prototype's sizes start at 128 groups. The check passes at 128, 256, 512 and 1,024, and it [fails](../../code/zero-knowledge/logged-design-hiding-proofs/pile-proof/run_128.out) when any one term, read or constant is left out of the equations on nearby rows, and under random changes to those that join distant rows.

## 3. Sorted covers

Suppose that a merger combines, every ten seconds, whatever has reached it. The block's cover then shows which payments arrived in the same ten seconds, or *tick*. S8 calls this *rule 1*. [In simulation](../../code/zero-knowledge/logged-design-hiding-proofs/arrival_leak.py) it gives away 3.6 bits about a payment's arrival time, or 2.2 with ticks of 30 s, to an observer who knows when each tick fell. Under the alternative, *rule 0*, one party collects all the bodies, sorts the block's payments and builds a fresh tree. That tree shows nothing that the list of payments did not, but one server must download every upload and do all the merging.

We can share out that work. Let a hash assign each payment to one of sixteen *shards*. A *worker* takes one shard, sorts it, divides it into *runs* of about sixty groups, and merges each run into a tree. The block prover fetches runs from workers of its choice, and merges their tops. Anyone can recompute the whole shape from the block's list. And merge proofs use no secrets, so if everyone follows the rule, even their bytes are the same whoever makes them.

This is *history independence*, which [Naor, Segev and Wieder](https://eprint.iacr.org/2008/358) achieve for cuckoo hashing: a set's representation depends on its members, and not on how they got there.

### 3.1 The rule

The rule is a policy for workers and block provers, and V is unchanged.

- *Shards.* A bundle with transaction id $m$ has the sort key $G(pid,\text{branch},m)$, under a tag of its own. Bits of the key pick the shard. The number of shards is the largest power of 4 that leaves at least 32 groups per shard, or else 1. It is reset at heights $h$ divisible by 64, from the mean number of groups in blocks $h-164$ to $h-101$. So there are 16 shards at 910, and one below 128.
- *Runs.* Sort the rings by shard, fee band and key, breaking ties by $wid$. Rings of eight or more groups go last in their shard, as runs of their own. Among the *small* rings, a run closes at the end of the first ring that brings it to 58 groups or more, or at the shard's last small ring, so it has at most 64 groups.
- *Trees.* Merge each run in fours, level by level, and then the tops of the runs in the same way. A run of fewer than four groups goes to the block prover unmerged. The counts fix the proof types, the tops and the block proofs' lists.
- *Batches.* The merge proofs on one level of a tree form a *batch*. They share their on-chain digests, which are roots of Merkle trees with a position for each member. A run's batch of $c$ proofs, $2\le c\le 16$, takes depth 8 and the positions $16(c-1)+i$ for $`i<c`$. Other batches follow S8.

Those positions record the batch's size. Without that, someone could drop part of an honest batch and pass off the rest as a whole smaller one, whose roots would still depend on the dropped payments. In [a toy](../../code/zero-knowledge/logged-design-hiding-proofs/checks/cover_shape.py), 133 of 3,033 such truncations pass with ordinary positions, and none with ours. Cuts and joins remain possible, but they show.

A block prover can also leave a run out, and rebuild only the tree above.

**Lemma R (dropping runs).** If whole runs are dropped from a list, the rule divides the rest into the same runs as before.

*Proof.* A large ring is a run by itself. Where any other run closes depends only on its own members, unless it held the last small ring of its shard, and then it still does. ∎

Equal bytes need two hypotheses on the implementation. Neither is needed for safety.

- **(Par)** The witnesses of merge proofs and block proofs read only those fields of a body that are hashed up to its stub, that its tests determine from such fields, or that are zero.
- **(Det)** Provers take the least nonce that works, and all implementations agree bit for bit.

**Lemma U (one body).** Under (Par), two bodies that pass for the same statement and stub, and differ in a field that a witness reads, give a collision of $H$ on 60 bytes.

*Proof.* A field that is zero does not differ, and one that the tests determine differs only if a field that determines it does. So the bodies differ in a field that is hashed up to the stub. The two chains of hashes meet at the stub or below it, in two calls that agree on 60 bytes or more. ∎

Below, $W_d$ is the work factor of such collisions. The *lane* is the room that a miner reserves, in S6.5, for payments that the mergers omit.

**Theorem T (equal bytes).** Assume (Par) and (Det). Let block provers follow the rule, test the shape of what they fetch against the list, and join nothing else. Then the cover and block proofs, when their provers find nonces, are a function of:

- the chain, and whether the block is proved directly or by merging;
- the whole releases under the cover, including any that were cut, and the set of cut slots;
- the set in the lane, and any other bytes that no honest merger or block prover made.

If there are no cuts, no lane and no such bytes, then two histories made in one run of total work $T$, with the same chain, the same choice of direct or merged and the same list of releases, give equal bytes, except with probability $T/W_d+T^22^{-254}$. This holds even against those who made or held all the proofs.

*Proof.* Work up the tree. The list fixes the shape, and with it the kind and size of each slot. A merge proof is computed from these, from the statements and stubs below it, and from their bodies, which Lemma U fixes. By (Det) it leaves its prover no choice. At the top, Theorem S4.3(c) makes the block proof a function of its list, the bodies and its oracle. A collision from Lemma U shows in the run, and costs $T/W_d$. The other term pays for honest provers that find no nonce, as in S6's bound on Stop and in Proposition S6.1. ∎

Given Theorem B, it follows in sketch that a reader of the cover learns no more than these inputs, with the leak Lk in place of each release.

### 3.2 What still shows, and the price

The list itself says a little about arrival, since each worker stopped taking payments at some moment. The simulation above puts that under 0.24 bit, against 2.2–3.6. Fee bands, missing runs, the lane and any cuts show too, and someone who watches the mempool sees the ticks as before. A worker can look for its runs in the list, and a malicious one can mark its bytes. A block prover could check one worker against another, but at twelve payments per second two honest workers of a shard offer the same list only [18–47% of the time](../../code/zero-knowledge/logged-design-hiding-proofs/checks/shard_traces.py).

V does not enforce the rule, so a block prover who ignores it can leak all that it saw. Enforcing it is an open problem. Two shards may hold rival spends of one note, and unless V allows cuts, each conflict can cost a whole run. But a cut slot holds free bytes, and making it name the spend that it lost to would link the two. Bounds on floods and censorship are open too, and a shard moves only as fast as its workers.

**The price.** [We simulate](../../code/zero-knowledge/logged-design-hiding-proofs/sorted_covers.py) twelve payments per second in one fee band, with 16 shards, ticks of 10–30 s and no memos. A payment takes 935–939 bytes on chain, which is 35–36 more than rule 0 takes on the same blocks. It waits 85–104 s, much as with a single worker. Each worker keeps 0.2–0.6 of a core busy, and each block prover one core. At ticks of 10 s the sixteen workers together use 8.6 cores, where a single one would use 9.0. The simulation assumes 0.25 s per merge proof, or 76 core-seconds for the 304 merge proofs over a block of 910. [The design's prototype](../../code/systems/logged-design/chain/run_times.out) takes 78.

Others have divided such work for the sake of throughput. [Bonneau, Meckler, Rao and Shapiro](https://eprint.iacr.org/2020/352) spread a chain's proving over parallel provers, and [Garoffolo et al.](https://eprint.iacr.org/2025/645) prove batches of transactions in parallel and then aggregate them. [Manevich et al.](https://eprint.iacr.org/2024/808) map transactions to shards deterministically, and [Elsheimy et al.](https://eprint.iacr.org/2026/126) study how assigning transactions to proposers trades throughput against censorship.

## 4. Half steps: sharing the reads

A spend should not [show how old its notes are](../../goals.md#r17), so a group proof makes the same number of reads whatever it spends. In the base, a proof of *capacity* $K\ge e$ makes $K$ reads for each of its two inputs, enough for both to be as old as the chain. An input with *birth epoch* $\beta$ *owes* only the reads of epochs $`\beta\le f<e`$, and the rest are idle. An epoch of the base lasts 28 days, so $K=128$ serves for ten years. The capacity doubles in steps as the chain ages, and the upload grows from 156 kB in the first ten years to 248 kB after twenty.

Most of that room goes unused. *Half steps* keep the two *columns* of $K$ reads, but let $e$ grow to $2K$. Usually each input takes one column, which covers the last $K$ epochs. An *old* input, one that owes more than $K$ reads, takes both columns, and then its partner must owe nothing. Here are the epochs read at $K=4$ and $e=6$.

| Row $i$ | 0 | 1 | 2 | 3 |
| --- | --- | --- | --- | --- |
| Column A | 4 | 5 | 2 | 3 |
| Column B, serving the other input | 4 | 5 | 2 | 3 |
| Column B, helping with an old input | 0 | 1 | 2 | 3 |

Two notes born in epoch 2 or later fit together. A note born in epoch 0 fits beside a dummy input, and the proof does not show which case it is in. But that note does not fit beside one born in epoch 5, and a wallet that wants to spend both must do something visible. So we halve the reads for everyone, and a few payments show their age.

### 4.1 Two columns and two bits

In the base, a read climbs from a leaf of an epoch tree to one of its *subroots*, the public nodes at height 19. The circuit picks that subroot from a public table. Row $i$ now reads either epoch $i$ or epoch $i+K$, so its table must serve two trees. We climb one level further, which halves the nodes per tree and keeps the table about as long as it was.

Rule V1 takes the least capacity with $e\le 2K$. Put $L=\max(e-K,0)$, so that an input is old if $`\beta<L`$. These rules replace clause 2.

- *Tables.* Row $`i<K`$ has one table for both columns. Its even positions hold the nodes at height 20 of epoch $i$'s tree, and its odd positions those of epoch $i+K$, if that is below $e$. Other positions hold nodes over padding, under which no read passes. V hashes the table up from the subroots, and must cache it by $K$ too.
- *Two bits.* The witness bit $sw$ names the input that column A serves. Column B serves the other input if $far=0$, and the same one if $far=1$. A column takes its nullifier key and $\beta$ from the input that it serves.
- *Epochs.* Row $i$ reads $f=i+K$ if $`i<L`$, and otherwise $f=i$. The exception is column B with $far=1$, which always reads $f=i$.
- *Reads.* A row with $`\beta\le f<e`$ proves $nf_f$ absent under a node whose position has the parity of $\lfloor f/K\rfloor$. Other rows read the empty tree.
- *Fit.* If $far=0$, both inputs have $\beta\ge L$. If $far=1$, the input that is not served has $\beta\ge e$. An honest dummy takes $\beta=e$.

**Theorem A-H (half steps).** Take a chain that uses half steps from block 0 and has no upgrades. Assume the hypotheses of Theorem M and [the design's assumptions](../systems/logged-design-premises.md), read as follows. In lines 9 and 11, on correct circuits and completeness, the rules above stand for clause 2. In line 43, on proof types, the changed groups stand for the base's, at S10's parameter sets and the capacities 128, 256 and 512. Merge and block proofs are refitted to them, and meet line 9. Then Theorem A's bounds on Sup, Dbl, Dev, Lost and Thf hold, as do its parts (c) and (d) apart from Frz, with the error $\varepsilon_0$ taken from Theorem M. In the first stage, Lemma S9.2 holds too.

*Proof.* Column A reads all of $[L,e)$. If $far=0$, so does column B, and each input has $\beta\ge L$ and a column of its own. If $far=1$, column B reads $[0,K)$. Since $L\le K$, the two columns cover $[0,e)$ for one input, and the other owes nothing.

The parity test makes each read end in the tree of its own epoch, or over padding. V computed that node itself, so the path passes through a true subroot or padding, or else gives a collision. Thus clause 2 holds, and the proof of Theorem A applies unchanged. So does that of Lemma S9.2. It uses the proof of part (a), the block proofs' property (Se), which line 9 gives, and two things of the changed groups: the property (CK), which S2 gives them by the same results as (K), and the format of their digests, which is the base's. ∎

The theorem gives S10's figures for Theorem M: 111 bits in the second stage and, in the first, 114 for theft and 117 for supply integrity, which Lemma S9.2 raises to 120 as in the base. The quantum bound of S9 lies outside the theorem and the sketch below. The extra level leaves the round errors as they are: at $K=512$ a group has [1,533 polynomials](../../code/zero-knowledge/logged-design-hiding-proofs/half_step_shares.py) in place of 1,469, within the bounds of Lemma Sz. The same script estimates that checking it with its approval proof takes about 2,270 hash calls. That needs slots of size $j=36$ in S2's instance, with room for 2,304, and S10 computes the merge proofs' errors and the bounds at that size. The two smaller capacities still fit $j=31$. [An exhaustive toy](../../code/zero-knowledge/logged-design-hiding-proofs/checks/half_step_cover.py) confirms, for $K\le 5$, that no spent note passes and that exactly the pairs described above fit.

The rest of the design carries over in sketch. The guard of Frz must add that each group's inputs fit at the anchor. A device cannot test this, so the host does before approval, at every epoch index up to that of the plan's last anchor $`l_{\max}`$. Restoring a wallet (S6.2) also assumes $e\le 2K$, and at least $2a+r$ actions for $a$ old notes and $r$ others that owe reads. That doubles the fee for sweeping old dust. Theorem B needs no new leak, provided that the plan fixes which inputs share a group, the host takes the least $sw$ and $far$ that work, and $\mathcal{F}$ tests the fit in its moves Release and Job.

**The price.** [A prototype of the group proof](../../code/zero-knowledge/logged-design-hiding-proofs/half-step-proof) takes 110, 126, 158 and 222 kB at the four capacities below, and [0.2–0.45 s](../../code/zero-knowledge/logged-design-hiding-proofs/times.sh) to make on one core of a Xeon 8375C. An upload adds 31 kB, mostly for the approval proof.

| Years | Base's upload, kB | $K$ with half steps | Upload with half steps, kB |
| --- | --- | --- | --- |
| 0–10 | 156 | 64 | 141 |
| 10–20 | 186 | 128 | 157 |
| 20–40 | 248 | 256 | 189 |
| 40–80 | 370, extrapolated | 512 | 253 |

The capacity 64 is outside Theorem A-H. The base could also get part of this gain by taking finer steps, with capacities 64, 192 and 384. [Against that](../../code/zero-knowledge/logged-design-hiding-proofs/half_step_shares.py), the first three rows save 0–15, 14–29 and 28–59 kB.

**Who shows their age.** A note always fits beside a dummy. The trouble is an old note beside a second input that owes reads. The wallet can first send the old note to itself, which takes another approval and about 14 minutes: a block to be mined, and ten more until the default anchor reaches it. Or it can add a third action, and give the old note a group of its own. As in the base, the second group comes with a second approval proof. That doubles the upload, and [by the base's model](../../code/systems/logged-design/bytes/tables.py) it adds 330–490 bytes on chain in blocks of 75 to 910.

How often this happens depends on how old notes are when they are spent. Let $\tau$ be a note's age in seconds when it is spent, and put $z=\tau/600$. We use three published fits and one distribution of our own, each conditioned on $\tau$ being less than the age of the chain.

- *Log-normal:* $\ln z$ is normal, with mean 3.0 and standard deviation 3.61.
- *Log-gamma:* $\ln\tau$ has a gamma distribution, with shape 19.28 and rate 1.61.
- *Pareto:* $\Pr[z>u]=(1+u)^{-0.172}$.
- *Log-uniform* (our assumption): $\ln\tau$ is uniform between the logarithms of 4 hours and of the chain's age. It is fitted to no data, and shows what happens if old notes are much more common.

The log-normal and Pareto are fits of [Ronge et al.](https://eprint.iacr.org/2020/1550) to Bitcoin, in their Table 3. The log-gamma is the fit of [Möser et al.](https://doi.org/10.1515/popets-2018-0025) to Monero, with the parameters quoted by [Cachin and Wicht](https://eprint.iacr.org/2025/1124). We add the two other fits in Ronge et al.'s table. Each has density proportional to $(\ln z)^{\alpha-1}z^{-\gamma}$ from the start of its fitting range to the age of the chain, with $(\alpha,\gamma)=(0.151,0.86)$ from $z=10$ and $(0.062,0.585)$ from $z=2$. We place 38% and 19% of ages below those starts. The fits are extrapolated here: that table stops at 3.75 years, and a note is not old until about five.

| Distribution of note age | Payments that do not fit |
| --- | --- |
| Log-normal | 0.02–0.09% |
| Log-gamma | 0.06–0.25% |
| Pareto | 0.49–0.72% |
| Our assumed distribution | 3.6–3.8% |
| [The two other fits](../../code/zero-knowledge/logged-design-hiding-proofs/other_age_fits.py) | about 2.3%, and 9–11% |

[We compute](../../code/zero-knowledge/logged-design-hiding-proofs/half_step_shares.py) these at the end of each of the four steps, taking the worse of independent and equal ages within a payment. The worst pairing spends each old note beside a younger one that owes reads, and raises the first four rows to at most 0.19%, 0.50%, 1.45% and 6.9%, and the last to 4.8% and 16.6%. We assume throughout that half of all payments have one input. If all have two, the shares double.

### 4.2 Facts: a capacity that stops growing (sketch)

With half steps the upload still grows. To fix $K$ for good, we let a wallet make its reads in installments, in earlier bundles of its own, and cite the results. A *fact* $`H_{\mathrm{fo}}(mk,cw;lo,top)`$ says that the note with nullifier key $(mk,cw)$ was not spent in epochs $`lo\le f<top`$. The ledger keeps facts as it keeps notes, hidden under a Merkle root.

- *Columns.* A column takes any key and any interval with $lo\le top\le\min(e,lo+K)$. Row $i$ reads the epoch $f\equiv i\pmod K$ in that interval, if there is one. Its table has a fixed segment for each such epoch below $e$, and the read must end in the segment of $f$. Reads climb one level further for each doubling of the segments, so the table keeps its length.
- *Sums.* A group has two columns and two *citations*, each of which opens a fact in 49 hash calls. It takes them in the order citation, column, citation, column. Each may extend the interval so far, if it has the same key and leaves no gap. This gives four running *sums*, and a real input with $`\beta<e`$ must pick one with its own key, $lo\le\beta$ and $top=e$.
- *Posting.* Group $g$ hashes its four sums, as facts, into a salted value $X_g$. The groups that share a stub, up to eight, put these under one Merkle root $X$, each at its own position, and the last of them tests that the remaining leaves are padding. $X$ is a port, hashed in the last call of the stub's first digest. That is, the groups' own first digests climb their shared tree to a root $t$, and $d_1$ is now the first 62 bytes of $`H_{\mathrm{an}}(t,X;\text{nonce})`$. V appends $d_1$ to the note tree as a leaf of a second class.
- *Citing.* A citation follows a hidden path to such a leaf, opens this last call to get $X$, and opens a fact under $X$. It may also open a fact of a later group in its own bundle. That group lies under the citing group's own $X$, at a position that the circuit tests to be higher, or under the next stub, whose $d_1$ V adds to the statement. So a bundle's stubs are made from last to first.

Putting $X$ in the last call makes $d_1$ fix a single $X$. The other ports lie below $t$, in a tree whose siblings are unconstrained. If $X$ lay among them, an attacker could hide a second root in a sibling, and later cite false facts under it that no group had tested.

Theorem A-H should extend to these rules, because every sum is true of this chain. We induct on the height, and within a bundle on falling $g$. A column reads every epoch of its interval, as in step (i). A citation uses its group's own $X$ at a higher position, or opens the last call of a $d_1$ that V put in the note tree or in the statement. Barring a collision on 62 bytes, it then finds the same $X$ as the heads of that stub's groups. Each leaf under $X$ is padding or the $X_g$ of a verified group, whose sums are true by induction. And two true intervals with one key and no gap join into a true one. [A toy ledger](../../code/zero-knowledge/logged-design-hiding-proofs/fact_pages.py) finds no violation.

An extra bundle whose own inputs owe nothing can give both columns to an old note. It pays its fee from a note born in its anchor's epoch or from transparent coins. A wallet that has neither can put the extra groups in the spend's own bundle, each citing the next, which shows more actions but needs no wait. A spend can cite two such bundles and add its own two columns, so one wait of about 14 minutes covers $6K$ epochs, or $5K$ beside another input that owes at most $K$ reads. In the second case the old note's sum ends in a citation, so the extra bundle cited last must have the spend's epoch index $e$. At $K=128$ that is 60 or 50 years, and [we estimate](../../code/zero-knowledge/logged-design-hiding-proofs/fact_reach.py) that uploads stay at 158–160 kB. But ever more payments need the extra bundles. [We compute](../../code/zero-knowledge/logged-design-hiding-proofs/fixed_lanes.py) that by year 80 the share is 0.2% under the log-normal, 0.5% under the log-gamma, 3.4% under the Pareto and 19% under our assumed distribution. A wallet that fetches a block's digests to build its path also names that block to its server. A citation needs $t$, the nonce and the openings under $X$. These stay off chain, and $t$ depends on the release's key $ck_1$, which reads fresh bytes (S7). So a wallet that loses its files has to post its facts again.

## 5. History proofs posted by a service

In Tachyon, a *sync service* proves that a note was not spent in past epochs, and the wallet absorbs that proof into its own. Here the service's proof would leave a stub beside the payment, and the service would recognize it. One way round is to let the service post its proof on chain by itself, ahead of the spend. V checks the proof and adds its result to a Merkle tree, and the spend cites that result by a hidden path, as it cites a fact in Section 4.2 or one of our [registered claims](../recursion/ledger-registered-claims.md). The service needs a note's past nullifiers but not its future ones. So they come from a tree of keys in which one key opens one range of epochs, the constrained pseudorandom function of [Boneh and Waters](https://eprint.iacr.org/2013/352) and of [Kiayias, Papadopoulos, Triandopoulos and Zacharias](https://eprint.iacr.org/2013/379).

The citation is hidden, but asking is not. A key reveals the nullifier of any spend in its range, so a wallet hands over only closed ranges of unspent notes, once every plan on the note has expired, too long ago for a fork to revive it. The service still sees each range and its nullifiers, and so it recognizes any dropped version of a payment that showed one of them. A version dropped near an epoch boundary can share a nullifier with the retry that was mined, and so give that retry away. Withholding a post, or forking it out, can test whether a payment depends on it. A wallet that asks ahead of time has proofs posted for notes that it may never spend. One that asks at the last moment must wait for the post, which lets the service date its payment. The argument of Theorem 18 of [the page on steps that leave no trace](untraceable-steps-barriers.md), a sketch in an ideal world where proofs are opaque tokens, suggests that this wait is hard to avoid. Under its hypotheses, among them one keyless service that answers in one message and block provers that hold no keys, a spend that follows the first request for its note and does not wait is linkable, shows its age, does without [quick spends that survive an epoch boundary](../../goals.md#r25), rests on a proof that also serves other notes, or has its reads made again.

There are two simpler ways. A wallet can ask a server for the Merkle paths of its reads, and prove them itself. That shows the server the same past nullifiers and the time of asking, and needs no wait and no post. And the facts of Section 4.2, which are a sketch, stop the upload from growing with no service at all, at the price of extra bundles for old notes.
