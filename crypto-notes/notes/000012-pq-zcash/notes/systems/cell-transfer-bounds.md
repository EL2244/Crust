# Carrying the cell design's security through 13 levels of proof

[The cell design](cell-design.md) builds each transaction from identical *cells*. A cell spends two notes, creates two, and has a proof of its own. [Its specification](cell-specification.md) shows that no value is created (*supply integrity*) and that only approved spends pass (*spend authority*). But it does so *given witnesses*, as if each accepted proof came with its witness. A validator sees much less. Cell proofs are merged by proofs that verify them, these are merged in turn, and a block need carry only the top of a *tower* of 13 levels. What is left of the theorems at the top?

We go down one level at a time. Suppose that a block contains a theft, in a transaction of one cell. The block proof's statement holds a Merkle root, with a path from it to the thief's cell. We treat the hash inside that proof as a random oracle, and extract its witness. The witness holds the proofs one level down, and the path says which of them matters. We keep that one, drop the others and repeat. After at most 13 steps we hold the cell's witness, and the specification turns it into a hash collision or a forged signature. We never hold more than one proof for the cell, and one error term covers all the proofs of a level. So the errors of the levels simply add, however widely the tower branches.

The proofs also certify that nullifiers are absent from pruned history, so a double spend could begin with any false claim in the life of the chain. But these claims are about public data. Anyone with the history can point to the first false one, and that is the only one that we need to follow down.

Each step uses the random-oracle heuristic afresh, because each level computes in a circuit the hash that the level below treats as an oracle. We assume that these steps lose nothing and that the circuits are correct, and we take proofs whose error per round is at most $2^{-132}$. With ideal hashes and the other hypotheses of Theorem E, our bounds on supply integrity and spend authority then reach 1 at about $2^{126}$ classical queries, or $2^{62.8}$ quantum ones. Both figures are within two bits of those for someone who checks every cell's proof, and every claim about nullifiers, directly.

The method is that of [the tower theorem](../recursion/tower-theorem.md) and [its quantum version](../quantum-proofs/tower-quantum-theorem.md), which treat another of our hash-based ledgers, the registry design. A primed lemma here extends the one with the same letter there. [Chiesa, Guan, Samocha and Yogev](https://eprint.iacr.org/2023/1646) show that recursion loses essentially no security when extraction is straight-line, in models where circuits may call the oracle.

We work in the cell design's *keyed-data mode*, where a hash call is one BLAKE3 compression whose key may hold data and whose counter is a *tweak* that names the call's place. Our figures assume that [such calls act as a random oracle](hash-modes.md). The design's default is [the standard mode](cell-standard-blake3-mode.md), which calls BLAKE3 only through its public interface. There one long input can name many digests, and the classical figure is about $2^{122}$.

## 1. Games

### Facts about nullifiers

Validators record every nullifier. Once pruning is on, by the specification's rule N3, they sort nullifiers into *shards* by their first $c$ octal digits. For each shard they keep only a window of recent nullifiers, and the root of a trie that holds the older ones. Two kinds of *fact* then replace a lookup and an insertion.

- $\mathsf X(rt,nf)$: there is a path that shows the nullifier $nf$ to be absent from the trie with root $rt$. Rule N2 asks for this at every spend, unless the trie is empty. It takes the trie as it stood at the transaction's *anchor*, the recent height against which the transaction was proved. The path is either checked inside a proof, or carried by the block as a *raw path*.
- $\mathsf U(rt,rt',kd,n)$: inserting the $n$ nullifiers with digest $kd$ turns the root $rt$ into $rt'$. They are then *pruned*, but they leave the window only once they are in the trie at every anchor that is still allowed.

### The tower

A *stamp* is a proof together with the root of a tree of the values that it covers. Its circuit comes from a fixed table, the *registry*, and is of one of three kinds.

A *cell proof* has level 0, and its root is the digest $`d=H_{\mathrm{stmt}}(x)`$ of the cell's statement $x$. For the sake of the privacy proof, its circuit also accepts a preimage of the zero digest in place of a witness. This is a *simulation trapdoor*, the technique of [Feige, Lapidot and Shamir](https://doi.org/10.1137/s0097539792230010). Nobody generates it, since the target is a public constant, but whoever found one could forge proofs.

A *merge proof* has a level from 1 to 12, and verifies $`k\in\{1,2,8,16,64\}`$ stamps of lower level, as in Section 7 of [the registry design](registry-specification.md). An *update proof* has level 1 and no children. In both, the root is that of a binary tree under $`H_{\mathrm{sn}}`$, over slot values $y_i$ of three sorts.

| Slot | Value $y_i$ | The circuit checks |
|-|-|-|
| Plain | $`\mathrm{root}_i`$, the root of child $i$ | The child |
| Cleared | $`H_{\mathrm{cl}}(\mathrm{root}_i\Vert nf_0\Vert r_0\Vert nf_1\Vert r_1)`$ | The child, and $\mathsf X(r_j,nf_j)$ for each $r_j\ne0$ |
| Update | The digest $H_U$ of a fact $\mathsf U$ | That fact |

A cleared slot lets a merge vouch for a cell's two nullifiers. The validator computes the matching digest $d'$ with $d$ for $`\mathrm{root}_i`$ and $`r_j=e_j\,rt_j`$. Here $rt_j$ is the shard's root at the anchor, and the bit $e_j$ says whether absence is claimed. A *leaf digest* $ld$ is a value $d$, $d'$ or $H_U$ that the validator has computed for itself. The block's *maps* place these in the stamps' trees, as *active* leaves.

A merge proof does not evaluate its children's constraint matrices. It takes the values as *hints*, and *folds* these claims, with any that the children pass up, into one *accumulator* for the validator to check.

### Events

Let $W$ be a set of honest accounts. The specification defines what can go wrong by events that read the chain, the note openings that the attacker supplies, and the log of approvals kept for the signing devices. No event reads a witness, which is why each still makes sense at the top of the tower. A *version* is one proved instance of a transaction, and has $m$ cells.

| Event | In brief | Cells that it names |
|-|-|-|
| I1, inflation | Unspent notes are worth more than the pool | All |
| I2, double spend | A nullifier is recorded twice, or a note has two | None |
| I3, theft | A version spends from $W$ without its approvals | The version's |
| I4, loss | $W$ loses more than its screens showed, or a payment shown is not made | The version's |
| I5, burn | A version that spends only from $W$ fails the nullifier or balance check, though no approved transaction shares a nullifier | The version's, with those of a transaction that shares a nullifier or with all cells |
| I6, first clause | Two notes that wallets credit share a nullifier | None |

We treat one event at a time. Throughout, every consensus branch uses the specification's cell relation and the same signature verifier, and $W$ holds no key of the transparent pool, Zcash's public coins.

Call a shard's root *true* if it is the root of the nullifiers actually pruned by then. A *false fact* is an update from a true root to a wrong one, or a nullifier that was already pruned at the anchor and yet passes N2 under a true root. Let $J$ be the event that there is a false fact. Anyone who keeps the history can test it. We write CR2 for a hash collision in the note tree or the tries.

**Lemma J (the first false fact).** If a nullifier is recorded twice, then $J$ holds. The first false fact either gives CR2 from public data, or names one active leaf whose witness gives CR2.

*Proof.* Without $J$ all roots are true. A repeated nullifier then fails N2 if it was already pruned at the anchor, and is still in the window otherwise, as in the specification's Theorem 4.

So no nullifier repeats before the first false fact, and the true tries are defined. If that fact is an update, it names its leaf $H_U$. Otherwise a nullifier in the anchor's trie passed N2, in one of three ways. A nonempty trie had the empty trie's root, which is a constant; or a raw path was accepted; or a leaf $d'$ had $e_j=1$. In the last case $rt_j\ne0$ by N3, so the leaf's witness holds a path. Each case gives data that hash to a true root but differ from the true trie, and the highest level at which they differ is a collision. The trie's levels are tweaks, so $d'$ need not bind $c$. ∎

We can now say which witnesses a reduction needs. The set $\mathrm{Req}$ of required leaves holds, for each cell that the event names, one of its active leaves or its digest $d$. But if $J$ holds and the event is not I3, then $\mathrm{Req}$ is only the leaf of the first false fact, or is empty if that fact has none. The event I5 asks that a version fail whatever absence paths it is given, and we test it as "$`J`$, or failure with the true tries' own paths".

### Evidence

The challenger's *core* $C$ runs the *devices*, which hold the seeds and sign what their users approve. Everyone else runs inside the attacker $A$, including the *hosts* that drive the devices, the provers and the miners. The one exception is the honest miners' proof of work, which the core does for them on block templates, up to a cap, as in condition (c5) of [the quantum tower theorem](../quantum-proofs/tower-quantum-theorem.md).

At the end $A$ outputs a chain without its stamps and maps, whose commitments to them are read as opaque strings. It keeps the raw paths, the updates and each cell's list of active leaves. It must pass $\mathrm{NV}$, the consensus rules C0 to C5 and N1 to N3 apart from the checks on stamps and maps. It may end in a version that is not yet mined, checked only by C1, C2 and the commitments that link its cells. Or it may end in *shadow cells*, checked only by their links. These are mock cells with which a user proves that a payment or an address is theirs. Their event is that they verify for an honest account whose quorum did not attest to them, the last clause of the specification's I8. We count it under I3.

For each leaf in $\mathrm{Req}$, the attacker also gives *evidence*. For $l\ge0$, evidence $`\mathrm{Ev}_l(ld)`$ is an accepted stamp of level at most $l$, under the registry of the leaf's block or of the tip, with a path from its root to $ld$. A leaf may instead be *opened*. For $d'$ this means an absence path, of any depth, for each $e_j=1$, together with $`\mathrm{Ev}_l(d)`$. For $H_U$ it means a witness of $\mathsf U$ on the chain's own nullifiers. In $`\mathrm{Ev}_{-1}`$ every leaf is opened, and $`\mathrm{Ev}_{-1}(d)`$ is a witness for the cell, the trapdoor excluded.

The attacker wins $G_l$ if $\mathrm{NV}$ and the event hold and it gives $`\mathrm{Ev}_l`$ for all of $\mathrm{Req}$. The game fixes a bound $n$, and an output for which $\mathrm{Req}$ has more than $n$ leaves does not win. So $`G_{12}`$ is what a validator faces, and the *bottom game* $`G_{-1}`$ is what the specification treats. In $G_l^+$ it also wins by showing one of four *breaks*:

- CR1, a collision in the specification's domain hashes $`H_{\mathrm{dom}}`$ or its hash chains;
- CR2, a collision in the note tree or the tries;
- TD, the simulation trapdoor;
- FOLD, a fold that the fold's verifier $\mathrm{FV}$ accepts, with a false input claim and a true output.

In $G_l^+[O]$, the calls under the tweaks of level-$`l`$ proofs go to a random oracle $O$, which the attacker may query too. Everything else keeps the concrete hash, including circuits, statements, paths, lower stamps and breaks.

**Lemma R′ (real runs).** An attacker who can test an event, and causes it on a chain or version that a party has verified, wins $G_L^+$, provided that the run keeps within the game's bound $n$ and any caps of the core. For any validator, $L=12$. We may take $L=0$ if the party saw the cell proofs of the cells named and, in addition, pruning is off, or it keeps all nullifiers and rebuilds the roots, or it checks every $\mathsf X$ and $\mathsf U$ outside the circuit. For I3, shadow cells included, the cell proofs suffice.

*Proof.* Run the honest parties inside $A$, with the core mining for them, and stop when the event holds, as in Lemma 0 of [the quantum tower theorem](../quantum-proofs/tower-quantum-theorem.md). Rule C3 gives each listed leaf a position in a map, from which we read its path. At $L=0$, the cell proofs are evidence for the cells named, which is all that I3 requires. For the other events, the first false fact may lie elsewhere. There is none if pruning is off, or if the party keeps all nullifiers and rebuilds the roots. A party that checked the fact outside the circuit holds its paths, and these give the break CR2, as in Lemma J. ∎

### Attackers and hypotheses

Our bounds cover classical and quantum attackers. The games use the concrete hash, so we count all of an attacker's work, or *time*. The unit is one hash call, or its price in gates. An attacker with *budget* $(T,D,T_c)$ does $T$ units, perhaps in superposition, in $D$ sequential rounds. A call in superposition is the usual XOR query. It may also do $T_c$ units of classical work at any depth, whose hash calls are *free calls*. This second allowance pays for honest work and for extraction, which over a long chain far exceed $2^{64}$.

A quantum reduction has to record its oracle's queries, as in [Zhandry's](https://eprint.iacr.org/2018/276) compressed oracle, and it is itself the attacker of the next step. So quantum attackers belong to the quantum tower theorem's *class X*. They may open private random oracles, query them at the price of a hash call, and later measure them into a table. We also borrow two conditions on the core: (c1) it is classical, and (c3) it is shown no evidence.

- **FC (correct circuits).** Every circuit in the registry expresses its relation for the concrete hash. Its proofs have a *shape*, or set of size parameters, for which Lemma (round errors) below gives a round error of at most $\varepsilon=2^{-132}$.
- **$`\mathrm{IH}_l`$ (the random-oracle heuristic at level $l$).** For any attacker in $G_l^+$ that someone can write down, there is one of the same class and budget in $G_l^+[O]$, whose advantage is lower by at most $\delta_l$.
- **IM (the heuristic at the bottom).** The same holds between $`G_{-1}^+`$ and that game in [model M](../quantum-proofs/quantum-oracle-kit.md), where the compression function and the other hashes are random oracles. We need this only to put numbers on the bottom game.

We take one level at a time because a circuit that computes a proof's challenge hash leaves the random-oracle model ([Barbara, Chiesa and Guan](https://eprint.iacr.org/2024/728); [Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118)), as [the chapter on recursion](../../07-recursion.md) explains.

## 2. One level

The proof system supplies *round-by-round knowledge soundness*: after each prefix of a transcript at most a fraction $\varepsilon$ of challenges is bad, and an accepted transcript with no bad challenge yields a witness. Our proofs use [the hiding binary-field proof](../zero-knowledge/hiding-binary-iop.md) in [its shorter, pinned variant F](../recursion/pinned-folding-level.md), and large merges use [the wide level](../short-proofs/wide-aggregation-level.md). Appendix G of [the standard-parts design](standard-parts-design.md) writes out the combined protocol.

**Lemma (round errors).** Take any circuit of the registry, in a shape that meets the conditions of G.1 there, has no region and, if it is wide, uses the carry block. With true hints, its proofs are round-by-round knowledge sound, with the errors of Theorem I there, where $B$ may also be the bound of any [certificate](../short-proofs/johnson-correlated-agreement.md) for the level's $n$, $D$ and $A$ (Lemma 10 of that page). These depend on the shape alone.

*Proof.* Theorem I holds for any fixed wiring between hash calls, so it covers cells, merges with or without clearing, and updates alike. It concerns the interactive protocol, which the mode of hashing changes in one place. There a hiding proof stores each column of its first oracle under a linear mask, and here it stores the column itself and leaves the salt to the hash. The proof of Theorem I uses only that the columns are fixed before the first challenge. ∎

[The prototype's registry](../../code/systems/cell-transfer-bounds/registry_sizes.out) has 14 circuits in the standard mode, and proves clearing and updates in the shapes of its merges. For the prototype's shapes [the errors come to](../../code/systems/cell-design/certificates.out) between $2^{-132.03}$ and $2^{-133.03}$ in the keyed-data mode, and between $2^{-132.04}$ and $2^{-132.78}$ in the standard mode. There an integer certificate for [the proximity bound](../short-proofs/johnson-correlated-agreement.md) takes the place of Theorem I's closed form for $B$.

To extract, we read a proof out of the table of oracle queries. An input has 32-byte *windows*, each of which *names* the digest of a call at a tweak of lower rank. Following them down from a transcript call is a *walk*, and it recovers the prefix $\mathrm{rd}$ of the proof. The table is *bad* if two entries at one tweak collide, or if some challenge is bad for the prefix below it. A new answer can disturb an old entry only by hitting one digest, which that entry *forbids*. So with $p=2^{-256}$, a table of $Q$ classical queries is bad with probability at most

```math
Q\varepsilon+Q^2p/2.
```

This is Lemma D of [the tower theorem](../recursion/tower-theorem.md). Lemmas 2 and 3 of [its quantum version](../quantum-proofs/tower-quantum-theorem.md) sort the tweaks into *classes* of equal rank, and give a bound $\kappa(T,D,T_c)$ whose leading term in $\varepsilon$ is $`6T\min(D,T)\,\varepsilon`$. It also depends on a constant $c_N$, about 13 times the number of tweaks in a proof. We write $\kappa_l$ for the classical or quantum bound at level $l$.

Our proofs differ in one way that matters. A cell proof hides its Merkle leaves by *sealing* them. The digest $d_x$ of leaf $x$ is shifted to $d_x+b+T_as_x$ and hashed with a salt $s_x$, where $T_a$ is a linear map and the *seal key* $(a,b)$ comes in the prover's first message. A seal's input alone no longer names $d_x$. But the entry that ends the first message can name it instead.

**Lemma D′ (the table).** Lemma D, the quantum Lemmas 2 and 3, and Theorems 1 to 3 of [the sharper bounds for one layer](../quantum-proofs/one-layer-fold-quantum.md), in their case with no light position, all hold with sealed leaves, with the trees' top nodes absorbed by the root's chain (change D4), and with challenges squeezed 64 bytes at a time.

*Proof.* Rank the transcript's tweaks above the tree of the first message, and let $y$ be that message's last tweak. A walk through an entry at $y$ reads $(a,b)$ from the message's transcript entries. In such a walk, the seal entry for $x$ names the digest $d_x=\text{its key}+b+T_as_x$, at the last tweak of the chain for $x$. Other walks stop at the seals, as does one that finds part of $(a,b)$ missing. This loses nothing, because no challenge lies below $y$ and a verified proof has its whole transcript in the table.

If there is no collision, an entry at $y$ has one walk, and the value that it names at a chain's last tweak is fixed by entries of higher rank. So it forbids one digest there, and seal entries forbid none. As before, each entry forbids at most one digest per tweak, and a walk names one value per position, read from higher classes. Under D4, the three windows of a call in the root's chain name the call before and two subtrees, which have distinct tweaks of lower rank, and each such call is a class. All the squeezes of one input count as one oracle answer, of which windows hold only the first 32 bytes. Lemma (new hashing) of the pinned variant has the details. ∎

**Lemma X′ (all stamps of one level).** Let the shapes be as in FC. If the table for level $l$ is not bad, then every stamp of that level whose verifier's calls lie in the table, and accept with the true hints, yields a valid assignment for its circuit. This holds even if registries with the same table of circuits and the same shapes share their tweaks, as long as their digests differ.

*Proof.* As for Lemma X, with the bad challenges and the extractor of Lemma (round errors). Windows read only the table of circuits and the shapes. The bad challenges depend also on the matrices, and these are fixed by the registry's digest, which stands in the clear as the first key of the transcript. ∎

**Lemma F′ (the fold).** Let the fold have the tower theorem's layout S, in which it absorbs each child's last transcript state and hints. With two hints per child, it has $N\le3k\le192$ claims. Then Lemma F holds: if the fold's hash calls, the transcripts' and those of the chain $`H_{\mathrm{agg}}`$ that hashes a merge's statement go to one random oracle, FOLD obeys the bound of Lemma D with round error

```math
e_f=191/2^{192}\approx2^{-184.4}.
```

*Proof.* Take the oracle points of Lemma F, cut to their digests. Later squeezes and the upper halves of outputs are sampled first, and no walk reads them. In the pinned variant a claim's weights depend on $s'$, which is a message, and on $\rho$, which is a squeeze of an input in $\mathrm{rd}$. So a complete $\mathrm{rd}$ still fixes every claim. Lemma F0 needs only fixed weights, and counts at most $\max(N-1,2)$ bad challenges in the field of $2^{192}$ elements. ∎

For bounds at limited depth, a walk names at most 64 values in each of at most $2^{11}$ classes. Section 3 uses this, and Theorem 5 of the bounds for one layer applies with $`m^*=64`$ and $L_w=2^{17}$.

**Lemma K′ (domains).** Two different evaluations of domain hashes or chains with equal outputs give a collision of the compression function, in which both chaining inputs are constants or compression outputs. Outside CR1, the outputs of $`H_{\mathrm{stmt}}`$, $`H_{\mathrm{cl}}`$, $H_U$ and $`H_{\mathrm{sn}}`$ all differ.

*Proof.* Each domain has a fixed input length of 0 to 160 bytes, and none has 16. A statement has five blocks, and the last index in the chain for $kd$ fixes $n$. These are the conditions of Lemma K of [the registry design](registry-specification.md). ∎

**Lemma A′ (one level).** Assume FC, and let the core meet (c1) and (c3) and make no call under the tweaks of proofs, folds or $`H_{\mathrm{agg}}`$. An explicit reduction turns an attacker in $G_l^+[O]$ into one in $`G_{l-1}^+`$. It loses at most $\kappa_l$ in advantage, and adds the time $t_X$ of one extraction for each leaf in $\mathrm{Req}$.

*Proof.* The reduction simulates $O$ and keeps its table, by Theorem 4 of [the quantum tower theorem](../quantum-proofs/tower-quantum-theorem.md) if the attacker is quantum. It passes on breaks, lower stamps and the opened parts of evidence, none of which read $O$. Take a stamp of level $l$ with a path to $ld$. Unless the table is bad, Lemma X′ and FC give its witness. Below, "equal" means equal or a break CR1, which we output.

Let $l\ge1$. The witness and the stamp have equal inputs to $`H_{\mathrm{agg}}`$, so equal roots and accumulators. Walk down the path and the witness's tree together. The path cannot end inside the tree, since $ld$ is not an output of $`H_{\mathrm{sn}}`$. So we reach a slot $y_i$, and the rest of the path leads from $y_i$ to $ld$.

- *Plain.* Evaluate the claims of child $i$. If one is false, the witness holds a break FOLD, since the stamp's accumulator is true. Otherwise the child is an accepted stamp, and with the rest of the path it is $`\mathrm{Ev}_{l-1}(ld)`$.
- *Cleared.* As $y_i$ is an output of $`H_{\mathrm{cl}}`$, the path ends here and $ld=d'$. So $`\mathrm{root}_i=d`$, the $nf_j$ are the cell's, and $`r_j=e_j\,rt_j`$. If $e_j=1$ then $r_j\ne0$, so the witness holds a path for $\mathsf X(rt_j,nf_j)$. As in the plain case, we get FOLD, or the child with an empty path is $`\mathrm{Ev}_{l-1}(d)`$. We have opened $d'$.
- *Update.* Likewise $ld$ is an $H_U$ with the same $(n,c,rt,rt',kd)$. The two chains for $kd$ give equal nullifiers, so the slot's witness opens $ld$.

Let $l=0$. The witness is the trapdoor, or the root is $`H_{\mathrm{stmt}}(x')`$ for a statement $x'$ that the witness satisfies. In the second case the path is empty, $ld=d$ and $x'=x$. ∎

**Theorem 0′ (transfer).** Assume FC and $`\mathrm{IH}_0,\dots,\mathrm{IH}_L`$, with a core as in Lemma A′. Fix an event and the games' bound $n$ on its leaves, and take $L$ and an attacker as in Lemma R′, classical or of class X, with budget $(T,D,T_c)$. Let $`T_c^*=T_c+\mathrm{hon}+n\sum_l t_X`$, where $\mathrm{hon}$ is the honest work outside the core. Then the event has probability at most

```math
\mathrm{Adv}(G_{-1})+\mathrm{CR1}+\mathrm{CR2}+\mathrm{TD}+\mathrm{FOLD}+K+\sum_{l=0}^L\delta_l,\qquad K=\sum_{l=0}^L\kappa_l(T,D+L,T_c^*).
```

The first five terms are success probabilities of one attacker with budget $`(T,D+L+1,T_c^*)`$, and if $L=0$ we drop FOLD from the games and from the bound.

*Proof.* Apply Lemma R′. For $l=L$ down to 0, apply $`\mathrm{IH}_l`$ and then Lemma A′, which returns to a game with no oracle, one level lower. The budgets grow as in Theorem 5 of the quantum tower theorem. A win in $`G_{-1}^+`$ is one of the five events. ∎

The assumption is close to the conclusion. If the bottom game is hard, then $`\mathrm{IH}_0,\dots,\mathrm{IH}_L`$ together are equivalent to the hardness of $G_L^+$, up to the error terms (Section 6 of [the tower theorem](../recursion/tower-theorem.md)). What the theorem adds is Lemma A′: an attack that uses one level's hash only as a black box gives an attack on the level below, and neither wide merges nor facts about nullifiers open another way in.

## 3. The bottom game

### Collisions and folds

Besides CR1 and CR2 there is CR3, a collision in the hashes that no circuit computes: $B_2$ (BLAKE2b), and $H_2$ and $G$ (cSHAKE256). It concerns the trees under a transaction's identifier and signed digest, the preimage of policy leaf 15, and the specification's values $sh'$, $ad$, $acc$, $vs$, $nk$, $rcm$, $k$ and $fp$. Each has a full 32 bytes. No step of the proofs for I1 to I6 compares a shorter value: an address check, diversifier, version salt, nonce, note header or memo tag.

Let COL be the event that the game shows CR1, CR2, CR3 or TD, or an opened nullifier equal to zero. One term bounds them all. To state it we need the *families* into which tweaks fall. Families 0, 3 and 4 are the domain hashes, ledger trees and chains. Families 5 and 6 are proofs and folds, and 11 and 12 are the signature's proofs and its key function.

**Lemma (fold and collision terms).** Take model M with families 11 and 12 fixed to any functions. Let the core meet (c1) and (c3) and make no call in families 5 and 6 or in $`H_{\mathrm{agg}}`$, and let an attacker of class X with budget $(T,D,T_c)$ play $`G_{-1}^+`$.

(a) $\Pr[\mathrm{FOLD}]\le\kappa(T,D,T_c+2^{17})$, taken with $e_f$ for $\varepsilon$ and with $c_N=2^{11}(13\cdot64^2+12)\approx2^{26.7}$.

(b) Let $R$ bound $T_c$ plus all calls that the core and the final check of the winning condition make in families 0, 3 and 4, to $B_2$, $H_2$ and $G$, and to the prehash $\mathrm{ph}$ if long inputs use one. Then $\Pr[\mathrm{COL}]\le\mathrm{col}(T,D,R;p,p)$, the bound for pairs and targets in Lemma 3C of [the quantum tower theorem](../quantum-proofs/tower-quantum-theorem.md).

For a classical attacker the bounds are $Qe_f+Q^2p/2$ at $Q=T+T_c+2^{17}$, and $Qp+Q^2p/2$ at $Q=T+R$.

*Proof.* We use the letters of that page's Section 3. Each part keeps some oracle points, and samples the others first, so that they stay out of the recorded database (K4 of [the oracle lemmas](../quantum-proofs/quantum-oracle-kit.md)). The attacker, its private oracles and the core together form one run of Lemma 3 or 3C. The calls of the core and the final check are free calls, so they lie in the recorded history.

(a) Keep the points of Lemma F′ at the tweaks that $\mathrm{FV}$ can call for some circuit of the registry. The core calls none of them, and the matrices, the registry and the key of $`H_{\mathrm{agg}}`$ are constants. Take the windows and bad challenges of Lemma F. Lemma D gives the set $L_1$ of forbidden digests, and Lemmas F0 and F′ give the set $L_0$ of bad answers, so Lemma 2 holds for a single query.

For a batch of parallel queries, order the classes as the blocks of $`H_{\mathrm{agg}}`$, then the transcript calls, then the fold calls. They form one component, of at most $2^{11}$ classes. A collision lies within one class, and a window names one tweak of a lower class. A walk names at most one value per child in class $j$, so at most 64, all read from higher classes. Children of the same level and shape share tweaks, so one query may be eligible to match several of these values; equal values at one tweak count once. With $k_j$ queries in the class, bound (W) of K4 therefore gives $13\cdot64^2k_jp$ in place of $13N_jk_jp$. The rest of the proof of Lemma 2 is unchanged and gives $c_N$, and Lemma 3 uses only Lemma 2, $L_0$ and $L_1$.

The verifier $\mathrm{FV}$ makes at most 64 calls per class, or $2^{17}$ in all. If the table is not bad, each $\mathrm{rd}$ is $\mathrm{FV}$'s own run and no challenge is bad, so Lemma F0 excludes a win.

(b) Keep families 0, 3 and 4, including the calls that derive the domain keys, and keep $B_2$, $H_2$, $G$ and $\mathrm{ph}$. A free call copies a point's whole answer. Relate two points if their answers share the first 32 bytes, even across oracles, and let the targets be the answers that start with 32 zero bytes. By Lemma K′, CR1 gives a related pair. So do CR2 and CR3, since each value concerned is the first 32 bytes of an answer. TD and a zero nullifier give a target. The core or the final check evaluates both sides of every comparison, so Lemma 3C applies. The classical bounds are those of Lemmas D and 3C. ∎

Let Forge be the event that the game shows a valid signature, under an honest key, on a message that no device approved or attested under that key.

**Proposition B (the bottom game).** In $`G_{-1}`$, each of I1, I2 and the first clause of I6 implies COL. For the specification's devices, without faults, and under its assumption on the transparent layer, each of I3, I4 and I5 implies COL or Forge.

*Proof.* If $J$ holds and the event is not I3, Lemma J gives COL. Otherwise we hold witnesses for the cells named, and for every event but I3 there is no false fact, so by Lemma J no nullifier is recorded twice. The specification's Theorem 1 then turns I1 into COL. Two openings of one note with different nullifiers give CR1 by its Lemma N(a), with no witness. For I6 the first step in proving its Theorem 3 suffices, with no witness, since a wallet that credits a note recomputes its commitment, taking $\rho$ to be the nullifier filed beside it.

For I3 and I4, Theorem 2 applies to one version at a time. Its witnesses tile the version with signed ranges, and outside Forge those that meet $W$ were approved. For shadow cells, the last step in proving Theorem 3 takes its place. For I5, either a nullifier is zero; or a shared nullifier was recorded without approval, which is I3; or the true roots have absence paths and the balance check holds by Theorem 1. ∎

The event I5 sets aside rule C3's cap of 65,536 bytes on a block's raw paths. For $m\le3$ and $c\ge2$ this changes nothing, as even the longest paths fit. But in our design a transaction of 14 or more cells can be jammed. Circuits check absence only to depth 17, and a nullifier's path is deeper if four pruned nullifiers share its first $c+17$ digits. It then needs a raw path of at least 18 levels. A level has four siblings of 32 bytes and the leaf has 96, which makes $18\cdot128+96=2{,}400$ bytes if no sibling is empty, and 28 paths of that length exceed the cap.

Someone who can compute an account's nullifiers, such as a holder of its full viewing key, can look for these five-way matches by varying dummy notes or notes that they pay. Among $N=2^{3(c+17)}$ prefixes, 28 matches take about $q$ trials, where $q^5/5!=28N^4$. That is $2^{55}$ at $c=5$ and $2^{62}$ at $c=8$, the two values of $c$ for which the design is costed. [Liu and Zhandry](https://eprint.iacr.org/2018/1096) find one match in about $N^{15/31}$ quantum queries, here $2^{32}$ and $2^{36}$.

These figures price the matches alone. A match leaves the siblings on its new levels empty, and the encoding omits those. To make a path long as well as deep, the attacker must also get a few near misses into the trie at each level. A search aimed at 28 given nullifiers finds both matches and near misses, in about $2^{69}$ trials at $c=5$ (Section 10 of [the page on static nullifiers](../sets/static-nullifier-exclusion.md)). For that search it is enough to learn the nullifiers in advance, say from a version that was sent but never mined. A jam files none of the victim's nullifiers. Each keeps an absence path, by the specification's Theorem 4, and for $c\ge2$ a block's cap has room for any six raw paths. So the payment must be split, as a new request after its deadline, into transactions whose raw paths fit.

### A device that reads once

A signature's security game has one step for signing: a message goes in and a signature comes out. A real device reads the request piece by piece, shows pages and waits for buttons, while a malicious host chooses what to send next. A device that read the payee twice could be made to show one and sign for another. Ours reads each item once, and reads nothing after the user's final approval. We show that the host might then as well have sent the whole request at the start.

A *session* is one run of the firmware $\Pi$, for APPROVE, ATTEST, EXPORT, ENROL, SHOW, or the call in which transparent keys sign a transaction with no cells. Its steps are *read* (one item from the host), *draw* (randomness), *show*, *button*, *key call* and *out*. The *atomic call* $\mathrm{At}(\mathrm{seed},x,z)$ is $\Pi$ with every read answered from a whole request $x$, every draw from $z$, and every button step by a press.

The *secrets* are the seed, the secret spend keys and their ancestors, everything derived from a spend key except its public key $ak$, and the bytes of spend signatures not yet sent. A value is *open* if $\Pi$ computes it, with oracle calls, from the items read, the randomness drawn, the keys $ak$, other derived values (transparent keys among them) and whether the signer gave up.

**Assumption (firmware).** $\mathrm{At}$ is the call of the specification's Section 7. An update replaces $\Pi$ between sessions and reads no secret. Moreover:

- **(o1)** Sessions run one at a time, from the idle screen with RAM cleared. Showing the idle screen ends a session, and only the seed and firmware persist.
- **(o2)** A read copies its item to RAM once. Nothing is paged out, and the state of $\Pi$ changes only by its own steps.
- **(o3)** A show redraws the whole screen. Between two shows of a session lies a button step, unless the second is the idle screen. A button step returns no value. It takes one push that begins in this session, after the current screen has been up for a fixed *dwell* with all buttons up. Other pushes change nothing, or end the session with a fixed message.
- **(o4)** Spend keys sign only after the *signing gesture*, a button step under the last page, and only the message held in RAM. The signer's randomness is drawn then. No read follows a button step that releases anything, except the first in ENROL.
- **(o5)** Secrets enter only key calls. These derive an $ak$ or another derived value, or are Sign, which runs the signer twice and checks the runs. The bytes that Sign returns go to out steps, in order, and nowhere else. Screens, tests outside key calls, the place of every out and the content of every other out are open.
- **(o6)** The host or the user may stop a session at any step. Durations and faults are not modeled.

Generating, importing and wiping a seed, the only calls in which seed words are typed or shown, exchange nothing with the host and are not logged.

The specification already asks for one session at a time from cleared RAM, one reading without paging, the rule on presses and (o4). The other clauses are additions.

**Lemma (one reading).** Make Assumption (firmware). Let $A$ choose the items, pushes and stops, and let $C$ hand $A$ every derived value that is not secret and all randomness drawn, the signer's included.

(a) A session's screens, presses, key calls and outs are a prefix of those of $\mathrm{At}(\mathrm{seed},x,z)$, for every $x$ and $z$ that extend what was read and drawn. At most the fixed message and the idle screen follow.

(b) Each press began under the screen logged with it, after the dwell. A byte of a spend signature leaves only after every page that $\mathrm{At}$ shows on $x$ before signing was pressed in this way. By then $x$ has been read whole, and the message signed is the one that $\mathrm{At}$ signs on $x$.

(c) $C$ can run the session with key generation, one whole Sign per account at the signing gesture, and oracle calls whose inputs are functions of $A$'s view. All messages except the bytes of spend signatures are such functions.

*Proof.* (a) Induct on steps. Both runs start in the same state, by (o1). A read or draw gives both the same value, a button step returns only on a push that counts (o3), and nothing else changes the state (o2). By (o1), no push, item or RAM passes to the next session.

(b) By (o3), a screen stays unchanged until the button step under it ends, and each page but the last is left only through such a step. The last has the signing gesture (o4). No read follows it, so the items read are all that $\mathrm{At}$ reads, and by (a) the pages and the message are those of $\mathrm{At}$.

(c) By (o5), $C$ answers a derivation by key generation or with a value that it hands out, and computes the rest from open values. Later items may depend on earlier outs and screens, but these are open too. In particular, $A$ holds ENROL's nonce and SHOW's diversifier from the moment they are drawn, and ENROL and EXPORT release only keys $ak$ and values handed out. At the gesture $C$ calls Sign, gives $A$ the whole output, and emits as much of it as the session lasts for. Without faults the two runs agree, and a signer that gives up is an interruption, which the signature's game allows. ∎

No hash is compared, so there is no error term. The lemma serves integrity only, since $C$ gives away everything but the secrets.

### From the device to the signature

The default signature is [the preimage-proof signature](../signing/one-call-device-signatures.md), a zero-knowledge proof that the signer knows the BLAKE3 key behind $ak$. We combine Theorem A of [its analysis](../signing/preimage-proof-signature.md) with [the bound for devices](../signing/device-authority-quantum.md), and the table gives the hypotheses of both, under their own labels.

| Hypothesis | For our device |
|-|-|
| Atomic sessions: each is a prefix of the atomic call, and the attacker can compute all other messages | Lemma (one reading), under Assumption (firmware) |
| A key signs only under its own, rederived $ak$ (R3) and only digests $`H_{\mathrm{msg}}`$ (R4), has no other use (A6), and comes with its algorithm (A7) | Met; the policy holds the algorithm |
| The core meets (c1), (c3) and (c2′): it makes no call in families 5 to 8 or $`H_{\mathrm{agg}}`$, and uses the hash's code only for the key function | Met |
| Different signing runs get different masks (FR) | Met by drawing fresh randomness (H1). If that can be replayed, the signer must hash its whole firmware (H0) |
| Every build of the firmware conforms: it obeys A1 to A5 and the signature page's five conditions on builds, with a signing run of at most $2^{17}$ units. There are no faults | Assumed; A1 to A5 are among rules SR1 to SR8 in Appendix A.4 of [the design](cell-design.md) |
| The seed enters only $H_2$ and the derivation of transparent keys (XK), the inputs of $H_2$ are injectively encoded (R8), and any prehash of long inputs has the format LC | Assumed |
| Transparent inputs are spent once (X1) | Lemma (transparent side), in the design's Appendix A.6, under Assumption (transparent layer) there, which we make |

One question remains open. A shared account's index is a 16-byte hash, and the specification's Section 6 notes that two enrollments can be given the same index with about $2^{64}$ classical hashes, or $2^{43}$ quantum queries. COL does not count such a match, and Lemma (one reading) does not treat what it reveals. We take it as part of the first row that it does not help toward our events. At the counts of Section 4 the classical allowance $`T_c^*`$ alone exceeds $2^{64}$. So the attacker in the bottom game can always make the match, and our figures for I3 to I5 rest on this assumption with no error term.

The game allows $2^{30}$ seeds of $s$ bits and $2^{30}$ key paths. Each path that a session touches counts toward this cap, each account that signs counts as one signing run, and the session's oracle calls count in $R$.

**Lemma V (devices).** Assume the table's hypotheses, and let $H_2$ and the derivation of transparent keys be random oracles. Let $`\mathrm{Adv}_{\mathrm{SIG}}`$ bound forgery under independent keys with adaptive corruption, in the game where each key meets FR in one of the table's two ways. Under H1 the challenger draws the randomness of each signing run and the attacker learns it. Under H0 the attacker may choose it, and a request that repeats build, message and randomness repeats the signature. Put $e_1=2^{30-s}$. Then

```math
\sqrt{\Pr[\mathrm{Forge}]}\le2\sqrt{DTe_1}+\sqrt{\mathrm{Adv}_{\mathrm{SIG}}+Re_1+2^{64-s}}.
```

Classically, $`\Pr[\mathrm{Forge}]\le\mathrm{Adv}_{\mathrm{SIG}}+(T+R)e_1+2^{64-s}`$.

*Proof.* Let $C$ hand $A$ every derived value that is not secret, and count as leaked any member of an account that $C$ did not generate. By Lemma (one reading), all but key generation and signing is a function of $A$'s view. Pass 1 of Theorem 1 of the bound for devices makes the values derived from seeds independent, at the cost of the terms in $s$. What is left is the signature's own game. Under H1, $C$ relays the randomness that the game draws at the signing gesture. Under H0 it passes on whatever the device's generator gives, even if $A$ set it. Even a signature that is cut short follows a logged approval. ∎

### End to end

Let $`C_{\mathrm{AP}}`$ be the core that runs the specification's devices with the preimage-proof signature, and refuses beyond the caps of Section 4. Let $`C_{\mathrm{pub}}`$ also publish each spend key as it is generated. Supply integrity holds even then, so it needs nothing from the signature.

Spend authority needs one more heuristic step, because the signature is itself a proof that the cell's circuit verifies. Section 4 of [the signature's page](../signing/preimage-proof-signature.md) defines it: $`\mathrm{IH}_{-1}`$ replaces family 11 by an oracle in the bottom game. That page also narrows IM, since a signer proves a statement about the concrete key function. The step $\mathrm{IM}^\circ$ leaves families 11 and 12 concrete, and model M′ leaves family 12 concrete. We read all these for our two cores. OW is the one-wayness of the key function over all the keys.

**Theorem E (end to end).** Assume FC, and take an attacker as in Theorem 0′. In FOLD, COL, Lemma V and OW, read $D$ as $D+L+1$.

(a) Assume $`\mathrm{IH}_0,\dots,\mathrm{IH}_L`$ for $`C_{\mathrm{pub}}`$. Each of I1, I2 and the first clause of I6 has probability at most

```math
K+\mathrm{FOLD}+\mathrm{COL}+\sum_l\delta_l.
```

Under $\mathrm{IM}^\circ$, whose loss joins the sum, FOLD and COL obey Lemma (fold and collision terms) at $`T_c^*`$. With pruning off, no nullifier is ever recorded twice.

(b) Assume $`\mathrm{IH}_{-1},\dots,\mathrm{IH}_L`$ for $`C_{\mathrm{AP}}`$, and the hypotheses of Lemma V. Each of I3, I4 and I5 obeys the same bound plus $`\Pr[\mathrm{Forge}]+\delta_{-1}`$. Lemma V and the signature's Theorem A bound Forge by oracle terms and OW, for an inverter whose budget we estimate at $`(4T,\,7D+1,\,2T_c^*+2^{85})`$. The last term is $2^{66}$ signing runs at $2^{17}$ units each, and $2^{84}$ for the core. For numbers, $`\mathrm{IH}_{-1}`$ and IM merge into one step to M′, and we assume that OW has its value for a random function. This asks more than a 128-bit claim. Take $L=12$ and the counts of Section 4. If one-wayness for one key is granted at time$`/2^{128}`$, the signature's Lemma O(i) [gives](../../code/systems/cell-transfer-bounds/readings.py) a bound of about $2^{-13}$ at $T=0$, and 95.9 classical bits. If OW over all the keys is granted at that rate, these are $2^{-43}$ and 125.3.

(c) Let the signature be ML-DSA-87, with at most $2^{64}$ runs per key. Given witnesses, and with neither $`\mathrm{IH}_{-1}`$ nor OW,

```math
\mathrm{Adv}_{\mathrm{SIG}}\le2^{30}(\mathrm{EUF}+2\,\mathrm{prf}')+2^{-99},
```

where EUF is the advantage in forging under one key, and $\mathrm{prf}'$ is that against the pseudorandomness of ML-DSA's key expansion and hedged randomness.

*Proof.* By the table, both cores meet the conditions of Theorem 0′. Its proof leaves an attacker with budget $`(T,D+L+1,T_c^*)`$ in $`G_{-1}^+`$, at a loss of $K+\sum_l\delta_l$.

(a) An attack beside $`C_{\mathrm{AP}}`$ is also one beside $`C_{\mathrm{pub}}`$. For these events Proposition B compares only hashes computed from witnesses, openings and the chain, and reads no secret. So a win implies FOLD or COL, whatever the hash functions are, and after $\mathrm{IM}^\circ$ the lemma bounds both. With pruning off the window holds every nullifier, so rule N1 refuses every repeat.

(b) The cell relation ties an unused signature check to nothing else, so dropping such checks from $`G_{-1}`$ only helps the attacker. Every other check holds an accepting run of the signature's verifier. Apply $`\mathrm{IH}_{-1}`$. Proposition B holds for every value of the new oracle, so a win implies FOLD, COL or Forge, and in M′ the lemma bounds the first two for each value of family 11. Lemma V bounds Forge by $`\mathrm{Adv}_{\mathrm{SIG}}`$. Theorem A, at the tighter set of its Section 1, bounds that in turn, with the verifier's calls among its free calls. Its inverter must also run $C$ and answer for the seeds that leak, which gives the budget, as for Corollary C there.

(c) This is Lemma L1 of [authorization from a standard signer](../keys/stock-signer-authorization.md), for independent keys. Theorem T1 there turns a theft into such a forgery or a collision. ∎

Carrying (c) through the tower is only a sketch. The ML-DSA circuit needs the sumcheck rounds that the pinned variant drops (change D3), up to $4k$ claims in a fold, a hash chain for key digests and its own device rules. It also computes Keccak, and we have no argument for treating $H_2$ as an oracle beside it. If all keys share one matrix, their joint unforgeability $`\mathrm{MU}_S`$ is a hypothesis of its own (Section 3 there).

## 4. Bits

Here *bits* means $\log_2$ of the $T$ at which a bound reaches 1, rounded down, with ideal hashes and every $\delta_l=0$. Reading the events' bounds at 1/2 costs at most 0.6 bit in the table's first two columns and 1 bit in the others. [Short scripts](../../code/systems/cell-transfer-bounds/README.md) compute the figures.

We allow $2^{40}$ cells, $2^{66}$ signing runs, at most $2^{64}$ of them under one key, and $2^{10}$ builds of the firmware. The calls of the core and the final check that count in $R$ are capped at $2^{80}$, so that $`R=T_c^*+2^{80}`$. The bound $n$ is $2^{40}$ for I1 and I5, $2^{11}$ for I3 and I4 (the most cells in a version), and 1 for I2 and I6. With $T_c=0$ and the allowances below, $`T_c^*`$ is $2^{77.6}$ for I1 and I5 at $L=12$, $2^{71.2}$ for them at $L=0$, and $2^{68}$ otherwise. The heuristics and the terms of the bottom game must hold against up to that much classical work, beside $T$. A cell proof has at most $2^{24}$ tweaks, a merge proof at most $2^{26.5}$, and either at most $2^{10}$ classes. Seeds have 256 bits, and the signature uses the tighter set in Section 1 of its page, with 24 opened columns and round error $2^{-132}$.

For $t_X$ we allow $2^{31}$ at a cell proof and $2^{34}$ at a merge. The extractor reads the trees from the table, decodes the short rows of the pinned level, and at each earlier level interpolates every row on one agreement set, by additive transforms. At a merge it also evaluates a child's claims on [the registry's matrices](../../code/systems/cell-transfer-bounds/registry_sizes.out). Charging a whole unit for each product of 64-bit words, [we count](../../code/systems/cell-transfer-bounds/work.py) $2^{29.4}$ units for the prototype's cell proof, or $2^{28.9}$ in the standard mode. In either mode its merges take at most $2^{31.3}$, or $2^{32.8}$ in a registry of 255 circuits. None of these proofs has more than $2^{23}$ calls in its trees.

For honest work we allow $2^{28}$ per cell. To prove a cell once, merge it, validate it and prune its nullifiers takes [under 0.2 s on one core](cell-design.md#costs-and-trade-offs), in which time the core could make at most $2^{24.8}$ compressions. A count in gates comes out higher: Section 1 of [the quantum tower theorem](../quantum-proofs/tower-quantum-theorem.md) allows $2^{31}$ for like proofs.

| Bound | Classical | Quantum, any depth | $D=2^{40}$ | $D=2^{62}$ |
|-|-:|-:|-:|-:|
| **Any validator, $L=12$** | | | | |
| Supply integrity (I1) | 126.3 | 62.8 | 84.9 | 63.6 |
| Nullifier recorded twice | 126.3 | 62.8 | 85.6 | 63.7 |
| Spend authority (I3, I4) | 126.2 | 62.8 | 85.5 | 63.6 |
| Burn (I5) | 126.2 | 62.8 | 84.9 | 63.6 |
| **Checking cell proofs and facts directly, $L=0$** | | | | |
| Supply integrity | 127.9 | 64.7 | 89.2 | 67.4 |
| Spend authority | 127.6 | 64.4 | 88.9 | 66.9 |
| Burn | 127.6 | 64.4 | 88.8 | 66.9 |
| **Single terms, $L=12$** | | | | |
| $K$, from round errors | 128.2 | 62.8 | 85.7 | 63.7 |
| $K$, from proof digests | 126.6 | 83.4 | 89.9 | 83.4 |
| FOLD | 128.4 | 84.7 | 93.5 | 84.7 |
| COL | 128.4 | 84.8 | 106.2 | 95.2 |
| Forge | 128.4 | 65.4 | 90.9 | 68.9 |

Two terms explain the figures at the top. Classically the limit is a collision among proof digests, counted once per level, and $`13\,T^2p/2`$ reaches 1 at $2^{126.6}$. For a quantum attacker it is a search for a bad challenge, and $13\cdot6T^2\varepsilon$ reaches 1 at $2^{62.8}$. Round errors of $2^{-135}$ would raise the quantum figure for burn to 64.2. At the present errors, [the sharper bounds for one layer](../quantum-proofs/one-layer-fold-quantum.md) give 63.5 or 63.6 in place of 62.8.

A party that keeps every nullifier never records one twice. For one that checks every fact directly, the bound on that event is COL alone, in model M, with no heuristic about proofs.

Extraction and honest work have a price, because the attacker may spend $`T_c^*`$ as it likes. Even at $T=0$, the quantum bounds at $L=12$ are about $2^{-46}$ for supply integrity and burn, which extract every cell, and $2^{-56}$ for the other events. So the length of the chain matters. At 50,000 cells per second it passes $2^{40}$ cells in 255 days, and at $2^{48}$ cells the three quantum figures for burn fall to 62.6, 75.0 and 63.2. Honest work of $2^{32}$ per cell lowers no event's figure by more than 0.1. But scanning is honest work too, at about $2^{14.5}$ units for each wallet and cell. If $2^{30}$ wallets scan every cell, the three quantum figures at $L=12$ fall to 62.7, 77.0 and about 63.3.

The allowance leaves out mining, which the core does (Section 1), up to the quantum tower theorem's cap of $2^{83}$ calls. The core still meets (c1), (c2′) and (c3), and the inverter's $2^{84}$ units for it cover these calls, as in Corollary C of the signature's page. They go to the header hash and the puzzle, which no term compares, so they stay out of $R$. If the puzzle calls $B_2$, or another hash that COL compares, they count in $R$, and then only the quantum figure for COL at any depth [moves](../../code/systems/cell-transfer-bounds/readings.py), from 84.8 to 84.5. Charged as honest work instead, they would bring the events' figures at $D=2^{40}$ in the table down to 79.5 for $L=12$ and 84.6 for $L=0$, and lower their other figures by at most 0.2.

With ML-DSA-87, on the sketch above and with the same proof shapes, burn reads as supply integrity does. So does spend authority at $L=0$, while at $L=12$ it reads as the row for a nullifier recorded twice. This leaves out the term $`2^{30}(\mathrm{EUF}+2\,\mathrm{prf}')`$, which we do not evaluate. If it is at most $2^{-5}$, it costs under 0.1 bit.

### Toward 128 quantum bits

Which widths would carry the bound on burn past $2^{128}$ quantum queries at $L=12$? So far we have used this design's values for [profile P1](../../conventions.md#profiles-p1-and-p2), which aims at $2^{64}$ quantum queries. Profile P2 aims at $2^{128}$ of them at any depth, and [profile PD](../quantum-proofs/quantum-oracle-kit.md) at depth $2^{62}$. These two columns are estimates by analogy. They assume proofs and signatures with such round errors, with $2^{29}$ tweaks and $t_X=2^{37}$ for a merge, $`R=T_c^*+2^{83}`$, and $2^{87}$ in place of the inverter's $2^{85}$. [Our wide level](../short-proofs/wide-aggregation-level.md) would not serve, as its merge shape's round error stops near $2^{-145}$, or $2^{-156}$ at best.

| This design's set for | P1 | PD | P2 |
|-|-:|-:|-:|
| Round error | $2^{-132}$ | $2^{-199}$ | $2^{-264}$ |
| Field, in bits | 192 | 256 | 320 |
| Digests of proofs and $`H_{\mathrm{agg}}`$ | 256 | 360 | 400 |
| Other digests | 256 | 328 | 392 |
| Signature's round error | $2^{-132}$ | $2^{-195}$ | $2^{-262}$ |
| Signature's digests; keys | 256; 256 | 352; 256 | 392; 304 |
| Seed | 256 | 256 | 296 |
| Quantum bits, at 1; at 1/2 | 62.8; 62.3 | 129.1; 128.4 | 128.6; 128.1 |

The constants matter here: with P2's usual 384-bit digests the figure is 126.0.

A better prover alone cannot get there. The specification fixes 32-byte commitments, nullifiers, address keys and leaves, so COL stays at 84.8 quantum bits, or 95.2 at depth $2^{62}$, against 85.3 and 97 for generic collision search. Likewise, a 32-byte $ak$ holds the term OW at 109.4 and 156.1.

## 5. Limits

The theorems say that bad things are not accepted. They do not show that an honest owner can always spend or that a payee finds its notes, which the specification treats in its events I5′, I7 and the second clause of I6. Of its event I8, a false disclosure, they cover only proofs made from shadow cells, as spend authority at $L=0$.

Quantum work is counted in queries to random oracles, for attackers of class X. A bound for that class covers attackers with plain gates, but it takes the heuristics for class X. Theorem 5 of [the quantum tower theorem](../quantum-proofs/tower-quantum-theorem.md) prices the recording for other classes. With an associative memory and $2^{15}$ gates a call, [we estimate](../../code/systems/cell-transfer-bounds/readings.py) that it costs about two bits at $L=12$ and any depth. With quantum RAM or plain gates, the honest work of $2^{68}$ joins the quantum budget after one level, and these reductions give nothing at $L=12$. We prove nothing else about gate counts, or about the step from an oracle to the cipher inside BLAKE3. The registry is fixed, and not chosen by the attacker.

The theorems are about the specified tweaks and fold. They do not cover the shorter block proof in Appendix E of [the design](cell-design.md). [The page on BLAKE3's standard mode](cell-standard-blake3-mode.md) carries Theorem 0′ and parts (a) and (b) of Theorem E to the specification's default way of hashing, but not the sharper quantum figures of Section 4. In that mode the inverter of part (b) is allowed time $13T$, in place of the $4T$ estimated here. [The sealed-cell design](sealed-cell-design.md), which splits the cell's proof into one for value and one for spend authority, has its own form of these results in Appendices B.5 and B.11.
