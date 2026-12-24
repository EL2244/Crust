# Subset-closed stamps and a fee ladder: unmerging and raising fees without a new proof

A proof freezes its statement, but a payment that is waiting for a block has reasons to change. Its fee may turn out to be too low. Or its proof may have been merged with those of a thousand other payments, one of which has since been mined, so that the merged proof now covers too much.

[Tachyon](../../01-tachyon.md), Zcash's proposed next protocol, provides for both, using curves. Anyone can [take a merged proof apart](../../goals.md#r26), by polynomial division under Pedersen commitments, and a wallet can [raise its fee after signing](../../goals.md#r8), by proving again. Here we do both with hashes, and with no new proof. The idea is the same each time. The proof speaks of a digest, and we decide later how much to reveal of what lies behind it. For unmerging, the digest is the root of a hash tree, and dropping half of 1,024 transactions takes a tenth of a millisecond. For fees, it is the end of a hash chain, and a raise is a 33-byte message. In exchange, blocks show how their proofs were merged, and a fee can move only among a few fixed levels.

## Dropping a transaction

Each wallet proves a *statement*, the public data of its transaction. An *aggregator*, who can be anyone, combines these *wallet proofs* by [recursion](../../07-recursion.md), making a *merge proof* that shows that other proofs verify.

We give every proof a single digest as its public input. For a wallet proof it is the hash of the statement, and for a merge of two proofs it is the hash of their two digests. A proof for four transactions is therefore a proof about the root of a Merkle tree. The tree travels with the proof as its *opening*, and the two together are a *stamp*, which is Tachyon's word for a proof with the values it covers.

Now suppose that a miner holds such a stamp, and that the last two transactions have just appeared in someone else's block. The miner replaces their subtree by its digest, which we call a *cut*.

```
         root                      root
        /    \                    /    \
    node      node            node      cut
    /  \      /  \            /  \
  x1    x2  x3    x4        x1    x2
```

The root has not changed, so the proof is still good. A validator hashes the two remaining statements, the *active leaves*, up to the root, and verifies the same proof as before. All this hashing is outside the circuit. The miner can keep any non-empty subset of the transactions in this way, so we call the stamps *subset-closed*. It cannot slip in a fifth transaction, because a new leaf under the same root would give a hash collision.

The tree also gives aggregators a way to be paid. An aggregator can hash a *toll*, which names a rate and a note (a shielded coin) to receive the money, into the root of its merge. An opening that keeps any leaf below the toll has to pass through it, so the validator sees the toll and pays it out of the fees.

## Raising a fee

Suppose that fees come in levels, with levels 0 to 4 costing 100, 141, 200, 283 and 400, and higher levels above those. A wallet hopes to pay 100 and is willing to pay 400, so its *cap level* is 4. It hashes a secret seed, together with the cap level and some details of the payment, to a value $w_4$. Then it hashes four more times:

```math
w_4\to w_3\to w_2\to w_1\to w_0.
```

We call this chain a *fee ladder*. The wallet signs a transaction that contains its end, $w_0$, and proves that $w_0$ ends a chain whose cap the change note can afford.

At first the wallet reveals only $w_0$, and so offers 100. If the payment is stuck, it broadcasts the pair $(2,w_2)$. A validator hashes twice, arrives at the signed $w_0$ and charges 200. To collect the fee, the ledger records the change note with a public deduction of 200, which the proof that later spends the note must subtract from its value. The signature and the proof depend on $w_0$ but not on the level revealed, so both stay valid, even inside a merged stamp.

A miner would like to charge 283, but that takes a preimage of $w_2$. Not even the wallet can go to level 5, where the change might fall short: $w_4$ was hashed under a different tag from the other links, so a link above it would be a collision. And nothing about $w_2$ shows how many links lie above it, so a miner cannot tell whether holding out would earn more.

## What we prove

The proofs on this page are for classical attackers, and Section G says what carries over to quantum ones.

**Every transaction that is kept has a witness** (Theorem 1). This assumes a collision-resistant hash and, as is usual for recursion, that witnesses can be extracted from proofs. Let merges nest at most $D$ deep, and let $\kappa_a$ be the error in extracting from $a$ proofs. Then any $a$ accepted transactions have witnesses, except with probability $(D+1)\kappa_a$ plus the probability of finding a collision. These terms are taken at the running time of $D+1$ composed extractors, which adds up over the levels if the extractors run in a straight line (Section G).

**The fee is funded, and stays under the cap** (Theorem 2). Moving between levels within the cap changes no transaction identifier (txid), signature or stamp. The change note covers whatever fee is charged. And if a payment needs a signature from an honest signing device, its fee is at most the cap approved on that device. The last two claims assume what Theorem 1 does, that the public reference string described below is uniform, and that no merge changes a wallet's statement (Section B has an optional rule that would). The one on devices also assumes unforgeable signatures.

**An outsider can neither raise the fee nor learn the cap** (Theorem 3). An *outsider* is a party that cannot compute the seed, and it learns only that the cap is at least the highest level revealed. For fresh seeds, the theorem reduces both claims to the same claims about a bare hash chain, given a pseudorandom generator, a pseudorandom function and witness-indistinguishable wallet proofs. With an ideal $n$-bit hash, $q$ queries raise one of $\mu$ bare chains with probability at most about $2\mu q/2^n$, plus a birthday term in $\mu$ (Lemma 7).

Witness indistinguishability hides the seed only if there is another witness to confuse it with. So Theorem 3 needs a *simulation trapdoor*, after [Feige, Lapidot and Shamir](https://doi.org/10.1137/s0097539792230010): a wallet proof may instead show a preimage of a public reference string. Nobody generates such a preimage, and a uniform string almost certainly has none, but whoever found one could forge proofs (Section E).

## What it costs

We price a stamp of 1,024 transactions, with 256-bit digests, depth bound $D=6$ and nine fee levels that span a factor of 16. A *hash call* is one compression inside a circuit.

A block stores only the shape, cuts and tolls of an opening, since the validator recomputes each statement from its transaction. For that, each transaction spends 2 bytes to name its *anchor*, the state of the ledger against which it was proved.

| Step or object | Cost |
| --- | --- |
| Dropping half of the transactions | [0.1 ms](../../code/recursion/subset-closed-stamps/prover.out), with no proving |
| Shape and anchors, with nothing dropped | 2.5 bytes per transaction |
| The same, with a toll at every merge | 5.3 bytes with 16-way merges; 44 with two-way merges, which would need $D=10$ |
| Shape and cuts of a balanced tree, with half dropped | 12.2 kB on average for a random half, 16.9 kB at worst |
| Raising the fee | a 33-byte message |
| Fee fields in a transaction | 35 bytes, or 67 if the payment would otherwise have no change (Section H) |
| Added to a wallet proof with two inputs and two outputs | 14 or 15 hash calls, and 2 more per spent note (Section H) |

The proofs are much more expensive. [A prototype](../../code/recursion/subset-closed-stamps/prover) built on [our BLAKE3 proof system](../short-proofs/blake3-leaf-proof.md) implements merging, tolling, trimming and cutting of stamps. It runs over wallet proofs of a sample circuit, and checks that every shape has a round error of at most $2^{-132}$, four bits better than profile P1 asks. A two-way merge needs roughly 3,000 hash calls and 0.5 s, while a 16-way merge needs 22,700 calls and roughly 1.7 s. For 1,024 transactions the proof is 177 kB. It comes down to 67 kB after two shrinking steps and to 52 kB after three, and verification runs in 23 to 31 ms. [Tachyon's proof of a merged block](../../code/shared/tachyon-sizes) is 17.7 kB and includes no opening. The circuits measured for [the registry design](../systems/registry-specification.md), [line signatures](../signing/aes-line-signatures.md), [one-call device signatures](../signing/one-call-device-signatures.md) and [small device proofs](../signing/seed-device-proofs.md) include a fee chain like ours.

## What it gives up

**Blocks show more.** The shape of an opening is the history of its merges, and cutting a stamp leaves its proof unchanged, for anyone to recognize. Tachyon's unmerge is a recursive step, and its result can be rerandomized so that it cannot be linked to its source. If a stamp of ours has no tolls, one more recursive step hides its history, provided that the step is witness-indistinguishable (Proposition 2), as [unlinkable re-proofs](../zero-knowledge/unlinkable-reproofs.md) are. Each transaction also shows its own anchor, and its split into spends and outputs. Proposition 3 gives a variant that does not label the split.

**Fees are coarse, and others can move them.** Tachyon's fee takes any value up to the signed maximum. Ours is a *base*, chosen by the wallet, times one of nine multipliers, and the public base and level divide users into groups. Anyone can lower a pending fee, by hashing down the chain. Anyone who can compute the start of the chain can raise the fee to the cap. That includes a hired prover, a co-signer and, if the seed comes from a viewing key, a viewer. A second chain, known only to the wallet, shuts them out, for 32 more bytes in the transaction and in each raise (Corollary 3). A retry that repeats the seed, cap, notes and base inherits the levels already revealed (Proposition 4).

**The protocol around them has to adapt.** The wallet proof checks the signature, so signing has to come before proving. A stamp's root cannot double as the block's tree of new notes, because it covers dropped transactions and omits the fee deductions, so validators or a separate prover must build that tree (Section F). And a note's *nullifier*, the value that a spend publishes to prevent a second spend, must depend on the ledger's whole record of the note. One commitment can be recorded several times, as when a toll is paid in two blocks, and otherwise only one of those notes could be spent (Section E).

## Related work

The stamps are closest to the mutable batch arguments of [Goyal](https://eprint.iacr.org/2024/737), in which a proof for a batch can be turned into a proof for a subset. Ours is that subset mutation without its privacy, and our openings are the many-leaf form of Goyal's proof-independent openings. In Snarktor, [Garoffolo, Kaidalov and Oliynykov](https://eprint.iacr.org/2024/099) disable the subtrees of an aggregate that are already on chain, and pay fees node by node. In zkTree, [Deng and Du](https://eprint.iacr.org/2023/208) open one recursive proof to individual statements by Merkle paths. Pruning under an unchanged signature is the subject of the content extraction signatures of [Steinfeld, Bull and Zheng](https://eprint.iacr.org/2002/016) and of the redactable signatures of [Johnson, Molnar, Song and Wagner](https://doi.org/10.1007/3-540-45760-7_17), which prune a Merkle tree as our cuts do. [Chang, Lim and Xu](https://eprint.iacr.org/2009/025) give a redactable signature that also hides how much was removed.

The ladder is a hash chain in the style of [Rivest and Shamir](https://doi.org/10.1007/3-540-62494-5_6)'s PayWord micropayments. [Chalkias et al.](https://eprint.iacr.org/2021/297) build range proofs from such chains of hidden length, in HashWires. Wrapping a hidden note in a public amount follows the nested commitments with which [Ben-Sasson et al.](https://eprint.iacr.org/2014/349) mint coins in Zerocash, and [Aztec](https://docs.aztec.network/developers/docs/aztec-nr/framework-description/advanced/partial_notes)'s partial notes likewise complete a note in public.

## A. Notation and assumptions

**Hash.** $H$ maps byte strings to $n$ bits, where $n=256$ in [profile P1](../../conventions.md) and $n=384$ in the larger profile P2. We write $`H_{tag}(y)=H(tag\Vert y)`$. Encodings are injective, so inputs with different tags or different fields are different strings. Each of our reductions builds an explicit collision finder, from the adversary and the compiler described below, and $\mathrm{Adv}^{cr}$ is that finder's success probability.

When we count hash calls, the tag goes in the initial value. One call absorbs 64 bytes in P1 (BLAKE2s or BLAKE3) and 128 bytes in P2 (BLAKE2b with 384-bit output).

**Arguments.** Every proof has a *proof level* $`\ell\in\{0,\ldots,D\}`$, which in Sections A to D we simply call its level. Wallet proofs have level 0, and a merge proof has a higher level than the proofs it verifies. For each $\ell$, consensus fixes a complete non-interactive argument with verifier $`V_{\ell}`$, for a relation $R^{\ell}$ that Section B defines. Its public input is one digest $\rho$. A triple $(\ell,\rho,\pi)$ is *accepted* if $\ell\le D$ and $`V_{\ell}(\rho,\pi)=1`$.

**Extraction.** We assume that whoever outputs an accepted proof knows a witness for it, even after talking to honest signing devices. The devices have to be in the picture because a wallet's witness contains their signatures. So let a challenger $C$ sample the reference string of the simulation trapdoor and run the devices, both as in Section E. It never returns a proof for any $`V_{\ell}`$.

Let an algorithm $B$ run in time $t$, interact with $C$, and output a string $z$ and a list $L$ of at most $m$ triples. The assumption is that a fixed compiler maps the code of every such $B$ to the code of an algorithm $`B^{*}`$ that runs in time $\tau_m(t)$, counting the compiler's own time. This $`B^{*}`$ interacts with the same $C$ and outputs $(z,L)$ with one candidate witness per triple, and for every predicate $W$ of the view of $C$ and of $(z,L)$,

```math
\Pr_{B^{*}}[\,W\text{ and every accepted triple has a valid witness}\,]\ge\Pr_B[W]-\kappa_m(t).
```

Think of $W$ as what the adversary is trying to achieve, such as getting a bad block accepted. Then $`B^{*}`$ achieves it almost as often as $B$ does, with the witnesses in hand.

The challenger must keep its proofs to itself. If it proved statements with secret witnesses, $B$ could forward such a proof, and $`B^{*}`$ would have to output the secret. Our theorems lose nothing by this restriction, because in Theorem 2 the adversary runs all wallets and aggregators itself, and Theorem 3 extracts nothing. The choice of signature scheme matters too. [Fiore and Nitulescu](https://eprint.iacr.org/2016/112) construct signing oracles beside which extraction is impossible (their Theorem 3), and we assume it only for the concrete devices in use.

Nor can we expect a useful $\kappa_m$ over arbitrary code. Since $H$ has no key, code may hold collisions, and it may be obfuscated, as in the limits on extraction found by [Boyle and Pass](https://eprint.iacr.org/2013/703) and by [Bitansky, Canetti, Paneth and Rosen](https://eprint.iacr.org/2014/402). We use the inequality only for the algorithms $B_0,\ldots,B_D$ that Theorem 1 builds from the given adversary, and $\kappa_m$ is to be read as a bound for those.

Why assume extraction rather than prove it? The usual hash-based arguments do have extractors in the random-oracle model, by the work of [Ben-Sasson, Chiesa and Spooner](https://eprint.iacr.org/2016/116) and the round-by-round analysis of [Block et al.](https://eprint.iacr.org/2023/1071), and [Chiesa, Guan, Samocha and Yogev](https://eprint.iacr.org/2023/1646) show how well straight-line extractors compose under recursion. But once $D\ge 1$, circuits contain the code of verifiers, those of level 0 included, so the hash is no longer an oracle at any level. [Barbara, Chiesa and Guan](https://eprint.iacr.org/2024/728) show that the model has no succinct arguments for general computations that query the oracle, and [Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118) give circuits on which a Fiat–Shamir argument fails with a concrete hash. Section G discusses how large $\kappa_m$ might be.

## B. Stamps

### Statements and openings

The *wallet relation* $R(x;\omega)$ says that $\omega$ is a witness for the statement $x$. Nothing about stamps depends on what $R$ is, and Section E gives the one that the ladder uses.

One optional feature lets an aggregator change a statement. A signature $\sigma$ might travel in the clear beside the wallet proof, and an aggregator might later absorb it, by checking it inside a merge proof. To allow this, we give each statement a type as part of its encoding. Wallets prove statements of type 0, and a relation $\mathrm{Up}(x,y;\sigma)$ upgrades a type-0 statement $x$ to a type-1 statement $y$. The relation $R^{+}$ covers both types. It equals $R$ on type 0, and on type 1, $R^{+}(y;x,\omega,\sigma)$ holds if $R(x;\omega)$ and $\mathrm{Up}(x,y;\sigma)$.

An *opening* is a tree $P$ built from $\mathrm{Leaf}(x)$, $\mathrm{Node}(A,B)$, $\mathrm{Toll}(t,A)$ and $\mathrm{Cut}(h)$. Here $h$ is a digest, and a toll $t=(cm,r,\lambda)$ consists of a note commitment, a rate $`0\le r<2^{63}`$ and a level. Roots are defined by

```math
\begin{aligned}\mathrm{rt}(\mathrm{Leaf}(x))&=H_{leaf}(x), & \mathrm{rt}(\mathrm{Node}(A,B))&=H_{node}(\mathrm{rt}A,\mathrm{rt}B),\\ \mathrm{rt}(\mathrm{Cut}(h))&=h, & \mathrm{rt}(\mathrm{Toll}(t,A))&=H_{toll}(t,\mathrm{rt}A).\end{aligned}
```

The *active leaves* of $P$ are its occurrences of $\mathrm{Leaf}$. The *toll list* of an active leaf is the list of the tolls above it, from the root down.

### What a merge proof proves

Cuts cost bytes, so we also let a merge proof *trim* a tree. A trim deletes a subtree outright and moves its sibling up in place of their parent, which changes the root.

A *marked tree* $Q$ describes the trees before and after a trim at once. It is an opening with two more constructors, $`\mathrm{Keep}_0(Q_0,Q_1)`$ and $`\mathrm{Keep}_1(Q_0,Q_1)`$, for nodes that will keep only one child. The tree before, $\mathrm{up}(Q)$, reads every $`\mathrm{Keep}_b`$ as a node. The tree after, $\mathrm{dn}(Q)$, replaces $`\mathrm{Keep}_b(Q_0,Q_1)`$ by $\mathrm{dn}(Q_b)$. Both maps fix leaves and cuts, and commute with nodes and tolls. For example, if $`Q=\mathrm{Node}(\mathrm{Keep}_0(P_1,P_2),P_3)`$ for three openings $P_i$, then $\mathrm{up}(Q)=\mathrm{Node}(\mathrm{Node}(P_1,P_2),P_3)$ and $\mathrm{dn}(Q)=\mathrm{Node}(P_1,P_3)$.

We can now define the relations. At level 0, $R^0(\rho;x,\omega)$ holds if $x$ has type 0, $R(x;\omega)$ and $`\rho=H_{leaf}(x)`$. For $1\le\ell\le D$, a witness of $R^{\ell}(\rho;\cdot)$ is a derivation of $\rho$, of bounded size, from roots that are already proved. It consists of accepted triples $(\ell_i,\rho_i,\pi_i)$ with $`\ell_i<\ell`$, called *inputs*, and digests $g_1,\ldots,g_s$ with $g_s=\rho$, called *lines*. Each line $g_e$ is justified by one of five rules, in which $`a,b<e`$.

- **Use.** $g_e=\rho_i$ for an input $i$.
- **Join.** $`g_e=H_{node}(g_a,g_b)`$.
- **Toll.** $`g_e=H_{toll}(t,g_a)`$, where the level in $t$ equals $\ell$.
- **Trim.** $g_a=\mathrm{rt}(\mathrm{up}(Q))$ and $g_e=\mathrm{rt}(\mathrm{dn}(Q))$ for a marked tree $Q$.
- **Upgrade.** $`g_a=H_{leaf}(x)`$, $`g_e=H_{leaf}(y)`$ and $\mathrm{Up}(x,y;\sigma)$, with $x$ of type 0 and $y$ of type 1.

### Algorithms

A *stamp* is a triple $S=(\ell,\pi,P)$ of a level, a proof and an opening.

- $\mathrm{Verify}(S)$ computes $\mathrm{rt}P$. It hashes each active statement itself, and never takes a digest in place of one. It accepts if $(\ell,\mathrm{rt}P,\pi)$ is accepted and the levels in the toll list of every active leaf are strictly decreasing and lie in $`\{1,\ldots,\ell\}`$. The second condition keeps any leaf from paying more than $D$ tolls.
- $\mathrm{Prove}(x,\omega)$ makes a wallet proof $\pi$ and outputs $(0,\pi,\mathrm{Leaf}(x))$.
- $\mathrm{Merge}(S_1,\ldots,S_m;\ell,t)$, for $`\max_i\ell_i<\ell\le D`$, proves $R^{\ell}$ with $m$ Use lines, $m-1$ Join lines and at most one final Toll line. The new opening is the same arrangement of $P_1,\ldots,P_m$. The circuit reads only the $m$ roots of these openings, however many transactions lie beneath them.
- $\mathrm{Project}(S,I)$ drops transactions. For a non-empty set $I$ of active leaf positions, it replaces every maximal subtree with no position in $I$ by a cut holding its root, and keeps $(\ell,\pi)$. It needs the shape, tolls and cuts of $P$ and the digests of its leaves, but not the dropped statements.
- $\mathrm{Compact}(S;\ell')$, for $`\ell<\ell'\le D`$, trims the cuts out of a projected stamp. It marks every node that has a cut child as keeping its other child. To spare the circuit the parts that do not change, it then writes every maximal cut-free subtree as a cut, and proves one Use line and one Trim line for the resulting $Q$. The new opening is $\mathrm{dn}(Q)$ with those subtrees restored, and it has no cuts.

**Definition (subset-closed aggregate argument).** Such algorithms are *complete* if Merge, Project and Compact map accepted stamps to accepted stamps with the stated active statements, where Project uses no witness, no proving and time independent of $R$. They are *sound* if every active statement of an accepted stamp has an extractable $R^{+}$ witness, in the sense of Theorem 1. If both hold, they form a *subset-closed aggregate argument*.

### Stamps in a block

A block holds stamps and *bodies*, which are transactions without their proofs. It must satisfy three rules.

- (S0) The block header commits to the full bodies, the proofs and the openings.
- (S1) Every stamp passes Verify.
- (S2) The active leaves of all stamps are in bijection with the bodies of the block, and each leaf is the statement that the validator computes from its body.

In Tachyon a stamp can be attached to another transaction, and a transaction's own proof is [stripped once an aggregate covers it](../../goals.md#r27). Here a body never contains a stamp, so neither step is needed.

Two checks belong to the surrounding protocol. Its nullifier and txid rules must reject repeated or conflicting bodies. And if Upgrade is enabled, it must check $\sigma$ outside the circuit for any type-0 leaf that left its signature in the clear. Theorem 2(b) and (c), Corollary 2 and Proposition 4 take Upgrade as disabled.

## C. Completeness and soundness of stamps

### Cuts alone can fill a block

**Lemma 1 (completeness and covers).** Within the witness size bound, Merge, Project and Compact map accepted stamps to accepted stamps. The new active statements are, respectively, the concatenation of the old lists, the chosen subset and the same list. Moreover, take accepted stamps and a set of bodies whose statements are distinct and are each active in at least one of the stamps. Then projection alone gives stamps that satisfy (S1) and (S2) for exactly those bodies.

*Proof.* Replacing a subtree by a cut with the same root changes no root above it, and no toll list of a remaining leaf. So Project preserves acceptance, at the cost of one hash per node and toll.

For Merge, the lines form a witness of $R^{\ell}$ for the root of the new opening, so the proof verifies. The old tolls have levels at most $`\ell_i<\ell`$ and the new toll has level $\ell$, so the lists stay strictly decreasing.

For Compact, writing a subtree as a cut and restoring it again change no root, so $\mathrm{rt}(\mathrm{up}(Q))=\mathrm{rt}P$ and the Trim line is valid. In a projected opening the cuts are maximal, so each is the child of a node whose other child is not a cut. Hence $\mathrm{dn}$ removes exactly the cuts of $P$ and their parent nodes, and keeps the leaves and tolls.

For the last claim, assign each body to the first position where its statement is active. Project each stamp to its assigned positions, and discard the stamps that have none. ∎

The last claim does several jobs at once. A miner can remove a transaction that is already mined or in conflict, use two stamps that overlap by cutting one copy of each shared transaction, and use what is left of a stamp in a later block. Lemma 6(b) shows that a toll which appears again in this way does not invalidate the block. Each stamp that is used does put its whole proof on chain, and avoiding that costs a merge and a level.

### Following one leaf down

For soundness, the natural plan is to extract the whole derivation, rebuild the full tree and compare the opening with it. But a derivation can join a line with itself, again and again, so the full tree can be exponentially large. Instead we follow a single leaf down through the merges to the wallet proof that it came from. [Devadas, Goyal, Kalai and Vaikuntanathan](https://eprint.iacr.org/2022/1236) and [Brakerski, Farber Brodsky, Paneth and Solomon](https://eprint.iacr.org/2026/678) also extract along one path.

What we carry down is the leaf's Merkle path. A *path* is an opening with one active leaf, in which every node has one child that is a cut and one that is not, and no toll has a cut as its child. The *top input* of a tree that is not a cut is the string that is hashed to give its root. Every step below is the same comparison: if two such trees have the same root, then either their top inputs are a collision, or the trees have the same top constructor, with the same fields and the same child roots.

A Join or a Toll line takes one element off the top of the path. A Trim is the delicate case, since the path must grow back the nodes that the trim removed.

**Lemma 2 (undoing a trim).** Let $Q$ be a marked tree and $P$ a path with $\mathrm{rt}P=\mathrm{rt}(\mathrm{dn}(Q))$. From them one can compute a collision, or a path $P'$ with $\mathrm{rt}P'=\mathrm{rt}(\mathrm{up}(Q))$, the same leaf and the same toll list, whose depth exceeds that of $P$ by at most the depth of $Q$.

*Proof.* We use induction on $Q$. If $Q$ is a cut, then $\mathrm{up}(Q)=\mathrm{dn}(Q)$ and we take $P'=P$. If $`Q=\mathrm{Keep}_b(Q_0,Q_1)`$, then $\mathrm{dn}(Q)=\mathrm{dn}(Q_b)$, and the induction hypothesis gives a path for $Q_b$. Let $P'$ be the node with that path on side $b$ and $`\mathrm{Cut}(\mathrm{rt}(\mathrm{up}(Q_{1-b})))`$ on the other side.

Otherwise neither $\mathrm{dn}(Q)$ nor $P$ is a cut, and we compare their top inputs. If they differ, we have a collision. If they agree, there are three cases.

- If $Q$ is a leaf, take $P'=P$.
- If $Q=\mathrm{Toll}(t,Q_0)$, then $P=\mathrm{Toll}(t,P_0)$ with $\mathrm{rt}P_0=\mathrm{rt}(\mathrm{dn}(Q_0))$. Induction gives $`P'_0`$, and we take $`P'=\mathrm{Toll}(t,P'_0)`$.
- If $Q=\mathrm{Node}(Q_0,Q_1)$, then $P$ is a node whose non-cut child $P_b$, on side $b$, is a path with root $\mathrm{rt}(\mathrm{dn}(Q_b))$. Induction gives $`P'_b`$, and we build $P'$ from it as in the Keep case.

In each case the root is $\mathrm{rt}(\mathrm{up}(Q))$ by definition, and only the Keep case adds one to the depth. ∎

With this we can carry a path through the whole witness of one merge proof, from its last line to one of its inputs.

**Lemma 3 (tracing one step).** Let $\ell\ge 1$, let a witness of $R^{\ell}(\rho;\cdot)$ be given, and let $P$ be a path with root $\rho$, leaf $y$ and toll list $\Lambda$. From them one can compute a collision, or an input $i$ and a path $P'$ with root $\rho_i$, leaf $x$ and toll list $\Lambda'$, such that:

- (a) $\Lambda'$ is a suffix of $\Lambda$, and the removed tolls have level $\ell$.
- (b) Either $x=y$, or else $x$ has type 0, $y$ has type 1, $\Lambda'$ is empty and a $\sigma$ with $\mathrm{Up}(x,y;\sigma)$ is found.

*Proof.* We keep a line index $e$ and a path $P$ with $\mathrm{rt}P=g_e$, starting at $e=s$, and act by the rule of line $e$. For Use, we stop. For Trim, we apply Lemma 2 and move to line $a$. For the other rules, $g_e$ is the hash of an explicit string, which we compare with the top input of $P$. If they differ, we have a collision. Otherwise:

- For Join, $P$ is a node with child roots $g_a$ and $g_b$. We move to its non-cut child and the matching line.
- For Toll, $P=\mathrm{Toll}(t,P_0)$, where $t$ has level $\ell$ and $\mathrm{rt}P_0=g_a$. We move to $P_0$ and line $a$.
- For Upgrade, $P=\mathrm{Leaf}(y)$ for the type-1 statement of the rule. We record $\sigma$ and move to $\mathrm{Leaf}(x)$ and line $a$.

The index decreases, and line 1 can only be a Use, so the loop stops after visiting each line at most once. Only Toll changes the toll list, by removing its first entry. After an Upgrade the list is empty and the leaf has type 0, so a second Upgrade would end in a collision. ∎

Now we alternate between extracting a witness and tracing through it. Each round lowers the level, so after at most $D+1$ extractions we hold the witness of a wallet proof. The adversary chooses which leaves we must do this for, and we call them its *targets*.

**Theorem 1 (soundness).** Assume extraction as in Section A. Let $A$ run in time $t$ against $C$ and output a string $z$, stamps, and at most $a$ active leaves as targets. There is an algorithm $`A^{*}`$ with the same interface, which also outputs one candidate witness per target, and there is a collision finder that runs $`A^{*}`$ and $C$, such that for every predicate $W$ of the view of $C$ and the output,

```math
\Pr_{A^{*}}[\,W\text{ and every target in an accepted stamp has a valid }R^{+}\text{ witness}\,]\ge\Pr_A[W]-\sum_{i=0}^D\kappa_a(t_i)-\mathrm{Adv}^{cr}.
```

Here $t_0=t+\delta$ and $`t_{i+1}=\tau_a(t_i)+\delta`$, where $\delta$ is the time of $a$ projections or $a$ runs of Lemma 3. The time of $`A^{*}`$ is $`t_{D+1}`$, and at most $D+1$ proofs are extracted per target.

*Proof.* We build algorithms $`B_0,\ldots,B_{D+1}`$. The string that each outputs holds the output of $A$ and, for each target in an accepted stamp, a *record* of how far the trace has come. A record for the target $y$ is *$`i`$-good* if it is one of the following:

1. a valid $R^{+}$ witness for $y$;
2. a collision;
3. an accepted triple $(\ell,\rho,\pi)$ in the algorithm's list, with $\ell\le D-i$, together with a path with root $\rho$ and leaf $x$. Here either $x=y$, or else $x$ has type 0, $y$ has type 1 and the record holds a $\sigma$ with $\mathrm{Up}(x,y;\sigma)$.

Let $W_i$ say that $W$ holds and all records are $i$-good. This is a predicate of the view of $C$, the string and the list, so the assumption applies to it.

The algorithm $B_0$ runs $A$. For each target in an accepted stamp $(\ell,\pi,P)$, it projects $P$ to that leaf, which gives a path with the same root, and lists $(\ell,\mathrm{rt}P,\pi)$. So $`\Pr_{B_0}[W_0]=\Pr_A[W]`$.

The algorithm $`B_{i+1}`$ runs $`B_i^{*}`$, copies the records of the first two kinds, and updates those of the third kind. Suppose that $W_i$ holds and that all accepted triples have valid witnesses.

- If the record's triple has level 0, with witness $(x',\omega)$, compare the string hashed in $`H_{leaf}(x')`$ with the top input of the path. If they differ, the new record is this collision. Otherwise $x=x'$ has type 0, and an $R^{+}$ witness for $y$ is $\omega$, or $(x,\omega,\sigma)$ if $x\ne y$.
- If it has level $\ell\ge 1$, Lemma 3 gives a collision, or a new path and an input triple, which is accepted and has level below $\ell$. We list that triple. If $x=y$, Lemma 3(b) is the condition that the new record needs. If $x\ne y$, then $x$ has type 0, so by Lemma 3(b) it is unchanged, and we keep $\sigma$.

So $`W_{i+1}`$ holds, and the assumption gives $`\Pr_{B_{i+1}}[W_{i+1}]\ge\Pr_{B_i}[W_i]-\kappa_a(t_i)`$. No level is negative, so a $(D+1)$-good record is a witness or a collision. Put $`A^{*}=B_{D+1}`$, and let the finder output any recorded collision. ∎

The assumption alone gives only the derivation of a root. The theorem adds that an opening, which the validator checks outside every circuit, can show only leaves that lead back to wallet proofs. It handles many targets at once because nobody can tell in public which leaf lacks a witness. When the offending leaf can be identified without extraction, as in Corollary 2, one target is enough.

Some protocols need honest proofs that keep secrets from the adversary, such as nullifier keys. Their challenger has to return proofs, which Section A forbids. The same argument then works under a non-malleability assumption, close to the true-simulation extractability of [Dodis, Haralambiev, López-Alt and Wichs](https://eprint.iacr.org/2010/154). The other results on this page do not need it.

**Proposition 1 (honest proofs that keep secrets).** Let $C$ also return type-0 statements $x'$ with level-0 proofs, made from witnesses that it keeps. Assume the extraction property of Section A, with level-0 triples exempted when their digest is $`H_{leaf}(x')`$ for a returned $x'$. Then Theorem 1 holds with the $R$-witness $\omega$ either output by $`A^{*}`$ or held by $C$.

*Proof.* Allow a record to name a returned $x'$ in place of $\omega$. At an exempt triple, $`B_{i+1}`$ has seen $x'$ in the answers of $C$, and it compares the same two strings. ∎

### Tolls stay with their transactions

Could a later aggregator trim away an earlier one's toll and keep the transactions beneath it? Tracing shows that it cannot.

**Corollary 1 (tolls persist).** Apply Lemma 3 repeatedly to given witnesses, starting from the path of an active leaf of a block. If this trace passes a triple whose root is $`H_{toll}(t,g)`$ for known $(t,g)$, then $t$ is in the toll list of that leaf in the block, or a collision is found.

*Proof.* The path at that stage has this root, so either its top input is $(t,g)$ under the toll tag, or we have a collision. In the first case $t$ is in its toll list, which is a suffix of the original list by repeated use of Lemma 3(a). ∎

So whoever builds on a tolled proof carries its toll. A miner can still avoid the toll by starting from stamps without it, and the corollary says nothing about how much work that takes. Anyone can also split a toll, since two Trims and a Join turn $\mathrm{Toll}(t,\mathrm{Node}(A,B))$ into $\mathrm{Node}(\mathrm{Toll}(t,A),\mathrm{Toll}(t,B))$. Rule (F2) of Section E adds such copies together.

## D. Bytes and circuit costs of openings

### How many cuts?

Each cut puts a digest on chain. When few transactions are dropped, each costs at most one cut. When few are kept, each costs at most a Merkle path, and the paths share their upper parts. The count is that of the complete-subtree cover, which [Naor, Naor and Lotspiech](https://eprint.iacr.org/2001/059) use for broadcast encryption.

**Lemma 4 (number of cuts).** Let a cut-free opening have $N$ leaves and at most $h$ nodes above any leaf. Project it to $a\ge 1$ leaves, and let $m=\lceil\log_2a\rceil$. The number $c$ of cuts satisfies $c\le N-a$ and

```math
c\le 2^m-a+a(h-m)\le a\log_2(2^h/a).
```

If $h\ge 1$, then also $c\le 2^{h-1}$.

*Proof.* Distinct cuts replace disjoint subtrees, each with a dropped leaf, so $c\le N-a$.

For the other bounds we count nodes in two ways, ignoring tolls, which have one child. The projected tree is binary and ends in $a+c$ leaves and cuts, so it has $a+c-1$ nodes. Since cuts are maximal, each of these nodes lies above an active leaf. The nodes with exactly $d$ nodes above them have disjoint subtrees, so there are at most $\min(2^d,a)$ of them, for $`0\le d<h`$. From $a\le 2^h$ we have $m\le h$, and summing over $d$ gives $a+c-1\le(2^m-1)+a(h-m)$.

Next put $u=2^m/a\in[1,2)$. Then $2^m-a+a(h-m)-a\log_2(2^h/a)=a(u-1-\log_2u)\le 0$, because $\log_2u$ is concave and equals $u-1$ at 1 and at 2.

Last, if $`m<h`$, then $2^m-a+a(h-m)\le 2^m(h-m)\le 2^{h-1}$, since $v2^{-v}\le 1/2$ for integers $v\ge 1$. If $m=h$, then $a>2^{h-1}$ and the bound is $`2^h-a<2^{h-1}`$. ∎

Much depends on whether the dropped transactions are neighbors in the tree. The table counts cuts in a perfect tree of 1,024 leaves. The first row is [the exact mean](../../code/recursion/subset-closed-stamps/cut_counts.py) for a random subset. The next two are means from [a simulation](../../code/recursion/subset-closed-stamps/tree_ladder.py) in which the oldest transactions are dropped, and the tree is in order of arrival up to Gaussian noise of the given standard deviation.

| Transactions dropped | 10 | 100 | 512 | 924 | 1,014 | Opening with 512 dropped |
| --- | --- | --- | --- | --- | --- | --- |
| A random subset | 10 | 95 | 368 | 268 | 59 | 12.2 kB |
| The oldest, with noise of 16 positions | 8 | 18 | 20 | 19 | 17 | 0.9 kB |
| The oldest, with noise of 128 positions | 10 | 74 | 127 | 107 | 35 | 4.4 kB |
| The worst case (Lemma 4) | 10 | 100 | 512 | 328 | 66 | 16.9 kB |

A malicious aggregator may build an unbalanced tree, and then only $c\le N-a$ is useful.

The last column is for P1, without tolls, and comes from a simple encoding. There are four constructors, so the shape takes 2 bits for each of the $2(a+c)-1$ leaves, cuts and nodes, and for each toll. That is about half a byte per leaf or cut. A cut adds $n/8$ bytes, and a toll adds $n/8+9$. Leaves need no references to their bodies if the block lists the bodies in tree order, and otherwise need $\lceil\log_2a\rceil$ bits each.

Each body also names its own anchor, by a 2-byte offset, so a stamp without cuts or tolls costs 2.5 bytes per transaction beside its proof. In P1, a toll at every $m$-way merge adds about $41.25/(m-1)$ bytes per transaction, for a total of 5.25 at $m=16$ and 43.75 at $m=2$.

### Hashing in the circuit

A node costs one hash call in both profiles, and a toll costs two in P1 and one in P2. A merge of $m$ stamps verifies $m$ proofs and hashes only $m-1$ nodes, so verification dominates. A balanced tree of $m$-way merges needs about $m/(m-1)$ verifications per transaction.

Compact verifies one proof and hashes the changed part of the tree twice, before and after the trim. If $N'$ nodes lie above the $c$ cuts, then $\mathrm{up}(Q)$ has $N'$ nodes and $\mathrm{dn}(Q)$ has $c$ fewer. So the circuit hashes $2N'-c$ nodes, and it hashes each toll above a cut twice. As in Lemma 4, $`N'\le\sum_{d<h}\min(2^d,c)`$. At $h=10$, removing 10, 100 or 512 cuts therefore takes at most 140, 754 or 1,534 node hashes. The prototype trims one node at a time along a padded path, at 29 calls each, and removes 32 cuts in a step of 2,536 calls and 0.5 s.

Levels are a budget too. Merge and Compact each use one, while Project uses none. At $D=6$, two-way merges stop at 64 leaves, and adding transactions one at a time stops after six steps. To reach 1,024 leaves, some merge must be at least four-way. One schedule merges 16, 8 and 8 stamps at a time, spends two levels on shrinking the proof, and leaves one for a further merge, a compaction or the step described next. At [the prototype's times](../../code/recursion/subset-closed-stamps/prover.out), its 73 merges take roughly 130 s of one core, and shrinking to 67 kB adds 0.9 s. The 52 kB proof spends the spare level on a third shrinking step, and the three take 3.7 s.

The last shrinking step gives a final proof, which can be cut but which no step of the prototype takes as an input. So the spare level has to be used before that step, and merging or compacting what is left of a mined stamp needs a proof of the same root from before the second shrinking step.

### Hiding the history

The shape, order and cuts of an opening show how it was merged. A cut of a single leaf shows more: it equals $`H_{leaf}(x)`$, which anyone will recognize if $x$ is later published or can be guessed. One more recursive step can erase all this, by taking the tree apart and rebuilding it in a canonical form.

**Proposition 2 (normalization).** Let $S$ be an accepted, projected stamp of level below $\ell\le D$, whose opening has $a$ active leaves, $c$ cuts and no toll. Let $`\rho^{*}`$ be the root of the balanced tree over its active statements, sorted by digest. Within the witness size bound, one step of $R^{\ell}$ derives $`\rho^{*}`$ from $S$ with $2a+c-2$ node hashes, which is at most $N+a-2$ in the setting of Lemma 4. If the level-$`\ell`$ argument is witness-indistinguishable with error $\varepsilon$, then two such stamps with the same active statements give normalized stamps that are $\varepsilon$-indistinguishable, even to the party that chose both.

*Proof.* Trim can split a node. If a line equals $`H_{node}(g,g')`$, then the marked trees $`\mathrm{Keep}_b(\mathrm{Cut}(g),\mathrm{Cut}(g'))`$ for $b=0,1$ give the lines $g$ and $g'$, and the two Trims share one hash. Doing this at all $a+c-1$ nodes, from the root down, makes every active leaf's digest a line. Then $a-1$ Joins give $`\rho^{*}`$. The new root and opening depend only on the active statements, so the two histories are two witnesses of the same $`R^{\ell}(\rho^{*};\cdot)`$. ∎

The circuit must be padded to the largest $c$ allowed. For $N=1{,}024$ and $`512\le a<N`$, that makes 1,534 to 2,045 node hashes. A step of the prototype that only verifies one proof takes 2,990 calls if that proof comes straight from a wide merge, and 1,608 if it comes from a two-way merge or has been shrunk once. A circuit for one of these formats shows which it was, so either all stamps reach the step in one format, or the circuit pays for both verifiers. We [estimate](../../code/recursion/subset-closed-stamps/cut_counts.py) the whole step at 3,200 to 3,700 calls for the small format, 4,600 to 5,100 for the wide one and 6,200 to 6,700 for both, against about 3,000 for a two-way merge.

The step has to hide its witness, including the claim about the child's circuit that a recursive verifier passes on. [Unlinkable re-proofs](../zero-knowledge/unlinkable-reproofs.md) do this for any hash. Theorem D.2 there covers a circuit that verifies children and maps their statements, with private data, to a new one, and Corollary D.3 lets the children differ in format and level. Here the private data are the digests of the opening. If the step's proof system meets conditions (PWI) and (U) of that page and is compiled as in its Appendix A, the claim is hidden as in its Appendix D, the circuit accepts every child that passes the checks outside it, and the prover uses true randomness, then $\varepsilon=\sqrt{2R(N_0+1)2^{n-s}}$ for a proof with $N_0$ Merkle leaves, salts of $s$ bits (the one that hides the claim included) and at most $R$ attempts. That is $2^{-148}$ in P1 at $N_0=2^{21}$, $s=576$ and $R=4$, and it grows with the square root of the number of proofs shown. Our estimate allows 34 calls for hiding the claim, as in the prototype of that page.

Normalization does not hide everything. Anchors stay visible. A later projection shows cuts again, and since the leaves are now in order of digest, their number follows the table's row for a random subset. And tolls cannot be removed (Corollary 1), so a stamp that pays its aggregators keeps showing which transactions each of them merged.

## E. The fee ladder

The ladder has to satisfy two parties. The ledger needs to know that any fee it charges is really there in the change note, although it sees neither the change nor the cap. The owner needs to know that the fee will stay within the cap that they approved, whoever makes the proof. One value serves both: the end of the chain, which the wallet proof and the signing device each recompute from its start.

From here on, *level* means a fee level, and we say *proof level* for the other kind.

### Fees and notes

Fix a constant $K$ and positive integers $T_0\le\ldots\le T_K$. A wallet chooses a base $\beta\ge 0$, and its fee at level $j$ is $f(\beta,j)=\beta T_j$. The encodings force $`f(\beta,K)<2^{63}`$. Our costs are for $K=8$, a 2-byte $\beta$ and $T_j\approx 100\cdot 2^{j/2}$, so the multipliers run from 100 to 1,600.

The fee is not yet known when the proof is made, so the proof cannot subtract it. A wallet that spends 5,000 to pay 3,000 commits to change of 2,000, as if there were no fee. If the payment is mined at a fee of 200, the ledger hashes that commitment together with the public number 200, and the result is a note worth 1,800.

In general, a note commitment is $`cm=H_{cm}(v,o)`$, where $`0\le v<2^{63}`$ is a value and $o$ holds the owner and the randomness. The ledger's *record* of the note is the *adjusted commitment*

```math
ac=H_{adj}(cm,\mathrm{mode},\alpha,ht),
```

with a public amount $`0\le\alpha<2^{63}`$ and a 4-byte block height $ht$. An opening of $ac$ is $(v,o,\mathrm{mode},\alpha,ht)$, and its value depends on the mode.

- In *deduct* mode, the opening must have $\alpha\le v$, and its value is $v-\alpha$.
- In *public* mode, it must have $v=0$, and its value is $\alpha$. This is how tolls are paid: an aggregator commits to an empty note, and the ledger fills in what it has earned.

One $cm$ can have several records. So the surrounding protocol must hash $ac$, beside the secret inputs, into the *nullifier key* from which a note's nullifiers are derived. Otherwise these notes would share nullifiers, and only one of them could be spent.

We treat a single asset. With several, the change must be in the asset of the fee.

### The chain

Each time it signs, even for a retry, the wallet draws a fresh uniform seed $`\theta\in\{0,1\}^n`$ and picks a cap level $k\le K$. A string $\gamma$ lists the base $\beta$, the adjusted commitments of the spent notes and a non-empty set $\mathrm{keys}(\gamma)$ of keys that must authorize the payment. The chain's start and its other links are

```math
w_k=H_E(\theta,k,\gamma),\qquad w_j=H_{lad}(j,w_{j+1})\quad\text{for }j<k.
```

Anyone who holds a link can hash down to the end. We write $\mathrm{down}(0,w)=w$ and $`\mathrm{down}(j+1,w)=\mathrm{down}(j,H_{lad}(j,w))`$, so that $\mathrm{down}(j,w_j)=w_0$. A *ladder opening* of $w_0$ is a triple $(\theta,k,\gamma)$ with $k\le K$ and $\mathrm{down}(k,H_E(\theta,k,\gamma))=w_0$.

Someone has to vouch for the length of the chain. A wallet that built a longer one than it had funded could pay the miner with money that does not exist. In the range proofs of [Chalkias et al.](https://eprint.iacr.org/2021/297), a trusted issuer builds the chain. Here the wallet proof takes the issuer's place.

### Bodies and raises

A body is a tuple $(s,u,j,w)$, with three parts.

- The *signed part* $s$ contains $w_0$, $\beta$, output commitments $`cm_0,\ldots,cm_{p-1}`$ with $p\ge 1$, the public balance $\mathrm{pub}$, flags, an expiry and the digests of the memos. Output 0 is the sender's change. The txid depends only on $s$, and the message to be signed is $`\mathrm{msg}=H_{msg}(s)`$.
- The part $u$ holds the anchor's height and the nullifier data. It is proved but not signed.
- The pair $(j,w)$ is the current level and its link. It is neither signed nor proved.

There is no need to send $w_0$, since a validator checks that $j\le K$ and recomputes it as $\mathrm{down}(j,w)$.

The statement $x$ consists of the flags, $\mathrm{msg}$, $w_0$, $\beta$, the $cm_i$, $\mathrm{pub}$, $u$ and the ledger context that the validator looks up from the anchor's height. It is encoded injectively, in a canonical order and a layout fixed by the signed flags. Since each statement has its own anchor, stamps can be merged without first moving their proofs to a common one.

To raise the fee, the holder of a higher link broadcasts $`(j',w_{j'})`$. This takes $n/8+1$ bytes. The message does not even name its transaction: relays hash down to $w_0$, and replace $(j,w)$ in every body with that end.

### What a wallet proves

Let $G$ map $n$ bits to $2n$ bits, and let $\zeta$ be a uniform $2n$-bit reference string. The wallet relation $R(x;\cdot)$ accepts two kinds of witness. An ordinary witness is a tuple $(\theta,k,\gamma,\xi)$, where $\xi$ holds the wallet's other private data, such that:

- (L1) $(\theta,k,\gamma)$ is a ladder opening of $w_0$. The circuit computes $K$ chain hashes, whatever $k$ is.
- (L2) $\xi$ opens each $cm_i$ to $(v_i,o_i)$ with $`0\le v_i<2^{63}`$. The change covers the cap, $f(\beta,k)\le v_0$, and the base in $\gamma$ is $\beta$.
- (L3) For each $ak\in\mathrm{keys}(\gamma)$, $\xi$ holds a valid *authorization* of $(\mathrm{msg},ak)$, which is a signature on that pair under $ak$.
- (L4) $\xi$ opens the adjusted commitment of each spent note, and the input values sum to $\mathrm{pub}+\sum_iv_i$ over the integers.
- (L5) The checks of the surrounding protocol pass: inclusion of the spent notes, their nullifiers, and the tie between those notes and $\gamma$. These checks must not read $k$, and may read $\theta$ only through values $`H_{tag}(\theta,\cdot)`$, for tags in a fixed set $\Theta$ that excludes $E$.

The last restriction lets the surrounding protocol derive other values from the seed without giving away the chain.

The other kind of witness is an $n$-bit string $\eta$ with $G(\eta)=\zeta$. This is the simulation trapdoor. At most $2^n$ strings are images of $G$, so a uniform $\zeta$ has no preimage at all, except with probability $2^{-n}$. Only the proof of Theorem 3 uses the trapdoor, after swapping $\zeta$ for a string that does have one. Anyone who was free to choose $\zeta$ could do the same and create money, so it must be derived from a public source that leaves no room for choice.

Treating the result as uniform is a heuristic. Theorem 2 uses only that $\zeta$ has no preimage, and a choice among $M$ sources would turn its term $2^{-n}$ into $M2^{-n}$. Theorem 3 needs more, because anyone can recompute $\zeta$ from the source and notice the swap. It applies if $\zeta$ is the value, at a fixed input, of a random oracle that no circuit evaluates. The reductions then answer that input with $\zeta$ and simulate the oracle elsewhere, which for $q$ quantum queries takes about $4q^2$ multiplications (K6 of [the toolkit for quantum oracles](../quantum-proofs/quantum-oracle-kit.md)).

### What a device approves

A *device*, such as a hardware wallet, holds the secrets for a set of *protected* keys, and signs only with its user's *approval*. It is given $s$, a ladder opening $(\theta,k,\gamma)$ of $w_0$ that names at least one of its keys, and an opening $(v_0,o_0)$ of $cm_0$. It checks both openings, and checks that $s$ and $\gamma$ hold the same base. It shows the user the cap $f(\beta,k)$ and the owner in $o_0$, and then authorizes $(\mathrm{msg},ak)$ for each of its keys in $\gamma$.

So every co-signer learns $\theta$. And an authorization is a string that the device hands over, which excludes schemes in which the wallet proof shows knowledge of the device's secret itself.

The adversary chooses all of a device's inputs. Let $`\varepsilon_{euf}`$ bound the probability that, given all issued authorizations, it produces a valid one for a pair $(\mathrm{msg},ak)$, with $ak$ protected, that no device authorized. For $d$ independent devices, this is at most $d$ times the bound for one.

### Paying fees and tolls

Three block rules join (S0) to (S2).

- (F1) A body at level $j$ pays $f(\beta,j)$. The ledger records $`H_{adj}(cm_0,\mathrm{deduct},f(\beta,j),0)`$ for its change, and $`H_{adj}(cm_i,\mathrm{deduct},0,0)`$ for $i\ge 1$.
- (F2) An occurrence of a toll $(cm,r,\lambda)$ in an opening earns $\min(r,\lfloor f(\beta,0)/(2D)\rfloor)$ from each active leaf below it, where $\beta$ is that leaf's base. For each $cm$, let $\alpha$ be the total that its occurrences earn in the block. If $\alpha>0$, the ledger records $`H_{adj}(cm,\mathrm{public},\alpha,ht)`$ once, where $ht$ is the block's height. Nothing else is recorded in public mode.
- (F3) The fees of a block total less than $2^{63}$, and the miner claims between 0 and the block subsidy plus fees minus tolls.

With base 1 and $D=6$, for example, a transaction pays at most six tolls of at most 8 each, so the miner keeps more than half of the fee of 100. The limit is computed from the fee at level 0, so the whole of a raise goes to the miner.

Public mode is reserved for tolls. A protocol that also records other notes of public value, such as the miner's reward, needs a third mode for them.

## F. Integrity of the ladder

The end of a chain determines everything above it. Two chains with the same end must agree link by link as we climb, unless we meet a collision. Nor can one continue past the start of the other, because the start was hashed under a different tag.

**Lemma 5 (binding).**

- (a) If $(\theta,k,\gamma)$ opens $w_0$ and $\mathrm{down}(j,w)=w_0$, then $j\le k$ and $w=w_j$, or one can compute a collision.
- (b) Two ladder openings of one $w_0$ are equal, or one can compute a collision.
- (c) The same holds for two openings of one adjusted commitment.

*Proof.* (a) Let $`w'_j=w`$ and $`w'_l=H_{lad}(l,w'_{l+1})`$ for $`l<j`$, so that $`w'_0=w_0`$. If $`l<\min(j,k)`$ and $`w'_l=w_l`$, then $`(l,w'_{l+1})`$ and $`(l,w_{l+1})`$ hash to the same value, so either they are a collision or $`w'_{l+1}=w_{l+1}`$. Barring a collision, then, the chains agree at level $\min(j,k)$. If $j\le k$, this is the claim. If $j>k$, then $`H_{lad}(k,w'_{k+1})=w_k=H_E(\theta,k,\gamma)`$, which is a collision across tags.

(b) Let $(\theta',k',\gamma')$ be the second opening. Applying (a) in both directions gives $k'=k$ and $H_E(\theta',k,\gamma')=H_E(\theta,k,\gamma)$, so these inputs are equal or collide.

(c) Compare the inputs of $`H_{adj}`$, and then those of $`H_{cm}`$. ∎

Tolls raise two worries of their own. They must not pay out more than the fees bring in. And anyone can make a toll appear twice, by splitting it or by using its stamp in two blocks. Two identical records would then share their nullifiers, or invalidate the block in a protocol that rejects repeats. Rule (F2) prevents this by adding up the copies within a block, and by hashing in the height.

**Lemma 6 (tolls).** Take blocks that satisfy (S1), (S2) and (F1) to (F3).

- (a) The tolls of a block are non-negative and do not depend on any level $j$. They total at most half of $\sum f(\beta,0)$ over its bodies, and hence at most half of its fees. The recorded amounts have the same total and are below $2^{63}$.
- (b) If, within one history of the ledger, a toll record equals another record or a value hashed under another tag, then the two inputs are a collision. Notes with different records have different nullifier keys, or else these keys give a collision.

*Proof.* (a) Each term in (F2) is non-negative and depends only on $r$ and $\beta$. By Verify, an active leaf has at most $D$ tolls above it, so it contributes at most $f(\beta,0)/2\le f(\beta,j)/2$. By (S2), each body is counted once. Grouping by $cm$ keeps the total, which (F3) bounds.

(b) A history has one block per height, and a block has at most one toll record per $cm$. So the inputs of two toll records differ in $cm$ or $ht$. A record from (F1) differs from a toll record in its mode, and any other value differs in its tag. The inputs of the two nullifier keys differ in $ac$. ∎

The next theorem lets the adversary run every wallet, aggregator and miner. Only the devices are honest. Part (b) is the ledger's guarantee and part (c) is the owner's, and both come from comparing chains that have the same end.

**Theorem 2 (fee change).**

- (a) Replacing $(j,w_j)$ in a body by $`(j',w_{j'})`$ with $j'\le k$ does not change $s$, the txid, $\mathrm{msg}$, $x$, the acceptance of any stamp or any toll.

Now assume extraction as in Section A, and let Upgrade be disabled. Let $C$ sample $\zeta$ and run the devices. Let $A$ output blocks that satisfy the block rules, with $a$ of their bodies as targets, and take $`A^{*}`$ and the $t_i$ from Theorem 1. For every predicate $W$, with probability at least

```math
\Pr_A[W]-\sum_{i=0}^D\kappa_a(t_i)-\mathrm{Adv}^{cr}-\varepsilon_{euf}-2^{-n},
```

where $\mathrm{Adv}^{cr}$ and $`\varepsilon_{euf}`$ are taken at time about $`t_{D+1}`$, the run of $`A^{*}`$ satisfies $W$ and every target $(s,u,j,w)$ has a witness $(\theta,k,\gamma,\xi)$ such that:

- (b) $f(\beta,j)\le f(\beta,k)\le v_0$. The recorded outputs have openings with values $`v_0-f(\beta,j),v_1,\ldots,v_{p-1}`$ and owners $o_i$, and any other opening of them in the output of $`A^{*}`$ or the view of $C$ is the same. The value of the inputs minus that of the recorded outputs is $\mathrm{pub}+f(\beta,j)$.
- (c) If $\gamma$ names a protected key, or if some approval has this $w_0$, then some approval has exactly this $s$, $(\theta,k,\gamma)$ and $(v_0,o_0)$, and every approval with this $w_0$ has this $(\theta,k,\gamma)$. So the fee is at most the cap that the device showed, and the rest of the change goes to the owner that it showed.

*Proof.* (a) Both pairs hash down to $w_0$, so $s$ is the same. The other objects are functions of $(s,u)$, the ledger context and the openings, where for tolls we use Lemma 6(a).

For the rest, apply Theorem 1 to the predicate "$`W`$ holds and the blocks are valid". By (S1) and (S2), each target's statement is an active leaf of an accepted stamp, so it has a witness. We exclude three events in the run of $`A^{*}`$:

- $\zeta$ is in the image of $G$.
- A comparison, here or in Theorem 1, gives a collision. One finder makes all these comparisons.
- An extracted authorization under a protected key is for a pair that no device authorized. The forger runs $`A^{*}`$ and forwards requests for approval to its signing oracle. It has no proofs to simulate.

Then every target has an ordinary witness, which satisfies (L1) to (L5).

(b) Lemma 5(a) gives $j\le k$. The fee does not decrease with the level, so (L2) gives the inequalities, and $(v_0,o_0,\mathrm{deduct},f(\beta,j),0)$ is a valid opening. Uniqueness is Lemma 5(c), and the sum follows from (L4).

(c) If an approval has this $w_0$, then by Lemma 5(b) its ladder opening is the extracted one, so $\gamma$ names a protected key. In both cases, then, (L3) gives a valid authorization of $(\mathrm{msg},ak)$ with $ak$ protected. Some approval authorized this pair, for a signed part $s'$ with $`H_{msg}(s')=H_{msg}(s)`$, and so $s'=s$. That approval opened the same $w_0$ and $cm_0$. Its openings equal the extracted ones, by Lemma 5(b) and a comparison of the inputs of $`H_{cm}`$. ∎

Only part (c) uses the third event, so part (b) alone holds without the term $`\varepsilon_{euf}`$.

Several things remain the job of the surrounding protocol. It must make a spend name the note's key in $\gamma$, so that part (c) protects the note's owner. It must have the device also show $v_0$, $\mathrm{pub}$ and the values and owners of the other outputs, checked against their commitments. By (L4) these amounts add up to all the value spent, and without them whoever drives the device could pay a miner through another output and stay within the cap. The protocol must also let an approved payment run only once, and deal with an output commitment that is sent twice. And it must check that spent notes exist and are spent only once, which turns part (b) into *supply integrity*, the guarantee that no value is created.

That last check needs a tree of the ledger's notes, and a stamp's root cannot supply it. The records are computed outside the circuit, after proving, and the root also covers leaves that have been cut. So validators, or a separate prover, must build the tree from the records.

### Hiding which entries are outputs

A body shows which of its entries are outputs and which are nullifiers, whereas in Tachyon [spends and outputs look alike](../../goals.md#r14). But only the change needs adjusting. The ledger can record all the other entries as they stand, without knowing which is which, because a recorded nullifier cannot be opened as a note.

**Proposition 3 (unlabeled entries).** Make the following changes.

- Move $`cm_1,\ldots,cm_{p-1}`$ from $s$, and so from $x$, into $\gamma$.
- Let $u$ hold a list of entries, all of which are recorded unchanged beside the record of $cm_0$.
- Add to (L5) that the entries, as a multiset, are these commitments together with values hashed under the surrounding protocol's nullifier and padding tags, with preimages in $\xi$.
- In (L4), let a spent record open under $`H_{adj}`$ as before, or under $`H_{cm}`$ with value $v$.

Then Theorems 2 and 3 hold with the same bounds. In Theorem 2, a target's nullifier and padding entries have no opening as a note in the output of $`A^{*}`$ or the view of $C$, and in part (c) all the outputs are the approved ones.

*Proof.* Part (a) is unchanged. In (b), $cm_i$ has the opening from (L2), and a second one is a collision under $`H_{cm}`$, or across the tags $cm$ and $adj$. Any other entry has a preimage under a third tag, so an opening of it as a note is a collision. In (c), equal $\gamma$ gives equal outputs. Theorem 3 allows any $\gamma$ and any checks of the form (L5). ∎

This removes the labels. We do not prove that the entries are then indistinguishable. That is up to the surrounding protocol, and it needs a circuit shape and a number of memos that do not depend on the split. In P1 the variant costs half a hash call per output in $H_E$, and one hash and 32 bytes per padding entry.

## G. Outsiders cannot raise the fee or learn the cap

Theorem 2 stops the fee at the cap. We also want it to stay at the level that the wallet has revealed, or below, and we want the cap to stay secret. For a bare hash chain, both are easy to believe. The difficulty is that the wallet also publishes a proof whose witness contains $\theta$ and $k$, and perhaps other values derived from $\theta$.

### Reducing to a bare chain

In our two games, the challenger samples $\zeta$ and holds a bit $b$. The adversary holds every secret except the seeds $\theta_i$, even the signing keys, and has four oracles.

- $\mathrm{New}(k^0,k^1,\gamma)$, which it may call $\mu$ times, draws $\theta_i$ and builds ladder $i$ with cap level $k_i=k^b$. It returns the end $`w_{i,0}`$ and sets the highest revealed level to $J_i=0$.
- $\mathrm{Derive}(i,tag,z)$ returns $`H_{tag}(\theta_i,z)`$, for $tag\in\Theta$.
- $\mathrm{Prove}(i,x,\xi)$ checks that $x$ contains $`w_{i,0}`$ and that (L2) to (L5) hold with $\max(k^0,k^1)$ in place of $k$. It returns a wallet proof made with the witness $(\theta_i,k_i,\gamma,\xi)$.
- $\mathrm{Release}(i,j)$, for $j\le\min(k^0,k^1)$, reveals $`w_{i,j}`$ and sets $J_i=\max(J_i,j)$.

In the *raise game*, $k^0=k^1$, and the adversary wins by outputting $(i,j,w)$ with $`J_i<j\le K`$ and $`\mathrm{down}(j,w)=w_{i,0}`$. Any accepted body with this end and a level above $J_i$ gives such a triple. In the *hiding game*, its advantage is the difference between its probabilities of outputting 1 for $b=0$ and for $b=1$. The adversary does all merging itself, so merge proofs need not hide anything.

The *bare* games have only New and Release, and each chain has a uniform start $`w_{i,k_i}`$. Write $`\varepsilon_{raise}`$ and $`\varepsilon_{hide}`$ for the advantages in them. We need three more advantages, and all five come from falsifiable games about concrete code.

- $`\varepsilon_{prg}`$ is for distinguishing $G(\eta)$ from uniform.
- $`\varepsilon_{wi}`$ is against the witness indistinguishability of wallet proofs, over many proofs.
- $`\varepsilon_{prf}`$ is against the pseudorandomness of $`(tag,z)\mapsto H_{tag}(\theta,z)`$, over the tags $`\Theta\cup\{E\}`$ and for $\mu$ independent seeds. This needs a hash without length extension.

**Theorem 3 (outsiders).** The raise game is won with probability at most $`\varepsilon_{prg}+\varepsilon_{wi}+\varepsilon_{prf}+\varepsilon_{raise}`$. The advantage in the hiding game is at most $`2(\varepsilon_{prg}+\varepsilon_{wi}+\varepsilon_{prf})+\varepsilon_{hide}`$. The reductions never rewind the adversary and program no hash.

*Proof.* We first take the seeds out of the proofs, and then out of everything else. Fix $b$.

Game 1 sets $\zeta=G(\eta)$ for a uniform $\eta$.

Game 2 answers Prove with the witness $\eta$. Both witnesses are valid whenever the oracle's checks pass, since (L1) holds by construction and $f(\beta,k_i)\le f(\beta,\max(k^0,k^1))\le v_0$. Now $\theta_i$ is used only through $`H_{tag}(\theta_i,\cdot)`$: once under the tag $E$, in Derive, and in the checks of (L5).

Game 3 replaces these by random functions, so $`w_{i,k_i}`$ is uniform and independent of their other values.

Each reduction can compute the winning condition and the output bit, so the three steps cost $`\varepsilon_{prg}`$, $`\varepsilon_{wi}`$ and $`\varepsilon_{prf}`$. An adversary in the bare game can simulate Game 3. It picks $\eta$, samples the functions for $\Theta$ lazily, and runs Prove, which no longer depends on $b$ except through $`w_{i,0}`$. For hiding, we take the three steps once for each $b$. ∎

### A bare chain with an ideal hash

To climb a bare chain, an adversary must either guess a hidden link or find another input that hashes to a link. The level is part of the hash input, so a query can aim at only one level of each of the $\mu$ chains, and each route succeeds with probability about $\mu/2^n$ per query. Until a hidden link is guessed, it might as well not exist, and that is why the cap stays hidden.

**Lemma 7 (generic bound).** If $`H_{lad}`$ is a random function and the adversary makes $q$ classical queries to it in the bare games, then

```math
\varepsilon_{hide}\le\frac{\mu q+(K+1)\mu^2/2}{2^n},\qquad\varepsilon_{raise}\le\frac{2\mu(q+K)+(K+1)\mu^2/2}{2^n}.
```

*Proof.* Sample in advance independent uniform values $`w_{i,l}`$, for all $i\le\mu$ and $0\le l\le K$, and $r_1,r_2,\ldots$. A table holds $`H_{lad}`$. The $\nu$-th query is answered from the table if possible, and otherwise by $`r_{\nu}`$, which is then stored. We compare two ways of running the oracles.

- In the *real* world with cap levels $k_i$, New starts at $`w_{i,k_i}`$ and goes down. At level $l$ it uses the table's entry if there is one, and otherwise stores $`w_{i,l}`$ as the answer. This is exact lazy sampling.
- In the *ideal* world, which does not depend on $b$, New returns $`w_{i,0}`$ and stores nothing. Only $\mathrm{Release}(i,j)$ writes the entries $`(l,w_{i,l+1})\mapsto w_{i,l}`$ for $`l<j`$, overwriting any earlier ones.

Let $E_1$ be the event that $`w_{i,l}=w_{i',l}`$ for some $l$ and $i\ne i'$. Let $E_2$ be the event that some $`(l,w_{i,l+1})`$ is queried before any $\mathrm{Release}(i,j)$ with $j>l$. Run all the worlds on the same samples. Until $E_1$ or $E_2$ occurs, in every world, New meets no stored entry, a query at a revealed point $`(l,w_{i,l+1})`$ gets $`w_{i,l}`$, and any other new query gets $`r_{\nu}`$. So the worlds are identical until $E_1\cup E_2$, which has the same probability in all of them.

We have $\Pr[E_1]\le(K+1)\mu^2/2^{n+1}$. In the ideal world, the run does not depend on $`w_{i,l+1}`$ until that link is revealed. So it is hit with probability at most the expected number of level-$`l`$ queries, divided by $2^n$. Summing over $l$ and $i$ gives $\Pr[E_2]\le\mu q/2^n$, which proves the first bound.

For the second, let the adversary also make the at most $K$ queries that verify its output, so that $q$ becomes $q+K$. Let $E_3$ be the event that, for some $\nu$ and $i$, the $\nu$-th query has level $l$ and $`r_{\nu}=w_{i,l}`$. Since $`r_{\nu}`$ is independent of the past and of all the links, $\Pr[E_3]\le\mu(q+K)/2^n$.

It remains to show that a win in the ideal world, without $E_1$ or $E_2$, implies $E_3$. Let the winning chain be $`w'_j=w,\ldots,w'_0=w_{i,0}`$, and let $l\le J_i$ be maximal with $`w'_l=w_{i,l}`$. Since $`l<j`$, the query $`(l,w'_{l+1})`$ is answered by $`w_{i,l}`$. Also $`w'_{l+1}\ne w_{i,l+1}`$, by maximality if $`l<J_i`$ and by the absence of $E_2$ if $l=J_i$. So this entry was not written by a Release for ladder $i$. If one for $i'\ne i$ had written it, then $`w_{i',l}=w_{i,l}`$, which is $E_1$. So the answer is some $`r_{\nu}`$, which is $E_3$. ∎

We idealize the hash only in the bare games, which contain no circuits. We cannot do so in Theorem 3, where a reduction runs a prover whose circuit contains the code of $`H_{lad}`$. So the lemma counts generic attacks, and for a concrete hash it tells us what to assume about $`\varepsilon_{raise}`$ and $`\varepsilon_{hide}`$.

### What an honest wallet pays

Together, Theorems 2 and 3 cover both ways to tamper with a pending payment. An outsider can neither attach the payment's ladder to another signed part, such as one with a larger base, nor climb the ladder.

**Corollary 2 (end to end).** Assume extraction as in Section A, and let Upgrade be disabled. Let only honest wallets use the devices, for signed parts $`s_1,\ldots,s_{\mu}`$ with bases $\beta_i$ and fresh seeds $\theta_i$, which they use only as in the four oracles. Consider an adversary without the seeds and signing secrets. The probability that it gets a valid block to contain a body with $`w_0=w_{i,0}`$, and with either $s\ne s_i$ or a fee above $f(\beta_i,J_i)$, is at most

```math
\sum_{l=0}^D\kappa_1(t_l)+\mathrm{Adv}^{cr}+\varepsilon_{euf}+(1+\mu^2/2)2^{-n}+\varepsilon_{prg}+\varepsilon_{wi}+\varepsilon_{prf}+\varepsilon_{raise}.
```

*Proof.* For $s\ne s_i$, let $A$ run the adversary and the wallets and take that body as its one target, or output nothing if there is none. Let $W$ say that approvals with different $s$ have different $\theta$, and that the target has the $w_0$ of some approval but not its $s$. Theorem 2(c) gives an approval with the target's $s$ and the same $\theta$, which contradicts $W$. So $\Pr_A[W]$ is at most the error of Theorem 2 at $a=1$, and seeds repeat with probability at most $\mu^2/2^{n+1}$.

For $s=s_i$, a larger fee means $j>J_i$, which wins the raise game. The adversary in that game runs the wallets through the oracles and signs with its own keys. It skips the devices' checks, which honest wallets pass. ∎

### Repeated seeds

A device that keeps no state cannot notice that a wallet has used a seed before, for instance when it retries a payment. This is why $\gamma$ contains the base. Without it, the same seed, cap level and notes would give the same chain at every base. Suppose that a wallet revealed level 8 at base 1, offering 1,600, and then retried at base 20 and level 0, offering 2,000. A miner could put the old link into the new body and collect 32,000. With the base in $\gamma$, the two attempts have different ladders, and a repeated seed does not help an outsider to climb them.

**Proposition 4 (repeated seeds).** In Corollary 2, let the wallets use a seed in several of the $\mu$ approvals. Count each distinct choice of a seed, $k$ and $\gamma$ as one ladder. For ladder $i$, let $\beta_i$ be the base in its $\gamma$, and let $J_i$ be the highest level revealed for it under any signed part. Then the same bound holds for a body with $`w_0=w_{i,0}`$, and with either an $s$ that was not approved with ladder $i$ or a fee above $f(\beta_i,J_i)$.

*Proof.* Let $W$ say that separately drawn seeds differ, and that the target has the $w_0$ of ladder $i$ but an $s$ that was not approved with it. Theorem 2(c) gives an approval with this $s$ whose $(\theta,k,\gamma)$ is that of every approval with this $w_0$. That is ladder $i$, which contradicts $W$.

If $s$ was approved with ladder $i$, the device's check gives $\beta=\beta_i$, so a larger fee means $j>J_i$. In the raise game, let New reuse a named seed with a new $(k,\gamma)$. In Game 3 of Theorem 3 the inputs under the tag $E$ differ, so the starts $`w_{i,k_i}`$ are still uniform and independent, and the bound stands. ∎

A retry with the same seed, cap level and $\gamma$ is still the same ladder. Whatever its outputs, it can be mined at any fee already revealed for that ladder, and its $w_0$ repeats in public. We prove that the cap is hidden only for fresh seeds.

### Who is an outsider?

The raise game lets the adversary know $k$ and $\gamma$, so it rests on the secrecy of $\theta$ alone. Whoever can compute $(\theta,k,\gamma)$ can compute every link, and a hired prover and a co-signer are both handed it. A protocol that derives $\theta$ with a pseudorandom function keeps our results, with one more term like $`\varepsilon_{prf}`$ in the bounds, but only against parties who lack that function's key.

Our [registry design](../systems/registry-specification.md), a hash-based ledger with stateful wallets that is built on these stamps and ladders, shows what can happen. It derives $\theta$ from the key of the payer's encrypted log of payments, so that holders of a viewing key can check the log against $w_0$. A viewer who knows the other inputs of the chain's start can therefore raise a pending fee to the cap. The design also leaves the base out of both $\theta$ and the start, so repeating the input of the derivation gives one $w_0$ at two bases, as in the example above. Theorem 2 still limits the loss to the cap that the device showed.

Putting the base into either hash cures the second weakness. For the first, a wallet can set $k=0$ and give up raises, or it can use two chains. The prover and the devices must see the start of the first chain in order to check the cap. But once that chain enforces the cap, a second chain can control the climbing, and nobody else needs to see its start.

**Corollary 3 (a second chain).** Add to $s$ a value $`\tilde{w}_0=\mathrm{down}(K,\tilde{w}_K)`$, hashed under a separate tag. Let $`\tilde{w}_K`$ be uniform, fresh for each $s$ and known only to the wallet, so neither logged nor derived from a viewing key. Let validators require $`\tilde{w}_j`$ beside $w_j$. Then a party that holds the whole witness and all viewing keys gets a body with this $s$ accepted above the revealed level with probability at most $`\varepsilon_{raise}`$, taken for the second chain's hash.

*Proof.* The start $`\tilde{w}_K`$ enters the party's view only through $`\tilde{w}_0`$ and the revealed links. So the experiment can be simulated in the bare raise game, with cap level $K$. ∎

Nor can such a party put a second chain of its own into an approved payment. That would change $s$, and by Theorem 2(c) a body with the same $w_0$ and another $s$ needs another approval.

The second chain costs nothing in the circuit, which sees only its effect on $\mathrm{msg}$. It costs the validator $j$ hashes, and it adds $n/8$ bytes, so that in P1 a raise takes 65 bytes and the fee fields take 67. If it is optional, its presence is visible.

A wallet that loses $`\tilde{w}_K`$ cannot raise its fee, and must sign again. It can avoid this by deriving $`\tilde{w}_K`$ from the rest of $s$ with a pseudorandom function, under a key that provers, co-signers and viewers lack. Different signed parts then get independent chains, and equal inputs give the same $s$, so the bound grows only by that function's distinguishing advantage.

### Concrete sizes and quantum attackers

The reductions of Theorems 1 to 3 run the adversary, or $`A^{*}`$, once and without rewinding. So the theorems hold against quantum attackers, with classical access to the challenger, if their assumptions do. Lemma 7 counts classical queries, and for quantum ones we estimate the cost of generic attacks. The table takes $\mu=2^{40}$ ladders and $K=8$.

| | P1 ($n=256$) | P2 ($n=384$) |
| --- | --- | --- |
| Bound on $`\varepsilon_{raise}`$ for $q$ classical queries (Lemma 7) | $(q+8)2^{-215}+2^{-173}$ | $(q+8)2^{-343}+2^{-301}$ |
| Quantum queries to raise some ladder by Grover search, about $\sqrt{2^n/\mu}$ | $2^{108}$ | $2^{172}$ |
| Quantum queries to [find a collision](../quantum-proofs/quantum-oracle-kit.md), about $2^{n/3}$ | $2^{85}$ | $2^{128}$ |

Links of 128 bits would bring the search down to $2^{44}$, so we keep them at the full $n$ bits. For the registry design's version of the ladder, with an ideal hash, uniform seeds and no wallet proofs, Theorem 3 of [the quantum analysis of its signing device](../signing/device-authority-quantum.md) proves a bound within 3 bits of the table's Grover figures.

Theorem 3 adds three terms to those of the bare games. Against generic attacks, $`\varepsilon_{prf}`$ is at most $q\mu/2^n$ for classical queries and $2q\sqrt{\mu/2^n}$ for quantum ones, plus $\mu^2/2^{n+1}$, since the games differ only if a query holds a seed or two seeds are equal. The term $`\varepsilon_{prg}`$ is the case $\mu=1$. For the main shape of [our BLAKE3 wallet proofs](../short-proofs/blake3-leaf-proof.md) with true randomness, $`\varepsilon_{wi}`$ is at most $2^{-98.7}$ over $2^{40}$ attempts at proving, which is the theorem's largest term in P1 up to $q=2^{116}$ classical queries. Seeded randomness adds twice a term of the form of $`\varepsilon_{prf}`$, with attempts in place of ladders (Proposition 4 there).

### How much does extraction lose?

Theorem 1 composes the extractor's running time $\tau_m$ with itself $D+1$ times. An extractor that reruns the adversary $c$ times would cost a factor $c^{D+1}$. One that runs in a straight line, with time $t_X$ for each proof, has $\tau_m(t)=t+mt_X$, and then $`t_{D+1}=t+(D+1)\,at_X+(D+2)\,\delta`$. What we should take for the error $\kappa_m$ depends on how it grows with the number of targets. That number is large, because supply integrity needs a witness for every body in the ledger's history.

The cautious estimate is a union bound, $\kappa_a\le a\kappa$, where $\kappa$ is the error for one proof. Theorem 1 then loses a factor $a(D+1)$. At $D=6$, [that factor](../../code/recursion/subset-closed-stamps/cut_counts.py) is $2^{2.8}$ for one target, $2^{12.8}$ for $2^{10}$ and $2^{42.8}$ for $2^{40}$. A proof in P1 has an error of $2^{-128}$ per round, so $\kappa$ is about $q2^{-128}$ for $q$ queries. With the last factor the bound reaches 1 at $q=2^{85}$ instead of $2^{128}$.

The random-oracle model gives a much smaller loss. Take a non-recursive hash-based argument whose commitments bind each position. We expect its extractor, which reads the adversary's queries, to fail only after a lucky challenge or a collision. The probability of those events depends on the total number of queries, however many proofs they serve. Lemmas D and X of [the tower theorem](tower-theorem.md) prove this for our BLAKE3 proof system and classical queries, given correct circuits (Assumption FC there), and that page counts $t_X\le2^{31}$ hash calls. With $q$ queries by the adversary, $v$ by the verifier of each proof, and an error of $\varepsilon$ per round, the bound (there with $n=256$) is

```math
\kappa_m\le(q+mv)\varepsilon+(q+mv)^2/2^{n+1}.
```

Applying this at every proof level is a heuristic once $D\ge 1$, and the tower theorem states it exactly. If we do, then for any $a\le q/((D+1)v)$ the verifiers at most double the number of queries, which at most quadruples each term. The sum in Theorem 1 then loses a factor between $D+1$ and $4(D+1)$. At $D=6$ that is 3 to 5 bits, against 43 for the union bound over $2^{40}$ targets. With $v=2^{12}$, that many targets are allowed once $q\ge2^{55}$. The tower theorem also lets the extractors' time $(D+1)\,at_X$ go into queries. At one query per hash call and $t_X=2^{31}$, the count then at most doubles once $q\ge2^{74}$.

Merge proofs of our BLAKE3 system do not finish verifying their inputs, but defer some checks and fold them into an accumulator. This adds one more term of the same form, with a round error of at most $2^{-186.4}$ for merges of up to 16 proofs (Lemmas F0 and F of the tower theorem). Theorem 0 there counts it once for all levels, so the loss stays at 3 to 5 bits.

Against quantum queries in P1, the bound on extraction gives way long before the query counts of the last table. Lemma A-Q of the tower theorem has the main term $10Q^2(\varepsilon+Q/2^{256})$, where $Q$ counts all queries, and Section 8 there chains the levels for attackers that record quantum queries at unit cost. At $D=6$ and $\varepsilon=2^{-128}$, the sum in Theorem 1 [reaches 1](../../code/recursion/subset-closed-stamps/cut_counts.py) at $Q=2^{60.9}$. The extractors' time $(D+1)\,at_X$ is part of $Q$, and reaches that value by itself at about $2^{27}$ targets, so this bound says nothing for $2^{40}$. [The quantum tower theorem](../quantum-proofs/tower-quantum-theorem.md) treats long histories, with separate budgets for quantum and classical work.

## H. Costs, incentives, Lean and code

### What the ladder costs

We count hash calls from the lengths of the inputs, in P1, for a payment with two inputs and two outputs. Its statement has 15 bytes of short fields and seven to nine digests, as each spend publishes one nullifier or two.

| Work in the wallet proof | Hash calls |
| --- | --- |
| The chain: eight inputs of 33 bytes | 8 |
| The trapdoor's $G(\eta)$ | 2 |
| The statement: 239 to 303 bytes | 4 or 5 |
| Total | 14 or 15 |

Each spent note adds two more, one for the 45-byte input of $`H_{adj}`$ and one to hash $ac$ into the nullifier key. The start $H_E$ takes 3 calls, which we do not count, because it doubles as the signed commitment to the spent notes. Nor do we count the check of authorizations in (L3), which a wallet proof makes anyway if it [hides the signature](../../04-signing.md). That check is much larger, at 640 calls per signature with [our ladder hypertree](../signing/ladder-hypertree-signatures.md). Outside the circuit, a validator hashes $j$ links, the statement, each output and about one node per transaction.

The fee fields are the base, the level and the link, or $2+1+32=35$ bytes. A payment that would have no change also needs a 32-byte output to deduct from. In P2, these are 51 and 48 bytes.

### What others can do to a fee

Anyone can lower a pending fee, and that changes the record of the change note. So unless $k=0$, nothing may depend on this record before the payment is mined. A reorganization can change it even afterwards, as it can change the records of tolls.

It is tempting to get more than $K+1$ fees by using two chains as two digits. But a revealed link stays revealed. A wallet that offers $(1,7)$ and then $(2,0)$ has also offered $(2,7)$.

### Tolls and relays

Lemma 6 keeps the tolls within a budget of half the level-0 fee, but does not make them a fair price for merging. With $D=6$ and 16-way merges, proof level 1 does 15/16 of the verifications and may take only 1/6 of that budget. A sender can collect a toll on its own leaf, or offer the same fee with a smaller base at level 8 instead of level 0, which divides the limit on tolls by 16. An aggregator whose proof is used across many blocks gets one note per block, each perhaps worth less than the cost of spending it. And the first aggregator to see some transactions can climb through all $D$ proof levels, take the whole budget, and leave a stamp that nobody can merge further.

We suggest the following rules for relays, as heuristics.

- **Always relay and keep wallet proofs.** Rivals of a greedy aggregator can then start again from the leaves. At the 68 to 89 kB of [our BLAKE3 wallet proofs](../short-proofs/blake3-leaf-proof.md), this takes 70 to 91 MB per 1,024 transactions.
- **Require more distinct pending bodies at higher proof levels.** Counting leaves would not do, since joining a line with itself doubles them. A threshold of $2^{\ell-1}$ admits proof level 6 from 32 bodies.
- **Cache verification under $(\ell,\rho,H(\pi))$, and never blame a txid for a failure.** One proof of $N$ leaves has up to $2^N$ openings.
- **Relay a stamp with the data for its opening,** about 32 bytes per leaf, or name its known children by their roots.
- **Keep the highest fee level seen,** so that a body is replaced at most $K$ times, and rank by the fee minus tolls and the cost of the bytes.

### Lean and code

[The Lean files](../../lean/recursion/subset-closed-stamps) check the collision arguments for an arbitrary hash function, in the form "two of the inputs hashed for the given objects collide, or the claim holds". They cover Lemmas 2 and 3 (`Trace.untrim`, `Trace.step`), Lemma 5(a) and (b) (`Ladder.cap`, `Ladder.unique`), and the deterministic core of Theorem 1, for a whole derivation that is given and trims one node at a time (`Prune.origin_persists`, `Prune.witness_preserved`). In a symbolic model, where the chain starts at a secret and the owner has signed one message, `LadderAlgebra.ladder` shows that an accepted body keeps its signed fields and never exceeds the highest level revealed.

`PoolBalance.invariant` shows that with deducted fees and tolls, the public balance of the shielded pool still equals the value of its unspent notes. Its hypotheses are that spent notes exist and are spent once, that new notes have fresh, distinct names and the values that the rules give them, that the change covers each fee, and that each transaction balances. (The model lets a transaction join several payments, whose transfers to one another must cancel.) If the tolls are at most the fees, as in Lemma 6(a), that value grows by no more than what enters the pool in public (`PoolBalance.no_inflation`).

Extraction, proof levels, running times and probabilities are not modeled. The file `Witnesses.lean` has instances that meet the hypotheses, among them derivations under a one-byte hash, and variants for which the conclusions fail.

Besides [the prototype with real proofs](../../code/recursion/subset-closed-stamps/prover), [the code](../../code/recursion/subset-closed-stamps) runs stamps and ladders in a toy ledger, with real BLAKE2, ideal proofs and signatures, and no privacy game. It has two separate switches. One applies rule (F2)'s sum per commitment, with the height hashed in, and the other hashes the base into the start. With either or neither, its tests pass and 240 random schedules show no violation. It mines the fee of 32,000 from Section G when the base is left out of the start, and rejects it otherwise. Under the first switch, which also rejects repeated records, reused and split tolls are spendable in full, and deleting the height or the sum lets two equal tolls invalidate a block. For most of the toy ledger's checks, a scripted attack shows what goes wrong without the check.
