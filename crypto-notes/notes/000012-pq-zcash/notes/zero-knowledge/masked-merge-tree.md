# Hiding the merge tree behind one masked proof

[Tachyon](../../01-tachyon.md), Zcash's proposed next protocol, lets strangers merge the proofs of many payments into one, and its blocks show no tree of merges. Our [logged design](../systems/logged-design.md) gets merging from hashes, with no extraction assumption, by keeping a public log of the merges. The log shows the whole tree, and so it shows which payments were merged together. Can we keep the log and hide the tree?

We can hide the tree's wiring, with one more proof per block, which we call the *cap*. The block lists its payments and some batches of merge proofs. The cap is a masked (zero-knowledge) proof that *some* wiring of those payments under those batches passes the validator's tests.

- **Safety survives.** On a chain that follows these rules from its first block, supply integrity keeps the 111 bits of the logged design's merging stage (Theorem M+ and Corollary A+). That is, our bound on the probability of creating value reaches 1/2 at $2^{111}$ work, when collisions of the wide digests cost $2^{240}$. For a chain that turns merging on later, as the logged design does, we give a sketch.
- **The wiring is hidden.** A reader of final blocks cannot tell which tree was proved, among those that fit the posted batches and their sizes (Theorem H). This needs honest mergers and an honest block prover, the party that makes the block's final proof. They pass their merge proofs only among themselves.
- **A full block is about as large as before.** At 910 payments per block, a payment leaves 895–1,074 bytes on chain, against 902–1,071, memos apart. The range runs from a single merger to merge proofs that share no batch. Such a block takes its prover 3–5 core-seconds longer, and its mergers up to 32 longer in all. Near 75 payments per block, with mergers that take at least four, a payment costs 31–39 bytes more, or up to 58 if one size of cap serves all blocks.

The proofs cover classical attackers and ideal oracles, and they take it as a hypothesis that the circuits express their stated relations. Hiding also takes a keyed hash to be pseudorandom. [Our prototype](../../code/zero-knowledge/masked-merge-tree/cap) proves and verifies caps over real payments and merge trees, gives the cap's size and times, and checks its own circuits by program (Section 11). The on-chain bytes come from a model fitted to measured block proofs.

A block prover that holds every payment's proof could also keep the mergers' trees off chain, by proving the payments directly or merging them afresh. For a full block, these routes leave 946 and 904 bytes per payment and cost the block prover 42 and 82 core-seconds. The cap saves no work in total. What it buys is to leave that work with the mergers. A block prover that is handed one finished tree spends 7–9 core-seconds, and one that is handed trees of sixteen payments spends about 5 more to merge them. Merging by a fixed rule shares out the work too, with no new circuit (Section 10).

Mergers and the block prover still see the trees that they handle. The greatest height of a tree falls from 16 to 8. And the design has no rule that rewards making a cap, or that relays strangers' merges (Section 8).

## 1. The idea

### Why the tree is on chain

Our starting point, *the base*, is the second stage of the logged design, as specified on [its main page](../systems/logged-ledger-theorems.md). We use that page's notation, its rules V1–V12 and its Theorems M (extraction), A (safety) and B (privacy). S1 to S11 are sections of its supplements on [proof systems](../systems/logged-ledger-theorems-soundness.md) (S1–S5), [pruning and wallets](../systems/logged-ledger-theorems-pruning.md) (S6–S8) and [the two stages](../systems/logged-ledger-theorems-stages.md) (S9–S11). L1 to L3 are results of [the anchor-lifting page](../sets/anchor-lifting.md). The design's [list of assumptions](../systems/logged-design-premises.md) applies throughout, and letters defined here override those of the other pages.

The base never computes a random oracle inside a circuit. It splits each proof in two. The *stub*, one digest per round, stays on chain, where the validator V queries an oracle $G$ on it. Each answer gives a challenge, a *link* $lk_i$ for the next query, and some *grinding bits* that must be 0. This step is called Derive, and its result is the proof's *record*. The rest of the proof is its *body*. A procedure Check tests the body against the record using only a collision-resistant hash $H$, so another proof can run it. A *port* is a value that a proof shares, off chain, with whatever checks it.

A payment is a *bundle* of *groups*, each with up to two inputs and two outputs and a proof of its own. Up to eight groups, an *octet*, share a stub. A group's record, with that of its signing device's approval proof if it has one, is a *content*. Contents are the leaves of the merge tree.

A merge proof is a *node* of the tree. It has four *slots*, and it proves that the child in each has a body that passes Check. Slot $c$ names its child by a *label* and declares a *size* $\pi_c$, which grows with the subtree below. The node reads the child's record only through one field element, the *native value* $nv_c$. V computes it outside the circuit, from that record and the node's own challenges, and we call this computation a *fold*. Anyone can *cut* a child out of a tree, leaving its label and native value.

Here a block's *cover* is the trees over its contents, and their roots are *tops*. At the end, a *block proof* under a second oracle $G'$ proves a list of *items*. A top item checks a top, and a full item checks an unmerged content. A head item checks a merged group's *head*, the opening of its first digest that ties the proof to the published nullifiers.

So V must fold each child at its parent's challenges, and for that it must know who the parent is.

### Three changes

Take sixteen payments, merged in fours under four nodes, with a fifth node on top. The base posts five nodes and shows which four payments went under each. We will post two batches: one with room for four nodes over payments, and one for the top. A reader can still infer the form of this tree, but every assignment of the sixteen payments to the sixteen slots fits what was posted.

**Nodes share their queries.** In each round, the nodes of a *batch* put their digests into one Merkle tree, and a single query on its root gives all of them their challenge. The queries show sizes and roots, but no labels. Each node's *header*, which names its children, goes behind a keyed hash under the first root. At 910 payments, with mergers that take sixteen each, a block lists 117 batches and keeps 962 bytes per payment, against the base's 965.

**The cap checks the wiring.** It opens the headers inside its circuit and matches each child with a slot. The difficulty is the folds, because V no longer knows at whose challenges to fold. Folding every child at every batch would take over a hundred thousand folds in that block. Instead, six rounds of the cap move all the folds to one public point, where V folds each record once (Section 5).

**The cap carries its wiring encrypted.** The base's extractor replays the attacker many times, and in every replay it reads the tree off the chain. It must now get the tree from the cap, without rewinding yet again. So the cap encrypts the wiring under a key $ke$, and we make the prover show that key to the oracle.

The prover commits to a random line whose value at 0 is $ke$. It must then publish a point on the line at which $G'$ gives 17 zero bits. One point says nothing about $ke$, but two determine it, and the prover queries about $2^{17}$ before it finds a good one. Whoever has the log of those queries, as the extractor does, can read the key. To keep it out of the log, a prover would have to be lucky at the first try, and with seven lines that has probability $2^{-119}$. No authority holds a decryption key, and an honest prover shows its queries to nobody. This use of proof of work has the shape of the compiler of [Ganesh et al.](https://eprint.iacr.org/2022/1618), which follows [Fischlin](https://doi.org/10.1007/11535218_10)'s transform and its study by [Kondi and shelat](https://eprint.iacr.org/2022/393).

The cap takes on one more job. A payment spends from an *anchor*, a past state of the note tree, and the anchor-lifting page hides anchors behind a separate *lift proof*, which shows that each lies in a public window. Here the cap proves that as well. We prove that this is safe, and conjecture that it hides the anchors (Section 6).

## 2. Who sees what

A batch's *pattern* is the public description that its nodes share: their type, their height in the tree, the four sizes, and the depth of the batch's Merkle trees. A *keeper* is whoever collects a batch's digests and builds its roots.

| Reader | What they see |
| --- | --- |
| Relays, mergers and other holders of a merge | The tree, cut labels and anchors of all that they receive. They can test whether a payment lay one level below a cut. A header lets them prove, at any later time, what lay under its root |
| The block prover | All of that, for the whole block |
| Readers of two candidate blocks, or of an orphaned one | Members of batches, by taking differences |
| Keepers | Who posts a digest, when, and at which position |
| Readers of final blocks only | Each batch's pattern, batches that are listed again, the split among caps, the window, the cap's size, full items, and the anchors that no cap proves. Exact sizes give the form of the tree |

The table is not exhaustive. For instance, a block also shows the order of its list, which batch is the top, and which anchors a cap proves.

So hiding depends on habits that V does not test. The block prover must sort payments in S8's fixed order (by fee band, then by the identifier $wid$), and must show each of its own batches only once. Otherwise, as in the base, a cover can leak all that its makers saw.

With those habits, the gain is in what a block says about when a payment arrived. Suppose that mergers work in *ticks*, each taking what has reached it since the last. The base's tree gives 2.2–3.6 bits of information about arrival time (S8). Under a cap, [a simulation](../../code/zero-knowledge/logged-design-hiding-proofs/arrival_leak.py) of the best case gives 0.005–0.22 bit. Repeats erode this. If 1% of payments slip to the next block, then $`1-0.99^{120}\approx 70\%`$ of ticks of 120 payments are listed again, which dates them.

A merger recognizes its own batch in the block. It can doubt that its work was used only if the block lists a second credible cover: overlapping batches, or unshown batches of the block prover's own, as far as these have room. So we do not reach Tachyon's goal that [a released proof is unlinkable to the proofs it was made from](../../goals.md#r18), which curves give by rerandomizing.

## 3. The construction

### Batches and nodes

A *batch* $\kappa$ is eight queries to $G$, one for each round of the merge proof:

```math
q_1=(\mathrm{ty},1,dp,ht,\pi_1,\ldots,\pi_4,\Delta_1,\text{nonce}),\qquad q_i=(\mathrm{ty},i,lk_{i-1},\Delta_i,\text{nonce}).
```

The *type* ty is a digest that fixes the circuit, $dp$ is the batch's *depth*, $ht$ is its *height*, and the $\Delta_i$ are 64-byte Merkle roots. The batch's label is $lab=G(lk_8,\cdot)$, where the dot is a tag used nowhere else. Put $S=\sum\pi_c$ and $\mathrm{up}(S)=S+\lceil S/32\rceil$.

The node $(\kappa,j)$, at *position* $`j<2^{dp}`$, is S2's four-slot merge proof run on the challenges of $\kappa$. As in the base, it states one *evaluation* $\omega$ of its witness at a random point, for the extractor's use, but $\omega$ no longer stands in a query. An unused slot proves the base's void statement.

The *entry* $en_c$ of a slot names its child. It is $(0,\text{label})$ for a content and $`(1,lab',j',\omega',nv'_1,\ldots,nv'_4)`$ for a node, where primes mark the child, and otherwise it is free. We write $\mathrm{rec}(en)$ for the record so named. The fold $`\Phi_{\mathrm{rec}}`$ maps a parent's challenges to the right native value for that record.

The header is $hd=(key_0,en_1,\ldots,en_4)$. The digest $dg_i$ hashes a second key, $key_1$, and messages $1,\ldots,i$, of which the third holds $\omega$. The value $H(H(hd),dg_1)$ climbs a Merkle path of 8 levels to $\Delta_1$, and each other $dg_i$ climbs $dp$ levels to $\Delta_i$. Check now also hashes $hd$ and tests $\omega$. To S2's 1,965 hash calls this adds four for the header, of 496 bytes, one to join it with $dg_1$, and one for $key_1$. The [1,971 calls](../../code/zero-knowledge/masked-merge-tree/cap/blocks.out) still fit a slot, which has room for 1,984.

### Anchors

Payments take the form of Section 2 of the anchor-lifting page. A bundle's *core*, the public part that proofs read, drops the anchor $l$. In its place it shows $e\bmod 2$ and a bit $p$. An honest wallet takes $e$ to be its anchor's epoch index, and sets $p$ if the anchor's life reaches past epoch $e$. A bundle of more than eight groups also shows a 16-byte field, which the transparent pool's rules (Tr) do not read. The statement digest $nx$ is that page's. So is the rule V2′, which replaces V2 and V1's rule on $e,p$: at block $h$, the index $e\ge 0$ is at most that of anchor $h$, with $`h<(e+1)E+\gamma+\Lambda-1`$ and $\mathrm{ep}(h)\le e+p$. Here $E$ is the length of an epoch, $\gamma$ the lag of an anchor's index behind its epoch, and $\Lambda$ the life of an anchor, all in blocks.

An octet's first digest $d_1$, of 62 bytes, opens to a port $ca$ of 64 bytes, which is a salted hash of $(rt,l)$, the note-tree root and anchor that it uses. Clause 1 of the group's relation climbs to that $rt$, and clause 3 reads that $l$. The octet's *slip*, the secret that opens $ca$, travels beside its head. A *window* $(lo,hi)$ lists V's roots $`rt_{lo},\ldots,rt_{hi}`$ and then numbered pads, 4,096 entries in all.

A cap *names* the octets whose anchors it proves. An octet that no cap of its block names is *unlifted*. It shows $l$, with $`l\le h<l+\Lambda`$, and the item of its first group opens $ca$ on V's $rt_l$ and that $l$. The bit that switches on this *anchor check*, the values fixed when it is off, and step 0 of block proofs are as on the anchor-lifting page.

Our results do not cover the variants in Sections 8–10 of that page. In particular, each group sketched in its Section 9 has a $ca$ of its own, so one test per octet would let an attacker create value there.

### The cap

The cap is a proof of 16 rounds, compiled like a leaf of the tree, with keyed 64-byte digests and with the least suitable nonce in each query $q_i$. Its first query holds a digest of its statement $x$, which consists of a list $\mathcal{L}$ of contents, a table $\mathcal{B}$ of batches, a top $\kappa_0\in\mathcal{B}$ of depth 0, and a window. Its ports are the *encrypted wiring* $ce$ and a tag $tg$ of the key.

The witness describes each node of the tree on a *card*. Card $n\le N\le 1{,}024$ holds a bit $on_n$ that says whether it is *live*, a batch $\kappa_n$, a position $j_n$, a header with its Merkle path, an evaluation $\omega_n$ and native values $`nv_{n,c}`$. Card 0 is the top, and $on_0=1$. A *child* is a listed content or a live card $n>0$, and each child has an *arrow* $(n,c)$ that points to its parent's slot. The witness also holds the top's body, and the key and slopes $ke,em_1,\ldots,em_7\in\mathbb{K}^2$, where $`\mathbb{K}=\mathbb{F}_{2^{128}}`$. The relation has six clauses.

- **R1 (cards).** A live card climbs to $\Delta_1(\kappa_n)$ from position $`j_n<2^{dp}`$. Card 0 is $(\kappa_0,0)$. The live cards $n>0$ rise strictly in $(\nu,j)$, where $\nu$ numbers the first queries $q_1$ in $\mathcal{B}$.
- **R2 (arrows).** An arrow $(n,c)$ meets a live card, whose $en_c$ is the child's entry and whose type admits the child. For a content, $\pi_c=8$. For a node, $\pi_c\ge\mathrm{up}(S')$ and $`ht'<ht`$. In both cases $`nv_{n,c}=\Phi_{\mathrm{child}}(\text{challenges of }\kappa_n)`$.
- **R3 (top).** The body passes Check on $(\kappa_0,0,\omega_0,nv_0)$.
- **R4 (encryption).** With $`tg\Vert pad=H_{\mathrm{st}}(ke)`$ and $tg$ of 64 bytes, $ce=pad\oplus(on,\kappa,j,\omega,\text{arrows})$.
- **R5 (anchors).** For each octet that $x$ names, the digest $d_1$ that V copies from its stub opens to $ca$, and $ca$ opens to $(rt,l)$, where $rt$ is the window's entry at $l$, whether root or pad.
- **R6 (key points).** For each of the seven lines, $`ey_i=ke+ex_i\,em_i`$, where $ex_i$ is the least number in $[1,2^{24})$ for which the *key query* $G'(\mathrm{esc},lk_2,i,ex_i,ey_i)$ gives 17 zero bits. The *key points* $(ex_i,ey_i)$ stand in $q_3$. The circuit holds only the equation, and V queries $G'$.

A cap never travels outside its block, since a fork below $hi$ would invalidate it. What mergers pass around is an *open cover*, which shows the list, table, cards and arrows in the clear. V tests R1 and R2 on it directly, allowing card 0 at any depth and position. The node of card 0 is a top item, checked on that card's $\kappa,j,\omega,nv$. An *object* is an open cover with the top's body and the slips, and it depends on no window. The base also has a one-slot node, which we keep over a single content, under the base's V7 and V8.

### The validator

Apart from that node, V6′–V8′ replace V6–V8, and V10′ adds to V10.

**V6′ (every group is covered).** V builds the content of every group of every bundle. Each is one full item, or else has one head item, as in V6, and lies in exactly one cap's list, open cover or one-slot top (at $\pi=8$ only). Caps and one-slot nodes are top items. The groups of one bundle may lie under different caps. Octets outside R5 go unlifted.

**V7′ (covers are well formed).** Types are those of the current *branch*, the rules between two upgrades. V recomputes labels, $lab$, queries and grinding bits, and tests that challenges and nonces are in range.

- For a cap, V runs Derive and tests the range of each $ex_i$ and the 17 bits of R6. It does not test "least".
- For an open cover, V tests R1 and R2 as above, that each child has an arrow and is admitted by its parent's type, and that a live content lies below each card. A one-slot node must meet V7 and V8, and stand over no content that is a full item.
- In each batch, $`\pi_c\in\{0,8\}`$ or $\pi_c\ge 9$, with $8\le S$ and $2^{dp}S\le 2^{15}$. The depth is 0, 2, 4, 6 or 8. The height satisfies $1\le ht\le D=8$, and $`ht<D`$ if $dp>0$.
- A deeper batch grinds more. At the five depths, its grinding bits are S10's plus 2, 3, 4, 6, 8 in round 2, and plus 2, 2, 3, 3, 4 in the other rounds.
- $\mathcal{B}$ holds four-slot nodes of one layout, whose type admits all the kinds of child in $\mathcal{L}$ and $\mathcal{B}$. At a step in the capacity $K$ of group proofs (S1), where types change, one more equation bars the other types for each child.
- The window is built on V's own roots, with $`lo\le hi\le h<lo+\Lambda`$. The list has $|\mathcal{L}|\le 2{,}048$ and lies within the cap's *shape*, which is a pair of bounds on $|\mathcal{L}|$ and $N$.
- A cap's type digests its shape, its grids, the positions of its masks and the constants 7, 17 and 24 of R6. Its statement $x$ digests all labels, a *naming bit* for each octet of $\mathcal{L}$, every $lab$, $\kappa_0,lo,hi$, and $G$ of the window's roots.

**V8′ (order).** $\mathcal{B}$ rises in $(\Delta_1,lab)$. Lists hold contents of the block that are not full items, in the block's order, with no label twice. No verdict reads another block's cover.

**V10′ (limits).** A block has at most 8 caps and 320 batches in all. The cards of open covers count as nodes do in V10. Checking time is counted as 0.4 ms per content or listing of a batch, and 10.5 ms per cap.

**Conventions.** In caps, covers and items, a hash call that is listed is a test: its inputs and output are the values so named elsewhere in that proof, item or statement. Numbers are unsigned and range-checked as integers. V builds each statement, sets each public bit, type and class, and refuses counts that do not fit. Spare rows and inputs hold V's constants. Caches are keyed on the type and on all bytes read.

**Types covered.** Corollary A+ and Theorem H cover the cap at the parameters of Section 5, and the types of line 43 of the list of assumptions, changed only as this section and Section 2 of the anchor-lifting page state. So four-slot nodes are keyed and take the grinding bits of V7′, and block proofs gain programs but keep S4's table of shapes. Digests have 60 bytes unless a width is stated, and $dg_i$ and $H(hd)$ are not truncated. Theorem M+ is general, on its own hypotheses.

The other lines of that list are read on the rules, sizes and types of this page. In line 5, cores drop the anchor and set $p$. Groups take digests of $d\le 62$ bytes, and the dates of upgrades are fixed in advance. Lines 9–11 are assumed for all these types, but (Al), the nodes' gates and the common layout concern only the kinds that slots admit, and no slot admits the cap. Section 11 spells out the hypothesis of correct circuits as five *mechanical checks* of their tables: (ML) for the folds, (Rw) for the cap's constraints, (It) for the cap as an item, (Fo) for the four-slot node and (Lf) for the anchors.

## 4. Extraction

### How the base extracts

The safety proof *selects* some leaves, and shows that their witnesses would turn an attack into a collision, unless one of a few rare events occurs. Theorem M bounds the probability of such an attack by $\varepsilon_M$, using the rewinding extractor of [merging and cutting proofs](../recursion/merging-cutting-proofs.md).

That extractor *needs* the selected leaves and the slots above them. Leaves and slots are both called *spots*. A *fork point* $s$ is a moment at which a round's query has just passed its grinding test, and a *draw* is a replay of the attacker from there. A needed spot has one *site* in each round, at that round's fork point.

The procedure Read recovers a slot's witness, in which the child's body is a *slice*, by interpolating the evaluations $\omega$ of many draws. Read opens no body in those draws, so replays nest only two deep, however tall the tree. The procedure Fill decodes a leaf's witness from the columns that its body opens in different draws.

For the analysis, each site gets a *tape* of *probes*, which are draws in which we also try to open the spot's body. The first *value* (the messages so far) and the first columns found on tapes define a *candidate* transcript. An opened spot is *caught* if its value differs from the candidate's (the event Val), if a column does (Col), or if a challenge is bad for the candidate (Bad). The first two give hash collisions. A slot is *true* if the candidate's witness is valid and has evaluation $\omega$, and it is *missed* if it is true and Read still fails.

Up to a small error, the probability of a miss is at most a multiple of the probability that the slot is false. But a slot may be false because its parent was false or missed. Weights break this circle. Slot $c$ has weight $w_c=1+\alpha_0\pi_c$, for a constant $\alpha_0>0$, and the values $w-1$ of its child's slots sum to at most a number $`\Psi_c<w_c-1`$. The slack pays for the misses, and leaves a bound in terms of the caught spots.

In the base, a node's first query fixes its children. Here the tree is whatever the caps say. A cap may be false in some runs, and two caps may describe one node differently. So we give each cap a weight $`w_{\star}`$ that pays for two whole trees, and we turn each disagreement into a collision.

### The theorem

The letters $c,r,s,t,u,v,w,X$ are those of Section 4 of the main page, and its local $e$ is written $\bar{e}$. A proof has $r$ rounds, with errors $\varepsilon_i$ and $b_i$ grinding bits, and it opens at most $t$ of its $\ell$ columns. Under the knowledge property (K), Fill gathers $v$ columns, of which $\bar{e}$ may be wrong, and $\hat{w}=1+v/(\bar{e}+1)$. The total work is at most $T$. The *work factors* $`W,W^{*},W_d`$ are for collisions on 64, 62 and $d$ bytes: each collision finder that we build is assumed to succeed with probability at most its expected time over its work factor. (Se) says that a *reader* of the log of $G'$ extracts the items of block proofs without rewinding, with error $`\varepsilon_{\mathrm{s}}`$ per query.

*Equation* $c$ is S2's test $J^c(\xi_4)=nv_cJ'(z_c)$, the only place where a node reads its native value, and Check$`_0`$ is Check without these four equations. **(N0)** is the soundness (N) of slot $c$, with acceptance read as Check$`_0`$ and equation $c$. The proof of Theorem S2.3 uses no other test, so with Lemma S2.4 and the check (Fo) it gives (N0).

The game is that of Theorem M, with these changes. It ends with a list of *views*, things that V accepts. These may now be caps, open covers and objects, which must pass V5, V6′–V8′ and V9. The count $`N^{*}`$ of spots and items includes $4(N+1)$ per cap. The selecting rule may select caps, and it reads no $ce$. (Se) covers caps, with $ce$ and $tg$ hashed whole. The *pointers*, oracle answers that later queries quote, now include $lab$, $x$ and its digest of roots. The fields of queries to $G'$ count in *clashes*, in which a new pointer equals an earlier value. The caps among the views are *untouched*, meaning that no simulator programmed their queries. (For a touched cap, whose first query fixes $x$, list instead the objects that its prover took.)

**Theorem M+ (extraction under caps).** Assume the hypotheses of Theorem M, (Se) for caps, (N0) and the conclusion of Lemma B1 below. Assume that $W$ is also a work factor for three further finders, Twin, Change and Tag. Put $`w_{\star}=1+2D\alpha_02^{15}`$, and let $\bar{w}$ bound $`w_{\star}\hat{w}`$ as well as M's weights, where a cap has its own $\hat{w},v,\ell,r$ under (K). Then Theorem M holds with the error $\varepsilon_M$ obtained from

```math
\frac{4.25(T+1)^2}{2^{256}}+N^{*}T\Big(\frac{5\bar{w}}{W}+\frac{2}{W_d}\Big)+\frac{2T}{W^{*}}+T\max\big(\varepsilon_{\mathrm{s}},\ 2^{-b_i}\cdot\text{charge}\big)
```

by the following changes. The maximum is over rounds and types, as in M.

1. Replays take time $2T$. So wherever $T$ is divided by a work factor, in this expression and in the charges, that $T$ is replaced by $2T$. This counts one unit for the trial of a key query in step 1 of the proof. (Lemma T allows two.)
2. A batch is charged M's sum over its $2^{dp}$ nodes and all slots with $\pi_c>0$. That sum takes $X_c$ at the worst kind of child, $r+t+4$ in place of $r+t+3$, and $\varepsilon_1+T2^{-256}$ in place of $\varepsilon_1$.
3. Round $i$ of a cap is charged

```math
w_{\star}\Big(\varepsilon_i+\frac{T}{W}+[i=1]\frac{\hat{w}\ell T}{W}+\frac{[i=2]}{2^{119}}\Big)+[i=r]\,T\Big(\frac{v\,\big(44(4+\alpha_02^{15})+12(N+1)+3w_{\star}\big)}{W}+\frac{v+1}{W^{*}}\Big).
```

The constant 44 is for four-slot nodes with $t\le 32$, and is otherwise $12+t$.

*Proof.* Lemma numbers refer to the page on merging and cutting proofs. We take its Lemmas 2–4 and 6, and the bounds of Lemma 5 on Val (there Dev) and Col. Because $q_1$ no longer holds labels, we must redo the order of queries, the cost of opening, the event Bad and the sum of weights.

*Step 1: the key reader.* A cap is identified by its first query $q_1$, which fixes $x$, and we read it at the first view that has this query. A later view with the same $q_1$ has the same list, so step 2 will not start from it. A procedure Rd runs once for each cap. It pairs each of the seven key points of that view with the logged key queries on $(lk_2,i)$, solves each pair for a key, and takes the first key that gives $tg$. It decrypts $ce$, and tests as much of R1 and R2 as $ce$ and $\mathcal{B}$ show, which includes the order, the sizes and the heights. It also tests that no two arrows meet one slot. If any of this fails, the cap is *blank*, and has no arrows. Barring a clash, different caps have different links $lk_2$, so each key query is tried at most once. Decrypting and testing $ce$ count in $T$, with the test of the cap's item, which hashes $ce$ whole. So a run with Rd takes time $2T$.

*Step 2: what is needed.* Go through the views in order. On first meeting a label that holds a selected spot, the cap of that view is needed. If it is blank, the spot has no parent and stays unopened. Otherwise follow the arrows up from the label, to a spot that is already needed or to card 0. The slots passed are needed. Selected caps are needed too. Full items and one-slot nodes are treated as in M.

A node's spots are $(q_1,j,c)$ and its sites are $(s,j,c)$. A spot takes its record $(\kappa,j,\omega)$, and the *badge* $(\text{label},j',\omega')$ of its child, from the first view in which step 2 passes it, which we call *its cap*. Its *parent* is the slot that the arrow of its card or content meets there. Its own badge is that of its record or, for a leaf, the label of its content there. Sizes stand in $q_1$, so $w_c$, $\Psi_c$ (which is 0 exactly when $\pi_c\le 8$) and Lemmas 2 and 4 are as in M. A draw learns its needed spots and their evaluations from Rd. Heights rise along arrows, so chains of parents end.

*Step 3: opening.* A spot $u$ stays unopened, at no cost, if its badge is not that of its parent's first child. Otherwise its body is its slice of Read at the parent, provided that the slice passes. For card 0, the slice comes from Fill at the cap, or is the top of an open cover. A leaf's slice passes if Check accepts it. A slot's slice passes if Check$`_0`$ accepts it, $en_c$ names the child of $u$, and equation $c$ holds on the fold of $\mathrm{rec}(en_c)$.

So one Read serves one content or the slots of one node, and the cost Op of opening is as in M. An extended run, which is a run with the randomness for its Reads, now also holds a tape for the last round of each cap. The block proof's reader opens caps, so the probes on that tape are plain draws, and replays still nest two deep.

*Step 4: values.* Values include the header, so two values at one site give a collision, on a Merkle path or a hashed string. A candidate takes its child's record from its own $en_c$ and from the oracle's log at $s_1$, the fork point of round 1, provided that the label has been drawn by then and the type admits it. Barring a clash, a label names one record, so $s$ and the tapes fix the bad sets. Let *Late* be the event that a label in the candidate's header at $s_1$ is first drawn after $s_1$. This has probability $T2^{-256}$, and we add it to Bad.

*Step 5: caps.* By Lemma B1, the fork point $s_2$ and the tapes fix the candidate's key and slopes $`ke^{*},em_i^{*}`$. The link $lk_2$ is drawn afterward. So, barring a clash, the key queries on it are new, and $G'$ is never programmed. Call a key point or key query *true* if it lies on its line $`ke^{*}+ex\,em_i^{*}`$.

Let *Esc* be the event that the posted points are true and no line has a second true query. Then the first true queries on all seven lines gave 17 zero bits. This has probability $2^{-119}$, and we add it to Bad. Let *Tag* be the event that Rd's key differs from Fill's. Both give $tg$, so this is a collision.

A cap is *firm* if it is not caught, Fill is right (Lemma 6, at weight $`w_{\star}`$) and Tag does not occur. Then R1–R5 hold, the points are true, some line has a second true query, and Rd decrypts the witness's wiring. Its arrows meet distinct slots, because children have distinct labels or distinct $(\nu,j)$. Open covers count as firm.

*Step 6: stretches.* Let *Twin*$`(u)`$ be the event that badges match, but a slice that passes Check$`_0`$ differs from a firm card at the same $\Delta_1$ and $j$. This is a collision.

Now fix a slot, and list the views in which step 2 gives it a child. A *Change* is a pair of consecutive firm views in the list that have different entries at the slot. By R1 both headers climb to one root, so this too is a collision. A *stretch* is a run of firm views in the list, ended by a cap that is not firm or by a Change. A stretch has one entry, so the values $w-1$ of its children sum to at most the slot's $\Psi$.

*Step 7: the sum.* Call a needed slot *true′* if it is true, its cap is firm, and the candidate's record is the one that the cap's entry names. Otherwise call it *false′*. Lemma 4 holds for these notions, because true′ implies true. We have two facts.

1. An opened, uncaught slot of a firm cap is true′ unless Twin occurs. This follows from (N0).
2. Unless Twin occurs, a slot of a firm cap is opened if it lies in card 0, or in the first stretch of a parent that is true′ and not missed. Indeed, its slice passes Check on the card's $\omega$ and $nv$ and has the card's header, and R2 gives equation $c$. A leaf in such a stretch is opened too, since a label names one record.

Hence

```math
\sum_{\mathrm{false}'}(w-1)\le\sum_{\mathrm{caught},\,\mathrm{Twin}}(w-1)+\sum_{\mathrm{false}',\,\mathrm{missed},\,\mathrm{Change}}\Psi+\sum_{\text{caps not firm}}(w_{\star}-1).
```

Here every stretch after the first follows a Change or a cap that is not firm. Such a cap pays both for its own slots and for the stretches just after it. Each of these two amounts is at most $\alpha_0D2^{15}$, because a cap that gives a slot a child is not blank. So Rd saw a tree under a top with $S\le 2^{15}$, in which each card's $S$ is at most the size of its parent's slot. No card lies above another of its height, so the sizes at each of the $D$ heights sum to at most $2^{15}$.

Now bound the misses as in Theorem 1 of the page on merging and cutting, and count each event once more, which gives the weights $w$, $1+\Psi\le w$ and $`w_{\star}`$. The finders for Twin, Change and Tag pick their target by weight and pay for Fills. A cap is the current view once and the previous view once for each of its slots. So Twin and Change take three Fills per slot, at weights that sum to at most $`4(N+1)+(w_{\star}-1)/2`$, and Tag takes one per cap. The total is at most $`12(N+1)+3w_{\star}`$. Twin also opens $u$, which gives $r+t+4$, or 44 at the node's $r=8$ and $t=32$. Card 0 is opened by a Fill, at weights that sum to at most $4+\alpha_02^{15}$.

If no event occurs, facts 2 and 1 open every needed spot, from the tops down. We end by steps 5–7 of M, second slices included. A blank cap is not firm, and a selected cap has Fill's witness. ∎

This proof reads the prover's private queries to a classical $G'$ in every replay. A form of it for quantum attackers, which would need a quantum reader for the seven points of R6, is an open problem.

### Safety

**Corollary A+ (safety under caps).** Assume the hypotheses of Theorem M+, L1 and L2, the mechanical checks of Section 11, and that block proofs are complete. On chains that follow these rules from block 0, Theorem A, Lemma 3 of S6 (pruning), S6.2 (restoring from a seed) and S7.2 (used to avoid paying twice) hold as L1 and L2 read them, with the bound of M+ in place of M's.

L1's reading weakens one guarantee: a user who approves a last anchor is promised only the deadline that it implies.

*Proof.* Run the proofs of L1 and L2 with M+ for M and caps for lift proofs. Select each cap that names an octet, at its first stub. Its $q_1$ fixes the list, naming bits and roots. Only group proofs and approval proofs are simulated, so caps are untouched. By V6′, every content has its ports and meets the base's tests Tie and $\varphi$.

R5 gives step (0) of L1, which ties each group to a true root. The cap and the head open the same $d_1$, so they share $ca$. The cap and the group open the same $ca$, so they share $(rt,l)$. V's window then gives $rt=rt_l$ with $lo\le l\le hi$, or else a pad, which no path of the note tree reaches. In an unlifted octet, the anchor check stands for the cap. Any exception is a pair of calls that agree on the 62 bytes of $d_1$ or the 64 of $ca$, which the last search for a collision on 62 bytes finds, as in L1. The term $`2T/W^{*}`$ of M+, at the time of its replays, pays for that search. One naming serves all the groups of an octet, wherever they are listed, because they share $d_1$. For a touched octet, we compare with the calls that the simulator holds from its try.

Lemma 3 of S6 now reads V2′, V8′ and the tests on the window and on $l$. In the freezing game Frz, the guard reads objects as heads, open covers and tops. Its bundle takes L1's data, with $l$ within its life and $e,p$ passing V2′. It goes in full items, and so in no list, and it is unlifted. ∎

The logged design reaches its second stage by an upgrade, which the corollary does not cover. Starting these rules at an upgrade is sketched in Section 8. The base's result for new validators (S6.3), which may take their covers from other blocks, needs two more rules under caps, and we only sketch that it then holds. S6.3 skips V8, but these validators must keep the tests of V8′ that $\mathcal{B}$ rises and that no list holds a label twice, which Theorem M+ asks of its views. And they must test $`hi\le h<lo+\Lambda`$ at the block $h$ of every octet named, and take every other octet as unlifted, tested at its own block.

## 5. The cap's proof system

The cap uses the group proof's masked interactive oracle proof (Section 6 of [the flat ledger's theorems](../systems/flat-ledger-theorems.md), compiled with [a random modulus](../short-proofs/random-modulus-rows.md)). That protocol commits to an array of bits and proves fixed equations about it, which suits the hash calls. The wiring needs more: each child must be folded at a hidden parent's challenges and matched with a hidden slot. We insert nine *side rounds* for this.

### Moving the folds to one point

Suppose first that a fold is linear in a single vector $\mathbf{x}$ of the parent's challenges. Child $i$ has a parent in batch $\iota(i)$, and claims that its native value is $`\Phi_i(\mathbf{x}_{\iota(i)})`$. Add these claims with random weights $\vartheta_i$, and collect the terms by batch:

```math
\sum_i\vartheta_i\Phi_i(\mathbf{x}_{\iota(i)})=\sum_{\iota}\langle\mathbf{x}_{\iota},\nabla_{\iota}\rangle.
```

Here $`\nabla_{\iota}`$ holds the coefficients of the form $\sum\vartheta_i\Phi_i$, summed over the children of batch $\iota$. Now an inner product is the middle coefficient of a product of polynomials. Let $`\hat{\nabla}_{\iota}`$ have the coefficients $`\nabla_{\iota}`$, and let $`\tilde{\mathbf{x}}_{\iota}`$ have the coefficients $`\mathbf{x}_{\iota}`$ in reverse. The prover sends $`Y=\sum_{\iota}\tilde{\mathbf{x}}_{\iota}\hat{\nabla}_{\iota}`$, whose middle coefficient must be the claimed sum. The verifier draws $\sigma$, and what remains to be shown is

```math
Y(\sigma)=\sum_i\vartheta_i\,\tilde{\mathbf{x}}_{\iota(i)}(\sigma)\,\Phi_i(1,\sigma,\sigma^2,\ldots).
```

Every fold is now at the same public point. All that is left of the parent is one public number per batch, which the circuit can pick with a hidden vector of bits. A real fold is linear in each of six vectors, so we take this step six times.

**(ML), the mechanical check on folds.** A fold is $\mathbb{K}$-linear in each of six vectors $\mathbf{x}^1,\ldots,\mathbf{x}^6$ made from the parent's challenges. Three are free apart from a first entry 1, one holds the powers of a challenge, and two hold the Lagrange values at two more. Their lengths are at most 234, 63, 193, 244, 147 and 64. The fold reads no slot number and, within a layout, no parent type, so the slots must share S2's monomials. The fold of a node is the fold of its batch plus a linear form in its values $sw=(nv',\omega',\text{bits of }j')$, and this form is the same for all batches of a layout, whatever their type, depth and challenges.

The lemma on folds in Section 11 reduces (ML) to three properties of the node's tables.

### The array

Equations are linear in *symbols*, which are fixed low-degree polynomials in a committed row. The cap's symbols are the node's gates and the entries of a row, other than those set aside as masks (11 entries, for 44 opened columns). One cell of the array holds a *wide* row, made of 128 bit rows.

The slots of all cards fill a square grid. Child $i$ picks its slot's position with two bit vectors $`\mathbf{u}_i,\mathbf{v}_i`$, one for each coordinate, and its parent's batch with a third, $`\mathbf{f}'_i`$. A card also picks its own batch with $`\mathbf{f}_i`$, and an octet picks its position in the window with $`\mathbf{g}_i,\mathbf{h}_i`$. Each child holds copies $`\overline{nv}_i,\bar{\pi}_i,\overline{ht}_i`$ of its slot's values, so that fixed equations can test them. Write $`\#\mathbf{f}`$ for the number that $\mathbf{f}$ picks. Then

```math
ch_i=(\text{entry},\overline{nv}_i,\bar{\pi}_i,\overline{ht}_i,\#\mathbf{f}'_i,on_i),\qquad sl_{ab}=(en,nv,\pi,ht,\#\mathbf{f}_n,on_n)
```

are what child $i$ expects of its slot, and what the slot of card $n$ at position $(a,b)$ really holds. A card's entry has the tag $on_i$, and $sl$ is 0 at *idle* positions, which hold no slot. Both tuples are linear in symbols. The side rounds will match them by a random sum.

The *static equations*, which do not depend on the cap's challenges, are these.

- The hash calls are correct. The tests of Check$`_0`$, of R1's climbs from the entries and of R5's openings hold, gated by nothing but $on_i$ or the naming bit. The vector $\mathbf{f}$ picks $\Delta_1,lab,\nu,dp,ht,\pi$ from $\mathcal{B}$.
- The top's body meets the equations of a slot, less its four products $nv_cJ'(z_c)$, and R4 holds.
- The tests of order, position, size and height hold, gated by $on_i$. Card 0 is fixed to $(\kappa_0,0)$, live cards come first, and dead cards climb from 0 to a constant.
- Each bit vector has at most one 1, and its parity is $on_i$. For a content, $on_i$ is 1 within $\mathcal{L}$ and 0 past its end, and for $\mathbf{g},\mathbf{h}$ the parity is the naming bit. The vectors $\mathbf{f},\mathbf{f}'$ vanish past the end of $\mathcal{B}$. At a step in $K$, $`\mathbf{f}'_i`$ also vanishes on the other types, which for a card takes one AND.

### The rounds

A hat makes a vector into a polynomial, by its coefficients or, for a vector on a grid, by its values. A tilde does the same but reverses coefficients. A *grid round* is one round of sumcheck. The prover sends a sum of products of hatted vectors, leaving out its value at 0, which the current claim determines. The claim then moves to the challenge.

The *claims* $cl_1,\ldots,cl_4$ are never sent. In rounds 3–10, each field element other than the two ends defined below is sent plus its own committed *pad*. So each claim is an expression in committed values and sent ones.

**Rounds 1 and 2.** As in a group proof, the prover first commits to the Reed–Solomon encoding of the array, which is the proof's *committed oracle*. In round 2 it sends the *residue*, a random combination of the rows modulo a random polynomial, which singles out at most one array. The second challenge gives the weights $\vartheta_i$, which are distinct products of two random elements, and a random vector $\mathbf{m}$ with one entry for each field element of a tuple. Three claims concern the folds, the slots and the anchors of the named octets:

```math
cl_1=\sum\vartheta_i\overline{nv}_i,\qquad cl_2=\sum\vartheta_i\langle\mathbf{m},ch_i\rangle,\qquad cl_3=\sum\vartheta_i\langle\mathbf{m},(rt_i,l_i)\rangle.
```

**Rounds 3 to 8: the folds.** These are the *switch rounds*. Each batch $\iota$ of $\mathcal{B}$ starts with $`\Gamma_{\iota}=1`$. In round $2+k$ the prover sends $`Y_k=\sum_{\iota}\Gamma_{\iota}\tilde{\mathbf{x}}_{\iota}^k\hat{\nabla}_{\iota}`$, where $`\nabla_{\iota}`$ sums $`\vartheta_i\,\partial\Phi_i/\partial\mathbf{x}^k`$ over the children of $\iota$, with the earlier vectors already replaced. The middle coefficient, or on a grid the value at 0, is left out and determined by $cl_1$. On the challenge $\sigma_k$, we set $cl_1:=Y_k(\sigma_k)$, multiply $`\Gamma_{\iota}`$ by $`\tilde{\mathbf{x}}_{\iota}^k(\sigma_k)`$, and replace $\mathbf{x}^k$ by the powers of $\sigma_k$ or the Lagrange values at it. Call the final point $`\mathbf{x}^{*}`$.

**Rounds 3 to 5: the slots.** If every child matches its slot, then $`cl_2=\sum\mathbf{A}_{ab}\langle\mathbf{m},sl_{ab}\rangle`$ for $`\mathbf{A}=\sum\vartheta_i\mathbf{u}_i\otimes\mathbf{v}_i`$. Rounds 3 and 4 also carry two grid rounds for this sum. In round 5 the prover sends the *ends* $E_1,E_2$, the two factors that are left. To hide them, a mask $\eta_1$ is added to $\mathbf{A}$ at one idle position, and a mask $\eta_2$ stands for $\langle\mathbf{m},sl\rangle$ at another.

**Round 8: the anchors.** This round also carries a grid round for $cl_3$, with the message $`\sum\vartheta_i\hat{\mathbf{g}}_i\widehat{\Theta\mathbf{h}_i}`$, where $`\Theta_{ab}=\langle\mathbf{m},(rt,l)\rangle`$ tabulates the window. Six challenges $\chi_1,\ldots,\chi_6$ come with $\sigma_6$, and must not come earlier.

**Rounds 9 to 11: one last sum.** Put $`\Gamma'_i=\langle\mathbf{f}'_i,\Gamma\rangle`$ and $`\Phi_i^{*}=\Phi_i(\mathbf{x}^{*})`$. The latter is public for a content, and linear in $`\mathbf{f}_i`$ and $sw_i$ for a card. Let $\gamma_1,\ldots,\gamma_4$ be the coefficients with which the four masks $\eta_1,\ldots,\eta_4$ enter the ends. Everything still unproved is a sum of products of two linear forms in symbols, so the $\chi$ combine it into one claim:

```math
cl_4=cl_1+\sum_{\mathrm{contents}}\vartheta_i\Phi_i^{*}\Gamma'_i+\chi_1(E_1+\gamma_1\eta_1)+\chi_2cl_3+\sum_c\chi_{2+c}J^c(\xi_4).
```

This is claimed to be the sum of the products of the following pairs, with hats and claims read at the challenges of their rounds: $`(\vartheta_i\Phi_i^{*},\Gamma'_i)`$ for the cards, $`\chi_1(\vartheta_i\hat{\mathbf{u}}_i,\hat{\mathbf{v}}_i)`$ for $E_1$, $`\chi_2(\vartheta_i\hat{\mathbf{g}}_i,\widehat{\Theta\mathbf{h}_i})`$ for the anchors, $`\chi_{2+c}(nv_{0,c},J'(z_c))`$ for the top's four equations, and the masks $(\eta_3,0)$ and $(0,\eta_4)$. Rounds 9 and 10 are its grid rounds, and round 11 sends its ends $E_3,E_4$.

**Rounds 12 to 16.** The challenge of round 11 is the group proof's $\lambda$, which weights the equations, and the rest runs as there. Beside the static equations, it proves some *late equations*: the last $cl_2$ is $E_1E_2$, the last $cl_4$ is $E_3E_4$, the ends $E_2,E_3,E_4$ are true, and R6's equation holds. These too are linear in symbols, with weights and targets taken from the challenges and the values sent.

### Soundness and zero knowledge

Write $q=|\mathbb{K}|$. The field has characteristic 2, so signs do not matter.

**Lemma B1 (knowledge).** Assume (ML) and (Rw), and let the batches have one layout. Then the cap has property (K), with a witness that is a function of the committed oracle, the first challenge $\rho_1$ and the residue, and that meets R6's equation at the posted points. Fill is *right*, and returns this witness, if at most $\bar{e}$ of its columns differ from the candidate's. The error is $3/q$ in round 2 and at most $486/q$ in each of rounds 3–10, with $1/q$ more in round 8. Rounds 1 and 11–15 have at most the errors that S10 lists for rounds 1 and 2–6 of the group proof. Round 16 has error $\mathrm{cov}(A-1)$, the largest probability that all the cap's opened columns fall in a given set of $A-1$, where $A=9{,}493$ is the group proof's agreement (S10).

These errors use two conditions of (Rw): the grids of rounds 3–10 have sides of at most 244 points, and the table and the grids of rounds 12–14 keep to the sizes of Lemma Sz in [the supplement on hiding](logged-design-hiding-proofs.md). Section 8 sketches the case of two layouts.

*Proof.* By Theorem 1 of the page on random moduli, the committed oracle, the first challenge and the residue determine at most one array. Theorem 2 there decodes it, provided that the remaining rounds are sound for a fixed array. The key points come after the array, in $q_3$, but the decoder does not read them, and the bad set of each later round may depend on all that precedes it. Only a late equation reads them, and it is first charged at $\lambda$. So fix an array.

A false static or late equation leaves the group proof's sum nonconstant in $\lambda$, whose entries are distinct monomials drawn after all the weights (S2.1). The rest of the argument for Theorem L of the flat ledger reads only degrees, so it also covers the wide cell. The static equations give R1 and R4, V7′ gives the kinds, and R6 is a late equation.

So let the static equations hold while R2, R3 or R5 fails, and strip the pads from the messages. If $ch_i$ equals its slot's $sl$, then liveness, entry, batch and copies all agree, and $on_i=0$ forces $ch_i=0$. Hence one of four things is wrong. Some $ch_i$ is not $on_i$ times the $sl$ that it picks, or some $`\overline{nv}_i`$ is not the fold at the challenges that $`\mathbf{f}'_i`$ picks, or some $(rt_i,l_i)$ differs from the window's entry, or one of the top's products is false. (A live child that picks an idle position is of the first sort, since its $on_i=1$ meets 0 or $\eta_2$, neither of which depends on $\mathbf{m}$.)

The first three make $cl_2$, $cl_1$ or $cl_3$ false, unless the second challenge is a zero of a cubic. A false claim makes the completed polynomial differ from the true one, where in the switch rounds we use (ML). So the next claim is false, except at up to $2\cdot 244-2$ challenges. A false last $cl_2$ breaks a late equation or makes $E_1$ false. So in round 8, given the other challenges of that round, the errors are not all 0, and their combination is a nonzero affine form in the independent $\chi$. It vanishes with probability at most $1/q$. Otherwise $cl_4$ is false, then its last value, and then a late equation. ∎

The group proof is zero-knowledge on *plain* challenges, a large set to which honest provers keep by their choice of nonces. Property (Z1) says that the messages and opened columns can be sampled from the statement, ports and challenges alone.

**Lemma B2 (zero knowledge).** Assume (ML) and (Rw), with two idle positions in each masked grid. Call challenges plain only if also $\gamma_1,\ldots,\gamma_4\ne 0$, and count the key points as ports. Then (Z1) and completeness hold on plain challenges, for witnesses whose live cards come first and whose dead cards are 0, and for a prover that draws the entries under the pads and under $\eta_1,\ldots,\eta_4$ uniformly.

*Proof.* On a true witness, take the ends in order. The end $E_k$ is $\gamma_k\eta_k$ plus terms that read no $\eta_j$ with $j\ge k$ and no pad, and every other value sent in the side rounds is its own pad plus terms that read no pad. So the map from masks and pads to these messages is a bijection, and the messages are uniform. Given them, the targets are fixed, and by (ML) all equations hold. The rest of the simulation is the group proof's (S2): steps (i)–(vii) in Section 6 of the flat ledger's theorems, and in place of step (viii) Lemma 4 of the page on random moduli, for the residue and the quotient of the response. These use only fresh masks, and they treat the bit rows of the wide cell like any others that belong to a cell. ∎

### Parameters

The sixteen rounds take 19 grinding bits, then 18 nine times, and then 13, 18, 17, 21, 21 and 16. The cap opens 44 columns, and $\bar{e}=1{,}400$. Its size depends only on its shape. For 910 contents, [the prototype's caps](../../code/zero-knowledge/masked-merge-tree/cap/sizes.out) have 43 thousand rows and a body of 202 kB with room for 401 cards, or 53 thousand rows and 222 kB with room for 607. For 16 contents they have 13 thousand rows and 145 kB, most of it for the top's body. The block proof covers the cap's body, so it does not go on chain.

## 6. Hiding

Return to the sixteen payments, and let an attacker name two ways of assigning them to the sixteen slots. Honest mergers build one of the two trees, and an honest block prover caps it. We show that the block does not tell the attacker which they built.

### The game

The attacker $\mathcal{Z}$ queries the oracles and plays everyone but the *carriers*, the honest mergers and block provers, whose queries it does not see. A carrier's node is marked *closed* or *open* when it is made, and a closed node is only ever an input to closed nodes and caps. A batch is closed if its roots have not been shown and each position holds a closed node or is idle. The carriers' other batches are open, and $\mathcal{Z}$ may be their keeper. Its own batches are *foreign*.

Carriers keep three rules.

- They fill an idle position to look like a used one: with $H$ of two uniform 64-byte strings in round 1, and with one such string in later rounds.
- A merger takes only one answer from its keeper in each round.
- Each cap or closed node draws 32 fresh bytes, uniform and secret. Its seed is $G$ of these bytes, its type, the prover's build, its inputs and its statement $x$ (for a node, its pattern and position). Disjoint blocks of the expanded seed give $ke$, the $em_i$, all 32-byte keys, and the salts, masks and pads.

The game has a hidden bit. To make a challenge, $\mathcal{Z}$ gives $\mathcal{L}$, $\mathcal{B}$, a closed top $\kappa_0$, a window and naming bits, and two covers that pass and fit one shape. It names closed batches by reference and pattern, since it does not know their roots. The carriers build the cover that the bit picks, and prove it in that shape. $\mathcal{Z}$ receives the block, and may receive the cap's body too. The two covers must agree in whatever a cap does not hide:

- They have the same heads and slips.
- They have the same foreign and open batches, where a batch into which closed nodes post is identified by its session with the keeper. No open node's position or inputs depend on the bit.
- Their closed batches agree in their patterns, their repeats and any refusals.

Nor may the bit show in the carriers' dealings with keepers. They post at the same positions for both covers, with one order of posts and awaited answers. They refuse to go on if any answer is missing or fails its Merkle path or V7′, even at an idle position. Otherwise a keeper could learn whether a position is in use by spoiling its answer.

$\mathcal{Z}$ may make any number of challenges on the one bit, and it never corrupts a carrier, even afterward. A closed node whose position or inputs depend on the bit is used again only in later challenges, by the cover for the same value of the bit.

As in the base, $\mathsf{prf}$ is the advantage against $H$ as a pseudorandom function under up to $T$ uniform 32-byte prefixes.

**Theorem H (hiding).** Assume the conclusion of Lemma B2, that nodes are complete, that block proofs are S4's, and that every key enters $H$ as a prefix. Let $T$ bound the work of $\mathcal{Z}$ and the carriers together. Then a classical $\mathcal{Z}$ distinguishes the two values of the bit with advantage at most

```math
2\big((D+6)\,\mathsf{prf}+T^22^{-250}\big),
```

where $\mathsf{prf}$ is taken at time $3T$.

*Proof.* We move each of the two worlds to a game that does not read the bit. A closed node may lie under several nodes and caps, so steps 2 and 3 treat all the carriers' caps at once, and step 4 takes all closed nodes of one height together.

1. Replace the expanded seeds by uniform strings.
2. By Lemma B2, simulate the cap from $x$, $ce$, $tg$ and the key points, as S8 simulates a leaf. End the game at a *stale* first digest, one that repeats or was queried before.
3. Now the slope $em_i$ is used only in the search for a key point. Search with uniform values $ey$ instead, on the true $G'$, until the 17 bits vanish. One point of a random line is uniform, so $\mathcal{Z}$ can notice only by making a key query at a second point of the line. That query gives $ke$, and we can recognize it by testing against $tg$, as Rd does. But $ke$ is now used only as a prefix of $H$. So one $\mathsf{prf}$ term, at time $3T$, pays both for ending the game there and for making $ce$ and $tg$ uniform.
4. A block proof is a function of the heads and the simulated body, so now only closed nodes read a closed node's body, and by R2 they are higher than it. So nothing reads the bodies at height $D$. Their $key_0$ and $key_1$ then occur only in $H(hd)$ and the $dg_i$, which become uniform. Now nothing reads the bodies at height $D-1$, and we go down in this way, height by height. In the end every closed node looks like an idle position.

Step 1 takes two $\mathsf{prf}$ terms. Step 2 takes one for the salts and two for stale digests, which we bound as in the proof of Theorem A. Step 3 takes one, and step 4 takes $D$. The term in $T^2$ pays for guessed and repeated values. ∎

The proof uses neither soundness nor Theorem B. But it shows that a block prover must not hire out the search for key points. A single failed try gives away $ke$, and whoever also gets the cap's body can decrypt the wiring.

### What Theorem H leaves open

The two covers have the same slips, so the theorem says nothing about anchors. Theorem L3 shows that a lift proof hides them, by hybrids much like ours, and we expect that the two arguments combine.

Call a payment *protected* if its plan and its prover's randomness stay secret, its slip reaches only honest code, and it is never unlifted, even in an orphaned block. Some honest nodes and caps, made on secret randomness, are marked as protected too. Suppose that every node above something protected is honest, even if that child is later cut, and so is every cap that holds or names it. Suppose also that the observer gets no card, entry, header or body of a protected node or of a node above one.

**Conjecture (anchors and wiring together).** Assume (Z1), the conclusion of Lemma B2, and that $H$ is pseudorandom under a secret prefix. Let two runs differ only in the anchors of protected payments, and in the inputs and arrows of protected nodes and caps. Match their payments and batches by symbol, as Theorem B's ideal world does, rather than by their bytes. So matched, let the runs agree in cores (apart from the 16-byte field), $e$ and $p$, lists, tops, windows, naming bits, shapes and patterns. Let them also agree in which payments and batches repeat, what is lent to outside provers, the outcome of every test, and what the observer is handed at what time. Then the observer cannot tell the runs apart.

One malicious holder defeats this. And even among honest holders, exact sizes and repeated batches can show that a tree was cut.

The base's Theorem B, itself a sketch, asks for more: that the attacker's whole view can be simulated from a listed leak. Here is how we would extend it. Its ideal world leaks the history of each published merge, and that history would now stop at a cap. A cap would leak its statement and shape, the patterns of its batches, and the open nodes in those batches with their inputs. A protected payment would leak $e$ and $p$ in place of its anchor. The hybrids of Theorem H would join those of S8, and M+ would replace M.

We leave this open, because the ideal world must also match every way in which a real carrier can stop. For example, a keeper's bad answer stops a real merge, and unless the ideal merge stops too, the two worlds differ. Sections I.1 and I.2 of [the page on Theorem B's last step](privacy-theorem-last-step.md) give the model that an extension would have to meet. Hiding from a later quantum reader (S7.5) is open as well.

## 7. The bound in bits

Theorem M+ doubles the time of every replay, because the key reader may have to try a key for each query that the attacker made. That costs about half a bit, and it is pessimistic. An attacker that spends its time on key queries has less left for the queries to $G$, which are the ones that we charge. Even at two units per trial, the worst case is that it spends a quarter of its time on key queries. Then it makes 3/4 as many charged queries and each replay is 3/2 as long, for a factor of only 9/8.

**Lemma T (the key reader's time).** Take the hypotheses of Theorem M+. Let $T\ge 2^{70}$ bound all work but Rd's trials, which cost two units per key query. Let every round have $b_i\le 28$, as ours do, or else take $T\ge 2^{b_i+42}$. Then M+ holds with the replays in its charges taken at time $9T/8$, and with the maximum multiplied by $T(1+2^{-19})$ in place of $T$. The terms in $`N^{*}T`$ and $`2T/W^{*}`$ are taken at time $3T$.

*Proof.* Let a run make $Q$ queries to $G$, $Q_e$ key queries, and $Q'$ queries for block proofs. Then $Q+Q_e+Q'\le T$, and with Rd the run takes time $tm\le T+2Q_e$. Put $`\theta=\max\big(1,8\,tm/(9T)\big)<3`$, and let $\bar{\beta}$ be the maximum in M+ at time $9T/8$.

Lemma 3 of [the page on merging and cutting](../recursion/merging-cutting-proofs.md), at cost $tm$, lets us charge the replays at the time of the main run. So query $m$ pays $1_m\beta_m\theta$, where $1_m$ indicates that its $b_m$ grinding bits vanish, and its charge $\beta_m\le\bar{\beta}2^{b_m}$ is fixed by the past. The attacker may choose $\theta$ after seeing how lucky it has been, so we must bound its luck, $Z=\sum\beta_m(1_m-2^{-b_m})$. The terms are orthogonal, so $\mathbb{E}Z^2\le T\bar{\beta}^22^{28}$.

Put $y=(Q+Q_e)/T$. Then $Q(T+2Q_e)/T^2$ is at most $y$ if $`y<1/2`$, and otherwise at most $(1+2y)^2/8\le 9y/8$. Hence $Q\theta+Q'\le T$, and the mean total is at most $`\bar{\beta}T+3\,\mathbb{E}|Z|\le\bar{\beta}T(1+2^{-19})`$. Theorem A's finder for collisions of 32-byte names does not run Rd, so its term is unchanged. ∎

The table gives the $\log_2T$ at which the bound on supply integrity reaches 1/2, and in parentheses $2^{-20}$, rounded down. Its columns are the base's readings of the hashes. The *capped* reading, whose name has nothing to do with our cap, prices collisions at $2^{240}$ for all wide digests. At *full widths* they cost $2^{240}$, $2^{248}$ and $2^{255.5}$ for 60, 62 and 64 bytes. A *bridged* figure also pays for building the oracles from BLAKE2b, in the weakly ideal cipher model of Theorem S5.2, where a replay takes time $4T$.

| Setting | Capped | Full widths | Capped and bridged |
| --- | --: | --: | --: |
| The base (S10) | 111.1 (101.4) | 116.4 (104.9) | 110.1 (100.4) |
| **Theorem M+** | **111.1** (101.5) | 116.1 (104.4) | 110.1 (100.5) |
| Lemma T | 111.5 (101.9) | 116.6 (104.7) | 110.6 (101.0) |
| M+, after the base's merge proofs (sketch, Section 8) | 110.6 (100.9) | 115.9 (104.4) | – |
| Lemma T, with small forms (sketch, Section 9) | 111.2 (101.6) | 116.6 (104.6) | 110.3 (100.7) |
| The same, with eight sums (sketch, Section 9) | 112.5 (102.9) | 118.0 (104.9) | 111.6 (102.0) |

Caps keep up with the base because batches grind more (V7′). Except in the fourth row, their figures need a chain that never admitted the base's four-slot nodes. With trials at two units and without Lemma T, the 111.1 would be 110.9.

The two rows for M+ come from [cap_bits_knapsack.py](../../code/zero-knowledge/masked-merge-tree/cap_bits_knapsack.py). In the three rows that use Lemma T, we take the lower figure from [cap_bits.py](../../code/zero-knowledge/masked-merge-tree/cap_bits.py) and [cap_bits_sampled.py](../../code/zero-knowledge/masked-merge-tree/cap_bits_sampled.py). Each script looks for the worst batch in its own sample of slot sizes, and they agree within 0.4 bit.

**The bridge (sketch).** The bridged figures for caps need Theorem S5.2 to cover runs with Rd, which reads the oracle's log. Make each key query a single BLAKE2b call with the reserved first byte 63. Key queries then go to an oracle of their own, which is logged as the block proofs' is. A replay takes time $4T+2Q_e$, and by the argument of Lemma T this costs no more than $4T$.

## 8. Operations and incentives

### Merging and cutting

Strangers can still do what the base allows: *join* two objects side by side, *unite* two cuts of one tree, merge, cut and close. An object *passes* as in S6, now with V7′, R1, R2 and its slips, which must open to anchors within their life.

**Proposition S6.1 under caps (sketch).** Assume (ML), (Rw) and (It), and that nodes and block proofs are complete. Except with probability $T2^{-180}+T/W+T^22^{-256}$, passing objects behave as follows.

- (a) They can be joined or united if their bundles pass together, equal ones counted once, and if each shared $(q_1,j)$ has the same $lab$, $\omega$ and $nv$. Keep one arrow per child, and drop the cards and batches that this empties.
- (b) Up to four tops of admitted kinds can be merged in a batch of depth 0, with nobody's help, if their heights are below 8 and their sizes sum to at most $2^{15}$, where a content takes 8 and a node $\mathrm{up}(S')$.
- (c) One can drop whole bundles, with the subtrees that hold only these and with emptied cards and batches. The rest passes at any tip of the branch where the remaining bundles together pass V1–V4, (Tr) and their slips, on unchanged statements.
- (d) Take an object with its memos and signatures, and lists of its items that fit. If these meet V10 as in S6.1(d), and V10′, it can be closed into a block. If its top has depth 0, or (b) can give it such a top, and a shape fits, it goes under a cap. Otherwise it goes as an open cover. The block's test $pool\ge 0$ fails only with Theorem A's probability $\varepsilon_0$.
- (e) None of this changes a transaction id or a $wid$.

*Proof sketch.* Two headers at one position agree, unless they collide. No hash reads an arrow, so arrows can be dropped freely. And a passing object is a witness for the cap, whose window can span the life of an anchor. The first term pays for a line on which all $2^{24}-1$ tries fail, which has probability $\mathrm{e}^{-128}$. ∎

Under a cap, a cut slot leaves no bytes on chain. In the base, a full block of half-cut trees keeps [about 1,000 bytes](../../code/systems/logged-design/bytes/tables.py) per payment, against 902. But a slot that is sized for a node cannot take a content. So a late payment needs new nodes above it, at [about 0.3 s](../../code/zero-knowledge/masked-merge-tree/cap_tree_bytes.py) per level, or else it shows as a full item.

A malicious merger can deny hiding in our design by declaring inflated heights. A top of height 8 fits no slot. One of height 7 fits only a slot of a cap's top, so four such tops fill a cap and 32 fill all of a block's caps. Their payments can still be mined, under open covers.

Whether the base's results on liveness and on relayed trees (S6.5 and S6.6) carry over is open. Peers would have to serve slips along with payments, and whether a tree fits a shape is not a function of its number of payments.

### Upgrades

**Starting at an upgrade (sketch).** Lemma S6.4 does not let an upgrade change ports or the validator's rules. Suppose that the chain fixed a wider rule at genesis, and reserved our new hash tags and the first byte 63. Suppose also that signing devices accept the new lengths of fields. Then a branch of the second stage may begin the rules of Section 3, under the conditions on anchors sketched after L1. Items from before and after the upgrade have disjoint types, so M+ takes one maximum over both. Theorem A, Lemma 3 of S6 and S6.1–S6.3 then carry over. If the chain admitted the base's four-slot nodes before the upgrade, then those nodes, which grind less, are charged for the longer replays too. In that case M+ gives 110.6 bits, and Lemma T brings this back to 111.0.

**Two layouts (sketch).** Nodes for the capacities $K=128$ and 256 share one layout, and $K=512$ needs a wider one. A cap over both layouts would need padded vectors, two more rows of ANDs per card, and a shape for each layout of its top. Changing the layout at an upgrade avoids this.

### Nobody has to make a cap

Covers earn nothing. A block prover that posts open covers saves 3–5 core-seconds, and the chain keeps 0.2–0.7 kB for each card: 176 bytes for $\omega$, the native values, $key_0$ and $dg_1$, and up to 512 for the path, which cards of one batch share. One could burn a fee per open card, but then a stranger's long chain of nodes becomes a tax on the block prover. And even a block prover that makes caps chooses their tops, keys and pads, the order of payments and their split among caps, so it has room to signal what it saw.

To leave mergers in doubt whether their work was used, a block could list unused batches, on a timer or for pay. That lies outside Theorem H and the rules V8′ and V10′.

Finally, closed nodes must reach the block prover privately, which needs a relay rule of its own. The logged design's [relay rule](../wallets/pool-relay-flooding.md) by default passes on no stranger's merge. We study [relaying merged proofs](../wallets/merged-proof-relay.md) for other designs.

## 9. Small blocks, and eight sums

A cap's stub and key points take about 1.3 kB, and checking the cap enlarges the block proof. A full block hardly notices, but in a block of 16 each payment costs about 160 bytes more. This section sketches some *small forms* that bring that down to about 50, and then an independent way to sharpen the bound. Each needs mechanical checks of its own.

### Small forms (sketch)

**Three changes to the cap.** First, let a shape also bound the size $S_0$ and the height $ht_0$ of the top, and let V test both. Then $`\Psi_{\star}=2\,ht_0\,\alpha_0S_0`$ replaces $`w_{\star}-1`$, so a small cap weighs less and can grind less. Second, put the masked ends $E_2$ and $E_3$ into the queries $q_5$ and $`q_{11}`$. Each of the cap's two products then has a public factor, and its Check fits a node's slot. Third, a node need not hash $\omega$, since the bad sets can read S2's message $P'$, which determines it.

**One side round.** With few batches, V can afford to fold each child at every possible parent, and the switch rounds are not needed. Allow at most 4 batches over contents and 8 over nodes, a mixed batch counting as both, with $N\le 111$. The extra folds count in V10′. Static equations now tie the copies to their slots, and R5 climbs four levels of a Merkle tree over the window. This needs $lo$ to be a multiple of 16, and octets with older anchors go unlifted.

One padded polynomial then serves for the claim $`cl_2+\sum\chi_{2+c}J^c(\xi_4)`$, and a query with no digest posts one end. All claims are fixed before $\chi$ is drawn, and the errors are $3/q$ and $(8N+18)/q$. The stub shrinks from 16 digests to 8.

**A node above the cap (M++).** The base shrinks its block proof by putting a one-slot node above the tree, because that node is cheap to check. We can put one above a cap. This node has a type for each shape, carries its header and $\omega$ in its queries, is always a top and is never cut. V6′ adds the node and one head item, which opens $ce$ and $tg$ so that Rd can still read them without rewinding. Such caps never enter a block proof directly, and other caps never enter a slot.

The cap's body now comes from a Read at the node, and a Fill on top of that would nest replays three deep. So we recover the cap's witness by Read as well. The cap's second challenge includes a point, and $q_3$ posts an evaluation $`\omega_{\star}`$ of all its hash inputs and one uniform mask. Honest provers keep to points that give the mask a nonzero weight, so the argument for Theorem H is unchanged.

In the proof of M+, such a cap is treated as a slot of weight $`w_{\star}=(1+\alpha_{\star})(1+\Psi_{\star})`$, and the slot above it has $`\Psi=w_{\star}-1`$. The cap is firm if it is true and not missed, its ports are the candidate's, some line has a true posted point and a second true query, and Tag does not occur. Each failure pays for $`\Psi_{\star}`$. We take $`\alpha_{\star}=0.3`$ and 42 columns, with $(S_0,ht_0,N)$ up to $(2^{11},5,128)$ or $(2^{12},6,256)$. The resulting charges and grinding bits are in [cap_bits.py](../../code/zero-knowledge/masked-merge-tree/cap_bits.py).

### Eight sums (sketch)

Read needs many draws because each draw gives it only one field element. So split $\omega$ into eight partial sums, each over 8 of the witness's 64 rows, and run Read with $k_1=8$. Theorem S2.3 still holds, and so does Lemma 4 of the page on merging and cutting, which analyzes Read. There the evaluation point moves in a chosen direction, and each draw votes for the rate at which $\omega$ changes. The votes now lie in $\mathbb{K}^8$. Two false votes still agree for at most one starting point in that direction, and decoding goes coordinate by coordinate.

Read then needs [about a sixth as many draws](../../code/zero-knowledge/masked-merge-tree/eight_sums_draws.py). With a few more grinding bits in some rounds, this gains a bit in the bound. Or it can save [61–85%](../../code/zero-knowledge/masked-merge-tree/cap_tree_bytes.py) of a batch's grinding, at the same 111 bits. Entries and $ce$ grow by 112 bytes per card, which [costs](../../code/zero-knowledge/masked-merge-tree/small_form_bytes.py) under a byte per payment on chain at 910, and about 6 near 75.

## 10. Price

We compute bytes from [a model of the base's blocks](../../code/shared/logged-design). Its block proofs are fitted to 445 measured lengths, which the model meets within 0.23 kB in root mean square and 1 kB at worst. It meets [the prototype's block proofs over caps](../../code/zero-knowledge/masked-merge-tree/cap/block.out) within 0.6 kB. The hash calls that check a cap come from [a formula](../../code/zero-knowledge/masked-merge-tree/cap_size.py) that matches the prototype's proofs exactly. A bundle takes one more byte under a cap, since $d_1$ gains two and the core loses one with the anchor. Memos are left out throughout, and the figures for caps include proving the anchors.

### Bytes

The base logs 30 bytes per node and 513 per batch of nodes that share roots. Under a cap, a batch takes 544 bytes and a node takes none. In a full block, that saving roughly pays for the cap. Here are the on-chain bytes per payment, by how many payments each merger takes ([cap_rows.py](../../code/zero-knowledge/masked-merge-tree/cap_rows.py), and [cap_tree_bytes.py](../../code/zero-knowledge/masked-merge-tree/cap_tree_bytes.py) for the last row).

| Each merger takes | Batches at 910 | Base at 910 | Cap at 910 | Base near 75 | Cap near 75 |
| --- | --: | --: | --: | --: | --: |
| The whole block | 5 | 902 | 895 | 1,233 | 1,264 |
| 64 | 46 | 925 | 919 | 1,246 | 1,278 |
| 16 | 117 | 965 | 962 | 1,288 | 1,322 |
| 4 | 232 | 1,030 | 1,031 | 1,355 | 1,394 |
| No two nodes share a batch | 304 | 1,071 | 1,074 | – | – |

The last two columns are means over blocks of 63–87 payments, so the base's 1,233 is above its 1,230 at exactly 75. The table also gives each block a shape cut to its size. If one large shape must serve all blocks, a cap adds 44–58 bytes near 75, in place of 31–39. In a block of 16 with one merger, a payment takes 2,539 bytes under a cap, against the base's 2,380, and near that size the large shape adds 267–325.

The small forms [do better](../../code/zero-knowledge/masked-merge-tree/small_form_bytes.py), by a model of their circuits that is calibrated on the prototype. With one merger they add about 51 bytes per payment near 16, 24 near 30 and 9 near 75, though still 209 near 5. But a single merger could instead merge afresh and lift the anchors, for 12 bytes at 75. With mergers of sixteen, where there is a tree to hide, there are too many batches for one side round, and the small forms add 18 near 75. These figures take four shapes, for up to 32, 150, 384 and 1,024 contents. With all their forms, the shapes make 11 types of cap and 5 of node, and a faulty table in any of them could let an attacker create value.

Our caps open 44 columns, or 42 in the three smaller shapes of the small forms. At 40 columns, as in a group proof, the 111 bits would stand. But in the fifth row of Section 7's table, the large cap's last round would lower the capped figure at $2^{-20}$ from 101.6 to 99.4, and those at full widths from 116.6 (104.6) to 114.7 (99.8). With 48 columns, and 12 masked entries, the bounds are unchanged, as are the bytes at 910 and under a one-slot node. A small cap with no node above it would cost a payment 3–4 bytes more near 75 than at 42 columns, and 13–33 more near 16.

### Work, and two simpler ways

A block prover that holds every payment's proof needs no cap to keep the mergers' trees off chain. It can prove the payments directly, or merge them afresh in a tree that depends only on the list. At 910 payments, the choices compare as follows.

| The block prover | Bytes per payment | Its core-seconds | The chain shows |
| --- | --: | --: | --- |
| Uses the mergers' trees, as in the base | 902–1,071 | 4.1 | The tree and the anchors |
| Uses them under a cap | 895–1,074 | 6.9–9.0 | The list and the batches (Section 2) |
| Merges afresh, and lifts the anchors | 904 | 82 | The list |
| Proves the payments directly | 946 | 42 | The list and the anchors |

The third row adds the lift's [2 bytes](../../code/sets/anchor-lifting/lift_price.py) to the base's 902. The times in the table are for a Xeon 8488C. Those without a cap are [the times of the design's prototype](../../code/systems/logged-design/chain/run_times.out), and leave out the proof for the anchors. [The cap itself](../../code/zero-knowledge/masked-merge-tree/cap/times.out) takes 2.9 core-seconds at 5 batches and 4.9 at 304. All but 0.5 of that goes to the switch rounds. The second row [adds](../../code/zero-knowledge/masked-merge-tree/cap_tree_bytes.py) the base's 4.1 for the block proof, in which the cap's Check, of 1,775 calls, stands where a top's 1,901 stood. The second and third rows leave out one more call in each head, which adds 8% to the block proof's hash calls (Section 7 of the anchor-lifting page). On a single thread, our prototype [closes](../../code/zero-knowledge/masked-merge-tree/cap/block_times.out) the block proof over a cap and 910 such heads in 2.7–3.3 seconds.

The times in the first two rows are for a block prover that is handed one finished tree. Mergers that take 64, 16 or 4 payments leave 15, 57 or 228 tops, and merging these into one takes the last 5, 19 or 76 of the tree's 304 nodes. At the mean of 0.26 core-second per node, this adds 1.3, 4.9 or 20 core-seconds, for the block prover or for a further merger.

So the cap's advantage is in time. Direct proofs are smaller once a block lists about 90 batches, and the cap's best figure, 895, is for a single merger, who could have built the tree from the list anyway. The cap is for a block prover who wants to use the work of many mergers. If they finish the tree, it spends 7–9 core-seconds, in place of 42 for direct proofs or 82 for merging afresh.

[Sorted covers](logged-design-hiding-proofs.md#3-sorted-covers) share out the merging more simply, with V unchanged, no new circuit and no private relay. If workers and block provers all follow a fixed rule, then under the conditions of Theorem T there the cover depends only on the chain and the list, even against those who held the proofs. In simulation, with sixteen workers, one fee band and the anchors shown, a payment takes 935–939 bytes, against 919 and 962 under a cap for mergers of 64 and 16. What the cap keeps is that mergers group payments as they like, and that a cut slot leaves no bytes.

The mergers grind more. A node alone in its batch takes 6 million tries, against 1.5 million in the base, but a large batch shares the cost. For the five rows of the first table, [we compute](../../code/zero-knowledge/masked-merge-tree/cap_tree_bytes.py) −2, 2, 12, 24 and 32 extra core-seconds per full block, at the [43 million tries per second](../../code/zero-knowledge/masked-merge-tree/grind_rate.sh) of one core of a Xeon 8375C.

A validator still makes about one fold per payment. But it can no longer make them ahead of time, since $`\mathbf{x}^{*}`$ comes with the cap. They take 0.33–0.40 core-second after a full block arrives. In all the prototype's blocks, from 16 to 910 payments, [the validator's work](../../code/zero-knowledge/masked-merge-tree/cap/block_times.out) on the cap's public values stays within the time that V10′ counts.

## 11. Assumptions, tests and related work

### The five mechanical checks

We take correct circuits as a hypothesis, and here we say exactly what an implementation has to check. (ML) is in Section 5. Like it, the other four are finite statements about the tables of the types of Section 3. They must hold for every admitted shape and capacity, for all statements and records that pass V's tests of format, type, size and range, and for all challenges that V accepts. Together they are line 9 of the list of assumptions, read on these types.

We borrow some terms. S2 defines *hash-linear* tests, which are those that a slot can express, the condition (Al) on group proofs, and what it is to *fit* a layout and for gates to *hold* a permutation. S4 defines *thin* and *stacked* item types, their *depth* in products, and when a list of items *fits* a block proof. Its (EQ) says that an item's constraints hold exactly for passing bodies, and (Bind) that the item's public values are fixed by the bytes hashed at step 0.

**(Rw), the cap's constraints.** They have the following form.

- The array is as in Section 6 of the flat ledger's theorems, with the edits of Lemma S2.1 and the group proof's row length and sample (S2, S10), apart from the wide cell and the late equations. Each bit row, including the 128 of the wide cell, has one position and one multiplier.
- Symbols have degree at most 4 and read no masked entry. A row has room for the masked entries beside all those that are read.
- Static and late equations take distinct nonconstant monomials $\lambda$ of degree at most 8. Relations that are joined in one equation take weights that are independent over the field of their values.
- The table and the grids of rounds 12–14 keep to the sizes of Lemma Sz, which give S10's errors. Those of rounds 3–10 have sides of at most 244 points, with 0 among them. Each masked grid has two idle positions.
- Each pad, and each of $\eta_1,\ldots,\eta_4$, is a fixed linear form onto $\mathbb{K}$, in entries of its own that no static equation reads.
- All bit vectors, $ch_i$, $`sl_{ab}`$, $sw_i$, $(rt_i,l_i)$, $ke$, $em_i$ and the top's $`nv_{0,c}`$, $J^c(\xi_4)$ and $J'(z_c)$ are linear in symbols. The weights are fixed by the type, by $x$, and by the challenges and labels that V derives from $x$. One letter is one value wherever it is read, and V's weights and targets for the late equations are those of Section 5.

They also mean what they should. A fixed program reads cards, arrows and a body off an array, taking $\kappa_n$ to be the batch that $`\mathbf{f}_n`$ picks, and the arrow of child $i$ to be the position that $`\mathbf{u}_i,\mathbf{v}_i`$ pick. In every array that meets the static equations:

- The $on_n$ are bits, $on_0=1$, and R1 and R4 hold. The body passes Check$`_0`$ on $(\kappa_0,0,\omega_0)$.
- The $d_1$ of each named octet opens to $ca$, and $ca$ opens to $(rt_i,l_i)$.
- The bit vectors have the weights, parities and zeros of Section 5. For a live card, $`\mathbf{f}_n`$ picks all its batch's values from a single batch of $\mathcal{B}$.
- Each slot $(n,c)$ has one position, where $sl$ holds the $en_c$ of the header that climbs, and the card's own $`nv_{n,c}`$, $\pi_c$, $ht$, $`\#\mathbf{f}_n`$ and $on_n$. At idle positions, $sl$ is 0.
- Each child's entry is its own, and the child meets R2's tests of size and height on its copies $`\bar{\pi}_i,\overline{ht}_i`$.

Conversely, take any witness of R1–R5 that fits the shape, with live cards first and dead cards 0. For all values of the pads, masks and masked entries, a fixed program extends it to an array that meets the static equations, with true bit vectors and copies, and with $ch_i=0$ where $on_i=0$.

**(It), the cap as an item.** Each type of cap has a thin item type, of depth at most 4, whose tests are the cap's Check. These include the products $E_1E_2$ and $E_3E_4$, and they hash $ce$ and $tg$ whole under the first digest. The item type meets (EQ) and (Bind): step 0 hashes, as bytes, every value that V computes for the item from $x$, key points, challenges and folds, or else data that fix that value with no query to $G$. A list of this item alone fits.

**(Fo), the four-slot node.**

- The node's gates hold the permutation of $H$, and one of them multiplies two further entries.
- For every kind that a slot admits, Check and $\varphi$ are hash-linear on these gates, and groups meet (Al). The kinds are the void statement, contents in the form of the anchor-lifting page, and our four-slot nodes at every depth. For each node type they fit one layout with one table $U$, at the sizes of S2's instance and packed on a basis as there.
- For a four-slot node, Check includes the keyed hashes $H(hd)$ and $dg_i$, their climbs to $\Delta_i$ from the record's position, and the test that message 3 holds the record's $\omega$.
- The equations of a slot take distinct monomials of degree at most 3. For each admitted record, every solution in bits gives a valid witness, and passing bodies extend to a solution.
- The same holds for the one-slot node over contents. As top items, both nodes meet (EQ) and (Bind), and each fits as a list of one.

**(Lf), the anchors.**

- Take a statement that passes V2′, and V1 less its rule on $e,p$. Bits that meet a group's equations give a witness of clauses 1–5, changed as in Section 3: the port $ca$ hashes a salt, $rt$ and $l$, clause 1 climbs to this $rt$, and clause 3 reads this $l$. Conversely, take such a witness with $`l<2^{32}`$ that meets the conditions in the converse of Lemma S2.2: its reads end at subroots of the $rec_f$, and its ports have $y_j^1=0$ if $p=0$. It gives such bits, once each dummy input takes $e$ as its epoch of birth $\beta$.
- The group's tables pass the checks named in Lemma S2.1, and keep to the sizes of Lemma Sz.
- In head items and full items, the first climb ends in the 62-byte $d_1$ over $ca$. A full item's anchor check is gated by V's bit, with its inputs fixed to 0 when the bit is off, and heads have two more types. All these items, thin or stacked, have depth at most 4, meet (EQ) and (Bind), and fit as lists of one.
- Approval proofs and their checks are the base's. Lift proofs need none, since R5 replaces them.

Lemmas B1 and B2 use (ML) and (Rw). By S2.3 and S2.4, (Fo) gives (N0) and complete nodes. By S2.1, (Lf) gives (K) for group proofs and, on plain challenges, (Z1) and completeness. By S4.3, (It), (Fo) and (Lf) give (Se), and complete block proofs on lists that fit. So, at our types, M+, A+, H and Lemma T rest on these five checks, as do the bits of Section 7.

The reason to expect (ML) is that a native value is a weighted sum over a slot's equations, cells and gates, and each of these indices picks its own challenges. The next lemma makes this exact.

**Lemma (folds).** In S2's letters, let $`\Gamma_{\pi,s}^{\iota}(\mathrm{rec})`$ be the weight of gate $s$ at cell $\pi$ in equation $\iota$ of a slot that holds the record rec. Here $s$ ranges over the gates other than $\langle U(\xi),\cdot\rangle$, whose number is $s_0$. Suppose the following of the four-slot nodes of one layout.

1. The equations' weights are $`\lambda_{\iota}=\mathbf{x}_{a(\iota)}^1\mathbf{x}_{b(\iota)}^2\mathbf{x}_{c(\iota)}^3`$, for three vectors of lengths at most 234, 63 and 193 whose entry 0 is 1 and whose other entries are challenges.
2. The slots of a node share these vectors. The numbering $\iota$, the index maps $a,b,c$, the grid and the gates are the same for all slots, records and parent types, and $`\Gamma_{\pi,s}^{\iota}(\mathrm{rec})`$ reads no slot number or parent type.
3. For a child that is a node, each $`\Gamma_{\pi,s}^{\iota}`$ is a function of the child's batch plus a $\mathbb{K}$-linear form in $sw$ that is fixed by the layout.

If there are $\bar{m}\le 244$ gates and the grid has sides $|\Pi_2|\le 147$ and $|\Pi_1|\le 64$, as in S2's instance, then (ML) holds.

*Proof.* Let $`\mathbf{x}_u^4=\xi_4^u`$ for $`u<\bar{m}`$. Let $\mathbf{x}^5$ and $\mathbf{x}^6$ be the Lagrange values on $\Pi_2$ at $\xi_2$ and on $\Pi_1$ at $\xi_1$. S2's $\Gamma$ interpolates $`\sum\lambda_{\iota}\Gamma_{\pi}^{\iota}`$ on the grid, so the right native value $\hat{\Gamma}(\xi_4)$ is

```math
\sum_{\iota,\pi,\,s\ne s_0}\Gamma_{\pi,s}^{\iota}(\mathrm{rec})\,\mathbf{x}_{a(\iota)}^1\mathbf{x}_{b(\iota)}^2\mathbf{x}_{c(\iota)}^3\mathbf{x}_{\bar{m}-s}^4\mathbf{x}_{\pi_2}^5\mathbf{x}_{\pi_1}^6+\mathbf{x}_0^1\mathbf{x}_0^2\mathbf{x}_0^3\mathbf{x}_{\bar{m}-s_0}^4\sum_{\pi}\mathbf{x}_{\pi_2}^5\mathbf{x}_{\pi_1}^6.
```

The last term is gate $s_0$ at its weight 1, since Lagrange values sum to 1. Take this form as $`\Phi_{\mathrm{rec}}`$. It is linear in each vector, and by (2) it reads no slot number or parent type. By (3) it splits into a part fixed by the batch, which includes the last term, and a linear form in $sw$. The coefficients of that form are again linear in each vector, and they are fixed by the layout. ∎

### The prototype and the toy models

[The prototype](../../code/zero-knowledge/masked-merge-tree/cap) runs the sixteen rounds and the relation R1–R6 at the parameters of Section 5, for the capacity $K=256$ and one type of four-slot node. Each content under its nodes is one of the base's group proofs with its approval proof, with the port $ca$ and the 62-byte $d_1$ of Section 3, and its checks on slots are for contents of this kind. In the test blocks they all prove one payment, each with its own randomness, salt and anchor. Its batches are real four-slot nodes, with their headers and climbs. Its verifier tests V7′ and V8′ on the batches and the shape, and leaves out the rules that need a chain, such as the order of the list and the window's entries. It closes block proofs over caps, heads, full items and both kinds of node.

It also runs the five checks on its own tables. For (ML), (Rw) and (Fo), the code that writes the equations runs on indeterminates in place of challenges, labels, roots and bits. For (Lf) and (It), the prototype writes out the group's tables and the items' programs. Separate programs compare all these with the statements above, so a comparison that passes holds for all statements, records and challenges of one shape. Each program refuses the faults that we planted, 137 in all.

- **(ML).** [Checked](../../code/zero-knowledge/masked-merge-tree/cap/formal/run.out): the three conditions of the lemma on folds, for void slots, contents and nodes. The six vectors have lengths 216, 58, 193, 244, 127 and 64. Tested, on 500 records of each kind: the tables are the node prover's, and the lemma's sum is the validator's fast fold.
- **(Rw).** Checked for six shapes, from 16 contents and 8 cards to 2,048 and 1,024: the weights, pads, masks, positions and sides of grids, the wiring of every hash call, the equations on bits in both directions, and the late equations. The top's slot has the equations of a node's slot. [Tested](../../code/zero-knowledge/masked-merge-tree/cap/test.out): forty-three false witnesses, which between them break each of R1–R6, are refused.
- **(Fo).** Checked: a four-slot node's equations are the calls and tests of its Check, at every depth and position. A content's differ from the base's only in the call that ends in $d_1$. [The block proof's gates](../../code/zero-knowledge/masked-merge-tree/cap/item/run.out) are S2's list, which holds the permutation. As tops, the four-slot node has the rows of its Check, and the one-slot node has the base's. Tested: the table $U$, and [both nodes as tops](../../code/zero-knowledge/masked-merge-tree/cap/items.out).
- **(Lf).** [Checked](../../code/zero-knowledge/masked-merge-tree/cap/lift/run.out) for $K=128$, 256 and 512: the group's tables differ from the base's only in the call for $ca$ and in where $rt$ and $l$ are read, and they pass the checks named in Lemma S2.1. Also checked are the 18 types of head and the rows in which full items differ from the base's. A head takes one more call than in the base, or two with the anchor check, and a full item takes two.
- **(It).** Checked for the shape with 910 contents and 401 cards: the item's rows are the tests of the cap's Check. Tested, in a small shape: on 248 changed bodies and six false caps, the rows give the verifier's verdict test by test. The item has depth 3. It takes its public values from one record, which step 0 hashes whole.

These checks trust the compiler, Python and the routines for field arithmetic, interpolation and drawing challenges. The code that computes the items' public values is tested, as are the validator's shortcuts for folding them. Where a table is compared with the base's, they rest on the tests that S2 and S4 report. So the theorems keep the five checks as hypotheses, which any other implementation, shape, capacity or kind of content must meet in its turn.

The [code folder](../../code/zero-knowledge/masked-merge-tree) also has toy models with small fields and ideal proofs. They run the side rounds and the small forms against cheating provers, test the inequality in step 7 of Theorem M+ on random lists of views, and run a simplified extractor. With all rules in force they find no fault, and their controls, which switch off single rules, do find faults. The cheats on Section 5's rounds aim at values, entries, arrows and roots, while sizes, order, Merkle paths, R4 and R6 are attacked in the prototype's tests. The toy extractor has nodes of two slots over bare contents, under caps that prove R1–R4 and R6, and its only rule on heights is that they rise along arrows.

Several small rules look optional, but our construction or its proof fails without them.

- If the naming bits lie outside $x$, a prover with enough octets can choose them after the challenges, and so cancel an error.
- If $\chi$ is drawn before round 8, a prover can steer one error to cancel another.
- If the mask $\eta_2$ is a whole free tuple, in place of one field element, a child can be matched with that tuple and need no slot.
- If V skips the 17 bits of R6, a prover can post its first tries, and Rd never sees the key.
- If a new validator tests a window anywhere but at each octet's own block, it can accept a second spend.
- If step 2 of M+ starts from spots in place of labels, it skips a content whose two proofs have each been met before, and never tests that they belong together.

### Related work

Clause R4 adapts the encrypted witness that the logged design's first stage uses for its quantum bound (clause 6 in S9). [Kosba et al.](https://eprint.iacr.org/2015/1093) extract by encrypting the witness under a public key in the reference string. Closest to R4 and R6, [Badertscher et al.](https://eprint.iacr.org/2024/1549) (Section 5.2) encrypt it under a fresh key, and put the ciphertext and additive shares of the key in the polynomial that the compiler of Ganesh et al. forces through the oracle. Here the key queries force only the key, and the block proof's reader supplies $ce$.

For a different use of one masked proof per block, see [the proof over many wallet proofs](../recursion/masked-wallet-aggregation.md), where the block proof is itself the proof that hides.
