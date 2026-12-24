# The logged ledger in use: pruning, upgrades, wallets and privacy

This page continues [the theorems of the logged design](logged-ledger-theorems.md), which we call the main page. The logged design is a shielded ledger that keeps a few digests of every proof on chain, so that validators derive the challenges themselves and no circuit calls a random oracle. Theorem A of the main page proves a chain of its blocks safe. But a ledger is used for decades. Validators discard old data, strangers merge each other's proofs, the rules are upgraded, and wallets lose their files. This page shows what survives.

Two features of the design do most of the work. The ledger's state depends on which payments a block contains, and never on how their proofs were packaged. And a wallet can recompute what it needs from a seed and the chain, with a list of members if the account is shared.

So a validator can forget an epoch's nullifiers about four days after the epoch ends. Theorem A holds across upgrades of proof types, caps and prices, within a family of rules fixed before genesis. And a sole owner whose seed stays secret and whose honest wallet validates the chain and draws fresh randomness, but has lost its files, has a way not to pay a debt twice, if earlier payments kept their default deadline and nobody else sees the plan of the retry. An earlier deposit from the transparent pool is covered only if it was signed and nobody else saw its plan. The owner names a height that no anchor used so far exceeds, waits until 5.3 days past it, and reads the records of past payments that the wallet then shows. The wallet proves the retry only on note trees that extend the one it scanned. We also sketch the proof of Theorem B, on privacy, and describe what the shape of the merges reveals.

We use the main page's notation, its numbered sections, its clauses 1–6 of the proved relation, its rules V1–V12 for the validator V, and steps (i)–(v) of its proof of Theorem A. From Section 4 there we take Theorem M, which extracts witnesses, with its hypotheses (N) on merge proofs, (Se) on block proofs and (Pg) on programming the oracle $G$. Sections S1–S5 are in [the supplement on soundness](logged-ledger-theorems-soundness.md), and S9–S11 in [the supplement on the two stages](logged-ledger-theorems-stages.md). The [list of assumptions](logged-design-premises.md) applies throughout. Oracles are ideal, and attackers are classical except in Theorem S7.5. The searches and runs that we cite are described in [the code folder](../../code/systems/logged-ledger-theorems-pruning/README.md).

## The ledger in brief

A transaction is a *bundle* of $n$ *actions*, each with an input note and an output note. An input may be a *dummy* of no value. The actions pair off into a *ring* of $C$ *groups*, and group $g$ publishes a *descriptor* $a_g$, which commits to its share of the payment. Miners can be paid in *mints*, notes that need no proof and enter the note tree 100 blocks later.

A *plan* is a payment laid out for approval. The user approves it on a *device*, which holds the seed and replies with an *approval proof* on the txid $m$. An untrusted computer, the *host*, makes one proof for each group. Proofs read only the bundle's *core*, which has digests in place of memos. Each proof has a *stub*, the digests that stay on chain, and a much larger *body*. From the stub V derives the proof's *record*, which holds its statement and challenges. A bundle with its stubs and bodies is a *release*, identified by $wid$.

Time is divided into *epochs* of $E$ blocks, and a note has a different nullifier in each. A nullifier appears on chain as a 32-byte *name*, and $`\mathcal{N}_f`$ is the set of names inserted in epoch $f$. When the epoch closes, they are sorted into a Merkle tree, the *epoch tree*, whose *subroots*, one layer of its nodes, are listed in $rec_f$.

A bundle cites an *anchor* $l$: the state after $l$ blocks, with note tree root $rt_l$. An anchor can be cited for $\Lambda$ blocks, and its *index* $e$ is the epoch as it stood $\gamma$ blocks before $l$. The bundle proves, against the epoch trees, that its inputs were unspent before epoch $e$. It shows their names for epoch $e$, and also for $e+1$ if it could be mined that late, in which case the bit $p$ is 1.

Theorem A concerns six events, in a run of total work $T$. Value is created (Sup), a note is spent twice (Dbl), or a mined payment departs from what was approved (Dev); together these have probability at most $\varepsilon_0$. The bound A(b) also covers an output that its owner cannot find (Lost), theft (Thf), and an approved payment of unspent notes that cannot be completed (Frz). Part A(c) adds that, outside the same error, the owner's scan credits the change and the records of every spend from the account as they were approved, provided that fewer than $t$ of its seats are not held, in the terms defined next. Keys whose seeds stay secret form the set $\mathcal{K}$, and the game logs each approval as an *entry*. An account's *policy* asks for $t$ of $N$ keys, each in a *seat*, and a seat is *held* if its key is in $\mathcal{K}$. A *solo* account has $t=N=1$. A *shared* one has $t\ge 2$ and a *roster*, with a *line* for each member.

## S6. Running the ledger

### Pruning

Old nullifiers are the spender's problem. V tests only the names that bundles show, and a bundle that shows a name of epoch $e$ cannot be mined long after that epoch. With $E=2^{15}$, $\gamma=512$ and $\Lambda=4096$, an epoch lasts 28 days at 75 s per block, and its names are needed for four more. To allow for reorganizations, V picks an undo depth $\delta$ and keeps what it needs $\delta$ blocks longer.

**Lemma 3 (pruning).** The verdict on block $h$ reads only:

- the block's bytes and its parent's header;
- the sets $`\mathcal{N}_e`$ with $`h<(e+1)E+\gamma+\Lambda-1`$, and every $rec_f$;
- the anchors above $h-\Lambda$, each with its $rt_l$, $hist_e$ and, in the first stage, $zid_l$; the note tree's frontier; and the mints of block $h-100$;
- the shielded balance $pool$, the state of the history digest $zid$, and the state of the transparent pool.

The set $`\mathcal{N}_f`$ is complete at every anchor of index above $f$. So above its highest adopted height less $\delta$, on chains that share its blocks up to there, V gives the verdicts of a validator that keeps everything.

*Proof.* We argue as for Lemma 1 of [the flat ledger](flat-ledger-theorems.md). An anchor of index $e$ has $`l<(e+1)E+\gamma`$ and serves only $`h<l+\Lambda`$. The only other bundles that test $`\mathcal{N}_e`$ have index $e-1$, and they expire earlier. Insertions into $`\mathcal{N}_e`$ and the building of $rec_e$ take place below $(e+1)E$. If $`f<e`$ then $(f+1)E\le l$, so epoch $f$ has ended at the anchor.

Records are functions of the core, the stub, the roots and the tables. Besides the listed data, V6–V11 read only block $h$'s own records and proofs, by V8, and V12 reads the parent's header and the new state.

Now let $L$ be V's highest adopted height, and let a chain share V's blocks up to $L-\delta$. V keeps the state after each of its last $\delta$ blocks and the one before, so it can return to the fork and replay the other chain. A block $`h>L-\delta`$ there reads data from blocks above the fork, which V recomputes, and data from blocks below it. V drops a set, an anchor or a list of mints only $\delta$ blocks after the last height that may read it. So whatever it has dropped by $L$ is read only at heights up to $L-\delta$. ∎

The attacker picks the chain, in place of proof of work and fork choice (line 12 of the list of assumptions).

### Merging and cutting

In the design's *first stage*, a *block prover* covers a block's releases directly with *block proofs*. In the *second stage*, anyone may first *merge* up to four proofs into the slots of a *merge proof*, and merge those in turn. The block keeps a *log* of the merge proofs, and the log and block proofs together are its *cover*.

Suppose that four payments have been merged, and one is then mined elsewhere. Anyone can *cut* its slot, which then keeps only a kind, a size, a label and one field element, the native value $nv$. Those four fields are all that the merge proof's verifier needs from the slot, so nothing is proved again. The other three slots stay *live*.

What passes between strangers is an *object*. It has cores, stubs, a log with its Merkle roots, the bodies of its *tops* (the proofs that sit in no slot), and for each merged group a short *head* that ties the group to its bundle. A group's proof, with its approval proof if it has one, is a *content*. An object *passes* at a tip if its bundles jointly pass V1–V5 and the transparent pool's rules (Tr), its log and roots pass V6–V8, its tops pass Check (and, for contents, $\varphi$ and Tie), and its heads pass Open and Tie. Check verifies a body. The other three tests concern a proof's *ports*, the values that it shares off chain, and match them with the approval proof, the bundle and the stub.

**Proposition S6.1 (operations).** Suppose that block proofs are complete, and that merge proofs are complete on all records that V accepts. Count the provers' work in $T$. Except with probability $T2^{-369}+T^22^{-256}$, the following hold for all the operations of a run.

- (a) Objects that pass at one tip can be *joined*, if their bundles pass jointly and they share no merge proof's first query $q_1$. Equal pairs (root, depth) of V8 are listed once. Two passing cuts of one top record can be *united*, a slot being live if it is live in either. This needs their bundles to pass jointly, with equal ones taken once, and no group or $q_1$ to appear twice in the result.
- (b) Up to four tops of admitted kinds can be merged, if the sizes and the live depth stay within V7. This needs nobody's help, at root depth 0.
- (c) Cut all groups of some bundles, then all emptied merge proofs and unused pairs, keeping the labels and $nv$ from where the object passed. The result passes at any tip, under the same rules, where the remaining bundles jointly pass V1–V4 and (Tr) with unchanged statements $x$.
- (d) Take a passing object with its memos and signatures, and lists of its items that fit. Suppose that these, with the mints due and block proofs at their longest, meet V10. Then there are block proofs that make the object a valid block. The test $pool\ge 0$ holds except with probability $\varepsilon_0$.
- (e) None of these operations changes $m$ or $wid$.

*Proof.* Set aside two events. Two pointers (labels, links, types, $nx$, or $hist$ and its parts) may be equal answers of $G$, which has probability at most $T^22^{-257}$. Or an honest prover may find no nonce in some round. Its $2^{b+8}$ queries differ only in the nonce. When the first query with their common part is made, by anyone, all their answers are still fresh, and they all fail with probability at most $e^{-256}$, below $2^{-369}$. At most $T$ such parts are ever queried. Outside the first event, a label fixes the last links below it, and through them all the records below it.

(a) A bundle that lay in both objects would show names that its copy has just inserted, so bundles that pass jointly are distinct, and V6 places each content once. V rebuilds the same records as before, and the tests of V7 on each merge proof are unchanged. In a union, a slot that is live in both cuts has one label and hence one child. A live merge proof lies on a live path of one of the cuts, so paths keep at most 16 merge proofs.

(b) The prover builds the header from the tops' kinds, sizes and labels, and completeness gives the proof. Its $q_1$ is new. A merge proof of the object with the same $q_1$ would have the same labels, and its live slot would hold one of the tops, which lie in no slot. A merged group's head is part of its body.

(c) A cut leaves the slot's kind, size, label and $nv$, so the headers, queries and bodies above it stand. Bundles read no cover, and merge proofs read no anchor. (d) Unmerged contents become full items, merged groups head items and the other tops top items, and completeness gives the block proofs. An empty coinbase passes V11. For $pool\ge 0$, run the proof of Theorem A(a) on the chain with this block, as for Frz. (e) $m$ reads the core, and $wid$ the core, stubs and signatures. ∎

The conditions on size matter. By V7 a content has size 8, and a merge proof whose slots sum to $S'$ has size $S'+\lceil S'/32\rceil$. So a tree of 870 groups, filled four at a time, has size 8,186 in its parent's slot, and one of 871 has 8,194. The slots of a merge proof sum to at most $2^{14}=16{,}384$, so two such trees of over 870 groups each are too large to merge. A stranger's merge or a cut can also leave an object outside the caps. Nothing can be cut once the block proof is made.

### Recovering from a seed

The bound on Frz is about completing a payment that is already approved. For notes never to be stuck, their owner must also be able to get a payment approved. The simplest is a *sweep*, which pays everything back to the owner as change. Its other outputs are *fillers*, of value 0. Below, $w$ is the change before the fee, $cap$ is the largest fee that the user allows, $`l_{\max}`$ is the last anchor allowed, and $tp$ is a bundle's transparent part.

**Proposition S6.2 (restore).** Take distinct notes that are unspent on the chain that the next block extends, and that their owner's scan of that chain has found, under a root $rt_l$ that the next block may cite. Let them belong to one policy, solo or founded as in S7, with fewer than $t$ seats not held. Let $n$ be at least 2, at least $2t-1$ and at least the number of notes. Suppose that their sum $`v<2^{51}`$ covers the minimum fee at $p=1$, and that all fields are in range ($`n<2^{12}`$, the memos, $`l_{\max}`$). Suppose also that a block of this bundle alone, with the mints due and block proofs at their longest on lists that fit, meets V10.

Consider the request, under the next block's rules and with S7's number $R$ of approval proofs and its seating, that has fillers as outputs, $w=v$, $cap$ between that minimum fee and $v$, $`l_{\max}\ge l`$, and no expiry or $tp$. Unless $H$ collides, it is approved at $t$ seats, given the account's seed or $t$ seeds whose own lines stand in its roster. Unless Dev occurs, it then meets the hypothesis and guard of Frz at $l$, with $\mathcal{Y}$ empty, for any fee from that minimum to $cap$.

Making the request needs only the seed and the chain, or for a shared account $t$ seeds, the roster and the chain. This assumes archives of cores, memos and mints, a host and firmware for the current rules that list every published wallet format (S7), a proof type with capacity for $K\ge e$ epochs, and caps that admit $n=31$ beside $2^{10}$ mints.

*Proof.* *The device approves.* From $n\ge 2t-1$ we get $t\le C$, so $R$ lies in V1's range, and signer $i$ sits in group $i-1$, below $R$. The countdown reaches 0 after the $t$ seats. The inputs sum to $w$ and the fillers to 0, so the running sum closes with $vbal=0$. There is a real input, since the minimum fee is positive, and $id=0$. Scan credited each note by recomputing its $cm$ on the policy's keys, and distinct notes with one $cw$ would be a collision. The tests on $cap$ and the ranges are hypotheses.

*Frz applies.* Fewer than $t$ seats are not held, so one of the $t$ entries is of a key in $\mathcal{K}$. Each input is a leaf under $rt_l$. If one lay in an entry whose $m$ is mined, that entry would have the $cw$ of a live opening, which is Dev. Each seat has its device's reply, which passes by the completeness of approval proofs (S3). For the guard, the minimum fee at the bundle's own $p$ is at most that at $p=1$, V2 holds by the choice of $l$, V6–V8 hold for full items with no log, V10 is a hypothesis, and (Tr) passes an empty coinbase and a bundle with no $tp$ and $vbal=0$. ∎

A sweep that exceeds V10 can be split, if each piece covers its own minimum fee. Notes worth less than that fee cannot be swept alone.

**The event Stop.** The proof of Theorem A sets aside the event Stop, in which an honest prover is unlucky. It leaves two cases to be counted here: repeated randomness, and a failed search for a nonce. A nonce succeeds in round $i$ if $b_i$ grinding bits vanish and the challenges are *plain*, the kind that provers accept. They are plain with probability above $1-2^{-111.9}$ given the earlier ones (as in the proof of Lemma 2 of [the flat ledger's parameters](flat-parameter-set.md)). So $2^{b_i+11}$ fresh points all fail with probability at most $2^{-2953}$.

The attacker chooses the points, so we sum over all the searches that it could set. Outside clashes, the part of a query before $d_i$ is fixed by $i$, $\bar{g}$ and four pointers: ty, $nx$, $hist_e$ and the link $`lk_{i-1}`$, which fixes the earlier digests. Each pointer is one of at most $T$ answers, and when the last of the four is drawn, no query with this prefix has been answered. Two 64-byte words fix the digests that the nonces give. If two of those digests are equal, the prover meets the collision that Theorem A pays for with $T/W_d$. Otherwise the points are distinct and fresh. The sum is at most $2^{11}T^4\cdot 2^{1024}\cdot 2^{-2953}$, which is negligible beside $T^22^{-256}$.

A dummy's $s$ is an answer of $G$ on an input that holds the try, so it repeats with probability at most $T^22^{-257}$, and block proofs fail with at most $T2^{-369}$. All this fits within $T^22^{-254}$, with room for the guessed secrets that share the term. Clashes are not charged to that term. Stop is part of the main page's event Short, which Theorem M reads only on good runs. These have no clash, so runs with a clash can be left out of Stop, and $\varepsilon_M$ pays for them.

### New validators

A validator that joins late needs evidence that every group on the chain was proved. That need not be the cover that each block carried, and it need not include the memos.

**Proposition S6.3 (new validators).** Let a validator read the order of blocks, the cores with their stubs, the mints, and the transparent ledger less its signatures. Let it run V1–V4 on its own roots and tables, taking the memos' digests $\mu$ and lengths from the cores. Let it run V11 with all the clauses of (Tr) but those on authorization and signatures. Of V10 it tests the bounds on $h$ and *room*, the limit on a block's inputs and mints.

Let it accept any list of block proofs with their logs, and of objects, each over bundles of one branch but of any blocks, that meet V5–V7 and V9 on the statements that it builds. It tests tops and heads as above unless a block proof covers them. As V6 asks, these covers must hold the content of every group $`g<C`$ of every core on its chain. Suppose that (Se) holds for all the block proofs that it may accept, that $T$ includes its work, and that $`N^{*}\le 2^{46}`$ counts these covers too. Then Sup, Dbl and Dev, with memos compared by $\mu$, have probability at most $\varepsilon_0$ on the chains that it accepts, and Thf at most the bound A(b).

*Proof.* Let a view in Theorem M be any such cover. The proof of that theorem reads only V5–V7, V9, the tests of heads and bodies, and the readers, and never that a view's items lie in one block. So it holds for these views. Run Theorem A's game with the new validator for V, and select the first spot that holds each group. It is untouched, since the hops program only approval proofs, and its content has ports, Tie and $\varphi$. At a named bundle, select or recall the approval proofs of those contents.

Step (i) reads the validator's own roots and epoch trees. Step (ii) gets one list of $\mu$ from one $m$, in place of one list of parts. Step (iii) uses the order of V3 and V4, that no id is taken twice, and that $`\mathcal{N}_f`$ is complete at anchors of index above $f$, which the first paragraph of Lemma 3's proof derives from the timing alone. Steps (iv) and (v) read clauses 1–5, Tie, $\varphi$ and $R$. None of them reads a signature, V8, V12 or the other caps. ∎

The new validator's work is still linear in the number of payments. It may accept a block whose own cover was bad, and neither the bounds on Lost and Frz nor Theorem B apply to it. It reads no signatures, so it also accepts a chain on which transparent coins are taken without their owners' approval. Proposition S6.7(b) below does not hold for it.

### Upgrades

A *branch* is the set of rules in force from one upgrade to the next. Proofs never cross an upgrade, because the txid and the proof types name the branch. What crosses is the state: notes, names and epoch trees. So we allow upgrades that leave alone both the meaning of the state and every rule that the proof of Theorem A reads. The switch to the second stage is one. We follow S3 of [the flat ledger's supplement](flat-ledger-theorems-details.md).

Say that a schedule of branches *keeps timing* if it meets four conditions.

1. Each branch starts under a new name at one height $h_0$, the same on all forks and above all earlier starts. Bundles of earlier branches die at $h_0$, though a fork below $h_0$ revives them. V keeps the earlier tables and the states of $zid$ until $h_0+\delta$.
2. A branch may drop clause 6 and $zid$ for good, from header $h_0-1$ on (S1, S9.1). It may choose proof types and block proofs among the instances of S2–S4, at S10's parameter sets: any of the capacities $K$, either stage, and digests of $d=60$ bytes. After a branch of the second stage, all are of the second stage. It may set the caps, subject to Proposition S6.2, and replace the 2 in V1's test $R\ge\min(C,2)$ by a number from 1 to 16. It may set a price above 0, the subsidy, and which of its two routes the transparent pool admits.
3. It keeps everything else. That includes the genesis items (S1); $E$, $\gamma$ and $\Lambda$; the note tree's depth and classes of leaves; the shape of epoch trees; room and the bounds on $h$; clauses 1–5 and the approval's relation, with their ports; Tie and $\varphi$; V1–V9 with V7's sizes, V11 and V12; the formats of state; the devices' calls and tests, on the branch's constants; Scan; and mints in flight.
4. The assumptions of Theorem A hold, (Tr) holds along the chain, every epoch tree fits the types' subroots, and the run stays within Theorem M's bound $`N^{*}\le 2^{46}`$ on slots, groups, approval proofs and items.

A chain that lives long enough needs longer epochs and a deeper note tree. Moving the timing is harder, since two branches may disagree about when an epoch ended or what a validator may forget. Say that a schedule *moves timing* if its branches are as above but may also move the ends of epochs, $\gamma$, $\Lambda$, the depth (up to 31), room or the classes of leaves, under rules B1–B8 in Part 3 of [the list of assumptions](logged-design-premises.md). Three of those rules settle the disagreements.

- *Closing an epoch.* The tree of epoch $f$ is fixed after block $h$ exactly when $`f=\mathrm{ep}(h)<\mathrm{ep}(h+1)`$, so under the rules of block $h+1$. An undo to length $h$ drops the trees from $\mathrm{ep}(h)$ on.
- *Old anchors.* From each $h_0$ that moves $\gamma$, $\Lambda$ or the depth, every bundle has index at least $f_0=\mathrm{ep}(h_0-1)$. It also has $l\ge h_0$ or, if the depth is unchanged, $`h_0<l+\Lambda`$ for the old $\Lambda$.
- *Pruning.* If $L$ is its greatest adopted length, V keeps sets and roots by the rule of block $L$, and $\delta$ blocks longer. It drops none while $`h_0\le L<h_0+\delta`$. The rule counts from the height at which an epoch did end, so V holds each set when it builds that epoch's tree.

**Lemma S6.4 (branches).** (a) On a schedule, fixed in advance, that keeps timing, Lemma 3, Theorem A and Propositions S6.1–S6.3 hold, with bounds taken over all types ever admitted. The bound of S9.2 is for chains that lie wholly in the first stage.

(b) Take a schedule, fixed in advance, that moves timing, with $d=60$, S10's types, V7's sizes and one verifier of block proofs. Then V tests names, anchors and room, and builds statements apart from $zid$, as a validator would that keeps everything and undoes no deeper. Given witnesses, and unless the hash calls that they and V make collide, the steps of Theorem A's proof that exclude Sup, Dbl and Dev still hold.

*Proof.* (a) Epochs, $e$, $p$, the state, V2–V4 and the data in Lemma 3 do not depend on the branch, except for $zid$, which no step of Theorem A's proof reads. Theorem M takes covers from any branch. Steps (i)–(iv) use clauses 1–4, Tie and $\mathrm{fee}>0$, and step (v) uses clause 5, $\varphi$ and $R$. The txid, the type and the provers' tapes all include the branch. Frz and Propositions S6.1 and S6.2 run on the next block's branch, and Proposition S6.3 on any covers. Part (b) is proved in Lean, as described at the end of S6. ∎

The care in (b) is needed. [An exhaustive search](../../code/systems/logged-ledger-theorems-pruning/branch_pruning.py) runs rules B1–B6 on 27,588 small schedules of one or two upgrades, and V never lacks a set, a root or an epoch tree. It does lack one, or fixes a tree at the wrong height, on some schedules if it holds back nothing or only one set at $h_0$, tests anchors against the latest branch alone, exempts anchors with $l\ge h_0$ from the test on the index, or closes epochs under the rules of block $h$.

With Theorem M supplying the witnesses, (b) gives a bound on Sup, Dbl and Dev, which Lean proves in the form of Theorem A-L in [the list of assumptions](logged-design-premises.md), under that theorem's five hypotheses. To read it as a bound for the design takes the five further conditions listed there. Carrying our other results across such a schedule needs at least these further rules:

- Room must exceed the mints that can fall due. Mints are appended 100 blocks after they are listed, whatever that block holds. If they fill the room, no block at that height passes V10, and [the chain halts for good](../../code/systems/logged-design-premises/room_halt.py).
- An anchor must be cited under the index with which its header read it, which is its index by the rules of block $l$. Otherwise the $hist$ and $zid$ that were fixed with that header are not those of the statement. An anchor below an $h_0$ of *Old anchors* is cited at index $f_0$, so it must have had index $f_0$ at the earlier $\gamma$ too. Rules B1–B6 alone admit other anchors on 120 of the 19,228 schedules of the search that move $\gamma$. Where $\gamma$ stays, every anchor keeps its index, since no branch changes the past epochs (B1).
- $\Lambda$ must stay at most $2^{15}$, since a block holds only $l\bmod 2^{15}$. And the $2^{31}$ tries at finding unused names for a dummy must outnumber the names of two consecutive epochs and one more block, since each refused try uses up one of them.
- V must keep every link of $zid$'s chain over epochs, since a longer lag can lower an anchor's index (Part 3 of the list of assumptions).

Neither (a) nor (b) covers rules that add kinds of account or route, or that read the *upgrade word*, the field reserved for a later change of signature scheme.

**Dated later.** So far the dates were given in advance. They can instead be chosen by the attacker during the run. Fix first an explicit finite family of rule sets. Suppose that types that agree in what their digest ty covers, names apart, agree in everything else (grinding bits, $d$, Derive, $nv$ and, up to name, the types admitted), and that (Se) holds for all block proofs at once. The attacker may announce a member that keeps timing, under a name new to the run, before any block $h_0-1$ is adopted. No announcement is moved or withdrawn. The work of announcing, with V's digests of the rules, counts in $T$ and is rerun in replays.

This needs two more rules. Firmware lists only announced branches. And an announcement voids V's tests of blocks from $h_0-1$ on, so that chains are read on the run's last dates.

Then (a) still holds, as do S9.1 for Theorem A and S9.2, which now counts types up to name. Types, block proofs, $\alpha_0$ and $d$ range over the whole family. For a chain wholly in the first stage, including the next block where Frz or S6 builds one, they range only over the family's first-stage sets, all approval proofs and, for Proposition S6.3, all block proofs that a new validator may accept.

*Proof.* The danger is in rewinding, since a replay may announce other dates than the main run. In the proof of Theorem M, call a first query $q_1$ allowed if its ty points to a type of the family under any name, and apply (N) to slots whose child's type some member admits there. Unless pointers clash, $q_1$ fixes all that matters, whatever a replay announces. Its ty fixes the IOP, tables, sizes and grinding bits. Its digest $hist$ of past epochs fixes $e$ and the epoch trees, and the core's bytes fix the branch, $l$, $p$ and $R$. A child's type is fixed up to name by its kind and ty, and a live child's type by its label. The run still decides which proofs are needed, the charges are a maximum over types, and step 0 of S4 logs the programs that fix the bad sets.

For the narrower range, let the rule that selects spots select none on a run whose chain has a second-stage block. Replays follow the same rule, so a replay that switches stage needs nothing. No slot is ever needed, and only the $q_1$ of the first stage's leaf types need be allowed.

Theorem A's game hops run once, and the count for Stop already sums over the choice of ty. Steps (i)–(v) and Lemma 3 read a single run. In that run, tests below $h_0-1$ read no later branch, so V adopts only chains on the last dates. In S9.2 one finder serves all names. ∎

This does not cover rules devised after genesis, even a retuning of the merge proofs, or S9.3–S9.7 past the first branch.

### Getting mined

Strangers cannot spoil a payment by merging it badly, since a miner who has the release can always start again from its bodies. But a miner may take a ready-made block template from a peer, who can omit whomever it likes. Suppose that some miners reserve a *lane* for omitted payments, half for the oldest and half for the best-paying. Each block that carries such a lane either includes a small payment that is waiting or shortens the queue ahead of it.

A miner *runs the lane* if, at each new tip and every 10 s, it fetches $b$ groups that its template omits, in whole eligible rings. A ring is *eligible* if the miner first saw it at least 45 s ago and it has $C\le b/4$ groups, each taking at most 4 kB on chain. Half of the lane is chosen by age, counted from the miner's first sight of $wid$, and anew on replacement. The other half is chosen by the rate of fee above the minimum, and then by age. The miner skips rings that are not served or that fail, and refills the lane. Whatever its peers do, it makes block proofs for the lane, in reserved room, and for the template within a time $t_b$.

A *lane block* comes from such a miner more than $t_b$ after it last took the block's parent as its tip, on a lane fetched and block proofs begun since then. It holds that lane and the template against which the lane was fetched, both whole, so a miner that changes or drops its template fetches the lane again. Two bundles are *rivals* if they show the same name, or both take or both make the same transparent coin. Put $`\varepsilon_{\mathrm{op}}=\varepsilon_0+T2^{-369}+T^22^{-256}`$, the error of Proposition S6.1 with its part (d).

**Proposition S6.5 (liveness).** (a) On any accepted chain, releases that pass jointly can be made into a valid block, except with probability $`\varepsilon_{\mathrm{op}}`$. The block prover may cover them directly or, if their kinds are admitted, with its own merge trees within V7. The hypotheses of Proposition S6.1 must hold, and that cover, on lists that fit and with block proofs at their longest, must meet V10 together with the mints due.

(b) Suppose that each block of the final chain is a lane block with probability at least $\varrho$, given the past. Take a ring that, at every miner that runs the lane, stays eligible, valid and in the mempool, with a peer that serves it and no checked rival. Let this last for $k$ blocks, from the miner's sight of the first one's parent, or until the ring is mined. Let $o$ bound the other groups that are ever served during these blocks and that some such miner saw no later than the ring. Then the ring stays unmined with probability at most

```math
\Pr[\mathrm{Bin}(k,\varrho)\le 4o/b]+\varepsilon_{\mathrm{op}}.
```

(c) Suppose also that, whenever a lane's block proofs are made, at most $b/2-C$ omitted and served groups precede or tie with the ring, by fee rate and then age. Then $(1-\varrho)^k$ can replace the first term.

*Proof.* (a) The state and V1–V5 read no cover. No verdict reads another block's cover, except through the parent's header, which the block prover names. Apply Proposition S6.1.

(b), (c) The error of (a) covers all the operations of the run. Outside it, the ring passes at each tip, and (a) gives a block. At the fetch that a lane block uses, the ring is eligible and served. The block holds the template and the lane of that fetch. So if it omits the ring, the template did too, and the half chosen by age holds more than $b/2-C\ge b/4$ groups that the miner saw no later. They are mined in that block, and by V3 in no other block of the chain. So at most $4o/b$ lane blocks can omit the ring. In (c) none can. ∎

This asks a good deal. Nobody pays for the lane, and with $b=64$ it means [fetching 12 MB of bodies](../../code/systems/logged-ledger-theorems-pruning/route_bytes.py) per tip at $K=256$, or 10 and 16 MB at $K=128$ and 512. It means more if rings fail or the lane changes between fetches.

The backlog $o$ may fill four blocks to the cap of $2^{13}$ groups. Then $4o/b$ is half of the $\Lambda$ blocks for which a release lives, so (b) says little unless $\varrho>1/2$. At twice that backlog $4o/b=\Lambda$, and (b) says nothing. Two miners who were shown disjoint backlogs of four blocks each are enough for that, because $o$ adds them up.

Withholding blocks can make $\varrho=0$. Even without that, $\varrho$ falls short of the share of the work done by miners who run the lane, since a block found within $t_b$ of its parent is no lane block. If all miners work throughout and the gaps between blocks are exponential with mean 75 s, then $\varrho$ is at most about that share times $e^{-t_b/75}$, with $t_b$ in seconds. So $\varrho>1/2$ takes a share of about 0.61 at $t_b=15$ s and 0.77 at 32 s, and no share is enough from 52 s on.

Relaying merged objects has a problem of its own. A payment that keeps being skipped sinks deeper into the tree, because a cut removes its neighbors but leaves the merge proofs above it.

**Proposition S6.6 (relay).** Take a relay rule that may read an object, its uncut log, the chain, a clock and its own history. Suppose that it admits the merge of an admitted object with a fresh release, and keeps whatever forced cuts leave. Take an admitted release with $C\le 3$. Then $k\le 16$ blocks that skip it, or $k$ rivals of other releases, can leave it alone under $k$ merge proofs. While its bundle passes and V10 is met, that object can still be made into a block, but at $k=16$ it can be merged no further.

*Proof.* Merge the release with a fresh one of one group, which fits in four slots. A block that mines the fresh release, or a rival of it, forces a cut. The rule keeps the result, which is our release alone under a merge proof. Repeat with this object in place of the release. V7 needs every merge proof on the live path, and allows at most 16. Proposition S6.1(d) gives the block. ∎

The attacker need not wait for 16 blocks. It can nest the 16 merges first, and one mined bundle that spends a note of each fresh release then forces all the cuts. Each of those merge proofs takes [about 0.6–0.7 kB on chain](../../code/systems/logged-ledger-theorems-pruning/route_bytes.out), if it shares its roots with no other. V10 allows only 256 more merge proofs than the block has groups, and $16G\le G+256$ gives $G\le 17$. So a miner who holds nothing but such objects, without the bodies below them, can mine at most 17 one-group payments in a block.

Relay is policy, and floods, delivery and incentives lie outside S6's bounds. [Our relay policy](../wallets/pool-relay-flooding.md) floods no merged object, and shows what a flood must pay in fees. It does not stop an attacker who occupies a node's connections.

### A transparent pool

Theorem A treats the transparent pool as an interface, (Tr). Here is one instance. The shielded side depends on it in a way that is easy to miss. A deposit spends no note, so the id of its first transparent coin is all that is sure to tell its new notes from another deposit's. Ids must therefore never repeat, even though V forgets spent coins.

A coin's *id* is its maker's txid, an index and a date (S1). The date is the height, counted from 1, if the maker took no coin, and 0 otherwise. The *coin* itself is a value $v$, a 12-byte diversifier $dv$ and an address word $aw=\mathrm{tq}(x\Vert x')$, where tq is $H$ under a tag of its own, truncated to 32 bytes and numbered by use. The words $x$ and $x'$ give two *routes* for spending it.

- On the *ring route*, the shielded pool's own proofs authorize the spend. The word $x$ hashes a blind, the parameter id $pid$ and the digest $kd^{\circ}$ of a policy, whose keys have a role of their own.
- On the *signed route*, a standard SLH-DSA signature does. The word $x'$ hashes another blind, the id of a scheme that V runs, that scheme's key, and an upgrade word, which devices set to 0.

The words $x$ and $x'$ are themselves values of tq, each under a number of its own. Either word, but never both, may be marked unused by hashing under another number, and devices do this only for $x$. The blinds are $G(tv,dv,pid\text{ or }0,\text{scheme or }0)$, where the last two fields say which words are live. The viewing key $tv$ and the signing key are each one answer of $G$ on the seed itself, a role of their own, the network and the account. The signing key also depends on the scheme. It is the whole input of key generation, and only the scheme reads it. In Theorem B's model alone, the move [Peek](../zero-knowledge/privacy-theorem-last-step.md#the-functionality) also gives it to the environment, which signs for the transparent pool.

On an approval, a device gives out $tv$, the public key, and the ring route's policy with its $vk$, the answer of the call Key. For a listed scheme it shows the account, $dv$ and $aw$. Payers match both $dv$ and $aw$, and scans try each coin's $dv$. V applies these rules in block order:

- **(C1)** The ids taken are distinct, were made by earlier transactions and are unspent, and are read at their values. They are *ripe*: a coinbase's coin is taken no earlier than the next block.
- **(C2)** A transaction uses one admitted route and one owner, or none exactly when it takes no id. V recomputes each $aw$ from the *evidence*, which is what Section 3 calls the signatures.
- **(C3)** On the ring route the taker is a bundle, and it shows fields for which $`a_0=\mathrm{name}(H_{\mathrm{B}}(\theta\Vert 0\Vert acc\Vert rem,H_{\mathrm{D}}(D^{*},kd^{\circ};3);n))`$. That is, it opens its first descriptor far enough to show its policy.
- **(C4)** On the signed route there is a signature on the txid and the key, and an expiry. Devices demand the expiry and show it as the last height.
- **(C5)** Every coin has $`0<v<2^{51}`$. A bundle's transparent outputs less its inputs equal $vbal$, the value that leaves the shielded pool, even if it has no $tp$.
- **(C6)** Taken ids are spent. A new id is refused if an unspent coin has it, or if it was already made in this block.
- **(C7)** From genesis on, only bundles and coinbases make coins, and blocks hold nothing else. A coinbase obeys V11 and takes no id.

On the ring route a device approves plans on $kd^{\circ}$ that have no real input, have running sum $\sigma=0$ at $g=0$, and are not lent to an outside prover. On both routes every approval is logged and shows all the value taken in. Shared accounts hold no coins in this instance.

For the next result, the event (Sc), a collision among the short hashes computed in the clear, also covers tq. The set $\mathcal{K}$ and its size $U$ include these keys. An *owner* has a solo policy or none, and a signing key or none.

**Proposition S6.7 (coins).** (a) Unless (Sc) occurs, no id is made or taken twice, whether or not the proofs are sound. So (Tr) holds, apart from its clause on authorization and S1's bar on a second set of signatures.

(b) Let the attacker name an owner, its policy and the blinds of an $aw$. Say that a coin on this $aw$ is *stolen* if it is taken under a txid for which two things hold. The owner's signing key, if any, lies in $\mathcal{K}$ and has no entry on that txid. And fewer than $t$ seats of the owner's policy, if any, are not held or have such an entry. Assume at most $2^{64}$ signatures per key, and let $\mathsf{euf}$ be the advantage of forging in the scheme's deterministic mode, in time $T$. Then the bound A(b) plus $`U\,\mathsf{euf}`$ bounds the probability that a coin is stolen.

*Proof.* (a) An id can be taken twice only if it was made twice, so take the first id made twice. If its date is 0, both makers took a coin, and by (C7) both are bundles. They have one txid, and hence one $tp$. Both took its first input, which by (C1) was then made twice earlier. Otherwise the date is a height, both makers lie in one block, and (C6) refuses the second.

(b) Follow the proof of Theorem A(b), with the taker as the named bundle. Its first hop also makes the signing keys uniform, and only the scheme reads them. Add to the excepted event Short that V accepts a signature under a key of $\mathcal{K}$ on a txid for which that key has no entry. A device signs only after it logs the entry, so this is a forgery, seen in the last game without rewinding. Guessing the key costs $`U\,\mathsf{euf}`$.

Outside Short, take any explanation in which no two distinct calls agree on 62 bytes. V's calls under tq and those of the named owner are made in the clear, so the evidence holds the owner's $x$ and $x'$, and the word of its route opens to the owner's policy or key. An unused word opens to neither, since it is hashed under another number. On the signed route, (C4) gives a signature under the owner's key, so that key has an entry. On the ring route, the word $B$ that V computes in (C3) has the name $a_0$, so by Tie it is the port of group 0. The witness of that group therefore makes the same calls $`H_{\mathrm{B}}`$ and $`H_{\mathrm{D}}`$ as V, and by step (ii) the ring lies on $kd^{\circ}$. By step (v), $t$ seats are taken, and each held one has an entry on the txid. Either way the coin is not stolen. ∎

[An exhaustive search](../../code/systems/logged-ledger-theorems-pruning/coin_ids.py) over three heights and six transactions finds repeated ids as soon as we remove either the date or (C6)'s test within the block.

The proof of Theorem A reads neither of the two clauses that (a) leaves out, since Frz takes the signatures as data under its guard. That proof already sets aside (Sc) on the calls that give txids, which is all that (a) uses, so Theorem A holds on this instance. On the signed route, the bar on a second set asks for strong unforgeability, which $\mathsf{euf}$ does not give. A second set would give the same payment another $wid$.

A coin is only as safe as each route that can spend it. Results S7.2–S7.4 and Section S8 cover signed coins. We conjecture that the bounds on Lost and Frz extend to coins, that Lemma S6.4 extends to these routes, and that Theorem B and Lemma S7.2 extend, with larger error terms and for keys in $\mathcal{K}$, to the ring route, which shows $\theta_0$ and its policy.

The ring route's attraction is its size. In a merged block of 910 payments, a shielded payment without memos takes 902 bytes (S10). In [the prototype's encodings](../../code/systems/logged-ledger-theorems-pruning/route_bytes.py), a withdrawal then takes 965 bytes, and a deposit on the ring route 1,180. A signed deposit takes 18.2 kB with SLH-DSA-128f, or 8.9 kB with SLH-DSA-128s. Either way the amounts, the graph and the route are public, and one key links an account's spends.

Theft does not need the term of A(b) for the KEM's failures, so at these two sets the term $`U\,\mathsf{euf}`$ decides the bound of Proposition S6.7(b). With $\mathsf{euf}=T2^{-128}$ and $U=2^{30}$ it [reaches 1/2](../../code/systems/logged-design/losses/losses.out) at 97 bits, and it starts at $2^{-30}$ after $2^{68}$ of honest work, or $2^{-20}$ after $2^{78}$ of scans. With $\mathsf{euf}=T2^{-192}$ it reaches 1/2 at 161 bits, and A(b) decides again. A deposit then [takes](../../code/systems/logged-ledger-theorems-pruning/route_bytes.out) 17.3 kB with SLH-DSA-192s, or 36.8 kB with SLH-DSA-192f.

Coins here move only inside bundles. *Bare* payments, with no bundle or $vbal$, are outside our theorems, and would need at least these rules. Such a payment takes an id. Its txid is tq of the network, branch, expiry, $tp$ and total taken, which V tests. Its fee is its inputs less its outputs, must reach a minimum, and is added to the coinbase's cap.

### What Lean proves

[The Lean development](../../lean/systems/logged-ledger-theorems) has an executable validator with undo, which keeps names, roots, frontiers, epoch trees and mints. Lean compares it, from genesis and on any list of blocks and undos, with a validator that keeps the whole chain and undoes no deeper. The two give the same verdicts, and the pruned one builds the statements that its whole chain gives, both at one timing (Lemma 3: `pruning`, `pruning_trail`) and under rules B1–B8 with dates fixed in advance (Lemma S6.4(b): `branch_pruned`, `branch_trail`). The tests that read $pool$, $zid$, headers or the transparent state enter as bits that the two validators share.

The bounds on what V keeps cannot be shortened in general. On a toy chain the verdicts differ if names, roots, frontiers or mints are dropped [one block early](../../lean/systems/logged-ledger-theorems/Witness/PruneMutants.lean), and for names a double spend is accepted (`twice_mined`). They also differ if names or roots are [not held back at an upgrade](../../lean/systems/logged-ledger-theorems/Witness/SeamToy.lean) that moves timing (`seam_names`, `seam_roots`).

The steps of Lemma S6.4(b) given witnesses are `BranchLedgers.Par.Fm.four`, which assumes that the hash calls involved do not collide. A toy with an injective hash meets its hypotheses, with a spend across an upgrade that moves $\gamma$, $\Lambda$ and the depth (`BranchLedgers.Toy.toy`). [Other toys](../../lean/systems/logged-ledger-theorems/Witness/BranchRuleMutants.lean) break a guarantee once a clause is left out, three of the four on citing an anchor across an upgrade included (`needs`). For the fourth, Lean shows only that the cited root need not be among those kept (`needs_alive`). The composition with Theorem M, `branch_spec`, rests on the five hypotheses in Part 2 of [the list of assumptions](logged-design-premises.md), and takes the block proof's decoder as a parameter. The instances of these hypotheses are toys, with toy block proofs, and those that mine a payment run at one timing. Theorems R-L, C-L and F-L there give deterministic steps of Propositions S6.2 and S6.7 and of Theorem S7.1(a) and (b), with toy instances.

## S7. Devices, hosts and wallets

Devices and hosts here are stateless: their files are only a cache, and may be lost or copied. The danger for such a prover is to use the same randomness on two different statements. So each derives its randomness by hashing a secret with everything that the proof depends on, and a clone or a restored backup amounts to a repeated call. Below, $G(y,\cdot)$ is the oracle under a role used nowhere else, and $`[y]_j`$ is the first $j$ bytes of $y$. The values $fr$ and $fr'$ are 32 bytes each from the host's random generator, which we assume fresh only where a result says so.

### The wallet

Memos are outside consensus. Each published *wallet format* fixes a KEM and a layout, and has a distinct identifier $`par=[G(pid,\text{its name})]_8`$. Wallet software lists them all, or perhaps fewer for payees' addresses, and refuses any other.

An account's *viewing root* $vr$ gives three keys $ok,hk,og=G(vr,\cdot)$, and eight KEM key pairs $(dk_i,ek_i)$ from $G(vr,\cdot,i)$. The roles of $ok$, $hk$, the KEM keys and the values below also read a $par$. It is the payee's for a payee's memo, the input's own for an input, and otherwise the request's.

**Addresses.** An address comes from a *locator* $`lb=[G(hk,\cdot,fr)]_{16}`$, which gives a blind, a nullifier key, a secret word and a key index: $bl,nk,sa,i=G(vr,\cdot,lb)$. The payer gets the *address string* $(par,pk,ek_i,lb,sa)$, which has one encoding. Its *fingerprint* $fp$ is 32 bytes of $`H_{\mathrm{en}}`$ on the string, with $sa$ first.

**Payments.** Action $j$ of group $g$ carries *memo part* $J=2g+j$. For $J>0$ the payer computes

```math
(ct,ss')=\mathrm{Encaps}(ek;G(og,\cdot,\text{string},iv,J)),\qquad he=[H_{\mathrm{en}}(ek)]_{32},
```

```math
dg=H_{\mathrm{en}}(sa,ct,he,pk,lb),\qquad ss=[G(ss',\cdot,dg)]_{32},\qquad rcm=[H_{\mathrm{ch}}(ss\Vert\psi,\mu;J)]_{32}.
```

Here $iv$ is 16 bytes drawn with the plan, $dg$ has 64 bytes, $\psi$ identifies the group, and $rcm$ is the new note's randomness. The part has three fields: the value and 24 bytes of text, masked by $`H_{\mathrm{pd}}(ss\Vert\psi;J)`$; then $ct$; then $lb\Vert 0^3$, masked by $G(ss',\cdot,he,\psi,J)$. So the payee decapsulates, unmasks the locator, recomputes $sa$ from it, and only then reads the value. A filler's part is random bytes around a ciphertext to a throwaway key of its own.

This gives two levels of disclosure in the model of Theorem B. A key $dk_i$ detects payments to all the addresses that share it. The key with a string reads the payments to that one address. The split needs $sa$, which only the string shows, since other disclosures reveal $pk$ (Proposition S8.3).

**Change.** Part 0 is the wallet's message to itself. Its first field $sr$, masked by $G(vr,\cdot,iv)$, holds a *send record* for each other output: whether it is a filler, its value, the payee's $fp$ and 19 bytes of text. Then come $w\Vert 0^9$, masked by $`H_{\mathrm{pd}}(ok,\psi\Vert iv;0)`$, and $iv$. The change has $bl,nk=G(vr,\cdot,iv)$ and $`rcm=[H_{\mathrm{ch}}(ok,\eta;0)]_{32}`$ with $`\eta=H_{\mathrm{en}}(iv,w,sr)`$, so its commitment binds the send records.

A payer computes $iv$, $ct$, $ss$, $sr$, $ow_0$, $\psi$, the parts, $rcm$, $cm'$ and $m$, in that order. Different uses of the tags en, ch and pd take different numbers. Key generation and Encaps are seeded, and alike in all software.

**Mints** pay a *handle* $(ow,iv)$, with $bl,nk,rcm=G(vr,\cdot,iv)$, where $iv$ is now 12 bytes drawn like $lb$. Among $N$ draws one repeats with probability at most $N^22^{-97}$. The privacy model includes such repeats, which can tell accounts apart, since within one account and $par$ they give the same $ow$.

**Scan** runs *trials* on the chain: for change, with each $dk_i$ on every part of the right length, and for handles on mints. It *credits* a note if the zero bytes, $i$, the range and the commitment $cm$ all fit. It covers a seed's five solo accounts, or a shared account, under every $par$. No bit of a trial may reach a clock or a log.

A *rebuild* confirms whom a bundle with credited change paid. It tests a string against the send record, the opened part and $cm$. It refuses, with no verdict, a string of bad format, with a $par$ off Scan's list, or with another $fp$.

### The device

The device does not take the txid from the host. It rebuilds it from the plan, and shows the user what it hashed.

Every call shows the account. A seed has five solo accounts, and the device refuses any other solo account and any $par$ off its list. Handles belong to the fifth or to a shared account. On the user's approval, pairing with a host gives that host $vr$ and the key's leaf. The call Approve, for group $g$, runs as follows.

1. It takes one policy. A solo policy is rebuilt from the seed. A shared one comes as a roster (below), with $2\le t\le N$, rising leaves and no padding leaf. The device rebuilds its own line of the roster, computes $vr$ from the roster, and demands a real input and no transparent one ($id=0$).
2. It rebuilds all groups. The inputs are distinct, and they and the change lie on the policy's keys. Outputs and parts come from whole strings, or are fillers, which are hashed whole. There is one $`l_{\max}`$, the running sum $\sigma$ is 0 at group $C-1$, and groups after the first have $`w=v'_0`$ and $cap=0$. Exactly $t$ groups take a seat. They lie below $R$, their seats are distinct and below $N$, and group $g$ takes the device's own.
3. It parses $tp$ and computes $id$. It tests $pid$, the branch, $par$, its firmware id $bid$, each $ek$, ranges, all of V1 that reads only signed data, the expiry of (C4), both balances, and that $cap\le w$ covers the minimum fee at $p=1$.
4. It shows, as hashed, the payees' fingerprints, values and texts, $vbal$, $tp$, $cap$, the last height, the branch, the role, the account or its name, $t$, $N$, its seat and $m$.
5. On the user's approval it computes $vk$ and $rk$, and replies as in Section 3.

With no real input, the policy's digest $kd$ is a throwaway's and is not tested. Then $t=1$, and group 0 takes seat 0, whose approval proof the host makes. The change goes to the device's own solo account, that of the transparent signing key, and the device signs for no other. On the ring route $kd$ is instead the device's own $kd^{\circ}$, rebuilt, and $\sigma$ is 0 at group 0 rather than $C-1$.

### The host

The host starts from the user's *intent*. This holds everything that $m$ or a group's digest $D_g$ reads and that the host does not draw, including dated ids, with the coins' key names and values. It names the signers and their $bid$, and has a bit that says whether proving is *lent* to another party, which needs a real input. It may also name a root that the plan must extend, which only the key $ck_0$ reads. A *build* is a whole hash of the host's code.

**Planning.** The key $ck_0=G(hk,\text{branch},\text{build},fr,\text{intent})$ gives, through $G$, the orders, $iv$, the fillers, the blinds $\theta_g$ and $k_g$ (reading $g$ and $vk$), and throwaway keys and policies. The bundle has $R=\max(t,\min(C,2))$ approval proofs, where the 2 is V1's and goes by branch. Signer $i$ sits in group $i-1$. Groups $`t\le g<R`$ take no seat, and the host at once makes their approval proofs under throwaway keys, which are never lent. Their randomness reads $hk$, ty, the build, $m$, $g$, $k$ and the key. From group $R$ on, $vk=0$. A request has one encoding, fixed by the plan and $g$, and is padded in transit to a length set by $n$, $tp$ and a roster of 16 lines.

**Proving.** A dummy's secret is $s=G(hk,\theta_g,m,2g+j,fr,tr)$, at the first try $tr$ whose names are distinct and not yet inserted. The key

```math
ck_1=G(hk,\mathrm{ty},\text{build},fr',x,\text{all witnesses except }ke)
```

gives each group's $\nu$ and $ke$ of clause 6. With the group's ports it also keys the tape, drawn from $G$, that supplies the masks, the salts and the first digest's key.

**Releasing.** The host reads names, paths and headers from its own chain, and rehashes $hist$ from the subroots that it uses, to match the header. It must hold all the approval proofs or run the plan's build. It tests the relation before proving and Check afterward. It releases nothing if any of this fails, or if at the tip a real input's name is inserted or a coin is spent. A wiped host must pair with its device and call Key again.

The host also has these defaults.

- The anchor is picked last, and it and the notes and coins lie 10 blocks below the tip. There is no expiry, except for signed coins. The fee and $cap$ depend on $n$ and the bytes.
- $`l_{\max}`$ is the anchor at planning time, rounded down to a multiple of 1,024, plus 2,048. The user may ask for more, if the plan is not lent.
- A release that the host still has is sent again. Except in retries and sweeps, the host skips notes named in such releases or in checked releases in the mempool. It breaks ties by $G(hk,\cdot,fr,cw)$.
- It plans and releases only on the next block's branch, and asks for no approval in about the last 20 blocks of a branch.

A payment caught by an upgrade must be approved again, though a fork could revive the old one. The retry can share a note with each earlier try or, if the schedule keeps timing, wait as in Theorem S7.4. We leave open whether a solo account, if all its earlier approvals came well before $h_0$, could instead read its send records under $`rt_{h_0}`$ and prove an unlent, unseen retry only on roots that extend that one.

### Founding a shared account

Suppose that three people want an account that any two can spend from. Their devices remember only their seeds, and talk only through hosts, which could swap in keys of their own. So each device writes its own key into the list that it is given, and shows a digest of the result. If the three screens agree, and show three different seats, the list holds all three keys. The device cannot remember that this check took place, so it issues a receipt, and shows no address without one.

A member's *line* is its key's leaf and a 32-byte share, both derived from its seed and the account's name. The call *Pair* shows the name and, on approval, gives out the line. The *roster* is the name, $t$ and the $N$ lines, and $vr=G(pid,\text{roster})$. Each member keeps it in a *store* that no host can write.

Every other call except Approve gets bytes $X$, meant as a roster of $N$ lines, and a seat, which it refuses unless it is below $N$. It writes its own line at that seat, tests that $2\le t\le N\le 16$, that the leaves rise and that none is padding, and shows the name, $t$ and $N$.

- *Confirm* reads $X$ from the store, and also shows the seat and $Wd=G(kd,X)$. Here $X$ is as it was read, and $kd$ is the digest of the roster with the device's line written in. All $N$ members compare all 32 bytes and see that their seats differ. When its user answers "equal", the device gives the store the receipt $\tau=G(\text{seed},\cdot,pid,\text{name},Wd)$.
- *Addr*, which shows an address, needs the $\tau$ for the name and $Wd$ that it computes from its own $X$ and seat.

Approve needs only the roster with its own line, in the request's one encoding, and never reads $X$ or a cache. Hosts test Key's answers against the leaves. Solo keys take no roster, no byte of a plan reads a seed, and $U$ counts every pair of seed and name that is called.

**Theorem S7.1 (founding).** Let the seeds of all but $`t'<t`$ of the $N$ intended members, the *honest* ones, be fixed in advance as never revealed. Suppose that stores are only added to, even after a failed comparison, and that names are never reused. Suppose that "equal" is answered only on the intended name, $t$ and $N$, when all intended members' screens do agree and show distinct seats. Let payers take strings from honest members' screens, under that name, and pay them under a logged $m$. Then the following hold, except with probability at most the bound A(b) plus $T^22^{-255}+UT2^{-256}$. Only (c) needs the term $\mathsf{miss}$ of A(b), which pays for failures of Decaps and is taken here for shared accounts.

- (a) If an honest member has a receipt, the roster has the intended $t$ and $N$, and each honest line at its own seat. With two or more honest members, it equals an $X$ in every honest store.
- (b) Notes paid to the account, and their change, lie on the $kd$ of such a roster. They move only after $t-t'$ honest approvals of $m$.
- (c) Scan finds them from that roster. Under the hypotheses of Proposition S6.2, $t$ honest seeds, that roster from anyone, archives and a fee are enough to sweep them.

*Proof.* Set aside the events of A(b), and add to them a collision on 62 bytes among the devices' own calls of $H$. The finder for those events sees such a collision in time $T$, so the bound is unchanged. Set aside two more events. Two answers of $G$ may agree on 32 bytes, which has probability at most $T^22^{-257}$. Or someone may query $G$ on an honest seed, or guess a receipt that was never issued, at $UT2^{-256}+T2^{-256}$.

(a) An honest receipt was issued on the answer "equal", so each honest device computed the same $Wd$, which fixes $X$ and $kd$. In turn $kd$ fixes $hv$, then $vr$, and so one roster $X'$, whose name, $t$ and $N$ the users read. Each honest line stands in $X'$ at its device's seat. These seats differ and the leaves rise, so the honest leaves and seeds differ, and $t'$ seats are left. A device changes $X$ only at its own seat. So with two honest members, $X'$ agrees with $X$ outside one seat and also outside another, and $X'=X$.

(b) A string that was shown passed the test of a receipt, so it lies on the $kd$ of such a roster. Name that roster's policy, in which at most $t'$ seats are not held. By steps (iv) and (v) of Theorem A's proof, a spend takes $t$ seats, and the keys of at least $t-t'$ of them logged its $m$. The hops of that proof still apply, since $vk_i$ enters the roster and $kd$ only as a string. Change lies on the inputs' $kd$, by step (ii) and the device's tests. Approve needs no receipt, but $id=0$ gives $vbal\ge 0$, so a false roster keeps only what already lay on it.

(c) Scan runs on $vr=G(pid,\text{roster})$, for the roster of the call Addr that showed the string, and Lost is among the events of A(b). The $t$ devices rebuild one $m$, and Proposition S6.2 applies. ∎

A second comparison under one name can give a second roster, if the other $t'$ members change their lines. The theorem holds for each, and each has its own notes. Members approve in any order, with one message each. If one drops out, a new plan is needed, which must share an input with the old one or wait until that expires. If every store is lost or withheld, and so is one seed, the roster cannot be rebuilt and the notes are lost.

### Paying once

A user approves a payment, and then the host loses its files. The payment is not on chain, but a release may still be on its way. If the user tries again and the host picks other notes, both payments can be mined. This is *paying twice*. It is not a double spend, so no validator will stop it.

The remedy is that every plan has a last anchor $`l_{\max}`$, and cannot be mined from height $`l_{\max}+\Lambda`$ on. So the user waits until every old plan is dead, and then reads their own send records off the chain. What needs proof is that this works even if the chain forks afterward.

In the next three results, $p$ and $q$ are plans made by honest host code, with one request, from anyone, for each ring and seat. A *deposit* is a plan with no real input, and a *loan* hands a plan to an outside prover (the move Job of Section 7). A plan is *private* if it is not lent, its host proves it, and its disk, witnesses, requests and link to the device are unseen. We also ask of a private plan that $hk$ be hidden, or else that every $fr$ and $fr'$ be uniform, unseen and read only through $G$. The ring route shows a blind, so a deposit on that route is never private.

Which plans are private is fixed when they are made, since the proof of Lemma S7.2 simulates their releases from the start. If the attacker may choose later what to see, we draw one plan before the run, simulate it alone, and stop once it is no longer private. As in A(d), this multiplies every term of the lemma but the $T/W'$ in $\varepsilon_0$ by a bound, fixed in advance, on the number of plans.

The txid does not cover the anchor, so whoever has a plan's witnesses and approval proofs can prove it again at another anchor. We first show that seeing a release of a private plan does not give anyone that power.

**Lemma S7.2 (private plans).** On any list of valid chains, an $a_g$ of a private plan appears as a descriptor only with the core and roots of a release made by its host, or by a copy of that host. This holds except with probability

```math
\varepsilon_0+12\,\mathsf{prf}+T^2(2^{2-8d}+2^{-251}),
```

with one more $\mathsf{prf}$ in the first stage (S9.1). Here $\mathsf{prf}$ is the advantage against $H$ as a keyed function, defined below, and a stub's digests have $d$ bytes.

*Proof.* The values $ck_0$, $s$ and $ck_1$ are answers of $G$ on inputs that hold unseen fresh bytes or a hidden $hk$, and the bit for lending separates $ck_0$ from the key of any loan. So we can make them uniform. The approval proofs stay real. They read the blinds $\theta$ only through $G(\text{request})$, which is private until some query contains $\theta$ (one $\mathsf{prf}$).

Each release has witnesses under its own roots, so we can simulate its group proofs as in hop (3) of S8. This costs one $\mathsf{prf}$ for the salts. It costs $`8\,\mathsf{prf}`$ and the term in $d$ for the event that a query to be programmed has already been made. No test of the host or the device depends on $\theta_g$, which is now read just once, as a prefix in the hash $B_g$ whose name is $a_g$. So we can *plant* $B_g$, that is, replace it by $`H_{\mathrm{pl}}(s^{*})`$ for a fresh $`s^{*}`$ and a tag pl that no relation uses ($`2\,\mathsf{prf}`$).

This game obeys (Pg), the extractor's rule on programming $G$. Take the first other bundle that shows such an $a_g$, and select that group for extraction. Every programmed query contains digests of a release's core and roots, so the group's queries are untouched. Unless the short hashes collide (Sc), its port is the planted value, which its witness computes under the tag B. That is a collision, and Theorem M applies. ∎

The lemma does not extend to loans, to couriers who read requests, to the other members of a shared account, or to a weak $fr$ when $vr$ is known.

Forks come next. Every bundle leaves a change note in the tree, so a root remembers what was mined below it.

**Lemma S7.3 (equal roots).** Let two valid chains have the same root at anchor $l_0$. Let $p$ be private, or have a real input on a named policy with fewer than $t$ seats not held. If $p$ is mined below $l_0$ on one chain, then it is mined below $l_0$ on the other, with its change credited and its send records true. The error is that of Lemma S7.2 and of A(b), taken on both chains as one list, with two bundles named. The term $\mathsf{miss}$ drops out, since the trial for change runs no Decaps.

*Proof.* Apply Theorem M to both chains at once, and suppose as in Theorem A's proof that no two distinct calls of $H$ collide, among V's on either chain and those of the witnesses. Equal roots then give the same leaves below $l_0$, so both chains have $p$'s change. Its maker on the second chain makes the same call to $`H_{\mathrm{cm}}`$, and so has the same $\psi$. It is not a mint, whose $\psi$ takes another number under bn. So it is a bundle with every $a_g$ and $B_g$ of $p$.

If $p$ is private, Lemma S7.2 makes that bundle a release of $p$. Otherwise its ring lies on the named $kd$, by step (v) a held key logged its $m$ with these $B_g$, and there is only one request for that ring and seat. Scan reads the same leaf and, through $m$, the same part 0 on both chains. ∎

Now for the wait. Call a plan *near* if $`l_{\max}\le l+2048`$ for the anchor $l$ at planning time, as it is by default. If every anchor so far is at most $`h^{*}`$, a near plan can cite at most $`h^{*}+2048`$, and that anchor lives for 4,096 blocks. So the plan's last height is $`h^{*}+6143`$, and anchor $`h^{*}+6144`$, which comes 5.3 days later, lies above it.

**Rule** (for a stateless host). A *doubt* is the user's statement that a debt may have been approved before. Every retry is one.

1. On loading its files, on noticing a loss and on a doubt, the host erases its cached secrets and voids its requests before it proves anything. A wipe is followed by a restore.
2. Each doubt takes its own height $`h^{*}`$, which bounds every anchor sent, proved or planned so far, on any host and any fork. That it does so is an assumption about the user's view or clock. It is kept off the disk, and is void at the next approval for that debt.
3. Before that approval, the host scans up to an anchor $`l_0\ge h^{*}+6144`$. It shows the user, as *rows*, the $tp$ and send records of every change credited below $l_0$, even of value 0, on all accounts and $par$.
4. A send record is *sure* if its bundle inserts the name of a credited note. Any other counts as paid until its own rebuild, on its own $fp$, fails.
5. The new plan $q$ is private. The host and its copies prove it only at anchors from $l_0$ on whose trees extend the scanned $`rt_{l_0}`$. Its secrets include $l_0$ and that root.

**Theorem S7.4 (paying once).** Let the host keep the Rule, and let $\Lambda\le 4096$. Let $p$ and $q$ be on solo accounts of one seed, all scanned, with keys in $\mathcal{K}$. Suppose that the host's views of the chain are valid, writes are atomic, loans are near, every $fr$ is fresh and every $par$ is listed. Let $p$ be made before the doubt, and be one of:

- a near plan with a real input, even if seen, lent or cloned;
- a near private deposit;
- a private plan made on $q$'s host, which no host or copy proves after the doubt.

If $p$ and $q$ are mined on one chain, then $p$'s true send record was shown, whatever the forks, and a true record passes its rebuild. The error is that of Lemma S7.2 and of A(b), taken on three chains as one list, with one proof's record selected for each $(q_1,g)$. Again $\mathsf{miss}$ drops out, since rows and rebuilds run no Decaps.

*Proof.* The three chains are the one that holds both plans, the view that was scanned and the view on which $q$ was proved. As in Lemma S7.3, V's calls on them do not collide. By Lemma S7.2 the mined $q$ is a release of the host or a copy, so the first chain has a root that extends the scanned $`rt_{l_0}`$. Each block is a subtree of the note tree, so its root at $l_0$ is the scanned one.

If $p$ is near, clause 3 of the relation gives it an anchor $`l\le h^{*}+2048`$. Otherwise Lemma S7.2 makes it a release from before the doubt, with $`l\le h^{*}`$. Either way it is mined below $l_0$. By Lemma S7.3 and A(c), the scanned view also has it, with its change credited, so its row was shown. Lemma S7.2, or the logged $m$, makes its memo parts those that the device built. ∎

On a ledger with a longer $\Lambda$, the wait becomes $2048+\Lambda$ blocks. Upgrades that move timing, for instance by changing $\Lambda$, lie outside the theorem.

The theorem shows the user a record, and relies on them for the rest. If no doubt is declared after a loss, or $`h^{*}`$ is false or stale, the retry can be approved while the first release is still alive. If the rows go unread, it is approved in spite of them. A device that signed a blank send record would leave no row to read, which is why Approve computes the records itself. In [runs of the prototype](../../code/systems/logged-ledger-theorems-pruning/pay_twice.py), the payee is paid twice in each of these cases, and once when the Rule is kept. The theorem does not cover plans that a clone makes after $`h^{*}`$, a lent $q$, malicious hosts or shared accounts, and does not promise that $q$ is mined. The host's times, anchors, choices of notes and refusals lie outside Theorem B.

Five days is a long time. It is an open question whether most of the wait can be saved by sweeping all notes, which links them, or by keeping an intact and unseen disk of past plans.

[Lean proves](../../lean/systems/logged-design-premises) Lemma S7.3 (`carried`, `Guarded.is`, `credited`) and that Theorem S7.4's record is shown (`once`, `wait_suffices`), given witnesses and at one timing. In place of error terms, it assumes the conclusion of Lemma S7.2, that no hash calls collide and no approval proof is forged, that held keys log only $p$'s own $m$ for its ring, and the Rule as conditions on rows and anchors. Toy chains meet these hypotheses, one with a fork after the scan (`once_fork`) and one at the design's timing, where $p$ is mined at height $`h^{*}+6143`$ (`once_at_size`). There a wait of one block less shows no row (`not_once1`).

### Later quantum readers

A chain is public forever, so a payment should stay private from someone who records it now and gets a quantum computer later.

In Theorem B, which S8 sketches, a classical *environment* $\mathcal{Z}$ drives the honest wallets by *moves* and plays everyone else. It tries to tell the real ledger from an ideal one, in which a simulator Sim writes every byte from a listed leak. Its advantage is at most $\Delta+\varepsilon$. Here $\Delta$ pays for replacing secrets by random values, and $\varepsilon$ for the *halts*, bad events such as a forged payment. A reader who arrives after the last move is too late to forge anything. So $\varepsilon$ stays classical, and only the primitives that hide data must resist the reader.

**Theorem S7.5 (later quantum readers; sketch).** Let $G$ and $G'$ be ideal, without S5's reduction to hash calls, and let accounts be solo (for shared ones, see S9.7). Let $\mathcal{Z}$ be classical up to the last move, and then run a quantum reader that makes $Q$ queries in $D$ parallel layers. The reader may still call Scan and S8's disclosures Show, View, Pak, Tell and List, classically and on addresses already drawn, but may not ask for a rebuild. Let $C_k$ bound the number of *hidden keys*, the secrets under which honest parties call $G$, including those of trials and the $dg$ of S8's hop (4).

Then Theorem B holds with the terms $\mathsf{prf}$, $\mathsf{prp}$, $\mathsf{cca}$ and $\mathsf{wano}$ of $\Delta$ taken in reading (Lt) of the Assumption below, and with

```math
8DQC_k2^{-256}
```

added. Everything else, including $\varepsilon$, stays classical. Proofs of which Sim is never told add a further classical $`8\,\mathsf{prf}+T^2(2^{-250}+2^{2-8d})`$, by Lemma 8 of [the last step of the privacy argument](../zero-knowledge/privacy-theorem-last-step.md).

*Proof sketch.* Follow Theorem B1 of [the quantum privacy reductions](../quantum-proofs/quantum-ledger-privacy.md). Halts are events of the classical phase, so the replays that bound them never start the reader. Covers are public functions of the proofs below them.

The reader can, however, query $G$ in superposition at points that S8's hops have changed. By Lemma P1 there, changing $G$ on a set that holds each point with probability at most $\delta$, given everything else that the reader gets, costs $4DQ\delta$. We pay this once for the hidden keys, with tape keys indexed by request, once for the uniform $ss'$ and once for the uniform $dg$. The three $\delta$ sum to at most $2C_k2^{-256}$. Honest parties call Decaps and AES only classically. Sim writes only challenges, at points not yet queried, which meets (Pg). ∎

**Assumption (the games, and three readings).** In each of five games a program meets a challenger in world 0 or world 1, and outputs a bit. Its *distance* is the absolute difference between its probabilities of output 1. Each symbol below is the largest distance of the programs that our proofs build, which are explicit and take no advice, over all published wallet formats. We assume that each symbol, times its factor in a bound, is small. The figures of Section 9 and S9 use ideal values for $\mathsf{prf}$ and $\mathsf{prp}$.

Challengers are classical, use true randomness and call none of $G,G',G''$. The key pairs $(dk^0,ek^0)$ and $(dk^1,ek^1)$ belong to one wallet format, and come from independent uniform seeds.

- $\mathsf{prf}$. The challenger holds up to $T$ independent uniform 32-byte keys. A call names a key, the rest of an input of $H$ (tag and number included) and an output length. World 0 returns $H$ with that key as prefix. World 1 returns as many leading bytes of a random function's value, with an independent function for each key. A longer uniform prefix, such as a digest, counts as a key followed by bytes that the program draws. In $`\mathsf{prf}_1`$ there is one key.
- $\mathsf{prp}$. World 0 gives AES-256, under one uniform key, on the three fixed blocks of Section 3's map $F$ or the seven of $P$. World 1 gives as many distinct uniform blocks. There are no calls.
- $\mathsf{cca}$. Let $(ct,ss')=\mathrm{Encaps}(ek^0)$. The program gets $ek^0$ and $ct$, with $ss'$ in world 0 and a uniform string of that length in world 1. It may call Decaps under $dk^0$ on anything but $ct$.
- $\mathsf{wano}$. In world $b$ the program gets both public keys and the $ct$ of $\mathrm{Encaps}(ek^b)$, without its key. It may call Decaps under either secret key on anything but $ct$.
- $\mathsf{wcpr}$. The program gets both public keys and the $ct$ of $\mathrm{Encaps}(ek^1)$. In world 0 it also gets the decapsulation under the wrong key, $\mathrm{Decaps}(dk^0,ct)$, and in world 1 a uniform string of that length. It may call Decaps under $dk^0$ on anything but $ct$.

The readings differ in which programs they allow.

**(Cl) Classical.** Programs are classical, take time $T$ and draw the oracles lazily. This reading serves Theorems A and B, S6, S7.1–S7.4, S8 and S9.1. In S7.5 and S9.7(a) it serves $\mathsf{wcpr}$, $\varepsilon$ and the term for untold proofs.

**(Lt) Later readers,** for the other four games in the $\Delta$ of S7.5 and S9.7(a). A classical phase of time $T$ makes all the calls to the challenger. A second phase gets its state, runs the quantum reader once, in time $`T_{\mathsf{q}}`$, and outputs the bit. It answers the reader's classical calls from data that the first phase computed and kept. Answering the $Q$ queries takes a further $t_s$, for a total of $`T+T_{\mathsf{q}}+t_s`$. Section 2 of the quantum privacy reductions gives three ways to answer them:

- (a) by the first phase's table, laid over a $2Q$-wise independent function;
- (b) by one key of a function that stands for the oracles in both phases, under separate tags, with lookups among the programmed points. Each swap between it and the oracles adds to the bound $\mathsf{qprf}$, its distance from a random function under calls in superposition. This is a further assumption, and is not about $H$;
- (c) by those lookups alone, the program being given oracles in both phases that are independent of the challenger.

**(Qt) Quantum throughout,** for S9.6(b) and S9.7(b) and (c), $\mathsf{wcpr}$ included. Programs are quantum from the start, and simulate the oracles as in Section 3 of the same page. Their time is $\tilde{O}(T)$ with addressable memory, or about $T^2$ on plain circuits, and $2^{b_1+11}$ more for $`\mathsf{prf}_1`$.

In no reading is the challenger called in superposition, though a quantum phase may run the public code of $H$, AES and the KEM that way. The KEM's failure rate $\mathsf{cor}$ and the largest probability $\mathsf{sm}$ of any one ciphertext are the same in all three.

**Sizes in reading (Lt).** On the full chain of Section 7, each of $2^{33}$ KEM keys tries up to $2^{39}$ parts, which brings $C_k$ to about $2^{72}$. With $D=Q$, the term that S7.5 adds then [reaches 1/2](../../code/systems/logged-ledger-theorems/kem_terms.py) near $Q=2^{90}$.

The KEM's terms give out no later. A quantum search over the 32 bytes from which ML-KEM encapsulates succeeds with probability about $4t^22^{-256}$ in $t$ tries. So at each parameter set of ML-KEM, $\mathsf{cca}$ and $\mathsf{wano}$, under their factor $2^{73}$, reach 1/2 by time $2^{89.5}$, if a try counts as one step. For ML-KEM-768 the quantum core-SVP estimate, $\lambda=165.6$ read as in Section 7, gives $2^{90.6}$, so the search comes first. These times are the total $`T+T_{\mathsf{q}}+t_s`$. In way (a), $t_s$ is about $Q(T+Q)$, so with [the $2^{83}$ steps of scans](../../code/systems/approval-count-bounds/honest_work.out) on this chain the bound covers a reader of at most about $2^6$ queries.

[Zhandry](https://eprint.iacr.org/2012/182) separates classical from superposed calls to a PRF, and [Bindel et al.](https://eprint.iacr.org/2018/903) study attackers that turn quantum in a second stage. [Daemen et al.](https://eprint.iacr.org/2024/1618) analyze keyed TurboSHAKE as a PRF. For ML-KEM-768, [Almeida et al.](https://eprint.iacr.org/2024/843) give a machine-checked proof of IND-CCA security (Theorem 6), after the analysis of its transform by [Hofheinz, Hövelmanns and Kiltz](https://eprint.iacr.org/2017/604). The game $\mathsf{wano}$ is the weak anonymity of [Grubbs, Maram and Paterson](https://eprint.iacr.org/2021/708), and [Bao and Pan](https://eprint.iacr.org/2026/396) give reductions for it and for $\mathsf{wcpr}$ in the same set (Theorems 4 and 6). These theorems on ML-KEM treat classical attackers in the random-oracle model, so they bear on reading (Cl).

For quantum queries to the KEM's hashes, [Maram and Xagawa](https://eprint.iacr.org/2022/1696) prove round-3 Kyber anonymous. Lemma X in Appendix D of [the standard-parts design](standard-parts-design.md) brings ML-KEM-1024 under Theorem 4.1 of [Xagawa](https://eprint.iacr.org/2021/1323) on strong pseudorandomness, and twice that advantage bounds each of $\mathsf{cca}$ and $\mathsf{wano}$. Under the factor $2^{73}$ of Section 7, the square root in Lemma X(c) makes this bound vacuous by $2^{26}$ queries.

## S8. Privacy: a sketch of Theorem B

Merge proofs and block proofs make no attempt at zero knowledge. They need none, because they use no secret. Once the wallets' proofs are simulated, Sim can run the real merging code on them. What remains in view is which proofs were merged with which, and we come back to that after the sketch.

### The model

We summarize the model and its halts, which Sections I.1 and I.2 of [the last step of the privacy argument](../zero-knowledge/privacy-theorem-last-step.md) state in full. Besides Section 7's assumptions we use those of Proposition S6.1, and $\mathsf{prp}$ on seven blocks. Lemma S7.2 borrowed only hop (3)'s simulator and hop (5)'s planting, and does not depend on the model.

In the world Real, the moves of the environment $\mathcal{Z}$ run the code of S7. In Ideal they go to a trusted party $\mathcal{F}$, which keeps the secrets and the books. It passes data to the simulator Sim by a TELL, after which they are *told*. A move that does not involve Sim is *silent*. When a release reaches $\mathcal{Z}$, Sim is told its leak Lk. This holds public numbers such as the fee and the anchor, certain open values, and *symbols*, which show only whether two plans, releases or nullifiers are the same. Sim's randomness $\Xi$ is indexed by symbol.

Users disclose some things on purpose: an address string (the move Show), a KEM key (View), the keys $ak,nk$ behind an address's $pk$ (Pak), a note's $pk$, value and $rcm$ (Tell), or a lent plan (Job). So each such secret is marked, once and for all, *open* or *closed*, and only open ones can be disclosed. Accounts are marked too, and derived values take their marks from their sources, as $\theta$ and $k$ do from their plan. The nullifiers of a credited note can be disclosed whatever its marks (List).

An output to an honest address is *open* if $dk$ and $sa$ both are, *half* if only $dk$ is, and otherwise *closed*. An address is *payable* once its string is told.

*Carriers* are the honest mergers and block provers. They get releases from wallets or *take* bytes from $\mathcal{Z}$, and perform the operations of Proposition S6.1. Merge proofs made in one *batch* share Merkle roots, built by a *keeper*. An object's *history* $\mathcal{X}$ is everything that went into it, including what was cut and the rest of each batch. When the object is published, Sim is told the Lk of each release in $\mathcal{X}$, and the carriers' moves there, which are its *shape*. Uniting two objects is silent only if neither history holds taken bytes, and any two of their merge proofs with the same slots are the same by symbol. Otherwise Sim is told as if both were published.

$\mathcal{Z}$ posts the blocks. A bundle in a valid block is of case (a) if it has the core and roots of a told release, of case (b) if it has the txid of a told open plan and keeps within its $cap$ and $`l_{\max}`$, and otherwise of case (c), foreign.

### Halts

Real compares bytes where $\mathcal{F}$ compares symbols. Suppose that $\mathcal{Z}$ got an honest note's nullifier mined in a bundle of its own. The real wallet would see the note as spent, and $\mathcal{F}$ would not. We halt the game at such events. They chiefly concern *terms*, honest values that should appear only where wallets put them. The terms are the values $y_f$ behind the nullifiers of notes once credited, each $cm$ whose owner field $ow$ is closed and, in closed plans, the $B_g$ and the dummies' $y_f$. In brief, the seven halts are these.

- *Stray.* On a valid chain, a mint or a bundle not of case (a) shows a term, its name or a plan's list $(a_g)$, other than by faithfully carrying out an approved open plan. Or a $cm$, a plan or a spend repeats.
- *Meet.* Two terms, names, fingerprints, open $ow$ or honest keys $vk$ agree where they should differ.
- *Collision.* Calls of $H$ on no closed key collide, plants aside, or two digests of $G$ or $G'$ do.
- *Stale.* A query from $\mathcal{Z}$ holds the first digest of an honest proof before it is told, or two honest tries share one.
- *Guess*, *Early* and *Blind.* $\mathcal{Z}$ hits on a secret that it was not told: a plan's $\eta$ in a posted part 0, a locator in another posted part, or a $pk$, locator or closed $sa$ in an address string.

The tests take time $T$ and never read a closed key, so they survive when we replace those keys. Game 0 is Real with the tests added, and Real gives each output bit with at most the probability that game 0 gives it or halts. So the advantage is at most the cost $\Delta$ of the hops below, plus the probability $\varepsilon$ of a halt in the last game.

Five more events end the run, and are paid for once each in $\Delta$. They are a failure of an honest prover (Stop), a repeat in honest randomness, a repeated or anticipated ciphertext, the fit in hop (2), and the success of a trial that a hop drops.

### The hops

In the costs, $W_d$, $`W^{*}`$ and $W'$ are work factors for collisions of $H$. The number $U$ bounds the keys and the pairs of account and $par$, and $N_c$ counts plans, parts, keys, addresses and rebuilds.

**(0) Delay.** Devices, provers and carriers are functions of their inputs and of the oracles, which answer alike at any time. So we compute bytes only when they are first told, and answer silent moves from the tests that $\mathcal{F}$ runs on symbols. This uses completeness, and costs Stop, with $T/W_d$. When two objects are united silently, merge proofs that are the same by symbol have equal bytes. Any others differ in their slots, or the move would not be silent, and so they differ, through the labels, in $q_1$.

**(1) Derived randomness.** The values of $G$ under the seeds, $vr$, the device's key $tn$, $hk$, $og$, $ck_0$, $ck_1$ and the tape keys become uniform. (A shared $vr$ is hidden because part of its roster is.) We index them by symbol. So $k$, throwaway keys and the tapes of approval proofs (one $\mathsf{prf}$) go by plan and $g$, while $ck_1$ goes by release, and for open plans also by $x$.

No tape is reused on different data. Hosts rehash $hist$, so the roots fix the tables used, and a tape meets one statement, table and witness. Provers take the least nonce, so it also meets one string of challenges. A plan that passes its tests has witnesses, as in the step on Frz in the proof of Theorem A, so the tests inside moves can give way to those of $\mathcal{F}$. Each $iv$ is new in its account and unseen until told, so $sr$ is uniform, and $\eta$ and the randomness of Encaps are new.

We also drop each trial on a mint that was appended in a block posted before its handle was told. The trial compares $ow$, and until then nothing else reads that $rcm$. So redrawing $rcm$ until a hit recurs gives a collision, at a cost of $`2T/W^{*}`$, as in S8 of [the flat ledger's supplement](flat-ledger-theorems-details.md).

**(2) Ciphertexts.** Enter the $ct$ of honest outputs in a table, under their keys and, for rebuilds, their randomness. Using the table in place of Decaps costs $\mathsf{cor}$, and $\mathsf{sm}$ for ciphertexts that repeat or are guessed. Drop the trials under other keys at honest outputs ($T/W'$). Then take the outputs under a closed $dk$ one at a time, sending other ciphertexts to Decaps. Make $ss'$ uniform ($\mathsf{cca}$), and move $ct$ to a fresh key ($\mathsf{wano}$), as in a filler. These $ss'$ are now hidden keys of $G$, so every closed output has a uniform $ss$.

$\mathcal{Z}$ may copy such a $ct$ away from its output's *own position* $(\psi,J,\text{part},cm)$. The copy credits a note only at a halt, so we keep that test and refuse the copy. We may then run Decaps on it, for payable locators only, as Sim will. That changes nothing unless the three zero bytes and such a locator fit, which under a uniform key ($\mathsf{wcpr}$) has probability $N_c^22^{-152}$.

**(3) Proofs.** Up to eight groups, an *octet*, share their challenges. Simulate each octet of a closed plan from its statement and ports, once per release symbol. Untold octets are simulated too, so that Stale can be tested, but $G$ is programmed only at the TELL. Likewise simulate all approval proofs of honest keys and of closed plans from $(m,g,rk)$, once per plan and $g$.

To simulate, draw the challenges first and program the new queries, with uniform grinding bits and links. A try whose grinding bits vanish has plain challenges with the true probability, and otherwise fails. Make the hashes of unopened columns uniform (one $\mathsf{prf}$, on the salts). Then apply honest-verifier zero knowledge, (Z1), group by group on disjoint tapes, and compute the column root $cr$, the heads and their paths as usual.

**(4) Keyed hashes.** By now each closed key of $H$ is read only as a prefix. Random functions replace $H$ under them in four layers, since some keys are derived from others.

1. First come $ok$, $sa$ and $ke$, which give pads, $fp$ and the encrypted witness $ce$. Each locator and $ct$ get one uniform $dg$. Only $G$ reads it, so it is a hidden key, and half outputs and foreign trials get a uniform $ss$ of their own.
2. A closed $ss$ gives a pad and $rcm$. As $\psi$ is new, a pad meets only one text.
3. Next come $\theta_g$, $bl$, $nk$, $rcm$ and $s$. Each $\theta_g$ has one input, so all that $B_g$ commits to drops out, and the next group's port $B'$ is a copy.
4. Last come each closed $ow$ and each closed $mk$, the key from which one note's nullifiers are derived, which is by now uniform.

A closed $k$ is read only in $rk$, which becomes uniform whether or not $vk$ is told ($\mathsf{prp}$, and 21 pairs of blocks that might agree). A closed account's $kd$ no longer shows anywhere.

**(5) Plant** each uniform term as $`H_{\mathrm{pl}}(s^{*})`$, for a fresh $`s^{*}`$. Do the same for $ak$ under a closed $bl$, and for each open $ow$ of a filler or under a closed $rcm$. A witness that computes any of these values now gives a collision.

So $\Delta$ has seven $\mathsf{prf}$, for the tapes, the salts, the four layers and the plants. It pays the KEM terms for $8UN_c$ pairs of ciphertext and key. It has $N_c^22^{-127}$ for repeated $iv$ and fitting locators, and $T^22^{-251}$ for guessed or repeated keys of $G$ and for failed nonces. No hop needs the proofs of $\mathcal{Z}$ to be sound.

**The last game is Ideal** until it halts. Sim, in time $O(T\log T)$, draws values by symbol, programs the points of all that is told, and makes closed parts as fillers. It runs the real code for open plans, corrupt devices, carriers and V, and the trials of payable addresses. Until a halt, notes correspond one to one with commitments, and a credited note's names are inserted only by bundles (a) and (b) that spend it, so the books of $\mathcal{F}$ give the real answers. Theorem I of the page on the last step proves this move by move, on one branch.

### Why halts are rare

We bound $\varepsilon$ on a run that draws proofs and tests Stale only at a TELL, and that tells everything at its end, however it ends.

Stale is bounded as in Theorem A, by giving each first digest's key a shadow key that is never shown. An octet's shadow is a prefix in $`\hat{d}_1`$ and, through it, in three calls up the tree, which costs $`2\cdot 4\,\mathsf{prf}`$. Collision and Meet, equal $vk$ aside, are collisions already counted in $\varepsilon_0$, or repeated random values, at $T^22^{-255}$.

Guess, Early and a locator in a string each hit 16 bytes that are independent of the view. Only a posted part or a given string can try, so they cost $N_c^22^{-128}$. In the rest of Blind, the bytes given are independent of the randomness under $ak$ or $sa$. For $ak$ we redraw it to find a collision ($`5T/W^{*}`$). For $sa$ we count pairs of 32 bytes, within the term for repeats.

That leaves Stray, where soundness enters. An honest spending key is now read only in its $vk$, which we cut from distinct uniform blocks ($\mathsf{prp}$). Two equal $vk$ are then a case of the event in the main page's Lemma 2 (binding), which we pay for once. The game obeys (Pg), so apply Theorem M, stopped at the halt, to the stray chain. Select all groups of bundles not of case (a). They are untouched under any cover, since a programmed query holds digests of a told release's core and roots. At the first stray, select or recall approval proofs as in Theorem A. Now take the first stray, or the first real input that two selected witnesses share.

- If it shows a planted $y$, $B$ or $cm$, then a witness, or V for a mint, computes that value under the tag nf, dm, B or cm. This is a collision. In particular, none of its $a_g$ is closed.
- If it shows an open name, step (iv) gives the note's opening. Under a closed $bl$ this computes a planted $ak$. Otherwise the ring lies on an open policy's $kd$, as it also does if the bundle shows an open plan's list. By step (v), $t$ seats are then taken by recalled, and hence told, approval proofs of honest keys on this $m$. So $m$ belongs to an open plan, whose list is no other plan's, and by steps (i) and (ii) the bundle keeps to that plan.
- A repeated open $cm$ repeats $\psi$, and step (iii) rules out repeats. A release's own tests stand in for its witness there, since $x$ names $rt$ and every epoch tree.

### What merging reveals

Suppose that a merger combines, every ten seconds, whatever has reached it. Then the block's log shows which payments arrived in the same ten seconds. Suppose instead that one party holds all the bodies, sorts the block's payments by fee and hash, and builds a fresh tree. That tree shows nothing that the set of payments did not. So the leak depends on how carriers behave. The starting point is that bytes depend only on their own history.

**Corollary S8.1 (locality).** Take a release, object or block. Add to its history $\mathcal{X}$ the blocks below its anchors, a TELL of the plan behind each bundle (b) in them or in the block itself, and each TELL whose stubs went into its bytes, whole or encoded. In Ideal, Sim's program computes its bytes from the following:

- the shape and Lk over $\mathcal{X}$, and $\Xi$ at these symbols;
- taken bytes, bundles (b) and (c), transparent signatures, and all else that $\mathcal{Z}$ writes in blocks (headers, coinbases, order, stubs and covers);
- the oracles, whose other programmed points hold unseen digests.

So, given Theorem B, a reader of some of these bytes learns no more, up to $\Delta+\varepsilon$ and the terms for Stale.

*Proof.* Sim draws its randomness by symbol, so it writes these bytes from the listed data alone. ∎

Sets, anchors, fees and foreign bytes are inputs here, picked by parties that may have seen more. Nothing is claimed hidden within $\mathcal{X}$, since the log's field elements, the roots and the block proofs depend on bodies, even cut ones.

**Honest rules.** These lie outside consensus, and the block prover picks them, not the wallet. Wallets gossip whole releases, with a network route, anchor and fee that depend only on $n$, the bytes and the tip. A wallet goes *alone*, making its own block proof (over a one-slot merge proof in the second stage), only on its user's word. That [adds 22 kB](../../code/systems/logged-ledger-theorems-pruning/route_bytes.out), or 25.5 kB in the first stage, which is beyond the default fee cap. So a second approval, a linked plan and the fee may show.

Carriers choose their sets without reading $wid$, for instance by secret randomness drawn before any tree, and leave no byte free. They sort by fee band, $wid$ and $g$, and fill merge proofs four at a time from the left. Each level of a tree is one batch, at the least depth and with its positions in order. Tops go by size and then by least $wid$, and nonces are the least that work. Counts fix the trees (of up to 1,024 groups), the types (the least that fits), the block proofs and the one-slot merge proofs. Then there are two choices.

- *Rule 0.* One holder of all the bodies covers the block's set, directly or under its own trees, according to the count. A block prover may fetch the result whole.
- *Rule 1.* At each *tick* of its clock, a merger takes all the unmerged bundles in its mempool that pass a filter on public numbers, its own only once gossiped. Block provers add a lane of omitted groups (S6), and rebuild cut batches when idle.

**Proposition S8.2 (what covers show).** In Ideal, take as given the headers, coinbases, bundles (b) and (c), signatures, stubs and bodies that are not as released, and block proofs made off the rule, with the TELLs whose stubs went into them.

Under rule 0, $\mathcal{X}$ holds only the mined releases and those TELLs, and the rule computes the cover from them. The chain shows the set, its Lk and which releases went alone.

Under rule 1, let $\Pi$ be the nested partition of $\mathcal{X}$ by carrier and tick. Leave aside tips, programs and the history of takes, cuts, joins and unions. The rule computes the rest of the shape from Lk and $wid$ over $\mathcal{X}$, from $\Pi$, the cuts that remain, and which releases went in the lane or alone. Here $\mathcal{X}$ may hold everything ever merged. So the bound on what the chain shows is the mempool's, with $\Pi$, the cuts, the lane and the releases that went alone in place of the times and network addresses. Part of the times remains, since $\Pi$ groups releases by the interval between ticks in which a merger took them.

*Proof.* Releases are gossiped, so they are told and taken, with their bodies as released. The rules are programs over the carriers' moves that read only the listed data, and $wid$ through $G$. Apply Corollary S8.1, with taken releases mapping back to their symbols. Cuts, joins and unions keep records and bodies (Proposition S6.1), and no byte is free. ∎

Given Theorem B, this bounds what each observer learns beyond the Lk of mined releases and those TELLs.

| Observer | Learns at most | Under rule 0 | Under rule 1 |
|-|-|-|-|
| Chain | Trees, order, sizes, batches, block proofs and cut slots, hence the Lk of what was cut | Who went alone | Also $\Pi$, the lane, backlog and cuts |
| Chain, with a dropped core and stub | Whether a cut label matches it, forever | Nothing | That test |
| Mempool or merger | The Lk and times of all releases, dropped ones too; on direct upload, the sender's network address | The same | Also others' $\Pi$ |
| Block prover; keeper | Heads, uncut logs and Lk over $\mathcal{X}$; posts, times and who merges | As the mempool | All of this |
| Chain, off the rules | All that the cover's makers saw, since cut labels and junk are free bytes | – | – |

Validators enforce neither rule, so only the last row is assured: off the rules, the chain may show all that the cover's makers saw. The first stage has no trees or cuts, but its lists show $\Pi$ if block proofs are made by ticks. The miners of [our relay policy](../wallets/pool-relay-flooding.md) depart from rule 0 and show $\Pi$.

In [a simulation](../../code/zero-knowledge/logged-design-hiding-proofs/arrival_leak.py), $\Pi$ gives away 3.6 bits about a payment's arrival time with ticks of 10 s, and 2.2 bits with ticks of 30 s. These are bits beyond what the block's interval shows, for an observer who knows when each tick fell. What rule 1 buys is less work for a block prover that remakes its proof often, which Appendix C of [the design](logged-design.md) estimates by simulation.

### Other leaks

If each input has a closed $nk$ or $rcm$, then by the Corollary of Section 7 a release shows, beyond numbers and open values, only a match with List. Two plans share a symbol only if they spend one note in overlapping epochs. But numbers and disclosures still say a good deal. We add the following to Section 7's list.

- The gap between anchor and block shows a wait, and a fee can show a replacement. Three actions can suggest a 2-of-$`N`$ account. Depth, position and empty siblings give a batch's size.
- An account has only eight KEM keys per format. Even with fresh strings, some two of four payers get the same $ek$ with probability 59%, and two of nine surely do. If every payee's $dk$ is disclosed, the fillers show.
- A closed $sa$ needs a string that only its owner and honest payers read, even in transit and on device links. Members and stores hold $vr$.
- Every loan by one signer shows the same $vk$, and ties strings to it. A repeated $fr$ shows equal intents.
- A sweep counts any dust planted on the wallet, and a miner can plant a free mint per block on any mined handle.
- If formats differ in ciphertext length, a part that is not of the host's length has a real payee.
- Proving a spend needs every epoch tree since its note's birth, so a host that fetches only those trees shows the note's age.

### Why an address has a secret word

A key $dk$ is meant to detect payments without reading them. One might try to derive the memo key from $pk$ and drop $sa$. But $pk$ is shown to anyone who proves a spend from the address, or is told of one payment to it, and that variant of our wallet format fails.

**Proposition S8.3 (the word $sa$).** Let $dg$ read, in place of $sa$, an efficient public function of $par,pk,ek,lb,ct$. Take a party that has $dk$ by View and $pk$ by Pak or Tell, but not the string. Unless decapsulation fails, it reads the value and text of every posted payment to the address, and once it has seen one it can pay the address. With the leak Lk no Sim brings Real and Ideal close, so Theorem B fails.

*Proof.* Decaps gives $ss'$, which unmasks $lb$, and $par$ is on the list of published formats. So the party computes $dg$, $ss$, the pad and $rcm$, both for posted parts and for parts of its own, which Scan credits.

Let $\mathcal{Z}$ mark the payee's account, $bl$, $nk$ and all eight $dk_i$ open, and $sa$ closed. It funds a closed plan of $n$ actions by a mint, has it pay the unseen address with a uniform text, and takes the release. It calls View on each key and Pak, and outputs 1 if some part opens to that text under some key. Real gives 1 unless decapsulation fails or Stop occurs. In Ideal the payment's output is marked half, and nothing that Sim is told or asked, including $\mathcal{Z}$'s calls to $G$, depends on the text. Each of the $8n$ pairs of part and key opens to the 24-byte text with probability $2^{-192}$, so the probability of 1 is at most $`8n\,2^{-192}`$. ∎

With $sa$, the sketch of Theorem B says that such a party learns no more about the address's other payments than Lk lists. [A symbolic model](../../code/systems/logged-design/game-model/address_word.py) plays this game with and without $sa$ in $dg$.
