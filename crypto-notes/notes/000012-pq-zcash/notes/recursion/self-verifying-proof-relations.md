# What a merged proof proves: sixteen relations and one invariant

This supplement continues [our self-verifying proof](self-verifying-proof-format.md), a hash-based proof whose circuits can verify other proofs of the same kind, their *children*. It is the proof system of the 81 kB variant of our [recursive design](../systems/recursive-design.md), a shielded ledger modeled on [Tachyon](../../01-tachyon.md) in which anyone can merge proofs. Here we state what each of its sixteen circuits proves. What can a validator still conclude, once strangers have merged proofs, dropped payments and merged again, any number of times?

The idea is to keep a proof's claims as the leaves of a hash tree, and to let circuits do very little with it. One step proves a spend, and outputs its digest $D$. A later one checks the signatures that approve the spend, and hashes $D$ together with a digest $f$ of the approval. A merge hashes two roots into one. A *cut* opens a root and builds a new tree from some of its parts. Barring collisions, opening a tree finds only what was put into it, so every $D$ and $f$ in the final tree was checked by some step below.

So the circuits need not keep payments in order, whole or distinct. The validator builds the tree that it expects from the payments in a block, and accepts a proof only for that root.

Our argument starts from the witnesses of all the proofs involved, whose extraction the design assumes. From there it is deterministic, for classical and quantum provers alike: it ends in this invariant, or in a hash collision or preimage.

## 1. Building blocks

Until section 4, a *word* has 32 bytes. $H_i$ is the ledger's hash under the domain tag $i$, and to *open* a word is to give its preimage.

**Spends and approvals.** A payment's *actions*, each of which spends or creates a note, come in *groups* of four. A group must meet two relations, the value and signature statements of [our hash-based ledger](../systems/hash-signature-ledger.md) as [adapted for recursion](../systems/recursive-pruned-ledger.md). The *spend relation* V has a public digest $D$ and an *anchor*, which names a state of the ledger:

```math
a=H_{17}(\text{epoch},\ \text{note root},\ \text{history root},\ \text{span}).
```

The *signature relation* S has a public digest $f$. Here S leaves out its signatures, and names only a message msg and a *policy* au. The policy is the account key of Appendix A, §15, of [the design's specification](../systems/recursive-design-specification.md). It opens under $`H_{192}`$ to a quorum $t$, the root of a tree of keys, and further fields.

**History.** A note has a different nullifier in each *epoch*, a fixed run of blocks, so a spend must show that [its earlier nullifiers never appeared](../../05-sets.md). V leaves this to a separate [history proof](../short-proofs/recursive-inner-proofs.md), with which it shares eight *ports*. A port $(k,l)$ that is in use asks that the nullifiers under key $k$ be absent in epochs $l$ to $e-1$, where $e$ is the anchor's epoch.

**Anchors.** The *span* is the root of a tree of recent anchors. An anchor $a_0$ *lifts* to $a$ if $a$ opens and a path of 14 steps by $`H_{19}`$ leads from $a_0$ to the span of $a$. A proof about payments outputs $`\mathrm{it}(y,a)=H_{27}(y,a)`$, the hash of its tree's root and an anchor. A circuit with anchor $a$ *opens a child* to $y$ by checking that the child's output is $\mathrm{it}(y,a_0)$, where $a_0$ is $a$, is 0, or lifts to $a$.

**Trees.** The nodes of a tree hash two words, by $`\mathrm{sn}=H_{1031}`$ or $`\mathrm{ls}=H_{1034}`$. There are two ways to build a tree, and one to reach into it.

- A *join* of a list hashes neighbors by sn, level by level, and a lone last word moves up. At each pair, a bit of the prover's choice can keep the left word instead. So a join of $(y,z)$ is $\mathrm{sn}(y,z)$ or just $y$. The *full* join hashes every pair.
- A *chain* from $y$ goes through a list, and replaces $y$ by $\mathrm{ls}(y,v)$ for each word $v$ that the prover selects.
- A *pick* of depth $h$ in $u$ is a word at most $h$ levels below $u$. The prover gives a path of $h$ steps up from it, by sn or ls, one of whose nodes is $u$.

**Counting signatures.** A quorum may take several proofs to check, so its progress is a word too. The *count* $`\mathrm{ok}(n,m)=H_{1030}(n,m,\mathrm{msg},\mathrm{au})`$ holds the number $n$ of signatures still needed, and the mask $m$ of the *seats*, or positions in the tree of keys, already used.

A *signature check* verifies a signature of [our hash-based signer](../signing/recursive-hash-signer.md) under some key on some message. The prover chooses whether it is *active*. If so, the message must be msg, the key must lie in the policy's tree, of height 4, at a seat $p\notin m$, and $n$ must be at least 1. Then $(n,m)$ becomes $`(n-1,m\cup\{p\})`$.

Checks *on a word* $x$ either continue it, opening $x$ as $\mathrm{ok}(n,m)$, or start afresh from $(t,\emptyset)$ with $t\ge 1$. They open au, unless they continue $x$ and none is active. They end in the count for the last $(n,m)$, or for that $n$ and a full mask.

## 2. The relations

Each circuit has a name and a numeric id. Its *application relation* links its children's outputs to a digest $d'$, and is clause (B4) in section 7 of [the proof's specification](self-verifying-proof-format.md). Section 2 there says which circuits may be children of which.

A circuit outputs $d'$, unless it uses the *simulation trapdoor*. By this technique of [Feige, Lapidot and Shamir](https://doi.org/10.1137/s0097539792230010), the twelve circuits of the hiding shape, all but `wr`, `wc`, `dn` and `seal`, accept any output from a prover who knows a preimage of a public constant $\tau$. Nobody generates such a preimage, but whoever found one could forge proofs.

Some parts of a circuit meet the rest only in a hash of the values that they share, which each side opens. These are the signature checks (tag 1033), and the verifiers in `hs` and `hv` and the V in `val` (tags 1040 to 1042). So (B4) means that the relation below holds, or that two such openings collide.

### Spending

**`pay` (id 5)** checks V and verifies its history proof, on V's ports and on the history root in V's anchor. It outputs $\mathrm{it}(D,a)$, where $a$ is V's anchor.

**`val` (10)** checks V and has the same output, but takes the history from its child, a *cache* of facts proved earlier (see below). The cache's own anchor must be V's or lift to it. For each port $(k,l)$ in use, the cache must hold the fact that the nullifiers under $k$ are absent in epochs $l'$ to $e-1$, where $l'\le l$ and $e$ is V's epoch.

### Collecting signatures

**`null` (8)** makes two signature checks on the word 0. It outputs $\mathrm{it}(\mathrm{ok},0)$, where ok is the resulting count, or just 0.

**`sgx` (9)** makes one check on a word $x$, and outputs $\mathrm{it}(\mathrm{ok},a_0)$ or $\mathrm{it}(\mathrm{ok},0)$. If it continues $x$ or keeps $a_0$, its child's output must be $\mathrm{it}(x,a_0)$.

**`rl` (11)** puts approvals into the tree. It opens its child to $y$, takes two picks $x$ and $u$ of depth 5 in $y$, and makes one signature check on $x$. It writes $u$ as a join of 16 words $u_i$, and checks S for 16 groups with one message and digests $f_i$.

The prover may select group $i$ only if the count ends at $n=0$ and has that group's au and msg. Selecting it turns $u_i$ into $\mathrm{sn}(u_i,f_i)$, and $u_0$ may instead turn into $f_0$. The output is $\mathrm{it}(u',a)$, where $u'$ joins the 16 resulting words with the same bits as $u$.

### Merging and cutting

**`mg` (6)** opens two children, and outputs $\mathrm{it}(y,a)$ for a join $y$ of their words.

**`mv` (7)** builds a chain $y'$ from two others. Working back from their ends, for as far as its steps reach, it can interleave their entries and drop any of them. It opens its child, and takes 18 picks of depth 5 in the child's word. $A$ is the first pick. $B$ is a chain of the last 16, from the second pick or from 0. The output is $\mathrm{it}(y',a)$.

The circuit checks $y'$ by unwinding all three chains in 896 steps. Each step has one pair $(r,v)$, and takes $v$ off $A$, $B$, both or neither: the word must equal $\mathrm{ls}(r,v)$, and becomes $r$. If $v$ came off exactly one of them, the step may *keep* it. Then what is left of $y'$ must equal $\mathrm{ls}(q,v)$ for some word $q$, and becomes $q$. At the end, what is left of $y'$ must be 0, or what is left of $A$ or of $B$.

**`wr` (16)** opens 64 children. It outputs $\mathrm{it}(y,a)$, where $y$ is a join of their words or a chain of them from 0.

**`wc` (17)** opens 8 children, joins their words, and takes 1,024 picks of depth 17 in the join. It outputs $\mathrm{it}(y,a)$ for a chain $y$ of the picks from 0.

**`dn` (18), `imp` (19) and `seal` (65)** repeat their child's output in a proof of another shape. The last makes the final proof of a block.

### Caching history

A wallet that keeps state can prove history ahead of time, and store the results as *facts*. The fact $\mathrm{un}(l,e,k)$, hashed by $`H_{1027}`$, is *true* if the nullifiers under key $k$ are absent in epochs $l$ to $e-1$.

A server, the *sync service*, can do this work without the key, by a [service proof](../short-proofs/recursive-inner-proofs.md). For each epoch from $e-1$ down to $l$, it takes a word $g$ and shows that $g$ is absent from that epoch. It records those words in a *trail*, which it starts at the constant $`H_{1043}(0)`$. Each step of a trail is the keyed hash of $g$ and the epoch, with the previous value as key. The fact $\mathrm{sg}(l,e,L)$, hashed by $`H_{1028}`$, is true if $L$ ends a trail of absent words for those epochs.

A cache is $\mathrm{cr}(a_0,a,\rho)$, hashed by $`H_{1025}`$. It holds an earlier anchor, its own anchor, and the root under $`H_{1026}`$ of 32 *pages*, each of eight facts or zeros.

**`hs` (1)** verifies a history proof on eight ports. It opens $a$ on that proof's history root, and leads from $a_0$ to $a$ by up to 65 lifts. Each port $(k,l)$ in use gives the fact $\mathrm{un}(l,e,k)$, where $e$ is the epoch of $a$. The output is $\mathrm{cr}(a_0,a,\rho)$, with these facts as one page and the other pages empty.

**`hv` (3)** does the same for a service proof, with up to 98 lifts. A port $(L,l)$ in use gives $\mathrm{sg}(l,e,L)$.

**`up` (2)** updates an old cache from a new one. The old cache's $a$ must be the new one's $a_0$ or $a$. The circuit starts from the old tree or an empty one, and rewrites one page. Each entry is kept, dropped, replaced by a fact of the new cache, or extended: an old $\mathrm{un}(l,e,k)$ and a new $\mathrm{un}(l',e',k)$ with $l'\le e$ give $\mathrm{un}(l,e',k)$. The output has the changed tree and the new cache's $a$. Its $a_0$ is the old cache's, or the new cache's $a$ if the tree started empty.

**`bd` (4)** binds a trail to a key by recomputing it. It has eight *lanes*. A lane starts with a key $k$, an epoch $e$, $l=e$ and $`L=H_{1043}(0)`$, or takes all four from the end of the lane before. Up to 116 times, it lowers $l$ by one and extends the trail $L$ by the nullifier under $k$ for epoch $l$. A lane in use must then find $\mathrm{sg}(l,e,L)$ in the child's cache, and gives $\mathrm{un}(l,e,k)$. The output has the child's anchors, and these facts as its one page.

## 3. The invariant

Fix a finite acyclic graph of proofs with linked, satisfying witnesses, as in the conclusion of Theorem 4 of [the proof's specification](self-verifying-proof-format.md). Suppose that no witness holds a preimage of $\tau$, and that among the hash calls of the graph and of the ledger, no two collide and none gives 0. Here a call is a whole hash, not one compression: an $H_i$ with its tag, a proof's header, a TurboSHAKE128 hash in the epoch trees and their records, or a step of a trail from $`H_{1043}(0)`$. A nullifier under a key $k$ is only the last compression of a hash, and does not count as a call. It could not, since `hs` and `bd` accept any $k$: with the chaining value after the block of tag 1043 as the key, the nullifier for epoch 0 is $`H_{1043}(0)`$.

A word is *true at* $a$ if the graph's calls show it to be one of these:

- 0;
- the digest $D$ of a V that the witness of some `pay` or `val` in the graph satisfies apart from its history, where V's anchor in that witness leads to $a$ by zero or more lifts in the graph;
- the digest $f$ of a satisfied S, with $t\ge 1$ signatures on its message at distinct seats of au;
- a count $\mathrm{ok}(n,m)$ whose au opens to a quorum $t\ge 1$, with $t-n$ signatures on its msg at distinct seats in $m$;
- sn or ls of two words that are true at $a$.

**Claim (outputs are true).** Each output of a circuit with id above 4, that is, of any but the cache circuits, is 0 or is $\mathrm{it}(y,a)$ with $y$ true at $a$.

*Proof sketch.* Go up the graph, from the proofs without children. The clauses use different tags and calls do not collide, so a true word that is opened under a tag meets that tag's clause, on the very words of the opening. In particular, whatever lies below a true word by sn and ls is true.

Opening a child preserves truth. A lift extends the lifts of every $D$ in its tree. No anchor of a V leads to 0, so a word that is true at 0 has no $D$ below it, and is true at every anchor.

Joins and chains hash true words, and picks lie below true words. An active signature check adds a signature at an unused seat as it lowers $n$, which keeps the clause for counts, and $n=0$ gives the clause for $f$. In `rl`, the $u_i$ that the join keeps lie below $u$. The others could be anything, but the same bits drop them from the output too. In `mv`, read the steps backward: what is left of $y'$ at the end is true, and each kept word came off a true word. ∎

### From the invariant to the ledger

For each payment, the validator computes the full join of its groups' digests $D_0,f_0,D_1,f_1,\ldots$ With one payment, $y$ is that word. With more, up to 4,095, $y$ is the chain of all their words from 0. The validator then demands the output $\mathrm{it}(y,a)$. In the mempool the proof comes from `rl` for one payment and from `mv` for more, and in a block it comes from `seal`. By the Claim, every $D$ and $f$ that the validator computed is true at $a$.

Provers can still drop, repeat and remix true words, and lift them without end. So *supply integrity* (no value is created) and *spend authority* (only approved spends pass) also need the ledger's own rules. The digests must be distinct and nonzero, and transaction ids must rise. The anchor must be *real*, one that the chain under the block has had, and not one of an abandoned fork. The validator also checks the epoch inside $D$, the expiry and the set of spent nullifiers.

Spend authority needs more than these rules, because the Claim gives only signatures that verify, at distinct seats whose keys no circuit compares. It also rests on honestly made accounts, on the devices' checks and on the signer's unforgeability against a forger that runs the extractor (Lemma 3 and Statement 2 of [the end-to-end analysis](../systems/recursive-design-end-to-end.md)).

That leaves V's history, which is read under V's anchor. This anchor is real too, as is that of the cache in `val`, since neither is 0 and both lead to $a$ by zero or more lifts (Lemma 8 of [the recursive pruned ledger](../systems/recursive-pruned-ledger.md)). For `pay` the history then comes from the witness of the history proof, and for `val` from the lemma below. The design's assumption of extraction covers history and service proofs too. That assumption is for classical provers and has no numerical bound (section 7 of [the proof's specification](self-verifying-proof-format.md)), so this argument gives the ledger neither a quantum claim nor a figure in bits.

**Cache lemma.** Suppose also that the history and service proofs in the graph have witnesses. Count their hash calls among the graph's, along with the eight calls that define the empty tree of a cache. If a cache circuit outputs $\mathrm{cr}(a_0,a,\rho)$ and $a$ is real, then $a_0$ is real or 0, and every fact under $\rho$ is true.

The argument is that of Lemma 10 of [the recursive pruned ledger](../systems/recursive-pruned-ledger.md), where sg is written sv. For `bd`, it needs the keyed calls to be free of collisions over key and message together, so that two trails of one length with the same end agree step by step.

### What is checked

The relations above put into words a [Lean model](../../lean/shared/recursive-ledger/), in the namespaces `RecursiveRows`, `RecursiveSoundness` and `CachedHistory`. Its sizes are parameters, which `shpBuilt` sets to those above. It also has steps and words for [signing and proving in either order](../../goals.md#r6), and a true word there may be one of those. For that model, Lean proves the Claim (`RecursiveSoundness.truth`), the cache lemma (`Der.tr`) and its use in `val` (`val_R`), all on the way to the ledger theorem `rec_all`.

The Lean development goes on to prove that the circuits' constraints imply the model's relations, excluding collisions and the trapdoor (`goodH`), and that the steps then assemble into a derivation (`derivedHeader`). As hypotheses it assumes that the tables satisfy their circuits and are linked in the way that Theorem 4 of the proof's specification concludes, that history and service proofs have extractable witnesses, and that the circuit files pass a mechanical check. The check behind `rec_all` is `mixS`, a Boolean function of the files, the ledger's parameters and untrusted advice. It fixes a hash constant of a test network. `mixS` is evaluated as compiled code. This puts Lean's compiler and the program that reads the files into the trusted base, alongside the kernel, whenever the theorem is applied to given files (section 3 of [the design's machine checks](../systems/recursive-machine-checks.md)). The check `mixAll` includes `mixS`, and there it [returns true](../../code/systems/recursive-machine-checks/instance.out) on [our circuits](../../code/shared/recursive-proof), for a ledger with one rule set. Those circuits hash with [keyed BLAKE3 calls](../systems/hash-modes.md).

[A short script](../../code/recursion/self-verifying-proof-relations/) lists everything that toy versions of nine of the relations can output, and shows false words and facts getting through when a condition is left out.

## 4. What the key hashes

One digest, the *registry key*, fixes all sixteen circuits. This section gives its input, in the notation of [the proof's specification](self-verifying-proof-format.md). Words now have 64 bits and are little-endian.

The key is BLAKE2b with 32 bytes of output and the personalization "pqreg". Its input starts with the word 1, the constant agg and the wide image. Then come the circuits, in the order of ids 5, 6, 7, 65, 8, 9, 11, 1, 2, 10, 3, 4, 16, 17, 18, 19. Each contributes its id, its rank twice, its number of slots, $\iota$ and its circuit digest.

The two *images* encode the triples of bit matrices $\mathsf{A},\mathsf{B},\mathsf{C}$ that constrain a hash call.

- The *wide image* has one BLAKE3 digest for each word $`j<200`$ of a block, followed by the constants $\phi$ and $\psi$. That digest covers $3\cdot 2^{14}$ masks, one for each of $\mathsf{A},\mathsf{B},\mathsf{C}$ and each gate $g$. Bit $i$ of a mask is set if the gate's row has an entry at column $(i,j)$.
- The *narrow image* has, for each of $\mathsf{A},\mathsf{B},\mathsf{C}$, the 16,385 row starts and then the columns $256i+j$ of the entries, rising within each row.

A *circuit digest* is BLAKE3 of the circuit's shape, two words $e$ and $`u^{*}`$ (see below), 64 sparse lists, the wide image if the shape is wide, and the narrow image. The shape is written as these words, in order:

- $b$, $R$ and the constant 1;
- 3 for Pool, the shape that hides its witness, and otherwise 2;
- the number of salt words in a column, 8 for Pool and otherwise 0;
- the constant 1, and $k+2^{32}\mathrm{tag}$ for the shape's tag;
- the number $J+1$ of levels, and $`\kappa_l,d_l,t_l,\mathsf{g}_l`$ for each;
- $r+1$, the last level's agreement threshold $A$, and $\log_2\mu$.

A *sparse list* is its number of rows, the row ends, and for each entry the column $256u+j$ and a value of three words. Lists $s$ and $32+s$ together give the circuit's matrix $M_s$, for $`s<32`$. List $s$ is stored once for $2^e$ copies, where $e=0$ except in `mg`, `up`, `wr` and `wc`. Row $y$ of copy $n$ is row $2^ey+n$ of $M_s$, with every block number $`u\ge u^{*}`$ raised by $n$. List $32+s$ gives the rows after these.
