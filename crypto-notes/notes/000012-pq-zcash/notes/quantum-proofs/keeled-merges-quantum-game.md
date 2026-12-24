# Keeled merges: one quantum rewinding argument for any depth

In [Tachyon](../../01-tachyon.md), Zcash's proposed next protocol, anyone can merge proofs into one, and the result can be merged again. Hash-based proofs can do this too, but their circuits then compute the very hash that the analysis treats as a random oracle, and so [extraction has to be assumed](../../07-recursion.md). What would it cost to prove extraction against a quantum attacker, at any depth, with no oracle inside a circuit?

We get there by giving up succinct verification. Our merge proof, which we call a *cover*, needs only its children's proofs, and most of each child can then be deleted. But every cover leaves something on chain for validators to read, an estimated 12 kB when it merges two proofs. In return, given correct circuits, one rewinding argument handles all depths at once. The argument is loose. Take an attacker with $2^{60}$ quantum steps, all of which may be queries, and a hash that is as strong as a random function. With Merkle nodes of about 450 bits we bound the probability that extraction fails only by about 0.3. Nodes of about 500 bits and 17 kB on chain bring the bound to about $2^{-19}$.

## The idea

To keep the oracle out of circuits, we split each proof in two. Its *public part* holds its [stub](../../conventions.md#proofs), a digest of each round's messages. It stays on chain, and validators derive the challenges from it themselves. Its *body* holds the messages and the Merkle openings. Once the challenges are known, checking a body takes no oracle, so a cover can prove that its children have bodies that pass. Those bodies are the cover's witness.

The difficulty is to get them back. A parent's circuit checks the child's Merkle paths, so those trees use a real hash, and no log of queries tells us what is in them. We have to rewind the prover. An extractor for a grandchild would then rewind the extractor for the child, and the losses would multiply at every level.

So we make each cover leave a second copy of its witness where an extractor can simply read it. The prover encodes the witness with a Reed–Solomon code and builds a Merkle tree over the codeword, this time with the oracle as its hash. A challenge picks a few dozen positions. The prover publishes those leaves with their paths, and proves that they are symbols of the encoding of its witness. We call these paths the *keel*. Validators check them outside any circuit. A tree that is far from that encoding is unlikely to pass, and a tree that is close to it can be read from the oracle's queries and decoded.

Take four base proofs, merged in pairs by covers $u$ and $v$, and a third cover $w$ that merges those two. The chain holds seven public parts and one body.

```
          w           body posted
        /   \
       u     v        bodies read from the oracle tree of w
      / \   / \
     1   2 3   4      bodies read from the oracle trees of u and v
```

The extractor works from the top down and rewinds nothing. Rewinding appears only in the proof that it succeeds. Suppose that it first gets stuck at $u$: it has a valid body for $u$, but the tree of $u$ decodes to no witness. Then the attacker and the extractor together are one program that outputs one accepted proof with a useless tree. We rewind that program on that proof. This shows that it was committed to its messages and its tree before it saw the positions, so it can succeed only with lucky challenges. The depth of $u$ affects only the running time and the number of queries of the program.

A quantum attacker adds one more obstacle. Its record of queries is in superposition, and reading a tree from the record might disturb the state that we still have to rewind. We therefore put each node's address into its oracle input. Going down the tree, the read looks for just one value at each address, so a query matters to the read only if its answer is that one value. Reading almost commutes with queries, however large the tree is (Lemma 1).

Finally, the public paths can be short. We cut the tree off at a wide layer, the *cap*, which travels in the body and is deleted with it. With 1.6 million leaves and a cap of about 6,300 nodes, a path on chain has 8 siblings instead of 21.

## What it gives and what it costs

Theorem 1 bounds the probability that the verifier accepts while the extractor misses the body of some proof that the chain counts. Besides the random oracles, it needs collision-resistant hashes, one of which is also collapsing (the quantum form of binding). It takes a round-by-round sound proof system, which Section E supplies, and correct circuits, and its reduction runs on quantum RAM. Theorem 2 lets a final proof, the *seal*, take the place of the one posted body.

The cover is a design on paper, and the costs below come from a size model (Section E), with times scaled from the measured rates of other provers in these notes. The widths are for an attacker of $2^{60}$ steps and a year of honest load, and value the real hash by the bounds for a random function. The *fan-in* is the number of children, which is the same for all covers.

| | Fan-in 2 | Fan-in 8 | Fan-in 64 |
|-|-:|-:|-:|
| On chain, per cover | 12.4 kB | 16.4 kB | 21.9 kB |
| The same, per base proof, when all covers are full | 12.4 kB | 2.3 kB | 0.35 kB |
| Body, handed to whoever merges next | 0.37 MB | 0.29 MB | 0.34 MB |
| Time to merge, on one core | 7 s | 14 s | 82 s |
| Width of a Merkle node under the real hash | 451 bits | 463 bits | 469 bits |
| Covers per second that the bound allows, for a year | 124 | 40 | 4 |

Ordinary hash-based recursion, which assumes extraction, leaves nothing on chain per merge and uses 256-bit nodes. In [our BLAKE3 prototype](../short-proofs/blake3-leaf-proof.md), a merge of two proofs takes 0.42 s and 85 kB.

So covers are best spent on large base proofs. If each is a batch of 1,024 transactions, the covers add 12, 2.3 or 0.3 bytes per transaction to what the batches themselves leave on chain. If each is a single transaction, the last row limits the chain to about 120, 280 or 270 transactions per second.

## Where it stops

The main term of the bound is a parameter $b$ that we choose, and the table takes $b=1/4$. At fan-in 2, lowering it to $2^{-20}$ needs 45 more bits per node and a third more bytes on chain. At fan-in 8 [it needs](../../code/quantum-proofs/keeled-merges-quantum-game/limits.py) nodes of 504 bits and 20 kB. At fan-in 64, with a circuit twice as large, it needs 516 bits, more than the 512 that we price. A keel of rate 1/16, which decodes faster, brings that to 508 bits, at 29 kB. These widths pay for the loss of the reduction, and do not come from an attack. The term is also paid again for every set of parameters under which covers still count, so at $b=1/4$ one upgrade takes it to 1/2, and three make the bound vacuous. Section F sketches a way to pay it once.

The verifier's work is linear in the number of merges, for as long as they count, and for each merge it is linear in the size of the cover's circuit. We have not measured it, and the model of Section E allows $2^{27}$, $2^{29}$ or $2^{32}$ multiplications in $\mathrm{GF}(2^{64})$ for a merge. At the rates in the last row of the table, [that is](../../code/quantum-proofs/keeled-merges-quantum-game/limits.py) about $2^{34}$ per second, and the covers add 1.5, 0.7 or 0.1 MB per second to the chain. Covers let the chain delete bodies and seals, but give it no shorter check. Succinct merging at any depth and at a usable size, with no oracle in a circuit, remains open.

The theorem recovers the bodies of the base proofs, and a further argument would have to recover the spends inside them. A whole child can be dropped from a cover, leaving 32 bytes. But the *items* of a base proof, the entries such as nullifiers that it adds to the ledger, cannot be dropped one at a time. If a body is lost before it is posted, and its children's bodies are gone, the proofs have to be made again. The theorem does not cover moving a proof to a newer *anchor*, the state of the chain that it refers to, and privacy is a sketch (Section F).

## A. Model and imported results

We identify a predicate on basis states with its diagonal projector, and call its probability in a state its *weight*. The *density* of a set is the fraction of all values that lie in it.

Every hash and oracle input begins with a parameter string par, a type tag and a height, and is encoded injectively. The string holds the network, the protocol identifier, the exact verifier, the relation, the shapes and widths, the grinding bits, the consensus limits and the hash keys.

**Primitives.** There are two real hashes, which relations may call, and three independent random oracles on finite domains, which they may not.

| | Kind | Used for |
|-|-|-|
| $H$ | Wide keyed hash | Merkle trees and round digests |
| $h$ | 256-bit keyed hash | Naming a child in its parent's statement |
| $G_1$ | Oracle | Challenges |
| $G_t$ | Oracle with $n$-bit values | Keels |
| $G_s$ | Oracle | Seals |

The keys are sampled before the attacker starts, and are used only as controls. A hash is *collapsing*, as defined by [Unruh](https://eprint.iacr.org/2015/361), if an attacker that holds a superposition of preimages of one value cannot tell whether it has been measured. We write $\mathrm{cl}(\tau)$ and $\mathrm{cr}(\tau)$ for the collapsing and collision advantages against $H$ at the width of a node, and $`\mathrm{cr}_h(\tau)`$ for the collision advantage against $h$. At the width of a digest, $\mathrm{cl}^{\mathrm{dig}}(\tau_1,\tau_2)$ is the collapsing advantage of machines that take time $\tau_1$ before they hand over the preimages and $\tau_2$ after. All times are strict, and the advantages are averaged over the keys.

**The attacker and the cost model.** The attacker $\mathcal{A}$ takes $T$ steps, of which at most $q$ are oracle queries. All honest proving, merging and grinding over the life of the chain runs inside $\mathcal{A}$ and counts toward both.

We count time as in Section A of [the table-filling extractor](table-filling-extraction.md). Machines have quantum RAM, a hash call is one step, and a controlled step costs $c$ units. Our figures take $c=3$, [the value for a RAM program](table-filling-extraction.md#the-cost-of-a-clock-step). The reduction may use up to $Kt_L$ cells of that RAM, in the notation of Fact 3, which is $2^{144}$ to $2^{150}$ for the opening table.

A query to $G_1$ or $G_t$ is one step. The inputs of $G_t$ fit in one block, and we take the simulation of such a query to be one atomic step, as Lemma 2 needs. A query to $G_s$ counts once in $q$, and in $T$ once for each block that it hashes.

### The compressed oracle

[Zhandry's](https://eprint.iacr.org/2018/276) compressed oracle is the quantum counterpart of a query log, and simulates a random oracle exactly. Each input $x$ has a cell with basis $`\{|y\rangle\}\cup\{|\bot\rangle\}`$, which starts in $|\bot\rangle$. Let $\mathsf{F}$ swap $|\bot\rangle$ with the uniform state $|+\rangle$ and fix everything orthogonal to both. A query is block diagonal in $x$, and applies $`O_x=\mathsf{F}\,\mathrm{CNOT}\,\mathsf{F}`$ to cell $x$ and the answer register, where CNOT is controlled by the cell and is trivial on $\bot$. The *database* $D$ is the basis value of all the cells. Its size $|D|$, the number of cells other than $\bot$, is at most the number of queries.

We use two facts from [Don, Fehr, Majenz and Schaffner](https://eprint.iacr.org/2022/270). The first says that a database rarely enters a set that few answers lead into or out of. The second says that what a verifier sees is in the database.

**Fact 1 (their Theorem 2.4, with the summation before it).** Let $\mathsf{B}$ be a set of databases that does not contain the empty one. Suppose that for every cell $x$ and every $D_0$ with $D_0(x)=\bot$ and $|D_0|\le q$, the values $v$ for which exactly one of $D_0$ and $D_0[x\mapsto v]$ lies in $\mathsf{B}$ have density at most $\epsilon$. Then each of the first $q$ queries raises $\Vert\mathsf{B}\psi\Vert$ by at most $\sqrt{10\epsilon}\Vert\psi\Vert$, so $\Pr[D\in\mathsf{B}]\le 10q^2\epsilon$. The bound holds cell by cell, so a query that is supported on a set of cells needs the hypothesis only there.

**Fact 2 (their Lemma 2.6).** Let a classical algorithm make $\mathsf{k}$ queries, and repeat them as the last queries of the run. Then all its query–answer pairs are in $D$, except with probability $2\mathsf{k}$ divided by the size of the range.

### Rewinding one proof

The rewinding comes from Theorem 1 of [the table-filling extractor](table-filling-extraction.md). It takes a quantum program that outputs one accepted proof, and collects openings of each Merkle tree into a table before it measures the next challenge. The tables then play the part of the messages that the prover was committed to.

The setting is an $r$-round public-coin oracle proof. In round $j$ the prover sends some *direct data*, which the verifier reads in full, and at most one long string $\pi_j$, committed by a tree under $H$ whose top nodes are direct data. Let $\mu_j$ be all the direct data up to round $j$, and $d_j=H(\mu_j)$ its digest. The *point* $y_j$ holds $j$, the statement and $d_1,\ldots,d_j$ in full. The challenge $\rho_j$ is given by $G_1(y_j)=(0^g,\rho_j)$, so the prover has to *grind*, trying nonces until the answer starts with $g$ zero bits. Such an answer is *valid*.

Let $\Lambda_H$ bound the total length of the trees, $t_H$ the openings per tree, and $k$ the hashes per path. For a program with $T'$ steps, $q'$ queries and success probability at least $b$, put $\bar{T}=T'+1$, $\varpi=2^{-g}$ and

```math
Q=\Big(\sqrt{\min(1,2\sqrt{\varpi})(q'-q^{\prime 2}/2\bar{T})}+\sqrt{r\varpi}\Big)^2,\quad\kappa=\frac{(2q'+r)\varpi}{\bar{T}Q},\quad\Phi=\bar{T}^2\big(\sqrt{5.02Q/b}+1.16\sqrt{r}\big)^2+1000r,
```

```math
L=\Big\lceil\sqrt{(2+\tfrac{1}{2}\ln r)\Phi}\Big\rceil,\quad J=\lceil\log_{5/4}(8rt_H)\rceil,\quad K=1550\,r(r+1)J^2\Lambda_H.
```

The extractor repeats a test, one *pass* of which takes time $t_L=c(3T'+L)$. The extractor and each of its games make at most $K$ passes. The round errors are multiplied by a constant times $\kappa\Phi$, which is about $10q'T'2^{-g}/b$ for large $q'$ and $g\ge 2$.

Part (iv) below is the result. Parts (i) to (iii) describe its proof, which Lemma 2 will modify.

**Fact 3 (table filling).** Let a program make $q'\le T'$ queries and write one proof. Let $\Pi$ be a diagonal projector of weight at least $b$, which implies that the answers, digests and paths are valid and that the verifier accepts. Let $T'\ge 4000$ count the program's steps, including a reversible tail that computes $\Pi$.

(i) For each round there is a test with accepting operator $`M_j=\Pi\langle 0|W_j^{*}\mathrm{Acc}W_j|0\rangle\Pi`$. The unitary $W_j$ has $T'+L$ *clock steps*. Each is a direct sum, over a clock register, of the program's steps $`U_{\tau}`$ and their inverses, blocks $`|\tau+1\rangle\langle\tau|\otimes U_{\tau}+|\tau\rangle\langle\tau+1|\otimes U_{\tau}^{*}`$, identities, and reflections on a flag or on a cell of $G_1$. The projector Acc and all other gates act on ancillas or are copies.

(ii) Measuring $\mu_j$ before the test turns its operator into $`\tilde{M}_j=\sum_{\mu}\Pi_{\mu}M_j\Pi_{\mu}`$. Let $`F_j=\Pi-\tilde{M}_j`$, the operator for rejection. The final state, projected on $\Pi$ and normalized, has $`\sum_j\langle F_j\rangle\le\mathcal{E}_0`$, where $`\mathcal{E}_0`$ is the bound of Lemma 5(b) there.

(iii) In round $j$ the extractor measures $y_j$ and $\mu_j$, fills a table for tree $j$, and measures $\rho_j$. It fills the table by the procedure Fill, whose energy is $`\frac{4}{3}\sum_{j'\ge j}F_{j'}`$ plus terms that are diagonal in the program's registers. Fill preserves every subspace that these leave invariant. Besides (ii), the proof uses three properties of $F_j$. It is the accepting operator of a unitary test that vanishes off the range of $\Pi$, at time $t_L$ per pass. It commutes with all values measured up to $\mu_j$. And on a block where those values are fixed, it is the compression of $\Pi-M_j$.

(iv) Let $`\mathrm{Bad}_j`$ be sets of density $e_j$, fixed by the outcomes and tables before $\rho_j$ is measured. Start the extractor on the normalized state of (ii). With probability at least

```math
\frac{1}{2}-17\kappa\Phi\sum_j e_j-\frac{Jrk\,\mathrm{cl}(Kt_L)}{2b}-\frac{\mathrm{cr}(Kt_L)}{b}-\frac{4r\,\mathrm{cl}^{\mathrm{dig}}(2cT',t_L)}{3b},
```

the extractor reaches a final outcome that lies in $\Pi$ and keeps all measured values, the verifier accepts the filled tables $`\pi_j^{*}`$, and no $\rho_j$ is in $`\mathrm{Bad}_j`$. An increase of $`\mathcal{E}_0`$ by $\delta$ lowers this by $4\delta/3$.

The last term has two times because of the shape of its game, in the proof of Lemma 5(b) there. The game runs the program once, in time $2cT'$, hands over the preimage of $d_j$, and then makes one pass.

Our points $y_j$ also hold the proof's class, defined next, and all the nonces up to round $j$. This is harmless, since the proof of Fact 3 uses only that points are encoded injectively and that $y_j$ determines the earlier ones. A round may demand further zero bits, in a part of $\rho_j$ that nothing else reads. An accepted challenge is then bad only if these bits are zero, so each of them halves $e_j$.

## B. Construction

### Proofs and covers

Every proof has a public part and a body. It also has a *class*, which fixes its relation, its shape and its string par. The algorithm Verify, which may query the oracles, derives from the public part a *record* rec that names the class. A predicate $\mathrm{Check}(\mathrm{rec},\mathrm{body})$ then tests the body without any oracle. A *base proof* is any object of this kind, for example a proof for a batch of transactions.

The ledger needs to know what a base proof contributes. So an edge to a base proof carries public data agg, such as its sorted items, sums and anchors, and an oracle-free predicate $\mathrm{Link}(\mathrm{agg},\mathrm{body})$ ties them to the body. On an edge to a cover, agg is empty and Link is true.

A parent names a child by its *handle* $\eta=h(\mathrm{rec},\mathrm{agg})$. A triple (rec, agg, body) is *valid for* $\eta$ if its first two entries hash to $\eta$, and Check and Link hold for the class that rec names.

**The cover relation.** A cover's statement hd lists its children's handles in full, in as many slots as the fan-in, with unused slots marked in the clear. The relation $R^{\mathrm{vis}}(\mathrm{hd};B)$ says that $B$ parses into one valid triple for *every* used slot. No bit of the witness switches Check off.

Let $R(\mathrm{hd};W)$ be the circuit for this relation, with $W$ its trace, and let $\Lambda$ be the linear map that selects $B$ from $W$. The circuit is *correct* if $R(\mathrm{hd};W)$ implies $R^{\mathrm{vis}}(\mathrm{hd};\Lambda W)$, and every $B$ that satisfies $R^{\mathrm{vis}}$ has a trace.

All covers are padded to one class. Check takes the values that depend on the circuit from the record, so the circuit need not contain its own description, and a cover can check covers of its own class.

### The proof system

Let Enc be a Reed–Solomon code of length $n_K$ and rate $\varrho$, possibly interleaved. Its domain lies in a subfield of the proof's field, so that a claim about a symbol of $\mathrm{Enc}(\Lambda W)$ is linear in the trace. We need a round-by-round sound proof for $R$ that can take on $t$ such claims partway through. We cut $[n_K]$ into $t$ intervals of equal length, the *strata*, and draw one position in each.

**Hypothesis (H).** The oracle proof is as in Fact 3, and has two marked rounds $j_0\le j_1$. The challenge of round $j_1$ is $(p_1,\ldots,p_t,\rho')$, with independent entries and with $p_i$ uniform in stratum $i$. After it, the verifier takes symbols $s_1,\ldots,s_t$ as input. There are

- a list $\mathcal{W}$ of at most $l_W$ traces, fixed by the transcript before $`\rho_{j_1}`$, and
- sets $`\mathrm{Bad}_j^0`$ of bad challenges, with densities summing to $e$, each fixed by the transcript before $\rho_j$. After round $j_1$ they may also depend on all the $p_i$ and $s_i$, and $`\mathrm{Bad}_{j_1}^0`$ is a set of values of $\rho'$.

If the verifier accepts and no challenge is bad, then some $W\in\mathcal{W}$ satisfies $R(\mathrm{hd};W)$ and $\mathrm{Enc}(\Lambda W)[p_i]=s_i$ for all $i$.

In a proof system, this means that every committed string that $\Lambda$ reads is sent before the positions are drawn. Proposition 2 gives such a system, with $l_W=1$.

### The keel

The prover hashes $\mathrm{Enc}(B)$, one symbol per leaf, in a forest of binary trees under $G_t$, with the same number of trees in each stratum. The value at the address $v=(\text{level},\text{index})$ is $G_t(v,a)$, where $a$ is the leaf's symbol or the values of the two children. The roots form the cap $Y$, which is part of $`\mu_{j_0}`$ and so is fixed before the positions. The keel is the $t$ leaves at $p_1,\ldots,p_t$, with their paths up to the cap. We write $\mathsf{d}$ for the number of hashes on a path, one more than its number of siblings.

A cover's data are then divided as follows.

| Part | Contents |
|-|-|
| Public part | For each child, a pointer or a handle; the digests $d_j$; the nonces; the keel |
| Record | All $y_j$ and $\rho_j$; the leaves $s_i$; the $t$ entries of the cap, recomputed from the keel; the values that the verifier computes outside the circuit, which are functions of the points, challenges and leaves |
| Body | $\mu_r$, which includes $Y$; the last message; the openings under $H$ |

Check tests the digests and the openings, compares the recomputed entries with $Y$, and runs the proof's verifier on $s_1,\ldots,s_t$.

### What the chain holds

The *evidence* is a list of public parts, in which pointers go to earlier entries. A proof may have many parents. Verify derives the records in order and checks the zero bits. A cover's slot is either *derived*, when Verify follows the pointer and computes the handle, or *dropped*, when only the 32-byte handle is published. The agg of a dropped child does not count.

Some proofs are marked as *tops*, each with an agg. A top is *open* if its body is posted, and Verify then tests Check and Link. Otherwise it is *sealed*: the seal of Section D proves, for the top's handle $\eta$, that a valid triple exists.

The *live* edges are the tops and the derived slots of live covers, and every live cover must show its keel. The ledger's *log* is the multiset of agg over the live edges. Some items, such as nullifiers, may occur only once. We call them *tokens*, and a log that repeats a token is rejected. Every agg of a base proof holds a token, so none is counted twice.

Consensus limits the number $M$ of proofs, which bounds the total length of the keels. It separately limits the numbers of covers and of sealed tops, which bound the extractor's time.

**Proposition 1 (merging needs only the children).** Let the circuit be correct and the proof system complete. Valid triples for the children's handles suffice to make a cover, and their bodies can then be deleted. Dropping a child changes no record above it.

*Proof.* The triples make up a $B$ with $R^{\mathrm{vis}}(\mathrm{hd};B)$. It has a trace because the circuit is correct, and completeness gives the cover. Public parts hold no body. A record is a function of its proof's digests, nonces and keel and of the handles in its statement. Dropping a child replaces a pointer by the handle that Verify would have derived from it, and changes none of these. ∎

**Why these bindings are needed (sketch).** Nobody derives the record behind a dropped handle. A prover can choose its challenges freely, and so make Check pass for anything. If a cover had a single agg for all its children, such a child could put any item into the log. So could a top whose Link went untested, or a bit of the witness that switched Check off.

### The extractor and the game

**Reading a tree.** The word $f=\mathrm{Rd}(D,Y)$ is read from the database of $G_t$, from the top down. The entries of $Y$ are the targets of the roots. At an address $v$ with target $y_v$, take the least $a$ with $D(v,a)=y_v$, and parse it into the children's targets or, at a leaf, into the symbol. If there is no such $a$, all leaves below $v$ are $\bot$.

Let $\mathrm{Lst}(f)$ be the set of all $B$ whose encodings agree with $f$ on at least $\alpha n_K$ leaves, for a fixed $\alpha$. We need a deterministic decoder that never misses a member, and Proposition 3 gives one.

**The view.** The extractor builds its *view* starting from the triples of the tops, and visits the live covers in reverse order. For a cover $u$ it takes the first body that it has found for the true record $`\mathrm{rec}_u`$, the one that Verify derived. It reads the word $f_u$ under that body's cap, and adds the triples of the first member of $\mathrm{Lst}(f_u)$ that satisfies $R^{\mathrm{vis}}$. It halts if $|D|$ exceeds $q'$, the bound on all the queries of the run.

**The game.** The attacker outputs evidence. It *wins* if Verify accepts and, for some live edge, the view lacks a body that passes Check and Link for the derived pair $(\mathrm{rec},\mathrm{agg})$.

The classes are fixed before the attacker starts, and the view is built once, after it stops.

**One game for all heights.** A chain is accepted at many heights, and a union bound over them would pay $b$ at each. One game can cover them all. Suppose that the chain changes only by adding entries and tops, dropping slots as in Proposition 1, and deleting entries, keels, bodies and seals. Take as evidence every proof that a live edge ever reached, with each cover's slots as they were when it first became live, and every top with its body or seal. The live edges of this evidence are those that were live at some height, and by Proposition 1 their records are the same. Its log may repeat tokens, but the proof of Theorem 1 does not use that test, so Verify may omit it here. The bound then covers all these edges, if the limits count every proof and seal over the life of the chain, as the budget of Section E does for one year.

## C. Extraction at any depth

For the positions to test the word $f$, that word has to be fixed before they are drawn. So we want the rewinding to measure $f$ together with the cap, as if the prover had sent it. Lemma 1 shows that a query barely notices this measurement, and Lemma 2 concludes that the rewinding survives it. Lemma 3 is then the classical spot check.

**Lemma 1 (a read almost commutes).** Let $N$ add $\mathrm{Rd}(D,Y)$ to an output register, with $Y$ taken from a register $C$. Let $O$ be a query to $G_t$ that acts on neither register. Then $\Vert[O,N]\Vert\le 4\sqrt{2}\cdot 2^{-n/2}$, whatever the size of the tree.

*Proof.* Fix the queried input $x=(v,a)$, the value of $C$ and all cells except $x$. Both operators are block diagonal in these. The target $y_v$ is determined by $C$ and the cells at proper ancestors of $v$. If there is no target, the read ignores cell $x$. Otherwise, since $x$ has only one address, the read uses that cell only through the test $D(x)=y_v$.

So on this block $N=U_2+P_y(U_1-U_2)$, where $P_y=|y_v\rangle\langle y_v|$ acts on cell $x$, and $U_1,U_2$ are unitaries on the output register. Since CNOT commutes with $P_y$,

```math
\Vert[O,N]\Vert\le 2\Vert[O_x,P_y]\Vert\le 4\Vert[\mathsf{F},P_y]\Vert.
```

Write $y$ for $y_v$. We have $\mathsf{F}=1-|z\rangle\langle z|$ with $z=|+\rangle-|\bot\rangle$, and $\langle y|z\rangle=2^{-n/2}$. If $z'$ is the part of $z$ orthogonal to $y$, then $[\mathsf{F},P_y]=2^{-n/2}(|y\rangle\langle z'|-|z'\rangle\langle y|)$, which has norm at most $\sqrt{2}\cdot 2^{-n/2}$. ∎

The last step is Lemma 3.3 of [Don, Fehr, Majenz and Schaffner's work on online extraction](https://eprint.iacr.org/2021/280). Up to its constant, the whole lemma is an instance of the general commutator bound of [Chiesa, Di, Hu and Zheng](https://eprint.iacr.org/2025/2166), their Theorem 5.4.

**Lemma 2 (the word acts as direct data).** In Fact 3, let the program hold $D$ as a work register, and let each step query $G_t$, leave $D$ alone, or use $D$ as a control in the computational basis. Let $\Pi$ imply $|D|\le q'$, and let two reads take at most $T'$ steps. Let the extractor also measure $f=\mathrm{Rd}(D,Y)$ when it measures $`\mu_{j_0}`$. Then (iv) holds with $t_L=c(4T'+L)$, with the bound lowered by $16r(T'+L)2^{-n/2}$, with $`\mathrm{Bad}_j`$ allowed to depend on $f$ for $j\ge j_0$, and for a verifier that also reads $f$. The final outcome keeps $f$.

*Proof.* For $j\ge j_0$, replace $F_j$ by $`\hat{F}_j=\Pi-\hat{M}_j`$, where $`\hat{M}_j=\sum_{\mu,f}\Pi_{\mu,f}M_j\Pi_{\mu,f}`$ is the test with both $\mu_j$ and $f$ measured. We check (ii) and the three properties in (iii).

*The test barely changes.* Let Cp copy $\mu_j$ to $C$, and put $`X=W_j^{*}\mathrm{Acc}W_j`$, which is trivial on $C$ and on the output register. We have $`N\,\mathrm{Cp}\,|0,0\rangle\psi=\sum|\mu,f\rangle\Pi_{\mu,f}\psi`$. So $`\hat{M}_j`$ is the compression of $`\mathrm{Cp}^{*}N^{*}XN\,\mathrm{Cp}`$, just as $`\tilde{M}_j`$ is the compression of $`\mathrm{Cp}^{*}X\,\mathrm{Cp}`$.

The operator $N$ changes only its own register, under basis controls, so it commutes with Acc and with every gate except the queries to $G_t$. A clock step is a direct sum of blocks whose commutators with $N$ have norm at most $`\max(\Vert[U_{\tau},N]\Vert,\Vert[U_{\tau}^{*},N]\Vert)`$, and Lemma 1 bounds this. Summing over the clock steps,

```math
\Vert N^{*}XN-X\Vert\le 2\Vert[W_j,N]\Vert\le 8\sqrt{2}(T'+L)2^{-n/2}.
```

This bounds an operator, so it applies to the normalized state with no factor $1/b$. Hence $`\mathcal{E}_0`$ grows by at most $r$ times this amount. The loss in (iv) follows from $`\frac{4}{3}\cdot 8\sqrt{2}<16`$.

*The test is efficient.* The compression depends on $N$ only on the range of $\Pi$. So we may replace $N$ by the unitary that reads if $|D|\le q'$ and does nothing otherwise. It computes $f$, copies it and uncomputes all its scratch space, since an index of $D$ left behind would measure $D$. This takes at most $T'$ steps, once per pass, which gives the new $t_L$. As before, the test for $`\hat{F}_j`$ accepts only where the flag of $\Pi$ is set.

*The test respects the measurements.* By construction $`\hat{F}_j`$ commutes with $(\mu_j,f)$, and on a block it is the compression of $\Pi-M_j$. It commutes with $`y_{\le j}`$ and $`\rho_{<j}`$ because $M_j$ and the diagonal projectors $`\Pi_{\mu,f}`$ do. By the time $f$ is measured, the terms with $`j<j_0`$ have left the energy, and its other terms are diagonal. So Fill keeps $f$. The final outcome has this $f$ and lies in $\Pi$. A verifier that reads $f$ therefore accepts its openings, and then the tables, as in the proof of (iv). ∎

**Lemma 3 (the spot check).** Assume (H) and correct circuits. Let $\mathcal{V}^f$ be the verifier that takes $s_i=f[p_i]$, and rejects if one of these is $\bot$. There are sets $`\mathrm{Bad}_j`$, which depend on $f$ only for $j\ge j_1$ and have densities summing to at most $e+l_W\alpha^t$, with the following property. If $\mathcal{V}^f$ accepts and no challenge is bad, then some member of $\mathrm{Lst}(f)$ satisfies $R^{\mathrm{vis}}(\mathrm{hd};\cdot)$.

*Proof.* Take the sets $`\mathrm{Bad}_j^0`$ at $s_i=f[p_i]$. In round $j_1$, add the positions for which some $W\in\mathcal{W}$ with $\Lambda W\notin\mathrm{Lst}(f)$ has $\mathrm{Enc}(\Lambda W)[p_i]=f[p_i]$ for all $i$. Each such encoding agrees with $f$ on a fraction below $\alpha$. The product of its densities in the strata is at most the $t$-th power of their mean, so this adds a density below $l_W\alpha^t$. If no challenge is bad, (H) gives a $W$ that satisfies $R$ and agrees at all $t$ positions. So $\Lambda W\in\mathrm{Lst}(f)$, and it satisfies $R^{\mathrm{vis}}$ because the circuit is correct. ∎

The program that we rewind contains the attacker, the verifier and the whole extractor, so we count all of them. Let $k_V$ bound the queries of Verify. Let $`t_{\mathrm{ver}}`$, $`t_{\mathrm{top}}`$ and $`t_{\mathrm{view}}`$ be the worst-case reversible times of Verify, of extraction from the seals, and of the view. The last includes indexing the databases by address and value, reading, decoding and testing $R^{\mathrm{vis}}$. Put

```math
q'=q+2k_V,\qquad T'=T+2(t_{\mathrm{ver}}+t_{\mathrm{top}}+t_{\mathrm{view}}),\qquad t_L=c(4T'+L).
```

Let $`\kappa_{\mathrm{top}}`$ bound the probability that some accepted seal has no extracted valid triple. It is 0 if all tops are open, and Theorem 2 bounds it otherwise.

**Theorem 1 (extraction at any depth).** In the cost model of Section A, assume (H) and correct circuits, and let all covers have one class. With $\kappa,\Phi,L,J,K$ as in Fact 3 and $T'\ge 4000$, let $b>0$ satisfy

```math
17\kappa\Phi(e+l_W\alpha^t)+\frac{16r(T'+L)}{2^{n/2}}+\frac{Jrk\,\mathrm{cl}(Kt_L)}{2b}+\frac{\mathrm{cr}(Kt_L)}{b}+\frac{4r\,\mathrm{cl}^{\mathrm{dig}}(2cT',t_L)}{3b}<\frac{1}{2}.
```

Then

```math
\Pr[\mathcal{A}\text{ wins}]\le b+\kappa_{\mathrm{top}}+\mathrm{cr}_h(cT')+(10q^{\prime 3}+2Mt\mathsf{d})2^{-n}.
```

*Proof.* Let $\mathcal{A}'$ be one unitary that runs $\mathcal{A}$, Verify, extraction from the seals and the view, and then names a cover. It simulates $G_t$ and $G_s$ inside itself, as compressed oracles. No query follows Verify, and the later steps use the databases only as controls. So all the events below are diagonal in the final state, and have the same probabilities as in the measured game.

*Four exceptions.* These give the last three terms of the bound.

1. Some seal is not extracted. This has probability at most $`\kappa_{\mathrm{top}}`$.
2. A hash on some keel is not in $D$. We let Verify repeat its queries at the end, which is why $q'$ counts them twice. Fact 2 then gives $2Mt\mathsf{d}/2^n$.
3. Two cells of $D$ have the same value. A new value creates a collision only by equaling one of $q'$ outputs, and never removes one. Fact 1 gives $10q^{\prime 3}/2^n$.
4. The view holds a triple that is valid for a derived handle, but whose pair (rec, agg) is not the derived one. This is a collision of $h$, found in one run, so it has probability at most $`\mathrm{cr}_h(cT')`$.

*Descent.* Suppose that Verify accepts and no exception occurs. Each top has a valid body for its true pair, by Verify if it is open, and by (1) and (4) if it is sealed. Now visit the live covers in reverse order, and let $u$ have a body that is valid for $`\mathrm{rec}_u`$. If some member of $\mathrm{Lst}(f_u)$ satisfies $R^{\mathrm{vis}}$, then every derived slot of $u$ gets a valid triple, which has the true pair by (4). Every live cover is a top or has a later live parent. So if $\mathcal{A}$ wins, there is a first $u$ with a valid body and no such member. This is the cover that $\mathcal{A}'$ names, by writing its points, direct data and openings to the proof registers.

The word $f_u$ agrees with the public keel. Indeed, Check says that $Y$ holds the recomputed entry above each $p_i$. By (2) and (3), each input on the public path is in $D$ and is the only one with its value. So the read follows that path, and $f_u[p_i]=s_i$.

*The projector.* Let $\Pi$ say all of the following, for $f=\mathrm{Rd}(D,Y)$. The cells of $G_1$ at the named points are valid, and so are the digests and openings. We have $|D|\le q'$. The verifier $\mathcal{V}^f$ accepts with the challenges in those cells. No member of $\mathrm{Lst}(f)$ satisfies $R^{\mathrm{vis}}(\mathrm{hd};\cdot)$.

By the descent, a win without an exception lies in $\Pi$. The predicate reads the proof registers, $r$ cells and $D$, and mentions no other proof in the evidence. Its tail computes one record's values, indexes $D$ afresh, checks one body and decodes once. The first is part of $`t_{\mathrm{ver}}`$, of which only the queries are repeated, and the worst case of $`t_{\mathrm{view}}`$ includes the others. So the tail fits within the doubled times in $T'$.

*One rewinding.* Suppose that $\Pi$ has weight at least $b$. Apply Lemma 2 with the sets of Lemma 3, noting that hd is part of each $y_j$ and that a read is part of $`t_{\mathrm{view}}`$. By the theorem's condition, with positive probability $\mathcal{V}^f$ accepts the filled tables and no challenge is bad. Lemma 3 then gives a member of $\mathrm{Lst}(f)$ that satisfies $R^{\mathrm{vis}}$. But the final outcome lies in $\Pi$, with the same hd and $f$, so there is none. Hence the weight of $\Pi$ is below $b$. ∎

For a fixed shape of the cover's proof, the depth, the fan-in and the reuse of proofs enter only through $T'$, $q'$ and the count $M$. No extractor runs inside another, and no trace is ever decoded. The hash $h$ has to resist collisions only for one run. At the much larger time $Kt_L$ it is merely part of a predicate, which is why 256 bits are enough for it.

The live covers may also have several classes, if each meets (H), has a correct circuit and satisfies the theorem's condition with its own parameters at the common $q'$ and $T'$. We then take one projector for each class, which also says that the named cover has that class. The term $b$ is paid once for each class, and $`\mathrm{cr}_h(cT')`$ once for each key of $h$. The other exceptions are paid once in all, at the largest $t\mathsf{d}$ and the least $n$.

## D. The seal

A seal is a final proof that stands in for a top's body. No circuit ever checks it, so all its hashing can use an oracle, and its witness can be read from the database without rewinding. That reading counts toward $T'$, so we want it to be cheap.

The protocol is of the same kind as [Novakovic and Angeris's](https://eprint.iacr.org/2025/1187) Ligerito and [Arnon, Chiesa, Fenzi and Yogev's](https://eprint.iacr.org/2024/1586) WHIR. It encodes the rows of a matrix, folds them into one row, reshapes that row into a smaller matrix, and repeats. The extractor runs this backward. Once it knows a folded row, it can see which committed columns agree with it, and treat the others as erased. Filling in erasures takes only FFTs, and no error correction. [Bünz, Chiesa, Fenzi and Wang](https://eprint.iacr.org/2025/753) introduced extraction by erasure correction, for their accumulation scheme WARP.

In this section several letters, among them $d,e,k,m,n$ and $M$, have local meanings.

### The protocol and its decoder

The field $\mathbb{F}$ has FFT domains $L_i$ of size $n_i$, each with a disjoint coset. At level $i$ the matrix has $m_i=2^{a_i}$ rows of length $k_i$, where $`k_i=m_{i+1}k_{i+1}`$. The rows are encoded with the Reed–Solomon code $C_i$ of dimension $k_i$ on $L_i$, and we fix a radius $`e_i<n_i-k_i`$. The committed word $f_i$ has one symbol for each column of the encoded matrix.

A *witness* is a matrix $M\in\mathbb{F}^{m_1\times k_1}$ from which a valid triple for the handle can be read, such as the trace of a correct circuit. The prover first commits to $f_1$, the encoding of its witness. A *front end*, whose messages are all in the clear, reduces the relation to one inner-product claim $\langle A,M\rangle=\sigma$. It has to be sound in the following sense, and Proposition 2 gives one that is.

**Hypothesis (F).** The domain $L_1$ lies in a subfield $\mathbb{K}$ of $\mathbb{F}$, possibly $\mathbb{F}$ itself, and the columns of $f_1$ are parsed as vectors over $\mathbb{K}$. For each fixed $M$ over $\mathbb{K}$, every round of the front end has a set of bad challenges, of density at most $e_P$, fixed by $M$ and the transcript so far. If the checks pass, no challenge is bad and the final claim is true, then $M$ is a witness.

Level $i$ then has three steps.

1. *Fold, $a_i$ times.* As in sumcheck, the prover sends a quadratic $P$ with $P(0)+P(1)=\sigma$. On a challenge $\beta$, the two halves $X_0,X_1$ of the rows are replaced by $(1-\beta)X_0+\beta X_1$, in $M$, in $A$ and in the word, and $\sigma$ becomes $P(\beta)$. At the end, one row $u$ and one folded word $f'$ remain.
2. *Commit.* The prover reshapes $u$ into the next matrix and sends its encoding $`f_{i+1}`$. At the last level it sends $u$ in the clear instead.
3. *Query.* The challenge is $`(x_1,\ldots,x_{t_i},\gamma)`$, with independent uniform entries. The verifier reads the columns $x_s$ of $f_i$ and folds them. It adds $\sum_s\gamma^s\mathrm{ev}(x_s)$ to $A$ and $\sum_s\gamma^sf'(x_s)$ to $\sigma$, where $\langle\mathrm{ev}(x),u\rangle$ is the encoding of $u$ at $x$. At the last level it then checks the claim.

A malicious prover may leave some columns *absent*, and the verifier rejects if it asks for one.

**The decoder** stops if some $f_i$ has fewer than $n_i-e_i$ present columns. Otherwise it works backward from the last $u$. At level $i$, let $S$ be the present columns at which the encoding of $u$ equals $f'$, and let $`Z=\prod_{x\in L_i\setminus S}(X-x)`$, which vanishes on the others. For each row of $f_i$, the decoder interpolates the row's product with $Z$ on $L_i$, evaluates the result on the coset, divides by $Z$ and interpolates again. The resulting rows make up the $u$ of the previous level or, at level 1, the witness.

This takes three FFTs for each row, and a product tree for $Z$. With 16 rows, [an implementation](../../code/quantum-proofs/keeled-merges-quantum-game/erasure.c) over a 31-bit field takes 37–58 multiplications per encoded field element, against 8–11 for encoding.

### Why the decoder works

To go backward through a fold, we need to know that if the folded word is close to the code, then both halves agree with codewords on the very columns where the fold does. This is the *mutual correlated agreement* that the authors of [WHIR](https://eprint.iacr.org/2024/1586) introduced. They also prove it below the unique-decoding radius (their Section 4.2), with the count of the second case below.

**Lemma 4 (bad folds).** Let $C$ be a Reed–Solomon code of length $n$, dimension $k$ and distance $d=n-k+1$, and let $f_0,f_1$ be words over $\mathbb{F}^m$. Call $\beta$ *bad* if there is a set $S$ with $|S|\ge n-e$ on which the fold agrees with a word of $C^m$, but no word of $C^{2m}$ agrees with $(f_0,f_1)$ on $S$. If $`3e<d`$, then at most $\max(1,2e)$ values are bad. If $2e\le n-k$, then at most $n$ are.

*Proof.* Suppose first that some codewords $(c_0,c_1)$ differ from $(f_0,f_1)$ exactly on a set $\Theta$ with $`|\Theta|+e<d`$. We claim that at most $|\Theta|$ values are bad. Let $\beta$ be bad, with codeword $c$ on $S$. Then $c$ and the fold of $(c_0,c_1)$ agree on $S\setminus\Theta$, which has at least $k$ points, so they are equal. Since $\beta$ is bad, $S$ meets $\Theta$ in some $x$. With $g_i=f_i-c_i$, we have $(1-\beta)g_0(x)+\beta g_1(x)=0$ and $(g_0,g_1)(x)\ne 0$. For each $x$ this has at most one solution $\beta$, which proves the claim.

Let $`3e<d`$. If two values are bad, then solving two linear equations in their codewords gives a pair $(c_0,c_1)$ with $|\Theta|\le 2e$, and the claim applies.

Let $2e\le n-k$. We can view $C^m$ as the Reed–Solomon code on the same domain over the extension of degree $m$. If more than $n$ values were bad, more than $n$ points of the line $f_0+\beta(f_1-f_0)$ would be within distance $e$ of this code. Theorem 4.1 of [Ben-Sasson et al.](https://eprint.iacr.org/2020/654) would then give a pair with $|\Theta|\le e$, contradicting the claim. ∎

**Lemma 5 (backward decoding).** Assume (F). For any number of rows, let $B_i$ bound the number of bad values and $l_i$ the list size of $C_i$ at radius $e_i$. We can take $l_i=1$ if $2e_i\le n_i-k_i$, and also for the row sent in the clear. Then each challenge has a bad set, fixed before it is drawn, of density at most

```math
e_s=\max_i\max\Big(l_1e_P,\ \frac{B_i+2l_i}{|\mathbb{F}|},\ l_{i+1}\Big(\big(1-e_i/n_i\big)^{t_i}+\frac{t_i}{|\mathbb{F}|}\Big)\Big),
```

such that if the verifier accepts and no challenge is bad, the decoder outputs a witness.

*Proof.* Fill the absent columns with 0. Call a matrix *good* at some stage if it satisfies the current claim, and its encoding agrees with the current word on at least $n_i-e_i$ present columns. We show that a good matrix after a challenge gives a good matrix before it, unless the challenge is bad. We start from the row sent in the clear, which satisfies the final claim.

*A query challenge* is bad if one of two things holds for some $u$ in the list of $`f_{i+1}`$. Either $u$ agrees with $f'$ on fewer than $n_i-e_i$ present columns, yet all the $x_s$ are among them. Or the $t_i+1$ claims being combined do not all hold, yet their sum with powers of $\gamma$ does. If the challenge is not bad, a good $u$ after the round satisfies all the claims. So it agrees with $f'$ at all the $x_s$, which are present because the verifier accepts, and it is good before the round.

*A fold challenge* is bad if it is bad in the sense of Lemma 4, or if some $M$ in the list has $P_M\ne P$ but $P_M(\beta)=P(\beta)$. Here $P_M(X)$ is the inner product of the folds of $A$ and $M$ at $X$. Otherwise, let $M'$ be good after the fold, with agreement set $S$. Some $M$ agrees with the unfolded word on $S$, and its fold is $M'$ because $|S|\ge k_i$. Then $P_M(\beta)=P(\beta)$, so $P_M=P$ and $\langle A,M\rangle=P(0)+P(1)=\sigma$. Thus $M$ is good.

*The decoder finds these matrices.* Agreement survives folding, so $M$ has the same agreement set as $M'$, and one $S$ serves the whole level. A row polynomial times $Z$ has degree below $`k_i+e_i<n_i`$, and equals the row of $f_i$ times $Z$ everywhere on $L_i$. So interpolation recovers it.

*For the front end,* take the union of the sets of (F) over the list of $f_1$. Its members lie over $\mathbb{K}$, since each row interpolates at least $k_1$ values in $\mathbb{K}$. ∎

### Making it non-interactive

The statement $x=(\mathrm{par},\eta)$ comes first, in full, in every input to $G_s$. Columns and tree nodes carry the label $(x,i,\text{height},\text{position})$. The transcript is hashed in a chain,

```math
\mathsf{s}_j=G_s(x,j,\mathsf{s}_{j-1},\rho_{j-1},\text{message},\text{root}).
```

The oracle has one range, of at least $\nu$ bits. Values in the trees and the chain are truncated to $\nu$ bits. We call them *pointers*, and an input holds at most three. A *challenge cell* $`(x,\mathsf{s}_j,\text{nonce})`$ gives $(0^g,\rho_j)$. The number of zero bits may differ from round to round. In that case we multiply each round's own bad density by its own $2^{-g}$, and $e_s2^{-g}$ below stands for the largest of these products.

The reduction already knows the witnesses of honest sealers, so it need not extract them. Call $x$ *honest* from the moment that an honest sealer holds a checked witness for it, which is before that sealer's first query with label $x$. An *honest query* is one that an honest sealer makes with an honest label. The second part of the theorem takes advantage of this.

**Theorem 2 (extraction from seals).** Under (F), for all seals at once,

```math
\kappa_{\mathrm{top}}\le 10q^{\prime 2}\max(e_s2^{-g},\,4q'2^{-\nu})+2k_V2^{-\nu}.
```

Suppose further that the honest parties' turns are classical, and that at most $q_a$ queries to $G_s$, including those of Verify, are not honest. Then

```math
\kappa_{\mathrm{top}}\le\Big(q_a\sqrt{10e_s2^{-g}}+q'\sqrt{40q'2^{-\nu}}\Big)^2+2k_V2^{-\nu},
```

and the lengths of the decoded words sum to at most $q_a\max_i n_i/(n_i-e_i)$.

*Proof.* Given $(x,\mathsf{s})$, let Ext follow pointers through the database, each time taking the least entry of the right type and label. It returns a prefix of a transcript, whose challenges are those written in the chain's inputs, and in which the columns that it cannot find are absent. If the chain is incomplete, we take the bad set to be empty. Let $\mathsf{B}$ be the set of databases in which two pointer entries collide, or a challenge cell holds $(0^g,\rho)$ with $\rho$ bad for the prefix that Ext returns.

We apply Fact 1. Ext never follows a challenge cell, so the values of such a cell lead into $\mathsf{B}$ with density at most $e_s2^{-g}$, and never out of it. A new pointer makes no collision and changes no result of Ext, unless it equals one of $q'$ outputs or one of $3q'$ pointers inside inputs. Outside $\mathsf{B}$ and the exception of Fact 2, the chain and the openings of each accepted seal are those that Ext finds, its challenges are the true ones, and none is bad. Lemma 5 then gives a witness.

*The second bound.* Leave the honest $x$ out of the clause on challenge cells. Only queries to $G_s$ change its database. Such a query then adds at most $\sqrt{40q'2^{-\nu}}$ to the norm on $\mathsf{B}$, and a further $\sqrt{10e_s2^{-g}}$ if it is not honest. Let $R$ be the most that the remaining queries can add. By induction on the classical history, the square root of the final weight on $\mathsf{B}$ is at most $\Vert\mathsf{B}\psi\Vert+R\Vert\psi\Vert$. Branching leaves $D$ alone, so Minkowski's inequality carries the bound across it, and a larger honest set only shrinks $\mathsf{B}$.

*The lengths.* Decode once for each $x$ that never becomes honest. Present columns with different $(x,i)$ are different entries of $D$, and at most $q_a$ entries have such labels. A word of length $n_i$ is decoded only if it has $n_i-e_i$ of them. ∎

If $D$ is indexed by label, all the searches together take time $|D|$.

## E. Parameters

We fix a proof system and a decoder, count what the rewound program does, and evaluate Theorem 1. The sizes, times and widths are in the output of [one script](../../code/quantum-proofs/keeled-merges-quantum-game/merge.py), which runs [the size model](../../code/quantum-proofs/keeled-merges-quantum-game/model.py). [A second script](../../code/quantum-proofs/keeled-merges-quantum-game/limits.py) gives the work of Verify, the cost of longer pointers, and the wider covers at $b=2^{-20}$.

### The proof of a cover

We use the merge proof in Section J of [aggregation with challenges derived outside the circuit](../recursion/native-challenge-aggregation.md#the-merge-proof), and its notation. The trace $W$ is a matrix of 64-bit words, elements of $\mathbb{K}=\mathrm{GF}(2^{64})$, in $2^{\mathrm{nb}}$ blocks of 200 words. It must satisfy bit constraints that are the same in every block, products and linear equations over $\mathbb{F}=\mathrm{GF}(2^{192})$, and *public equations* $`\langle W,\mathbf{P}_i\rangle=\mathsf{x}_i`$ with known weights. The first message is the encoded matrix $U_0$, with $m$ rows of degree at most $D_0$, and at most $L_0$ matrices are close to it. Challenges come from a set $\mathcal{C}$ of $2^{191}$ elements. The circuit $R(\mathrm{hd};W)$ consists of the constraints and of the public equations that fix the constants and hd. We tie in the keel, and we make the prover evaluate its matrix at a random point, which leaves at most one candidate in the list. That evaluation is the out-of-domain sample of [Ben-Sasson, Goldberg, Kopparty and Saraf](https://eprint.iacr.org/2019/336). Together these take three additions.

1. The cap $Y$ goes with $U_0$, so $j_0=1$. The first challenge has two more entries $\zeta,\xi\in\mathcal{C}$.
2. The second message also holds a value $v\in\mathbb{F}$. Its challenge also holds the positions, so $j_1=2$. In the model the range of $G_1$ has a factor for each stratum. Reducing a 64-bit word modulo the length of a stratum instead raises $\alpha$ by a factor below $1+2^{-43}$.
3. There are further public equations. One says $`\sum_{i<m}\xi^i\widehat{W[i,\cdot]}(\zeta)=v`$, where the hat is the row's polynomial. The others say $\mathrm{Enc}(\Lambda W)[p_i]=s_i$, word by word.

**Proposition 2 (the layout).** (a) This proof meets (H) with $l_W=1$. The density $e$ is the sum of the errors in Theorem 11 there, plus $\binom{L_0}{2}(m+D_0)/\lvert\mathcal{C}\rvert$.

(b) For a correct circuit and a statement whose public equations are known at the start, the messages between $U_0$ and the first fold meet (F), with $M=W$. The density $e_P$ is the largest error of those rounds in Theorem 11, without the factor $L_0$.

*Proof.* (a) We follow the proof of Theorem 11, whose candidates in these rounds are the matrices close to $U_0$. The public equations first enter with the challenge $\tau$ that batches them, which answers the fifth message or a later one. Before that round, call a candidate live if it meets the conditions there other than the public equations. The counts of challenges that make a candidate live do not use those equations, so they stand, and these bad sets depend on neither the $p_i$ nor the $s_i$. By the round of $\tau$, all weights and targets are fixed by the transcript, the $p_i$ and the $s_i$. From there on the proof applies as written. So if the verifier accepts and no challenge is bad, some $W$ close to $U_0$ meets all the constraints and all the public equations.

Call the first challenge bad also if two candidates give the same value in the equation for $v$. Their difference is a nonzero polynomial in $\xi$ and $\zeta$ of total degree below $m+D_0$, which gives the added density. Let $\mathcal{W}$ hold the candidate with value $v$ if there is exactly one, and be empty otherwise. It is fixed by the second message, and it contains $W$.

(b) These rounds treat each candidate on its own. They end with one check on the messages, (V1) there, and with the claim $\langle W,\mathbf{A}\rangle=\langle\gamma,\mathsf{y}\rangle$. A candidate is live at the end exactly if both hold. ∎

We take each list at the threshold $(1+1/2\mu)\sqrt{nD}$, for a multiplicity $\mu$ of the analysis, and count bad folds by part 2 of [the theorem on mutual correlated agreement](../short-proofs/johnson-correlated-agreement.md).

### The size of a cover

We price a call of $H$ or $h$ as one of TurboSHAKE256, which absorbs two nodes of 64 bytes and a tag. Its twelve Keccak rounds fill two blocks, each with [seven states and a control word](three-hash-ladder.md#keccak-in-the-table) in 176 words, and leave 24 words of each block free. Six rounds take 9,600 of a block's 12,288 bit constraints, and four lanes give each block 12 products and 12 linear equations over $\mathbb{F}$. The wiring of a call ties at most 45 words, which takes 15 of those equations for its two blocks. For each child, a cover makes the hash calls of Check and hashes the cap and the record. The digests are chained, so that each message is hashed once: round $j$ hashes its data with the 512-bit output of the round before, and $d_j$ is the first bits of the result.

The string par is not charged. It comes first, padded to whole blocks of the sponge, so the state after it is the same in every call of a class. Public equations fix that state for $h$, with targets that Verify computes, and the child's record supplies it for $H$. The lengths of oracle inputs leave par out in the same way.

The child's record is part of the witness, so the rest of Check is done with products. The record holds the last weight vector of the child's proof and the target of its first equation, which Verify computes except for the term in $v$. The circuit adds that term from the body. The circuit computes the other coefficients, at one product each, since a Lagrange coefficient $u$ at a node $w$ makes $u(z+w)$ a fixed multiple of $s(z)$, for the vanishing polynomial $s$ of the nodes. A product takes three free words. A node of a Merkle path takes ten: eight to order its two children, and two to shift the position. To compare the keel's entries with the cap, a tree of two-way selections picks one root from each stratum, at four words for each entry of the cap. This is where the strata help, since an entry can be picked by only one position. In all, these use about a third of the free words.

Since the child may be a cover too, the size is a fixed point. A search picks the shape with the fewest hash calls in Check, at a first rate of at least 1/28. We then take the shortest keel paths for which the children's checks fit in the blocks. A base proof, with its agg, is charged like a cover, though one over a prime field could cost many times more to check.

| Fan-in | Blocks | Hash calls | Rounds $r$ | Openings per tree | Witness $B$ | Cap | Siblings per path |
|-:|-:|-:|-:|-|-:|-:|-:|
| 2 | $2^{14}$ | 7,246 | 11 | 53, 34 | 0.81 MB | 6,345 | 8 |
| 8 | $2^{16}$ | 26,304 | 13 | 53, 36, 34 | 2.5 MB | 2,444 | 11 |
| 64 | $2^{19}$ | 246,080 | 13 | 53, 36, 34 | 24 MB | 1,457 | 15 |

These shapes have $`e<2^{-116.8}`$. Each round has $g=22$ zero bits, and the round that draws the positions has two more.

The cap trades bytes on chain for bytes in the body and for blocks. With twice the blocks, a cover leaves 15.1 kB at fan-in 8 and 19.3 kB at fan-in 64, and its body grows to 0.46 and 0.63 MB.

**Times.** All rates are for one core of a Xeon 8375C. We charge 133 µs for a block, the rate that [we measure](../../code/quantum-proofs/three-hash-ladder/proof_times.out) for PK, the value proof of [the three-hash ladder](three-hash-ladder.md), which proves the same Keccak block by a related proof system, at the lower rate of 1/56. A try of a grind takes 74 ns, the keel's encoding 1.2 ns per coded byte, and a node of its tree 55 ns, as [measured for the classical keels](../../code/recursion/keeled-escrow-nodes/rates.out). Grinding then takes 4.4 to 5.0 s of each merge, and the keel 0.2, 0.7 or 7 s. The first matrix takes 0.7, 2.8 or 22 GB of memory.

The times take the children's records as given. A merger that validates the chain already has them, and another can get each with the body, for a further 20 to 34 kB. To derive one afresh, from the handles in its statement, is the work of Verify. For all the children of a merge of covers, the model allows it $2^{28}$, $2^{32}$ or $2^{38}$ multiplications in $\mathbb{K}$.

### The decoder of the keel

The code has four rows over $\mathbb{K}$, so that a symbol has 32 bytes. A row is a polynomial of degree below $k_K=\varrho n_K$, evaluated at points $w_0,w_1,\ldots$ that are sums of the elements of a Cantor basis. The first $2^i$ points then form a subspace, and the additive FFT of [Lin, Chung and Han](https://arxiv.org/abs/1404.3458) evaluates or interpolates on any coset of it with $i2^{i-1}$ multiplications. We use [Sudan's](https://doi.org/10.1006/jcom.1997.0439) list decoder with degree $\ell$. The letters $Q,S,X,Y$ are local to this subsection. Let $A=\alpha n_K$ be an integer with

```math
\sum_{j=0}^{\ell}\max\big(0,\,A-j(k_K-1)\big)>n_K .
```

The decoder treats each row $f$ in three steps, skipping the positions where the word is $\bot$, and then joins the rows. The *weighted degree* gives $X$ the weight 1 and $Y$ the weight $k_K-1$.

1. *Interpolate.* Find a nonzero $Q(X,Y)$ of degree at most $\ell$ in $Y$ and least weighted degree that vanishes at all $(w_x,f_x)$. Kötter's algorithm keeps $\ell+1$ polynomials, starting from $1,Y,\ldots,Y^{\ell}$. At each point it takes the one of least weighted degree among those that do not vanish, with ties going to the lowest starting power of $Y$, subtracts multiples of it from the others, and multiplies it by $X-w_x$. Following [Nielsen](https://arxiv.org/abs/1406.0053), we multiply these row operations together along a binary tree, here the tree of cosets. A node takes the matrix of its left half, evaluates it on the right half to update the values there, takes the matrix of the right half, and multiplies the two on its own points.
2. *Choose a point.* Evaluate $Q$ at $2\ell A$ values of $X$. Among those where it keeps its degree in $Y$, take an $x_0$ at which $Q(x_0,Y)$ has the most simple roots in the algebraic closure. Two greatest common divisors give that number.
3. *Lift.* Find the simple roots of $Q(x_0,Y)$ in $\mathbb{K}$, separating them by traces. Lift each to a power series in $X-x_0$ by Newton's iteration, cut it to $k_K$ terms, and encode it. Keep it, with its set of agreements, if that set has at least $A$ elements.
4. *Join.* Go through the rows, and keep the tuples of candidates whose sets have at least $A$ elements in common.

**Proposition 3 (the decoder).** Let $k_K\ge 2$ and $A^2>n_K(k_K-1)$. The decoder outputs $\mathrm{Lst}(f)$. In step 1, a node of $2^i$ points takes at most $(\ell+1)^2\big((i+\ell+1)2^i+\ell+4\big)$ multiplications beyond those of its halves, whatever the word.

*Proof.* A member of the list agrees with every row on a common set of $A$ positions. So it is enough to find, for each row, every $p$ of degree below $k_K$ that agrees with $f$ on $A$ positions. The join then loses no member. After each row it holds a list of the code on the rows so far, whose size obeys the Johnson bound.

Kötter's polynomials form a basis of the solutions over $\mathbb{K}[X]$. Order monomials by weighted degree, and then by the power of $Y$. By the rule for ties, the pivot has the least leading monomial, so the $j$-th polynomial keeps its leading term at $Y^j$. So no combination has smaller weighted degree than the least of them. The displayed inequality gives more coefficients than conditions, so that degree is below $A$. Then $Q(X,p(X))$ has degree below $A$ and at least $A$ roots, so $Y-p$ divides $Q$.

Next, $Q$ is squarefree. If $Q=u^2u'$ with $u$ not constant, then $uu'$ vanishes wherever $Q$ does and has smaller weighted degree. Let $S$ be the product of the irreducible factors of $Q$ with nonzero derivative in $Y$. Over the closure of $\mathbb{K}(X)$, the simple roots of $Q$ are the roots of $S$, and $p$ is one of them. Take $x_0$ where the leading coefficient of $Q$ does not vanish. All roots of $Q$ then specialize to the roots of $Q(x_0,Y)$, with multiplicity, and a simple root can come only from a simple root. So there are at most $\deg_YS$ simple roots, with equality only if every root of $S$ stays simple. Equality holds where the resultant of $S$ and $\partial Q/\partial Y$ does not vanish. That resultant is nonzero, of degree below $(2\ell-1)A$, and the leading coefficient has degree below $A$. So step 2 finds a point with equality. There $p(x_0)$ is a simple root, and $p$ is the only power series that lifts it.

*The count.* Each point multiplies one row by a linear factor, so the matrix of a node has entries of degree at most $2^i$. We keep their coefficients and their values on the node's points. With $N=2^{i-1}$, a node evaluates each half's matrix on the other half, for $(i-1)N/2+1$ multiplications an entry. It updates the values, for $N$ an entry, multiplies the matrices at $2N$ points and at the leading coefficient, for $(\ell+1)(2N+1)$, and interpolates, for $iN+1$. ∎

[An implementation](../../code/quantum-proofs/keeled-merges-quantum-game/decoder.c) stops the tree at 32 points and keeps only the final row along the last branch. It finds members planted on $A$ or $2A$ columns, among random columns, absent columns, other codewords and a factor $Y^2+u(X)$. [The formula](../../code/quantum-proofs/keeled-merges-quantum-game/decoder_cost.py) for step 1 equals its count on words with no absent column, at lengths up to 50,176, and the bounds for the other steps hold. At the length of a keel they add under a tenth. At rate 1/64 and $\ell=7$ we have $\alpha=0.18$, and a row takes 23,000 to 32,000 multiplications per leaf at our three sizes.

To turn these into steps we count gates. To compute and uncompute twelve Keccak rounds takes $2\cdot 12\cdot 6{,}400=153{,}600$. A schoolbook multiplication in $\mathbb{K}$ with two additions takes 8,454, so we let a step hold 16 of them. Their operands lie in plain arrays, and we charge a fetch from an array one gate for each bit, which fits in the 18,000 gates left over. (A row of the table of budgets prices dearer memory, at one multiplication to a step.) In characteristic 2, adding a product to a word is its own inverse. So a clock step runs its 16 once, in an order set by its direction, beside one hash call and one access to a database, and $c=3$ pays for all three. Decoding then takes $2^{13.5}$ to $2^{14.0}$ steps per byte of witness.

### The attacker and the load

We allow the attacker $2^{60}$ steps, all of which may be queries. The base proofs are the load of Section F of [the table-filling extractor](table-filling-extraction.md): a year at 50,000 transactions per second, or $2^{40.5}$ in all, each with $2^{22.2}$ steps and $2^{13}$ queries.

The view has to decode the witness of every live cover. We budget 2 kB of witness per transaction, or $2^{51.5}$ bytes in the year, so consensus can admit $2^{31.9}$, $2^{30.3}$ or $2^{27.0}$ covers. These are the 124, 40 and 4 per second of the opening table. We allow as many sealed tops as covers. Merges that are never posted need no decoding, but they count in $T$ and $q$, as part of the attacker's $2^{60}$.

At fan-in 2 the parts are as follows.

| Part | How it is counted | Total |
|-|-|-:|
| $q'$ | The attacker, the base proofs, and for each cover its grinding, keel and seal; Verify twice | $2^{60.6}$ |
| $T$ | The same parties, with two steps for a try and $2^{13}$ for proving a block | $2^{63.1}$ |
| $`t_{\mathrm{ver}}`$ | The queries of Verify, and $2^9$ steps per block for the weights | $2^{54.9}$ |
| $`t_{\mathrm{top}}`$ | For each seal, $5\cdot 2^{21}$ encoded elements at 184 multiplications in $\mathbb{K}$ | $2^{58.7}$ |
| $`t_{\mathrm{view}}`$ | Two accesses for each database entry, one for each node read, decoding, and a check of each member of a list | $2^{65.1}$ |

Grinding is counted at 1.01 times its mean, and the honest parties stop if their total exceeds that, which over $2^{30}$ or more grinds has negligible probability. The index is a second dictionary of the kind that holds the databases, keyed by address and value and keeping the least input. As for the databases, an access to it costs one unit. The 184 multiplications are three for each of the erasure decoder's 58, nine for a fold and one for a lookup. So $T'=2^{66.3}$, most of it for decoding, and it is $2^{66.4}$ and $2^{66.7}$ at fan-in 8 and 64.

### Hash widths

Our figures treat $H$ as a random function. At width $\mathsf{w}$, Lemma 6 of [the table-filling extractor](table-filling-extraction.md) yields $\mathrm{cr}(\tau)\le 2\tau^3/2^{\mathsf{w}}$ and $\mathrm{cl}(\tau)\le 2(\tau+3)^3/2^{\mathsf{w}}$. For two stages it yields $\mathrm{cl}^{\mathrm{dig}}(\tau_1,\tau_2)\le\big(2(\tau_1+2)^3+68(\tau_2+1)^2\big)/2^{\mathsf{w}}$. Because $H$ must be a real hash, these values are assumptions.

Of the 1/2 in Theorem 1, we allot 0.3 to the first term, 0.01 to the second, 0.09 to the two terms in the nodes and 0.09 to the last. A node then needs

```math
\mathsf{w}\ge 1+3\log_2 Kt_L+\log_2\frac{Jrk/2+1}{0.09\,b}.
```

Almost all of this is three times the logarithm of the reduction's running time, so each doubling of $T'$ or of $c$ adds 3 bits. At fan-in 2 we have $r=11$, $k=15$ and $J=38$. With $b=1/4$ this gives $\Phi\approx 2^{187.5}$, $t_L\approx 2^{96.2}$, $K\approx 2^{48.1}$ and $Kt_L\approx 2^{144.2}$, so a node needs 451 bits. The model's nodes of 512 bits are wide enough at all three fan-ins.

The first term has $17\kappa\Phi\approx 2^{114.3}$, which allows $e+\alpha^t2^{-2}\le 2^{-116.0}$. The digests need 217 to 219 bits and $n$ needs 218 or 219, so we take 224 bits for both. Measuring the preimage of a chained digest link by link adds to $\mathrm{cl}^{\mathrm{dig}}$ at most $r-1$ terms of the same form at 512 bits, which move no figure.

The table shows what other budgets need at fan-in 2, with the cover sized afresh for each.

| | $q'$ | $T'$ | Node bits | Digest bits | Least $n$ | On chain |
|-|-|-|-:|-:|-:|-:|
| Our budget | $2^{60.6}$ | $2^{66.3}$ | 451 | 217 | 218 | 12.4 kB |
| Clock steps at $c=8$ | $2^{60.6}$ | $2^{66.3}$ | 456 | 222 | 218 | 12.4 kB |
| One multiplication to a step | $2^{60.6}$ | $2^{70.0}$ | 462 | 229 | 225 | 13.0 kB |
| Ten years of one class | $2^{62.5}$ | $2^{69.5}$ | 464 | 227 | 226 | 13.3 kB |
| A cover for each of $2^{40.5}$ transactions | $2^{67.6}$ | $2^{74.5}$ | 485 | 242 | 241 | 16.9 kB |
| $b=2^{-20}$ | $2^{60.7}$ | $2^{66.3}$ | 496 | 244 | 236 | 16.7 kB |

In the fifth row, honest grinding makes far more queries than the attacker does. In the last two, the proof needs more openings, so a smaller cap keeps it within $2^{14}$ blocks and a path has 9 siblings.

On a random permutation, Theorem M of [the collapsing bound for sponges](sponge-collapsing-bound.md) takes the place of Lemma 6. With the 512-bit capacity of TurboSHAKE256, its bounds for a node are below these values at every width up to 510 bits, and a node of 512 bits is worth 510. For a digest of 224 bits, with stages of $2^{69}$ and $2^{96}$, its bound is 0.70 of the value for two stages.

### The keel

At fan-in 2 the witness has 0.81 MB, which at rate 1/64 makes $2^{20.6}$ leaves. A leaf and its 8 siblings of 28 bytes take 256 bytes, and $t=47$ of them take 12.0 kB. Eleven digests with 4-byte nonces and two 4-byte pointers bring the total to 12.4 kB. Such a pointer reaches $2^{32}$ entries, enough for a year of batches of 1,024 transactions. Full covers at the rates in the last row of the opening table make about $2^{33}$ entries in a year. A fifth byte then moves one size in that table, from 21.9 to 22.0 kB at fan-in 64.

A lower rate or a higher degree lowers $\alpha$, so that fewer positions suffice. But it slows the decoder, whose time is part of $T'$, and the gain soon ends. Each row below is sized at its own $T'$.

| Rate $\varrho$ | $\ell$ | Positions $t$ | On chain | Steps to decode a year | Node bits |
|-|-:|-:|-:|-:|-:|
| 1/16 | 2 | 85 | 16.8 kB | $2^{59.7}$ | 445 |
| 1/16 | 4 | 70 | 13.9 kB | $2^{61.3}$ | 445 |
| 1/32 | 5 | 56 | 12.7 kB | $2^{62.9}$ | 447 |
| 1/64 | 7 | 47 | 12.4 kB | $2^{65.0}$ | 451 |
| 1/128 | 10 | 40 | 11.7 kB | $2^{67.2}$ | 457 |
| 1/256 | 15 | 35 | 11.6 kB | $2^{69.6}$ | 464 |

### The seal

A seal proves one slot of the cover relation, which takes $2^{13}$ blocks at each of our fan-ins, or a matrix of $2^{21}$ words. Proposition 2(b) gives its front end, with $e_P<2^{-173}$ and 14.4 kB of messages. Take $\nu=256$, rate 1/4 and the unique-decoding radius, with $g=24$ on the query challenges and no grinding elsewhere. Then $`\kappa_{\mathrm{top}}=2^{-6}`$ takes 158 queries per level, and [we compute](../../code/quantum-proofs/keeled-merges-quantum-game/seal_size.py) 0.25 MB for the seal with its front end, against 0.29 to 0.37 MB for posting the body. The bound of Theorem 1 is then essentially $1/4+2^{-6}$, a little under 0.3. With 178 queries per level and 0.27 MB, $`\kappa_{\mathrm{top}}`$ falls to $2^{-20}$, and the last row of the table of budgets gives a bound of about $2^{-19}$.

These counts use the first bound of Theorem 2 at $q'=2^{60.6}$. With 158 queries, [that bound](../../code/quantum-proofs/keeled-merges-quantum-game/seal_size.out) is $2^{-2.8}$ in the row for ten years, and is vacuous in the row with a cover for each transaction. If the honest parties' turns are classical, the second bound keeps both below $2^{-7}$, since $q_a$ counts only the queries of the attacker and of Verify, fewer than $2^{60.1}$.

## F. Sketches

These are ideas for going further, without proofs.

**Searching for the failing cover.** The rewound program decodes every cover in order to name one. If it found a failing cover near the base proofs by quantum search instead, less decoding would be charged in $\Phi$. That could admit more covers, or narrower nodes. It would need a limit on the number of higher covers, so depth would come back into the running time.

**Several classes.** Theorem 1 pays $b$ once for each class with live covers, and every change of par makes a new class. Suppose that all classes share $g$, $H$, $n$ and $j_0$, and are padded to the same $r$. Take the maxima of $\Lambda_H$, $t_H$, $k$ and each round's bad density. Put par and the class in $y_j$ and $\mu_1$, and put par in the register $C$ of Lemma 1. Then $b$ should be paid only once, though a change of $g$, $H$ or the widths would still pay it again.

**Privacy.** The keel's symbols depend on the children's bodies, and they stay public. Hiding them needs salted leaves and $t+1$ symbols of padding. The padding has to come from fresh randomness bound to $(\mathrm{par},\mathrm{hd},W)$, since using it for two covers would show $2t$ symbols. Even then, our seals are not zero knowledge, and the log shows which items belong to which base proof.

## Related work

The keel is closest to the work of [Ganesh et al.](https://eprint.iacr.org/2022/1618), who make a succinct proof extractable without rewinding by forcing evaluations of an encoded witness through the oracle. Following [Fischlin](https://doi.org/10.1007/11535218_10), they force those queries by proofs of work, where we open a Merkle tree at random positions. [Badertscher et al.](https://eprint.iacr.org/2024/1549) build on their framework, and [Rotem and Tessaro](https://eprint.iacr.org/2024/1724) give straight-line transforms for protocols with many rounds. [Chen's](https://eprint.iacr.org/2025/1905) Symphony also keeps Fiat–Shamir out of its circuits, by folding many statements at once. For protocols like our seal, [Chiesa, Fenzi and Weissenberg](https://eprint.iacr.org/2026/391) add zero knowledge, and [Chiesa, Di, Hu and Zheng](https://eprint.iacr.org/2025/2166) give a general route from round-by-round soundness to quantum security. [Chiesa, Manohar and Spooner](https://eprint.iacr.org/2019/834) showed this earlier for succinct arguments in the quantum random-oracle model, and [Don, Fehr, Majenz and Schaffner](https://eprint.iacr.org/2022/270) extract without rewinding from commit-and-open protocols with Merkle trees (their Section 5).

On depth, [Hall-Andersen and Nielsen](https://eprint.iacr.org/2022/542) and [Barbara, Chiesa and Guan](https://eprint.iacr.org/2024/728) prove barriers to recursion in the random-oracle model. [Chen et al.](https://eprint.iacr.org/2023/587) obtain recursion from an arithmetized oracle, and [Chiesa, Guan, Samocha and Yogev](https://eprint.iacr.org/2023/1646) show that in such models it loses almost nothing when extraction is straight-line. [Campanelli, Fiore and Pancholi](https://eprint.iacr.org/2025/1413) ask when security extends beyond constant depth. [Datta et al.](https://eprint.iacr.org/2025/1546), [Paneth and Pass](https://eprint.iacr.org/2026/662), and [Brakerski, Farber Brodsky, Paneth and Solomon](https://eprint.iacr.org/2026/678) reach large depths for various classes of statements, from assumptions such as LWE and obfuscation.

In these notes, [keeled merges with encrypted witnesses](../recursion/keeled-escrow-nodes.md) are the counterpart for classical attackers. [The logged bound](logged-pcd-quantum-bound.md) also reaches any depth against quantum attackers by keeping stubs public. It keeps one field element for each group of children in place of a keel, extracts one leaf, and has an instance too large to use. [One seal over many blocks](../recursion/flat-block-seal.md) and [proofs with a single challenge](../short-proofs/single-challenge-proofs.md) treat quantum attackers, but stop at depth one.

## Lean and code

The [Lean files](../../lean/quantum-proofs/keeled-merges-quantum-game) prove classical steps of the argument. With hashes, checks and decoders as arbitrary functions, `KeeledCovers.Sys.descent` is the descent in Theorem 1, for an extractor that reads one body for each cover, a body that passes Check whenever the view holds one that does, and `KeeledCovers.path_read` shows that the read follows a public path whose entries are recorded and unique. `KeeledCovers.cex_single_agg` is a small counterexample to using one agg per cover.

For the seal, `FoldDecoding.bad_folds_le` is the first case of Lemma 4. The seal of Section E falls under the second case, which `FoldDecoding.bad_folds_unique` proves with $3n$ in place of $n$. With that count the fold error rises from $2^{-174}$ to $2^{-172.4}$, well under the round errors $2^{-130.5}$ and $2^{-144.5}$ that [fix the numbers of queries](../../code/quantum-proofs/keeled-merges-quantum-game/seal_size.out); hence Section E's figures hold under either count. `FoldDecoding.unfold` and `FoldDecoding.erase` are the coding steps of Lemma 5. `KeeledCovers.pos_strata` is the count of bad positions in Lemma 3. The bound in Fact 3(iv) is proved in [the folder of the table-filling extractor](../../lean/quantum-proofs/table-filling-extraction/) (`fixed_parameters`, and `values_kept` for the measured values), for a $\Pi$ that depends on the proof and its challenges. The other quantum steps and Propositions 2 and 3 are argued on paper.

Besides the size model and the two decoders, the [code](../../code/quantum-proofs/keeled-merges-quantum-game) evaluates the commutator of Lemma 1 on small matrices, and runs the seal's decoder against cheating provers in a classical toy model.
