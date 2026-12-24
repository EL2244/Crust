# The tower theorem: peeling a recursive proof one level at a time

A hash-based proof is shown to be sound by treating its hash as a random oracle. An extractor watches the prover's queries and reads the witness off them. Recursion spoils this, because a proof that verifies other proofs has to compute their hash in a circuit, and an oracle has no circuit. How much of the argument can be kept?

We work this out for [the registry design](../systems/registry-specification.md), a hash-based shielded ledger whose circuits all come from one fixed table. Its proofs form a *tower*. At level 0, a *wallet proof* covers one *part* of a transaction, a few of its inputs and outputs. At levels 1 to 14, a *merge proof* verifies proofs of lower levels. A validator may see only the top. We would like to say that whoever can get counterfeit money past that validator could also do it while handing over a valid witness for every part, which the ledger's rules prevent. (The argument [extends to the cell design](../systems/cell-transfer-bounds.md), another of our ledgers.)

## The idea

Every hash call in a proof carries a tweak, and the tweak names the proof's level. So each level draws its challenges and builds its Merkle trees from its own *slice* of the hash. We then idealize one slice at a time. [The short tower](short-proof-tower.md) proves that a level can be removed once its hash is ideal, in a tower of a few fixed levels that each have a hash mode of their own, and here that step runs over the slices of one hash and a table of circuits.

Take a tower of two levels, with one merge proof over eight wallet proofs. The merge relation computes slice 0, since it verifies wallet proofs. But neither relation mentions slice 1, which only the merge prover and the validator use. So we can replace slice 1 with a random oracle and still have a working system. There the usual extractor applies. It turns an attacker's merge proof into eight wallet proofs, and those verify under the real hash.

Now put the attacker, a table that simulates the oracle, and the extractor in one box. The box is an ordinary program that attacks a tower of one level, with the real hash. No merge proof is left in its output, so it is the turn of slice 0 to become an oracle, and we extract again.

The two extractions are proved. The two moves from the real hash to an oracle are assumed. Each is the random-oracle heuristic, which at level $l$ we call $`\mathrm{IH}_l`$. It says that an attack on the real hash has a *counterpart*, as fast and nearly as successful, when slice $l$ is an oracle. One would rather use a single oracle throughout, but [Barbara, Chiesa and Guan](https://eprint.iacr.org/2024/728) show that the random-oracle model has no succinct arguments for computations that themselves query the oracle. And the heuristic needs care: [Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118) prove false statements in a standard Fiat–Shamir argument, with a circuit that computes its own challenge hash.

## 0. Results

Attackers are classical unless we say otherwise. We assume correct circuits, and the layout of tweaks and hashed data in Section 1, which [the design's prototype](../../code/systems/registry-specification) follows (Section 9).

**Each level costs one error term.** Lemma A is the proved step. It takes an attack with slice $l$ an oracle, and returns an attack one level lower, or else a break of the real hash, such as a collision. The game's honest parties, here the signing devices, must make no call in that slice. The reduction is *straight-line*, meaning that it runs the attacker once and never rewinds it. It fails with probability at most

```math
\kappa(Q)=Q\varepsilon+\frac{Q^2}{2^{257}},
```

where $Q$ counts the queries of the attacker and the verifier. The *round error* $\varepsilon=2^{-132}$ bounds the probability that any one challenge rescues a cheating prover. There is no factor for the number of proofs, since all the proofs of a level are read from one table of queries.

**The deferred checks are one separate problem.** We skipped a complication above. A merge circuit does not finish verifying its children. It defers their most expensive checks and *folds* them into a single claim, which it passes up the tower. Lemma F bounds cheating in the fold as one search problem that involves no extraction. Its oracle answers the fold's hashes and, in the cheaper of our two layouts, the transcripts and statement hashes that feed them. So that problem is assumed hard once for the whole tower, and each of the 15 levels needs just one heuristic step.

**Errors add.** Theorem 0 chains the steps from the top level $L$ down to the witnesses. What it carries down is one visible event at a time, and it says nothing of a failure that nobody can exhibit (Section 2). For *supply integrity*, the property that no value is created, there are two such events. The attacker opens unspent notes worth more than the shielded pool, or it opens a note that was spent twice.

To put a number on the bound, suppose that the heuristic steps lose nothing, and that every hash is as strong as a random oracle, which for BLAKE3 [includes its keyed and tweaked calls](../systems/hash-modes.md). Let validators build the trees of old nullifiers themselves, on a chain that keeps its parameters fixed and runs for at most about 3,100 years (Lemma L). We then [compute](../../code/recursion/tower-theorem/bounds.py) these figures for each of the two events.

| The validator checks | $L$ | Queries at which the bound reaches 1/2 |
| --- | --- | --- |
| a wallet proof for every part in history | 0 | $2^{126.9}$ |
| the proofs in every block | 10 | $2^{125.8}$ |
| for old blocks, only one proof per 32 | 14 | $2^{125.6}$ |

The birthday bound for a single 256-bit hash reaches 1/2 at $2^{128}$. For theft, which adds a term for forged signatures, the figure at $L=14$ is $2^{124.9}$. It relies on signing devices that show and sign a request in one indivisible step, as the design's rules ensure for a device that carries them out (Section 2).

**The hypotheses are close to the conclusion.** If the tower is secure up to level $l-1$, then $`\mathrm{IH}_l`$ is equivalent, up to the error terms, to its being secure up to level $l$ (Section 6). So the theorem is evidence for the design, rather than a reduction to weaker assumptions. What it adds is Lemma A and the accounting: an attack that treats the top slice as a black box yields an attack on the tower below, at a cost that adds up over the levels and does not multiply. The new attack need not treat the next slice as a black box, which is why each level has its own hypothesis.

For a fixed hash we read $`\mathrm{IH}_l`$ as a statement about programs that someone can write down, since among all programs there is one that simply prints a collision. Salting the hash makes the statement formal, and adds no security that we can name.

**One event in the privacy proof.** An attacker may copy an honest note's commitment into a part of its own. The design bounds this *graft* by means of an extra field in each note. Section 7 gives two alternatives: a sketch of a change that makes wallets ignore such copies, and Theorem G, which under further hypotheses bounds the event directly, with no setup.

**Quantum attackers.** Lemmas A and F both have quantum forms. Section 8 chains the levels for attackers that can record quantum queries at unit cost, with the heuristic assumed for those attackers. With ideal hashes and lossless steps as above, the bound reaches 1/2 at $2^{61.9}$ queries, against $2^{63.8}$ for a single level. That count includes the time for extraction, which we [bound](#the-cost-model) by $2^{31}$ queries for each part at each level. (A query is charged as one compression.) So $2^{25}$ parts leave $2^{61.5}$ for the attacker, and with $2^{27}$ the bound starts above 1/2. For theft, which requires just one part, the figure is $2^{61.4}$. The attacker's share also pays for the honest miners and provers, whom it runs in our games. [The quantum tower theorem](../quantum-proofs/tower-quantum-theorem.md) treats longer histories, by keeping separate budgets for quantum and classical work.

## 1. Objects

The ledger's rules and hashes are those of [the specification](../systems/registry-specification.md), and the proofs are those of [our proof system over a binary field](../zero-knowledge/hiding-binary-iop.md). Challenges lie in $\mathbb F=\mathrm{GF}(2^{192})$. A *word* has 64 bits, and $[a,b]$ is a list of words. The specification builds a function $\mathrm{PRF}$ and hashes $`H_{\mathrm{dom}}`$ from keyed BLAKE3, with one public key $`K_{\mathrm{dom}}`$ for each domain. $\mathrm{B2}$ is BLAKE2b, used outside the circuit.

### Hash calls and slices

A *hash call* $\xi=(t,k,m)$ is one BLAKE3 compression, with a 58-bit tweak $t$, a 32-byte key $k$ and a 64-byte block $m$. Its answer under the real hash, $h(\xi)$, has 32 bytes. A *chain* hashes a longer input by making each answer the key of the next call. The first four bits of a tweak name a *family*. All calls with $t\ne0$ have the same length and flags, so different families are disjoint sets of inputs to the compression.

| Family | Use | The other 54 bits, high bits first |
| --- | --- | --- |
| 4 | The chains for statements and effects | domain (4), zero (33), last-block flag (1), block number (16) |
| 5 | Proofs | $\mathsf{gen}$ (4), level (4), geometry (4), kind (2), code level (3), step (7), index (30) |
| 6 | Folds | $\mathsf{gen}$ (4), $\mathsf{id}$ (8), zero (30), call number (12) |

The *slice* $P_l$ is the set of all calls in family 5 whose level is $l$. (The specification calls these tweaks *proof tags*.) A prover that expands its randomness from a seed does so in family 9, outside every slice.

The *kind* of a call is tr, leaf, node or root. Calls of kind tr form the Fiat–Shamir transcript, a chain in which the index numbers the calls from 0. Their step is a *squeeze counter*, which is raised when a challenge needs more than one answer. The other three kinds build Merkle trees, as in Section 3.2 of the proof system. A leaf's step numbers the calls of its chain, a node's step is $4s+j$ for call $j$ at stage $s$ of the tree, and roots are told apart by their index.

These widths limit a proof to 8 successive codewords (its *code levels*), each of length at most $2^{30}$, with trees of depth $d$ where $`4d+3<128`$. A leaf's chain has at most 128 calls, and a challenge at most 128 squeezes. There are at most 16 geometries, and at most 16 registries over the ledger's life, numbered by $\mathsf{gen}$.

### The registry

A *registry* is a table of circuits, with $\mathsf{id}$ running from 1 to 255. It gives each circuit a *geometry* $g(\mathsf{id})$ and the levels at which it is allowed. The geometry fixes the proof parameters, and whether this is a wallet circuit, allowed at level 0 only, or a merge circuit, allowed only at levels from 1 to 14. For a merge circuit the table also gives its children's geometry and their number $`k\in\{1,2,8,16\}`$.

The matrices of all the circuits are listed in one function $`M:\{0,1\}^\nu\to\mathbb F`$. It is indexed by row, block, word, slot and $\mathsf{id}$, which take $\nu=17+15+8+5+8=53$ bits. The value $\mathsf{id}=0$ is reserved for the matrices of one compression, which all circuits share. The digest of the registry is

```math
\mathsf{reg}=\mathrm{B2}(\text{"reg"};\ \mathsf{gen},\ \text{table},\ \text{proof parameters},\ M\text{ written out in full}).
```

### Claims and stamps

The expensive step in verifying a proof is to evaluate two weighted sums of the entries of $M$. A circuit takes their values as *hints* $v_1,v_2$, and leaves behind two claims that the hints were right.

A *claim* is a pair $(w,y)$, and it is *true* if $\langle M,w\rangle=y$. The weight $`w:\{0,1\}^\nu\to\mathbb F`$ is a tensor product, so its multilinear extension $\widetilde w$ is cheap to evaluate. An *accumulator* $\mathsf{acc}=(r,y)\in\mathbb F^\nu\times\mathbb F$ is the claim with weight $\mathrm{eq}(r,\cdot)$, which says that $\widetilde M(r)=y$.

We write $\mathsf V^\circ(\mathsf{gen},\mathsf{reg},\mathsf{id},l,X,\pi,v_1,v_2)$ for the verifier as a circuit runs it, on a proof $\pi$ of a four-word statement $X$. This is the proof system's $\mathsf V'$, with the unused inputs of Merkle nodes left unchecked, and with $(\mathsf{gen},l,g(\mathsf{id}))$ in its tweaks. Its first transcript call has key $\mathsf{reg}$ and block $[1,X,\mathsf{id},l,0]$, and those eight words are the circuit's *public words*. Its hash calls do not depend on the hints.

A run of $\mathsf V^\circ$ defines the last digest $\mathsf{st}$ of the transcript, and the two claims $`\mathsf{cl}_1,\mathsf{cl}_2`$. Their weights are fixed by $\mathsf{id}$ and by the proof system's challenges $\rho,z,x_b,\alpha,r'$, listed in the order drawn, and its final evaluation point. Each of those field elements is the first 24 bytes of a transcript digest with squeeze counter 0.

A *stamp* is a proof with the data that describe it:

```math
\mathsf{sg}=(\mathsf{gen},\mathsf{id},l,\mathsf{root},\mathsf{acc},\pi).
```

Here $\mathsf{root}$ commits to the parts that the stamp covers. At level 0 there is no accumulator, and the statement is $X=\mathsf{root}$. At higher levels it is

```math
X=H_{\mathrm{agg}}([\mathsf{id},l]\,\Vert\,\mathsf{reg}\,\Vert\,\mathsf{root}\,\Vert\,\mathsf{acc}).
```

A stamp is *accepted*, written $\mathrm{Acc}(\mathsf{sg})$, if $(\mathsf{id},l)$ is in the table, $\mathsf V^\circ$ accepts with the true values of $v_1$ and $v_2$, and $\mathsf{acc}$ is true. A validator's check, rule C3 of the specification, implies this.

### The fold

A merge circuit is left with up to three claims per child: $`\mathsf{cl}_1`$, $`\mathsf{cl}_2`$ and, if the child is itself a merge proof, its accumulator. It takes a random combination of them all, and runs a sumcheck that reduces the combination to one new accumulator. So no circuit ever evaluates $M$. This way of deferring work follows Halo, by [Bowe, Grigg and Hopwood](https://eprint.iacr.org/2019/1021).

The fold's challenges come from one chain in family 6, with first key $\mathsf{reg}$. That chain must bind every claim before it gives out a challenge. *Layout S* does so cheaply, by absorbing each child's last transcript digest, which stands for all that child's challenges. For children $i=0,\ldots,k-1$ it runs as follows.

1. Call $i$ absorbs $`\mathsf{st}_i`$ (four words), the word $`\mathsf{id}_i+2^8l_i`$, and the hint $`v_{1,i}`$ (three words).
2. The next $\lceil3k/8\rceil$ calls absorb all the hints $`v_{2,i}`$, padded with zeros. The challenge $\nu_0$ is the first 24 bytes of the last digest.
3. Number the claims $(w_j,y_j)$ for $`j<N`$, where $N\le3k$, and put $`c=\sum_j\nu_0^j\,y_j`$.
4. Run $\nu$ rounds of sumcheck, with one call each. Round $b$ absorbs two field elements $(h_0,h_2)$ and two zero words, takes $r_b$ from the digest, and replaces $c$ with $h_0+r_b(c+h_2)+r_b^2h_2$.
5. Compute $`\mathrm{Wt}=\sum_j\nu_0^j\,\widetilde w_j(r)`$. The prover gives a value $`y^*`$, which is not absorbed. Check that $`y^*\,\mathrm{Wt}=c`$, and output the accumulator $`(r,y^*)`$.

If a proof has more hints (Section 3.5 of the proof system), they are absorbed in step 2, and $N$ and the fold's round error grow.

*Layout C* binds the claims directly. In place of steps 1 and 2 it absorbs, for each child, the word $`\mathsf{id}_i+2^8l_i`$, every challenge that defines $`\mathsf{cl}_1`$ and $`\mathsf{cl}_2`$, both hints and $`\mathsf{acc}_i`$. Where layout S takes 1.375 calls per child, before padding, we [compute](../../code/recursion/tower-theorem/costs.py) 22 or 23 for a wallet proof and 42 to 45 for a merge proof. That adds about 1.5% to the calls that verify a child, or nearly 3% if the child is a small merge proof. Layout C obeys the proof system's Rule T on how digests feed one another. Layout S needs the weaker Rule T′ of Section 3.

An *opened fold* $\phi$ is everything needed to rerun a fold. It lists $\mathsf{gen}$ and $\mathsf{id}$, the round messages and $`y^*`$, and for each child $`\mathsf{id}_i`$, $l_i$, $`\mathsf{root}_i`$, $`\mathsf{acc}_i`$, the blocks of its transcript and its hints. The fold verifier $\mathsf{FV}(\phi)$ checks each $`(\mathsf{id}_i,l_i)`$ against the table. It recomputes the children's statements, transcripts and claims, with no Merkle openings, and then the fold. It returns the accumulator or rejects.

### What the circuits prove

**The merge relation** $`R_{\mathrm{node}}(\mathsf{gen},\mathsf{id};X,l)`$. A witness consists of values $\mathsf{reg}'$, $\mathsf{root}$ and $\mathsf{acc}$, the children's stamps $`\mathsf{sg}_i`$ with their hints, and the fold's round messages and $`y^*`$. The registry's digest is in the witness because a circuit cannot contain a hash of itself. The relation requires that:

1. $`X=H_{\mathrm{agg}}([\mathsf{id},l]\,\Vert\,\mathsf{reg}'\,\Vert\,\mathsf{root}\,\Vert\,\mathsf{acc})`$;
2. each $`\mathsf{id}_i`$ has the geometry expected of a child and is allowed at level $l_i$, and $`l_i<l`$;
3. $`\mathsf V^\circ(\mathsf{gen},\mathsf{reg}',\mathsf{id}_i,l_i,X_i,\pi_i,v_{1,i},v_{2,i})`$ accepts, with $X_i$ computed from $\mathsf{reg}'$;
4. the fold, under first key $\mathsf{reg}'$, returns $\mathsf{acc}$;
5. $\mathsf{root}$ is the root of the complete binary tree over the $`\mathsf{root}_i`$, hashed with $`H_{\mathrm{sn}}`$. For $k=1$ it is $`\mathsf{root}_0`$.

**The wallet relation** $`R_{\mathrm{leaf}}(\mathsf{id};X)`$. A witness is $(x',w,s)$. The string $x'$ is a part's statement, and starts with the circuit's constants $(\mathsf{class},\sigma,\omega)$, its class and its numbers of inputs and outputs. The pair $(x',w)$ must be in the *inner relation* $R$, which says that the part is a valid payment (the specification's rules S, O, L, A and B). Finally,

```math
X=H_{\mathrm{stmt}}(x')\qquad\text{or}\qquad H_{\mathrm{td}}(s)=0.
```

The second alternative is a *simulation trapdoor*, after [Feige, Lapidot and Shamir](https://doi.org/10.1137/s0097539792230010), and is there for the privacy proof. Nobody generates a secret, since the target is a public constant, but whoever found a preimage could forge proofs. Assumption TD is that nobody finds one. Assumption TD′, which privacy needs, is that one exists.

**Assumption FC (correct circuits).**

1. For each $\mathsf{id}$, a linear-time decoder maps every trace $W$ that is valid for the public words $[1,X,\mathsf{id},l,0]$ (Section 3.3 of the proof system) to a witness of $`R_{\mathrm{node}}`$ or $`R_{\mathrm{leaf}}`$ *for the real hash* $h$. The results of divisions, which the circuit takes as hints, are unique, since $\mathsf V^\circ$ checks that its divisor $s_6(z)$ is nonzero.
2. Whenever $\mathsf V^\circ$ accepts with true $v_1$ and $v_2$, so does the proof system's interactive verifier.
3. The table and $\mathsf{gen}$ are constants of the circuits.
4. The parameters of every geometry meet the proof system's side conditions, with round errors at most $\varepsilon=2^{-132}$. Theorem 1 there gives these errors, using the bound on Reed–Solomon codes in Theorem 5.12 of [Dao, Kominers and Thaler](https://eprint.iacr.org/2026/2056). For the prototype's [fifteen sets of parameters](../../code/systems/registry-specification/certificates.out), [Lean checks certificates](../../lean/systems/registry-specification) for that bound and evaluates the theorem's formulas.
5. The constants $(\mathsf{class},\sigma,\omega)$ fix the length of a part's statement, and with $\mathsf{gen}$ they fix its circuit.

### Paths and breaks

A stamp covers a part with statement $x$ if the digest $`d=H_{\mathrm{stmt}}(x)`$ lies under its root. A *path* $p=((b_1,u_1),\ldots,(b_m,u_m))$ lists directions and siblings from the top, and $\mathrm{up}(p,d)$ is the root that it gives. For the empty path this is $d$. Otherwise it is $`H_{\mathrm{sn}}`$ of $u_1$ and $\mathrm{up}(p',d)$, in the order given by $b_1$, where $p'$ is the rest of the path. A path comes with these intermediate values, so that its top steps can be read without hashing the others.

Extraction can turn up one of three *breaks* in place of what we wanted. Each is checked with the real hash.

- **CR1.** Two different evaluations of an $`H_{\mathrm{dom}}`$, of $\mathrm{PRF}$ or of a chain in family 4 that have the same output, each with its derivation down to a key $`K_{\mathrm{dom}}`$. By Lemma K of the specification, this gives a collision of the compression in which neither key is free data. Lemma A uses only $`H_{\mathrm{sn}}`$, $`H_{\mathrm{stmt}}`$ and $`H_{\mathrm{agg}}`$.
- **TD.** An $s$ with $`H_{\mathrm{td}}(s)=0`$.
- **FOLD.** An opened fold $\phi$ with a false input claim, for which $\mathsf{FV}(\phi)$ returns a true accumulator.

## 2. Games

Each heuristic step replaces the attacker with a different program, which may build a different chain of blocks. So the witnesses that we reach at the bottom need not belong to the chain that we started from. All that comes down the tower is the fact that someone can cause a certain bad *event*, and that event must make sense without witnesses. We cannot ask whether the hidden notes are worth more than the shielded pool holds. We can ask the attacker to open some unspent notes and show that they are.

### The game at each level

An attacker $\mathcal A$ talks to a *core* $\mathcal C$, a machine with classical messages that stands for the honest parties whose secrets matter. The attacker runs everyone else. At the end $\mathcal A$ outputs either a break $\mathsf{brk}$ or a triple $(\mathsf{sk},\mathsf{ev},\mathsf{aux})$.

The *skeleton* $\mathsf{sk}$ is a chain of blocks with its proofs taken out. It has no stamps, none of the maps that tie parts to stamps, and none of the *covering stamps* that stand for a range of 32 blocks. The predicate $\mathrm{NV}(\mathsf{sk})$ checks what is left of consensus: proof of work, the specification's rules C0 to C2 and C4 to C6, and its rules XL1 to XL5 for the transparent pool. It builds the trees of old nullifiers itself. A header commits to the removed data in two fields, for the evidence and durable sections, and $\mathrm{NV}$ reads both as opaque strings. That lets a reduction swap a stamp for its child without mining the chain again.

The core fixes an event $\mathcal W$, which is a predicate of the core's state, $\mathsf{sk}$ and the auxiliary output $\mathsf{aux}$. It also fixes a set $\mathsf{Req}$ of at most $n$ *required parts* of $\mathsf{sk}$. For each of these the game recomputes the statement $x$, its digest $d$, and the $\mathsf{gen}$ in force at its height.

The *evidence* $\mathsf{ev}$ is the only output whose test changes from level to level, and $\mathcal W$ does not read it.

- For $l\ge0$, the condition $`\mathrm{Ev}_l`$ asks for one *item* $(\mathsf{sg},p)$ per required part. This is an accepted stamp of level at most $l$, with the part's $\mathsf{gen}$, and a path such that $\mathsf{root}=\mathrm{up}(p,d)$.
- The condition $`\mathrm{Ev}_{-1}`$ asks for one witness $w$ per required part, with $(x,w)\in R$. A preimage for the trapdoor does not count.

| Game | The attacker wins with |
| --- | --- |
| $G_l$ | a triple that satisfies $\mathrm{NV}$, $\mathcal W$ and $`\mathrm{Ev}_l`$ |
| $G_l^+$ | such a triple, or a valid break |
| $G_l^+[O]$ | the same, with a random oracle $O$ on the slice $P_l$ |

In $G_l^+[O]$ the attacker may query $O$. The oracle answers the calls in $P_l$ that $\mathrm{Acc}$ makes on stamps of level $l$, and any that the core makes. The matrices, $\mathsf{reg}$, all relations, lower stamps and breaks keep the real hash. Putting $O=h$ on $P_l$ gives back $G_l^+$.

An item of a lower level is also an item of a higher one, so for $l\ge1$ any attacker's advantage in $`G_{l-1}`$ is at most its advantage in $G_l$. We call $`G_{-1}`$ the *bottom game*.

The games, $`\mathrm{IH}_l`$ and Theorem 0 all concern one event at a time. For a union of events, an attack on the easiest would serve as the counterpart of attacks on all the others.

### From a real chain to the top game

A validator has *type* $L=10$ if it checks the stamps of every block, and type 14 if it skips those that a covering stamp stands for. It has type 0 if it has seen an accepted wallet proof, under the right $\mathsf{gen}$, for every required part.

**Lemma R (real runs).** Suppose that the parties for whom the core stands behave as it does, and that an attacker can test $\mathcal W$. If it makes $\mathcal W$ hold at some time, on a chain that a validator of type $L$ accepts, then it wins $G_L$ with the same probability. For $L=14$ this needs rule 4 of Section 10.

*Proof.* Stop at that time, and output the skeleton and $\mathsf{aux}$. For each required part, read its path off one map that lists it. Under a covering stamp, prepend the path from that stamp's root to the root of the map. For $L=0$ the item is instead the wallet proof that the validator saw, with the empty path. The game drops the validator's other checks: its caps on evidence, the roles of the levels, and the binding of evidence to headers. ∎

### The cost model

We count time in compressions, on a RAM with wide addresses and free memory. To compare other work with a compression we count bit operations. A compression takes 59,168 of them, a product in $\mathrm{GF}(2^{64})$ 8,463, a product in $\mathbb F$ 51,173, and an access to memory as many as its address and data have bits. The counts below come from [a script](../../code/recursion/tower-theorem/README.md), for [the 24 circuits](../../code/recursion/tower-theorem/registry.out) of the design's prototype.

Simulating one query to $O$ means looking its input up, sampling an answer and filing it twice, under its input and under its tweak and digest. That costs $`\gamma<1/15`$. We charge the attacker $1/\beta$ for a query, where $1\le\beta\le1/\gamma$. So simulating a query never costs more than making it, and this is why running times add from level to level.

One run of $\mathsf V^\circ$ makes $`k_V<2^{12}`$ hash calls, [at most 2,899](../../code/recursion/tower-theorem/costs.out) in the prototype. Extracting one item takes time $t_X$, which covers four jobs.

1. *Reading.* Run $\mathsf V^\circ$, and look up every node and leaf of the proof's Merkle trees in the table of queries. This takes up to $2^{24}$ lookups.
2. *Interpolating.* The proof system's extractor starts from the last vector sent and works back through the code levels. At a level with $n_c$ symbols and rows of degree at most $d_c$, it folds the symbols, encodes the vector that it holds, and finds more than $\sqrt{n_cd_c}$ positions where the two agree. Some aligned block of the domain, of about that size, holds $d_c+1$ of them. On that block it [recovers each row](../../code/recursion/tower-theorem/decode.py) by two FFTs of the block's size and one smaller one, with the help of a polynomial that vanishes at the other positions.
3. *Decoding* the trace into a witness, in one pass, and hashing the child's transcript and the statements and paths of Lemma A. Jobs 2 and 3 take up to $2^{30.1}$ products of words.
4. *Evaluating the three claims* of one child, with two products in $\mathbb F$ for each nonzero entry of $M$ that a claim reads. The first hint reads the matrices of one compression, the second those of the child's circuit, and the accumulator all of them, about $2^{24}$ entries.

For any one shape, the four jobs add up to at most $2^{27.4}$ compressions, since a wallet proof has no child and the merges decode less. A registry of 255 circuits, each the size of the largest of these, would push the total to $2^{30.1}$. We set $t_X=2^{31}$.

This is all that the argument about recursion in Sections 3 to 6 needs. The rest of this section lists the ledger's events and bounds them in the bottom game.

### The ledger in brief

For the rest of this section the letters are the specification's. In particular $t$ is the height of a part's block, $h$ is the height of its *anchor*, the ledger state that it refers to, and $e(t)$ and $e(h)$ are their epochs.

**Notes.** A commitment $\mathsf{cm}$ binds a note's asset $a$, value $v$, randomness $\mathsf{rcm}$ and address $`\mathsf{pk}=H_{\mathrm{pk}}(\mathsf{nk}\,\Vert\,\mathsf{pol})`$. In some epoch $s_0$ the ledger appends a *leaf* $\lambda$, which hashes $\mathsf{cm}$ with its position. The *policy* $\mathsf{pol}$ identifies an account. It is the root of a tree with eight leaves, each either a filler or a *policy leaf*, which holds two signing keys and is *live* from epoch $\mathsf{from}$ to just before $\mathsf{until}$. A *direct* key signs payments, and a *chain* key certifies a delegate who does.

**Nullifiers.** Each input *slot* of a part publishes an *entry* $\mathrm{Pub}(\mathsf{key},e(h))$, which shows one or two *identifiers*, outputs of $`\mathrm{PRF}_{\mathsf{key}}`$. A slot that spends a note uses the *note key* $`\mathsf{mk}=H_{\mathrm{mk}}(\mathsf{nk}\,\Vert\,\mathsf{rcm}\,\Vert\,\lambda)`$. Any other slot uses a *dummy key*, an output of $`\mathrm{PRF}_{\mathsf{th}}`$ for a secret $\mathsf{th}$ of the part. A schedule groups the epochs into *eras*, and each era into nested intervals, its *nodes*. The old entries from an interval $J$ within a node $v$ are sorted, by their *tile keys* $\mathrm{Key}(\mathsf{key},v)$, into a Merkle tree called the *tile* $(v,J)$. A spender proves that its note is absent from such tiles.

**Approval.** A part's *effect commitment* $E$ hashes the words $[\mathsf{class},\sigma,\omega,k,\mathsf{lo},\mathsf{hi},\mathsf{kinds}]$, a secret $\theta$, the policy, and the *pins*, which are the leaves that the part spends. The *fee ladder* hashes it $k\le8$ more times, from $w_k=E$ down through $`w_j=H_{\mathrm{lad}}([j]\,\Vert\,w_{j+1})`$. The foot $w_0$ is in the part's statement, and $`\mathsf{th}=H_{\mathrm{th}}(\theta\,\Vert\,w_0)`$. Revealing $w_j$ pays a fee $\mathsf f(j)$, up to the *cap* $\mathsf f(k)$. A device signs $`\mathsf{msg}=H_{\mathrm{msg}}(\mathsf{sighash}\,\Vert\,[\mathsf{lo},\mathsf{hi}])`$, where $[\mathsf{lo},\mathsf{hi}]$ is a range of parts, and the transaction's $\mathsf{sighash}$ binds a digest $`\mathsf{eff}_i`$ of each part's public effects, including $w_0$.

### The core that runs the devices

The core $`\mathcal C_{\mathrm{int}}`$ runs the signing devices of the specification's Section 8, and nothing else. They read no chain, keep no state and make no call in family 5 or 6. Wallets, provers, mergers and miners are all inside the attacker.

The core runs each device call *atomically*: one request, its screens and the user's consent, then one answer. It takes the request item by item, and answers as the atomic call does on the items so far. A real device reads a request piece by piece, from a host that may lie. Property AT of the specification says that each of its sessions is still such a call, possibly cut short. Lemma (atomic calls) in Section 8 there proves this for a device that follows rules D0 to D6. What remains assumed is that timing gives no secret away, that the user means each counted press for the page then shown, and that the firmware and hardware of the device carry out these rules. By D0 it reads each datum once and counts a press only for the page under which it began. Without those two clauses a malicious host can have one thing shown and another signed, and the bound on theft is false.

The events use these terms.

- An *approval* is one range of one call to which the user consents, or one such call on a transaction without parts. For every range of such a call, or for the call itself if it has no range, the core logs the $\mathsf{sighash}$, the range, the openings of its parts, the screen and the signing keys. Pins are valued under rule S1. An approval is *executed* if its $\mathsf{sighash}$ is in $\mathsf{sk}$.
- A note is *opened* if $\mathsf{aux}$ holds $(\mathsf{nk},\mathsf{pol},\mathsf{rcm},a,v)$ that give an appended leaf, with zero in the note's extra field $\mathsf{sp}$. Opened notes are distinct and meet the checks of rule S1, so a minted one has $a=v=0$. They count at their *effective value* (Section 3 of the specification), which allows for a fee taken or an amount minted.
- A policy is *honest* in an epoch if its account was enrolled, every live policy leaf holds an uncorrupted key, and no live delegate is corrupt. For a part, the epoch is $e(t)$, and sums run over the transactions at which the policy is honest. The core has no clock, so a key corrupted before the game stops counts as corrupt in all epochs.
- Part $i$ is *approved for* $\mathsf{pol}$ if some leaf of $\mathsf{pol}$ meets three conditions. It has $\mathsf{from}\le e(h)$ and $`e_{\mathrm{exp}}<\mathsf{until}`$, where $`e_{\mathrm{exp}}`$ is the part's expiry epoch. It holds an honest key. And each of its honest keys signed an approval of this $\mathsf{sighash}$, with $\mathsf{lo}\le i\le\mathsf{hi}$, that opened part $i$ under $\mathsf{pol}$. For a chain key, the signer is a delegate that it certified for $\mathsf{pol}$ until some $`\mathsf{until}'>e_{\mathrm{exp}}`$.

### The events

Each clause below is an event of its own. All parts are required unless we say otherwise. V1 and V2 are failures of supply integrity, and V3(a) is theft.

**V1 (too much value).** The opened notes whose identifiers occur in no entry are worth more than the shielded pool in the native asset, or have any value in another asset.

**V2 (double spend).** An opened note has identifiers in two entries.

**V3 (unapproved loss).**

- (a) A part that is not approved for an honest $\mathsf{pol}$ shows an identifier of an opened note under $\mathsf{pol}$, or a $w_0$ logged for $\mathsf{pol}$, or an identifier of a dummy key logged for $\mathsf{pol}$. Only that part is required.
- (b) A part reveals a rung $j$ of its fee ladder above the $k$ logged for it. No part is required.
- (c) The id of a transaction that has parts occurs twice.
- (d) For some honest account and asset, the account's *loss* exceeds the sum of the positive losses that its screens showed, counted once for each $(\mathsf{sighash},\mathsf{lo},\mathsf{hi})$. The loss is the value of its opened notes that have an identifier in an entry, less the effective value of its own outputs in executed approvals. The parts that show those identifiers are required.

**V4 (burn).** An opened note has a policy that has been honest since $s_0$, and no executed approval pins it. Yet $\mathrm{Key}(\mathsf{mk},v)$ is among the keys of a tile $(v,J)$ listed under rule C6, so the owner cannot prove absence from that tile. A tile's keys include the end values 0 and $2^{256}-1$.

**V5 (wrong effect).** A part that an executed approval opened has an entry other than $\mathrm{Pub}(\mathsf{key},e(h))$, for the note key or dummy key that the logged opening gives that slot. In this case only that part is required. Or such a part has a pin that is absent under its anchor.

**V6 (use of an honest policy).** The output $\mathsf{aux}$ holds a preimage of $E$, with $k\le8$ and an honest $\mathsf{pol}$, whose ladder ends in the $w_0$ of a part that is not approved for $\mathsf{pol}$. Only that part is required.

**V7 (wrong destination).** More value leaves a set of honest accounts than their screens showed going elsewhere. Here $\mathsf{aux}$ names the set $\mathsf{AA}$, and the transparent keys of one uncorrupted seed or of none. It chooses one logged screen for each executed $(\mathsf{sighash},\mathsf{lo})$, which must be that seed's own where it signs transparent items. The event is that, in some asset,

```math
\text{loss of }\mathsf{AA}+\text{transparent loss}\ >\ \sum_{\text{chosen screens}}\max(0,\ \mathrm{ext}+\mathrm{gain}).
```

Both sides run over the transactions at which every account in $\mathsf{AA}$ is honest. Each transparent input or output carries a *payer index*, and in a transaction of $m$ parts the *payers* of a range are the indices $\mathsf{lo}$ and $m+\mathsf{lo}$. A call on a transaction without parts has no range and one payer (rule D1), whose index takes the place of $\mathsf{lo}$.

- The loss of $\mathsf{AA}$ is as in V3(d). The transparent loss is the seed's own transparent inputs less all its own transparent outputs, and may be negative. An item is the seed's *own* if rule D2 counts its script as such.
- $\mathrm{ext}$ sums what rule D4 shows as leaving the range. That is the payees, the caps, the transparent outputs of the range's payers that are not the seed's own (all of them, if no seed is named), and the line "unknown or fee". It also counts the outflow on each *link*, a hidden carry of value between adjacent parts, that joins the range to a neighbor that the screen does not name. An outflow is shown as at least 0 and at least the net carry.
- $\mathrm{gain}$ is minus the sum of the losses shown for accounts outside $\mathsf{AA}$, or any larger figure, such as the gain of rule D4.

In this event, the required parts are those of V3(d) and every part in the range of a chosen screen. Among the latter, part $\mathsf{lo}$ cannot be dropped, because no $`\mathsf{eff}_i`$ in a range binds the device's opening of the link into that range.

Event V6 shows what it means to give up witnesses. Theorem 2(a) of the specification speaks of any part that has an honest policy in its $E$. At level 0 and above, an unopened $E$ has no policy to speak of, so V6 makes the attacker open it. That is enough for the specification's privacy theorem, whose argument reduces most of its bad events to V2, V3, V5 and V6 (Section 13 there).

### The bottom game

Given witnesses, each event leads to a collision, a forgery or the like. We use these assumptions from Section 13 of the specification, besides CR1.

| Assumption | Meaning |
| --- | --- |
| CR2 | The compression is collision resistant, in either mode, across tweaks and with freely chosen keys |
| CR3 | The hashes used outside the circuit are collision resistant |
| SIG | The devices' signature is unforgeable, for as many messages as the core has signed and beside all else that it sends (SIG and PRF there) |
| X1 | Each transparent output is spent at most once |
| X2 | An accepted input that is an uncorrupted seed's own was signed by a device with that seed, in an approval of its transaction's $\mathsf{sighash}$ |

Lemma (transparent inputs) there derives X1 and X2 from rules XL1 to XL5. For X2 it needs an unforgeable signature for the transparent pool (Assumption XS there), CR3 and the PRF that derives a seed's transparent keys. X1 can fail only through a collision or event V3(c), which requires all parts. In a game that requires fewer parts, nothing stops the attacker from repeating such an id. So an event that uses X1 counts, at every level, only on a skeleton that repeats none, and on a real chain we add the bound for V3(c).

Double spends are excluded by the tiles and by the *window* of recent entries, against which validators check each spend. Rule C6 decides which tiles are *listed*, and so may be used in a proof of absence. After block $t$ it keeps a list $C$ of tiles and a *frontier* $F(t)$, and a proof with anchor $h$ must show absence at least up to the epoch $f_0(h)=F(h-D_s)$. The number of epochs that are due for listing is

```math
U(t)=\lfloor\max(0,\ t-G_a-\mathsf{fin}-\mathsf{lag})/E_b\rfloor,
```

where an epoch has $E_b=4{,}096$ blocks, an anchor lasts for $G_a=512$, and $D_s$, $\mathsf{fin}$ and $\mathsf{lag}$ are fixed delays. [The ledger bounds](../quantum-proofs/quantum-layer-ledger-bounds.md) need two *listing facts* about this rule.

- **(T1)** A tile $(v,J)$ listed at height $t_0$ is made from all the entries filed in $J$, and the caps on blocks keep all trees within capacity. Every $y\in J$ has $(y+1)E_b+G_a\le t_0$ and lies in the era of $v$. If $v$ is an inner node, its word is in its label slot of the schedule $\mathrm{sched}(y)$.
- **(T2)** The frontier $f_0$ is nondecreasing, and $f_0(h)\le U(h-D_s)$.

**Lemma L (listing).** Let the constants and the rows of the era table stay the same along the chain, and let validators build every tile, as they do at genesis. Then rule C6 meets (T1) and (T2) on every chain of at most $\lfloor3^{14}/15\rfloor=318{,}864$ epochs, or about 3,100 years.

*Proof.* A node $v$ spans the epochs $I_v=[a_v,b_v)$. We claim that after every step of the rule, the tiles $(v,J)$ of $C$ have $J=[s,b_v)$ with $a_v\le s$ and $b_v\le U(t)$, and that their intervals partition $[0,F)$. This holds for the empty list, and it survives a new block because $U$ never falls.

Step (i) inserts $(w,I_w)$, where $b_w\le U(t)$, the start $a_w$ is a boundary of the partition, $b_w$ is a boundary or exceeds $F$, and $I_w$ lies inside no tile of $C$. So the tiles inside $I_w$ partition $[a_w,\min(b_w,F))$. The step deletes exactly those, which keeps the claim and sets $F$ to $\max(F,b_w)$. Step (ii) appends $(v,[F,b_v))$ with $`a_v\le F<b_v\le U(t)`$, which keeps the claim and raises $F$. A step that leaves $F$ unchanged replaces at least two tiles by one. So the rule stops, $F(t)$ is nondecreasing and $F(t)\le U(t)$, which is (T2).

For (T1), a tile that is listed by height $t_0$ was built at some height $t_1\le t_0$. Either it entered $C$ then, or it is the tile of a unit node $[y,y+1)$ and $U$ reached $y+1$ then. In both cases $J\subseteq I_v$, which lies in the era of $v$, and each $y\in J$ has $y+1\le U(t_1)$. So $(y+1)E_b+G_a\le t_1$. By rule C2, a block $t'$ that files an entry at $y$ has an anchor $h$ with $`t'-G_a\le h<(y+1)E_b`$. So $`t'<t_1`$, and no entry comes too late. The validators still have these entries. For step (i) they keep an era of them. The window reaches back to $f_0(t_1-G_a)\le F(t_1-1)\le U(t_1-1)$, which is far enough for step (ii) and for a unit node.

The schedule gives a slot the word of the inner node in that slot that contains $y$, so it is enough that no two such nodes share a slot. An era's nodes come from the segments of Section 2.2 of [routed nullifiers](../sets/routed-nullifiers.md). A segment with $w$ slots is one epoch with no node, or else has a top node in slot $w$, a left segment with $w-1$ slots that spans the same epochs as that node, and after them a right segment with $w$ slots. By induction, the nodes of a segment that contain $y$ have distinct slots from 1 to $w$, and none contains the segment's last epoch. It remains to place a unit node that is added at $y$. At the end of an era no node of the segment contains $y$, so slot $w$ is free. Otherwise the node that ends at $y+1$ is the top node of a segment with $w'$ slots, where $w'\ge2$ because the node is longer than one epoch. No node of its left segment contains $y$, and a top node further out that contains $y$ has a slot above $w'$. So slot $w'-1$ is free.

Last, the capacities. An era has at most 126 epochs, so fewer than $126E_b+G_a$ blocks file entries in a tile. Each files at most $2^{14}$ at the smaller scale and $2^{23}$ at the larger (rule C1c), and the [products](../../code/recursion/tower-theorem/bounds.py) are below $2\cdot3^{21}$ and $2\cdot3^{26}$. The three tiers of the tree of leaves hold the leaves that C1c allows in a block, $3^8>E_b$ blocks and $3^{13}$ epochs. The list of covers has room for $3^{14}$. Step (i) inserts a node at most once, since its interval then stays inside a tile, and one node of the schedule ends at each epoch. Step (ii) raises $F$. So there are at most $2U$ new tiles, each in at most seven new covers, and each growth of $U$ adds one cover more. ∎

Lean proves the claim about $C$ and $F$ for [a model of the rule](../../lean/quantum-proofs/quantum-layer-ledger-bounds) (`TileListing.invariants`, `TileListing.monotone`, `TileListing.terminates`). Given the listing facts and the witnesses of all parts, Lemma 13(c) and (e) of the ledger bounds supply two properties, barring collisions. *Presence* says that a slot which opens a note, as every spend does, opens a leaf appended by the height of its anchor. *Single spend* says that no leaf is spent twice. A counterpart may build a chain of its own, so at every level the events count only on a skeleton whose chain is as in Lemma L.

**Lemma W (the events, given witnesses).** Take a chain as in Lemma L, and the core $`\mathcal C_{\mathrm{int}}`$. For each event in the table, the advantage in $`G_{-1}`$ is bounded by the advantages against CR1, CR2, CR3 and the further assumption shown. The reductions are straight-line and run the core themselves.

| Event | Further assumption |
| --- | --- |
| V1, V2, V3(b), V3(c), V5 | None |
| V3(a), V3(d), V6, and V7 without transparent keys | SIG |
| V7 with transparent keys | SIG, X2, and X1, which adds the bound for V3(c) |

*Proof.* We repeatedly conclude from equal outputs that inputs are "equal", meaning equal or a break of CR1 to CR3. For the hashes of the circuit, both sides come with their derivations, one from a witness and one from $\mathsf{aux}$ or the log, so Lemma K of the specification applies.

*V6.* The part's $w_0$ is in its statement, so by rule L the witness holds a ladder of some height $k'$ that ends there too. Walk up both ladders from the foot. Their inputs are equal up to height $\min(k,k')$. If $k\ne k'$, an output of $`H_{\mathrm{lad}}`$ would equal an output of the chain for $E$. So $k=k'$, the two values of $E$ are equal, and so are their preimages, whose first block fixes their length. Call this the *ladder argument*. It shows that the witness has this $\mathsf{pol}$, $\mathsf{lo}$ and $\mathsf{hi}$, and by rule L the part's index satisfies $\mathsf{lo}\le i\le\mathsf{hi}$.

$`(*)`$ By rule A, the witness opens a path of depth 3 from $\mathsf{pol}$ to a policy leaf. Enrollment computed $\mathsf{pol}$ from eight preimages, so this is one of them, and it is no filler, since fillers have another domain. Rules A, C2 and C1b give

```math
\mathsf{from}\le e(h)\le e(t)\le e_{\mathrm{exp}}<\mathsf{until}.
```

So the leaf is live at $e(t)$, and holds an honest key. If that key is direct, the witness holds its signature on $\mathsf{msg}$. By SIG a device signed $\mathsf{msg}$, which it does only in an approval. If it is a chain key, the witness holds its signature on a certificate for a delegate, this $\mathsf{pol}$ and some $\mathsf{until}'$. A device signs that only for a delegate of this policy to which the user has consented (rule D5). Since $`e(t)\le e_{\mathrm{exp}}<\mathsf{until}'`$, the delegate is live and therefore honest, and we apply SIG to its signature on $\mathsf{msg}$.

In both cases the approval has the same $\mathsf{msg}$, and so the same $(\mathsf{sighash},\mathsf{lo},\mathsf{hi})$. By rule D1 it opened part $i$. The $\mathsf{sighash}$ fixes $`\mathsf{eff}_i`$ and $w_0$ (CR3), so by the ladder argument the device's preimage is the witness's, and it opened the part under $\mathsf{pol}$. This holds for each honest key of the leaf, so the part is approved for $\mathsf{pol}$, and V6 does not occur.

*V3(a).* Suppose that a slot shows an identifier of an opened note. That identifier is a PRF output both under the slot's key and under $\mathsf{mk}$, so the two keys are equal. The slot's key is then an output of $`H_{\mathrm{mk}}`$ on the opened $(\mathsf{nk},\mathsf{rcm},\lambda)$, and by rule S4 the slot is a spend. The leaf $\lambda$ fixes $\mathsf{cm}$, $\mathsf{pk}$ and the slot's policy, which for a spend is the policy in $E$. Continue from $`(*)`$. If the part shows a logged $w_0$, apply the case of V6 with the logged preimage. If it shows an identifier of a logged dummy key, then in the same way it has the logged $\mathsf{th}$, and so the logged $w_0$.

*V3(b).* Apply the ladder argument to the revealed $(j,w_j)$ and the logged $E$.

*V3(c).* Take the first transaction on the chain whose id has occurred before. The id fixes the transparent inputs and each $`\mathsf{eff}_i`$, so the two copies share them. They are not coinbases, since a coinbase binds its height and a block has only one. A transparent output is named by the id that made it, so up to this point no name was added twice. Hence they have no transparent input, which the first copy would have removed (rule XL3). So they have parts, pay a positive minimum fee and carry no mint (rules C1a and C1b). Summing the balance equations of the parts, as in Theorem 1 of the specification, shows that some slot spends. Then $w_0$ fixes the same pin in both copies, against single spend.

*V3(d).* By V3(a), each note in the loss is pinned in an approved part, at the value that the device counted, since $\lambda$ is equal. Because $E$ fixes the range, the approvals of one $\mathsf{sighash}$ have equal or disjoint ranges, and show one figure for each policy. Take any $\mathsf{msg}$ that covers such a note. The notes that we count under it are worth at most the inputs shown. By V3(b), its own outputs are worth at least what was shown, less the caps. So it contributes at most the loss that it showed. Every other approval contributes only own outputs, whose value is nonnegative by V3(b), because rule D1 checks that $\mathsf f(k)\le v$.

*V5.* By the ladder argument the preimages of $E$ are equal, and so are the kinds of slot, the pins and $\mathsf{th}$. Each pin fixes its $\mathsf{mk}$, and rule S4 then fixes the entries. The second clause is presence.

*V7.* Fix an asset and a transaction at which the accounts of $\mathsf{AA}$ are honest. For a part $i$ in a chosen range, let $\mathrm{in}(i)$ and $\mathrm{out}(i)$ be the net carries of that asset on its links, and let $\mathsf{pub}$ be what it sends to the transparent pool, which is 0 outside the native asset. Rule B gives $\mathrm{in}(i)=\text{outputs}-\text{inputs}+\mathrm{out}(i)+\mathsf{pub}$, for the device's values and for the witness's. The right side is the same for both, since $`\mathsf{eff}_i`$ and $E$ fix it, and so the left side is too. Rule C1b gives $\mathrm{in}(i+1)=\mathrm{out}(i)$ for adjacent required parts, and by rule D3 every output of value is an account's own or a payee's. So the losses shown for all the accounts of a range add up to

```math
\text{payees}+\text{caps}+\textstyle\sum\mathsf{pub}+\mathrm{out}(\mathsf{hi})-\mathrm{in}(\mathsf{lo}).
```

Let the payers of the range have transparent inputs $\mathrm{ti}$, of which $\mathrm{oi}$ are the seed's own, and transparent outputs $\mathrm{oo}+\mathrm{fo}$, of which $\mathrm{oo}$ are its own. The $\mathsf{sighash}$ fixes these amounts, their scripts and their payers, so the screen has the chain's values. Amounts are nonnegative (rule XL1), and the line "unknown or fee" is $`\max(0,\sum\mathsf{pub}+\mathrm{ti}-\mathrm{oo}-\mathrm{fo})`$. Hence

```math
\textstyle\sum\mathsf{pub}+\mathrm{oi}-\mathrm{oo}\ \le\ \text{unknown or fee}+\mathrm{fo}.
```

This also holds for a call on a transaction without parts, where the sum is empty. If no seed is named, then $\mathrm{oi}=\mathrm{oo}=0$.

Every own input of the transaction is counted in some $\mathrm{oi}$. For by X2 a device with the seed signed it in an approval of this $\mathsf{sighash}$, and by rule D2 it did so for a payer of one of that call's ranges. That range is logged and executed, so a screen is chosen for it. Different ranges have different payers, since $`\mathsf{lo}<m`$. So the transparent loss in the transaction is at most the sum of $\mathrm{oi}-\mathrm{oo}$ over the chosen screens.

The inequality for one $\mathsf{msg}$ in V3(d) holds with its sign, for every executed approval. Apply it to the accounts in $\mathsf{AA}$, move the losses of the others into $\mathrm{gain}$, add the last display, and sum over the chosen screens of the transaction. A link with both ends in chosen ranges cancels. The ranges of one call are executed together, so a link with only one end chosen has no named neighbor, and its term is at most the outflow counted in $\mathrm{ext}$. What remains on the right is at most the sum of $\mathrm{ext}+\mathrm{gain}$.

Finally, sum over the transactions. One with no executed approval has no own input and spends no note of $\mathsf{AA}$, so it adds nothing positive on the left. Two with the same $\mathsf{sighash}$ share their screens. They have the same pins, so the second adds no note to the loss. They also have the same transparent inputs, so by X1 they have none. This is the only use of X1.

*V1 and V2.* A spend publishes an identifier of its note. So each note of V1 is unspent, with the value that was opened, and by Theorem 1 of the specification the unspent notes sum to the pool. As in V3(a), an entry that shows a note's identifier spends that note, so V2 contradicts single spend. ∎

Theorem 0 and Lemma W give the figure for theft in Section 0, which covers V3(a) and V6. For SIG we take the bound for random functions in Section F of [the ladder hypertree](../signing/ladder-hypertree-signatures.md), about $2.22\cdot2^{-128}$ per query for $2^{30}$ keys with $2^{64}$ signatures each. That bound assumes that the corrupted keys are fixed in advance and that there are no faults, and it leaves out the term for the signer's PRF. If the attacker chooses whom to corrupt as it goes, a reduction that guesses the forged key multiplies the terms for SIG and X2 by the number of keys. With $2^{30}$ keys the figure for theft then falls to $2^{95.8}$ (Section 13 of the specification), a count that includes the calls made for the other keys, and the quantum one in Section 8 is void. The reductions' time also includes the core's, which Sections 5 and 8 count.

Ruling out a burn needs one more assumption, because someone else's entry might have the note's tile key. Call a key *derived* if it is an output of $`H_{\mathrm{mk}}`$ or a dummy key, and comes with its derivation. The attacker may choose freely the block hash that enters a leaf.

**Assumption PP.** Nobody finds a node $v$ and distinct derived keys with $\mathrm{Key}(\mathsf{key},v)=\mathrm{Key}(\mathsf{key}',v)$, or a node and a derived key for which $\mathrm{Key}(\mathsf{key},v)$ is 0 or $2^{256}-1$.

**Lemma (burn).** Take a chain as in Lemma L, and the core $`\mathcal C_{\mathrm{int}}`$. For V4, the advantage in $`G_{-1}`$ is bounded by the advantages against CR1, CR2, CR3, SIG and PP. The reductions are straight-line, run the core themselves and read no header.

*Proof.* Let $\mathsf{aux}$ open $\lambda$, with key $\mathsf{mk}$ and a policy honest since $s_0$, and let $\mathrm{Key}(\mathsf{mk},v)$ be a key of the listed tile $(v,J)$. If it is an end value, we have broken PP. Otherwise it was made from the entry of a slot of some part, which rule C2 filed at the epoch $y=e(h)\in J$. All parts are required, so by rule S4 the entry is $\mathrm{Pub}(\mathsf{key}',y)$ for a derived key. By the listing fact (T1), $y$ lies in the era of $v$, and $v$ is one of the nodes that the schedule assigns to $y$, in the position that the tile reads. So the tile key made from the entry is $\mathrm{Key}(\mathsf{key}',v)$. If $\mathsf{key}'\ne\mathsf{mk}$, we have again broken PP.

So let $\mathsf{key}'=\mathsf{mk}$, and read "equal" as in Lemma W. A dummy key is a PRF output, so this slot is a spend. Its input to $`H_{\mathrm{mk}}`$ is the opened one, it pins $\lambda$, and its entry shows an identifier of the note. By presence $e(t)\ge e(h)\ge s_0$, so the policy is honest at $e(t)$. If the part is not approved for that policy, then V3(a) holds, and Lemma W gives a break of CR1 to CR3 or of SIG. If it is approved, then an approval of its $\mathsf{sighash}$ opened it, and that approval is executed. The $\mathsf{sighash}$ fixes $w_0$, and by the ladder argument the logged preimage of $E$ is the witness's. So an executed approval pins $\lambda$, against V4. ∎

With ideal hashes, and a schedule fixed beforehand that has at most 182 nodes in an era, $Q$ queries break PP with probability at most $`182\,Q^2/2^{257}+364\,Q/2^{256}`$ (a union bound, as in Section 6 of [the quantum tower theorem](../quantum-proofs/tower-quantum-theorem.md)). The number of eras does not enter. A tile key holds the key's identifier for the era of its node, so each pair of a key and an era costs a query of its own, and two such pairs can meet only at the nodes of one era. The bound reaches 1 at $Q=2^{124.7}$.

## 3. The database lemma

Our two arguments about oracles, for proofs and for folds, have the same shape. The *database* $D$ is the table of queries made so far, with their answers. When the attacker asks for a challenge, its query contains digests of what went before. We look those up in $D$, and then the digests inside them, and so recover everything that it has committed to. That fixes a small set of bad challenges before the answer is drawn. This reading can go wrong only if two queries collide, or if a late query lands on a digest that an earlier one has already used.

[The proof system](../zero-knowledge/hiding-binary-iop.md) argues this way under its Rule T, which lets each tweak feed its digest to just one place in one parent tweak. Layout S breaks that rule, since a child's last transcript digest may enter any of several calls of a fold. But the number of parents turns out not to matter. What counts is that a single *input* never points to the same tweak twice.

**Rule T′.** Take a set of tweaks with squeeze counter 0. Each input $\xi$ has some *windows*, 32-byte fields at fixed positions, such that:

- (T′1) a window names at most one *child* tweak, which may depend on $\xi$;
- (T′2) different windows of one input name different tweaks;
- (T′3) the tweaks are ranked, and a child has lower rank than its parent.

In a transcript, for example, the key of call 5 is a window that names the tweak of call 4. Rule T implies Rule T′.

As in Section 4.3 of the proof system, we bundle all the squeezes of an input into one answer $D(\xi)$, whose first block is its *digest*. A database is in $\mathrm{Col}$ if two entries have the same tweak and digest. Otherwise each window leads to at most one entry, with the tweak that it names and the digest that it holds. We write $`\mathrm{rd}_D(\xi)`$ for the tree of entries that we can read from $\xi$ in this way. For each input and tree, let $\mathrm{Bad}(\xi,\mathrm{rd})$ be any set of answers of density at most $e$. The set $\mathrm{Rb}$ consists of the databases that are in $\mathrm{Col}$, or have an entry with $`D(\xi)\in\mathrm{Bad}(\xi,\mathrm{rd}_D(\xi))`$.

For quantum queries we use the *compressed oracle* of [Zhandry](https://eprint.iacr.org/2018/276), which keeps a database in superposition until we measure it.

**Lemma D (database).** Under Rule T′, adding a new input with a uniform answer moves $D$ into $\mathrm{Rb}$ with probability at most $e+|D|/2^{256}$, and out of it with probability at most $|D|/2^{256}$. Hence:

- (a) Over $Q$ classical queries, the probability that $D$ is ever in $\mathrm{Rb}$ is at most $Qe+Q^2/2^{257}$.
- (b) Let $q$ quantum queries be followed by a classical verifier that makes $v$ calls. Repeat those calls, for a total of $Q=q+2v$, and measure $D$. It is outside $\mathrm{Rb}$ and holds the verifier's calls, except with probability at most $10Q^2(e+Q/2^{256})+2v/2^{256}$.

*Proof.* Let the new input $\xi$ have tweak $\tau$. Each old entry forbids at most one digest: its own if its tweak is $\tau$, or else the content of its one window that names $\tau$, by (T′2). By (T′3) no entry is of both sorts. If the new digest avoids these $|D|$ values, there is no new collision and no old tree changes. The tree of $\xi$ itself visits only lower ranks, so its bad set is fixed before its answer. For the way out of $\mathrm{Rb}$, a collision never goes away, and a bad entry stays bad while its tree is unchanged.

Summing over the queries gives (a). For (b), the proof system's Theorem 2 uses $\mathrm{Rb}$ only through these two probabilities. Theorem 2.4 of [Don, Fehr, Majenz and Schaffner](https://eprint.iacr.org/2022/270) turns them into the first term, and their Lemma 2.6 gives the second. ∎

## 4. The two oracle lemmas

### Extracting a whole level

For each round $i$, Theorem 1 of [the proof system](../zero-knowledge/hiding-binary-iop.md) gives a set $`\mathrm{Bad}_i`$ of challenges, which depends on the transcript so far. It also gives an extractor $\mathsf E$. From an accepted transcript with no bad challenge, and the codewords committed in it, $\mathsf E$ computes a valid trace.

On the slice $P_l$ we take the windows from Rule T, which holds because each pair of $\mathsf{gen}$ and geometry has its own tweaks. The last call of round $i$ gets the bad set $`\mathrm{Bad}_i`$ if its tree holds a complete, correctly padded transcript that starts properly. That is, the first call has the key $\mathsf{reg}$ of the tweak's registry and a block $[1,X,\mathsf{id},l,0]$, with $(\mathsf{id},l)$ in the table and $g(\mathsf{id})$ the tweak's geometry. All other bad sets are empty.

**Lemma X (all stamps of one level).** Assume FC. These bad sets have density at most $\varepsilon$. Let $D$ be outside $\mathrm{Rb}$, and take *any* stamp of level $l$, with $(\mathsf{id},l)$ in the table, that $\mathsf V^\circ$ accepts with true hints and with its calls answered from $D$. Then $\mathsf E$ returns a trace that is valid for circuit $\mathsf{id}$ and the public words $[1,X,\mathsf{id},l,0]$.

*Proof.* The first call shows $\mathsf{id}$ in the clear, so an input and its tree determine the circuit, and with it $`\mathrm{Bad}_i`$. The rest is the deterministic half of the proof system's Theorem 2. With no collision, what we read from $D$ agrees with the verifier's transcript and with every leaf that it opened. So the interactive verifier accepts, and no challenge was bad. This never reads the unused inputs of Merkle nodes, which $\mathsf V^\circ$ leaves unchecked. ∎

### The fold

**Lemma F0 (round errors of the fold).** Each challenge of a fold has a set of bad values, fixed by the claims and by the fold so far, of density at most $e_f=\max(N-1,2)/2^{192}$, which is $2^{-186.4}$ for 16 children with three claims each. If an input claim is false and no challenge is bad, then the fold rejects or returns a false accumulator.

*Proof.* We follow Lemma 10 of the proof system. Put $`w=\sum_j\nu_0^j\,w_j`$. Let $S_b$ be the sum of $`\widetilde M\,\widetilde w`$ with the first $b$ variables set to $`r_0,\ldots,r_{b-1}`$ and the rest Boolean, so that an honest prover has $c=S_b$ before round $b$.

Call $\nu_0$ bad if some claim is false and yet $c=S_0$. It is then a root of the nonzero polynomial $`\sum_j\nu_0^j\,(y_j+\langle M,w_j\rangle)`$, of degree at most $N-1$. Call $r_b$ bad if $c\ne S_b$ before it and $`c=S_{b+1}`$ after. The values at 0 and 1 add up to $c$ for the polynomial that was sent, and to $S_b$ for the true one. So the two differ, and being quadratic they agree in at most 2 places. With a false claim and no bad challenge we end with $`c\ne\widetilde M(r)\,\mathrm{Wt}`$, and the check $`y^*\,\mathrm{Wt}=c`$ forces $`y^*\ne\widetilde M(r)`$. ∎

**Lemma F (the compiled fold).** Fix any $M$, table and $\mathsf{reg}$. Let one random oracle answer family 6. For layout S, let it also answer the chain of $`H_{\mathrm{agg}}`$, and the transcript calls with squeeze counter 0 at every level. An attacker finds a break of FOLD with probability at most $Qe_f+Q^2/2^{257}$, where $Q$ counts its queries and the $v$ calls of $\mathsf{FV}$. For $q$ quantum queries the bound is $10Q^2(e_f+Q/2^{256})+2v/2^{256}$, with $Q=q+2v$.

*Proof.* In each of these chains, the key of every call but the first is a window that names the call before. Layout S has two more kinds of window.

| Call | Window | Names the last tweak of |
| --- | --- | --- |
| Call $`i<k`$ of a fold | words 0 to 3, holding $`\mathsf{st}_i`$ | the transcript for $`(\mathsf{gen},l_i,g(\mathsf{id}_i))`$, with $`\mathsf{id}_i`$ and $l_i$ read from word 4 |
| Call 0 of a transcript above level 0 | words 1 to 4, holding $X$ | $`H_{\mathrm{agg}}`$ |

Rule T′ holds if we rank $`H_{\mathrm{agg}}`$ below transcripts, transcripts below folds, and the calls of a chain in order.

Take a call that yields a challenge of a fold. Its tree is *complete* if every chain in it reaches back to a first call, with the keys ($\mathsf{reg}$ or $`K_{\mathrm{agg}}`$) and words that $\mathsf{FV}$ would use. A complete tree fixes the fold so far, and every claim. In layout S the hints are in the fold's blocks, a child's challenges are prefixes of its transcript's digests, and its accumulator is in the blocks of $`H_{\mathrm{agg}}`$. So give a complete tree the bad set of Lemma F0, and any other the empty set.

If $D$ is outside $\mathrm{Rb}$ and holds the calls of $\mathsf{FV}$, then their trees are that verifier's own run and no challenge is bad. Lemma F0 then excludes a break, and Lemma D gives the bounds. ∎

This game runs no circuit and extracts nothing, and $M$ enters it only as a table of constants. So for the real hash, the hardness of FOLD is one Fiat–Shamir assumption, however tall the tower, and the fold's tweaks need no level. In layout C it concerns the sumcheck and family 6 alone. In layout S it also covers $`H_{\mathrm{agg}}`$ and the transcripts of all the levels, which fix the claims.

### One level down

**Lemma A (one level).** Let $h$ be any function for which FC holds, and let the core make no call in $P_l$. For every attacker $\mathcal A$ of time $T$ in $G_l^+[O]$, there is an explicit attacker $`\mathsf{Red}_l(\mathcal A)`$ of time $`T+n\,t_X`$ in $`G_{l-1}^+`$, with

```math
\mathrm{Adv}(\mathcal A)\le\mathrm{Adv}(\mathsf{Red}_l(\mathcal A))+\kappa(\beta T+n\,k_V),\qquad\kappa(Q)=Q\varepsilon+\frac{Q^2}{2^{257}}.
```

*Proof.* The reduction runs $\mathcal A$, answers its queries from a table, and relays its messages to the core. It passes on a break, or else $\mathsf{sk}$, $\mathsf{aux}$ and the items below level $l$, since none of these is checked with $O$. Then it runs $\mathsf V^\circ$ on each item $(\mathsf{sg},p)$ of level $l$. By Lemma D, the final table is outside $\mathrm{Rb}$ except with probability $`\kappa(\beta T+n\,k_V)`$. If it is, and $\mathcal A$ has won, then Lemma X and FC give a witness for each of those items.

For $l\ge1$ we swap the stamp for the child that covers our part.

1. The stamp and the witness each give an input to $`H_{\mathrm{agg}}`$ with output $X$. If these differ, output CR1. Otherwise the witness has the true $\mathsf{reg}$, and the stamp's $\mathsf{root}$ and $\mathsf{acc}$.
2. Walk down from $\mathsf{root}$ along $p$, through the $\log_2k$ layers of the witness's tree. At each step the path and the tree give inputs to $`H_{\mathrm{sn}}`$ for the same value. If these differ, output CR1. If $p$ runs out early, then $`d=H_{\mathrm{stmt}}(x)`$ is also an output of $`H_{\mathrm{sn}}`$, which is again CR1. Otherwise we reach a child $i$ with $`\mathsf{root}_i=\mathrm{up}(p',d)`$, where $p'$ is what remains of the path.
3. Evaluate that child's claims. If one is false, then the witness holds an opened fold that turns it into $\mathsf{acc}$, which is true because $\mathsf{sg}$ is accepted. Output FOLD. Otherwise the child is accepted under the real hash, and $`l_i<l`$. So $`(\mathsf{sg}_i,p')`$ is an item for $`G_{l-1}`$.

For $l=0$ the witness is $(x',w,s)$. If $`H_{\mathrm{td}}(s)=0`$, output TD. Otherwise $`H_{\mathrm{stmt}}(x')=\mathsf{root}=\mathrm{up}(p,d)`$, so either we have CR1, or $p$ is empty and $x'=x$. (A statement's first block fixes its length, so padding is unambiguous.) Then $w$ is the witness that $`G_{-1}`$ asks for.

Each item took time $t_X$, and simulating a query cost $\gamma\le1/\beta$, no more than $\mathcal A$ was charged for it. ∎

We follow one child for each part and never extract the whole tree of proofs, so there are at most $n$ items at every level. Repeated children, skipped levels and merges of a single child need no special treatment.

## 5. The tower theorem

Let $\mathcal A$ be an attacker of time $T$ in $G_l^+$. A *counterpart* with loss $\delta_l$ is an attacker $\mathcal A'$ of time at most $T$ in $G_l^+[O]$, such that $\mathrm{Adv}(\mathcal A')\ge\mathrm{Adv}(\mathcal A)-\delta_l$.

**Hypothesis $`\mathrm{IH}_l(\mathcal C;T,\beta,\delta_l)`$.** For the core $\mathcal C$ and its event, every attacker of time $T$ has a counterpart with loss $\delta_l$. Section 6 gives two readings of "every".

**Theorem 0 (tower).** Fix an event $\mathcal W$ for the core $`\mathcal C_{\mathrm{int}}`$, with at most $n$ required parts. Let an attacker $\mathcal A_L$ of time $T$ cause it, as in Lemma R, on a chain that a validator of type $L$ accepts. Put

```math
T^*=T+(L+1)\,n\,t_X,\qquad Q=\beta T^*+n\,k_V.
```

Assume FC, and $`\mathrm{IH}_0,\ldots,\mathrm{IH}_L`$ for times up to $`T^*`$. For $l$ from $L$ down to 0, let $\mathcal A_l'$ be a counterpart of $\mathcal A_l$, and let $`\mathcal A_{l-1}=\mathsf{Red}_l(\mathcal A_l')`$. Then $`\mathcal A_{-1}`$ takes time at most $`T^*`$, and

```math
\mathrm{Adv}(\mathcal A_L)\le\mathrm{Adv}_{G_{-1}}(\mathcal A_{-1})+\mathrm{CR1}+\mathrm{TD}+\mathrm{FOLD}+(L+1)\,\kappa(Q)+\sum_{l=0}^L\delta_l,
```

where CR1, TD and FOLD are the probabilities that $`\mathcal A_{-1}`$ outputs each break. For $L=0$ there is no fold, and FOLD is left out of the games and the bound.

*Proof.* By Lemma R, the attacker wins $G_L$, and so $G_L^+$. At each level, passing to the counterpart costs $\delta_l$, and Lemma A costs $\kappa(Q)$ and adds $`n\,t_X`$ to the time. A win in $`G_{-1}^+`$ is a win in $`G_{-1}`$ or one of the three breaks. ∎

Every step starts and ends with the real hash, and the relation that we extract never calls an oracle. [Chiesa, Guan, Samocha and Yogev](https://eprint.iacr.org/2023/1646) show that with straight-line extractors recursion loses almost no security, and apply this in models where a relation may call the oracle. For a real hash they make one conjecture for any depth (their Section 1.1.2): attacks do no better than on a [twin](proof-cycle-twins.md), a scheme in the random-oracle model whose proofs list their circuits' queries and so are not succinct. Their bound then has no factor for the depth. We keep the real circuits and succinct proofs, and pay with one hypothesis and one error term per level.

### The accounting

Each level is charged the whole budget $Q$, because each counterpart may spend all its time on its own slice. To divide a budget among the levels we would need one oracle model for them all. And $L$ counts the levels that validators allow, even if honest parties use fewer.

It matters that a counterpart is as good as the attacker. If it could be $c$ times slower, or $c$ times less successful, we would lose a factor $c^{L+1}$. The factor $\beta$ is lost only once, so figures for time are $\log_2\beta$ bits below those for $Q$. Extraction adds little at these scales, since $`n\,t_X\le2^{78}`$ even for $2^{47}$ parts.

The table gives the $\log_2Q$ at which we [compute](../../code/recursion/tower-theorem/bounds.py) that the bound for event V1, or for V2, reaches 1/2. We take $\delta_l=0$, use Lemma W for the bottom game, and give each of FOLD, CR1, CR2 and CR3 the birthday value $Q^2/2^{257}$. The term $Qe_f$ of Lemma F is below $2^{-58}$ here, and we drop it.

Theorem 0 as stated is the *plus form*. There one run of $`\mathcal A_{-1}`$ yields either the theorem's collision or Lemma W's, so we count CR1 once. The *plain form* assumes $`\mathrm{IH}_l`$ for $G_l$ in place of $G_l^+$. Each break must then be counted at the level where it appears, and the three terms become $`(L+1)\,\mathrm{CR1}+L\cdot\mathrm{FOLD}+\mathrm{TD}`$. With Lemma W's term, that counts CR1 $L+2$ times. The last two columns are for Section 8, and take the quantum bound's round errors and its collision terms separately.

| $L$ | Plus form | Plain form | Plus form, $\varepsilon=2^{-128}$ | Quantum: round errors | Quantum: collisions |
| --- | --- | --- | --- | --- | --- |
| 0 | 126.9 | 126.8 | 126.3 | 63.8 | 83.2 |
| 10 | 125.8 | 125.3 | 123.5 | 62.1 | 82.6 |
| 14 | 125.6 | 125.0 | 123.1 | 61.9 | 82.5 |

At $L=14$, our round error of $2^{-132}$ is worth 2.5 bits over $2^{-128}$.

A program that outputs a collision, a break of FOLD or a forgery also runs the core, whose hash calls $Q$ leaves out. Up to $2^{116}$ of them [move](../../code/recursion/tower-theorem/bounds.py) neither a classical column nor the $2^{124.9}$ for theft, and up to $2^{78}$ move neither quantum column. Signing takes up to about $2^{48}+V\,2^{18.4}$ calls for $2^{30}$ keys and $V$ signatures (Section F of [the ladder hypertree](../signing/ladder-hypertree-signatures.md)), or $2^{112.4}$ at $2^{64}$ signatures per key. A counterpart may send more requests than the attacker that it replaces, so the figures are for a core that refuses requests beyond such a cap, as in condition (c4) of [the quantum tower theorem](../quantum-proofs/tower-quantum-theorem.md), and for real runs that stay within it.

## 6. What the hypotheses assert

The obvious way to state $`\mathrm{IH}_l`$ is to compare the best programs of size $T$ in the two games. For a fixed hash, that says nothing.

**N1 (the best program always wins).** The hash $`H_{\mathrm{sn}}`$ compresses, so it has a collision, and some short program prints it. That program wins both $G_l^+$ and $G_l^+[O]$, which makes $`\mathrm{IH}_l`$ true and Theorem 0 vacuous. Leaving out the breaks doesn't help. Under TD′, some program has the trapdoor's preimage $s$ built in, and runs the honest prover on a part that creates value. For event V1 and any $l\ge0$, it wins both $G_l$ and its oracle version $G_l[O]$, unless the prover aborts. Nobody knows how to write either program. But the simulator in the privacy proof does hold $s$ as advice, so soundness and privacy cannot range over the same class of programs.

**Reading (a): exhibited programs.** Keep $h$ fixed, and let $`\mathrm{IH}_l`$ say that whoever can write down an attacker can write down a counterpart. The time $T$ includes the work that produced a program's constants. This is the reading that we use, and Theorem 0 is then about one sequence of programs. It resembles the "human ignorance" by which [Rogaway](https://eprint.iacr.org/2006/281) treats unkeyed hashes, but gives less. No reduction produces the counterpart, so an attack on the tower need not hand us a broken component.

**N2 (rerouting does not always give a counterpart).** Take an attack $\mathcal B$ at level $j$ that treats $P_j$ as a black box, and let $\mathcal A$ merge its stamps honestly up to a level $l>j$. Then $\mathcal A$ has a counterpart at every level above $j$, namely $\mathcal B$, which outputs no stamp there. But suppose that we proceed mechanically. We *reroute* the calls that $\mathcal A$ makes in $P_l$ to the oracle, apply $`\mathsf{Red}_l`$, and then reroute $`P_{l-1}`$. The merge prover inside now holds children that are valid under $O$, while its circuit checks them under $h$, so it aborts. Even an honest merger defeats the second rerouting, which is why the steps do not combine into a theorem in one model.

**Reading (b): a salted hash.** Let the game draw a uniform salt $K$, on which $h$, $\mathrm{B2}$ and the header hash all depend, and with them $M$, $\mathsf{reg}$ and the keys $`K_{\mathrm{dom}}`$. The simulator's $s$ may depend on $K$. The attacker may have advice that is fixed before $K$, and is charged one compression for each 64 bytes of it, since a free table with a collision for every salt would win as in N1. Now the best advantages in $G_l^+$ and $G_l^+[O]$ are meaningful. Call them $a_l(T)$ and $b_l(T)$, so that $`\mathrm{IH}_l`$ says $a_l\le b_l+\delta_l$. If FC holds for every $K$, with $h$ the salted hash, then so do Lemmas A and F, and Theorem 0 holds for these advantages.

The salt has to reach every compression that CR1 to CR3 cover. If we salted only $\mathsf{reg}$ or the $`K_{\mathrm{dom}}`$, one fixed collision would still break CR2. One way to salt $h$ itself is to replace its four 32-bit IV words with a 128-bit $K$, which gives a nonstandard family with BLAKE3 as one member. A salt that short does not give the birthday values of Section 5. Advice that lists a collision of $`H_{\mathrm{sn}}`$, two blocks, for each of $T/2$ salts breaks CR1 with probability about $T/2^{129}$, which is above $T^2/2^{257}$ for all $`T<2^{128}`$. The design has no salt. A salt removes the programs of N1, which nobody knows how to write anyway, and it doesn't prove any $`\mathrm{IH}_l`$, since the circuits and devices would know it.

**N3 (the hypotheses are as strong as the conclusion).** If $a_l\le\delta_l$, then $`\mathrm{IH}_l`$ holds, with a counterpart that does nothing. Conversely, $`\mathrm{IH}_l`$ and Lemma A give

```math
a_l(T)\le a_{l-1}(T+n\,t_X)+\kappa(Q)+\delta_l.
```

Also $`a_{l-1}\le a_l`$ for $l\ge1$. So if $`G_{-1}^+`$ is hard, then $`\mathrm{IH}_0,\ldots,\mathrm{IH}_L`$ together are equivalent to the hardness of $G_L^+$, up to $`(L+1)\,\kappa(Q)+\sum_l\delta_l`$. The same argument works for exhibited programs. Without the hypotheses, we know that an attack that treats $P_l$ as a black box gives an attack one level down. By N2 the new attack need not treat $`P_{l-1}`$ that way, so only at $L=0$ do we exclude a class of attacks outright. We do not know how to get, from standard assumptions, a family of hashes for which every $`\mathrm{IH}_l`$ holds and the bottom game is hard.

**N4 (what the slices are for).** No proof above uses the fact that a relation avoids its own slice. That fact is there to make $`\mathrm{IH}_l`$ believable. The core $`\mathcal C_{\mathrm{int}}`$, the tests $\mathrm{NV}$ and $\mathcal W$, the relations up to level $l$ and the lower stamps all read $h$ only outside $P_l$. So putting a random function on $P_l$ gives a working system up to level $l$, with the same registry, and $G_l[O]$ is simply $G_l$ for that system. This is the usual setting of the random-oracle heuristic. (In $G_l^+[O]$ under layout S there is one exception: the public check of a break of FOLD may read $P_l$ with the real hash.)

A valid witness avoids $P_l$ because $l$ is a public word and its children are lower. A *trace* need not. A block that the circuit leaves idle may hold any compression, and the level bits in a child's tweaks are wires that the prover sets. The attack of [Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118) computes a challenge on wires that are never committed. So the design requires every wire to be fixed by a commitment before the first challenge, $\rho$.

Lemma A's condition on the core cannot be dropped. Imagine a device that signs an unapproved part in private, and appends to its reply only a wallet proof of that part. The attacker can use the proof, but never learns the witness that the bottom game would ask for. If the device's calls go to $O$, the lemma's conclusion fails. If they stay with $h$, the proof is useless in $G_0^+[O]$, and $`\mathrm{IH}_0`$ fails, with or without a salt. [Fiore and Nitulescu](https://eprint.iacr.org/2016/112) study such failures of extraction beside a signing oracle.

**N5 (planted registries).** Let the attacker choose the registry, from any family that satisfies FC, has the same table and proof parameters, and has no more nonzero entries in $M$ than $t_X$ allows for. Let the hash that gives $\mathsf{reg}$, which no circuit computes, be an oracle $\mathrm G$ in all the games. Then Lemmas X, F and A still hold, with the queries to $\mathrm G$ counted in $Q$.

*Proof.* Make the key $\mathsf{reg}$ of each first call a window that names $\mathrm G$, and give $\mathrm G$ the lowest rank. Rule T′ still holds, and the bad sets read $M$ from that entry. The reduction relays and logs the queries to $\mathrm G$. ∎

So in the oracle games nobody can fix the challenges first and design $M$ around them, and $\mathsf{reg}$ does the work of a salt drawn after the circuits. Whether a planted $M$ can falsify $`\mathrm{IH}_l`$ is open.

## 7. The graft event

In the privacy game of [the specification](../systems/registry-specification.md) (Section 13 there), honest wallets follow one of two scripts, in *world* 0 or 1, and the attacker must tell which. It might copy an honest output into a part of its own, and watch for the wallet that reacts. This is the graft, that game's event (g). It should be impossible, since proving a part means opening its outputs. But to argue so we have to extract from the attacker's proof while the core makes honest proofs in $P_0$, which Lemma A does not allow.

The specification gets around this with the note's field $\mathsf{sp}$, and we give two other ways. They have to handle two kinds of output: a note's commitment $\mathsf{cm}$, and a *checkpoint* $\mathsf{ck}$, a PRF value under $\mathsf{mk}$ that records how far a note has been proved unspent.

### Option W: ignoring copies (a sketch)

Let an output's randomness $\mathsf{rcm}$ absorb the $w_0$ of the part that makes it. A copy of the output $x_j$ and its header $\mathsf{hdr}$ under another $w_0$ then fails the recipient's check. A copy under the same $w_0$ causes event V3 or V5, or is another version of an approved transaction, which the game allows. So we need no extraction beside honest proofs. In the terms of the specification's Section 10, this takes four more changes.

1. *Avoid a cycle.* Since $w_0$ depends on $\theta$, we cannot compute $\theta$ from $\mathsf{cm}$. Use each output's $(\mathsf{pk},a,v,\mathsf{hdr})$ instead, with the secret $k$ from which its $\mathsf{rcm}$ is derived. Keep $w_0$ out of the links' salts too. Checkpoints and zero-value outputs to others have no $k$ in the payer's *log*, its sealed record of the part, so they enter $\theta$ as $(x_j,\mathsf{hdr})$ and do not absorb $w_0$. In a carrier, which opens a channel, the header's 8-byte check absorbs $w_0$ and is left out of $\theta$. The privacy proof's hybrids must replace the log's key before $k$.
2. *Apply the rule everywhere,* including a wallet's own outputs. So $w_0$ enters the definition of a note, rules D3 and W15, and what is disclosed to view a note.
3. *Bind each leaf to its part.* A wallet checks the stream of outputs only against the root over the leaves, so a server could label a copy with the original's $w_0$. To stop that, replace the block hash $\mathsf{bh}$ in a leaf with $`\mathrm{B2}(\mathsf{bh}\,\Vert\,w_0)`$, taking $w_0=0$ for a mint. This costs no calls in the circuit and leaves PP as it is. The stream, which has 48 to 51 bytes per output, grows by 32 bytes and a boundary bit per part, or by about a third for two outputs.
4. *Check the logs.* Before a wallet believes a log, it now also rechecks each $x_j$. It takes the positions of checkpoints only from logs that it believes.

### Bounding the event directly

Without option W, we use a new core $`\mathcal C_{\mathrm{priv}}^b`$, which runs the wallets, devices and wallet prover of world $b$. The prover makes $N$ attempts, always with valid witnesses (rule W13), and in $G_0^+[O]$ its calls in $P_0$ go to $O$. The privacy game checks each chain in full, as a validator does. The core checks only $\mathrm{NV}$, and our reduction takes over the rest, passing a skeleton on only if its evidence is valid.

An honest output, which may be a dummy, is *closed* if its key is hidden from the attacker. The key is $\mathsf{rcm}$ for a commitment and $\mathsf{mk}$ for a checkpoint. We count as a graft any part that has a closed output, and whose statement was never given to the honest prover. This contains the specification's event (g), and takes its place among the game's *flags*, its bad events and accidents. The core stops at the first flag, with ties going to the others. The event $\mathcal W$ is that it stops at a graft. Only the first grafting part is required, so $n=1$.

Let every wallet circuit have a hiding shape, in the sense of the proof system. We need two more things. *Encoder completeness* says that honest signers finish with signatures that verify. It also says that an honest witness gives a valid trace, and so does $s$ with a dummy inner witness, for every statement. Parts (i) and (ii) of statement HY, which Lemma (hybrids) of the specification proves, say roughly that until the first flag we may replace the values made under hidden keys with random ones. They are stated for an attacker that holds $s$, for chains checked only by $\mathrm{NV}$, and for events that may read those values at inputs that no rule uses. That covers the test in step 6 below.

**Theorem G (grafts).** Assume FC, TD′, encoder completeness, the hypotheses of Lemma (hybrids), and $`\mathrm{IH}_0,\ldots,\mathrm{IH}_L`$ for the core $`\mathcal C_{\mathrm{priv}}^b`$ with true randomness in its prover. Let a classical attacker play world $b$ of the privacy game, in which every chain must be accepted by a validator of type $L$. Let its time, with the checks of its evidence, be $T$. Then it causes $\mathcal W$ with probability at most $`\varepsilon_g+\mathrm{coins}+\sqrt{2N\kappa_{\mathrm{wi}}}+\delta_{\mathrm{hy}}`$, where

```math
\varepsilon_g=L\,\kappa(Q)+\sum_{l=0}^L\delta_l+Q_t\varepsilon+\frac{Q_t^2}{2^{256}}+Np_{\mathrm{ab}}+\mathrm{CR1}+\mathrm{TD}+\mathrm{FOLD}+2^{-256}.
```

Here $`T^*`$ and $Q$ are as in Theorem 0, the terms CR1, TD and FOLD are the probabilities that the reduction of steps 2 to 4 outputs each break, and $Q_t$ is $Q$ plus the honest prover's calls. For the prototype's three formats of wallet proof we [count](../../code/recursion/tower-theorem/costs.py) $2^{22.0}$ to $2^{23.7}$ per attempt on average, and fewer than $2^{31}$ if grinding runs to its limit. An attempt aborts with probability $`p_{\mathrm{ab}}`$, and $`\kappa_{\mathrm{wi}}`$ is the largest $\kappa$ of a wallet circuit in Theorem 4 of [the proof system](../zero-knowledge/hiding-binary-iop.md), on witness indistinguishability. The other terms come from the specification's privacy theorem, Theorem 3. Seeded randomness costs $\mathrm{coins}$, and the hybrids cost at most

```math
\delta_{\mathrm{hy}}=\mathrm{PRF}+\mathrm{DEL}+\varepsilon_{\mathrm{ret}}+\varepsilon_{\mathrm{lnk}}.
```

These are the advantages against the PRFs, note delivery, private fetching and messages between hosts. They are taken for programs whose only advice is $s$, and whose time is $`T^*`$ plus that of the core and its $N$ attempts.

*Proof.* We extract first, in the real world, where nobody has $s$. Only then do we switch the honest proofs to the trapdoor.

1. With the real hash, replace the prover's seeded randomness with true randomness. This costs $\mathrm{coins}$, since $\mathcal W$ is efficiently testable.
2. For $l\ge1$ the core makes no call in $P_l$. The attacker cannot see the other flags, but it can recognize a graft, and stopping at the first one is all that Lemma R needs. So that lemma, the counterparts and Lemma A bring us to $G_0^+[O]$, where the attacker outputs a break or one item $(\mathsf{sg},p)$.
3. If $\mathsf{root}$ is the digest of a statement that the honest prover was given, then we have CR1, since it is also $\mathrm{up}(p,d)$ for the digest $d$ of a different statement. Otherwise no honest proof shares the stamp's first transcript call, and we argue as in the proof system's Theorem 6, which never looks at the honest witnesses. With each honest proof, also give the attacker its masked vector $f_1$ and the digests of all the leaves of its first codeword. The *public log* holds every query except those that hash that codeword's unopened leaves. From this log $\mathsf E$ extracts a valid trace, except with probability $`Q_t\varepsilon+Q_t^2/2^{256}+Np_{\mathrm{ab}}`$.
4. So far a reduction can run everything, the core included, without $s$. So an extracted preimage is a break of TD. If $x'\ne x$, or $p$ is not empty, or the witness opens the copied output (rule O) differently from its honest maker, we have CR1. What remains is the event $\mathrm{Same}$, that the extracted opening holds the honest $\mathsf{rcm}$ or $\mathsf{mk}$.
5. Fix $O$. The public log can be computed from $O$ and the attacker's enlarged view, so $\mathrm{Same}$ depends only on these and the core's secrets. Now let the honest prover use $s$, which exists by TD′, and a dummy witness. The proof system's Theorem 4 holds for every fixed function, for the enlarged view, and against an unbounded attacker that chooses the witnesses. So let that attacker run the core and test $\mathrm{Same}$, whose probability then moves by at most $`\sqrt{2N\kappa_{\mathrm{wi}}}`$.
6. Average over $O$ again, and sample it query by query. The attacker, prover, table and extractor now form one program with advice $s$, which sees statements and no witnesses. It checks the evidence itself, and signatures now enter no proof, so it is playing the specification's proof-free game. If $\mathrm{Same}$ holds, the extracted key reproduces the honest key's value on one unused input. The program can tell a graft from the statements and the outputs that it was sent, so it stops at the first one. Flag (g) cannot come earlier, so up to that point the game with the specification's own flags runs as ours does. The event that the program stops there with none of those flags raised but (g), and that the test passes, is one that HY(i) covers. In the ideal game of HY(i) the honest key has become a random function, and the test passes with probability $2^{-256}$. ∎

We use TD only where $s$ is absent, and never ask the extractor to avoid $s$ where it is present. That is why no setup is needed. The result is non-malleability for one testable event, which is less than simulation extractability, and for this core $`\mathrm{IH}_0`$ assumes that the real hash keeps that non-malleability.

With this $\varepsilon_g$, the bound of the specification's Theorem 3 keeps its form. Step 3 needs each Merkle leaf's salt to be in the leaf's first call, as it is in our proof system. Lemma (sealed extraction) of [the pinned last level](pinned-folding-level.md) extends Theorem G to the sealed leaves defined there, for that page's variant F with $J>0$.

## 8. Quantum attackers

Our games exchange classical messages and end with one classical output. So a reduction can run a compressed oracle throughout, measure it once at the end, and extract every item from the result.

**Lemma A-Q (one level, quantum).** Under the hypotheses of Lemma A, let $\mathcal A$ make $q$ quantum queries, and put $`Q=q+2n\,k_V`$. There is an explicit quantum attacker $`\mathsf{Red}_l(\mathcal A)`$ in $`G_{l-1}^+`$, which runs $\mathcal A$ once beside a compressed oracle. The bound of Lemma A on the advantage holds for it, with $\kappa$ replaced by

```math
\kappa_Q=10Q^2\left(\varepsilon+\frac{Q}{2^{256}}\right)+\frac{2n\,k_V}{2^{256}}.
```

*Proof.* Treat the runs of $\mathsf V^\circ$ on all the items as one verifier, and apply Lemma D(b). The core never touches $O$, and everything after the measurement is as before. ∎

Breaks are classical strings, so collision resistance against quantum attackers is enough for CR1. There are sharper constants in Lemma 3 of [the quantum tower theorem](../quantum-proofs/tower-quantum-theorem.md), and in [the quantum bounds for one layer](../quantum-proofs/one-layer-fold-quantum.md).

The lemma says nothing of the reduction's time, and that is the difficulty. (Lemma F only counts queries, and has no such trouble.) With ordinary gates, the compressed oracle takes $O(Q^2)$ of them. The next counterpart may spend all that time on queries, so a single step makes the bound vacuous at the sizes that interest us. Even at $L=0$ we would need CR1 against attackers of size $Q^2$. With quantum RAM, each level still multiplies the time by the cost of recording one query (Lemma 6 of the quantum tower theorem).

So, as in the classical model, we price a simulated query like a real one. A *recording attacker* may start private compressed oracles, query them at the price of a query to $O$, and measure them into indexed tables. A table has at most one entry per query, and the price of a query includes measuring and filing that entry. Hypothesis IH-Q is $`\mathrm{IH}_0,\ldots,\mathrm{IH}_L`$ with attackers and counterparts of this kind.

**Theorem 0-Q (quantum tower).** Assume FC and IH-Q. Then Theorem 0 holds for recording attackers, with $`Q=\beta T^*+2n\,k_V`$ and with $\kappa_Q$ in place of $\kappa(Q)$, and $`\mathcal A_{-1}`$ is a recording attacker too.

*Proof.* Let $\mathcal A$ be a recording attacker of time $T$ in $G_l^+[O]$. The reduction of Lemma A-Q starts one more private oracle in place of $O$, whose queries cost what $\mathcal A$ paid for them, and measures it once. The rest is the classical work of Lemma A, with each call of $\mathsf V^\circ$ made twice, which $t_X$ allows for. So the reduction is a recording attacker of time $`T+n\,t_X`$. Chain the levels as before. ∎

The assumptions at the bottom must now hold against recording attackers, which asks more than a bound in gates. But such an attacker still evaluates $h$ at most $`T^*`$ times, so the bounds on quantum queries to ideal hashes apply. We take $10Q^3/2^{256}$ for each of CR1 to CR3, as in Lemma D(b), and for FOLD. The other terms that Lemma F has for FOLD are below $2^{-55}$ for $Q\le 2^{64}$, and move no figure. For SIG we take the quantum bound in Section F of [the ladder hypertree](../signing/ladder-hypertree-signatures.md), which grows as $Q^2$ and reaches 1 at $Q=2^{62.4}$.

A counterpart may also spend the time allowed for extraction on quantum queries. So the quantum figures of Section 5, which are values of $Q$, include $`\beta\,(L+1)\,n\,t_X`$ on top of $\beta T$, and this limits the number of parts. Take $L=14$, $\beta=1$ and $t_X=2^{31}$. We [compute](../../code/recursion/tower-theorem/bounds.py) that the bound reaches 1/2 at $T=2^{61.9}$ for up to $2^{21}$ parts, and at $T=2^{61.5}$ for $2^{25}$. With $2^{27}$ parts, extraction alone takes it past 1/2. The events for theft, V3(a) and V6, have $n=1$, and with the term for SIG their figure at $L=14$ is $2^{61.4}$.

The reductions at the bottom also run the core (Section 5). At these budgets the terms for CR1 to CR3 and FOLD [stay](../../code/recursion/tower-theorem/bounds.py) below $2^{-9}$, too little to move those figures, for up to $2^{80.4}$ calls of the core, which is what $2^{62}$ signatures take. The devices' checks of other keys' signatures, at 640 calls each, count among the queries for SIG, and the figure for theft holds for up to $2^{46}$ of them.

The attacker in $G_L$ runs every party outside the core from genesis on (Section 2), so $T$ includes all the honest mining, proving and scanning. That moves no classical figure, but it limits the quantum ones. At the $2^{51}$ mining calls a second that [the quantum tower theorem](../quantum-proofs/tower-quantum-theorem.md) allows for, $2^{61.9}$ is [spent](../../code/recursion/tower-theorem/bounds.py) in about half an hour. Honest proving, by the count there, takes about $2^{28}$ compressions for a part of the largest shape, required or not, and uses up the figure for theft on a history of $2^{33}$ to $2^{34}$ such parts. Scanning, at one call for each output and account, does so after $2^{31.4}$ outputs if $2^{30}$ accounts test them all.

Mining leaves $T$ if the core also mines on the attacker's block templates, up to a cap, as in conditions (c4) and (c5) of the quantum tower theorem. Such a core makes no call in $P_l$, so Lemma A-Q holds, with IH-Q taken for that core. Its calls go to the header hash and the mining puzzle, so with ideal hashes they count at most in the term for CR3, where a cap of $2^{83}$, a century of them, adds about 0.08 to the bound and costs the figures above less than a fifth of a bit.

Longer histories need separate quantum and classical budgets that counterparts respect, a form of Lemma D for both kinds of query, and bounds on SIG and PP under the two budgets. The quantum tower theorem takes this up.

A quantum form of Theorem G is open. Step 3 needs a new argument, since queries in superposition touch the unopened leaves of honest proofs. Theorem T1 of [the page on extraction beside honest proofs](../quantum-proofs/closing-atomic-runs.md) gives such an extractor in the oracle game. What remains is to carry it through the tower and the hybrids.

## 9. Limits

On real chains, Theorems 1 and 2 of [the specification](../systems/registry-specification.md), on supply integrity and spend authority, are proved only in the form of events V1 to V7, one at a time. We never obtain witnesses for the chain that a given attacker built. Nor do we treat completeness, including that of covering stamps, or the wider digests of [profile P2](../../conventions.md#security-bounds).

[The prototype](../../code/systems/registry-specification) implements the tweaks, the registry digest, the fold in layout S, the trees and the levels of Section 1, and [tests them](../../code/systems/registry-specification/payment/tests/tower.rs). Its verifier additionally requires the unused inputs of Merkle nodes to be zero, and therefore accepts fewer proofs than $\mathsf V^\circ$. It obtains $\mathsf{gen}$ from the registry instead of from a stamp's bytes. Correctness of its circuits is Assumption FC.

Our games have validators build every tile, for which they keep a whole era of entries (rule C6). At large scale the design would leave long tiles to outside builders, who prove them correct with *tile certificates* (rule C8). Given witnesses for the certificates, Lemma (tile certificates) in Section 7 of the specification gives (T1) and (T2) outside one more term, with the specification's hash $\mathrm G$ a random oracle. At the generic strength of $h$ that term reaches 1/2 at $2^{84}$ queries, or at $2^{126}$ if $h$ is an oracle too, and then at $2^{72.7}$ for quantum queries. Theorem 0 does not cover that case, and here is a sketch of the extension. Require evidence for certificates as for parts, and make level $j$ of their proofs' family 7 an oracle along with $P_j$. Their folds, in family 8, add a FOLD term, and the specification's hash $\mathrm G$ is an oracle throughout, as in N5.

## 10. Rules that the proofs rely on

1. The tweaks and the digest $\mathsf{reg}$ are those of Section 1, with seeded randomness in family 9.
2. Every proof has first key $\mathsf{reg}$ and public words $[1,X,\mathsf{id},l,0]$. For a wallet proof these are $[1,d,\mathsf{id},0,0]$, where the last three are constants of the circuit. The geometry tells wallet circuits from merge circuits, all accumulators have one format, and $\mathsf{id}=0$ is reserved.
3. The fold has layout S or C. The unused inputs of Merkle nodes need not be zero.
4. A header commits to the evidence and durable sections in separate 32-byte fields (rule C0 of [the specification](../systems/registry-specification.md)). A covering stamp comes with the shape of its $`H_{\mathrm{sn}}`$ tree, and the root of every stamp in its block range is a leaf of that tree that has not been cut away (rule C7).
5. An upgrade (Section 11 of the specification) may change the format of the anchor's data in a statement. While circuits for both formats are registered, they have different $\mathsf{class}$ words, which validators tie to the anchor's height. Otherwise one digest $d$ would belong to two relations.
