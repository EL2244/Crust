# Non-succinct twins of a hash-based proof cycle extract at any depth

[Tachyon](../../01-tachyon.md), the proposed next protocol for Zcash, lets [anyone merge proofs of payments](../../goals.md#r26), and merge the results again, to any depth. Our [recursive design](../systems/recursive-design.md) does this with hashes, by a *cycle* of circuits that verify one another's proofs. To verify a proof, a circuit must compute the hash that drew its challenges. That takes the design out of the random-oracle model, and so it [assumes, as is usual](../../07-recursion.md), that witnesses can be extracted through the recursion. How much of that assumption can we test?

[Chiesa, Guan, Samocha and Yogev](https://eprint.iacr.org/2023/1646) suggest a way. Cut the hashes out of the circuits, send their inputs and outputs along with the proof, and let the verifier check them against the oracle. We call the result a *twin* of the real scheme. Nobody would deploy one, since the lists end privacy, and [we compute](../../code/recursion/proof-cycle-twins-census/light_gates.py) that they take 0.6 MB or more for each payment, beside a proof of 81 kB. But a twin keeps the scheme's way of drawing challenges, its Merkle trees and its way of merging, and it lives in a model where we can prove things about them.

We define four twins of the cycle. That their circuits are correct is a hypothesis throughout. Under it, we show that a classical attacker's oracle queries reveal the witnesses beneath every proof that a twin accepts, all the way down and without rewinding. The error depends on the number of queries alone, whatever the depth. For the real cycle this is evidence, and extraction remains an assumption.

## 1. The idea and the results

### The log is a clock

Take the smallest case, a *parent* proof that verifies one *child* and proves the same statement again. This is how the design rerandomizes a proof. An extractor that opens the parent finds the child, and opens the child to find another proof. Why should this ever end? If a proof could be its own descendant, it could claim anything, with no payment at the bottom.

In a twin, the answer comes from the order of the oracle queries. Keep a *log* of everyone's queries. A proof derives its challenges by a chain of hashes, its *steps*, each of which takes the state that the previous one returned. Date each proof by the moment when its last step enters the log. Barring rare luck, three things then hold.

1. **The parent's witness is fixed at its last step.** The extractor recovers the witness from the Merkle trees in the log. The transcript has absorbed their digests by then, so it is too late to add a leaf.
2. **The hashes in that witness were asked no later.** The witness claims an output for each hash that was cut out of the circuit. An output that has not been asked yet is a guess, and is right with probability at most $2^{-256}$. The twin's verifier checks them all.
3. **One of those hashes takes the child's last state as input.** Nobody can put a digest into a query before the oracle has given it out. So the child's last step came earlier still.

A child is therefore older than its parent. Each move down the recursion goes back in a finite log, so extraction cannot loop, and $Q$ queries leave room for at most $Q$ proofs. Whatever can go wrong is an unlucky answer to some query, which is why we pay once for each query and nothing for depth. [Chakraborty et al.](https://eprint.iacr.org/2025/311) rule out such loops with a new primitive, an adversarial one-way function. Their proof that a random oracle is one (their Theorem 1) has the argument on the order of queries that we use here.

The cycle adds a complication. A parent's circuit does not finish verifying its children. It leaves some claims unchecked, and *folds* them into a single claim that it passes up, to be checked at the very top. So we must also carry the truth of that last claim back down through every fold. The fold helps us too, since it is the part of the circuit that hashes each child's last state.

### What we prove

An accepted proof *unfolds* if the extractor, given the log, finds beneath it a finite acyclic graph of proofs whose witnesses all satisfy their circuits. Fix the circuits before the attacker starts. Assume that their constraints correctly express the verifier, the fold and the statement being proved, whatever function stands in for the hash. This is Hypothesis (F\*) of Section 4. Let all parties together make $Q$ queries, in the model of Section 4. Theorem 1 (Section 6) says that every accepted twin proof unfolds, except with probability

```math
\kappa(Q)<1.01\,Q\epsilon+67\,Q^2\,2^{-256}+2^{-222}.
```

Here $\epsilon=2^{-132}$ bounds the probability that one challenge rescues a cheating prover (Section 3). The whole has the form that we would expect for a single proof, with one term for lucky challenges and one for collisions. It is still below 1/2 at $Q=2^{124}$, not far from the $2^{128}$ queries at which 256-bit digests collide.

Section 7 puts a twin under the ledger, on the further hypothesis (A) that the constraints express the ledger's statements on values, signatures and history. A fixed program then reads the extracted witnesses as steps of the ledger (Lemma 7). In the ledger's games, an attacker who creates value needs the luck that $\kappa$ counts, or else a collision or a preimage of zero for a hash that stayed inside the circuits. The same holds for double spends, if no public coin is deposited twice (Theorem 2). A thief needs one of these or a forged signature, provided that the signing devices compute none of the proof system's hashes and, for a spend approved at a false value, that no public coin is deposited twice (Theorem 3). Where all of BLAKE3 and the hash that starts a key's derivation are oracles, and the devices use the design's signer, with independent uniform 256-bit seeds that enter only that derivation, checks, and replies other than signatures, that use only what that signer's security game shows, at most $2^{30}$ devices and keys and at most $2^{64}$ messages for each key, the forgery has a bound too, and adds about $2^{-152}$ for each query (Corollary 3).

Section 8 lets the attacker see simulated proofs too, as a proof of privacy would. For the simulator's sake most circuits have a *simulation trapdoor*, the technique of [Feige, Lapidot and Shamir](https://doi.org/10.1137/s0097539792230010): a prover who knows a hash preimage of a public constant may claim anything. Nobody generates a secret for it, but whoever found a preimage could forge proofs. The real constant is twice as long as that hash's input, so it almost surely has no preimage at all. The games of Section 8 therefore *plant* a different constant, the hash of a secret that the challenger draws. We want extraction to work as before, except that it may stop at a statement that the simulator proved. Here the four twins part ways.

### Four twins

The twins differ in two choices, and no principle singles out one of them. A *light* twin cuts out only the hashes of the proof system, while a *full* twin cuts out every use of BLAKE3, the ledger's too. A *hashed* twin binds each list to its proof by hashing it into the transcript, while a *committed* twin sends the whole witness, to which the proof already commits. Theorems 1 to 3 hold for all four.

| Twin | What its lists reveal | Follows Chiesa et al. | Theorem 4 |
|---|---|---|---|
| light, hashed | the child proofs | as we adapt them | holds |
| full, hashed | every word that BLAKE3 hashes | as we adapt them | fails |
| light, committed | the whole witness | no | fails |
| full, committed | the whole witness | no | fails |

Theorem 4 gives extraction beside simulated proofs of one circuit, for the trapdoor branch of the real circuits with a planted constant. It needs further hypotheses on hiding, and that the planted constant looks uniform. It fails in three of the twins, provided that their provers are complete, because a simulated proof's list gives the preimage away (Proposition 2). A trapdoor that also asks for a signature on the statement works in all four (Theorem 5). Theorem 6 uses either result to bound the probability that an attacker splices a piece of an honest payment into a different one.

No twin can see a fault in what it cuts out, such as a wrong constraint inside a hash, or an attack that uses a circuit's power to compute its own challenges. Section 9 goes through these blind spots.

There are two supplements. [The census supplement](proof-cycle-twins-census.md) has counts for the real circuits, toy experiments, the proofs of Lemmas 1(b) and 7, and extensions, among them Proposition 1 and Corollary 2. [The supplement on signers](proof-cycle-twins-signers.md) treats a variant of the cycle in which a device approves a payment with a small proof in place of a signature. Under further assumptions on the device and its proof, its Theorem E bounds theft in light twins, and in full twins whose key map is another hash. With BLAKE3 as the key map, a full twin would list such a device's key.

## 2. The recipe and the conjecture

We would like a succinct argument for circuits that query a random oracle, since a verifier is such a circuit. [Barbara, Chiesa and Guan](https://eprint.iacr.org/2024/728) prove that none exists for all such circuits (their Theorems 1 and 2). One can move to a richer oracle, as Chiesa et al. do in their Sections 6.1 and 6.2, and as we do [with a low-degree oracle](low-degree-oracle-pcd.md). Or one can keep the plain random oracle and give up succinctness.

That is the *recipe* in Section 2.3 and Construction 6.8 of Chiesa et al. Start from an argument $`(\mathcal{P}_1,\mathcal{V}_1)`$ in the random-oracle model, for ordinary circuits. To handle a circuit with oracle gates, remove each gate and read its query and answer from a list in the instance. The proof carries the list, and the verifier checks each entry by asking the oracle. Call this argument $`(\mathcal{P}_2,\mathcal{V}_2)`$.

It can prove statements about its own verifier, so it composes recursively, into a scheme $(\mathbb{P},\mathbb{V})$ whose proofs grow with each recursive step. The scheme used in practice, $(\hat{\mathbb{P}},\hat{\mathbb{V}})$, instead composes $`(\mathcal{P}_1,\mathcal{V}_1)`$ with a concrete hash in place of the oracle.

Chiesa et al. bound the knowledge error of the ideal scheme with no factor for the depth or size of the computation (their Theorem 5.2). The bound is the error of $`(\mathcal{P}_2,\mathcal{V}_2)`$ against a larger attacker, which also runs the extractor and makes the computation's own oracle queries for every recursive step. They suggest choosing the parameters of the practical scheme from that bound, and observe that this amounts to a conjecture, "that attacks against $(\hat{\mathbb{P}},\hat{\mathbb{V}})$ are no more effective than attacks against $(\mathbb{P},\mathbb{V})$". More precisely, an attack either reduces to one on the ideal scheme or "exploits the instantiation (and non-black-box use of) the concrete hash function". The attacks on Fiat–Shamir by [Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118), and their extension by [Fenzi](https://eprint.iacr.org/2026/1838), show that a concrete hash can be exploited in some natural protocols.

We cannot simply apply their theorem, because it composes complete verifiers (their Section 4), and our circuits defer part of verification to a fold. So the cycle lies outside their setting, and we prove Theorem 1 directly. Their setting is also meant for knowledge soundness alone. The lists need not preserve zero knowledge (their Remark 2.3), and attackers with signing oracles are a separate matter (their footnote 6).

## 3. The cycle

We recall what we need from [the format page](self-verifying-proof-format.md), which specifies the proofs of the recursive design's 81 kB variant. A *word* has 64 bits, and challenges lie in a field of $2^{192}$ elements. We write $p=2^{-256}$ for the probability of guessing a digest, and $p'=2^{-192}$ for that of guessing a field element.

### Circuits and objects

A witness is a *table* $W$ of $2^b$ blocks, each of 256 words. Every block obeys the same constraints on its bits, which make it one BLAKE3 compression, with a selector and an adder. A *shape* fixes the sizes of a table and its proof. There are four: the *hiding* shape of mergeable proofs, the *closing* shape of the final block proof, and two *wide* shapes for large merges. The format page calls them Pool, Seal, Big and Mid.

A *circuit* is a shape with 32 matrices $M_j$, which wire the blocks together. The table $W$ *satisfies* it at a statement $x$ if the bit constraints hold, eight designated words equal $x$, and the vectors $w_j=M_jW$ meet three fixed relations, one of which is $w_3=0$.

The cycle has sixteen circuits, which we call the *real* circuits. Each has an *id*, a *rank* of at most 3, and up to 64 *slots* for children. A slot is a set of allowed ids, all of one shape. The *registry key*, written key, is a constant that names all sixteen.

One *master table* $\mathsf{M}$ holds all the matrices, except that the closing circuit, which is never a child, keeps its own. A *claim* $(\mathsf{w},v)$ is a table of weights and a value, and it is *true* if $\langle\mathsf{w},\mathsf{M}\rangle=v$.

An *object* is a tuple (id, rank, root, acc, proof). Its *root* (the format page's *output*) is a digest of what it proves. Its *accumulator* acc is a claim that the multilinear extension of $\mathsf{M}$ has a given value at a given point, $\tilde{\mathsf{M}}(\xi)=v$, and it stands for all the claims left unchecked below. The proof's statement is made from the object's *header* $h$, a keyed hash:

```math
h=H_{\mathrm{agg}}(\mathrm{id},\mathrm{rank},\mathrm{key},\mathrm{root},\mathrm{acc}),\qquad x=(1,h,\mathrm{id},\mathrm{rank},0).
```

The verifier that circuits run, $V^{\circ}$, reads no matrix. Where it would need the matrices it takes two *hints* $v_1,v_2$ from the prover. These are the values of two claims, whose weights are fixed by the id, the messages and the challenges. The complete verifier, *Check*, runs outside any circuit. It tests the rank, runs $V^{\circ}$ with true hints, and *decides* acc by evaluating $\mathsf{M}$.

### What a circuit says

No circuit contains the registry key. A table holds it in free words key′, beside a root, an accumulator and an object for each slot. The constraints are meant to say four things about these words.

- **(N1)** The statement $x$ is formed as above under key′, with the circuit's own id and rank.
- **(N2)** Every slot holds a child with an allowed id and a rank no higher than the circuit's. $V^{\circ}$ accepts that child under key′, header included.
- **(N3)** The *fold*, a sumcheck run under key′, leads from three claims for each child (its accumulator, $v_1$ and $v_2$) to acc. For a circuit without slots this is vacuous, and honest provers take a constant true claim.
- **(N4)** The circuit's *application* holds between the children's roots and a digest $d'$. Either root $=d'$ or, in the hiding shape only, the table holds a string $s$ with $\mathsf{F}(s)=\tau$.

The last alternative is the *trapdoor branch*. The function $\mathsf{F}$ is one hash call, from 256 to 512 bits, and the public constant $\tau$ is a SHAKE256 output.

[The applications](self-verifying-proof-relations.md) do the ledger's work. Some check a payment's values or its signatures. Others merge roots, rerandomize a proof, or *cut* a merge by dropping part of it and leaving a digest. In places two parts of a circuit communicate through a tagged hash that both open, and there "holds" means "holds, or the two openings collide".

Three circuits also check a *history proof*, which shows that some nullifiers are absent from the *epoch trees*, the sorted Merkle trees of the values published in past periods of the chain. One does so for a payment, one for a wallet's *cache* of such facts, and one for a *sync service*, which proves them without the wallet's keys. History proofs have [two formats of their own](../short-proofs/recursive-inner-proofs.md), one of them the service's, and leave no claim on $\mathsf{M}$. Each row, or *line*, of their tables is either *dead* (unused) or *live*, and a live row computes TurboSHAKE128 and one BLAKE3 compression. We count a history proof as the child in one more slot, with a statement made of the parent's wires.

### How a proof is hashed

The clock argument depends on exactly which digests each hash takes as input. Write $H_K$ for keyed BLAKE3, whose output comes in blocks numbered 0, 1, and so on.

**Keys.** One use of BLAKE3's derive_key mode gives a tree key and a step key. Its input is the registry key together with (shape, rank) for a proof, or (id, rank) for a fold. Constants $\mathrm{cl}(i)$ are then added, with $`i<32`$ for the tree key and $`i<1024`$ for the step key, so that each height of a tree and each step has a key of its own. Three more keys, agg, fc and fp, are constants.

**Steps.** The state starts as the registry key. Step $n$ hashes the state and at most 124 words under the step key plus $\mathrm{cl}(n)$, and the digest is the new state. Step 1 absorbs $x$. A long message takes several steps, and the challenges that follow it are disjoint words of the output of the last of them.

**Trees.** A proof commits to two or three arrays of columns, its *levels*. Level $l$ has $t_l2^{d_l}$ columns, and the verifier opens $t_l$ of them, one in each range of $2^{d_l}$. A leaf hashes a column with its level and index. A tree node of height $`i<d_l`$ hashes two digests and no index. A wide Merkle root, the *cap*, hashes all $2t_l$ digests of height $d_l-1$, which we call its *pieces*, and a fixed step absorbs the result. The levels of a shape have different $t_l$, so a cap's length tells its level.

**The fold** has a chain of steps of its own. Its first message holds each child's last state, id, rank and hints, with at most 16 states in one step. In the hiding shape the prover also adds secret *pads* $\pi$ to the fold's challenges. It must fix them beforehand, so the first message includes a commitment to them: a matrix $T^{\circ}$ and words $k^{\circ},d^{\circ}$, with an opening $(y^{\circ},s^{\circ})$ such that

```math
d^{\circ}=H_{\mathrm{fc}}(y^{\circ},s^{\circ}),\qquad y^{\circ}+k^{\circ}+T^{\circ}s^{\circ}=H_{\mathrm{fp}}(\pi).
```

### What the first level commits to

Step 2 absorbs the first cap and draws the first challenge. The columns $U_0$ under that cap are meant to encode the table. In the hiding shape the first 64 blocks of the table, called the *zone*, and one more encoded row are random masks, and no matrix of the real circuits reads the zone. Each first-level leaf of that shape also holds a 512-bit salt, whose effect on the column is removed by a matrix sent with the cap.

A cheating prover's columns need not encode any one table. What they fix is a short list $\Lambda_0$, of the tables whose encodings agree with $U_0$ on at least $a_0$ columns, where $a_0$ is a constant of the shape. This list has at most $\mathcal{J}=979$ members.

One later message will serve to tell the members apart. Split $W$ into 64 bit planes, one for each position in a word. The message $\beta$ ($s'$ on the format page) claims the sum of each plane, with a weight $\gamma(u,j)$ on word $j$ of block $u$ that is made from earlier challenges.

### Three facts that we import

Soundness is measured round by round. A *prefix* is all that precedes a round's challenges, with every committed column included. Each prefix has a set of *bad* challenges, which might rescue a cheating prover, and the *density* of that set is its share of all challenges.

**(R1) One proof.** Each prefix has a bad set of density at most $\epsilon=2^{-132}$. Take a transcript that $V^{\circ}$ accepts, with true claims and no bad challenge. A deterministic extractor Ext maps it to a satisfying table in $\Lambda_0$, reading no hint and nothing sent after the last step. This is Theorem 1 of the format page. By its Proposition 1, Ext solves linear systems and interpolates, in fewer than $2^{43.7}$ multiplications and divisions of words.

History proofs have the same property with density $2^{-140}$, by Theorem 1 of [the analysis of the inner proofs](../short-proofs/recursive-inner-proofs.md), which allows for the changes that full twins will make to their constraints.

**(R2) One fold.** Fix the claims and the pads. Each prefix of a fold has a bad set of density at most $191p'$. If no challenge is bad, the fold passes and acc is true, then all the claims that went into it are true. This is Theorem 2 of the format page.

**(R3) The layout of history proofs.** In a history format, each step, column hash and tree node has a *tag*, an output block number above $2^{32}$, which puts it in a class. The classes are ordered, and a hash's input holds at most one digest from each lower class and none from any other. Each class but the last step's has one parent class, and one position in the parent's input. A fixed start string, the statement and a mask on column indices precede all challenges. The two formats share no tag. This is Lemma 2 of the analysis of the inner proofs.

The 132 bits of (R1) rest on the polynomial-multiplier test, in Theorems 1(b) and 3 of [our page on Reed–Solomon multipliers](../short-proofs/reed-solomon-polynomial-multipliers.md), and on Lemmas 2 and 5 of [the page on folded openings](../short-proofs/folded-tower-openings.md). The published bound at half the code's distance, by [Ben-Sasson et al.](https://eprint.iacr.org/2020/654), gives a weaker guarantee for the same protocol: 31 to 43 bits at the last level, depending on the shape (Section 6 of the page on folded openings).

## 4. A game and four twins

We get from the cycle to a twin in two stages. First we cut the hashes out of the circuits, and imagine a judge who checks them by looking at the log. Then we replace the judge by a verifier, to whom the prover must hand the same information.

### The oracle

A *point* is a tuple (mode, key, message, output block). The modes are BLAKE3's three and one more, rec, which will hash the lists. The oracle $O$ gives each point 512 uniform bits, of which the first 256 are the *digest*.

A step's challenges can fill several output blocks, and we want them all drawn at one moment. So we group points into *cells*, and a query for a point returns its whole cell. A step with its output blocks below 1,024 is one cell, and so is a history step with the further blocks from which it draws challenges. Such a cell's digest is the step's. Every other point is a cell by itself. The *log* $\mathcal{L}$ lists the cells that anyone has queried, in order of first query.

The log begins with at most 80 key derivations, for every shape and id at each rank up to 3, and with the queries that give the circuits' constants. The circuits are fixed at that moment. Attackers may compute without limit, make only classical queries, and know nothing of $O$ beyond what is queried.

The registry key, agg, fc, fp and the $\mathrm{cl}(i)$ are fixed distinct strings. The constant $\tau$ is uniform. For full twins any fixed string will do, and for Theorems 1 to 3 in light twins so will one that has no preimage under $\mathsf{F}$. Fewer than $2^{17}$ hash keys are in use, so they are distinct except with probability $`\delta_K<2^{33}p`$. We take them to be distinct, and add $\delta_K$ to the error.

To regard $O$ as a model of BLAKE3 is to assume that its [keyed calls act as a random oracle](../systems/hash-modes.md), even under public keys and when read to 64 bytes. A variant of the recursive design takes plain, unkeyed calls for most uses, and our twins do not model that format.

### Cutting out the hashes

A *gate* is a set of blocks that evaluates BLAKE3 at one point, with the counters, lengths and flags that its mode requires. Its leading blocks may be constant or shared with other gates, but nothing outside the gates may read an inner chaining value.

In a light twin the gates are the *proof hashes*: those of key derivations, headers, pads, folds and verifiers, including the verifiers of history proofs. The other blocks remain *code*, meaning that they go on computing real BLAKE3. So the ledger, the signer and $\mathsf{F}$ never query $O$. In a full twin every block in use belongs to a gate. Hash functions other than BLAKE3 remain code in both.

A *twin circuit* keeps the real circuit's shape, slots and bit constraints. But wherever a constraint read a gate's output, it now reads spare words outside the zone, which the prover fills as it likes. What the gate's blocks compute is ignored. From here on, $\mathsf{M}$, $V^{\circ}$ and objects are those of the twin circuits.

A table's *gate words* are the inputs of each gate, together with 256 or 512 bits of its output. We take that many even where the constraints read fewer, so that an output is always hard to guess. Fixed functions of the id and the gate words arrange them into a sequence of *pairs* (point, output bits), and a pair is *true* if $O$ agrees with it. Every word of a child, apart from its hints, is an input to some gate, so the gate words show the children.

That the twin circuits are correct is our main hypothesis.

**Hypothesis (F\*).** Let $O$ be any function that gives the circuits' constants. If $W$ satisfies a twin circuit and its pairs are true, then $W$ holds words that meet (N1) to (N4), with $O$ in the gates. Every query to $O$ in these computations is one of the pairs, at a position fixed by the id. So the children that the gate words show are those of (N2), with the same challenges and hints. Likewise the live rows of a history table hold with $O$ in the gates.

The outputs of a history table's dead rows are free words. The reader of Section 7 must not rely on them, and Lemma 1 of [the analysis of the inner proofs](../short-proofs/recursive-inner-proofs.md), which it uses, does not.

(F\*) is the counterpart of the format page's Hypothesis (F), which concerns the real circuits and BLAKE3. Every theorem on this page assumes it. The circuits contain $\tau$ and the constants that the first queries give, and the bounds average over these. So (F\*), and (A) of Section 7, are meant for the circuits at every value that these can take.

For a related variant with light gates, Lean derives the part of (F\*) on verifiers, folds and headers, assuming that a check, which runs as compiled code, accepts the circuits (Section 10). We have no circuit files for full twins or for hashed twins. The hypothesis is a soundness condition only, and a circuit that nothing satisfies would meet it. Where a result needs provers for twin circuits to be *complete*, able to prove true statements, that is a separate hypothesis.

### One hash that does not come out whole

Can the real circuits be cut in this way? Part B of [the census supplement](proof-cycle-twins-census.md) measures them. There are enough spare words, and the proof hashes are whole, standard evaluations of BLAKE3. So are all the other hashes, with one exception.

A note's nullifier in epoch $e$ is $\mathrm{BLAKE}3(\mathrm{tag}\Vert mk\Vert 0\Vert e)$, where $mk$ is the note's key. The circuits hand the chaining value $\chi$ after $mk$ to history proofs and caches, which run only the last block. For this *split hash*, full twins give $O$ two more modes, with $\chi=O_1(mk)$ and $nf_e=O_2(\chi,e)$. That departs from the real function. With BLAKE3, a last block run from a chosen $\chi$ can be the very compression that ends another of the ledger's hashes, whereas the model makes the two independent.

Light twins avoid this by leaving the nullifier as code. They also leave as code some keyed hashes that only their lengths separate from proof hashes: $\mathsf{F}$, the signer's PRF, and the 40-byte *links* of the hash chain in the service's format. So a full twin lists every use of BLAKE3, as the recipe does, and a light twin keeps the real nullifier, but none of our twins does both.

### Derivations

What we want from extraction is a *derivation*: a finite acyclic graph of nodes (id, root, data), in which the children fill each node's slots by id and rank, and all applications and history rows hold. A small payment, with one group of four actions (spends or outputs), has three nodes. At the bottom is a history proof, above it the proof that checks that history proof and the payment's values, and on top the proof that adds the signature.

Derivations are what the cycle and its twins have in common. Complete provers can turn a derivation into a twin proof, by proving each node afresh, and when $O$ is BLAKE3 they can also turn it into a real object (Proposition 1 of the census supplement). The bytes of a proof do not carry over from one to the other.

### The game on the log

The *game* keeps the cycle's objects and transcripts, on twin circuits. Check alone now says nothing about the root, since one false pair, the header's, can untie it from the table. So after Check has accepted an object, a *judge* examines it.

1. The judge runs Ext on the transcript that it reads from the log (Section 5). If there is no table, or the table fails its circuit, the judge *concedes*.
2. It queries the table's pairs in order, and *refuses* the object at the first false one.
3. It concedes if the table uses the trapdoor branch.
4. It examines the children in the same way, skipping those that it has already finished.

A refusal means that the judge has caught a lie about a hash. A concession means that extraction has failed, and Theorem 1 will show that this almost never happens. The judge could not usefully examine the real circuits. Their gates output real BLAKE3, which $O$ almost never matches, so except with probability $Qp$ it would pass no object.

Barring the rare events of Section 5, the judge refuses no graph made wholly by complete honest provers. Their $U_0$ is a codeword and $a_0$ exceeds the code's dimension, so the prover's table is the only member of $\Lambda_0$.

### Records

The game is not a proof system, because no verifier can see the log. In a twin the prover supplies a *record* of each proof's gate words. The record must *fit* the proof, or else the prover could use one list in its table and show the verifier another. We have two ways to make it fit.

**Hashed twins** make the record part of the statement. The matrices $M_4,M_5,M_6$ are zero in the real circuits, and we use them to pack the gate words. New constraints say that $w_j=R_j$ for $j=4,5,6$, where $R$ is the public record.

A parent's circuit runs $V^{\circ}$ on this proof, and we do not want it to read all of $R$. So $V^{\circ}$ takes just two values from the object. Step 1 absorbs a digest $\lambda$ after $x$, and a third hint $v_0$, the record's contribution, is added to the verifier's running claim. A parent's gate words include that hint. The record $R$ fits if $O(\mathrm{rec};\mathrm{key},\mathrm{id},R)$ has digest $\lambda$ and

```math
v_0=R\langle y\rangle:=\sum_j\alpha^{6+j}\tilde{R}_j(y).
```

Here $y$ is the vector of challenges at which the proof tests $w_3=0$, and $\alpha$ is the challenge with which it merges its claims into one.

**Committed twins** leave the cycle's objects and transcripts as they are, word for word. A record is a whole table, masks included, with $a_0$ distinct columns and their Merkle paths. It fits if the paths lead from the first cap to leaves with these columns and indices, the columns encode the table, and the message $\beta$ is true of the table. The columns place the table in $\Lambda_0$, and $\beta$ picks it out from the other members.

History proofs have gates only in full twins, one for each live row, and in light twins they need no record or visit. In either full twin, a history proof's gate words include each row's live bit, and its record is bound in the hashed way. The digest $\lambda$ is absorbed before the first tree, $v_0$ is as in the proof of Lemma 1, and the format's name serves as its id, at rank 0. In the game, the outputs of history gates are also the prover's to fill, and there is no record.

Neither binding raises the bound on a round's error.

**Lemma 1 (records).** (R1) holds for twin circuits with the same bounds.

- (a) In hashed twins it holds for every $(x,R)$, with $v_0=R\langle y\rangle$.
- (b) In committed twins, moreover, $\beta$ is true of Ext's table, and every member of $\Lambda_0$ of which $\beta$ is true equals that table outside the zone.

*Proof.* Lemma 2 and Theorem 1 of [the format page](self-verifying-proof-format.md) hold for all matrices $M_j$, and so for twin circuits.

(a) The record $R$ precedes all challenges. The differences $w_j+R_j$ are vectors that should be zero, like $w_3$, and they pass through the same rounds: each challenge in $y$ can turn a nonzero one into zero at only one value. The format uses the powers of $\alpha$ up to 9, so the powers 10 to 12 are free for them, and the round that draws $\alpha$ has density $12\mathcal{J}p'$, far below $\epsilon$. The three matrices join the claim whose value is $v_2$.

In a history proof, constraints that equate a bit with a public bit replace the adders of the BLAKE3 compression, in live and dead rows alike. The first claim gains $v_0$, the weighted sum of $R$. Theorem 1 of the analysis of the inner proofs covers this change.

(b) Two members that differ outside the zone differ in some bit plane, so their weighted sums differ for all but a few challenges. We add those challenges to the bad sets, for every two members, in rounds that have room to spare. Part D of [the census supplement](proof-cycle-twins-census.md) has the count, and shows that $\beta$ is true of Ext's table. ∎

### The twin verifier

A *twin proof* is an object with a finite set of records. The twin verifier TV runs Check and then *visits* the object, as follows.

1. It tests that a record, picked by the prover, fits the object. Merkle paths are tested from the top down.
2. It notes the object's *mark*, which is (id, rank, last state). If it has met that mark before, in this run or in an earlier run that accepted, the visit is over.
3. Otherwise it queries the record's pairs in order, tests that each is true, and visits the children that the gate words show.

TV rejects at the first failure, including a failure to parse. It is worth seeing how little it does. It tests no constraint and no order among the proofs, runs $V^{\circ}$ on no child, and decides no child's accumulator. All of that is still left to the recursion, which is what we want to put to the test.

### How the twins relate to the recipe

The cycle's statements have eight words, while the lists grow with the tree of proofs. So any twin of it must choose who handles the children's lists. Call a twin *nested* if the circuits do so, as Corollary 1 will consider, and *flat* if the verifier does, as here. To reach our hashed twins we adapt the recipe of Section 2 in five ways.

- **(T1)** $`\mathcal{V}_1`$ itself evaluates designated parts of a circuit that read only the instance, and hashes only what its proof then reads. We designate the parts that copy, hash or evaluate the children's lists. The real circuits have no such parts.
- **(T2)** Claims belong to the messages that proofs carry, the fold belongs to the predicate, and the decider belongs to $\mathbb{V}$. This is the arrangement of [Bünz, Chiesa, Mishra and Spooner](https://eprint.iacr.org/2020/499).
- **(T3)** The hash function is BLAKE3 on (mode, key, message, output block). The key is one more input, so keys may be related or chosen.
- **(T4)** In light twins, BLAKE3 outside the proof hashes is a fixed function (compare Section 2.4 of Chiesa et al.), although it shares its compression function with the proof hashes.
- **(T5)** One set of circuits is fixed before $O$, apart from the constants that the first queries supply, and the registry key is a bare string. Definition 3.16 of Chiesa et al. is more generous, and lets the prover name a predicate after making its queries. In the real format the registry key is a BLAKE2b digest of the matrices and the other constants are hash values. Part D of the census supplement explains why such a key is needed when circuits are chosen late.

In outline, the adapted recipe has one circuit for each tree of proofs, all under one key, with the tree's records in the instance. Collecting those records turns any proof that it accepts into a hashed twin proof, without a query.

Committed twins and the game fall outside even the adapted recipe. A committed twin's verifier gets every table. Even for a circuit with no gates, it would reject an accepted transcript whose columns are close to no table.

## 5. Four events

We now make the clock argument exact. There are four ways for an oracle answer to be unlucky. We bound their probability, and show that until one occurs, the log is in good order and the extractor reads from it just what the verifier saw.

### Classes and names

Cells fall into ordered *classes*, according to their mode, key, length and tag and, in BLAKE3's plain mode, their first block. The classes are disjoint, because hashes under keys that a prover can choose have lengths or output blocks that no other class has (part B of the census supplement). Cells in no class play no part in the bound.

When a hash takes a digest as input, the format tells us which class that digest should have come from. We say that the log entry *names* this value in that class, which is always lower than its own. An entry of that class with that digest *matches* the name.

| An entry of this class | names |
|---|---|
| step $n$ of a (shape, rank) | step $n-1$, by its state; at $n=1$, a header by $h$ and a record by $\lambda$; cap $l$, at the step that absorbs it |
| cap $l$ | height $d_l-1$, by its $2t_l$ pieces |
| height $i\ge 1$ | height $i-1$, by both halves of its input (leaves have height 0) |
| fold step $n$ of an (id, rank) | fold step $n-1$; last steps of each rank, by at most 16 states; fc, by $d^{\circ}$; fp, by $y^{\circ}+k^{\circ}+T^{\circ}s^{\circ}$ |
| the history classes | as in (R3); a record, by $\lambda$ |
| leaf, header, record, fc, fp, app | nothing |

The class app exists only in full twins. It holds the ledger's hashes, $O_1$, $O_2$ and $\mathsf{F}$.

A name is *armed* as soon as its entry is in $\mathcal{L}$, and from then on a new match will count as bad luck. There are two delays. The fp name waits until $d^{\circ}$ has a match, which supplies $y^{\circ}$ and $s^{\circ}$. A cap's pieces wait until a step names the cap's digest, so that arming $2t_l$ names takes two queries rather than one. This roughly halves the largest term of the bound.

### Reading a transcript from the log

By following names to their matches, we can rebuild from the log all that a prover had committed to when it asked for a challenge. For a step $z$ we call this its *reading*, $`\mathrm{rd}_{\mathcal{L}}(z)`$.

For a step of a proof, follow the states back to a step 1 that holds the registry key and an $x$ whose id and rank agree with the class. In a hashed twin, also look up $(\mathrm{id},R)$ by $\lambda$. If all this is found and $z$ ends a message, the reading is the prefix made of $x$, $R$, the messages, the earlier challenges and the committed columns. To find column $i$ of level $l$, start from the cap's piece $\lfloor i/2^{d_l-1}\rfloor$ and descend by the bits of $i$, to a leaf that shows $(l,i)$. If a look-up on the way fails, the column is 0.

For a fold step, follow its chain back to the registry key. Then follow each child's state back to a step 1 with that child's id and rank, the $h$ there to a header under the registry key, and $d^{\circ}$ to the pads. These give the fold's claims and pads.

History steps are read in the same way, as in the analysis of the inner proofs. Whenever something other than a column is missing, the reading is undefined.

A *node* is the log entry of a proof's last step. Its *table* is what Ext outputs, given the node's reading and the oracle's answer. These will be the nodes of the extracted graph.

### The events and their probability

Each event is defined at the first query of a cell $z$, with $\mathcal{L}$ the log just before it. To treat the game along with the twins, we count the judge's runs as runs of TV, and its queries as visits.

- **B1, a collision or a late match.** The digest of $z$ equals the digest of an entry in its class, or an armed name in its class.
- **B2, a bad challenge.** The reading $`\mathrm{rd}_{\mathcal{L}}(z)`$ is defined, and the challenges in $z$ are bad for it.
- **B3, a guessed output.** The cell $z$ is a node with a table, and the first pair of that table whose cell is neither $z$ nor in $\mathcal{L}$ is true. Or it is a visit that queries $z$, and the answer passes the visit's test.
- **B4, a special value.** The cell $z$ is in app, and either has digest 0 or is an evaluation of $\mathsf{F}$ that gives $\tau$. In light twins B4 is instead the event that $\tau$ has a preimage under $\mathsf{F}$.

The first case of B3 *fires* when the guessed cell comes to be queried, and the other events fire at once. It is enough to watch a table's first unasked pair, since one false pair already spoils the table. So a table with thousands of pairs gets only one guess.

Let $Q$ bound both the number of entries in classes and the number of runs of TV, up to the first event that fires. Let $t=237$ be the largest $t_l$ of any shape. We define $\kappa(Q)$ as $\delta_K$ plus seven terms, each of which is computed as though all $Q$ queries were spent on it.

| Term | Events | Value |
|---|---|---|
| node proofs | B1 and B2 at steps and trees | $Q\epsilon+\frac{t+1}{4}Q^2p$ |
| fold | B1 and B2 at fold steps, fc and fp; names of last steps | $191Qp'+\frac{17}{4}Q^2p$ |
| history; service | B1 and B2 at the cells of one format | $`Q\,2^{-140}+\frac{1}{2}Q^2p`$ each |
| headers | B1 | $\frac{1}{2}Q^2p$ |
| records and pairs | B1 and B3 | $\frac{1}{2}Q^2p+2Qp$ |
| ledger | B1 at app, and B4 | light: $p$; full: $\frac{1}{2}Q^2p+2Qp$ |

The sum is below $1.01Q\epsilon+67Q^2p+2^{-222}$, the bound of Section 1. The first row supplies 59.5 of the 67, because a wide cap names so many digests.

**Lemma 2 (budget).** Some event fires with probability at most $\kappa(Q)$.

*Proof.* Stop at the first event. Given the past, every cell not yet queried is uniform, and $`\mathrm{rd}_{\mathcal{L}}(z)`$ does not depend on the value of $z$. So at each query B2 has at most the density given by Lemma 1, (R1) or (R2).

A pair or a test fixes at least 256 bits. So B3 has probability at most $p$ at each node, given the node's value, and at most $p$ at the one new cell that a run's visits can reach (Lemma 4). For B4 in light twins, $\mathsf{F}$ takes at most $2^{256}$ of the $2^{512}$ possible values of $\tau$. In full twins a new cell of app has two values to avoid.

At each query B1 has probability $p$ times the number of digests that are *barred*, by an older entry or an armed name. It remains to bound the total of these numbers over any run. In the last four rows of the table, an older entry bars at most one value for a new one, which gives $\frac{1}{2}Q^2$.

For the first two rows, let $m_c$ count the entries of class $c$. The armed caps of level $l$ have distinct digests, each held in a step. So they number at most the mean of $`m_{\mathrm{cap}}`$ and $`m_{\mathrm{step}}`$, and their pieces at most $`t_l(m_{\mathrm{cap}}+m_{\mathrm{step}})`$. A row's total is then at most

```math
\Phi=\sum_cm_c^2/2+\sum\omega_{cc'}m_cm_{c'},
```

where the first sum is over the row's classes, and the second has one term for every two of them that names join. The weight $\omega$ is $t_l$ from cap $l$ to height $d_l-1$, and also from the cap's step to that height. It is 2 between adjacent heights, 16 from fold steps to last steps, and 1 otherwise.

To maximize $\Phi$ we use the argument of [Motzkin and Straus](https://doi.org/10.4153/cjm-1965-053-6). If $c$ and $c'$ are not joined, then $\Phi$ is convex along the line on which $`m_c+m_{c'}`$ is fixed, so moving all their queries to one of the two does not lower it. A maximum therefore sits on a clique of classes.

A clique either has all weights 1, or has two parts with weight 1 inside each and one weight $\omega$ across. The cliques of the second kind lie within two heights; a cap and its step, against a height; or two fold steps, against a last step. If the parts take shares $\theta$ and $1-\theta$ of $Q$, then

```math
\Phi/Q^2=\frac{1}{2}+(\omega-1)\theta(1-\theta)\le\frac{\omega+1}{4}.
```

Taking $\omega=t$ and $\omega=16$ gives the two rows. ∎

### While no event has fired

The next lemma is the clock. Its parts (c), (d) and (b) give the three observations of Section 1, in that order.

**Lemma 3 (order).** While no event has fired, the following hold.

- (a) The digests within a class are distinct.
- (b) An entry that matches a name is older than the entry that armed the name, which for a cap's pieces is a step.
- (c) The reading of $z$ on any later log equals its reading $`\mathrm{rd}_{\mathcal{L}}(z)`$ at the time of its query.
- (d) If all the pairs of a node's table have been queried and are true, then each of their cells is the node itself or is older.

*Proof.* Parts (a) and (b) say that B1 has not fired. The two delays do no harm, since by B1 a cap is older than any step that names it, and an fc entry is older than its fold step.

(c) Each look-up in a reading follows a name of $z$ or of an entry already reached, and caps are reached from steps of the chain. By induction along this walk, all these names are armed once $z$ is in the log. So their matches are older than $z$, and no later entry can supply a missing one.

Part (d) says that B3 has not fired. ∎

A twin proof's lists can be very long, and TV asks the oracle about every pair in them. One might fear that this inflates $Q$. But a true pair is almost always one that somebody has asked already.

**Lemma 4 (who pays).** Up to the first event, a run of TV adds at most $k+1$ entries to the log, where $k$ is the number of cells that Check queries.

*Proof.* A visit tests each cell that it queries against bits that were fixed beforehand, which is why it follows Merkle paths from the top down. So a new cell either fails its test and ends the run, or fires B3. ∎

With $n_V$ runs of TV and $q$ other queries, we can therefore take $Q=q+n_V(k+1)$. [We compute](../../code/recursion/proof-cycle-twins-census/sizes.py) $k=914$ for the hiding shape, 776 for the closing shape, and at most 3,940 for any. The lists cost the verifier time, but their length adds no error.

Last, we connect the log to what a verifier accepts.

**Lemma 5 (read-out).** Suppose that no event has fired. Let the runs below be under the registry key, with ranks at most 3 and all their queries in the log.

- (a) Let $V^{\circ}$ accept an object with true claims and, in a hashed twin, let some record fit it. Then the table of the object's node satisfies its circuit, and has the gate words of any record that fits.
- (b) Let (N2) and (N3) hold, with acc true. Then all the claims that went into the fold are true.

*Proof.* (a) Take the readings on the present log. By Lemma 3(a), the chain that leads back from each of the verifier's steps is the verifier's own. So the prefixes extend one another, with one array of columns for each cap.

The verifier's cap has the digest that its step names. Its path number $j$ enters piece $2j$ or $2j+1$, according to the top bit of the position within its range of columns, and by Lemma 3(a) the reading descends along that same path. So the columns that the verifier opened are those of the reading, and the transcript that we read is accepted.

By Lemma 3(c), each prefix had the same reading when its step was first queried. B2 has not fired, so no challenge is bad. A hashed record that fits is the one in the reading. A committed record's columns are those of $U_0$, by the same argument on paths, so its table is in $\Lambda_0$. Lemma 1 now gives the claim.

History proofs, whether visited or not, go the same way by (R3), as in Theorem 2 of [the analysis of the inner proofs](../short-proofs/recursive-inner-proofs.md), with $R$ looked up by $\lambda$.

(b) By Lemma 3(a), the fold's reading finds the children's own chains and headers, and the pads of this run. So the claims that it reads are the run's. By Lemma 3(c) no challenge is bad, and (R2) applies. ∎

## 6. Unfolding

Extraction starts from an object that Check has accepted, and works down. Nobody runs Check on the children, so we need a property that each parent hands on to them. Call an object *good* if

1. its rank is at most 3, and the cell of its header under the registry key is in the log;
2. $V^{\circ}$ accepts it on logged queries, with true claims; and
3. its accumulator is true.

A history proof is good if it meets (2).

**Lemma 6 (descent).** Suppose that no event has fired. Let the node of a good object have a satisfying table $W$, whose pairs have all been queried and are true. Then $W$ holds the registry key and the object's root and accumulator, the claims that it folds are true, and root $=d'$. Each child is good, and has an older node.

*Proof.* By (F\*), $W$ holds words that meet (N1) to (N4). The header in (N1) is a true pair with digest $h$, so by Lemma 3(a) its cell is the one in (1). Hence key′ is the registry key, and the table's root and accumulator are the object's. That accumulator is true, so by Lemma 5(b) every claim in the fold is true. The table does not use the trapdoor branch, since B4 has not fired.

Now take a child. (N2) gives it (1), and an accepting run of $V^{\circ}$ on logged queries. Its two claims and its accumulator went into the fold, so they are true, and the child is good.

It remains to date the child. The steps of the fold and the hashes of a history proof are pairs of $W$, in other classes than the node's, so by Lemma 3(d) they are older than the node. That settles a history proof. Any other child's last state is named by a step of the fold, so by Lemma 3(b) its node is older still. ∎

A child's last step is itself a pair of $W$, so Lemma 3(d) alone makes the child no younger than its parent. The fold serves to exclude a tie, which would be a proof that is its own child.

Our extractor is deterministic, and reads only the object and the log. It finds the object's node, computes its table, and goes on to the children in that table. The object *unfolds* if this gives a derivation of its id and root in which every node's table satisfies its circuit and has its pairs true and logged, with key′ = key, true claims and no use of the branch.

**Theorem 1 (extraction at any depth).** Assume (R1) to (R3) and (F\*). Let anyone make queries, and start runs of the judge or of TV, at any time. Except with probability $\kappa(Q)$, the following hold at every moment.

- (a) In the game, the judge never concedes and always stops. If it does not refuse the object that it examines, that object unfolds.
- (b) In each of the four twins, every accepted twin proof unfolds.

All the unfoldings together have at most $Q$ nodes, and their tables never change as the log grows.

*Proof.* By Lemma 2 we may suppose that no event has fired. An object that passes Check is good.

(a) At a good object, Lemma 5(a) gives the judge a satisfying table. Either the judge refuses, or the table's pairs are true, and Lemma 6 gives good children with older nodes. Positions in the log fall along every path, so every path ends.

(b) We show that every object visited in an accepting run is good, by induction on the order in which the visits start. If the visit to a good object queries pairs, then by Lemma 5(a) they are those of the node's table. They are true, as the run accepts, so by Lemma 6 the children are good and older. If instead the visit ends at a mark, then by Lemma 3(a) its node is that of an earlier visit, which queried the pairs. In a light twin, a history proof has no pairs and needs no visit, and Lemma 5(a) gives its table.

Nodes are entries in classes, so there are at most $Q$ of them, and by Lemma 3(c) their tables do not change. ∎

The error has no factor for the depth, the size or the number of proofs. Only the extractor's time grows. Each node takes one run of Ext and, [we compute](../../code/recursion/proof-cycle-twins-census/checks/counts.py), fewer than $2^{21}$ look-ups in the log. A [history proof](../short-proofs/recursive-inner-proofs.md) takes fewer than $2^{26}$.

### Three remarks

**We count nodes of a graph.** A proof may take the same child twice, so the tree beneath it can double at every level. The extractor treats each distinct node once, and listing the nodes from youngest to oldest puts every parent before its children. Two proofs of one statement can be different nodes, perhaps with different tables. Indeed, the four events do not stop a header from appearing below itself, which is why TV's marks hold last states rather than headers.

**The attacker may watch the verifier.** The events are defined on one log, which holds the verifiers' queries too. So the attacker may see each verdict and use it. Since TV keeps its marks from run to run, a verdict can depend on what that verifier has accepted before.

**Only the game tests whether extraction ends.** A twin proof is finite by definition. There the theorem adds that it has no loop and at most $Q$ nodes: TV would pass a closed loop of records, but making one takes an event. In the game nothing bounds the descent in advance, and it ends because of B3 and the fold's hashing of last states. That argument uses neither $\lambda$ nor the fact that a table is committed before the first challenge, so it is no evidence for either precaution. Nor does it apply to the real cycle, which has no log, and no judge who may refuse at a false pair.

### Nested twins

In our twins the verifier handles the children's lists. If the circuits handle them instead, the same proof goes through.

**Corollary 1 (nested twins).** Take a finite family of circuits and shapes in this hash format, with hashed records, where the statement $x$ names the circuit. Let a record hold the pairs of all the proofs below it too, let the verifier query them, and let the constraints test what a visit would test. Suppose that (R2), (R3) and (F\*) hold for every member of the family, and that Lemma 1(a) does with round error $`\epsilon^{*}`$. Then Theorem 1(b) holds with $`\epsilon^{*}`$ in place of $\epsilon$, with the family's own $t$ and $k$, and with its own terms for the fold and the keys.

*Proof.* (F\*) now gives, for each child, a record that fits and whose pairs are among the parent's. That is all that the proof needed from a visit. ∎

The cycle's own shapes can hold such a family for a few levels at most. A record would include every child's record twice, once as pairs and once as a hash input, so it would at least double in size with each level. A payment's lists take over $2^{19}$ bytes, and the largest shape has $2^{17}$ blocks, or $2^{28}$ bytes. That leaves room for no more than eight levels above a payment, whereas the cycle puts no bound on depth. On larger shapes, a family has a separate $`\epsilon^{*}`$, and because proofs for larger circuits may be weaker, the flat-twin bound does not transfer to it.

Part D of [the census supplement](proof-cycle-twins-census.md) extends Theorem 1 to a block proof made with another proof system (Corollary 2), and sketches further extensions. Part A shows how the twins treat our format's departures from the standard transform of [Ben-Sasson, Chiesa and Spooner](https://eprint.iacr.org/2016/116).

## 7. Supply integrity and spend authority

Theorem 1 is about tables, and users care about money. [The pruned ledger](../systems/recursive-pruned-ledger.md), our model of the recursive design's rules, has theorems on *supply integrity* (no value is created) and *spend authority* (only approved spends pass). They assume that someone hands over the witnesses behind each accepted proof. If we put a twin under that ledger, the extractor can do so.

### The ledger and its failures

We take one of the ledger's rule sets, without upgrades. Of its four ways to count signers we take the cycle's, called Cy there, in which a hashed *count* of the signatures still needed passes from proof to proof. The ledger's words have 256 bits. A *version* is one instance of a payment, as sent for mining. Its *actions*, which each spend or create a note, come in groups of four, and each group has a value statement and a signature statement.

A validator computes an object's id and root for itself, from the words of the versions that it covers and from an *anchor*, a digest of the chain at a height no greater than the block's. It then runs TV, and applies the ledger's other rules. A challenger runs the validators, and also the *devices*, which hold users' seeds, display payments and sign them. All devices run one firmware, without faults. The attacker plays everyone else: the *hosts* that drive the devices, and all provers, mergers, sync services and miners.

What should count as a win? Two spends of one note, some epochs apart, show unrelated nullifiers, so a double spend need not be visible. We therefore let the attacker write notes out with their keys, as *named notes*. Corollary 4 of [the ledger's games](../systems/hash-signature-ledger-games.md) lists six *failures* that can be recognized from public words, the devices' logs and the data that the attacker names. The first four concern supply integrity, and the last two spend authority. In brief, with (e) as the pruned ledger extends it to shared accounts:

- (a) Named notes with distinct commitments, which all appear mined and unspent, are worth more than the shielded pool holds.
- (b) A word that should be unique, such as a nullifier or a commitment, recurs on the chain.
- (c) Two actions show nullifiers of one named note, perhaps for different epochs. Or two different mined notes, both named, share a nullifier.
- (d) A version that someone is holding is preempted. It is well formed, and named with witnesses for its value statements at anchors of the chain. One of its actions' words is on the chain, though its input notes appear unspent and its transparent input, if any, is unused.
- (e) A note, named with its account's keys, is spent without enough approvals. That is, fewer than max(1, threshold) of the account's *seats*, the positions in its list of keys, are malicious, have had their key stolen or displayed the spend. A display at any value counts, unless the note was mined, when it must give the true value.
- (f) A mined version departs from what a device displayed when it signed that version's digest.

The ledger's proofs start from a finite list of *moves* (its "steps"), each of which acts on earlier outputs. A move pays, pays from a cache, rearranges what is already proved and adds signatures, copies an output, or is one of four operations on caches.

Those proofs rely on a list of hashes, the *ledger hashes*. These are the tagged hashes, and the links of the sync service's hash chains, that are computed in moves, by validators, devices and wallets, or from named data. Full twins add $O_1$ and $O_2$, while in light twins a nullifier's last block, run by itself, does not count. A list of hashes is *clean* if distinct inputs have distinct values and none has the value 0.

When the ledger hashes are clean, Theorem 8 of the pruned ledger rules out (a) to (d). It also needs clean TurboSHAKE128 hashes in history proofs (Lemma 3 of [the page on pruned epochs](../sets/pruned-epoch-nonspend.md)). For (b) to (d) it needs each input from the *transparent pool*, Zcash's public coins, to be used only once.

The pruned ledger's Theorem 9 and Corollary 5 rule out (e) and (f) up to a forgery. Here history, and the single use of transparent inputs, are needed only for the true value in (e). A note's nullifiers are made unique by an input of the payment that created it, and do not depend on its value. So two deposits of one input could make notes with different values and the same nullifiers.

### From tables to moves

The extractor gives tables and the ledger wants moves. (F\*) says that each circuit's application holds, and we now need to know what the applications are made of.

**Hypothesis (A).** In (N4), the words lie at positions fixed by the id, and meet the relation that Section 2 of [the page on the sixteen applications](self-verifying-proof-relations.md) states for that id. In these relations:

- The hashes of anchors, lifts, roots, joins, counts, caches, facts and trails are the ledger's.
- The spend relation consists of the ledger's rules V1 to V7, at the rule set's constants, and of one rule on ports: each spend born before the anchor's epoch picks a port in use, which holds the spend's own $\chi$ and an epoch no later than its birth. Its digest is the ledger's hash of the value statement without the anchor.
- The relation on approvals consists of the rules S1 and S2, and its digest is the ledger's hash of the signature statement. Its policy is the account key that S1 opens, and its message is the ledger's $\mathrm{msg}$, the hash of the statement's transaction digest and the range of S2. A policy is an account key, and a signature check runs the signer's verifier.
- The statement of a history proof consists of the history root in the anchor that the circuit opens, and of the circuit's eight ports, whose flags are bits.

Light twins need this for BLAKE3. Full twins need it for every $O$, with the split hash, and each of these hashes is then one of the table's pairs.

This is a hypothesis on constraints, like (F\*). Its counterpart for the real circuits is (Rw) in [the end-to-end analysis](../systems/recursive-design-end-to-end.md), and Section 8 of [the format page](self-verifying-proof-format.md) describes Lean theorems that derive such facts from a check of the circuits, run as compiled code, on a log on which history and service proofs extract.

**Lemma 7 (the reader).** Assume (F\*) and (A). There is a fixed program, the *reader*, with the following property. Give it an unfolding, and count among the ledger hashes the tagged hashes and links that the tables compute, with $O_1$ and $O_2$ in a full twin, those that give the circuits' constants, and at most one more for each node, which the reader evaluates. If these are clean, the reader outputs a list of moves, one for each node other than a history proof, whose output is that node's root. In these moves, the rule V8 on a spend's history refers to sorted epoch trees and has no cap on the number of reads. Their hashes are ledger hashes, TurboSHAKE128 hashes of live rows and, in light twins, last blocks of nullifiers, which need not be clean. The reader makes one pass over the tables, with one look-up in its list of hashes for each hash that it reads.

Part D of [the census supplement](proof-cycle-twins-census.md) has the proof, which goes through the sixteen applications. The ledger's Theorems 8 and 9 do not use the cap, and hold for these trees (Section 2 of the pruned ledger).

The hashes that stay inside the circuits are real functions, and do have collisions. So from here on the attacker's time is limited. Each reduction is a *machine* that samples $O$ and runs the attacker, the validators, up to $Q$ extractions and the reader. It runs the devices too, unless its aim is to forge. In full twins, the ledger hashes that it evaluates for the reader or on named data are queries to $O$. They enter the log, and $Q$ counts them. Let $`P_{\mathrm{B}}`$ be the probability that the machine outputs a collision or a preimage of 0 among the ledger hashes on BLAKE3, plain or under chosen keys. Let $`P_{\mathrm{TS}}`$ be the same for the TurboSHAKE128 hashes of the epoch trees and of the live rows that the moves use. In full twins the ledger's BLAKE3 is part of the oracle, so $`P_{\mathrm{B}}=0`$, but $`P_{\mathrm{TS}}`$ remains. We put no number on terms of this kind. They are taken at the machine's time, in which each extraction can cost up to $2^{43.7}$ multiplications and divisions.

### Supply integrity

**Theorem 2 (supply integrity).** Assume (A) and the hypotheses of Theorem 1, and for (b) to (d) that each transparent input is used only once. In each twin, the probability that any of the failures (a) to (d) occurs is at most $`\kappa(Q)+P_{\mathrm{B}}+P_{\mathrm{TS}}`$.

*Proof.* Suppose that no event fires, and that the machine finds no collision and no preimage of 0. Then the ledger hashes are clean. In full twins this is because they are all in the log, in the class app, and neither B1 nor B4 has fired. That includes the ledger hashes that give the circuits' constants, which are among the first entries of the log. (In light twins these are values of BLAKE3, which the machine evaluates with the rest.) In full twins a nullifier $nf_e$ fixes $\chi$ and $e$, and $\chi$ fixes $mk$, so the split hash binds its inputs as a whole one would.

Every accepted object unfolds, and Lemma 7 gives a list of moves that outputs its root. That is what the pruned ledger asks of a proof: by its rule N5′, each version must lie under a root that such a list outputs. Its Theorem 8 applies. ∎

Caches and the sync service need no separate argument. Their circuits are ids like any other, and the queries of history provers are in the same log.

### Spend authority

Theft brings in honest parties with secrets, and [Fiore and Nitulescu](https://eprint.iacr.org/2016/112) show that extraction beside a signing oracle cannot be taken for granted. For us the difficulty is that the extractor reads the log, while a forger cannot see the devices' part of it.

In light twins there is no such part, because devices never query $O$. In full twins they do. But the hash and the PRF of [the design's signer](../signing/recursive-hash-signer.md) fall in no class, and for a device's other code we make an assumption. Records may show signatures, which devices give out anyway. By inspection, no witness holds a device's master secret, a seed or a subkey, so no record shows one.

**Theorem 3 (spend authority).** Assume (A) and the hypotheses of Theorem 1. Assume also that devices query no cell of any class but app and, for the true value in (e), that each transparent input is used only once. In each twin, the probability of failure (e) or (f) is at most $`\kappa(Q)+P_{\mathrm{B}}+\mathsf{Adv}`$, plus $`P_{\mathrm{TS}}`$ if (e) includes its clause on the true value.

Here $\mathsf{Adv}$ is the probability that the machine forges in the game of [the pruned ledger](../systems/recursive-pruned-ledger.md). In light twins that game is on the real functions. In full twins it models BLAKE3 as a random function, and the machine makes $q'$ evaluations, one for each cell queried by the parties that it runs.

*Proof.* Theorem 1 holds on the log of all parties, devices included. Apart from the key derivations, its extractor reads no cell that is in app or in no class. So it does not need the devices' queries, and the machine can run it. The machine passes on to the forgery game the queries that devices may share, and samples the other answers itself. If no event fires and the hashes are clean, a failure leaves a forgery in the moves, by the ledger's Theorem 9 and Corollary 5, and the reader hands it to the machine. ∎

A cell in a record counts toward $q'$ even if only a device had queried it before. Still, $q'$ is at most $Q$ plus the number of everyone's queries outside the classes.

To bound $\mathsf{Adv}$, let the devices use [the design's signer](../signing/recursive-hash-signer.md), with keys derived from seeds as in its Section 5. In light twins, with seeds, keys, checks, replies and $\mathsf{id}$ as in Corollary 3 below, the signer's Theorem A′ and Lemma 7′(a) reduce a forged signature to collision, preimage, undetectability, subset-resilience and PRF games on the real functions, under a hypothesis on the number of usable randomizers. In full twins we get a figure.

**Corollary 3 (theft in full twins).** Take a full twin and the hypotheses of Theorem 3. Let there be at most $2^{30}$ devices, with independent uniform 256-bit seeds that enter only the signer's derivation, and at most $2^{30}$ signing keys in all, none of which signs more than $2^{64}$ messages. Let the devices' checks, and their replies other than signatures, use only public keys and values that the derived game of the signer's Section 5 shows. Let the signer's constant $\mathsf{id}$ differ from the ledger's identifier, as that page requires. Model the hash that starts the derivation from a seed as a further random function, and count the attacker's queries to it in $q'$. Then failure (e), with displays at any value, or failure (f) has probability at most

```math
\kappa(Q)+q'\,2^{-151.98}+2^{-193}.
```

*Proof.* Let the machine play the *derived game* of the signer's Section 5. The signer's hash and PRF and the two tagged hashes of the derivation are then restrictions of $O$ to disjoint sets of points, so they are independent random functions, which the game supplies. Apart from signatures, a device's replies are functions of values that the game shows, so the machine makes the devices' checks itself and asks for a signature at each approval. As in Lemma 3 of [the end-to-end analysis](../systems/recursive-design-end-to-end.md), which also shows that forged MACs do not matter here, failure (e) leaves a valid signature in the moves, under a key that is neither corrupted nor stolen, on a message that it never signed. Failure (f) is excluded by Theorem 9(b) of the pruned ledger, without a forgery. The hashes that verify the forged signature are pairs in records, so $q'$ counts them. Theorem B′ and Lemma 7′(b) of the signer's page bound the forgery by $q'(\varepsilon_0+\varepsilon_1+\varepsilon_2)+\varphi$. Here $\varepsilon_0=2^{-226}$, $\varepsilon_1=2^{-176}$, $\varepsilon_2\le 2^{-152}+2^{-158.7}$ and $\varphi=9\cdot 2^{60-257}$. ∎

Nothing in these proofs is simulated, since in these games hosts lose nothing by publishing their records and queries. A device that answers with a proof does have something to lose, and [the supplement on signers](proof-cycle-twins-signers.md) treats that case.

## 8. Beside simulated proofs

A proof of privacy replaces honest wallets' proofs with simulated ones. It must then show that the attacker cannot misuse them, for example by getting an honest payment's commitment mined inside a different payment.

[The page on hiding](../zero-knowledge/proof-cycle-node-hiding.md) runs into this problem for the real cycle. Its Theorem 9 makes proofs of the hiding shape witness indistinguishable for every hash function, given true randomness and hypotheses on the prover's program. Its Theorem 13 goes on to privacy for model wallets, up to terms that it does not evaluate. That takes a uniform $\tau$, further hypotheses, and either of two assumptions. In them, a *release* is a version with its object, as an honest wallet hands it out, and a *handle* is a hash that such a wallet has shown, one of whose arguments is secret.

- **(X)** There is an extractor that reads only the attacker's view, and may stop at released roots.
- **(Y)** Splices are rare. A *splice* is an accepted version that has a handle as an action's word or as its change commitment, and yet differs from each earlier release in more than the anchor.

Can twins support either assumption?

### What records give away

**Proposition 2.** A twin proof above a released object needs that object's records, in the same run of TV or an earlier one. These show all the children and history proofs below it. In full twins they show every word that BLAKE3 hashes, and in committed twins whole tables. In a full or committed twin, suppose that $\tau=\mathsf{F}(s)$, that one release uses the branch, and that provers for twin circuits are complete. Then whoever sees its records can make an accepted twin proof for any root.

*Proof.* TV visits every child. In a full or committed twin a record shows $s$, and with $s$ one can prove any root, as the simulator does in Section 8 of the page on hiding. ∎

So twins do not give (X). Wallets that handed over their records would lose the privacy game at once. The attacker could also build on a child that was never released, whose table may not be in its view. And in any case the conjecture of Section 2 compares attacks, and yields no extractor for a real hash.

We must therefore simulate first, with the real hash, and only then pass to a twin. There we can hope to bound splices, if extraction still works beside simulated proofs. As [Abdolmaleki, Campanelli, Dao and Khoshakhlagh](https://eprint.iacr.org/2025/2037) observe, the extractor must be allowed to stop at a simulated proof, because the attacker can always take one as a child. They prove that simulation extractability passes from an argument to the proof-carrying data built on it, by recursion or with split accumulation. For proofs in the standard transform, with no recursion, [Chiesa and Fenzi](https://eprint.iacr.org/2024/724) extract without rewinding beside proofs that are simulated by programming the oracle (their Section 9.5), as ours will be in the proof of Theorem 4.

Our simulators use the branch in just one circuit $\sigma$, of the hiding shape, with no slots and no history proof. Of the twelve real circuits of that shape, only `null`, which checks signatures, is of this kind. The variant in the supplement on signers lacks it.

We keep the hypotheses of Theorem 1, and take two more from the page on hiding.

- **(Z)** No matrix reads the zone.
- **(C)** Correct computations fill satisfying tables, and provers compute their messages as stated there.

In the rest of this section, (F\*), (A), (Z) and (C) are meant for twin circuits, including the signed ones below, and for all values of the trapdoor's constants. The first two concern single tables, so they also serve unfoldings that stop at $\sigma$. The registry key may be computed from the circuits by code, as the real one is, and so depend on these constants, provided that it differs from the other fixed strings. The log then has the key derivations after the queries that give the constants. Their cells are still new, so $\delta_K$ stands, and no entry names a digest by the registry key.

### The real branch

Proposition 2 spares the light hashed twin, where $\mathsf{F}$ is code and no record lists its input. There we will show that simulated proofs can be imitated without the preimage, by programming the oracle at their leaves. An attacker who then uses the branch must have found the preimage for itself.

We need a few facts from the page on hiding, whose numbering this paragraph follows. An *attempt* is one run of the hiding prover. Its masked messages end in a claim about one masked vector $f_1$, and an unmasked *tail* proves that claim. If the table satisfies the circuit, the claim is true (Lemma 5). Fix challenges that pass four tests. Then the messages up to that claim, $f_1$ and the opened columns are uniform, subject only to the verifier's equations (Theorem 6). Uniform challenges fail the tests with probability below $81p'$ (Proposition 7). Finally, provers whose distributions agree at fixed challenges also agree against any *strategy*, a rule for choosing challenges that does not read the masks (Lemma 2).

**Theorem 4 (the real branch).** Take the light hashed twin, with $`\tau=\mathsf{F}(s^{*})`$ for a uniform $`s^{*}`$. A challenger answers requests for any roots, true or false, with twin proofs of id $\sigma$. It proves on the branch, with one fixed witness for the application and with true randomness, in $n_A$ attempts in all. Leave the unopened first-level leaves of these attempts out of $\mathcal{L}$, but count them in $Q$. Then, except with probability

```math
\kappa(Q)+n_A(Qp^2+81p')+\mathsf{prg},
```

Theorem 1(b) holds with one change: a path may end at a node that shares its step 1, and so its id and root, with an earlier request. Here $\mathsf{prg}$ is the advantage in telling $`\mathsf{F}(s^{*})`$ from uniform, for the machine that runs the sampler below.

*Proof.* Strike B4 from the events, and treat each attempt as atomic.

(1) *Hide the leaves.* Answer each attempt's queries for first-level leaves with fresh digests, kept private, and write the opened ones into $O$ when the proof is released. This can be noticed only if another query hits one of these leaves, either beforehand or while it is unopened. A leaf holds its index and a uniform 512-bit salt. The matrix that is sent with the cap is drawn independently of the salts, and no message reads the salt of an unopened leaf. So a query hits such a leaf with probability at most $p^2$ for each attempt.

(2) *Sample the messages.* The digests are now independent of the masks, so all the other hashing is a strategy. The record holds only the header's pair, which does not involve $`s^{*}`$, and the claim about $f_1$ is still true with $v_0$ added. So consider a *sampler* that is given only $(x,R)$. It sends uniform messages up to the challenge that defines $f_1$. It draws a uniform $f_1$ that meets the claim, whose weights are not all zero, and runs the honest tail. It draws uniform salts and opened columns, except that it solves for their mask row from $f_1$.

At fixed challenges that pass the four tests, the sampler has the prover's distribution. So we may put it in the prover's place, and the two experiments agree until some challenges fail a test. Unless B1 fires, an attempt's challenges are fresh answers of $O$, so this costs $81p'$ for each attempt.

(3) *Extract.* With the sampler in place, enter each digest that it draws in the log as a *blank* leaf, which counts as a query and reads as missing. An older name matches a blank only by B1, and unopened blanks stay blank. So filling in the opened ones changes only the readings of steps that were queried in that attempt. We do not need B2 or B3 at those steps, because a chain through one of them has the attempt's step 1, and there the extractor may stop. Folds read no leaf, and for all other chains Lemmas 2 to 6 stand.

The induction of Theorem 1 therefore runs until some table uses the branch. The machine has then found a preimage of $\tau$ without being given $`s^{*}`$. A uniform $\tau$ has a preimage with probability at most $p$, so with the planted one this happens with probability at most $p+\mathsf{prg}$. The $p$ takes the place of B4's term in $\kappa$. ∎

The real branch is tied to no statement. It does no harm here only because no record lists $`s^{*}`$, and because we could program the leaves.

### A signed branch

A sturdier trapdoor is one whose use on one root is no help with another. [Kosba et al.](https://eprint.iacr.org/2015/1093) get this by having the simulator sign its statement, and we follow them, without their encryption of the witness.

Keep the branch in $\sigma$ alone. Let $\mathsf{F}'$ be the next 256 bits of the output of $\mathsf{F}$, and $\tau'$ a second constant. The *signed branch* asks for a string $s$ with $\mathsf{F}(s)=\tau$, and for a signature on the root under the key $\tau'+\mathsf{F}'(s)$, where the sum is XOR. The key is [masked in this way](../zero-knowledge/proof-cycle-node-completeness.md) so that planted constants still look uniform. B4 covers this branch too, so Theorems 1 to 3 stand.

The real circuits do not have this branch, so Theorem 5 concerns twins of a modified $\sigma$. We take the branch to be wired directly to its signature check. If the two communicate through a hash, as with the signature checks of the real circuits, add $`P_{\mathrm{B}}`$ to the bound below.

**Theorem 5 (the signed branch).** Take any of the four twins. Draw $`s^{*}`$ and a signer's key $`\mathsf{vk}^{*}`$, and put $`\tau=\mathsf{F}(s^{*})`$ and $`\tau'=\mathsf{F}'(s^{*})+\mathsf{vk}^{*}`$. Give the attacker $`s^{*}`$, and signatures on any roots that it asks for. In full twins, assume that this signer queries no cell of any class but app. Then Theorem 1(b) holds with one change: nodes of id $\sigma$ may use the branch, on roots that were signed by the time the object was accepted. The error is at most $`\kappa(Q)+\mathsf{Adv}_1`$, plus in light twins the probability of finding a second preimage of $\tau$. Here $`\mathsf{Adv}_1`$ is the probability that the machine forges under this one key, with $q'$ evaluations in full twins.

*Proof.* Put key generation and the queries on $`s^{*}`$ among the first queries of the log, and let B4 skip them. In light twins, strike B4. A table that uses the branch holds $`s^{*}`$, since any other $s$ would fire B4 or be a second preimage. So it holds a valid signature on its root under $`\mathsf{vk}^{*}`$. As in the proof of Theorem 3, the extractor reads none of the signer's cells, so the machine can run it with a signing oracle in place of the key. It extracts after each accepting run of TV, stops at the first such root that has not been signed, and outputs the forgery. ∎

Here the attacker makes the simulated proofs itself, so no honest party proves and nothing is programmed. There is also no factor for the number of objects.

The signed branch adds no bytes to a proof, and we estimate that it takes one more hash call, or else one more circuit (part D of [the census supplement](proof-cycle-twins-census.md)). It binds only the root, so anyone can still rerandomize, merge and cut simulated proofs, as under Theorem 4.

### Splices

The page on hiding may assume (Y) in its game $`\mathcal{G}_2`$. There the constants are planted, releases are simulated, and wallets hold uniform words and no keys. We let the simulator prove the root on the branch of $\sigma$, and then rerandomize that proof honestly. This is the variant Sim′, for which that page sketches its results.

The honest steps need only the release's public words and anchor, and fillers that the simulator makes itself. Let the root hash the word $y$ with the anchor $a$, and take the relations in Section 2 of [the page on the sixteen applications](self-verifying-proof-relations.md). A step of `rl` opens its child at $a$ and picks $y$ itself twice. It starts its signature check afresh, on a filler policy, and leaves it inactive. It writes $y$ as the join that keeps the left word at every pair, and selects none of its 16 filler groups. A step of `mv` picks $y$ as its first chain, leaves the second at 0, and unwinds nothing. Both output the child's root.

**Theorem 6 (splices).** In $`\mathcal{G}_2`$ with this simulator, put TV in place of Check and show the attacker all records. Assume (A), and that the handles are uniform and independent words, as hypothesis (M3) of the page on hiding says, which the wallets draw without a hash call. Take either the light hashed twin with the real branch and the hypotheses of Theorem 4, or any of the four twins with the signed branch and the hypotheses of Theorem 5. Only the simulator requests proofs or signatures for the branch, and only on the roots of releases. The probability of a splice is at most the error of that theorem, plus

```math
P_{\mathrm{B}}+n_H\epsilon'+n_H^2p.
```

Here $n_H$ is the number of handles, and $\epsilon'$ is the machine's probability of finding a preimage of a uniform word under one of the hashes that give descriptors, actions' words and change commitments. In full twins these are cells of the class app, and $\epsilon'\le Qp$. All the terms that belong to a machine are for one that also runs the wallets and the simulator.

*Proof.* Join the attacker, the wallets and the simulator's honest steps into one party, which is the attacker of Theorem 4 or 5. Its requests are the roots of releases. The handles are independent uniform words, so two of them are equal with probability at most $n_H^2p$. A machine that puts its challenge in the place of one handle runs the game unchanged, so a preimage of some handle has probability at most $n_H\epsilon'$. Outside the errors listed, then, the handles are distinct, no move holds a preimage of one, the ledger hashes are clean, and every accepted object unfolds down to nodes with released roots. Such a root hashes an anchor with a tree of joins over the statements of one release. The simulator computes these hashes from public words, and we count them among the ledger hashes.

Let the reader treat such a node as a move without children that outputs its root. Lemma 9 of [the pruned ledger](../systems/recursive-pruned-ledger.md) says that the word under a root is *true* at its anchor, and that a true value of a listed hash is true by the clause for that hash's tag. Add one clause: the statements under a released root are true at every anchor. On a clean list a value fixes its tag, so the new clause concerns only the tags of value and signature statements. The arguments of a true join are still true, and a true count still has its witness, as Lemma 11(c) there says. The induction on moves has one new case, where the word is a tree of listed joins over true statements. The other cases stand, because the new clause does not read the anchor. A released root is not a cache either, since the tags differ, so the proof of Lemma 7 goes through. None of this asks the hashes of history proofs to be clean.

Going down the joins from the root that the validator computes, each statement of an accepted version therefore either was released or has a move. Each group $j$ has a *descriptor* $A_j$, a commitment to its actions. The move for a value statement opens its group's descriptor and computes the words of its actions and the change commitment (V2 to V6). The move for a signature statement opens the descriptor too (S1). So a statement was released if one of these words is a handle.

One payment may have been released in several versions, which differ in epoch, fee or anchor, and we must exclude a mixture of them. We argue as in the proof of Theorem 13 of the page on hiding. The descriptors of a release are handles. The value statement of group $j$ shows $A_j$ and $`A_{j-1}`$, with indices taken around a ring. Let group $j$ of the accepted version show a handle as an action's word or as the change commitment. Then its value statement was released, so $`A_{j-1}`$ is a handle of the same payment. It is the descriptor of group $j-1$, whose value statement was therefore released too. Going round the ring, all the groups are released groups of one payment, in their order. A value statement also shows whether its group is the first or the last, so the version has the payment's number of groups, with the last in its place. All the descriptors are now handles of that payment, so the signature statements were released as well. They fix the signed digest, which [all versions of a payment share](../systems/hash-signature-ledger.md). The validator puts one epoch into all the value statements, and the payment and the epoch fix the actions' words. Only the last group's statement shows the fee and the change. So the version differs at most in its anchor from the release that its last group came from. ∎

To expect that splices are no likelier in the real cycle is to go beyond the conjecture of Chiesa et al., since the circuits hold planted constants, and a signer or a prover keeps a secret. The theorem also leaves out cloned wallets, delegated proving and stolen secrets.

## 9. Limits and blind spots

What do these theorems say about the real cycle? The conjecture of Section 2 speaks of attacks. A real hash has no log, so the conjecture could never carry Theorem 1 itself across. At most it could carry the bounds on outcomes that show in public data, those of Theorems 2, 3 and 6, which all need (A). Even for those we have had to stretch its setting, as the table shows. So the step to real hashes is a heuristic of our own, with no formal statement, and we give the real cycle no security figure.

| What we use | Needed for | In the setting of Chiesa et al.? |
|---|---|---|
| Flat lists, a fold and a keyed hash, (T1) to (T3) | every result | No |
| Circuits fixed before $O$, (T5) | every result | Ours is narrower than their Definition 3.16 |
| One hash as both oracle and code, (T4); a uniform $\tau$ | light twins | No |
| The split hash | full twins | No |
| Many proofs, three formats and the ledger's failures | Theorem 2 | They bound the knowledge error of one proof |
| Other hashes left as code (TurboSHAKE128) | Theorem 2 | In spirit (their Section 2.4) |
| Honest parties with secrets | Theorems 3 to 6 | No (their footnote 6) |
| Planted constants | Theorems 4 to 6 | No |

Our theorems, like the setting of Chiesa et al., leave out lists that are hidden from the attacker, and queries for single compressions. Part D of [the census supplement](proof-cycle-twins-census.md) sketches the latter.

What Theorem 1 does test is the order of hashing, the classes, the caps, the way that a fold binds its children, and the use of one accumulator to settle every claim. It does not test the constraints or the code of the hash, or show that a prover for the real cycle could supply records. And since records show the children, a verifier that simply ran Check on each of them would get much of the theorem directly.

No twin sees every fault, though in places the two ways of binding a record cover for each other. The next table lists faults that could go unseen, and what else would catch them.

| Possible fault | Unseen by | What sees or excludes it |
|---|---|---|
| A hash's input is committed late, or not at all | the game; hashed twins | Committed twins; [the study of what precedes the first challenge](recursive-build-census.md) |
| The prover picks its table from $\Lambda_0$ late | hashed twins | Committed twins; the game |
| A lucky transcript has columns close to no table | committed twins | Hashed twins; the game |
| A service's link, or $\mathsf{F}$, coincides with a proof hash | light twins | Their modes and lengths |
| The split hash coincides with another hash | full twins | Light twins, which keep the real nullifier |
| An inner chaining value is misused | all | Theorem 3 of [the format page](self-verifying-proof-format.md), at one level only |
| A gate has a wrong constraint, flag or wire, or an uncommitted output | all | Lemma 1 of the format page; part B of the census supplement; the study above |
| A device's hash coincides with a proof hash | all | Theorem 3 here assumes that it does not |
| The registry key is hashed wrongly | all | The check `recAll` of [the machine checks](../systems/recursive-machine-checks.md) recomputes it |
| $\tau$ is picked from many tries | all | Lemma 4(b) of the format page, and the remarks after it |
| A history format changes in constraints that [its start string omits](../short-proofs/recursive-inner-proofs.md) | all | Nothing |

One more blind spot is built into the method. A circuit that computes the hash of its own challenges is what the attack of [Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118) exploits, and it is exactly what a twin cuts out.

They suggest making the circuits too weak to compute the hash, for instance by committing to intermediate values so that the depth falls. The real circuits do compute the hash, but [they commit to every wire of it](recursive-build-census.md). The statement and the first cap precede all challenges, and every wire of a hash call is an XOR of committed bits. Lean proves as much, given that a check, run as compiled code, accepts the circuits and that no digest is used before it is computed (`Gt.first`, Theorem D of [the machine checks](../systems/recursive-machine-checks.md)). But that is a fact about structure, and the authors leave open whether such countermeasures are secure. History proofs, on which supply integrity rests, also compute their challenges' hash in their constraints, and they leave the rounds of TurboSHAKE's permutation uncommitted.

## 10. Toys, Lean and related work

### Toys

Have we overlooked a fifth event? Part C of [the census supplement](proof-cycle-twins-census.md) looks for one in small models of the twins and the game, where short digests or an oracle programmed by the attacker make cheating common. Every successful cheat came with one of the four events, or with a collision in a hash left as code. Some of the toys use a variant of B3 that watches for guesses earlier, which part D describes.

### Lean

[The Lean proofs](../../lean/recursion/proof-cycle-twins/) come in two developments, and their README gives the Lean name of each result.

The first is an abstract model in which one oracle is sampled lazily and both TV and the judge are programs. It has proofs of Lemmas 2 to 6, for a variant of B3, and of Theorem 1 with the terms of Section 5, for uninterrupted runs. Except in Lemma 3 and Corollary 1, history proofs are included. It assumes (R1) together with Lemma 1, (R2), (R3), (F\*) and, for the ledger, what Lemma 7 concludes. Evaluated at our parameters, its terms reproduce the bound of Section 1. The model's judge works under a depth bound computed from the size of the log, and reaching the bound is scored as a concession. No system shown to meet the hypotheses of Theorem 1 together is more than a toy, and none is succinct. The games can provably be lost: by a toy with an unsound fold, and by the judge when it starts from a log with a repeated digest. We have checked by inspection that our formats fit the model.

Theorems 2, 3, 5 and 6 appear there as union bounds over named machines, whose terms get no value because the model does not count time. The ledger's theorems are hypotheses too, except that Theorems 2 and 3 for light twins, and Theorem 6 for the light hashed twin, are composed with the pruned ledger's own Lean model, with a single hash and with forgery as an outcome, measured against the approvals and lost keys that the attacker's output reports. Because that model has the base ledger's binary epoch trees and its cap on reads, these theorems assume the conclusion that Lemma 7 would reach for circuits built that way rather than for the cycle's. Theorem 4 assumes stage (2) of its proof, counts in $Q$ everything that TV might query, and omits the count of nodes.

The second development takes as its object the circuit files of the 81 kB variant, under a variation on our game. Its gates are light and its error terms larger: those for collisions at sixteen circuits come to $3{,}603\,Q^2p$ (`endGates`). Key derivations go untested, and the top may hold no wide object. Nor is the trapdoor branch closed: a table may use it, and this judge does not concede at that point. The development assumes that a mechanical check accepts sixteen twin circuits, circuits that match the real ones except in where the outputs of proof hashes are read. [A program](../../lean/recursion/proof-cycle-twins/circuit-files/tools) builds such twins out of the files of [our circuits](../../code/shared/recursive-proof). The check [returns true](../../code/recursion/proof-cycle-twins-census/twin_files.out) on them, and each of seven planted faults makes at least one part of the check fail. The check runs as compiled code, so anything the theorems say about these files trusts Lean's compiler and the program that reads the files, not only the kernel.

Under it, at any depth and except with a probability that depends on the total number of queries, each accepted run names one table, which satisfies its circuit. If that table's listed hashes are true and logged, its children are accepted and lie below it in a well-founded order. So where this holds all the way down, the descent ends (`endCode`). When the verifiers of history proofs have gates too, those proofs decode, though this statement ties their tables to no root (`endGates`). So this judge never concedes, but it halts at a pair that was never queried (`endJudge`). There is also a form for a verifier that is handed all the tables, without history proofs. Like the judge, that verifier lies outside the recipe, even as Section 4 adapts it.

Assuming a further check, which these files [pass in the same way](../../code/recursion/proof-cycle-twins-census/twin_files.out), `endLedger` goes on to the ledger. It takes an accepted chain of a test network under one rule set, from an empty start, with the design's own transparent pool, constant issuance and devices that follow their rules. If the hashes listed in every table below a block proof are true and logged, then except with the same probability the tables give the ledger's safety, or a forgery, or a collision or preimage of 0 for a hash left as code, or a preimage of $\tau$. Lean bounds none of those other outcomes, and has no timed program that finds them, so this falls short of Theorems 2 and 3. No proof on this page uses the second development.

### Related work

The closest work is that of [Chiesa et al.](https://eprint.iacr.org/2023/1646), whose Theorem 5.2 shows that recursion adds essentially nothing to the knowledge error of an argument for circuits with oracle gates, when extraction needs no rewinding. [Barbara, Chiesa and Guan](https://eprint.iacr.org/2024/728) point out that the recipe, which gives up succinctness, is consistent with their impossibility result. In these notes, Theorem 4 of [the page on a low-degree oracle](low-degree-oracle-pcd.md) resembles our Theorem 1, in that richer model, and Appendix H of [the standard-parts design](../systems/standard-parts-design.md) has similar lemmas for a single level of proof.

Others reach unbounded depth by different routes. [Campanelli, Fiore and Pancholi](https://eprint.iacr.org/2025/2086) build incrementally verifiable computation from proofs analyzed in the algebraic group model. [Brakerski, Farber Brodsky, Paneth and Solomon](https://eprint.iacr.org/2026/678) merge proofs for languages that a trapdoor can decide, from LWE or from obfuscation.

At a fixed depth one can say more about a real scheme. [Bünz, Chiesa, Mishra and Spooner](https://eprint.iacr.org/2020/499) prove that recursion with a fold is secure at constant depth, assuming that the proof and the fold are secure with a concrete hash (their Theorem 5.2). Also at bounded depth, [Paslis, Ràfols and Zacharakis](https://eprint.iacr.org/2026/538) accumulate the checks on a circuit's matrices and settle them with one evaluation at the end, much as the cycle's fold does.

Our [tower design](../systems/tower-design-end-to-end.md), which stacks four fixed levels of proof, takes one heuristic step for each level. But for supply integrity against classical attackers, with cost counted in queries, those steps nearly restate the conclusion, as Appendix A of [the page on the graded tower](../short-proofs/graded-tower-seal.md) shows under three assumptions. None of these arguments reaches our cycle, with its unbounded depth and its real hash, and there we still have to assume extraction.
