# A one-layer block proof cuts nineteen uses of the random-oracle heuristic to two

In [the sealed-cell design](sealed-cell-design.md), wallets prove value and spend authority separately, and their proofs are merged through a *tower*, a fixed stack of recursive proofs. Each level's circuit computes BLAKE3 to verify the level below, so no single random-oracle model covers the tower. Instead we treat one level's hash as an oracle, extract, make the hash concrete again, and repeat. Arguing that no value is created, which we call *supply integrity*, takes 19 such uses of the random-oracle heuristic.

The tower can be replaced by a *one-layer seal*, or *seal* for short: a non-recursive proof, made by a block prover, that the BLAKE3 verifier accepts all the wallet proofs in a list. The seal's own hash is SHA-256, which no circuit computes. What can we then prove about the ledger?

We model SHA-256's compression function as random, and suppose that the seal's rounds are sound, its circuits correct, and its hash inputs and lists as Sections 1 and 3 require. Then an attack on the ledger with seals gives an attack on a ledger with no aggregation at all (Theorem 1). The wallet proofs may use any hash that is not built on that function, and every block prover may be malicious. The reduction's error reaches 1 at $2^{127.9}$ classical queries. For quantum queries the figure is $2^{65.4}$, in a model that lets the reduction record them for free.

The proof needs no indifferentiability step, because it extracts directly from the calls to the compression function. Barring a collision, a digest leads back through its chaining values to at most one string, whose tag says what part of a seal it is. Following those digests in turn rebuilds the whole proof. A label in the last block of each Merkle node then sharpens the constant in the bound.

A second use of the heuristic, for the wallet proofs, gives supply integrity 127.2 classical bits, against 125.6 with the tower, if the heuristic loses nothing and the circuits are correct. Throughout this page, bits are $\log_2$ of the work at which a bound reaches 1. Work is counted in compressions, so a long input is charged by its blocks. For BLAKE3 that charge is a further heuristic, and a coarser count without it gives 123.9 bits with the seal and 121.8 with the tower (Section 5).

## 1. The seal and its hash inputs

A transaction has one value proof P for each of its *cells*, which spend two notes and create two. It also has one authority proof Au. The statements of these proofs are digests called *facts*: $d$ for a cell, and $b$ for the transaction. References of the form A.2 or B.5 are to the sealed-cell design's appendices.

The seal is specified in Appendix F of [the standard-parts design](standard-parts-design.md), to which F.1 to F.6 refer. It has two *lanes*, lane 0 for value proofs and lane 1 for authority proofs. Each *slot* of a lane holds one wallet proof, and the slots that the seal vouches for are *live*. A lane's *program* is its wallet-proof verifier $V_0$, with the real BLAKE3, compiled into constraints. A *format* fixes the numbers of slots and the other parameters.

Write $G$ for standard SHA-256, and $g(\mathrm{cv},m)$ for its compression of a chaining value and a block. We require that $G$ appear in no circuit and no shielded consensus rule. Checksums apart, it also appears in no shielded operation of a *device*, which holds a user's keys and approves payments.

The seal hashes the columns of its codewords and the Merkle nodes above them. In each round it also *absorbs* the prover's message and the previous transcript state $\mathrm{st}'$ into a state $\mathrm{st}$, from which it *squeezes* a challenge. These strings obey five rules.

- **y1.** A string starts with a tag in the clear: the network, the consensus branch, the format, the kind of string, the level (which of the seal's trees), and perhaps a salt. The tag and the round fix where the string holds digests. Squeezes apart, the strings of one seal differ in their tags only by kind and level. Strings that describe programs are tagged too.
- **y2.** Columns and nodes end in a block that holds a *label*: index, level and height. The digests in one string, other than $\mathrm{st}'$, name children of distinct labels or lengths.
- **y3.** A squeeze is one block $(\mathrm{st},\mathrm{nonce},\mathrm{round},j)$ after a tag that is constant for the network, where $j$ numbers the blocks of output, up to a bound common to all formats. We write $k$ for the chaining value after that tag.
- **y4.** Absorbs hold the round number. The formats form a finite list, fixed independently of $g$, and their tags are tested to differ outside the kind, the level and the salt.
- **y5.** The slots' facts, their counts and the bits that mark them live are absorbed in the clear, before any challenge that tests them. A slot's bit is 1 exactly when its index is below its lane's count and its fact is not the zero digest (F.1). Facts $d$ go in lane 0 and facts $b$ in lane 1, under a format of the transactions' consensus branch.

The final blocks in y2 and y3 include SHA-256's padding, so their fields take at most 55 bytes.

## 2. Games and assumptions

Mining and transparent scripts also use SHA-2, so we keep them out of the games. The *core ledger* has blocks under opaque names that fix their ancestors, and the transactions in them. It enforces the rules on validity windows, effects, the pool's balance and repeated nullifiers (C2, C4 and C5 of A.4, XB1 of B.1), and the value limits of A.2. It has no headers, proof of work, block size caps or scripts.

The games instead cap two counts over all that the attacker outputs. One is the number of seals, later ones for ranges of blocks included, and it bounds the work of extraction in Theorem 1. The other is the number of cells, as in B.4, and it bounds that work in Section 5. Our figures set both caps at the counts for the loads below.

The challenger runs only the honest devices. It is classical, never calls $g$, is shown no proofs during the run and limits the attacker's requests, as in (c1) to (c4) of [the quantum tower theorem](../quantum-proofs/tower-quantum-theorem.md). The attacker holds all transparent keys, since their signing may call SHA-2. At the end it outputs ledgers, openings of notes, and *evidence* for some of the facts. It wins if the evidence is valid and an *end event* holds. End events read the ledgers, the openings and the challenger's record of the devices' calls at the end of the run, which includes their approvals. They do not read the evidence.

For supply integrity, the end events are a hash collision (Col) and the event S′ of B.2, in which, for example, opened and unspent notes are worth more than the pool. Every fact $d$ needs evidence. For spend authority, the end events are the violations of statements A, B, G, H(a, b), P, M(a, b, e), R(a) and T of B.3, such as a spend without approval, for honest accounts without transparent keys. Only the facts of at most two named transactions need evidence.

The two games differ in what counts as evidence.

- In **FLAT** it is a wallet proof that is accepted by $V_0$ or by Check, the validators' test for unsealed proofs.
- In **SEAL** it may also be a live slot of an accepted seal, made for one block or later for a range of blocks. We write $\mathrm{SEAL}^g$ for the game in which $g$ is a random function, and SEAL[SHA-256] for the real one.

**Lemma 0 (from a real chain to the game).** Suppose that a validator accepts a chain, having checked a wallet proof or a live slot for every fact, in a run that keeps within the games' caps and limits. If an end event holds on that chain when the run stops, we obtain a collision in the hashes of headers, of transaction ids or of their tree, or a win of SEAL[SHA-256] by an attacker that also does the honest parties' work.

*Proof.* This is the argument of Lemma 0 of the quantum tower theorem. The attacker runs the honest wallets, block provers, miners and validators itself, and outputs the chain with the evidence that was accepted. It also computes and tests the devices' checksums, which are functions of what passes between host and device. The core ledger's rules are among the real ones. Without a collision, a header's hash fixes the block's transactions and its ancestors. ∎

So honest work is charged to the attacker. Fifty years at 1, 100 or 50,000 transactions per second make about $n=2^{31}$, $2^{37}$ or $2^{46}$ cells. We allow $2^{28}$ steps of honest work for each. [That is 1.7 seconds](../../code/systems/seal-oracle-steps/budgets.py) of a core that does nothing but hash, and proving, relaying and sealing a payment take under a second by the costs of the standard-parts design. At the highest load this comes to $2^{74}$ steps, and counting that many as quantum queries would make our bound vacuous. We therefore keep two budgets. Mining and wallets' scans come on top, and Section 5 shows how little even $2^{84}$ classical steps change.

**Class X.** An attacker in $X(T,C,\mathrm{nb})$ takes $T$ quantum steps and $C$ classical ones, where a hash call costs one step for each block of its input. It also has $\mathrm{nb}$ *banks*, which are private random functions. It may close a bank once, and then receives the log of its classical calls and a measured record of the quantum ones. That record is the database of [Zhandry's compressed oracle](https://eprint.iacr.org/2018/276), the quantum counterpart of a list of queries. Section 2 of the quantum tower theorem has the full definition.

The heuristic that we apply to the seal is the following.

**Lift($g$).** For every attack on SEAL[SHA-256] that someone can exhibit, there is one with the same budget that does as well in $\mathrm{SEAL}^g$.

We also need the seal's underlying interactive proof to work.

**Assumption H1.** Both of the following hold for every listed format.

- **(a) Sound rounds.** Let the prover's oracles be partial, with the verifier rejecting if it reads an absent position. Each prefix of a transcript has a set of bad challenges, as in Definition 2 of [the seal for many blocks](../recursion/flat-block-seal.md). In each round, a uniform squeeze passes the grinding test and is bad with probability at most $\varepsilon$. From every accepted transcript with no bad challenge, an efficient extractor outputs a table in which each live slot satisfies all the constraints of its lane's program on its statement, including those on BLAKE3 calls and hinted matrix values.
- **(b) Correct circuits.** If a slot satisfies all these constraints on a statement, then $V_0$ accepts, on that statement, the wallet proof read from the slot. Conversely, every proof that $V_0$ accepts extends efficiently to such a slot.

Theorem S of F.2 proves part (a), on its hypotheses about the form of the programs, from [our lemmas on sampling and folding](../recursion/sampling-folding-encoding-lemmas.md). Authority proofs that check ML-DSA signatures also need Lemma ACC2 of F.3. The formats of F.1 have $\varepsilon=2^{-132}$, which we use unless we say otherwise. Part (b) is the assumption H2 of F.2, and F.6 has a test for it. Soundness needs only its first half.

## 3. Extraction from compression calls

An extractor rebuilds a Merkle tree from the root down, by looking up each digest among the hash calls that it has seen. The danger is a gap that is filled late. A prover can hash a node whose children are made-up digests, learn the challenges, and only then search for convenient strings with those digests.

How many gaps can one new call aim at? If children could appear anywhere, it could hit any digest in any earlier string. But by y2, the call's own block carries a label. A call labeled as a left child cannot fill the gap for a right child, and each earlier string offers it at most one gap.

To make this exact, let a *database* $D$ be a set of inputs to $g$ with their outputs. The calls with $\mathrm{cv}=k$ that differ only in $j$ form one *squeeze entry*. We treat it as a single input whose value lists all its blocks, and its *output* is that of block 1. A query for one block is then a query for the whole value: a classical one draws and logs all the blocks, and a quantum one holds the other output registers in uniform superposition. Every other call is an *ordinary entry*. This includes a call with $\mathrm{cv}=k$ whose block does not have the form in y3. Such an entry is never closed in the sense below.

The calls that compute $k$ and the programs' digests are made first, and count as classical queries. The calls on the other tags are queries like any others, since the prover picks the salt. The event CL says that two entries have the same output, or that an output is SHA-256's initial value IV.

From an ordinary entry we can step back to the entry whose output is its chaining value, provided that this entry is unique and ordinary. An entry is *closed* if these steps reach IV in the number of blocks that its length field states, and the string so obtained parses.

The *walk* from a squeeze entry resolves the digests that it meets, starting with $\mathrm{st}$. It gives a digest the only entry with that output, if that entry is closed and has the expected tag, label and length. For $\mathrm{st}'$ it expects a squeeze entry of the previous round instead. An absorb must hold the round of the squeeze that names it. The first absorb that the walk meets may have the tag of any listed format, with any salt. All later columns, nodes and absorbs must repeat that tag but for kind and level. A walk that reaches round 1 defines a prefix of a transcript, with unresolved columns absent. The event Bad says that CL holds, or that some squeeze entry passes the grinding test and is bad for its prefix.

**Lemma M (a new call rarely changes the past).** For every input $x$ outside $D$ there is a set $L_1$ of at most $2|D|+1$ values such that adding $x$, with an output outside $L_1$, changes neither CL nor any walk, including the walk from $x$. Given H1(a), if $D$ holds the verifier's calls and is not in Bad, then extraction succeeds for every accepted seal.

*Proof.* Put in $L_1$ all the outputs in $D$, the value IV, and at most one more value for each entry.

- If the entry's chaining value is neither an output nor IV, take that value. Such an entry is neither a squeeze nor closed.
- For a squeeze entry, take its $\mathrm{st}$.
- For a closed entry, take its $\mathrm{st}'$ if $x$ is a squeeze. Otherwise take the digest whose expected label and length fit the block of $x$. By y2 there is at most one.

With an output outside $L_1$, unique outputs stay unique, no old entry changes between closed and not closed, and none names the new output in a place where $x$ fits. The walk from a squeeze $x$ meets only squeezes of earlier rounds, so it does not use $x$ either.

Now let $D$ be outside Bad, and take a column, node or absorb that the verifier hashes. Suppose that $k$ were one of its inner chaining values. Stepping back along both chains would show that the string starts with the squeeze tag, which it does not, or that CL holds. So all its calls are ordinary, and its last call is closed. The walk from each of the verifier's squeezes therefore gives the verifier's transcript up to that round, as in Theorem 2 of the seal for many blocks. No challenge is bad, and H1(a) applies. ∎

It remains to bound the probability of Bad. Put $p=2^{-256}$. At our parameters, the quantum bound below is close to $2T^2\varepsilon$ when $T$ is near $2^{64}$ and the classical queries are those of honest parties.

**Lemma H (two budgets).** Given H1(a), after $T$ quantum and $C$ classical queries to $g$, in a classically chosen order, the database is in Bad with probability at most $\mathrm{Er}(T,C)$. Here $\mathrm{Er}(0,C)=C\varepsilon+C^2p$. For $T>0$ put

```math
q=(2T+2C+1)p,\qquad \delta=\varepsilon+q,\qquad e=\sqrt{C\varepsilon},\qquad s=\sqrt{qCT},
```

```math
u=T\sqrt{\max(2\delta+4\delta^2,\,3q)},\qquad u'=T\sqrt{3q}.
```

Then $\mathrm{Er}(T,C)=a^2$, where $a$ is the largest solution of

```math
a=u+e+\sqrt{5e^2+(e+\sqrt{w})^2+2e(u+u')},\qquad w=Cq+s\min(2,6a).
```

*Proof.* Classically, Lemma M shows that query number $i$ enters Bad with probability at most $\varepsilon+(2i-1)p$, and we sum over $i$.

For $T>0$ we follow the proof of Lemma 3(b) of the quantum tower theorem, which logs classical queries and keeps the other entries in superposition. It needs only what Lemma M gives. Once an input $x$ and the other entries are fixed, Bad is a set of values at $x$. Either it lies within the union of $L_1$ and the bad challenges, and so has density at most $\delta$, or its complement lies within $L_1$, of density at most $q$.

Let $\beta^2$ be the largest probability of Bad at any point of the run. Let $\Delta$ be the sum of that proof's bounds on what each classical query adds to this probability, and write $\alpha=u+\sqrt{\Delta}$. We sharpen three steps.

(i) Parts (c) and (b) of Lemma 7 of the seal for many blocks cover the two forms of Bad. They show that a quantum query raises its amplitude by at most $u/T$. Hence $\beta\le\alpha$.

(ii) Consider the event that Bad holds through CL or through a logged squeeze. A quantum query changes it only through $L_1$, so together they lower its probability by at most $2\beta u'$.

(iii) A new classical query at $x$ meets a part $\psi_0$ of the state in which $x$ has no entry, and a part $\psi_1$ in which it has one. The relevant outputs $L\subseteq L_1$ give a cross term $`2\sqrt{q}\,\Vert\psi_0\Vert\,\Vert L\psi_1\Vert`$. Over the run, the squares of these two norms sum to at most $C$ and $T$, so the cross terms total at most $2s$.

They also total at most $6s\alpha$, because one of the two vectors lies in Bad. Where it is $\psi_0$, the first sum is at most $C\beta^2$, which gives $2s\beta$. Where it is $L\psi_1$, take as a potential the expectation of Bad's indicator times the number of unlogged entries. Logging $x$ removes $\Vert L\psi_1\Vert^2$ from this potential. A quantum query adds at most $\beta^2$ through its new entry, and at most $T(2\beta u/T+u^2/T^2)$ through the growth of Bad, so that all of them add at most $T(\beta+u)^2$. Classical ones add at most $T\Delta$. Adding square roots, the second sum is at most $T(\beta+\alpha)^2$, which gives $2s(\beta+\alpha)$. With the square terms $Cq$, the set $L_1$ contributes at most $w$, which from here on we evaluate at $\alpha$.

Let $\Gamma$ be the total weight with which classical queries find a bad challenge already in the database. The closing inequalities of that proof now read

```math
\sqrt{\Gamma}\le 2e+\beta+u'+\sqrt{w},\qquad \Delta\le e^2+2e\sqrt{\Gamma}+w.
```

Substitute $\beta\le u+\sqrt{\Delta}$ and solve for $\sqrt{\Delta}$. This bounds $\alpha$ by the right side of the lemma's equation, evaluated at $\alpha$. That side is nondecreasing and bounded, so $\alpha\le a$. ∎

[We compute](../../code/systems/seal-oracle-steps/README.md) that Er gives 127.9 classical bits, and 65.4 quantum bits beside $2^{74}$ classical queries. It reaches 1/2 half a bit sooner, at 127.4 and 64.9. Lowering $\varepsilon$ to $2^{-136}$ adds two quantum bits, for 67.4. Classical queries are cheap but not free: beside $2^{64}$ quantum queries, the bound is vacuous from $2^{93.2}$ classical ones.

Reading a string back from its digest through the compression calls is what [Dodis, Ristenpart and Shrimpton](https://eprint.iacr.org/2009/177) call *preimage awareness*. They prove it for Merkle–Damgård hashing with length padding, over a random or a Davies–Meyer compression function. They also show that Merkle–Damgård hashing acts as a random oracle on public inputs, and that a preimage-aware hash followed by an independent fixed-length oracle is indifferentiable from a random oracle. That composition is the shape of an absorb and its squeeze. Their results are for classical attackers. Lemma M adds the labels, one function for both steps, and a form that serves quantum queries.

With an ideal whole hash, [Chiesa, Manohar and Spooner](https://eprint.iacr.org/2019/834) prove quantum security from sound rounds, and [Don, Fehr, Majenz and Schaffner](https://eprint.iacr.org/2022/270) extract from Merkle trees. Lemma H keeps, in addition, a log of the classical queries. [Hamoudi, Liu and Sinha](https://eprint.iacr.org/2024/360) bound search and collisions with such a log beside a compressed oracle, and [Hülsing, Kudinov and Majenz](https://eprint.iacr.org/2025/633) extend their framework. [Chiesa, Di, Hu and Zheng](https://eprint.iacr.org/2025/2166) prove a general extraction theorem for their own compiler, with an ideal whole hash and all queries counted as quantum. [We evaluate its leading term](../short-proofs/ligero-polynomial-challenges.md#quantum-queries) as $320T^2\varepsilon$. That reaches 1/2 at $T=2^{61.3}$, where the more specialized Lemma H gives $2^{64.9}$.

### An ideal cipher in place of a random function

SHA-256's compression has the Davies–Meyer form $g(\mathrm{cv},m)=E_m(\mathrm{cv})+\mathrm{cv}$ for a block cipher $E$. As is well known, inverting $E$ finds fixed points of this form, which a random function would not allow. So an ideal cipher is the better model. Against classical attackers it changes the bound only to $(\mathrm{Er}(0,C)+Cp)(1-Cp)^{-j}$, where squeezes have at most $j$ blocks.

To see this, observe that an inverse query returns a fresh chaining value, and so a fresh output. That chaining value may be $k$, which accounts for the term $Cp$. Otherwise $L_1$ depends on the new input only through $m$, which the query fixed beforehand. Each answer is uniform among at least $2^{256}-C$ values, and the blocks of a squeeze use different cipher keys, which gives the factor. Fixed points do no harm, since a closed entry must reach IV in a stated number of steps.

For quantum queries we have no such argument. The compressed permutation oracles of [Carolan](https://eprint.iacr.org/2025/1734), sharpened by [Kim](https://eprint.iacr.org/2026/2135), give quantum bounds for sponges. But Keccak cannot serve as $G$, because the devices already run it.

One route to a quantum ideal-cipher proof is to make every hash a single SHA-512/256 block. Its 111 bytes hold a short tag, the digests of earlier calls and some data, so a long string becomes a chain of such calls. Then only $f(m)=E_m(\mathrm{IV})$ matters, and it is a random function. Two queries to $f$ simulate a query to $E$ exactly: apply a private cipher $`E'_m`$, and then swap the values $`E'_m(\mathrm{IV})`$ and $f(m)$. Zhandry [builds random oracles from ideal ciphers](https://eprint.iacr.org/2021/288) in the quantum setting, and also [the quantum-secure permutations](https://eprint.iacr.org/2016/1076) that $E'$ needs. The resulting bound is open.

### The reduction

Write $`\mathrm{FLAT}_X`$ and $\mathrm{SEAL}^g_X$ for the advantage of an attacker in class X. Each inequality below stands for an explicit reduction, which turns an attacker for its left side into one for its right. The theorem has the form of the reduction that [Drake, Khovratovich, Kudinov and Wagner](https://eprint.iacr.org/2025/055) prove from an aggregate of signatures to the signatures.

**Theorem 1 (removing the seals).** Assume H1 and y1 to y5, and that the seal's verifier refuses a list in which a slot in use has the zero digest as its fact, so that by y5 every slot below its lane's count is live. Let the attacker, the calls made first and the final verifications make at most $C_g$ classical queries to $g$. For every Check and $V_0$ that do not call $g$, whatever their hash, and for every end event,

```math
\mathrm{FLAT}_X(T,C,\mathrm{nb})\le\mathrm{SEAL}^g_X(T,C,\mathrm{nb})\le\mathrm{FLAT}_X(T,C+t,\mathrm{nb}+1)+\mathrm{Er}(T,C_g),
```

where $t$ is the time to verify the attacker's seals and extract from them. For $T=0$ this also holds with an ideal cipher, with the error changed as above.

*Proof.* The left inequality holds because wallet proofs are evidence in both games.

For the right one, the reduction answers the attacker's queries to $g$ from a new bank, and relays its messages to the devices. When the attacker stops, the reduction verifies the seals, closes the bank, takes each seal's walk and runs the extractor of H1(a). It reads squeezes only from the verifier's own calls, so the bank need not group their blocks as our analysis does. Reading further blocks of a squeeze commutes with all queries, and changes neither the attacker's view nor the record of the ordinary entries.

Outside Bad, Lemma M and H1 give each live slot a wallet proof that $V_0$ accepts on the fact that the verifier absorbed. By y5 this is the fact that needs evidence, in the right lane and branch. The reduction outputs these proofs in place of the seals. End events do not read evidence, and the devices' record is unchanged, so it wins whenever the attacker does, unless Bad holds. Lemma H bounds that case. ∎

Most of the time $t$ is spent decoding. The largest format commits 128 rows of fewer than $2^{24}$ symbols, at $2^{12}$ bits for each BLAKE3 call. As the rows share their positions in error, the extractor locates those positions by decoding one random combination of the rows, then interpolates and checks each row. For a first level of rate at least 1/16, with $Rd\le k/2$ in Lemma B3 as in the formats of F.4, [we estimate](../../code/systems/seal-oracle-steps/budgets.out) less than $2^{42}$ steps for each seal, at $2^{15}$ gates a step. With 2, 10 or 5,000 seals to a block and with *covers*, the later proofs for ranges of blocks in [the ledger rules for seals](seal-ledger-rules.md), that comes to about $2^{68}$, $2^{70}$ or $2^{78}$ in all, at the three loads above.

## 4. What a bank costs

A classical bank is just a table. A quantum one has to be simulated, and class X does not charge for that. The simulation of [Don, Fehr, Majenz and Schaffner](https://eprint.iacr.org/2021/280) takes time quadratic in the number of queries. Lemma 7 of the quantum tower theorem shows that this is necessary if the simulator fixes which memory it will touch before each query. Quantum RAM avoids the square.

**Lemma Q (a bank in quantum RAM; sketch).** With $\tilde{O}(T)$ qubits of quantum RAM, and a classical log that can be read in superposition, a bank can be simulated with error $2^{-10}$ in $c_1T+c_2C_g$ gates, where $c_1$ and $c_2$ are polynomials in $\log(T+C_g)$.

*Proof sketch.* Store the bank as a table $M$ in the Fourier basis, with its nonzero entries hashed into small buckets, as in Lemmas 1 and 6 of the quantum tower theorem. Keep the log in a balanced search tree. A quantum query reads the log, and updates $M$ if its input is not there. A new classical query runs the circuit for its one bucket, reads its entry in the Hadamard basis, logs it and resets it. So $M$ never has more than $T\le 2^{\mu}$ nonzero entries, and $2^{\mu}$ buckets are enough. The error for an overfull or ambiguous bucket is paid $T+C_g\le 2^{\nu}$ times. Taking $r=\mu+2\nu+28$ and the least $B$ with $B!\ge 2^{2\nu+27}$ in Lemma 6 keeps the sum below $2^{-10}$. Either kind of query costs that lemma's $s_Q$ and two passes through the tree. ∎

For inputs of 768 bits, $T=2^{64}$ and $C_g$ up to $2^{74}$, [both costs](../../code/systems/seal-oracle-steps/budgets.out) are below $2^{23}$ gates, or $2^8$ steps. Given Lemma Q, Theorem 1 gives an attacker on FLAT with quantum RAM and no bank, at a further error of $2^{-10}$ for each bank. But all of these gates are quantum, so the two budgets merge into about $2^8(T+C_g)$ quantum steps. A second extraction with the error Er is then vacuous from $T+C_g=2^{57.8}$, which is below the honest work at each of our loads. So our quantum figures count queries in class X, and none counts gates.

Many classical queries at once can share their cost, because $M$ is sparse.

**Lemma B (parallel queries).** Parallel classical queries on a set $S$ of inputs can be answered exactly by measuring $2T$ Reed–Solomon syndromes of the restriction $`M|_S`$.

*Proof.* Reading $`M|_S`$ directly returns a vector $y$ and leaves the phase $`(-1)^{\langle y,M|_S\rangle}`$. Treat the entries as elements of $\mathrm{GF}(2^{256})$, in a self-dual basis, so that this pairing is the trace form, and give the inputs of $S$ distinct points of that field. In place of the direct read, draw a uniform classical vector $R$ and apply the phase $`(-1)^{\langle R,M|_S\rangle}`$. Replace $`M|_S`$ by its $2T$ syndromes, which determine it because its weight is at most $T$. Measuring them in the Fourier basis returns a polynomial $F$ and leaves the phase $`(-1)^{\langle F,M|_S\rangle}`$. With $y=R+F$, both the state and the distribution are those of the direct read. ∎

In outline, this makes a batch cost $\tilde{O}(\min(|S|,T))$ quantum gates. For classical queries that come in $r$ batches, Lemma Q would then have $\min(C_g,rT)$ in place of $C_g$.

## 5. How hard is FLAT?

FLAT corresponds to game $G_0$ of [the tower theorem](../recursion/tower-theorem.md), with the concrete BLAKE3. That it is hard is a falsifiable assumption. Like the collision resistance of an unkeyed hash, it can only concern attackers that someone can exhibit, since a program with a collision built in wins (remark N1 there).

The same goes for P's *simulation trapdoor*. Following [Feige, Lapidot and Shamir](https://doi.org/10.1137/s0097539792230010), P accepts a preimage of a public constant in place of a witness, so that a simulator can prove anything. Nobody generates such a preimage, but whoever found one could forge proofs. If one exists then every statement of P is true, so plain soundness tells us nothing.

Could we assume something more local than a game about a whole ledger? One might hope that creating value always comes down to one or two bad proofs. Let $\mathrm{FLAT}[J]$ be the game for supply integrity in which all cells but $J$ must come with their witnesses, and write Col also for the probability of a collision.

**Proposition U (FLAT is not local).** For each $J\ge 1$ there is a wallet-proof verifier, serving as both $V_0$ and Check, with $\mathrm{FLAT}[J]\le\mathrm{Col}$ and $\mathrm{FLAT}[J+1]=1$.

*Proof.* Let a *token* be a leaf of the note tree that opens to a number, under a new hash key. The verifier accepts a witness of P, or a witness of one of the following steps. Step 0 creates token 1. For $`0<j<J`$, step $j$ opens a leaf that some cell created as token $j$, and creates token $j+1$. These steps move no value. Step $J$ likewise opens token $J$, and creates any notes at all.

Running all $J+1$ steps creates value. Without a collision, counting those between the two keys, a token cannot be opened as a note. Until step $J$ has run, token $j$ can only have come from step $j-1$. So creating value takes $J+1$ cells without witnesses of P. ∎

So for a general verifier, a reduction cannot be content with a game on pairs of cells, or with recording a fraction of the seals. A knowledge assumption does remove the ledger, at the price of being unfalsifiable and giving no figure in bits.

**Proposition K (an assumption on P alone).** Replace the design's fixed hashes by a family with a random key, and with widths that grow with the security parameter. Let P's circuit be correct. Suppose that P is multi-instance knowledge sound against class X, in the sense of [Bünz et al.](https://eprint.iacr.org/2020/1618) (RH in B.5), and that collisions and the trapdoor are hard to find. Then FLAT is asymptotically hard for supply integrity.

*Proof.* Let the attacker draw the devices' seeds and run them itself, as in Theorem T1 of B.5, which leaves it no challenger to query. S′ does not read the devices, and a collision among their hash inputs is then one that the attacker finds. Extract all the witnesses at once, and apply Theorem S of B.2, which proves supply integrity given witnesses. ∎

### Figures under a second use of the heuristic

To put a number on FLAT, we [treat BLAKE3 as a random oracle](hash-modes.md) under the public keys that P uses for its trees and challenges, while P's circuit computes it under other keys (IH at rank 0, in B.5). This step is not mechanical. The attacker that Theorem 1 builds contains the block provers, who run those same calls as a circuit, and a circuit cannot be redirected to an oracle (remark N2 of the tower theorem).

[A ladder of three hashes](../quantum-proofs/three-hash-ladder.md) gives P an oracle that its own circuit never computes, and needs no trapdoor. It still takes two uses of the heuristic, and the second is still not mechanical.

The table assumes correct circuits and no loss in the heuristic. It adds one extraction error for each use, and the generic costs of collisions and the trapdoor. Every term is given the whole classical budget, which is the honest work and all the extractions, with B.11's estimates for P and the tower. The [figures](../../code/systems/seal-oracle-steps/bits.out) are those of the two lower loads. At the highest load, or beside $2^{84}$ classical steps, the quantum ones fall by at most 0.1 bit.

| Supply integrity, in bits | Uses | Classical | Classical, at success $2^{-20}$ | Quantum, at $2T^2\varepsilon$ | Quantum, at $6T^2\varepsilon$ |
| --- | --: | --: | --: | --: | --: |
| No aggregation | 1 | 127.6 | 111.9 | 65.4 | 64.7 |
| Seal | 2 | 127.2 | 110.9 | 64.9 | 64.2 |
| Seal with its own $\varepsilon=2^{-136}$ | 2 | 127.3 | 111.9 | 65.4 | 64.6 |
| Tower | 19 | 125.6 | 107.7 | 63.3 | 62.5 |

The first three columns of bits charge every use by the formula of Lemma H. That lemma is proved for the seal's strings, so for the BLAKE3 proofs it gives estimates. The classical ones agree with B.5, and rest on the heuristic of charging a long BLAKE3 input by its blocks. At one unit per query, the coarser count in Appendix B of the standard-parts design gives 123.9 bits with the seal and 121.8 with the tower, for which B.5's own count at that price gives 122.0.

The last column charges every use at the larger quantum constant that the sealed-cell design works with. In every column, the gap between seal and tower is only a union bound.

The bounds have a floor. By the formula of Lemma H, honest work and extraction alone [put the bound in the seal's row](../../code/systems/seal-oracle-steps/bits.out) at about $2^{-63}$, $2^{-61}$ or $2^{-52}$ at the three loads, and at $2^{-59}$, $2^{-57}$ or $2^{-48}$ once there is a quantum query. So the bound says nothing about smaller probabilities of success.

For spend authority the tower takes 41 uses. The seal brings this to 24, since Au is itself recursive, and [a flat authority proof](../signing/flat-authority-proof.md) brings it to 3, the last being for the device's signature. That page takes Lemma H for the seal and the bounds of B.11 and B.12 for the rest, and computes 127.0 classical and 64.3 quantum bits, against the tower's 125.0 and 62.0. Charging every use by Lemma H's formula, the signature included, gives estimates of 64.7 and 62.8 quantum bits. All assume that devices derive their signing randomness as B.10 requires. For the tower, the expiry of approvals (H in B.3) is a separate result, Theorem T4 of B.11.

With ML-DSA-87 signatures we can assume their unforgeability in place of the third use, under the further hypotheses of the flat authority proof's Theorem 1. But ML-DSA's own security proof idealizes SHAKE, which the authority proof's circuit computes, so going down to lattice assumptions brings the third use back.

The round errors rest on our own Reed–Solomon bounds. P uses the seeded form of [the polynomial-multiplier test](../short-proofs/reed-solomon-polynomial-multipliers.md). Published bounds give the same protocol a weaker guarantee, of at most 42 bits in its weakest round, and reaching 132 with them takes 49 kB in place of 43 kB (B.13).

The seal uses Lemma B3 of our lemmas on sampling and folding. Over the standard-parts design's wallet proofs, a seal for 512 payments takes 206 kB, or 406 kB if it is sized for unique decoding instead (F.4).

## 6. Are two uses better than nineteen?

In one sense they are: the seal's assumption about BLAKE3 is one that the tower needs anyway. But a count of uses is not a measure of security, since even one use can be false.

**Theorem 2 (comparison with the tower).** Let both ledgers have the same wallet proofs, and let the *tower's game* be FLAT with the tower's proofs as further evidence. For (a) and (b), take the hypotheses of Theorem 1.

- (a) If the tower's game is hard for class X, then so are FLAT and $\mathrm{SEAL}^g$, up to the budgets and error of Theorem 1. Given Lift($g$), so is SEAL[SHA-256].
- (b) An attack on the ledger with seals that uses $g$ as a black box, and BLAKE3 in any way at all, gives an attack on FLAT.
- (c) For every concrete hash, a proof system that meets H1 and y1 to y5 can be altered so that it still meets them, but its proofs can be forged under that hash. So those hypotheses cannot justify Lift($g$). The same change to P shows that sound rounds cannot justify the second use either.

*Proof.* Wallet proofs are evidence in the tower's game too, so an attack on FLAT is an attack on it (remark N3 of the tower theorem). The rest of (a), and (b), follow from Theorem 1.

Part (c) uses the technique of [Canetti, Goldreich and Halevi](https://eprint.iacr.org/1998/011), which [Bartusek et al.](https://eprint.iacr.org/2019/997) apply to interactive oracle proofs. Add a first round in which the prover sends a program, and let the verifier also accept if that program, run on the message, predicts the 256-bit challenge. That round has error $p$. With a concrete hash, the prover sends the code that derives the challenge. ∎

If FLAT is hard, then Lift($g$) is equivalent, up to small terms, to the conclusion that SEAL[SHA-256] is hard. What the reduction adds is (b): any further attack must use something about SHA-256 itself. For the tower, the same argument removes only the top level. So 18 of its uses are not mechanical, against one here.

We can also compare the seal, informally, with the published attacks on Fiat–Shamir. That of [Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118) uses a circuit that computes the challenge hash on uncommitted wires. The seal does leave wires uncommitted, but its programs contain no SHA-256. P and the tower's levels compute BLAKE3, but commit to every nonlinear wire. [Fenzi's extension](https://eprint.iacr.org/2026/1838) uses an instance that is generated by the prover's program and not absorbed. The seal's programs are fixed and its statement is absorbed, by y4 and y5.

A ledger need not choose between the seal and the tower. It can demand both, as profile I of the ledger rules does for value proofs.

**Theorem E (extra tests).** Requiring a cell to pass a further validity test does not raise the attacker's advantage.

*Proof.* The test only adds a condition for evidence to be valid, and the end event is evaluated on the same ledgers, openings and record. So an output that wins with the test also wins without it. ∎

## 7. Conditions under which the theorem applies

Lemma 0 needs a ledger on which every fact has an accepted wallet proof or live slot, of the right lane and branch. [The ledger rules](seal-ledger-rules.md) give this in the lanes that they seal, by their 1(e) and requirement 5. A validator that skips the evidence of old blocks relies on proof of work as well.

H1 and y4 are about fixed programs and a fixed list of formats. For the sealed-cell design, the programs must be those compiled from its table of circuits, and the tag must fix them together with the wallet circuits' matrices and key. Only listed formats are accepted, one of them with a single lane for the profile that seals only value proofs. The bound $\varepsilon$ holds for a format only if its query counts meet it, and distinct formats need tags that differ as y4 requires. A verifier must test both of these at every start-up, run a test of its programs such as that of F.6, and refuse to start if any of them fails. H1(b) is a statement about particular programs, so evidence for it carries over to no others, and F.6 concerns those of the standard-parts design.

Three further points bear on malleability, privacy and completeness, and not on Theorem 1. If the seal supplied the entries for unused slots, it would stay valid when the end of its list is dropped, since the dropped facts could pass as filling. So the verifier must fill those slots itself, in the least format that fits. If slots may be dead, a sealer can reuse its commitment for a shorter list, which the ledger rules forbid as a cut. With every slot live and filled from the list, the old table does not fit the new list. And one bad wallet proof spoils a whole seal, so an honest block prover checks each proof before sealing it.

The seal has no hiding layer, so privacy rests on the wallet proofs alone (Theorem Pv of the ledger rules).
