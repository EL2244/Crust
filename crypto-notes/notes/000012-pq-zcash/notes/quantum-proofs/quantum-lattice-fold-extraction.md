# Quantum extraction for one lattice fold

To *fold* is to replace several committed vectors by one random combination of them. [Tachyon](../../01-tachyon.md), Zcash's proposed next protocol, folds the proofs that wallets make, using the homomorphic commitments that curves give. Lattice commitments are homomorphic too, and can fold in the same way. But when a quantum prover produces an accepted fold, does it know a witness?

The generic theorem for Fiat–Shamir, by [Don, Fehr and Majenz](https://eprint.iacr.org/2020/282), loses a factor of about $q^{2R}$ for $q$ quantum queries to the random oracle and $R$ rounds. With four rounds, that uses up an error of $2^{-128}$ by $2^{16}$ queries. Here we extract a witness from one fold with an error that grows only as $q^2$, as in Grover's search. The proof assumes Module-LWE and a *collapsing* hash, the quantum counterpart of a collision-resistant one. It also needs a taller commitment matrix, with 44 rows in place of 24 at our smaller parameters.

## The idea

Take a fold of two short vectors $`\mathbf{w}_1,\mathbf{w}_2`$, which we call *columns*. The prover commits to them as $`U_i=\mathsf{Com}\,\mathbf{w}_i`$, where $\mathsf{Com}$ is a public matrix. A few rounds of sumcheck reduce the claim that the columns are a witness to linear claims $`\mathsf{Ev}\,\mathbf{w}_i=Y_i`$. The prover then sends $U_0$ and $Y_0$ for a random mask $`\mathbf{w}_0`$, receives small challenges $c_1,c_2$, and gives the *response*

```math
z=\mathbf{w}_0+c_1\mathbf{w}_1+c_2\mathbf{w}_2.
```

The verifier checks that $z$ is short, that $`\mathsf{Com}\,z=U_0+c_1U_1+c_2U_2`$, and likewise for $\mathsf{Ev}$.

A classical extractor *forks* the prover: it rewinds until it has a second accepted response $z'$, with the same $c_2$ and a different $`c'_1`$. On subtracting, everything but the first column cancels, and

```math
W_1=\frac{z-z'}{c_1-c'_1}
```

satisfies $`\mathsf{Com}\,W_1=U_1`$ and $`\mathsf{Ev}\,W_1=Y_1`$. We call this quotient a *view* of the column. For an honest prover it is $`\mathbf{w}_1`$. In general it is only a short vector divided by a small ring element, and need not be short itself. A second fork, on $c_2$, gives $W_2$.

A quantum prover's state cannot be copied, and reading $z'$ is a measurement that may spoil it for the second fork. We get around this in three steps.

**Fork without looking.** Starting from the prover's accepting state, we run it backward to a random query, change $c_1$, and run it forward again, all in superposition. Unless the first acceptance was a fluke, amplitude amplification makes this second run very likely to be accepted too. Of the two responses we measure only their view. Then we undo the whole fork, and go on to the next column.

**The prover does not notice.** A function is collapsing, in the sense of [Unruh](https://eprint.iacr.org/2015/361), if no efficient algorithm that holds a superposition of preimages of one value can tell whether it has been measured. Theorem 3 shows this for short preimages under a random matrix, such as the responses. Give each preimage a phase, by its inner product with some vector. If that vector is uniform, the phases act as a measurement. If it is an LWE sample for the same matrix, only its noise tells the preimages apart, and the effect is mild enough to correct. So whoever notices a measurement can distinguish LWE samples from uniform ones.

Views are not short, so they need another argument, which is Theorem 2. We give $\mathsf{Com}$ some extra rows. They are uniform in the real key, but under Module-LWE they might as well encrypt a random linear function of the column. The commitment would then all but fix that function's value on the view, so measuring the value would be harmless. And under the real key, measuring a random linear function of the view is nearly the same as measuring all of it.

**The earlier rounds need only a test.** If the views are not a witness, then one of the sumcheck's challenges fell in a small bad set. Hitting a small set that is fixed in advance is a search problem. These sets, though, depend on the views, which are measured long after the challenges were drawn. So we build an efficient *freshness test*, which certifies that a challenge is still in superposition over many values. A prover is seldom accepted in a state that fails the test, and extraction cannot change this without being noticed. A state that is likely to pass cannot be concentrated on any small set, even one that is named afterward. The extractor forks only the last round, and the analysis tests each earlier round on its own, which is why the exponent of $q$ does not grow with $R$.

## What it gives and costs

Theorem 1 bounds the probability that a prover is accepted and yet no witness is extracted. For four rounds and $k\le 11$ columns the bound is $0.88b$, where the *error parameter* $b$ must be at least about

```math
2^{18}q^2\varepsilon\qquad\text{and}\qquad 2^{13.3}kq^2\mu.
```

Here $\varepsilon$ is the total density of the bad sets, and $\mu$ is the probability of the likeliest value of a challenge $c_i$. A proof of work of $g$ bits in every round, which we call *work bits*, divides both by $2^g$. The constant $2^{18}$ rises slowly as $b$ falls, to $2^{21}$ at $b=2^{-20}$.

The extractor pays in time. Our reductions rerun the prover on the order of $2^{22-g}q^2/b$ times, and the assumptions must hold against an attacker who has that long.

To see what this comes to, we build a *wallet proof*, the proof that a wallet makes for one payment. Ours has four rounds, and its payment has two inputs and two outputs. There are two parameter sets, each aimed at a block size of lattice reduction in the [core-SVP estimate](../../conventions.md#lattices). In the table, an arrow leads from commitments that are only binding to commitments that collapse. The sizes and times are those of [our prover and verifier](../../code/quantum-proofs/quantum-lattice-fold-extraction/proof).

| | Smaller set | Larger set |
|-|-|-|
| Target block size for Module-LWE | 624, as for ML-DSA-65 | 863, as for ML-DSA-87 |
| Rows of the commitment matrix | 24 → 44 | 33 → 56 |
| Proof | 111 → 147 kB | 141 → 188 kB |
| Proving; verifying, with commitments that collapse | 75 ms; 14 ms | 86 ms; 17 ms |
| Queries covered for one proof, at $b=2^{-20}$; at $b=1/2$ | $2^{31}$; $2^{44}$ | $2^{52}$; $2^{63}$ |
| The same, in a ledger of $2^{35}$ honest proofs | $2^{20}$; $2^{40}$ | $2^{51}$; $2^{63}$ |

The matrix grows for two reasons. Binding needs only Module-SIS, and it takes more rows to make Module-LWE hard: 35 in the smaller set and 45 in the larger. The extra rows of Theorem 2 then add 9 and 11.

The *queries covered* are the largest $q$ for which we can meet the hypotheses of Theorem 1 in the cost model of Section H. [We compute them](../../code/quantum-proofs/quantum-lattice-fold-extraction/parameters.py) with 12 work bits, for a prover whose time goes only into its queries and the honest proofs, and for reductions with quantum RAM at unit cost. They say how far the proof reaches. Without that memory, the figures for one proof at $b=1/2$ fall to $2^{20}$ and $2^{30}$. One honest proof already makes between $2^{15}$ and $2^{16}$ queries.

A ledger can lower the queries covered, because each rerun of the prover replays the honest proofs. In the larger set those proofs make $2^{50.1}$ queries of their own, which fit within its figures. The smaller set's figures charge the time of those proofs but leave out their queries, as Lemma 14 allows when honest provers check their witness first and use fresh, unpredictable nonces.

What the fold offers in return is a verifier that is cheap to prove. An *aggregator* can replace many wallet proofs by one *block proof*, leaving on chain only a digest of each round's message, 160 or 220 bytes per proof. Validators derive the challenges from these digests, outside the circuit. At assumed unit costs we estimate 15 to 24 ms of aggregation per payment, of which validators repeat 6.4 or 7.5 ms. These bytes and times leave out the spend signature, which the wallet proof leaves to a separate proof, and its digests. The block proof has an error of its own. For an assumed round error of $2^{-128}$, its bound covers $2^{62}$ queries at $b=1/2$, short of the larger set's $2^{63}$. Section H derives this, and sets it all beside hash-based proofs.

The result stops at one fold in one proof. Nesting the extractor for a second fold looks far too slow, and zero knowledge and the properties of a whole ledger are outside the theorem (Section I).

## What Lean checks

[The Lean files](../../lean/quantum-proofs/quantum-lattice-fold-extraction/) prove Theorems 1, 2 and 3 with their constants (`extraction_four`, `views_collapse`, `short_collapse`), Lemmas 1 to 13, and the steps of Corollary 4. The extractor and the reductions are written out, and each theorem assumes bounds only on the advantages of these reductions. Lean also counts the runs of the extractor and of the games on digests and responses, but no other time. In Corollary 5 it takes the kept state as given. In Theorem 2 the noise has finite support, and for more than two slots the split of the ring is a hypothesis. Lemma 14, the wallet proof as an instance of Section B.1 and the costs of Section H are argued on paper.

Both parameter sets meet the conditions of Theorem 2, and two instances meet the hypotheses of Theorem 1. The first is a small protocol with an injective commitment over a field of $2^{133}$ elements. A message there determines its witness, so the instance tests soundness: the bound $2^{-20}$ holds for every prover with up to $2^{40}$ queries (`toy_extracts`), and for one such commitment a prover that grinds through $2^{114}$ queries breaks it (`toy_limit`). The second is an honest prover under the smaller set's compressing commitment, with no mask and with digits 0 and 1 in its columns. The columns must have linearly independent commitments, or vanish on the first block, in which case they can be read off their commitments. This protocol has no sumcheck for the digits, so its relation bounds no norm and linear algebra finds some witness. What Lean shows is that the extractor outputs the prover's own columns (`honest_extracted`).

## Related work

[Boneh and Chen](https://eprint.iacr.org/2024/257) give the first folding scheme from Module-SIS. Against classical provers, [Attema, Fehr and Klooß](https://eprint.iacr.org/2021/1377) show that Fiat–Shamir multiplies the knowledge error of a special-sound protocol by only $q+1$, whatever the number of rounds. Our forks change one coordinate of the challenge at a time, as in the *coordinate-wise special soundness* of [Fenzi, Moghaddas and Nguyen](https://eprint.iacr.org/2023/846), who trace the strategy to [Baum et al.](https://eprint.iacr.org/2018/560) and also treat its Fiat–Shamir form classically.

Quantum rewinding is best understood for interactive protocols. [Chiesa, Ma, Spooner and Zhandry](https://eprint.iacr.org/2021/334) show how to get many accepting transcripts from one quantum prover, and [Lombardi, Ma and Spooner](https://eprint.iacr.org/2021/1543) how to extract without being noticed, which is what our extractor needs to do. [Chiesa et al.](https://eprint.iacr.org/2025/947) extend rewinding to arguments built from interactive oracle proofs. For lattices, [Lai, Malavolta and Spooner](https://eprint.iacr.org/2022/889) rewind through many rounds of Bulletproofs-style folding, and [Cini, Malavolta, Nguyen and Wee](https://eprint.iacr.org/2024/281) prove a polynomial commitment knowledge sound against quantum provers, by extending that rewinding to recursive protocols that are only coordinate-wise special sound.

Non-interactive proofs can avoid rewinding by using commitments that an extractor can open. [Chiesa, Manohar and Spooner](https://eprint.iacr.org/2019/834) and [Chiesa, Di, Hu and Zheng](https://eprint.iacr.org/2025/2166) treat proofs and reductions that commit with the random oracle. [Katsumata](https://eprint.iacr.org/2021/927) adds an extractable commitment to lattice protocols, and [Rotem and Tessaro](https://eprint.iacr.org/2024/1724) give a transform for protocols of many rounds. A quantum analysis of plain Fiat–Shamir over many lattice folds is an open problem, which [Dao et al.](https://eprint.iacr.org/2026/1983) pose for their polynomial commitment, Akita.

## A. Conventions

Hilbert spaces are finite-dimensional, and we never renormalize a state. The *weight* of a vector $v$ is $\Vert v\Vert^2$, so every probability is absolute rather than conditional. A reduction that meets an unwanted outcome outputs 0.

An operator is *diagonal in a register* if it commutes with that register's standard-basis projectors. In other words, it uses the register only as a control. To *measure* a function of some registers is to write its value to a fresh register that is afterward only read. A *test* is a process with a one-bit output. It has an operator $0\le T\le 1$, and outputs 1 with weight $\langle v|T|v\rangle$.

Public keys are drawn once, uniformly and independently, and kept in a classical register. Every operator is diagonal in that register, so weights are averages over the keys, and the triangle inequality holds for the averaged norm. As part of the model, keys that are expanded from a seed are outputs of separate ideal functions, programmed once before the run.

All our reductions are explicit, and use no advice but the number $b$ (in Corollary 5, the number $s$). An advantage "at time $t$" is the maximum over the reductions written in the proofs, each of time at most $t$. This gives the hypotheses a meaning even for an unkeyed hash. We treat one-qubit rotations and real samples as exact, since $N$ rotations at precision $2^{-m}$ change any probability by at most $N2^{1-m}$.

Symbols introduced inside Sections C, E and F are local to them.

## B. The protocol and the extractor

### B.1 The protocol

The theorem covers a class of protocols that share the shape of the example above. Let $\mathcal{R}$ be a finite commutative ring, and $\mathsf{Com}$ an $\mathcal{R}$-linear map fixed by the keys. There is a statement $x$, and there are $R\ge 2$ rounds, in each of which the prover sends a string $m_r$. The first message $m_1$ contains the commitments $U_1,\ldots,U_k$ to the columns. The last message $m_R$ contains the commitment $U_0$ to the mask and the claims $Y_0,\ldots,Y_k$.

**Digests.** Challenges are derived from short digests of the messages, so that the messages themselves need not stay on chain. Keyed maps shorten $m_r$ to a value $\pi_r$, and the digest is $d_r=h(r,\pi_r,\nu_r)$, for a nonce $\nu_r$ and a hash $h$. The *full preimage* $M_r$ consists of $m_r$, every intermediate string and $\nu_r$. An efficient predicate says whether $M_r$ is a *valid* full preimage of $d_r$, and it includes the norm bound on every intermediate string.

**Challenges.** The *point* of round $r$ is $y_r=(r,x,d_1,\ldots,d_r)$, written out in full, and its challenge is $\rho_r=G(y_r)$ for the random oracle $G$. The hash $h$, the keyed maps and the relation do not call $G$, so a circuit can check them without leaving the model.

The last challenge is $`\rho_R=(o,\omega_1,\ldots,\omega_k)\in\{0,1\}^g\times\Omega^k`$. Its $g$ work bits $o$ must be zero, which an honest prover arranges by redrawing its nonce. Each column has its own seed $\omega_i$, so that the extractor can change one and keep the rest. A fixed map $`\mathsf{ch}:\Omega\to\mathcal{R}\cup\{\bot\}`$ gives $c_i=\mathsf{ch}(\omega_i)$.

The extractor will divide by a difference of challenges. So we ask that the seeds not sent to $\bot$ be partitioned into efficiently recognizable *classes*, each of at most $\mu_0|\Omega|$ seeds, such that challenges from different classes differ by a unit of $\mathcal{R}$. In our parameter sets, a class is simply the seeds that give one value of the challenge. Put $\mu=2^{-g}\mu_0$.

**The verifier.** Let $\mathsf{Ev}$ be an $\mathcal{R}$-linear map fixed by the keys and $`(x,m_1,\rho_1,\ldots,\rho_{R-1})`$. The proof is $(M_1,\ldots,M_R,z)$, and it is accepted if all of the following hold.

1. Every $M_r$ is valid for $d_r$, the work bits $o$ are zero, and no $c_i$ is $\bot$.
2. A predicate $`\mathsf{Vis}(x,m_1,\ldots,m_R,\rho_1,\ldots,\rho_{R-1})`$ holds. It collects the checks on the earlier rounds, including their work bits.
3. A predicate $\mathsf{Val}(z,c)$ holds. For lattices, it says that $z$ is short.
4. The response satisfies the two equations

```math
\mathsf{Com}\,z=U_0+\sum_ic_iU_i,\qquad\mathsf{Ev}\,z=Y_0+\sum_ic_iY_i.
```

**Openings and views.** Let $\mathcal{O}$ be an efficiently decidable set of pairs $(\bar{z},\bar{c})$, with $\bar{c}$ a unit, that contains whatever a fork can produce. That is, it contains $`(z-z',c_j-c'_j)`$ whenever $\mathsf{Val}(z,c)$ and $\mathsf{Val}(z',c')$ hold, and $c,c'$ differ only in coordinate $j$, where they come from different classes. An *opening of $U$* is a pair in $\mathcal{O}$ with $`\mathsf{Com}\,\bar{z}=\bar{c}U`$. Its *view* is $W=\bar{c}^{-1}\bar{z}$.

**The round-by-round property.** An efficient predicate says whether views $W=(W_1,\ldots,W_k)$ are a *witness* for $(x,m_1)$. We require that a non-witness can get through the earlier rounds only by a lucky challenge. Precisely, for each non-witness $W$ and each round $`j<R`$ there is a set

```math
\mathrm{Bad}_j(x,m_1,\ldots,m_j,\rho_1,\ldots,\rho_{j-1},W)
```

of density at most $\varepsilon_j$ among the challenges of that round, with the following property. If $\mathsf{Vis}$ holds, and $`\mathsf{Com}\,W_i=U_i`$ and $`\mathsf{Ev}\,W_i=Y_i`$ for all $i\ge 1$, then $`\rho_j\in\mathrm{Bad}_j`$ for some $j$. The sets need not be efficiently decidable. The *round-by-round error* is $`\varepsilon=\sum_{j<R}\varepsilon_j`$. Lemma 13 proves the property for a batching round followed by two sumcheck rounds.

**Parameter sets.** The statement begins with an identifier $\mathsf{id}$, which names the lattice parameters, $g$, $k$, the form of the digests, the relation and the seed of the keys. Every key outside the relation is expanded under $\mathsf{id}$ and its role, and the verifier uses the keys and relation that $\mathsf{id}$ names. All our results are for one fixed $\mathsf{id}$, so a ledger's consensus, and not the prover, must fix the identifiers that validators accept. If several sets $S$ share $G$, put "$`\mathsf{id}=S`$" into the predicate $\Phi$ of Section B.2, keep the keys of the other sets inside the prover, and sum the bounds over $S$.

### B.2 The prover and the oracle

**The prover** $\mathcal{A}$ is a unitary circuit of size $T$, with $q$ oracle gates at fixed positions. It writes the values $x$, $d_1,\ldots,d_R$, $M_1,\ldots,M_R$ and $z$ of one *target* proof to its output registers. It may contain honest parties, a ledger and other oracles.

Fixing the positions costs little. An algorithm of time $T'$ that makes $q'$ queries at adaptively chosen times compiles to one with $q=2q'$ and $T=2T'$. Place a gate every $T'/q'$ steps and let each query wait for the next gate, so that waiting adds at most $T'$ steps. Unused gates query a dummy point.

**The oracle** is never sampled. We keep its whole table in a register $H=\bigotimes_yH_y$, with one *cell* $H_y$ for each point, and every cell starts in the uniform superposition $|+\rangle$. A gate $O$ adds $H_y$ to the answer register when the query register holds $y$. It is diagonal in $H$, so the prover sees exactly a random function.

Let $\phi_0$ be the state that $\mathcal{A}$ prepares from the keys before its first gate. Write $`\mathcal{A}_i=\mathsf{U}_{q-1}O\cdots\mathsf{U}_iO`$ for the part of the prover from gate $i+1$ on, where the unitaries $`\mathsf{U}_i`$ do not touch the oracle, and $`\mathcal{A}_q=1`$. The final state is $`\phi=\mathcal{A}_0(\phi_0\otimes|+\rangle_H)`$. For any operator $Z$, put

```math
Z^{(i)}=\mathcal{A}_iZ\mathcal{A}_i^{\dagger}.
```

This rewinds the prover to just before gate $i+1$, applies $Z$ there, and runs forward again.

**Acceptance.** Let $\Phi$ be any efficient predicate of $\mathcal{A}$'s registers, with which an application can select the proofs that it cares about. Let $\Pi$ project on "the target is accepted and $\Phi$ holds", with each $\rho_r$ read from $`H_{y_r}`$. This projector is diagonal in all registers. For a point $y$ of round $r$, $\Pi_y$ is $\Pi$ restricted to $y_r=y$. The *accepting state* is $v=\Pi\phi$, and its weight $w_0=\Vert v\Vert^2\le 1$ is the prover's probability of success. The number of queries will enter our bounds through

```math
a=4(q+1)(q+R).
```

**Time** is counted in *runs*. A run is one application of $`\sum_i|i\rangle\langle i|\otimes\mathcal{A}_i`$ or its inverse, plus one evaluation of $\Pi$ and of the witness predicate. We include these evaluations in $T$. Reductions store $H$ exactly as a compressed oracle ([Zhandry](https://eprint.iacr.org/2018/276); [Don, Fehr, Majenz and Schaffner](https://eprint.iacr.org/2021/280)), a sparse table that lists only the cells not in $|+\rangle$ and supports any operation on one addressed cell. A run then costs about $T$ steps, if the table is in quantum RAM and an access has unit cost, as in Section A of [the extractor for Merkle trees](table-filling-extraction.md). Without such memory, the total time is squared.

**Aggregation.** Suppose that an aggregator strips the proofs down to their digests and proves that they were accepted, committing under an oracle of its own. Then $\mathcal{A}$ contains that oracle and its straight-line extractor, which writes the proofs out again. "Accepted" now means whatever the aggregator's proof enforces. The failure probability of its extractor is an assumption on the aggregator, and is added once.

### B.3 Three games

Theorem 1 states what it assumes of the digests and the commitment through three games. Sections E and F reduce these to Module-LWE and to properties of $h$.

**The collapsing game.** The adversary sees the keys, and sends a classical label and a register. The challenger measures whether the register holds a valid value for that label, and if not, the game outputs 0. In world 1 the challenger then measures the register, and in world 0 it does not. The adversary gets the register back and outputs a bit. The *gap* is the absolute difference between the probabilities of 1 in the two worlds. The adversary's *first stage* ends when it sends the register, and its *second stage* is the rest.

We play this game for digests and for responses. $\mathrm{Adv}^h$ bounds the gap, for each fixed $r$, when the label is a digest $d_r$ and the valid values are its valid full preimages. $\mathrm{Adv}^z$ bounds it when the label is $`(U^{*},c)`$ and the valid values are the $z$ with $\mathsf{Val}(z,c)$ and $`\mathsf{Com}\,z=U^{*}`$.

**The collision game.** In its first stage the adversary outputs digests $d_1$ and $d_R$, with a valid full preimage of each. In its second stage it outputs $`r\in\{1,R\}`$ and a full preimage, and $\mathrm{CR}$ bounds the probability that this is another valid full preimage of $d_r$.

In our reductions for digests the first stage is short and the second is long. We keep them apart because a hash resists a long second stage far better: with the digest already fixed, what is left is a search and not a hunt for collisions.

**The view game, with $k$ moments.** At each of at most $k$ *moments*, the adversary sends a classical $U$ and a register. The challenger measures whether the register holds an opening of $U$, and if not, the game outputs 0. In world 1 the challenger also measures the opening's view, and discards the result. It returns the register, and at the end the adversary outputs a bit. Let $F$ and $F'$ be the probabilities of 1 in worlds 0 and 1. We say that *views $(\alpha,\varphi)$-collapse* if

```math
\sqrt{F'}\le\sqrt{F+\alpha}+\varphi.
```

For small $\alpha$ and $\varphi$, this says that measuring the views cannot make a rare event common.

### B.4 The extractor

The fork of column $j$ is a unitary $`\mathsf{Amp}_j`$ with its own ancillas, and a projector $`E'_j`$ says that it has succeeded. Lemma 7 constructs both. After a successful fork, the output registers hold a second accepted proof for the same last point $y_R$, with the seed $\omega_j$ replaced by one from another class. The new seed sits in an ancilla, and the old one stays in $H$.

A fork overwrites the first proof, so we keep a copy of its $(y_R,M_1,\ldots,M_R,z)$ in a fresh register $\mathsf{anc}$. To subtract the two proofs we need their first and last messages to agree, as they will unless a digest has a collision. Let $\mathsf{Eq}$ project on "the output registers hold the same $M_1,M_R$ as $\mathsf{anc}$". To fork, check for success and undo the fork is then to apply one of the projectors

```math
\Pi_j^0=\mathsf{Amp}_j^{\dagger}E'_j\,\mathsf{Amp}_j,\qquad\Pi_j=\mathsf{Amp}_j^{\dagger}E'_j\,\mathsf{Eq}\,\mathsf{Amp}_j,
```

where only the second checks that the messages agree. The extractor works as follows.

1. Run $\mathcal{A}$ and measure $\Pi$, then $y_1$ and $M_1$. Add the outputs $(y_R,M_1,\ldots,M_R,z)$ into $\mathsf{anc}$.
2. For $j=1,\ldots,k$: apply $`\mathsf{Amp}_j`$; measure $`E'_j\mathsf{Eq}`$, and stop on rejection; measure $`W_j=(c_j-c'_j)^{-1}(z-z')`$; and apply $`\mathsf{Amp}_j^{\dagger}`$. Here $z$ comes from $\mathsf{anc}$, $z'$ from the output register, $c_j$ from $H$ and $`c'_j`$ from the ancilla. After the last column, output $(x,M_1,W)$.
3. For the analysis only, measure $`\Pi_{k-1},\ldots,\Pi_1`$ and then the projector $\mathsf{Fin}$ on "$`\Pi`$ holds and the outputs equal $\mathsf{anc}$", stopping on rejection. Then subtract the outputs from $\mathsf{anc}$.

Step 3 retraces the forks and erases the copy, which leaves an accepting state on which we can test the earlier challenges. We say that the extractor *succeeds* if $W$ is a witness for $(x,m_1)$ and $\mathsf{Fin}$ passes. The pair $(x,M_1)$ is measured before any fork, so it has exactly the distribution of $\mathcal{A}$'s accepted output.

## C. Forking lemmas

The classical forking lemma rewinds a prover to a random query, gives it a fresh answer at a point $y$, and asks how often it succeeds at $y$ again. Of a quantum prover we first ask less: after rewinding, how often is the answer at $y$ found in the uniform superposition? We show that this *rate* is seldom small, and then use it twice, to test the earlier challenges and to fork the last one. None of this needs a computational assumption.

### The prover's rate

For each point $y$, fix a sub-register of $H_y$ (a tensor factor, possibly the whole cell), and let $P_y=|+\rangle\langle+|$ on it. So $P_y^{(i)}$ asks our question just before gate $i+1$. The rates are the eigenvalues of its average over the gates, on accepted states:

```math
\Lambda_y=\Pi_y\Big(\frac{1}{q+1}\sum_{i=0}^qP_y^{(i)}\Big)\Pi_y.
```

For a small case, take a prover that makes no queries and writes a fixed proof, and hold the rest of the oracle fixed. Suppose that the proof is accepted for a fraction $\lambda$ of the sub-register's values. The accepting state is the superposition of those values. It has weight $\lambda$, and it is an eigenvector of $\Lambda_y$ with eigenvalue $\lambda$, which is also how often a classical fork succeeds. So if this prover's rate is low, it was unlikely to succeed in the first place. Lemma 2 will say the same of every prover, up to the factor $a$.

To prove it, we measure how much attention the prover pays to each point. Let $X$ project on "the query register holds $y$", and put $X_i=X^{(i)}$ for $`i<q`$. Let $X_q$ project on "the outputs name $y$". The *mass* of the point is $`\mathrm{mass}(y)=\sum_{i\le q}\Vert X_i\phi\Vert^2`$. Each gate queries one point and the outputs name $R$ points, so $\sum_y\mathrm{mass}(y)\le q+R$.

**Lemma 1 (mass).** For $`u\in\mathrm{im}\,\Pi_y`$,

```math
|\langle u|\phi\rangle|^2\le 4(q+1)\langle u|\Lambda_y|u\rangle\,\mathrm{mass}(y).
```

*Proof.* We telescope over the gates, following Lemma 1 of [Don, Fehr and Majenz](https://eprint.iacr.org/2020/282). Write $P=P_y$. Since $H_y$ starts in $|+\rangle$,

```math
\phi=P^{(0)}\phi=P^{(q)}\phi+\sum_{i<q}(P^{(i)}-P^{(i+1)})\phi.
```

Each difference sees only the part of the state that queries $y$. Indeed, $`\mathsf{U}_i`$ does not touch $H$, so $`P^{(i+1)}=\mathcal{A}_iO^{\dagger}PO\mathcal{A}_i^{\dagger}`$. The operator $O(1-X)$ does not act on $H_y$, so $O^{\dagger}PO(1-X)=P(1-X)$. Hence $P^{(i)}-P^{(i+1)}=(P^{(i)}-P^{(i+1)})X_i$. For the remaining term, $u=X_qu$, and $X_q$ commutes with $P=P^{(q)}$. With $x_i=\Vert X_i\phi\Vert$, the Cauchy–Schwarz inequality gives

```math
|\langle u|\phi\rangle|\le\sum_{i\le q}\Vert P^{(i)}u\Vert x_i+\sum_{i<q}\Vert P^{(i+1)}u\Vert x_i\le 2\Big(\sum_{i\le q}\Vert P^{(i)}u\Vert^2\Big)^{1/2}\sqrt{\mathrm{mass}(y)},
```

and the sum in parentheses is $(q+1)\langle u|\Lambda_y|u\rangle$. ∎

**Lemma 2 (inverse moment).** Expand $`\Pi_y\phi=\sum_na_{y,n}e_{y,n}`$ in orthonormal eigenvectors of $\Lambda_y$ on $`\mathrm{im}\,\Pi_y`$, with eigenvalues $`\lambda_{y,n}`$. Then

```math
\sum_{y,n}\frac{|a_{y,n}|^2}{\lambda_{y,n}}\le a,
```

where $y$ runs over the points of all rounds and $0/0$ is read as 0. Hence the total weight on eigenvalues below $\tau$ is at most $a\tau$.

*Proof.* Fix $y$ and drop it from the subscripts. For $s>0$ take $u=\sum_na_n(\lambda_n+s)^{-1}e_n$, and put $S=\sum_n|a_n|^2/(\lambda_n+s)$. Then $\langle u|\phi\rangle=S$ and $\langle u|\Lambda_y|u\rangle\le S$, so Lemma 1 gives $`S\le 4(q+1)\,\mathrm{mass}(y)`$. Let $s\to 0$, which also shows that $a_n=0$ where $\lambda_n=0$, and sum over $y$. ∎

This is the source of the $q^2$ in Theorem 1. For many queries and small $q^2\tau$, the bound $a\tau\approx 4q^2\tau$ is about the probability that Grover's search finds a challenge in a set of density $\tau$.

On the other hand, a state whose challenge is confined to a sparse set does have a low rate, whichever set that is. The reason is that the prover never changes the oracle, so rewinding cannot spread the cell out again.

**Lemma 3 (commutation, sparse sets).** (a) $\Lambda_y$ is diagonal in every cell $`H_{y'}`$ with $y'\ne y$. (b) Let $P_y$ act on the whole cell, and let $Z$ project on "$`H_y`$ lies in a fixed set of density $\epsilon$". Then $Z\Lambda_yZ\le\epsilon$.

*Proof.* For (a), $`\mathcal{A}_i`$ and $\Pi_y$ are diagonal in $H$, and $P_y$ acts only on $H_y$. For (b), $Z$ commutes with $`\mathcal{A}_i`$ and $\Pi_y$, and $\Vert ZP_yZ\Vert=\epsilon$. ∎

### Amplification

A probability that is not too small can be raised close to 1. We do not know its value, which differs between parts of the state, so ordinary amplitude amplification could overshoot. The *fixed-point* amplification of [Yoder, Low and Chuang](https://arxiv.org/abs/1409.3305) works for every value above a threshold at once. We need it for two projectors, $D$ for the starting states and $E$ for success, and we need very small values to stay small.

**Lemma 4 (fixed-point amplification; Yoder, Low and Chuang).** Let $D,E$ be projectors, $`0<\beta<1`$ and $\tau>0$. Let $L$ be the least odd integer that is at least $\ln(2/\sqrt{\beta})/\sqrt{\tau}$, so that $L\le\ln(2/\sqrt{\beta})/\sqrt{\tau}+2$. There is a product $\mathsf{W}$ of $(L-1)/2$ gates $e^{i\theta E}$ and $(L-1)/2$ gates $e^{i\theta D}$, with angles that depend only on $L$ and $\beta$, such that

```math
D\mathsf{W}^{\dagger}E\mathsf{W}D=\mathsf{a}(DED)\quad\text{on }\mathrm{im}\,D.
```

The function $\mathsf{a}$ satisfies $0\le\mathsf{a}\le 1$, $\mathsf{a}(\lambda)\ge 1-\beta$ for $\lambda\ge\tau$, and $\mathsf{a}(\lambda)\le L^2\lambda$.

We call $\beta$ the *error* of the amplification and $\tau$ its *threshold*.

*Proof.* We reduce to two dimensions, find which polynomials a sequence of angles can produce there, and pick a Chebyshev polynomial.

*Blocks.* Take an orthonormal eigenbasis of $DED$ in $`\mathrm{im}\,D`$. For an eigenvector $s$ with eigenvalue $\lambda$, the span of $s$ and $Es$ is invariant under $D$ and $E$, because $DEs=\lambda s$. The spans of different eigenvectors are orthogonal, because $\langle s'|E|s\rangle=0$. For $`\lambda\in\{0,1\}`$ all gates are phases, and $\mathsf{a}(\lambda)=\lambda$.

Otherwise use the basis along $(1-E)s$ and $Es$, in which $s=(\xi,\eta)$ with $\xi=\sqrt{1-\lambda}$ and $\eta=\sqrt{\lambda}$. Let $\mathsf{R}$ be the reflection with rows $(\xi,\eta)$ and $(\eta,-\xi)$, so that $\mathsf{R}(1,0)=s$, and let $`\mathsf{Z}_w=\mathrm{diag}(\bar{w},w)`$ for $|w|=1$. Up to global phases, $`\mathsf{Z}_w`$ is a gate $e^{i\theta E}$ and $`\mathsf{R}\mathsf{Z}_w\mathsf{R}`$ is a gate $e^{i\theta D}$. So $`\mathsf{Z}_{w_L}\mathsf{R}\cdots\mathsf{Z}_{w_1}\mathsf{R}(1,0)`$ is $`\mathsf{Z}_{w_L}\mathsf{W}s`$ up to a phase, for a product $\mathsf{W}$ of the stated form.

*Angles.* Let $p,r$ be complex polynomials of degrees at most $l$ and $l-1$, with the parities of $l$ and $l-1$, such that $|p(\xi)|^2+(1-\xi^2)|r(\xi)|^2=1$ for real $\xi$. We claim that

```math
(p,\eta r)=w'_0\,\mathsf{Z}_{w_l}\mathsf{R}\cdots\mathsf{Z}_{w_1}\mathsf{R}(1,0)
```

for some constants of modulus 1. For $l=0$, $p$ is such a constant and $r=0$. For $l\ge 1$, the coefficient of $\xi^{2l}$ gives $`|p_l|=|r_{l-1}|`$, so some $w$ has $`wp_l=\bar{w}r_{l-1}`$. Undoing one step gives $`\mathsf{R}\mathsf{Z}_w^{-1}(p,\eta r)=(p',\eta r')`$, with $r'=wp-\bar{w}\xi r$ and $p'=\xi r'+\bar{w}r$. The polynomial $r'$ has the parity of $l$ and no term $\xi^l$, so its degree is at most $l-2$. Then $p'$ has degree at most $l-1$ and the right parity, and the norm is unchanged. The claim follows by induction.

*The polynomial.* Put $\delta=\sqrt{\beta}$ and $1/\gamma=\cosh(\mathrm{arccosh}(1/\delta)/L)$, and let $p(\xi)=\delta T_L(\xi/\gamma)$, where $T_L$ is the Chebyshev polynomial. Then $p$ is real and odd, $p(1)=1$, and $|p|$ is at most 1 on $[-1,1]$ and at least 1 outside.

To find its partner $r$, write $1-p(\xi)^2=(1-\zeta)B(\zeta)$, with $\zeta=\xi^2$ and $\deg B=L-1$. The bounds on $|p|$ give $B\ge 0$ on $[0,1]$ and on $[1,\infty)$. The same holds for $`\zeta<0`$, because $p$ is imaginary at imaginary arguments. Being nonnegative on the whole line, $B$ is $|\tilde{r}(\zeta)|^2$ for a polynomial $\tilde{r}$ of degree $(L-1)/2$, and we take $r(\xi)=\tilde{r}(\xi^2)$.

The angles for this pair give $\mathsf{a}(\lambda)=1-p(\sqrt{1-\lambda})^2$. We have

```math
1-\gamma^2=\tanh^2(\mathrm{arccosh}(1/\delta)/L)\le(\ln(2/\delta)/L)^2\le\tau,
```

so $\lambda\ge\tau$ implies $\xi\le\gamma$ and $p^2\le\beta$.

*The upper bound.* A gate $e^{i\theta D}$ fixes $s$ up to a phase, and a gate $e^{i\theta E}$ moves it by at most $2\sqrt{\lambda}$. So $\mathsf{W}s$ is within $(L-1)\sqrt{\lambda}$ of a phase times $s$, and $\Vert E\mathsf{W}s\Vert\le L\sqrt{\lambda}$. ∎

### Testing that a challenge is fresh

By Lemma 3, a single test can guard against all sparse sets at once: amplify the rate, and see whether that fails. Below, $F_j$ is the operator for failure in round $j$, and $\Gamma$ is the total over the earlier rounds. Part (b) says that the accepting state seldom fails, and part (d) that a state which seldom fails has little weight on any sparse set.

**Lemma 5 (freshness tests).** Fix $\tau_0>0$ and $`0<\beta_0<1`$, let $\mathsf{a}$ be the function of Lemma 4 for this threshold and error, and put $\kappa=\ln(2/\sqrt{\beta_0})/\sqrt{\tau_0}+2$. For $`j<R`$ let $P_y$ act on whole cells, and put

```math
F_j=\sum_{y\text{ of round }j}(\Pi_y-\mathsf{a}(\Lambda_y)),\qquad\Gamma=\sum_{j<R}F_j.
```

Then the following hold, also with further registers attached.

(a) On $`\mathrm{im}\,\Pi`$, $F_j$ and $\Gamma/(R-1)$ are the operators of tests that take at most $\kappa$ runs.

(b) $\langle v|\Gamma|v\rangle\le a\tau_0+(R-1)\beta_0$.

(c) On $`\mathrm{im}\,\Pi`$, $F_j$ commutes with measuring $y_1,\ldots,y_j$ and $`\rho_1,\ldots,\rho_{j-1}`$.

(d) For $y$ of round $j$, $`u\in\mathrm{im}\,\Pi_y`$ and $Z$ as in Lemma 3(b), $\Vert Zu\Vert^2\le 2\langle u|F_j|u\rangle+2\kappa^2\epsilon\Vert u\Vert^2$.

*Proof.* (a) Measure $y=y_j$, and attach an index register $I$ of dimension $q+1$ in the state $|+\rangle$. Apply Lemma 4 to

```math
D=\Pi_y\otimes|+\rangle\langle+|_I,\qquad E=\sum_i|i\rangle\langle i|\otimes P_y^{(i)},
```

for which $DED=\Lambda_y\otimes|+\rangle\langle+|$. Then measure $E$, and output 1 if it rejects. A gate $e^{i\theta E}$ costs two runs and the last measurement one, which makes $L\le\kappa$ in all. For $\Gamma/(R-1)$, pick $j$ uniformly.

(b) By Lemma 2, the eigenvalues below $\tau_0$ carry weight at most $a\tau_0$ over all rounds together. The others contribute at most $\beta_0w_0$ per round.

(c) $F_j$ is block diagonal in $y_j$, which determines $`y_1,\ldots,y_{j-1}`$. These points differ from $y_j$, so Lemma 3(a) applies to their cells.

(d) With $T=\mathsf{a}(\Lambda_y)$ we have $u=F_ju+Tu$, so $\Vert Zu\Vert^2\le 2\Vert F_ju\Vert^2+2\Vert ZTu\Vert^2$. For the first term use $F_j^2\le F_j$. For the second, $ZT^2Z\le ZTZ\le\kappa^2Z\Lambda_yZ\le\kappa^2\epsilon$. ∎

### Forking the last challenge

In the last round we want more than a test. We want a second accepted challenge, from a different class, while we still hold the first.

Fix a column $j$ and a point $y$ of round $R$. Let $K$ be the sub-register of $H_y$ that holds $(o,\omega_j)$, with values $`s\in\mathcal{S}=\{0,1\}^g\times\Omega`$, and let $P_y$ act on $K$. Write $`\mathcal{A}_i[s]`$ and $`\Pi_{y,s}`$ for the operators that $`\mathcal{A}_i`$ and $\Pi_y$ induce on the other registers when $K$ holds $s$. With the index register $I$ as above, put

```math
B_s=\sum_i|i\rangle\langle i|\otimes\mathcal{A}_i[s],\qquad Q_s=B_s^{\dagger}(\Pi_{y,s}\otimes|+\rangle\langle+|_I)B_s.
```

So $B_s^{\dagger}$ rewinds to a superposition of gates, and $Q_s$ projects on the rewound states that go on to be accepted with the challenge $s$. Let $B=\sum_s|s\rangle\langle s|\otimes B_s$ be the version that reads $s$ from $K$.

$Q_s$ is zero unless $s=(0,\omega)$ with $\omega$ in some class, which we call $n(s)$. So at most $2^{-g}|\mathcal{S}|$ of the $Q_s$ are nonzero, and at most $\mu|\mathcal{S}|$ in one class. Acceptance with a random challenge from another class has the operator

```math
V'_s=\frac{1}{|\mathcal{S}|}\sum_{s':\,n(s')\ne n(s)}Q_{s'}.
```

For a threshold $\theta>0$, let $L_s\le Q_s$ project on the eigenvalues below $\theta$ of $`Q_sV'_sQ_s`$ on $`\mathrm{im}\,Q_s`$, and put $L=\sum_s|s\rangle\langle s|\otimes L_s$. These are the states that answer their own challenge and hardly any from another class. They have little weight.

**Lemma 6 (a pair from one state).**

```math
\Vert LB^{\dagger}(\Pi_y\phi\otimes|+\rangle_I)\Vert^2\le 4(q+1)\,\mathrm{mass}(y)\,(\mu+\sqrt{2^{-g}\theta}).
```

*Proof.* Call the vector on the left $u=\sum_s|s\rangle\chi_s$, with $`\chi_s\in\mathrm{im}\,L_s`$. As $L_s\le Q_s$, we have $Bu=u'\otimes|+\rangle_I$ for some $`u'\in\mathrm{im}\,\Pi_y`$, and $\Vert u\Vert^2=\langle u'|\phi\rangle$. We will apply Lemma 1 to $u'$. Since $BP_yB^{\dagger}=\sum_i|i\rangle\langle i|\otimes P_y^{(i)}$,

```math
\langle u'|\Lambda_y|u'\rangle=\Vert P_yu\Vert^2=\frac{1}{|\mathcal{S}|}\sum_{s,s'}\langle\chi_s|\chi_{s'}\rangle.
```

Pairs inside one class are few. For a class $n$ they sum to $`\Vert\sum_{s\in n}\chi_s\Vert^2\le\mu|\mathcal{S}|\sum_{s\in n}\Vert\chi_s\Vert^2`$, so all such pairs together contribute at most $\mu\Vert u\Vert^2$.

Pairs across classes are nearly orthogonal on average. For a fixed $s$, they sum to $`\sum_{s'}\langle Q_{s'}\chi_s|\chi_{s'}\rangle`$, whose modulus is at most

```math
(|\mathcal{S}|\langle\chi_s|V'_s|\chi_s\rangle)^{1/2}\Vert u\Vert\le\sqrt{|\mathcal{S}|\theta}\,\Vert\chi_s\Vert\Vert u\Vert.
```

Also $`\sum_s\Vert\chi_s\Vert\le\sqrt{2^{-g}|\mathcal{S}|}\,\Vert u\Vert`$, so these pairs contribute at most $`\sqrt{2^{-g}\theta}\,\Vert u\Vert^2`$. Lemma 1 now gives $`\Vert u\Vert^4\le 4(q+1)\,\mathrm{mass}(y)(\mu+\sqrt{2^{-g}\theta})\Vert u\Vert^2`$. ∎

The square root in this bound is what makes the extractor slow. Lemma 2 lets us count on a rate of order $q^{-2}$, but for a fork's probability of success we get only the square, $q^{-4}$. Amplifying from there takes a number of runs that grows as $q^2$.

**Lemma 7 (forking projector).** Let $b>0$ be the error parameter and $\eta>0$ a constant that sets each fork's share of it, with $`\eta b<1`$. Let $\tau=\eta b/a$, suppose that $\mu\le\tau$, and put $\kappa'=\ln(2/\sqrt{\eta b})/(2^{g+3}\tau)+2$. Let $K'$ be an ancilla for the second challenge, and put

```math
D_s=Q_s\otimes|0^g,+\rangle\langle 0^g,+|_{K'},\qquad E_s=\sum_{s':\,n(s')\ne n(s)}Q_{s'}\otimes|s'\rangle\langle s'|_{K'},
```

with $D_s=E_s=0$ if $s$ has no class. Define $`\mathsf{Amp}_j`$ by the following steps, controlled on the copy $y$ of $y_R$ in $\mathsf{anc}$ and on the value $s$ of $K$.

1. Map the ancillas $I$ and $K'$ from $|0\rangle$ to $|+\rangle$ and $`|0^g\rangle|+\rangle_{\Omega}`$.
2. Rewind, by applying $B_s^{\dagger}$.
3. Apply $\mathsf{W}$ of Lemma 4 for $D_s$ and $E_s$, with error $\eta b$ and threshold $(2^{g+3}\tau)^2$.
4. Run forward, by applying $`B_{s'}`$ controlled on the value $s'$ of $K'$.

Let $`E'_j`$ project on "$`n(s')\ne n(s)`$, $I$ is in $|+\rangle$, and $`\Pi_{y,s'}`$ holds". Then the following hold.

(a) $`\mathsf{Amp}_j`$, $\Pi_j^0$ and $\Pi_j$ are diagonal in $H$ and $\mathsf{anc}$, and $\Pi_j^0$ reads only $y$ from $\mathsf{anc}$. Measuring $\Pi_j^0$ or $\Pi_j$ costs at most $4\kappa'$ runs.

(b) On $`E'_j`$, the output registers hold an accepted proof for the point $y$. Its challenges are those in $H$, except that $\omega_j$ is replaced by a seed of another class.

(c) For $v^0=\sum_y|y\rangle\otimes\Pi_y\phi\otimes|0\rangle$, which is the accepting state with only $y_R$ copied, $\Vert v^0-\Pi_j^0v^0\Vert^2\le 10\eta b$.

*Proof.* (a) $H$ and $\mathsf{anc}$ are used only as controls. Each gate of $\mathsf{W}$ is a phase on an acceptance check, conjugated by a $B$, and costs two runs. There are at most $\kappa'-1$ gates, so with steps 2 and 4, $`\mathsf{Amp}_j`$ costs at most $2\kappa'$ runs. $`E'_j`$ is diagonal in $\mathcal{A}$'s registers, so it commutes with $\mathsf{Eq}$, and $\Pi_j$ is indeed a projector.

(b) This is the definition of $`\Pi_{y,s'}`$.

(c) After step 2 the state lies in $`\mathrm{im}\,D_s`$. The second challenge has its work bits set to zero, which gains a factor $|\mathcal{S}|/|\Omega|=2^g$:

```math
D_sE_sD_s=2^gQ_sV'_sQ_s\otimes|0^g,+\rangle\langle 0^g,+|.
```

Take $\theta=2^{g+6}\tau^2$. Then $L_s$ is exactly the part below the threshold $2^g\theta=(2^{g+3}\tau)^2$, and $\sqrt{2^{-g}\theta}=8\tau$. Summing Lemma 6 over $y$, the weight below the threshold is at most $a(\mu+8\tau)\le 9\eta b$. Rejection has the operator $1-\mathsf{a}(D_sE_sD_s)$, so the part above the threshold adds at most $\eta bw_0\le\eta b$. ∎

### Several forks in a row

Lemma 7(c) speaks of one fork on an undisturbed state. The quantum union bound of [Gao](https://arxiv.org/abs/1410.5688) extends it to $k$ forks in a row, and our short proof telescopes as that of [O'Donnell and Venkateswaran](https://arxiv.org/abs/2103.07827) does. The second part of the next lemma explains step 3 of the extractor: measurements that are likely to pass, made forward and then backward, bring the state back close to where it started.

**Lemma 8 (union bound of Gao; palindrome).** (a) For projectors $P_1,\ldots,P_k$, a vector $v$ and $u=P_k\cdots P_1v$,

```math
\Vert v\Vert^2-\Vert u\Vert^2\le 4\sum_j\Vert v-P_jv\Vert^2.
```

(b) Let $C$ be a contraction and $F$ a projector with $Fv=v$. Put $s=\Vert Cv\Vert^2$ and $w=FC^{\dagger}Cv$. Then $\Vert v-w\Vert^2\le\Vert v\Vert^2-s$ and $\Vert v\Vert^2-\Vert w\Vert^2\le 2(\Vert v\Vert^2-s)$.

*Proof.* (a) For any vector $x$ and projector $P$,

```math
\mathrm{Re}\langle v|x-Px\rangle=\mathrm{Re}\langle v-Pv|x-Px\rangle\le\Vert v-Pv\Vert^2+\tfrac{1}{4}(\Vert x\Vert^2-\Vert Px\Vert^2).
```

Summing along the sequence gives $\Vert v\Vert^2-\mathrm{Re}\langle v|u\rangle\le\sum_j\Vert v-P_jv\Vert^2+\frac{1}{4}(\Vert v\Vert^2-\Vert u\Vert^2)$. The left side is at least $\frac{1}{2}(\Vert v\Vert^2-\Vert u\Vert^2)$.

(b) We have $\langle v|w\rangle=s$ and $\Vert w\Vert^2\le s$, so $0\le\Vert v-w\Vert^2=\Vert v\Vert^2-2s+\Vert w\Vert^2\le\Vert v\Vert^2-s$. The right inequality is the first claim, and the left one is the second. ∎

[A Lean file](../../lean/quantum-proofs/quantum-lattice-fold-extraction/ProjectionInequalities.lean) proves this lemma (`union_bound_complex`, `palindrome_complex`), and also the algebra of the planted key in Lemma 12 (`plant`, `view`).

## D. The extraction theorem

We give the theorem first for four rounds, with the constants that the later sections use. It has two *statistical conditions*, which say that lucky challenges are too rare for Grover's search to find, and four *computational hypotheses*, on the games of Section B.3.

**Theorem 1 (four rounds).** Take a protocol as in Section B.1 with $R=4$ and $k\le 11$, and a prover with $q$ queries. Let $`0<b\le 1`$, and put $a=4(q+1)(q+4)$, $\tau=b/(2560ka)$,

```math
\kappa=16\ln(2\sqrt{768/b})\sqrt{a/b}+2,\qquad\kappa'=\frac{\ln(2\sqrt{2560k/b})}{2^{g+3}\tau}+2.
```

Suppose that $\mu\le\tau$ and $16\kappa^2\varepsilon\le 1$. Suppose also that, at $`t^{*}=1+4(2k-1)\kappa'+\kappa`$ runs, of which the first stage of a game on digests takes one,

- digests collapse, with $\mathrm{Adv}^h\le 2^{-12}b$;
- responses collapse, with $\mathrm{Adv}^z\le 2^{-10}b$;
- collisions are rare, with $\mathrm{CR}\le 2^{-15}b$;
- views $(\alpha,\varphi)$-collapse at $k$ moments, with $\alpha=2^{-9}b$ and $\varphi=\sqrt{b}/8$.

Then the probability that $\Pi$ accepts and the extractor does not succeed is at most $0.88b$.

For large $q$, the statistical conditions read

```math
b\ge 10240\,kq^2\mu\qquad\text{and}\qquad b\ge 2^{14}\ln^2(2\sqrt{768/b})\,q^2\varepsilon.
```

The factor before $q^2\varepsilon$ is $2^{18.0}$ at $b=1$ and $2^{20.9}$ at $b=2^{-20}$. The number of runs is $`t^{*}\approx 2^{c-g}q^2/b`$. For $k=8$ and $k=10$, the exponent $c$ is 21.7 and 22.4 at $b=1$, and 22.9 and 23.6 at $b=2^{-20}$. A large $b$ covers more queries and says less: $b=1$ excludes only provers that win without a witness more than 88% of the time.

This form follows from a general one, which keeps the terms apart.

**Theorem 1 (general form).** Take $\eta,b,\tau,\kappa'$ as in Lemma 7 and $\tau_0,\beta_0,\kappa$ as in Lemma 5, with $\mu\le\tau$ and $16\kappa^2\varepsilon\le 1$. Let the bounds $\mathrm{Adv}^h,\mathrm{Adv}^z,\mathrm{CR},\alpha,\varphi$ hold at $`t^{*}=1+4(2k-1)\kappa'+\kappa`$ runs, with a first stage of one run for $\mathrm{Adv}^h$ and $\mathrm{CR}$. Put

```math
r_0=40k\eta b+\mathrm{Adv}^z+R\,\mathrm{Adv}^h,\qquad s_0=(\sqrt{r_0}+\sqrt{(k-1)\mathrm{CR}})^2+\mathrm{CR},
```

```math
\gamma_1=\frac{(\sqrt{a\tau_0+(R-1)\beta_0}+\sqrt{(R-1)s_0})^2}{R-1}+\mathrm{Adv}^h.
```

Then the probability that $\Pi$ accepts and the extractor does not succeed is at most

```math
(\sqrt{2s_0+\alpha}+\varphi)^2+\frac{16}{7}\Big((R-1)(\sqrt{\gamma_1+\alpha}+\varphi)^2+\binom{R-1}{2}\mathrm{Adv}^h\Big).
```

The extractor itself, without step 3, uses $1+4k\kappa'$ runs.

The first term bounds the probability that the extractor stops early, and the second that it finishes with views that are not a witness.

*Proof.* We begin with an extractor that measures neither $M_1$ nor the views. Steps (i) to (iii) show that its forks succeed, and that it ends close to the state in which it began. Steps (iv) and (v) put the measurements back. The state may then be far from where it began, but efficient tests still behave much as before. Step (vi) uses the freshness test to rule out a non-witness.

Let $v'$ be $v$ with $y_1$ measured, and let $v_1$ be $v'$ with $\mathsf{anc}$ written and the ancillas zero. Put $u_j=\Pi_j\cdots\Pi_1v_1$ and $u_j^0=\Pi_j^0\cdots\Pi_1^0v_1$, and let $s=\Vert u_k\Vert^2$ be the weight with which all $k$ forks succeed.

(i) *The forks succeed, if we ignore collisions.* We show that $w_0-\Vert u_k^0\Vert^2\le r_0$. The $\Pi_j^0$ never touch the copies of $M_1,\ldots,M_R$ and $z$, use the copy of $y_R$ only as a control, and are diagonal in $H$. So the left side is the weight of the test "some $\Pi_j^0$ rejects", applied to $v$ after measuring $y_R,\rho_1,\ldots,\rho_R,M_1,\ldots,M_R,z$ in this order.

We remove the last $R+1$ measurements, starting from the end. Before $z$ is measured, $c$ and $`U^{*}=U_0+\sum_ic_iU_i`$ are classical, and on $`\mathrm{im}\,\Pi`$ the register is valid for this label. So removing that measurement costs $\mathrm{Adv}^z$. Before each $M_r$ the digest is classical, so each of those costs $\mathrm{Adv}^h$, in a game whose first stage is the one run that prepares $v$. What remains is the weight of rejection on $v^0$, which is at most $40k\eta b$ by Lemmas 7(c) and 8(a).

(ii) *Collisions change little.* We show that $w_0-s\le s_0$. First, the copy of the proof stays valid. Consider the statement that $\mathsf{anc}$ holds valid full preimages of the $d_1,d_R$ in its $y_R$, and that its $z$ meets $\mathsf{Val}$ and both equations, for its $M_1,M_R$ and the challenges in $H$. This is diagonal in $(\mathsf{anc},H)$ and holds on $v_1$, so by Lemma 7(a) it holds throughout. Call it the *invariant*.

The difference $C_j=\Pi_j^0-\Pi_j$ is a projector. Make the three-outcome measurements $(\Pi_j,C_j,1-\Pi_j^0)$ in order, continuing on the first outcome. On the outcome $C_j$, just before $`\mathsf{Amp}_j^{\dagger}`$, the outputs and $\mathsf{anc}$ hold two distinct valid full preimages of $d_1$ or of $d_R$. So in

```math
w_0-s=\sum_j\Vert(1-\Pi_j^0)u_{j-1}\Vert^2+\sum_j\Vert C_ju_{j-1}\Vert^2,
```

the second sum is at most $\mathrm{CR}$. The first stage can output the digests and preimages in $\mathsf{anc}$ after one run, since all these measurements are diagonal in $\mathsf{anc}$.

We compare the first sum with step (i). From $`u_j^0-u_j=\Pi_j^0(u_{j-1}^0-u_{j-1})+C_ju_{j-1}`$ we get

```math
u_{j-1}^0-u_{j-1}=\sum_{i<j}\Pi_{j-1}^0\cdots\Pi_{i+1}^0C_iu_{i-1}.
```

The map $`\mathsf{Rej}_i:x\mapsto\bigoplus_{j>i}(1-\Pi_j^0)\Pi_{j-1}^0\cdots\Pi_{i+1}^0x`$ lists the rejecting branches of a sequence of measurements, so it is a contraction. The first sum is the weight of

```math
\bigoplus_j(1-\Pi_j^0)u_{j-1}=\mathsf{Rej}_0v_1-\sum_{i<k}\mathsf{Rej}_iC_iu_{i-1},
```

and by step (i) and Cauchy–Schwarz this vector has norm at most $\sqrt{r_0}+\sqrt{(k-1)\mathrm{CR}}$.

(iii) *The state returns to the start.* Let $`w=\mathsf{Fin}\,\Pi_1\cdots\Pi_k\cdots\Pi_1v_1`$. As $`\mathsf{Fin}\,v_1=v_1`$, Lemma 8(b) gives $\Vert v_1-w\Vert^2\le s_0$ and $w_0-\Vert w\Vert^2\le 2s_0$. Subtracting the outputs from $\mathsf{anc}$ is unitary. It maps $v_1$ to $v'$, and $w$ to some $`w'\in\mathrm{im}\,\Pi`$, both with $\mathsf{anc}=0$. So $w'$ is nearly as fresh as $v'$: by Lemma 5(b) and (c), and since $\Gamma\le R-1$,

```math
\langle w'|\Gamma|w'\rangle^{1/2}\le\sqrt{a\tau_0+(R-1)\beta_0}+\sqrt{(R-1)s_0}.
```

(iv) *Measuring the first message.* On $v_1$, measuring the output $M_1$ is the same as measuring its copy in $\mathsf{anc}$. That measurement commutes with every $\Pi_j$ and with $\mathsf{Fin}$, and on $`\mathrm{im}\,\mathsf{Fin}`$ it is again the measurement of the output. So with $M_1$ measured at the start, the weight of rejection is still at most $2s_0$, and the final state is $w'$ with its output $M_1$ measured. In $v'$ the digest $d_1$ is classical and the register is valid. So an adversary can send it there, and go on to write $\mathsf{anc}$, fork, return and apply the test $\Gamma/(R-1)$. The measurement therefore costs $\mathrm{Adv}^h$, and the test has weight at most $\gamma_1$.

(v) *Measuring the views.* Now $U_1,\ldots,U_k$ are classical. On $`E'_j\mathsf{Eq}`$, the invariant and Lemma 7(b) give two valid responses with the same $x$, $m_1$, $m_R$ and $`\rho_1,\ldots,\rho_{R-1}`$, and hence the same $\mathsf{Ev}$. Their challenges differ only in coordinate $j$, where they come from different classes. Subtracting the verifier's equations shows that $`(z-z',c_j-c'_j)`$ is an opening of $U_j$, and that its view satisfies $`\mathsf{Com}\,W_j=U_j`$ and $`\mathsf{Ev}\,W_j=Y_j`$.

An adversary in the view game computes this pair into a fresh register, submits it and uncomputes it. World 0 is then the process of step (iv), and world 1 is the real extractor. Consider the two tests "some step rejects" and "$`\mathsf{Fin}`$ passes, and then the test $\Gamma/(R-1)$ outputs 1". Neither reads $W$, and each takes at most $`t^{*}`$ runs. So for the real extractor the first has weight at most $(\sqrt{2s_0+\alpha}+\varphi)^2$, and the second at most

```math
\gamma_2=(\sqrt{\gamma_1+\alpha}+\varphi)^2.
```

(vi) *A fresh state yields a witness.* Let $u$ be the final state on the event "$`\mathsf{Fin}`$ passed and $W$ is not a witness", and let $p$ be its weight. The event is efficient and depends only on measured values, so $\langle u|\Gamma|u\rangle\le(R-1)\gamma_2$.

The equations for $W$ are diagonal in $\mathsf{anc}$, $H$ and the record of $W$. So they survive until $\mathsf{Fin}$, which transfers them to the outputs, and $\Pi$ gives $\mathsf{Vis}$. By the round-by-round property, every basis state in $u$ has $`\rho_j\in\mathrm{Bad}_j`$ for some $`j<R`$. Hence $p\le\sum_jp_j$, where $p_j$ is the weight of that diagonal event.

Lemma 5(d) needs a fixed set. So fix $j$ and measure $`y_j,\rho_1,\ldots,\rho_{j-1},M_2,\ldots,M_j`$, which leaves $p_j$ unchanged. Each resulting branch $u_o$ lies in one $`\mathrm{im}\,\Pi_y`$ and has a fixed $`\mathrm{Bad}_j`$, and the lemma gives

```math
p_j\le 2\sum_o\langle u_o|F_j|u_o\rangle+2\kappa^2\varepsilon_jp.
```

Now remove these measurements again. As in step (iv), those of $y_j$ and $M_2,\ldots,M_j$ may be made on $v$, because $\mathsf{anc}$ holds copies of these values and every step up to $\mathsf{Fin}$ is diagonal in it. There the measurements of $M_j,\ldots,M_2$ go in that order, by $j-1$ collapsing games whose second stage runs the extractor and the test $F_j$, and outputs 0 off the event. The rest go by Lemma 5(c). Thus $\sum_o\langle u_o|F_j|u_o\rangle\le\langle u|F_j|u\rangle+(j-1)\mathrm{Adv}^h$. Summing over $j$, and using $16\kappa^2\varepsilon\le 1$,

```math
p\le 2(R-1)\gamma_2+2\binom{R-1}{2}\mathrm{Adv}^h+\frac{p}{8}.
```

Solve for $p$, and add the weight of rejection from step (v). ∎

Every game on digests above hands over its register before the first fork. [A small model](../../code/quantum-proofs/quantum-lattice-fold-extraction/early_measurements.py) confirms the four moves that allow this, in steps (i), (ii), (iv) and (vi), and shows that the last fails if $\mathsf{anc}$ omits the middle messages.

**Constants.** It remains to derive the four-round form, and we can reach the same bound for any $R$ and $k$, at the cost of factors polynomial in them. Let $\bar{r}=\max(1,(R-1)/3)$, and take $\eta=1/(2560k\bar{r})$, $\tau_0=b/(256a)$ and $\beta_0=b/(768\bar{r})$. Suppose that

```math
\mathrm{Adv}^h\le 2^{-12}b\min\Big(1,\frac{3}{\binom{R-1}{2}}\Big),\qquad\mathrm{Adv}^z\le\frac{2^{-10}b}{\bar{r}},\qquad\mathrm{CR}\le\frac{2^{-15}b}{\bar{r}}\min\Big(1,\frac{10}{k-1}\Big),
```

and that $\alpha\le 2^{-9}b/\bar{r}$ and $\varphi^2\le b/(64\bar{r})$, where a minimum with a zero denominator is 1. For $R=4$ and $k\le 11$ these are the hypotheses of the four-round form. We claim that the bound is then at most $0.88b$.

For $R=4$, in units of $b$, we have $r_0\le 1/64+1/512$ and $s_0\le 0.02255$, so the first term is at most $0.1170$. Next, $a\tau_0+3\beta_0=1/128$ gives $\gamma_1\le 0.04097$ and $\gamma_2\le 0.1104$. The total is at most $`0.1170+\frac{16}{7}(0.3312+0.0008)<0.878`$.

For $R>4$ we have $3R/\binom{R-1}{2}\le 4/\bar{r}$. So $r_0$, $s_0$, $\gamma_1$, $\alpha$, $\varphi^2$ and $\gamma_2$ are at most $1/\bar{r}$ times their values for four rounds, which makes up for $R-1=3\bar{r}$. For $`R<4`$, the quantities $(R-1)\gamma_1$ and $`(R-1)\gamma_2=(\sqrt{(R-1)(\gamma_1+\alpha)}+\sqrt{R-1}\,\varphi)^2`$ only shrink.

## E. Short preimages collapse

Suppose that a prover holds $|x\rangle+|x'\rangle$, for two short vectors with $Bx=Bx'$ modulo $p$. Measuring the register has the same effect as randomizing the phase between the two terms. Now give each term a phase by its inner product with a vector $u$, so that the phase between them shifts by $2\pi\langle u,x-x'\rangle/p$. If $u$ is uniform, this is the measurement. If $u$ is an LWE sample $B^{\top}s+\epsilon$, the secret cancels and only $\langle\epsilon,x-x'\rangle$ is left.

With very narrow noise, that shift would be negligible and we would be done. But narrow noise calls for a matrix with more rows, so we take wide noise and correct for it. On average, Gaussian noise damps the interference between the two terms by a factor very close to $\mathsf{g}(x-x')$, for a Gaussian function $\mathsf{g}$. By the parallelogram law,

```math
\mathsf{g}(x-x')\,\mathsf{g}(x+x')=\mathsf{g}(x)^2\,\mathsf{g}(x')^2.
```

So the reduction adds a second damping, by $\mathsf{g}(x+x')$, which it can arrange by sometimes flipping its answer. The total is then a product of one factor for $x$ and one for $x'$, and rejection sampling levels these out. What remains is a constant, which only scales the advantage.

[Liu and Zhandry](https://eprint.iacr.org/2019/262) show that such a map collapses for a superpolynomial modulus, and [Liu, Montgomery and Zhandry](https://eprint.iacr.org/2022/1620) (Theorem 5) extend this to any modulus, for a Euclidean bound and Gaussian noise, and their reduction already flips its answer to cancel the damping. [Jackson, Miller and Wang](https://eprint.iacr.org/2023/1968) (Proposition 4) carry that proof to modules, and lose a factor of 4 under worst-case bounds on the coefficients. [Poremba](https://eprint.iacr.org/2022/295) treats Gaussian superpositions, and [Albrecht et al.](https://eprint.iacr.org/2022/941) a lattice vector commitment. The version below has an explicit loss of 4 in the Euclidean norm, with noise as wide as a constant times $p$ over the norm bound.

### The bound

Let $p$ be an odd prime, and write $|\cdot|$ for the Euclidean norm. Let $`\chi_{\sigma}`$ be the distribution on $\mathbb{Z}$ with probabilities proportional to $e^{-j^2/2\sigma^2}$. Let $`\mathrm{Adv}_{\mathrm{LWE}}`$ be the advantage of telling $(B,B^{\top}s+\epsilon)$ from $(B,u)$, where $`B\in\mathbb{F}_p^{n\times M}`$, $s$ and $u$ are uniform and $`\epsilon\sim\chi_{\sigma}^M`$.

**Theorem 3 (short preimages collapse).** Let $\sigma\ge 1$, $\beta\le p/8$ and $\xi=e^{-4\pi^2\sigma^2\beta^2/p^2}$. Consider a collapsing game whose label fixes a value $U$ and a center $x_0\in\mathbb{R}^M$, and whose valid values are among the $x\in\mathbb{Z}^M$ with $Bx=U\bmod p$ and $|x-x_0|\le\beta$. Its gap is at most

```math
\mathrm{Adv}_{\mathrm{LWE}}/\xi^2+4Me^{-\pi^2\sigma^2},
```

for a reduction that adds $O(M)$ arithmetic operations. The probability of finding two distinct valid values for one label is at most twice such a gap.

We will take $\sigma=p\sqrt{\ln 2}/(2\pi\beta)$, so that $\xi=1/2$ and the reduction loses a factor of 4.

*Proof.* Put $y=x-x_0$ and $\mathsf{g}(y)=e^{-2\pi^2\sigma^2|y|^2/p^2}$, so that $\mathsf{g}(y)^2\ge\xi$ on valid values. Let $\varrho$ be the density matrix after the validity check, with blocks $`\varrho_{x,x'}`$ and trace at most 1, and let $\varrho^{\mathrm{m}}$ be its measured version. Let $O$ be the adversary's final observable, which is $+1$ on output 0 and $-1$ on output 1. The gap is $`\frac{1}{2}|\mathrm{tr}\,O\varrho-\mathrm{tr}\,O\varrho^{\mathrm{m}}|`$, with $B$ and the label averaged inside the absolute value.

*The reduction* receives $(B,u)$ and plays the challenger. After the validity check, it does the following.

1. Filter the register, keeping $x$ with amplitude $\mathsf{f}(y)=\xi/\mathsf{g}(y)^2\le 1$. On rejection, output 0.
2. Draw a real Gaussian vector $\epsilon'$ of deviation $\sigma$, and put $\vartheta(y)=2\pi\langle\epsilon',y\rangle/p$. Apply the measurement with operators $\cos\vartheta$ and $i\sin\vartheta$, for the outcomes $b'=0$ and $b'=1$.
3. Apply the phase $\varpi^{\langle u,x\rangle}$, where $\varpi=e^{2\pi i/p}$.
4. Return the register, and output the adversary's bit plus $b'$ modulo 2.

The output is 1 with probability $`(w_{\mathrm{f}}-\Sigma)/2`$, where $`w_{\mathrm{f}}`$ is the weight that passes the filter and $\Sigma$ is the expectation of $(-1)^{b'}O$ on that part. Only $\Sigma$ depends on $u$. Steps 1 to 3 are diagonal in $x$, so $\Sigma$ is $`\mathrm{tr}\,O\varrho`$ with each block $`\varrho_{x,x'}`$ multiplied by a number $\mathsf{K}(x,x')$. With its sign, step 2 contributes

```math
\mathbb{E}[\cos\vartheta(y)\cos\vartheta(y')-\sin\vartheta(y)\sin\vartheta(y')]=\mathbb{E}\cos\vartheta(y+y')=\mathsf{g}(y+y'),
```

and so

```math
\mathsf{K}=\mathsf{f}(y)\,\mathsf{f}(y')\,\mathsf{g}(y+y')\,\mathbb{E}_u\varpi^{\langle u,x-x'\rangle}.
```

*If $u$ is uniform,* only $x=x'$ survives, since valid values differ by at most $p/4$ in each coordinate and so stay distinct modulo $p$. There $\mathsf{K}=\mathsf{f}(y)^2\mathsf{g}(2y)=\xi^2$. Thus $`\Sigma=\xi^2\,\mathrm{tr}\,O\varrho^{\mathrm{m}}`$.

*If $u$ is an LWE sample,* then $\langle B^{\top}s,x-x'\rangle=0$ modulo $p$, and $\epsilon$ is independent of $\varrho$. Continuous noise would give $\mathsf{K}=\xi^2$ everywhere, and it remains to bound the effect of its being discrete. Put $c'=2\pi^2\sigma^2$ and $`\Theta=\sum_{j\in\mathbb{Z}}e^{-c'j^2}`$. Poisson summation gives $`\mathbb{E}_{j\sim\chi_{\sigma}}e^{2\pi ij\theta}=\Theta^{-1}\sum_je^{-c'(\theta-j)^2}`$, and on multiplying over the coordinates,

```math
\mathsf{K}=\xi^2\,\Theta^{-M}\sum_{j\in\mathbb{Z}^M}e^{-c'|j|^2}\,e^{2c'\langle j,y\rangle/p}\,e^{-2c'\langle j,y'\rangle/p}.
```

The coordinates of $y/p$ are at most $1/8$ in size. So the last two factors multiply $\varrho$ on the left and right by diagonal operators of norm at most $e^{c'\sum_i|j_i|/4}$, and term $j$ has trace norm at most $\prod_i\iota^{2j_i^2-|j_i|}$, where $\iota=e^{-\pi^2\sigma^2}$. Put $`\epsilon_1=2\sum_{j\ge 1}\iota^{2j^2-j}\le 2.001\iota`$. The terms $j\ne 0$ sum to at most $\epsilon_M=(1+\epsilon_1)^M-1$, and also $1-\Theta^{-M}\le\epsilon_M$. Hence $`|\Sigma-\xi^2\,\mathrm{tr}\,O\varrho|\le 2\xi^2\epsilon_M`$.

Comparing the two cases gives $`\mathrm{Adv}_{\mathrm{LWE}}\ge\xi^2(\mathrm{gap}-\epsilon_M)`$. If $M\epsilon_1\le 1$, then $\epsilon_M\le(e-1)M\epsilon_1\le 4M\iota$. Otherwise $4M\iota>1$ and the claim is trivial.

*Collisions.* Given distinct valid $x$ and $x'$, submit $(|x\rangle+|x'\rangle)/\sqrt{2}$ and then test for that vector. The test passes with probability 1 if the register was left alone, and $1/2$ if it was measured. ∎

### Rings, responses and digests

Let $`\mathcal{R}_p=\mathbb{Z}_p[X]/(X^d+1)`$, with $d$ a power of two, and read vectors over it as vectors of coefficients. The transpose of multiplication by a ring matrix $B$ is multiplication by its conjugate transpose $`B^{*}`$ (under $X\mapsto X^{-1}$), which is uniform when $B$ is. Of $B$ and $s$, the proof used only that $\langle B^{\top}s,x-x'\rangle=0$. So it holds for any distribution of $s$, and with Module-LWE samples $`(B^{*},B^{*}s+\epsilon)`$ in place of LWE.

Our commitment matrix has the form $B=[A\mid I]$. For it, start from a sample $`(A^{*},b_1)`$ in *normal form*, where the secret is distributed like the noise. Draw $u_2$ uniformly and put $`u_1=A^{*}u_2+b_1`$. If $b_1$ is uniform, so is $u=(u_1,u_2)$. If $`b_1=-A^{*}\epsilon_2+\epsilon_1`$, then $`u=B^{*}s+(\epsilon_1,\epsilon_2)`$, where $s=u_2-\epsilon_2$ is uniform and independent of the noise. So Theorem 3 bounds $\mathrm{Adv}^z$ for the commitment of Section F, with the center $\mu(c)$ defined there.

For digests, we shorten each message by two such maps, the *digest levels*, and hash only the result. A chain of collapsing maps collapses.

**Lemma 9 (digest chain).** Let a full preimage be $`M_r=(m_r,\mathsf{b}_r,\nu_r)`$, where $m_r$ is a vector of integer digits within a fixed radius of a fixed center, and the bit string $`\mathsf{b}_r`$ encodes integers that equal $`B_{1,r}m_r`$ modulo $p$. Let $`\pi_r=B_2\mathsf{b}_r\bmod p`$, in canonical form. The keys $`B_{1,r}`$ and $B_2$ are independent, and may be ring matrices. Let $`\mathrm{gap}_{1,r}`$, $`\mathrm{gap}_2`$ and $`\mathrm{gap}_h`$ be the collapsing gaps of these maps and of $h$, and let $`\mathrm{CR}_h`$ bound the probability of winning the collision game for $h$ alone. Then, with the same two stages against $h$ and the total time against the keyed maps,

```math
\mathrm{Adv}^h\le\mathrm{gap}_h+\mathrm{gap}_2+\max_r\mathrm{gap}_{1,r},\qquad\mathrm{CR}\le\mathrm{CR}_h+2(\mathrm{gap}_2+\mathrm{gap}_{1,1}+\mathrm{gap}_{1,R}).
```

A short message skips the first level, and a short string is padded with zeros. In Theorem 3, a bit has center $1/2$ and padding has center 0. Validity includes the length of every string, which $\mathsf{id}$ and $r$ fix, so that padding is injective and the centers are known.

*Proof.* Insert the measurements starting from the digest, so that each makes the next label classical. First measure $(\pi_r,\nu_r)$ under the label $d_r$, by computing it into a register and uncomputing it afterward. Then measure $`\mathsf{b}_r`$ under the label $\pi_r$, and then $m_r$ under the label $`\mathsf{b}_r`$. The last hybrid measures $M_r$. The string $`\mathsf{b}_r`$ needs no canonical form, since two encodings of the same residues are distinct inputs of $B_2$.

Two distinct valid full preimages collide under the last map at which their inputs differ. Apply the last claim of Theorem 3 to each key. ∎

## F. Views collapse

The phases of Theorem 3 are mild only on short vectors, and a view need not be short. But there is another way to make a measurement harmless, which is to have the commitment determine its outcome. A compressing commitment cannot determine a whole column. It can determine a small part, though, and the key can hide which part. [Lai, Malavolta and Spooner](https://eprint.iacr.org/2022/889) (Lemmas 6 and 7) show in this way that short vectors collapse, with a key that binds one hidden position. We bind a hidden linear function, and do so for quotients.

Split $\mathsf{Com}=[A\mid I]$ into $n$ top rows and $t$ extra rows, so that a vector $x=(x_1,x_2,x_3)$ has the commitment

```math
U_{\mathrm{top}}=A_{\mathrm{top}}x_1+x_2,\qquad U_{\mathrm{bot}}=A_{\mathrm{bot}}x_1+x_3.
```

In the proof, we *plant* a random vector $\ell$ in the extra rows. That is, we set $`A_{\mathrm{bot}}=SA_{\mathrm{top}}+E+\Delta\ell^{\top}`$, for short $S,E$ and a random vector $\Delta$. Under Module-LWE this still looks uniform, and now

```math
U_{\mathrm{bot}}-SU_{\mathrm{top}}=\Delta(\ell\cdot x_1)+(Ex_1-Sx_2+x_3).
```

For short $x$, this is a multiple of $\Delta$ plus short noise. If $t$ is large enough, the multiples of $\Delta$ lie far apart, and the commitment determines $\ell\cdot x_1$. To compare the views of two openings $(\bar{z},\bar{c})$ and $(\bar{z}',\bar{c}')$ of one commitment, clear their denominators. The vector $x=\bar{c}'\bar{z}-\bar{c}\bar{z}'$ is fairly short and its commitment is zero, so $\ell\cdot x_1=0$. This says that $\ell$ takes the same value on both views.

Every extra row lengthens every commitment, so the work lies in bounding the noise tightly. There are two obstacles.

**The prover chooses its opening after seeing the key,** so the opening is not independent of $S$ and $E$. We draw $(S,E)$ as a sum of two independent halves. Either half alone makes the key look uniform, and so hides the other. Each half therefore acts on an efficient prover's opening like independent noise.

**The noise is not round,** because multiplying by a ring element stretches some directions more than others. A ball that contains it would be mostly empty. We count points in an ellipsoid that fits it, and take a union bound over the possible shapes.

### The setting and the theorem

**The ring.** Let $d\ge f>1$ be powers of two, and let the prime $p$ be $2f+1$ modulo $4f$. [Lyubashevsky and Seiler](https://eprint.iacr.org/2017/523) (Corollary 1.2) show that $X^d+1$ then splits modulo $p$ into $f$ irreducible factors $X^{d/f}-r_s$. So $`\mathcal{R}_p`$ is a product of $f$ fields, its *slots*, each of size $Q=p^{d/f}$. We plant in one slot at a time, and write $J_s$ for the ideal of elements that vanish outside slot $s$.

Let $`K_{\mathbb{R}}=\mathbb{R}[X]/(X^d+1)`$, and let $\zeta$ run over the $d$ complex roots of $X^d+1$. Multiplication acts on the values at each root separately. For a vector $x$ over $`K_{\mathbb{R}}`$, Parseval's identity gives $`|x|^2=\mathrm{avg}_{\zeta}|x(\zeta)|^2`$.

**The commitment.** The matrix $A$ is uniform in $`\mathcal{R}_p^{(n+t)\times m}`$. Each challenge has an integer representative with $|c_i|^2\le\tau_c$, where $`4\sqrt{\tau_c}<p`$. Columns have a fixed center $\mu^{\circ}$, with coefficients in $\frac{1}{2}\mathbb{Z}$, and a response has the center $\mu(c)=(\sum_ic_i)\mu^{\circ}$. The predicate $\mathsf{Val}(z,c)$ implies that $z$ has a representative with $|z-\mu(c)|\le\beta\le p/8$.

The set $\mathcal{O}$ consists of the pairs $(\bar{z},\bar{c})$, with $\bar{c}$ a unit, that have representatives with

```math
|\bar{c}|\le 2\sqrt{\tau_c}\qquad\text{and}\qquad|\tilde{z}|\le 2\beta,\quad\text{where }\tilde{z}=\bar{z}-\bar{c}\mu^{\circ}.
```

These representatives are unique, and $\mathcal{O}$ contains all the differences that Section B.1 requires. A view of $U$ splits as $(W^{(1)},W^{(2)})$, with $`W^{(1)}\in\mathcal{R}_p^m`$ and $W^{(2)}=U-AW^{(1)}$. So it is enough to measure $W^{(1)}$.

**The assumption.** Let $\chi$ be a distribution on $\mathbb{Z}$ that is subgaussian with parameter $\gamma$, meaning that $`\mathbb{E}\,e^{\theta j}\le e^{\gamma^2\theta^2/2}`$ for all real $\theta$. The centered binomial distribution of variance 1 has $\gamma=1$. Let $\mathrm{Adv}^{\mathrm{M}}$ be the advantage of telling $`(A_{\mathrm{top}},\mathbf{s}A_{\mathrm{top}}+\epsilon)`$ from uniform, where $\mathbf{s}$ and $\epsilon$ have coefficients from $\chi$. This is Module-LWE in normal form, of rank $n$ with $m$ samples.

**The planted key** $\mathsf{K}(s,\ell)$ has $`A_{\mathrm{bot}}=SA_{\mathrm{top}}+E+\Delta\ell^{\top}`$, with $\ell$ uniform in $`\mathcal{R}_p^m`$ and $\Delta$ uniform in $J_s^t$. Here $(S,E)=(S_0,E_0)+(S_1,E_1)$, and both halves have independent coefficients from $\chi$. This key occurs only in the proof.

**The error terms.** Let $N=td$ be the dimension of the noise, and fix $u>0$, so that $e^{-u}$ is the tail probability that we allow. Let $\varrho_1$ be a rational number that is at least $\gamma\sqrt{N+2\sqrt{Nu}+2u}$. We need four quantities.

- $`B_{*}=8\sqrt{\tau_c}\,\beta`$ bounds the size of $\bar{c}'\bar{z}-\bar{c}\bar{z}'$, averaged over the roots.
- $\varrho=2\varrho_1+1$ is the factor by which we let an opening's noise exceed the opening.
- $\mathrm{cnt}(r)=2(2\pi er^2/N)^{N/2}$ plays the part of the volume of a ball of radius $r$.
- $\lambda=\gamma_f^{1/2}p^{1-1/f}$ measures how coarse a lattice the representatives of $J_s$ form. Here $\gamma_f$ is Hermite's constant, and $\gamma_2=2/\sqrt{3}$.

We will round the shape of an ellipsoid to multiples of $`B_{*}/J`$, for an integer $J\ge 1$ with $`\sqrt{2}\varrho\sqrt{2\pi/N}\,B_{*}/J\ge\lambda\sqrt{\ln(4N)/\pi}`$. Put

```math
\delta=Q\binom{(d/2)(J+1)}{d/2}\frac{\mathrm{cnt}(\sqrt{2}\varrho(1+1/J)B_{*})}{p^N},\qquad\psi=2(t\,\mathrm{Adv}^{\mathrm{M}}+e^{-u})+\delta.
```

The term $\delta$ bounds the probability that some nonzero multiple of $\Delta$ could pass for noise. Its three factors count the multiples, count the shapes, and bound the probability that one multiple falls in one ellipsoid.

**Theorem 2 (views collapse).** In this setting and under the uniform key, views $(\alpha,\varphi)$-collapse at $k$ moments, with

```math
\alpha=kf(2t\,\mathrm{Adv}^{\mathrm{M}}+1/Q),\qquad\varphi=kf\sqrt{2\psi}.
```

The reductions run the game once and add polynomially many ring operations.

### Two estimates

An ellipsoid holds about as many lattice points as its volume suggests, provided that none of its axes is too short. The volume depends on the geometric mean of the axes, so a few long ones do little harm.

**Lemma 10 (point count).** Let $`\hat{g}\in K_{\mathbb{R}}`$ have positive real values $\hat{g}(\zeta)$, with minimum $`g_{\mathrm{min}}`$ and geometric mean $\bar{g}$. Suppose that $`r\sqrt{2\pi/N}\,g_{\mathrm{min}}\ge\lambda\sqrt{\ln(4N)/\pi}`$. Then a uniform element of $J_s^t$ has an integer representative $y$ with $|y/\hat{g}|\le r$ with probability at most $\mathrm{cnt}(r\bar{g})/p^N$.

*Proof.* Let $\mathcal{L}\subset\mathbb{Z}^N$ be the lattice of representatives of $J_s^t$, so that $\det\mathcal{L}\cdot|J_s|^t=p^N$. We will count by Poisson summation, which needs a bound on a Gaussian sum over the dual lattice.

*Short vectors.* Put $Y=X^{d/f}$, and write an element as $`\sum_{i<d/f}X^ix_i(Y)`$. It vanishes in slot $s'$ exactly when every $`x_i(r_{s'})`$ is 0 modulo $p$. So $\mathcal{L}$ is an orthogonal sum of $N/f$ copies of an ideal of index $p^{f-1}$ in $\mathbb{Z}[Y]/(Y^f+1)$. A shortest nonzero element $x$ of that ideal has norm at most $\lambda$, and $x,Yx,\ldots,Y^{f-1}x$ are independent and of equal norm. Hence $\mathcal{L}$ contains independent vectors $b_1,\ldots,b_N$ of norm at most $\lambda$.

*The dual sum.* A vector $w$ of the dual $`\mathcal{L}^{*}`$ is determined by the integers $j_i=\langle w,b_i\rangle$. With the Gram–Schmidt vectors $`\tilde{b}_i`$, we have $`|w|^2=\sum_i(j_i-\kappa_i)^2/|\tilde{b}_i|^2`$, where $`|\tilde{b}_i|\le\lambda`$ and $\kappa_i$ depends only on $`j_1,\ldots,j_{i-1}`$. A shifted Gaussian sum over $\mathbb{Z}$ is largest at shift 0, because its Fourier coefficients are positive. So for $\sigma'\ge\lambda\sqrt{\ln(4N)/\pi}$, summing from $j_N$ down to $j_1$ gives

```math
\sum_{w\in\mathcal{L}^{*}}e^{-\pi\sigma^{\prime 2}|w|^2}\le\Big(\sum_{j\in\mathbb{Z}}(4N)^{-j^2}\Big)^N\le\Big(1+\frac{2}{4N-1}\Big)^N<2.
```

*The count.* Multiplication by $\hat{g}$ is self-adjoint, with eigenvalues $\hat{g}(\zeta)$. So $\mathcal{L}/\hat{g}$ has determinant $\det\mathcal{L}/\bar{g}^N$ and dual $`\hat{g}\mathcal{L}^{*}`$, and $`|\hat{g}w|\ge g_{\mathrm{min}}|w|`$. Take $\sigma_0^2=2\pi r^2/N$ and $`\sigma'=\sigma_0g_{\mathrm{min}}`$. By Poisson summation, the number of points of $\mathcal{L}/\hat{g}$ of norm at most $r$ is at most

```math
e^{\pi r^2/\sigma_0^2}\sum_{x\in\mathcal{L}/\hat{g}}e^{-\pi|x|^2/\sigma_0^2}\le\frac{2e^{N/2}\sigma_0^N\bar{g}^N}{\det\mathcal{L}}=\frac{\mathrm{cnt}(r\bar{g})}{\det\mathcal{L}}.
```

Divide by $|J_s|^t$. ∎

For the size of the noise, we use a case of a tail bound by [Hsu, Kakade and Zhang](https://arxiv.org/abs/1110.2842).

**Lemma 11 (tail; Hsu, Kakade and Zhang).** Let $x$ have independent coordinates from $\chi$, and let $L$ be a real matrix with $N$ rows and operator norm at most 1. Then $\Pr[|Lx|^2>\gamma^2(N+2\sqrt{Nu}+2u)]\le e^{-u}$.

*Proof.* For a standard Gaussian vector $\mathsf{n}$ in $\mathbb{R}^N$ and $`0<\theta<\frac{1}{2}`$,

```math
\mathbb{E}\,e^{\theta|Lx|^2/\gamma^2}=\mathbb{E}\,e^{\sqrt{2\theta}\langle L^{\top}\mathsf{n},x\rangle/\gamma}\le\mathbb{E}\,e^{\theta|\mathsf{n}|^2}=(1-2\theta)^{-N/2}\le e^{N\theta+N\theta^2/(1-2\theta)}.
```

Apply Markov's inequality at $\theta=\sqrt{u}/(\sqrt{N}+2\sqrt{u})$. ∎

### The commitment fixes the planted function

**Lemma 12 (planted key).** Take an efficient experiment that depends on the key only through $A$. Run it under $\mathsf{K}(s,\ell)$, up to a moment at which a register has passed the check for openings of a classical $U$, and let $v$ be the state there. Then the measurement of slot $s$ of $\ell\cdot W^{(1)}$ has an outcome whose projector $`\mathsf{M}_0`$ satisfies $`\Vert v-\mathsf{M}_0v\Vert^2\le\psi`$. This outcome depends on $U$ and on the planted key with its secrets.

*Proof.* For an opening, write $\tilde{z}=(z_1,z_2,z_3)$, with $m$, $n$ and $t$ coordinates. Its noise is $`\mathsf{e}=\mathsf{e}_0+\mathsf{e}_1+z_3`$, where $`\mathsf{e}_i=E_iz_1-S_iz_2`$. We measure noise against the opening's own size at each root, in the norm

```math
\Vert x\Vert_{\tilde{z}}^2=\mathrm{avg}_{\zeta}\frac{|x(\zeta)|^2}{|\tilde{z}(\zeta)|^2}.
```

If $\tilde{z}\ne 0$, no denominator vanishes, since $X^d+1$ is irreducible over $\mathbb{Q}$. If $\tilde{z}=0$, there is no noise, and we read $0/0$ as 0. Call the opening *good* if $`\Vert\mathsf{e}\Vert_{\tilde{z}}\le\varrho`$.

*Most of the weight is on good openings.* Since $`\Vert z_3\Vert_{\tilde{z}}\le 1`$, an opening that is not good has $`\Vert\mathsf{e}_i\Vert_{\tilde{z}}>\varrho_1`$ for some $i$. The key is symmetric in its two halves, so consider $i=1$. Given $(S_1,E_1)$, we can measure the opening and test this inequality efficiently, because $`d\,\Vert\mathsf{e}_1\Vert_{\tilde{z}}^2`$ is the trace of an element of $\mathbb{Q}[X]/(X^d+1)$. So we may replace the $t$ rows of $`S_0A_{\mathrm{top}}+E_0`$ by uniform rows, one at a time, at a cost of $`t\,\mathrm{Adv}^{\mathrm{M}}`$.

Now $A$ is independent of $(S_1,E_1)$, and hence so is $\tilde{z}$. Fix $\tilde{z}$, and divide $`\mathsf{e}_1`$ by the element of $`K_{\mathbb{R}}`$ that has the values $|\tilde{z}(\zeta)|$. The result is a real linear map from $(S_1,E_1)$ to $\mathbb{R}^N$. Its norm is at most 1, by Cauchy–Schwarz in each row and at each root, so Lemma 11 bounds the test by $e^{-u}$. Openings that are not good therefore have weight at most $`2(t\,\mathrm{Adv}^{\mathrm{M}}+e^{-u})`$.

*Two good openings give a multiple of $\Delta$ in an ellipsoid.* Let $(\bar{z},\bar{c})$ and $(\bar{z}',\bar{c}')$ be good openings of $U$. The vector $x=\bar{c}'\bar{z}-\bar{c}\bar{z}'=\bar{c}'\tilde{z}-\bar{c}\tilde{z}'$ is integral, and its commitment is zero. So modulo $p$,

```math
\Delta(\ell\cdot x_1)=-y,\qquad\text{where }y=Ex_1-Sx_2+x_3=\bar{c}'\mathsf{e}-\bar{c}\mathsf{e}'.
```

The size of $y$ at a root is governed by $g(\zeta)=|\bar{c}'(\zeta)||\tilde{z}(\zeta)|+|\bar{c}(\zeta)||\tilde{z}'(\zeta)|$. With $r=|\mathsf{e}(\zeta)|/|\tilde{z}(\zeta)|$, and $r'$ likewise, we have $|y(\zeta)|\le g(\zeta)\max(r,r')$. So for every positive $\hat{g}\ge g$,

```math
|y/\hat{g}|^2\le\mathrm{avg}_{\zeta}(r^2+r^{\prime 2})\le 2\varrho^2.
```

*Few ellipsoids suffice.* Cauchy–Schwarz gives $`\mathrm{avg}_{\zeta}\,g\le 2\cdot 2\sqrt{\tau_c}\cdot 2\beta=B_{*}`$. Round $g$ up to $`\hat{g}(\zeta)=j_{\zeta}B_{*}/J`$, where $`j_{\zeta}=\max(1,\lceil Jg(\zeta)/B_{*}\rceil)`$. Conjugate roots have equal $`j_{\zeta}`$, so $\hat{g}$ is given by $d/2$ positive integers whose sum is at most $(d/2)(J+1)$. There are $\binom{(d/2)(J+1)}{d/2}$ such *shapes*, and each has $`g_{\mathrm{min}}\ge B_{*}/J`$ and $`\bar{g}\le(1+1/J)B_{*}`$.

*Good openings agree.* Call $\Delta$ *bad* if, for some nonzero $\vartheta\in J_s$ and some shape, $-\Delta\vartheta$ has a representative $y$ with $|y/\hat{g}|\le\sqrt{2}\varrho$. A slot is a field, so for fixed $\vartheta$ this multiple is uniform in $J_s^t$. By Lemma 10 and a union bound, $\Delta$ is bad with probability at most $\delta$.

Since $\Delta\in J_s^t$, we have $\Delta(\ell\cdot x_1)=\Delta\vartheta$, where $\vartheta$ is the part of $\ell\cdot x_1$ in slot $s$. So unless $\Delta$ is bad, $\vartheta=0$. But $x_1=\bar{c}\bar{c}'(W^{(1)}-W^{\prime(1)})$, and $\bar{c}\bar{c}'$ is a unit. Hence slot $s$ of $\ell\cdot W^{(1)}$ is the same for all good openings of $U$. Let $`\mathsf{M}_0`$ project on that outcome, or on any outcome if there is none. Then $`v-\mathsf{M}_0v`$ is supported on bad $\Delta$ and on openings that are not good. ∎

### From one function to the whole view

*Proof of Theorem 2.* We add the measurements one slot at a time. Order the $kf$ pairs of a moment and a slot by time. In hybrid $i$ the challenger measures that slot of $W^{(1)}$ for each of the first $i$ pairs, and $F_i$ is the probability of output 1. Then $F_0=F$ and $`F_{kf}=F'`$. Fix $i$, with slot $s$, and write $`A'=t\,\mathrm{Adv}^{\mathrm{M}}`$.

*Plant.* Draw a fresh $\ell$, and run hybrid $i-1$ under $\mathsf{K}(s,\ell)$. A reduction can add $`S_1A_{\mathrm{top}}+E_1+\Delta\ell^{\top}`$ to the rows that it is given, so the probability is now $`F^{\mathsf{K}}\le F_{i-1}+A'`$.

*Measure.* Insert the measurement of slot $s$ of $\ell\cdot W^{(1)}$, with projectors $`\mathsf{M}_o`$, and extend $`\mathsf{M}_0`$ by the identity on branches that do not reach the moment. Let $v$ be the whole purified state, and $\mathsf{T}$ the contraction "finish and output 1". By Lemma 12, the new probability is

```math
\sum_o\Vert\mathsf{T}\mathsf{M}_ov\Vert^2\le(\Vert\mathsf{T}v\Vert+\Vert v-\mathsf{M}_0v\Vert)^2+\Vert v-\mathsf{M}_0v\Vert^2\le(\sqrt{F^{\mathsf{K}}}+\sqrt{2\psi})^2.
```

*Switch back* to the uniform key, at a cost of $A'$. The reduction knows $\ell$, so it can make the measurement. Now $\ell$ is used once and is independent of everything else. Averaging over it multiplies the block between two openings by 1 if their $W^{(1)}$ agree in slot $s$, and by $1/Q$ if not. This is the channel that measures the whole slot with probability $1-1/Q$ and otherwise does nothing. So the probability has become $`(1-1/Q)F_i+F_{i-1}/Q\ge F_i-1/Q`$.

Put $x=\sqrt{2\psi}$ and $y=2A'+1/Q$. The inequality $(\sqrt{F}+x)^2+y\le(\sqrt{F+y}+x)^2$ holds for all nonnegative values, and it combines the three steps into $`\sqrt{F_i}\le\sqrt{F_{i-1}+y}+x`$. The same inequality then gives $\sqrt{F_i}\le\sqrt{F+iy}+ix$ by induction. ∎

## G. Putting the parts together

Theorems 2 and 3 turn the computational hypotheses of Theorem 1 into statements about Module-LWE and the hash $h$. From here on we keep the notation of their statements.

**Corollary 4 (the lattice instance).** Take the commitment of Section F and the digests of Lemma 9, with $R=4$, $k\le 11$, $kf\ge 5$ and $kf/Q\le 2^{-12}b$. The computational hypotheses of Theorem 1 hold if, at $`t^{*}`$ runs, with a first stage of one run against $h$,

- $`t\,\mathrm{Adv}^{\mathrm{M}}+e^{-u}+\delta/2\le b/(256(kf)^2)`$;
- the gap of $[A\mid I]$ at radius $\beta$ is at most $2^{-10}b$;
- each digest level has gap at most $2^{-17.6}b$;
- $`\mathrm{gap}_h\le 2^{-13}b`$ and $`\mathrm{CR}_h\le 2^{-22}b`$.

*Proof.* Theorem 2 gives $\varphi^2=2(kf)^2\psi\le b/64$ and $`\alpha\le b/(128kf)+2^{-12}b<2^{-9}b`$. The second condition bounds $\mathrm{Adv}^z$. Lemma 9 gives $`\mathrm{Adv}^h\le(2^{-13}+2^{-16.6})b<2^{-12}b`$ and $`\mathrm{CR}\le(2^{-22}+6\cdot 2^{-17.6})b<2^{-15}b`$. ∎

No Module-SIS term appears, because Theorem 3 also bounds collisions. At $\xi=1/2$, a digest level needs a Module-LWE advantage of at most about $2^{-19.6}b$.

### When the bad event can be recognized

In Theorem 1 the number of runs grows as $1/b$, and the advantages must shrink as $b$. So the ratio of time to advantage, which is what the assumptions have to withstand, grows as $1/b^2$. One factor of $1/b$ goes if $\Pi$ is itself the event that we want to exclude, as when $\Phi$ uses a trapdoor to decide that the statement is false. We can then rerun the prover until the event happens, and extract from that run.

A reduction is handed its keys and cannot redraw them, so we use the usual averaging over good keys. By waiting for many acceptances, we select, roughly, the keys on which the prover's probability of success reaches a threshold $s$.

**Corollary 5 (rerunning).** Let $R=4$, $k\le 11$ and $2^{-64}\le b\le w_0$, and suppose that $\mathcal{A}$ can be rerun on the same keys with fresh registers and oracles. For $`0<s\le 1`$, put $j_0=2^{16}$ and $M_s=\lceil 1.05j_0/s\rceil$. In step 1 of the extractor, run $\mathcal{A}$ and measure $\Pi$ up to $M_s$ times. Keep the run of the $j_0$-th acceptance, and stop if there is none. Let $P$ be the probability that a run is kept.

Then some $s\in[b/2,1]$ has $sP\ge b/(2.01\ln(2/b))$, and we call such a pair $(s,P)$ *admissible*. For such an $s$, suppose that the hypotheses of Theorem 1 hold with three changes:

- in $\tau$, $\kappa$ and $\kappa'$, replace $b$ by 1 and $a$ by $1.12a/s$;
- in the four computational hypotheses, replace $b$ by $P$;
- allow $M_s$ more runs, in the first stage.

Then with probability at least $0.12P$, $W$ is a witness and $\mathsf{Fin}$ passes, so that $\Phi$ holds.

*Proof.* Let $e$ be the weight of $\Pi$ given the keys, and put $\mathsf{P}(s)=\Pr[e\ge s]$. Then

```math
b\le\int_0^1\mathsf{P}(s)\,ds\le b/2+\ln(2/b)\max_{s\ge b/2}s\mathsf{P}(s),
```

where the maximum exists because there are finitely many keys. Given the keys, a run is kept with probability $w=\Pr[\mathrm{Bin}(M_s,e)\ge j_0]$. If $e\ge s$, the mean is at least $1.05j_0$, and Chernoff's bound gives $`1-w\le\exp(-1.05j_0/882)<2^{-112}`$. This proves the first claim, and an admissible pair has $P>2^{-71}$.

Keys with $`e<s/1.11`$ are almost never kept. For them, $w\le M_se\Pr[\mathrm{Bin}(M_s-1,e)\ge j_0-1]$, where the mean is at most $0.946j_0$ and Chernoff's bound puts the tail below $2^{-141}$. Hence, reading $0/0$ as 0,

```math
\mathbb{E}[w/e]\le 1.11P/s+2^{-124}/s\le 1.12P/s.
```

Given the keys, the kept state is $`\sqrt{w/e}\,\Pi\phi`$, independent of the discarded runs, and over all keys it has weight $P$. The proof of Theorem 1 uses its starting state only through efficient preparation and the bounds of Lemmas 5(b) and 7(c). Lemmas 1, 2 and 6 hold for each key, so for the kept state $a$ becomes $`a\,\mathbb{E}[w/e]\le(1.12a/s)P`$. The errors of amplification are also multiplied by the weight $P$. So both bounds are $P$ times their values at $b=1$. Every later inequality is homogeneous of degree one in the weights, the advantages and $\varphi^2$, and the weight of failure is at most $0.88P$. ∎

To use this, suppose that a witness together with $\Phi$ solves some hard problem. If, for every admissible pair, the hypotheses hold and the advantage against that problem is below $0.12P$, then $`w_0<b`$. The ratio of time to advantage now grows as $2.26\ln(2/b)/b$, and the statistical conditions become $b\ge 2^{19.2}q^2\varepsilon$ and $b\ge 2^{14.5}kq^2\mu$. This $b$ is not a knowledge error, since the corollary says nothing about a prover that is honest on most of $\Pi$.

### The earlier rounds

The round-by-round property is a classical statement, and for sumcheck it has the usual proof. One round batches the constraints into a single sum $\Psi$ that should vanish, and two more check that sum, one variable at a time.

**Lemma 13 (batching, then two sumcheck rounds).** Let $R=4$, let $\mathbb{F}$ be a finite field, and let $H_1,H_2\subset\mathbb{F}$. Let each of $\rho_1,\rho_2,\rho_3$ have $g$ work bits and a uniform part, $`\hat{\rho}_1\in\mathbb{F}^l`$ or $`\hat{\rho}_2,\hat{\rho}_3\in\mathbb{F}`$. Suppose that $`(x,m_1,W,\hat{\rho}_1)`$ determines a polynomial $\Xi(X_1,X_2)$ of degrees below $D_2$ and $D_3$, and $`(x,m_1,\hat{\rho}_1)`$ a value $\mathsf{t}$, such that $`\Psi=\sum_{H_1\times H_2}\Xi-\mathsf{t}`$ is a polynomial in $`\hat{\rho}_1`$ of degree at most $D_1$, and is nonzero if $W$ is not a witness.

Let $m_2$ and $m_3$ encode polynomials $s_1$ and $s_2$ of degrees below $D_2$ and $D_3$. Let $\mathsf{Vis}$ check the work bits and

```math
\sum_{H_1}s_1=\mathsf{t},\qquad\sum_{H_2}s_2=s_1(\hat{\rho}_2),\qquad s_2(\hat{\rho}_3)=\mathsf{v},
```

for a value $\mathsf{v}$ that equals $`\Xi(\hat{\rho}_2,\hat{\rho}_3)`$ whenever $`Y_i=\mathsf{Ev}\,W_i`$ for all $i\ge 1$. Then the round-by-round property holds, with $\varepsilon=2^{-g}(D_1+D_2+D_3)/|\mathbb{F}|$.

*Proof.* The true polynomials are $`s_1^{*}=\sum_{H_2}\Xi(X_1,\cdot)`$ and $`s_2^{*}=\Xi(\hat{\rho}_2,X_2)`$. Each bad set consists of challenges whose work bits are zero. Among these, let $`\mathrm{Bad}_1`$ be the zeros of $\Psi$, and let $`\mathrm{Bad}_{j+1}`$ be the zeros of $`s_j-s_j^{*}`$, or empty if $`s_j=s_j^{*}`$. The Schwartz–Zippel bound gives their densities. If no challenge is bad, the first check forces $`s_1\ne s_1^{*}`$, so $`s_1(\hat{\rho}_2)\ne s_1^{*}(\hat{\rho}_2)`$. The second check then forces $`s_2\ne s_2^{*}`$, so $`s_2(\hat{\rho}_3)\ne\Xi(\hat{\rho}_2,\hat{\rho}_3)`$, and the third check fails. ∎

### Leaving out honest queries

In Theorem 1, $q$ counts every query, including those of honest provers and validators. But an honest prover draws a fresh nonce, so it queries points that nobody could have predicted, and we can answer these from a separate oracle. That removes its queries from $q$, though its time stays in $T$.

In an *honest try*, a prover gets a classical request and has already checked a witness for $(x,m_1)$. It draws $\nu_1$ uniformly from $`\{0,1\}^{n_{\nu}}`$ and computes $d_1$, and it queries only points that extend the *prefixes* $(x,d_1)$ of its own tries. Game 0 is the real game. Game 1 keeps a classical table of the tries, each with its prefix, $M_1$ and witness. From the moment of a try, it answers every point that extends that prefix from an independent oracle $G'$ inside $\mathcal{A}$. Let $q$ bound the gates to $G$ in Game 1.

**Lemma 14 (honest tries).** Let there be at most $n_h$ honest tries, and take any $\theta$ with $`2^{n_{\nu}}\theta\ge 2`$. The final classical outputs of Games 0 and 1 are at statistical distance at most

```math
n_h\Big(\sqrt{2q\theta}+q\theta+\tfrac{4}{3}\mathrm{CR}_h\Big),
```

with $`\mathrm{CR}_h`$ taken at a first stage of time $T$ and a second of $2\theta^{-1/2}+2$ evaluations of $h$. In Game 1, under the hypotheses of Theorem 1, a witness for the accepted target is found except with probability $0.88b+\mathrm{CR}$, with $\mathrm{CR}$ taken at a first stage of time $T$.

*Proof.* We use Theorem 1 of [Grilo, Hövelmanns, Hülsing and Majenz](https://eprint.iacr.org/2020/1361). Suppose that a random function is reprogrammed once, after $\hat{q}$ queries, at a point drawn together with side information, and that no point has probability above $`p_{\mathrm{max}}`$. They show that this is detected with advantage at most $`\sqrt{\hat{q}p_{\mathrm{max}}}+\hat{q}p_{\mathrm{max}}/2`$.

Read $G$ as a random function $\hat{G}$ from prefixes to tables of answers, so that one query to $G$ costs two to $\hat{G}$. Add a dummy point for each nonce, which nobody queries. Hybrid $i$ diverts the prefixes of only the first $i$ tries. Until try $i$, hybrids $i-1$ and $i$ coincide with Game 1, so $\hat{q}\le 2q$.

A uniform nonce need not give a uniform digest. Given $\pi_1$, call $d$ *heavy* if $`\Pr_{\nu}[h(1,\pi_1,\nu)=d]>\theta`$. The distinguisher runs hybrid $i-1$, and at try $i$ asks for reprogramming at the following point, with side information $\nu$: draw $\nu$, and take $(x,d)$, or the dummy for $\nu$ if $d$ is heavy. Then $`p_{\mathrm{max}}\le\theta`$. Without reprogramming, this is hybrid $i-1$. With it, this is hybrid $i$ unless $d$ is heavy. Indeed, a new prefix is answered from then on by a fresh table, just as by $G'$, and neither game reads $\hat{G}$ at a prefix that is already diverted.

A heavy $d$ yields a collision. It has more than $`2^{n_{\nu}}\theta\ge 2`$ preimages, so those other than $\nu$ have density above $\theta/2$. Lemma 4, with error $1/4$ and threshold $\theta/2$, finds one with probability at least $3/4$ in at most $2\theta^{-1/2}+2$ evaluations. So $d$ is heavy with probability at most $`\frac{4}{3}\mathrm{CR}_h`$. Summing over $i$ proves the first claim.

For the second, look at the final table of Game 1. If the target's prefix is absent, its points were always answered by $G$, and we apply Theorem 1 with this condition added to $\Phi$. If the prefix is present, the entry has the target's $\mathsf{id}$, and so the same keys and relation. The target's valid $M_1$ then either equals that of an entry, which holds a witness, or forms a collision with it. ∎

A prover is not honest in this sense, and counts in $q$, if it does not check its witness first, uses a predictable nonce, or later leaks a seed that determines its nonces. This matters for the smaller set: at $2^{15.6}$ queries each, 22 such proofs use up the $2^{20}$ queries that it covers in a ledger at $b=2^{-20}$. Pseudorandom nonces from a seed that stays secret add a PRF advantage to the bound.

For validators' queries to leave $q$ as well, their checks of honest proofs must go through the table without a gate to $G$. The compilation in Section B.2 allows this, at a factor of 2 in $q$ and $T$.

## H. Parameters and costs

Our wallet proof, for two inputs and two outputs, is a four-round protocol as in Section B.1, with the commitment of Section F, the digests of Lemma 9 and the sumcheck of Lemma 13. Where figures come in pairs, the smaller set's is first.

### The wallet proof

**The ring** has $d=64$ and $p=67{,}694{,}954{,}581\approx 2^{35.98}$. This prime is 5 modulo 8, so there are $f=2$ slots. The noise $\chi$ has variance 1 and $\gamma=1$. The sumcheck runs over $`\mathbb{F}=\mathbb{F}_{p^4}`$.

**A challenge** has 32 coefficients $\pm 1$ and 14 coefficients $\pm 2$, so $\tau_c=88$, and it must pass a filter that bounds its operator norm by 17. This is the design of LaBRADOR, where [Beullens and Seiler](https://eprint.iacr.org/2022/1341) take 31 and 10 such coefficients and a bound of 15. Of our $2^{135.5}$ candidates, [a share of 0.225 pass](../../code/quantum-proofs/quantum-lattice-fold-extraction/challenges.py), or $2^{133.3}$. Their differences are units, by the same corollary of Lyubashevsky and Seiler. A seed $\omega_i$ lists 32 candidates, each uniform up to a relative error of $2^{-200}$. The map $\mathsf{ch}$ takes the first that passes, or gives $\bot$ if none does, so $\mu_0=2^{-133.3}$.

**The relation.** A witness is a table of *entries* in $`\{0,\ldots,7\}`$, and each constraint says that a weighted sum of functions of single entries equals a public value. An entry holds three bits, so the exclusive or of some of them is such a function, and an addition of 32-bit words is a linear equation that does not wrap modulo $p$. The payment takes 17 BLAKE3 calls, mostly for keys, addresses, note (coin) commitments and nullifiers. It has two paths of depth 30 in a tree whose hash is an SIS map with 37 or 53 rows (block sizes 661 and 928 in the maximum norm), and it checks that the values, of 51 bits, balance against a public fee. The verifier must check that each of the fee's two words is below $2^{32}$, since a fee that is negative modulo $p$ would let the outputs exceed the inputs. The tree's map is linear, so an empty leaf is a fixed nonzero string: with zero, every empty subtree would hash to zero. That string must be one that nobody can open as a note commitment, since its opening would spend value that was never created. It also has 74 or 88 kbit of *filler*, secret bits under a public linear map, which stand for the cost of encrypting the notes. Each output's commitment includes the nullifier of the matching input, so that, short of a collision, no two notes share a nullifier. The relation commits to the spender's key and leaves the signature to a separate proof. The verifier accepts only one string for each public value, with every residue below $p$ and zero padding, so a nullifier has one form. The ledger must check that the root is a root of its own tree and that the two nullifiers are new and differ. The separate proof must show a signature on this payment's statement under the key committed for each input.

**The columns** number $k=8$ or 10. Each has 340 ring elements of entries, indexed by $H_1\times H_2$ with $|H_1|=20$ and $|H_2|=17$, and the center $\mu^{\circ}$ is $7/2$ there. Then come $m_b$ elements of random *blinding entries*, which meet the *blinding columns* of $A$. So $A$ has width $m=340+m_b$.

**The sumcheck.** A *lane* is one coefficient of one column. Its 340 entries give a polynomial $\hat{w}(X_1,X_2)$ that interpolates them on $H_1\times H_2$, plus $Z(X_2)\mathsf{r}$, where $Z$ vanishes on $H_2$. The mask $\mathsf{r}\in\mathbb{F}$ comes from a public ring matrix of four rows, applied to the column's blinding elements: its coordinates are the lane's coefficient in the four results. A function on eight points is a polynomial of degree at most 7, and the range check is $P(w)=\prod_{j=0}^7(w-j)$. We take

```math
\Xi=\sum_{\text{lanes}}\Big(L_8\,P(\hat{w})+\sum_{j\le 7}L_j\,\hat{w}^j\Big)+\Xi_0,
```

where the $L_j(X_1,X_2)$ interpolate the batched weights. The polynomial $\Xi_0$ is a mask, as in [Chiesa, Forbes and Spooner](https://eprint.iacr.org/2017/305) and [Xie et al.](https://eprint.iacr.org/2019/317) Its coefficients are linear in the blinding entries, and $m_1$ includes its sum over $H_1\times H_2$.

The range check of an entry is weighted by a product of three coordinates of $`\hat{\rho}_1`$, one each for its lane and its places in $H_1$ and $H_2$, and a constraint by a product of two others. Different checks have different monomials, and an error in the mask's sum is the constant term. So $\Psi$ is nonzero unless every check holds, and $D_1=3$. The range term has degree $9\cdot 19$ in $X_1$ and $8\cdot 17+16$ in $X_2$, so $D_2=172$ and $D_3=153$. Lemma 13 gives $\varepsilon=2^{-g}\cdot 328/p^4=2^{-135.6-g}$.

The map $\mathsf{Ev}$ has four rows over $`\mathcal{R}_p`$, which give the value in $\mathbb{F}$ of every lane at $`(\hat{\rho}_2,\hat{\rho}_3)`$. A fifth row takes values in one slot, which is a vector space of dimension 8 over $\mathbb{F}$, and it serves the mask. A second ring matrix maps the blinding elements of each column to 11 or 9 *mask rows*, which we read in that slot. Each coordinate of a mask row gives one term of $\Xi_0$, whose monomial is a product of one monomial for the row and one for the column and coordinate. The fifth row sums the mask rows with the first factors, and the verifier applies the second. All five rows are $`\mathcal{R}_p`$-linear and the same for every column.

**The encoding** drops low bits, as [Dilithium](https://eprint.iacr.org/2017/633) does. For each column, the prover rounds the product with $A$ to multiples of $`2^{\ell}`$, with $\ell=13$ or 14, and takes the rounding error as the *identity part* of the column, the part that meets the identity in $[A\mid I]$. It rounds $U_0$ to multiples of $2^{15}$ in the same way. The proof has $d_4$ in place of $U_0$ and $Y_0$. From it the verifier gets $c$, and then $Y_0$ from the second equation, and $U_0$ from the first with a hint of three or four bits per coefficient. The identity part of $z$ follows, and is not sent, but it counts in the norm. Both equations now hold by construction, so the verifier must check that the decoded $m_4$, with its nonce, has the digest $d_4$. Theorem 1 applies to the prover followed by this decoding, which adds at most four queries.

### Masks, norm and tries

The response has three parts, each with its own spread. [A script](../../code/quantum-proofs/quantum-lattice-fold-extraction/wallet_shape.py) evaluates the formulas below.

**On the entries** we use the rejection sampling of [Lyubashevsky](https://eprint.iacr.org/2011/537). The mask is Gaussian of deviation $\sigma_w$, and hides the shift $`v=\sum_ic_i(\mathbf{w}_i-\mu^{\circ})`$. A uniform entry has variance $21/4$, so $N_e$ such entries give $|v|^2\approx\tau_c(21/4)N_e$. (A public pattern of complements $w\mapsto 7-w$ keeps repeated bits from piling up at a few roots.) Let $\tilde{z}$ be the mask plus $v$. The prover keeps it with probability $e^{(|v|^2-2\langle\tilde{z},v\rangle)/2\sigma_w^2}/n_t$, and so makes $n_t$ tries on average. We fix $n_t$ by putting the estimate of $|v|$ into

```math
\ln n_t=13.06\,\frac{|v|}{\sigma_w}+\frac{|v|^2}{2\sigma_w^2}.
```

A standard Gaussian exceeds 13.06 with probability $2^{-128}$, which bounds how often that ratio passes 1 for a shift of the estimated length. A shift that is 5% longer raises this to about $2^{-116}$. Every try draws a fresh mask and repeats the last round's work, so an honest proof makes $(3+n_t)2^g$ queries.

**On the blinding entries** there is no rejection, as in the proofs from Hint-MLWE of [Kim, Lee, Seo and Song](https://eprint.iacr.org/2023/623). The entries are Gaussian of deviation $\sigma_r=512$ and their mask of deviation $\sigma_b=5{,}000$, so this part of $z$ has variance $\sigma_b^2+k\tau_c\sigma_r^2$.

**The identity part** is a sum of rounding errors, of variance $(k\tau_c4^{\ell}+4^{15})/12$.

We set $\beta^2$ to 1.03 times the mean of $|z-\mu(c)|^2$, and the prover tries again in the rare case that it is exceeded.

**The number of blinding columns** comes from a count of entropy. Given $z$, the blinding entries of the $k$ columns are still Gaussian, and at a root $\zeta$ the determinant of their covariance has shrunk by the factor $1+\sum_i|c_i(\zeta)|^2\sigma_r^2/\sigma_b^2$. By Jensen's inequality, their collision entropy is at least $d$ times the left side below. The right side counts what the proof shows of them, for $n'$ rows and $n''$ mask rows: the high bits of each $U_i$, the values $\mathsf{r}$, the mask rows, and an allowance for the dropped bits that reach $U_0$, nearly twice the entropy of the hint. We take the least $m_b$ with

```math
m_b\Big(k\log_2(2\sqrt{\pi}\sigma_r)-\tfrac{1}{2}\log_2\big(1+k\tau_c\tfrac{\sigma_r^2}{\sigma_b^2}\big)\Big)\ge k\big(n'(\log_2p-\ell)+(4+\tfrac{n''}{2})\log_2p\big)+n'\log_2(1+k\tau_c4^{\ell-15})+\frac{256}{d}.
```

The leftover hash lemma needs a surplus of 256 bits to reach a distance of $2^{-128}$. Because one key is shared by all the columns, the script repeats the count for each smaller set of columns too. This is an estimate of the size the proof needs for statistical hiding.

| Binding only → collapsing | Smaller set | Larger set |
|-|-|-|
| Rows | 24 → 44 | 33 → 56 |
| Blinding columns $m_b$ | 86 → 131 | 100 → 149 |
| $\sigma_w$ | 51,700 → 54,300 | 75,000 |
| $\log_2\beta$ | 22.97 → 23.09 | 23.64 → 23.76 |
| Tries $n_t$ | 9.8 → 8.8 | 5.7 |
| $\log_2$ of the queries, at $g=12$ | 15.7 → 15.6 | 15.1 |

### The cost model

As a convention for hardness, we size each lattice instance by the core-SVP estimate of [Alkim, Ducas, Pöppelmann and Schwabe](https://eprint.iacr.org/2015/1092), using the primal attack for LWE. The target block sizes are those of ML-DSA-65 and ML-DSA-87, which are 624 and 863 for LWE, and 638 and 909 for SIS.

For the LWE target $\mathsf{b}$, the quantum core-SVP cost is $2^{0.265\mathsf{b}}$. We take an attacker's advantage to be its time divided by this cost, with time counted in hash evaluations. For the dual attack this is generous: at the lower block sizes that the reductions' time affords, [we compute](../../code/quantum-proofs/quantum-lattice-fold-extraction/parameters.py) an advantage below $2^{-600}$ against the instance for views. Logarithmic factors in the cost of the compressed oracle are dropped.

For a hash $h$ with $s$ output bits, and stages of times $t_1$ and $t_2$, we take $(3t_1^3+68t_2^2)/2^s$ for both $`\mathrm{gap}_h`$ and $`\mathrm{CR}_h`$. For a random function, Lemma Y(b) of [the supplement on the clock](quantum-ledger-reductions-segments.md) gives this bound on the gap, once each stage is charged a few more queries. Its proof also covers the collision game. In its notation, and for two digests, the first stage ends within $\beta$ of the states in which each digest has exactly one preimage on record, and the second stage leaves those states with amplitude at most $u$. A win puts a second preimage on record, so its probability is at most about $2\beta^2+2u^2\approx(2.7t_1^3+12.3t_2^2)/2^s$.

For a real hash these values are assumptions. For a sponge of capacity $c$ on an ideal permutation, Theorem M(b) of [our collapsing bound](sponge-collapsing-bound.md) puts the gap at about $(5.4t_1^3+74t_2^2)/2^s+16.1(t_1+t_2)^3/2^c$, with times counted in calls of the permutation, as we count them. The same argument from its proof, with the amplitudes $a_1$ and $u$ there, puts the collision game at about $(2.7t_1^3+24.3t_2^2)/2^s+8.1(t_1+t_2)^3/2^c$. We size the capacity by the larger of the two last terms. The larger constants in the first terms cost under one bit of output, and the digests below have more than that to spare.

### Rows and digests

Each rank below is the least that reaches its target, except that the rank for responses is the row count $n+t$. The last line is for comparison. Two openings with different views, from filtered challenges, give a kernel vector $\bar{c}'\bar{z}-\bar{c}\bar{z}'$ of norm at most $`8\cdot 17\,\beta`$. So a commitment that is only binding needs Module-SIS at that norm, for the $\beta$ of its own shape. [Attema, Lyubashevsky and Seiler](https://eprint.iacr.org/2020/517) (Lemma 4.3) make this argument for *weak openings*, which pair a view with its denominator in the same way. The figures come from [parameters.py](../../code/quantum-proofs/quantum-lattice-fold-extraction/parameters.py) and [digest_levels.py](../../code/quantum-proofs/quantum-lattice-fold-extraction/digest_levels.py).

| Instance (smaller set; larger set) | Deviation of the noise | Rank | Block size |
|-|-|-|-|
| Views (Theorem 2) | 1 | $n=35$; 45 | 632; 873 |
| Responses | $2^{10.0}$; $2^{9.3}$ | 44; 56 | about 1,800; 2,300 |
| First digest level | $p/2^{16.1}$; $p/2^{16.4}$ | 8; 10 | 709; 890 |
| Second digest level | $p/2^{9.25}$ | 3; 4 | 767; 1,059 |
| Binding only (Module-SIS) | | 24; 33 | 644; 932 |

Theorem 2 adds $t=9$ or 11 extra rows, the fewest that make $\delta$ negligible. With $e^{-u}=2^{-64}$ and $J=18$ or 22, they give $\delta$ below $2^{-182}$ or $2^{-72}$. The terms $e^{-u}$ and $\delta$ make Corollary 4 vacuous below about $b=2^{-47}$.

The three middle lines use Theorem 3 at $\xi=1/2$, where its second term is negligible. Both digest levels are ring matrices, and range checks alone give their radii. The first is sized for the first message, read as $M$ six-bit digits, with radius $31.5\sqrt{M}$; the sumcheck's two messages skip it. (With commitments that only bind, it is sized for Module-SIS and has rank 5 or 7.) The second reads $M=26{,}000$ bits, with radius $\sqrt{M}/2$. Its key takes 0.35 or 0.47 MB, and it leaves 864 or 1,152 bytes to be hashed.

For $h$ we take a Keccak sponge with 40 or 55 bytes of output, so four digests take 160 or 220 bytes. These are the least lengths at which the two conditions on $h$ in Corollary 4 hold at all the query counts below. The capacity is 512 or 768 bits, where 461 and 634 would do.

The oracle $G$ is SHA-512 of the point and a counter. A query for one block is one gate, with the answer registers of the other blocks in uniform superposition, so $q$ may count calls of SHA-512. The identifier starts with its length, and with the round it fixes the length of the input. So no input that the verifier accepts extends another, as SHA-512's length extension would need. A residue of $`\hat{\rho}_j`$ is 128 bits reduced modulo $p$, and no value has probability above $(1+2^{-92})/p$. The bad sets are then sets of bit strings, and their densities grow by at most that factor for each residue, with no term in $q$.

Keys are expanded by AES-256 in counter mode, keyed by SHAKE256 of the role and $\mathsf{id}$, with rejection of values from $p$ up. Section A treats each stream as an ideal function. That is an assumption on AES under a known key, which its usual security does not imply. Even for an ideal cipher the blocks of a stream are distinct, which puts the keys within about $2^{-89}$ of uniform. The keys of the tree and the filler belong to the relation, and take a name for it in place of $\mathsf{id}$.

### The queries covered

Corollary 4 needs Module-LWE advantages as low as about $2^{-c_1}b$. For the smaller set, $c_1=19.6$ comes from the digest levels, and for the larger, $c_1=20.1$ comes from the factor $256t(kf)^2$ for views. So the queries covered are the largest $q$ that meets the two statistical conditions and

```math
t^{*}T\cdot 2^{c_1}/b\le 2^{0.265\mathsf{b}}.
```

Any prover's $T$ includes writing and checking a proof. Our programs do this in the time of just under $2^{18}$ hash evaluations, so for *one proof* we take $T=q+2^{18}$. *In a ledger* we take $T=q+2^{53}$, which allows for $2^{35}$ honest proofs, or about ten years at 100 per second, but not for the time to extract from block proofs. The table gives $\log_2q$, rounded down, at $b=2^{-20}$; $1/2$; 1.

| Setting | Smaller set | Larger set |
|-|-|-|
| One proof, $g=12$ | 31; 44; 45 | 52; 63; 64 |
| In a ledger, $g=12$ | 20; 40; 41 | 51; 63; 64 |
| One proof, $g=0$ | 27; 40; 41 | 47; 57; 58 |
| In a ledger, $g=0$ | 14; 34; 35 | 46; 57; 58 |
| In a ledger, $g=12$, if the advantage is the square root of time over cost | none; 30; 31 | 31; 58; 59 |

For the smaller set, the limit is always the reduction's time. In the first four rows of the larger set, $\mu$ sets the entries at $b=1/2$ and $b=1$, and $\varepsilon$ sets the entry 47. Time alone would allow 65 at $g=12$ and $b=1/2$.

The condition on time is a bound on $q^2T$, so a prover that computes for long between queries is covered for far fewer of them. For the smaller set at $g=12$ and $b=2^{-20}$, $q^2T$ can be at most about $2^{94.9}$, and $T=2^{60}$ leaves only $q=2^{17}$. Queries at adaptively chosen times cost up to 1.5 bits (Section B.2). And if an application uses the witness against some other lattice map or hash, such as the tree's, that map must also withstand $`t^{*}`$ runs.

The figures also lean on quantum RAM. The oracle's table can gain a cell at every gate, so we bound its size only by about $`t^{*}q`$ cells. For one proof at $g=12$ and $b=1/2$ that is $2^{142.8}$ or $2^{200.5}$, more than the $2^{0.2075\mathsf{b}}$ vectors that a sieve stores, $2^{129.5}$ or $2^{179.1}$. Without such memory, Section B.2 squares $`t^{*}T`$. At the same $g$ and $b$, the entries 44 and 63 for one proof then fall to 20 and 30, and 40 and 63 for a ledger to 4 and 19. Against the classical cost $2^{0.292\mathsf{b}}$ they are 23, 34, 8 and 25.

The block sizes leave out hybrid attacks. The instance for views has a secret of variance 1, as ML-KEM-768 has. Such attacks take [4 to 13 bits](../../conventions.md#the-two-formulas) off the classical cost of the instances with narrow secrets that we price, and the margin of 8 or 10 in this instance's block size gives back 2 or 3. Where time sets the limit, each bit lost takes a third of a bit off $\log_2q$, or half a bit where the ledger's time dominates.

At $g=12$, a ledger's honest proofs make $2^{50.6}$ or $2^{50.1}$ queries. Wherever a figure for a ledger is too small to include the honest queries, it relies on Lemma 14. With $n_h=2^{47}$ tries of the first round, 384-bit nonces and the best $\theta$, that lemma's statistical distance is at most $2^{-42}$ for the smaller set at $2^{40}$ queries, and $2^{-74}$ for the larger at $2^{63}$. The nonce lies in the last block that $h$ absorbs, so each evaluation in the lemma's search is one call of the permutation.

If the event to be excluded can be recognized efficiently, Corollary 5 does better at small $b$. At $g=12$ and $b=2^{-20}$, and for the worst admissible pair, it raises the smaller set's 31 to 36 and its 20 to 28. Both of the larger set's entries rise to 53, where $\mu$ stops them. Whether a ledger's bad events can be recognized in this way is open.

### Sizes and times

[Our prover and verifier](../../code/quantum-proofs/quantum-lattice-fold-extraction/proof) follow Section B.1 at these parameters, with both heights of commitment, and a second verifier in Python checks the format independently. The proofs code the response close to its entropy, and the sizes are means over 200 proofs.

| Binding only → collapsing | Smaller set | Larger set |
|-|-|-|
| Commitments $U_1,\ldots,U_k$ | 35.3 → 64.8 kB | 58.1 → 98.6 kB |
| Response and hint | 59.7 → 66.1 kB | 63.6 → 70.6 kB |
| Claims, sumcheck, nonces and $d_4$ | 16.4 kB | 19.0 kB |
| Proof | 111 → 147 kB | 141 → 188 kB |
| Proving | 66 → 75 ms | 73 → 86 ms |
| Verifying | 11 → 14 ms | 14 → 17 ms |

The taller matrix adds about a third to the proof. [The times](../../code/quantum-proofs/quantum-lattice-fold-extraction/proof/wallet_proof_times.out) are at the mean number of tries, and leave out 2 or 3 ms for computing the witness. They also leave out expanding the keys, which is done once, takes 54 or 76 ms and fills 39 or 58 MB. The filler accounts for about 6 kB of either proof, 17 or 19 ms of proving and 4 or 5 ms of verifying. Over these proofs the length of the shift $v$ has a deviation of 0.7% and stays within 3% of its estimate, [even in a nearly empty tree](../../code/quantum-proofs/quantum-lattice-fold-extraction/proof/wallet_proof.out). With empty leaves of zero, such a tree would lengthen it by 8 to 9% on average, and by up to 25%.

### Aggregation

Consider an aggregator that commits to the wallet proofs with Merkle trees, and proves over $`\mathbb{F}_p`$ that they are accepted. There is no compact intermediate form, so merging an aggregate again needs the wallet proofs in full.

For each proof it commits to the digits and bits that the digest levels and the hash read, to the powers of the lanes' values in the sumcheck's last check, and to $z-\mu(c)$, as three signed seven-bit digits per coefficient. These reach about $2^{20}$, over seven deviations of the widest part, and a prover can try again above that. The digits make the norm check exact. The squared norm is a fixed combination of six sums of products of digits, and with fewer than $2^{16}$ coefficients each sum stays below $2^{28}$, far from wrapping modulo $p$. A few carries then compare the combination with $\beta^2$, limb by limb.

Apart from the hash, the powers and the range of each digit, the other checks are linear in the committed values, with public coefficients. So nothing makes the 36-bit words that the hash reads canonical, and a residue below $2^{36}-p$ has two forms. Lemma 9 holds all the same, by the same proof: put these words into $M_r$, and measure them first, with $\nu_r$, under the label $d_r$. They fix $\pi_r$, and two forms of one $\pi_r$ are distinct inputs of $h$.

[We estimate the aggregator's time](../../code/quantum-proofs/quantum-lattice-fold-extraction/digest_levels.py) from this count, at assumed costs of 23 to 34 ns per value and 30 to 48 µs per Keccak call. These unit costs are not measured, and the times below move with them.

| Per payment | Smaller set | Larger set |
|-|-|-|
| Values committed | 338,000 | 417,000 |
| Keccak calls, for four digests | 28 | 48 |
| Time for these, at the assumed costs | 9–13 ms | 11–17 ms |
| Public coefficients, as our verifier computes them | 6.4 ms | 7.5 ms |
| Aggregator's time | 15–19 ms | 19–24 ms |
| Digests on chain | 160 bytes | 220 bytes |

The public coefficients are the weights $L_j$ at $`(\hat{\rho}_2,\hat{\rho}_3)`$. They depend on each proof's challenges, so validators compute them as well, and more than half of their cost is the filler's. Validators must also make the checks that read no committed value: that the work bits of every round are zero, that no $c_i$ is $\bot$, that each public value has its one form, and that the fee's words are below $2^{32}$. The estimate leaves out the signature and its digests.

The block proof has an error of its own. Its hashes are outside any circuit, so if their inputs are tagged by position, Theorem 1(b) of [the bound for hash-based proofs](depth-bounded-quantum-soundness.md) applies. We assume that the block proof has round-by-round knowledge error at most $2^{-128}$ in each round. Then the leading term is $6q^2\cdot 2^{-128}$. With 32-byte digests, that covers $2^{52}$ queries at $b=2^{-20}$ and $2^{62}$ at $b=1/2$, far above the smaller set's figures. It matches the larger set's at $b=2^{-20}$, and falls 1.6 bits short at $b=1/2$. This $q$ includes the queries of honest aggregators, which matter in a long-lived ledger. Theorem 2 of [the bounds for one hash-based proof](one-layer-fold-quantum.md) lets them enter the leading term linearly, for the proof system treated there.

### Beside hash-based proofs

If nothing is to be aggregated, hashes do better. A proof that commits with the random oracle has a straight-line extractor, with error $O(q^2\varepsilon)$ plus a collision term ([Chiesa, Manohar and Spooner](https://eprint.iacr.org/2019/834)), and [our standalone proof of a payment](../short-proofs/standalone-leaf-proof.md) takes about 15 kB.

Once an aggregator checks a proof's Merkle trees in a circuit, their hash is no longer an oracle. If [the challenges are still derived outside the circuit](../recursion/native-challenge-aggregation.md), we are in the model of this page. There [the extractor for Merkle trees](table-filling-extraction.md) treats one proof, given a collapsing hash. For two rounds and a keyed hash as strong as a random function, it reaches attackers of $2^{64}$ steps, all of which may be queries, with tree nodes of 402 to 414 bits. If a prover succeeds with probability 0.45, it then extracts from at least one in 1,000 of the accepted proofs.

[The flat design](../systems/flat-design.md), a ledger of ours with no recursion, aggregates hash-based proofs in this way, and [takes](../../code/shared/keccak-block-proof/times.out) 50 ms per payment for a block of 910. [Its variant for quantum attackers](quantum-ledger-reductions-set.md) takes 38 ms, and Theorem E there covers the safety of the whole ledger. With ideal values for the hash, that theorem's bound on inflation and double spends reaches 1/2 near $2^{63}$ queries.

Our larger set covers as many queries for one proof, and it aggregates 1.6 to 2 times as fast as that variant, if we set our estimate, which has no signature, against that measured time. Its validators are slower, at 7.5 ms per payment against 0.33 ms. Its wallet proof takes 188 kB against 366 kB, though the latter includes a signature check and covers twenty years of the chain's history. The fold's time is above the 8 to 15 ms that we estimate for [hash-based recursion with a wide batch prover](../recursion/verifier-trace-batch-prover.md), which has to compute its challenge hash inside a circuit and so leaves the random-oracle model.

## I. Where the result stops

**One proof is not a ledger.** The ledger figures bound extraction from one target, by a reduction whose time includes the ledger. They do not show that the ledger creates no value. Extraction from several targets is open, and so are theft, coins made unspendable, and zero knowledge for a prover that aborts. For the last, [Devevey et al.](https://eprint.iacr.org/2023/245) and [Barbosa et al.](https://eprint.iacr.org/2023/246) analyze the corresponding question for signatures.

**Can the reduction be faster?** It takes time about $q^2T$. We do not know whether $qT$ suffices, or how to remove the ledger's time from $T$. For three rounds, Theorem 4 of [the page on unreduced lattice folds](../recursion/unreduced-lattice-folds.md) goes part of the way: its hash need only withstand time about $qT$.

**Is the taller matrix needed?** We do not know whether views collapse at the row count that suffices for binding.

**Can we extract through a second fold?** By a rough count, nesting the extractor multiplies its time by $q^2$ per level, and neither of our sets would then cover a useful number of queries.

**The prover's randomness needs care.** Two responses under one mask differ by an unmasked combination of the columns, so a prover that is cloned or rolled back must not answer two challenges with one mask. Our prover hashes a random tape together with $\mathsf{id}$, the statement and the witness, and draws its masks and nonces from the result, taking the first valid nonce in order. A prover that works from its seed alone must hash the seed with $\mathsf{id}$, the statement, the witness and the build of its program, take the first valid nonce in a fixed order and use bit-exact arithmetic, since two runs on one input must then agree in every message. Ours samples in floating point, and so relies on a fresh tape. Its code is not constant-time. It also tests its witness only after its first queries. To be honest in the sense of Lemma 14, a wallet must first check that both paths reach the tree's root and that the outputs are worth no more than the inputs.

Seeded randomness pulls against Lemma 14. If nonces come from the seed alone and the seed later leaks, all of that wallet's proofs count in $q$. Mixing true randomness into $\nu_1$ may reconcile the two, provided that the masks are bound to $\nu_1$ as well. We leave this as a conjecture.
