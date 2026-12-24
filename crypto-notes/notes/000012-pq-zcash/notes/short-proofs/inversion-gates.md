# Fast provers from inversion gates and local challenges

In [Tachyon](../../01-tachyon.md), the proposed next protocol for Zcash, curves supply both the proof that a wallet makes for a payment and the short signature with which a *device*, the holder of the seed, approves it. Suppose that each becomes a hash-based proof, which a stronger computer, the *host*, verifies inside a proof of its own. Then neither reaches the chain, and we can spend bytes and verifier time to spare the prover.

This page tries two ideas in that direction. The *gate proof* proves 18,848 S-boxes in 236 µs on one core, once warm. The *streamed proof* lets a microcontroller prove two AES blocks in a single pass, with 4.44 million cycles and 8 kB of RAM. Both are one-message zero-knowledge arguments of knowledge. They run to 49 kB and 36 kB, and the statements that we measure are benchmarks for the provers, not complete payments.

## The ideas

**Committing with seeds.** Both proofs use VOLE-in-the-head, the technique behind the FAEST signature, which [Baum et al.](https://eprint.iacr.org/2023/996) built on the work of [Roy](https://eprint.iacr.org/2022/192) ([note 000006](../../../000006-faest/README.md#how-faest-signs) has an account). Here is a small case. The prover commits to a *tree* of four seeds, labeled by the elements $\xi$ of the field with four elements. It expands each seed to a vector $`r_{\xi}`$ and forms $`u=\sum r_{\xi}`$ and $`v=\sum\xi\,r_{\xi}`$. The last challenge, $\Delta$, names one seed that stays closed, and the other three are opened. From those the verifier computes

```math
q=\sum_{\xi}(\Delta+\xi)\,r_{\xi}=v+\Delta u,
```

since in characteristic 2 the missing vector has coefficient zero. This relation is a *vector oblivious linear evaluation*, or VOLE. The vector $u$ stays hidden, so it can mask a witness. Yet the prover can be held to it. Before $\Delta$ it announces a linear combination of the entries of $u$, with the same combination of $v$, and the verifier checks the two against $q$. A lie about $u$ passes for at most one of the four challenges.

**Inversion gates.** The only nonlinear step in AES, and in the hash function Grøstl, is the inversion of a byte, with zero mapped to zero. As a polynomial it has degree 254. But $y$ is the inverse of $x$ exactly if

```math
x\sqrt{y}=\sqrt{x}\qquad\text{and}\qquad xy^2=y.
```

Squares and square roots are linear in the bits, so the check takes two byte products. [Baum et al.](https://eprint.iacr.org/2024/490) give the pair as $x^2y=x$ and $xy^2=y$, and [FAEST has adopted it](https://eprint.iacr.org/2026/164). Our version takes the square root of the first equation, so that both products share the factor $x$. The gate proof then interpolates across the copies of a permutation, still in bytes, so that one challenge collapses them into a single copy over a large field. Repeated halving reduces what is left to one linear claim, which the commitment opens (sections B and C).

**Local challenges.** A tree of four seeds is cheap, but gives only two bits of soundness, so a proof needs dozens. Ordinarily each challenge is a hash of messages from all the trees, and the prover must either hold all their vectors or expand them twice. We divide the trees into groups, each a complete but weak proof. A group receives its *inner* challenges, meaning all but the last, as soon as it has spoken. Its vectors are then forgotten, and only the last challenge waits for all the groups. Theorem 12 shows that the inner rounds keep their errors, while the errors of the last round multiply (sections D and E).

## What we prove

Our proofs cover classical attackers, in the model of a programmable random oracle that the proved relation never queries. A host's circuit has to compute a real hash, so there the theorems apply only through the random-oracle heuristic.

Let $Q\ge 2$ be the total number of oracle queries, and $S$ the total number of prover runs, counting every restart. The extractor is straight-line, never rewinding, and it succeeds on new statements even when the attacker has seen simulated proofs. For the parameters we chose, the bounds are as follows.

| | Gate proof (Theorems 8, 10) | Streamed proof (Theorems 16, 17) |
|---|---|---|
| Knowledge error | $5Q/2^{128}+Q^2/2^{257}$ | $Q/2^{128}+3Q^2/2^{257}$ |
| It reaches $1/2$ at | $Q=2^{124.7}$ | $Q=2^{126.4}$ |
| Zero-knowledge error | $`4\,\mathrm{Adv}^{\mathrm{prg}}(114S)+3SQ/2^{256}`$ | $71SQ/2^{256}+Q^2/2^{257}$ |

In the last row, the gate prover has true randomness, and $\mathrm{Adv}^{\mathrm{prg}}(114S)$ is the advantage on $114S$ seeds against its generator, which we build from AES-128. The streamed prover derives its randomness from a 256-bit key. Its bound holds when requests are replayed and devices are cloned, provided that there are no faults.

Neither proof quite meets [profile P1](../../conventions.md#security-bounds), the target in these notes of round errors $2^{-128}$ with 256-bit digests and keys. The gate proof has five times that error and 128-bit seeds, and the streamed proof has a 128-bit AES secret.

The four theorems are argued on paper. The interactive protocols beneath them are proved in Lean. For the gate proof, that is completeness, soundness and hiding over an ideal commitment (Theorem 6, for gates of width 2 and $d_0=5$, as in our benchmark). For the streamed proof, it is the completeness and round errors of one group (Lemma 15), and the round errors of the composition under local challenges (Theorem 12). Section H lists the rest.

## What it costs

We have implemented [both provers and both verifiers](../../code/short-proofs/inversion-gates/). Their oracles are raw BLAKE3 or SHA-256 compressions (*hash calls*), and a standard hash mode would add to the costs below. The table's last row is an estimate: it counts the AND gates that a circuit implementing the verifier would need and expresses them in units of one BLAKE3 call. Details are in Section G.

| | Gate proof, one x86 core | Streamed proof, emulated Cortex-M4 |
|---|---|---|
| Statement | 31 Grøstl permutations, wired like a payment: 18,848 S-boxes | Two AES-128 blocks: 320 S-boxes |
| Prover | 236 µs when warm | 4.44 million cycles, 8,044 bytes of RAM |
| Proof | 49,034 bytes | 36,364 bytes |
| Verifier, outside the circuit | 5.1 ms | 2,102 hash calls |
| Verifier in a circuit, estimated in hash calls | 24,000–29,000 | 2,300–2,700 |

The gate prover spends 12.5 ns per S-box, including the commitment and the check of a public table. A wallet that proves a single time has a cold start, with 2.7 ms of setup and then 0.7 ms of proving.

The host bears the cost of this speed. By comparison, our [BLAKE3 wallet proof](blake3-leaf-proof.md) needs 19 to 38 ms for [the 75 or so hash calls of a payment](standalone-leaf-proof.md), yet a circuit verifies it with only about 900 calls. Of the gate prover's time, the gates themselves account for a quarter and the commitment for two fifths.

The streamed proof can serve as a signature, so we set it beside other signers for the same processor. The first two rows are emulated. The others were measured on boards, FAEST by [Aranha et al.](https://eprint.iacr.org/2025/1261) and the rest as reported by [Benadjila and Feneuil](https://eprint.iacr.org/2026/078).

| Signer | Cycles (millions) | RAM (kB) | Output (kB) |
|---|--:|--:|--:|
| The streamed proof, computed once | 4.44 | 8.0 | 36 |
| Our [line signature](../signing/aes-line-signatures.md), computed twice to catch faults | 72 | 18.9 | 11 |
| FAEST-EM-128f, version 1.1 | 158 | 31 | 5.7 |
| MQOM, a variant with smaller trees | 38 | 11.7 | 4.0 |
| ML-DSA-44, tuned for memory | 12 | 5.1 | 2.4 |

With more memory ML-DSA-44 beats our 4.44 million cycles, taking 3.9 million in 44.8 kB. Our low count comes mostly from the small trees. It is paid for in bytes, and again at the host, whose circuit would check the line signature in just 174 hash calls. Local challenges themselves save a second expansion of the seeds, which we estimate at 1.5 million cycles.

## Where it stops

The gates have one input, so they suit AES and Grøstl but not the ANDs of Keccak or the additions of BLAKE3. A byte field has room for at most 128 copies, and the verifier's work is linear in the circuit. The gate prover runs in variable time, and it may have to restart, at a rate that we measure but do not bound.

The streamed proof gives up Tachyon's [small device that never proves](../../goals.md#r5), which sends only a 64-byte signature. It is also fragile: simulated faults reveal the key of our streamed prover, even when it computes everything twice (section F).

Both constructions resist replays and clones in the absence of faults and for a single parameter set. This requires the gate prover to check its witness against an authentic table and, for each proof, either to draw true randomness or to seed its randomness as Lemma 11 describes. Should the seed omit anything the prover uses, two proofs can open the witness (again, section F). The theorems do not make proofs unique, so proofs must not define transaction ids.

For fuller applications of such tools, [Chiang et al.](https://eprint.iacr.org/2025/113) build linking tags and anonymous payments from AES and VOLE-in-the-head, and [Buser et al.](https://eprint.iacr.org/2021/302) build verifiable random functions from symmetric primitives.

## A. Framework

We analyze each proof in two stages. First we treat it as an interactive protocol with perfect commitments, called boxes, and bound the probability that any one challenge rescues a cheating prover. Then Lemma 1 replaces the boxes and the challenges by hashes.

All fields have characteristic 2, so signs are dropped, and $\langle u,v\rangle=\sum_iu_iv_i$. We often use the Schwartz–Zippel lemma: a nonzero polynomial of total degree $d$ over a finite field $K$ vanishes at a uniform point with probability at most $d/|K|$. Sections B and C share one notation, and sections D and E another.

**Definition 1 (box protocol, round-by-round knowledge).** A relation has statements $\mathsf{st}$ and witnesses. A *box protocol* has rounds $i=1,\ldots,r$, each a prover message $m_i$ followed by a challenge $\chi_i$, uniform in a fixed finite set. A message has a clear part and some *boxes*, each holding a string or $\bot$. After $\chi_r$ the verifier reads some boxes, rejects if it reads $\bot$, and decides. If the protocol ends with an answer from the prover, "accepts" means that some answer is accepted.

A *prefix* is $(\mathsf{st},m_1,\chi_1,\ldots,m_i,\chi_i)$ with $0\le i\le r$. The protocol has *round errors* $\varepsilon_1,\ldots,\varepsilon_r$ if there are a set of *doomed* prefixes and an extractor $\mathcal{E}$, both of which see inside all boxes, such that:

- (a) The prefix $(\mathsf{st})$ is doomed.
- (b) A doomed prefix with $i=r$ is rejected.
- (c) If a prefix with $i-1$ rounds is doomed and $\mathcal{E}(\text{prefix},m_i)$ is not a witness, then at most a fraction $\varepsilon_i$ of the challenges $\chi_i$ gives a prefix that is not doomed. Such a challenge *escapes*.

This is the notion of [Chiesa, Manohar and Spooner](https://eprint.iacr.org/2019/834), with boxes. Every prover starts out doomed, and to get out it must either put a witness where the extractor can see it or draw a lucky challenge.

### The oracle

In the one-message proof, a box is a digest, and the extractor opens it by finding the query that produced it. That query may hold further digests, so a single query can stand for a whole transcript. The following terms make this precise.

Each input to the oracle has a *type*. Values are independent and uniform, and begin with a 256-bit *digest*. Reading part of a value counts as a query for all of it. An *entry* is an input with its value, and the *query log* lists the entries of all parties in order of first query. It has at most $Q$ entries, the final verification included. Time is unbounded. Relations are fixed and do not query the oracle.

The proof's format says where an input holds digests. It assigns to each input its *slots*, each a type paired with a 256-bit substring, and there may also be one constant slot. A slot *resolves* to an entry of its type with that digest. One type, $\mathsf{Fin}$, gives the last challenge, and no slot has this type.

Two things could confuse the extractor: a collision, and a digest that is used before it is computed. *Clash* is the event that a new entry, of a type other than $\mathsf{Fin}$, has a digest equal to either of the following:

- the digest of an older entry of its type;
- a slot for its type that is constant, lies in an older entry, or lies in the entry itself.

Without Clash, a slot resolves to at most one entry, that entry is older than the holder of the slot, and no later entry changes this. So the *reading* of an entry, the finite tree obtained by resolving slots repeatedly, is fixed by the older entries and never changes.

**Definition 2 (games).**

- *Knowledge.* The adversary outputs $(\mathsf{st},\mathsf{pf})$, the verifier runs, and an extractor reads the query log. The error is the probability that the proof is accepted and the extractor's output is not a witness.
- *Zero knowledge.* Up to $S$ times, adaptively, the adversary gets a proof of a true statement. The proofs come either from the prover or from a simulator, which sees no witness but may *write* values of $\mathsf{Fin}$. A written value answers all later queries. The error is the difference between the two probabilities that the adversary outputs 1.
- *Knowledge beside the simulator.* This is the knowledge game, except that the adversary first calls the simulator on any statements, and only a statement that was never simulated counts.

### From boxes to hashes

With hashed challenges, a cheating prover can retry a round as often as it likes, but each try costs a query. A round can be made dearer by *grinding*: the verifier demands that some extra bits of the hash be zero, and the prover searches for a nonce that makes them so.

**Lemma 1 (compilation).** Let a non-interactive verifier and a box protocol with round errors $\varepsilon_i$ be related as follows, as long as no Clash has occurred.

- (i) Some entries $z$ are *challenge entries* of a round $i$. Each has a challenge $\chi(z)$ and $g_i\ge 0$ *grinding bits*. Its reading, with the challenges of older challenge entries, gives a prefix of $i-1$ rounds and a message $m_i$.
- (ii) Unless $z$ was written, its challenge and grinding bits are uniform given the older entries, their challenges, the input of $z$ and the event that $z$ causes no Clash.
- (iii) If the verifier accepts, its queries contain challenge entries $z_1,\ldots,z_r$ whose grinding bits are all zero and which give the successive prefixes of one transcript for $\mathsf{st}$. The box verifier accepts that transcript.
- (iv) The simulator writes only at inputs whose reading gives a simulated statement.

Then the knowledge error, also beside the simulator, is at most $Q\max_i2^{-g_i}\varepsilon_i+\Pr[\mathrm{Clash}]$.

*Proof.* The extractor runs $\mathcal{E}$ at $z_1,\ldots,z_r$ and tests the results. Call a new, unwritten entry *lucky* if there is no Clash up to and including it, it is a challenge entry, its prefix is doomed, $\mathcal{E}$ gives no witness there, its grinding bits are zero and its challenge escapes. By (i), (ii) and Definition 1(c), each new entry is lucky with probability at most $\max_i2^{-g_i}\varepsilon_i$. The simulator's ordinary queries count as the adversary's.

Now let the verifier accept a new statement without Clash. By (a) and (b), the transcript passes from doomed to not doomed in some round $i$. By (iv), $z_i$ was not written. Readings do not change, so either $z_i$ was lucky or $\mathcal{E}$ gives a witness there. ∎

## B. Gates over an ideal commitment

Suppose that a commitment will answer just one linear question about the witness. This section reduces a whole circuit to such a question, and section C builds the commitment.

### Gates and table reads

The gates work in a small field $F$, and challenges come from an extension $K\supset F$ with $|K|=2^{128}$. For $c\in K$, let $`\mathrm{bit}_0(c),\ldots,\mathrm{bit}_{127}(c)`$ be its coordinates in a fixed basis over $`\mathbb{F}_2`$. The witness $w\in K^{n_0}$ is packed into *cells*, each an element of $K$, so one cell holds sixteen bytes.

A *form* is an affine function of the witness's bits, $`w\mapsto\varphi_0+\sum_{\iota,c}\varphi_{\iota,c}\,\mathrm{bit}_c(w_{\iota})`$, with coefficients in $K$. It is $F$-valued if they lie in $F$. If the witness lists the outputs of one round's S-boxes, then the next round's inputs are forms, so the linear layer between them needs no constraints.

A map $\mathsf{S}:F\to F$ is *graph-bilinear of width* $t$ if there are $`\mathbb{F}_2`$-linear maps $`q_i,l_i,l'_i:F\to F`$ such that $y=\mathsf{S}(x)$ exactly if

```math
x\,q_i(y)=l_i(x)+l'_i(y)\qquad\text{for }i=1,\ldots,t.
```

The equations share the factor $x$, so a random combination of them still has a single product.

**Lemma 2 (inversion).** Inversion with $0\mapsto 0$ has width 2, by the equations $x\sqrt{y}=\sqrt{x}$ and $xy^2=y$.

*Proof.* Squaring is an additive bijection. So the pair says $x(xy+1)=0$ and $y(xy+1)=0$. If $x\ne 0$ this means $xy=1$, and if $x=0$ it means $y=0$. ∎

Our benchmark also reads a public table at a secret position. It names the row and the column by *one-hot* vectors, which have a single 1. In characteristic 2, summing the bits shows only that their weight is odd, and one more product rules out the weights above 1. [Cui et al.](https://eprint.iacr.org/2024/040) test for weight one in a VOLE proof, and [Setty, Thaler and Zhu](https://eprint.iacr.org/2025/105) address memory by such vectors.

**Lemma 3 (one-hot test and reads).** Bits $u_1,u_2,\ldots$ have weight at most 1 exactly if $\langle\alpha,u\rangle\langle\alpha^2,u\rangle+\langle\alpha^3,u\rangle$ is the zero polynomial in $\alpha_1,\alpha_2,\ldots$, where powers are taken entrywise. If also $\sum u_i=1$, the weight is 1. For one-hot $u,v$ and a public table $\mathsf{T}$, the selected entry is $`\sum_pu_p(\mathsf{T}v)_p`$, a sum of products of two forms.

*Proof.* As $u_i^2=u_i$, the polynomial is $`\sum_{i<j}u_iu_j(\alpha_i\alpha_j^2+\alpha_i^2\alpha_j)`$, and these monomials are distinct. The rest is immediate. ∎

### The relation

Think of $k$ copies of a permutation, each with $J$ layers of $P$ S-boxes. We label the copies by an $`\mathbb{F}_2`$-subspace $H\subset F$ with $k$ elements. The protocol also needs another coset $H'$ of $H$, so $2k\le|F|$.

A gate is indexed by a copy $j\in H$, a layer $r\le J$ and a position $p\le P$. There are $G=JP$ gates in a copy and $N=kG$ in all. A gate has $F$-valued forms $x$ and $y$, its input and output. Write $q_i$ for the form $q_i(y)$ and $`\bar{l}_i`$ for $`l_i(x)+l'_i(y)`$. The *gate errors* are $`\mathrm{er}_i(j,r,p)=xq_i+\bar{l}_i`$. An unused copy has all forms zero. A pair $(r,p)$ may be *absent*, as when an output is truncated, and then $`q_i=\bar{l}_i=0`$ in every copy.

The verifier's first message consists of the *top challenges*, which are independent elements of $K$. They are $a_1,\ldots,a_J$ for the layers, $b_1,\ldots,b_P$ for the positions, $\beta$ for the equations of a gate, $\alpha$ for tests like that of Lemma 3, and as many more as the statement needs.

Everything else in the statement is *glue*: linear equations, products of bits, selections, one-hot tests and table reads. A *glue equation* $e$ is an expression

```math
\Gamma_e=\sum_{n\in I_e}A_nB_n+\Psi_e,
```

where $A_n,B_n,\Psi_e$ are forms whose coefficients are polynomials in $\alpha$. It holds if $\Gamma_e(w)$ is the zero polynomial in $\alpha$. A witness is *valid* if all gate errors vanish and all glue equations hold.

The glue is checked in one sum, $\Gamma=\sum_ewt_e\Gamma_e$. Each *weight* $wt_e$ is a monomial in the top challenges other than $a$ and $\alpha$. The weights are distinct, so that two errors cannot cancel, and none is constant. Let $d_0$ be the maximum of $t+1$ and the formal degree of $\Gamma$ in the top challenges.

### Claims and halving

The prover's first message is one box, which holds $w$ and some uniform *pad* cells. The verifier consults it only once. It names weights and a value, and learns whether that $K$-linear combination of all the cells has that value. Until then, pads hide whatever the prover sends. Every $\pi$ below is a pad cell of its own. [Frigo and shelat](https://eprint.iacr.org/2024/2010) hide the messages of a sumcheck in this way, under pads committed with the witness.

The parties carry a *claim* from round to round: a public value $v\in K$, and a public function $\Phi$ of the cells that is supposed to equal it. The claim's *error* is $v+\Phi$. Each round simplifies $\Phi$, and with high probability keeps a nonzero error nonzero.

The main tool halves an inner product, as in the Limbo proof of [Delpech de Saint Guilhem, Orsini and Tanguy](https://eprint.iacr.org/2021/215). Take a claim about $A_1B_1+A_2B_2$. That sum is the middle coefficient of the quadratic $(A_1+\tau A_2)(\tau B_1+B_2)$. The prover sends the two outer coefficients, the verifier picks $\tau$, and a claim about two products has become a claim about one.

In general, let $\Phi=\langle A,B\rangle+\Psi$, and cut the vectors into halves lo and hi. In a *halving step* the prover sends the padded *cross terms*

```math
c_0=\langle A_{\mathrm{lo}},B_{\mathrm{hi}}\rangle+\pi,\qquad c_2=\langle A_{\mathrm{hi}},B_{\mathrm{lo}}\rangle+\pi'.
```

For the challenge $\tau\in K$, the new claim has

```math
A'=A_{\mathrm{lo}}+\tau A_{\mathrm{hi}},\qquad B'=\tau B_{\mathrm{lo}}+B_{\mathrm{hi}},\qquad\Psi'=\tau\Psi+\pi+\tau^2\pi',\qquad v'=c_0+\tau v+\tau^2c_2.
```

**Lemma 4 (halving).** Let $\mathrm{err}$ be the old error, and let the sent values differ from the prescribed ones by $\delta_0$ and $\delta_2$. Then the new error is $`\delta_0+\tau\,\mathrm{err}+\tau^2\delta_2`$. So a nonzero error becomes zero for at most two values of $\tau$.

*Proof.* $`\langle A',B'\rangle=\langle A_{\mathrm{lo}},B_{\mathrm{hi}}\rangle+\tau\langle A,B\rangle+\tau^2\langle A_{\mathrm{hi}},B_{\mathrm{lo}}\rangle`$. ∎

### The protocol

**Step 0: commit.** The prover sends the box and the value $`m_{*}=\pi_{*}`$ of one pad, and receives the top challenges. Revealing a pad achieves nothing yet. Section C will use it to bring its own masks into the claim.

**Step 1: collapse the copies.** We view the $k$ copies of a gate as the values of polynomials on $H$. This follows the check of inverses in Banquet, by [Baum et al.](https://eprint.iacr.org/2021/068), and the univariate skip of [Gruen](https://eprint.iacr.org/2024/108). For an $F$-valued family $f_j$, let $\hat{f}=\sum_jL_jf_j$, with the Lagrange basis $L_j$ on $H$. For each pair $(r,p)$ put $`X_{rp}=\hat{x}`$, $`Y_{rp}=\sum_i\beta^{i-1}\hat{q}_i`$ and $`R_{rp}=\sum_i\beta^{i-1}\widehat{\bar{l}}_i`$, and let

```math
C=\sum_{r,p}a_rb_p(X_{rp}Y_{rp}+R_{rp}).
```

This polynomial has degree at most $2k-2$. If every gate is right it vanishes on $H$, so its values on $H'$ determine it. As $H'$ lies in $F$, the prover can find those values while multiplying secrets by secrets only in the small field.

The prover sends $c_h=C(h)+\pi_h$ for $h\in H'$, and receives $\zeta\in K$. With the Lagrange basis $\Lambda_h$ on $H\cup H'$, the first claim is

```math
v=m_{*}+\sum_{h\in H'}\Lambda_h(\zeta)c_h,\qquad\Phi=C(\zeta)+\Gamma+\pi_{*}+\sum_{h\in H'}\Lambda_h(\zeta)\pi_h.
```

**Step 2: halve.** What remains is one product per gate of a single copy, and the products of the glue. Write $\Phi=\langle A,B\rangle+\Psi$, where the pairs of factors are $`(X_{rp}(\zeta),a_rb_pY_{rp}(\zeta))`$ and $(A_n,wt_eB_n)$. Fill the list with zeros to a power of two $n_1\ge 8$, and halve down to 8 pairs.

**Step 3: remove the last products.** A product becomes linear once one factor is public, so the prover reveals $A$ under a mask $\mathbf{p}$ of 8 pad cells. It sends $c=\langle\mathbf{p},B\rangle+\pi$ and receives $\eta$. It stops if $\eta=0$, and otherwise sends $A'=A+\eta\mathbf{p}$. A challenge $\rho\in K^8$ adds a check of $A'$ to the claim, which becomes

```math
v'=v+\eta c+\langle\rho,A'\rangle,\qquad\Phi'=\langle A',B\rangle+\langle\rho,A+\eta\mathbf{p}\rangle+\Psi+\eta\pi,
```

with $A'$ as sent.

**Step 4: separate cells from bit positions.** Now $\Phi$ is a form in $w$ plus a $K$-linear function $\Psi$ of the pads. Move the form's constant into $v$. The claim is linear in the *bits* of the cells, but the box answers only questions that are linear in whole cells. The last two steps bridge this gap by the ring switching of [Diamond and Posen](https://eprint.iacr.org/2024/504).

A public rule writes the form's coefficients as a sum of $M$ *terms*, $`\varphi_{\iota,c}=\sum_{m<M}\omega_m(\iota)g_m(c)`$, where $M$ is a power of two. Each term is a weight for the cell times a weight for the bit position. With $`Z_m(c)=\sum_{\iota}\omega_m(\iota)\,\mathrm{bit}_c(w_{\iota})`$, the form is an inner product $\langle Z,g\rangle$ of length $128M$. Halve over $m$, with $Z$ in the role of $A$, until one pair $Z,g\in K^{128}$ is left.

**Step 5: transpose.** A vector $u\in K^{128}$ is a square matrix of bits, and its transpose $u^{\top}$ has $`\mathrm{bit}_i(u_c^{\top})=\mathrm{bit}_c(u_i)`$. An entry of $Z$ takes one bit from each cell, so an entry of $Z^{\top}$ is a sum of whole cells, which the box can check. The prover therefore reveals $Z$, masked and transposed.

Let $\mu$ be 128 pad cells. The prover sends $c=\langle\mu^{\top},g\rangle+\pi$ and receives $\lambda$. It sends $s=(\mu^{\top}+\lambda Z)^{\top}$ and receives $\theta\in K^{128}$. With $`s^{*}`$ for the prescribed value of $s$, the last claim is

```math
v'=\lambda v+c+\langle s^{\top},g\rangle+\langle\theta,s\rangle,\qquad\Phi'=\lambda\Psi+\pi+\langle\theta,s^{*}\rangle.
```

The verifier asks the box whether $\Phi'=v'$. The next lemma shows that this is a question the box can answer, and that few terms suffice when every layer is wired alike.

**Lemma 5 (terms).**

- (a) $M=128$ always works.
- (b) After step 4, $`Z(c)=\sum_{\iota}\omega(\iota)\,\mathrm{bit}_c(w_{\iota})`$, where $\omega$ is folded from the $\omega_m$ as $Z$ is from the $Z_m$.
- (c) $`\langle\theta,s^{*}\rangle=\langle\theta,\mu\rangle+\sum_{\iota}\vartheta_{\iota}w_{\iota}`$ with $`\vartheta_{\iota}=\sum_i\theta_i\,\mathrm{bit}_i(\lambda\omega(\iota))`$. This is $K$-linear in the cells.
- (d) Let the wiring be *layer-uniform*: $P\ge 8$ is a power of two; each state $`y_{j,r}\in F^P`$, for $0\le r\le J$, fills $\sigma_0$ cells of its own in one layout; $`x_{j,r}=\mathsf{A}y_{j,r-1}+\text{const}`$ for one $`\mathbb{F}_2`$-linear $\mathsf{A}$; and pair $(r,p)$ has index $(r-1)P+p-1$ in step 2. Then $4\sigma_0$ terms suffice for the gates. If the last layer has absent pairs whose outputs are whole uncommitted cells, $5\sigma_0$ suffice.

*Proof.* (a) Take $`\omega_m(\iota)=\varphi_{\iota,m}`$, and let $g_m(c)$ be 1 for $c=m$ and 0 otherwise.

(b) $Z_m$ is $K$-linear in $\omega_m$.

(c) Transposition is additive and an involution, so $`s^{*}=\mu+(\lambda Z)^{\top}`$. Bit $i$ of $\lambda Z(c)$ is $`\sum_{\iota}\mathrm{bit}_i(\lambda\omega(\iota))\,\mathrm{bit}_c(w_{\iota})`$, so $`(\lambda Z)_i^{\top}=\sum_{\iota}\mathrm{bit}_i(\lambda\omega(\iota))\,w_{\iota}`$.

(d) Each halving gives a pair a factor that depends on one bit of its index, and step 3 gives it a factor that depends on the three lowest bits. So $`X_{rp}`$, $`Y_{rp}`$ and $`R_{rp}`$ each enter with a weight of the shape $`a'_rb'_p`$. The forms fall into four classes: $x$, the $q_i(y)$, the $l_i(x)$ and the $`l'_i(y)`$. Each class thus contributes a constant and $`\sum_{j,r}L_j(\zeta)a'_r\,\gamma(y_{j,r})`$, for one $`\mathbb{F}_2`$-linear $\gamma:F^P\to K$. Splitting $\gamma$ by cell gives $\sigma_0$ terms. With absent pairs, only the class $l_i(x)$ needs another $\gamma$ in the last layer. ∎

### Soundness and hiding

**Theorem 6 (gates).** The protocol is perfectly complete if $\eta\ne 0$. With the extractor that outputs $w$, its round errors are

| Challenge | Top | $\zeta$ | Each halving | Each of $\eta,\rho,\lambda,\theta$ |
|---|---|---|---|---|
| Error times $\vert K\vert$ | $d_0$ | $2k-1$ | 2 | 1 |

It sends $s_0+129$ cells in the clear and uses as many pads, where $s_0=k+2\log_2(n_1/8)+9+2\log_2M+1$. For a valid $w$ and any challenges with $\eta\ne 0$, the map from pads to messages is a bijection, and no message after $`m_{*}`$ depends on $`\pi_{*}`$. The final weight of $`\pi_{*}`$, and of $`m_{*}`$ in $v$, is $\varsigma=\lambda\prod\tau$, with the product over all halving challenges.

*Proof.* Fix the cells, and let $`e_0=m_{*}+\pi_{*}`$. Put $`D_j=\sum_{r,p,i}a_rb_p\beta^{i-1}\mathrm{er}_i(j,r,p)`$, the combined error of copy $j$. After the top challenges, a prefix is doomed if $D_j+\Gamma+e_0\ne 0$ for some $j$. Later it is doomed if the current claim's error is nonzero, and the box rejects a nonzero final error. In each round below, $\mathrm{err}$ is the error before that round.

*Top challenges.* Let $w$ be invalid. The monomials of $D_j$ are distinct and contain some $a_r$. Those of $\Gamma$ contain no $a_r$ and are not constant. Since the $wt_e$ are distinct and free of $\alpha$, $\Gamma$ is the zero polynomial only if every $\Gamma_e$ is. So for some fixed $j$, $D_j+\Gamma+e_0$ is a nonzero polynomial of degree at most $d_0$. This is why no weight may be constant: the prover could cancel an error of weight 1 by its choice of $e_0$.

*Step 1.* The error is the value at $\zeta$ of $`e_0+\Gamma+C+\sum_{h\in H'}\Lambda_h(c_h+\pi_h)`$, which has degree at most $2k-1$. At $j\in H$ the last sum vanishes and $C(j)=D_j$, so after a doomed prefix this polynomial is nonzero. For an honest prover, $C$ vanishes on $H$ and equals the last sum, and $e_0=\Gamma=0$.

*Steps 2 and 4.* Apply Lemma 4.

*Step 3.* Put $`A^{*}=A+\eta\mathbf{p}`$. After $\eta$, the current claim is $v+\eta c$ against $`\langle A^{*},B\rangle+\Psi+\eta\pi`$. If $c$ is off by $\delta$, its error is $\mathrm{err}+\eta\delta$. After $\rho$ the error is $`\mathrm{err}+\langle A'+A^{*},B+\rho\rangle`$. That is the old error if $`A'=A^{*}`$, and a nonconstant affine function of $\rho$ otherwise.

*Step 5.* After $\lambda$, the current claim is $\lambda v+c$ against $`\langle s^{*\top},g\rangle+\lambda\Psi+\pi`$. If $c$ is off by $\delta$, its error is $`\lambda\,\mathrm{err}+\delta`$, because $`\langle s^{*\top},g\rangle=\langle\mu^{\top},g\rangle+\lambda\langle Z,g\rangle`$. After $\theta$ the error is $`\mathrm{err}+\langle(s+s^{*})^{\top},g\rangle+\langle\theta,s+s^{*}\rangle`$, and we argue as for $\rho$. The same formulas keep an honest prover's error at zero.

*Pads.* There are $s_0+129$ pads and as many message cells, so it is enough to recover the pads from the messages. The vector $A'$ gives $\mathbf{p}$. Then $\omega_m$, $g_m$ and $Z$ are known, and $s$ gives $\mu$. Every other message is its own pad plus a known value. Finally, only the halvings and $\lambda$ scale $v$ and $\Psi$, which gives $\varsigma$. ∎

For $t=2$ and $d_0=5$, [Lean proves](../../lean/short-proofs/inversion-gates/GateProtocol.lean) that the whole protocol is complete, that an invalid witness is accepted with probability at most the sum of the round errors, and that pads map bijectively to messages when $\eta\ne 0$. It also proves each round's count, from a nonzero error before that round. That these counts fit together as in Definition 1, which Theorem 8 uses, is the argument above. The rule of step 4 is a parameter of these theorems, and the rule of Lemma 5(a) is an instance. The count of cells and the claims about $`\pi_{*}`$ are argued on paper.

So however the challenges are chosen, as long as $\eta\ne 0$, each sequence of messages has probability $|K|^{-s_0-129}$, and the box answers yes to the prescribed question. A verifier that asks that question learns nothing about the witness.

### The prover's work

The point of the next count is where the work falls. Whatever is done once per gate is a product in the small field or an addition. The gates need products in $K$ only for one copy or one layer, and a few times per cell of sixteen bytes.

A public table $\mathsf{T}$ has a cost of its own. Once step 3 has made one factor public, a read $`\sum_pu_p(\mathsf{T}v)_p`$ involves the table only through $`\sum_pc_p(\mathsf{T}v)_p`$, for some public *row weights* $c_p$.

**Proposition 7 (prover work).** Let the wiring be layer-uniform, and let all reads of $\mathsf{T}$ have the same row weights, up to a scalar. Beyond computing the witness and committing to it, the prover needs:

- $tN$ products of two secret elements of $F$;
- $(2t+1)N\log_2k$ products with constants of $F$;
- $`(t+2)N\log_2|F|+128\sum_m|\mathrm{supp}\,\omega_m|+128n_0`$ additions of an element of $K$ selected by a bit;
- $kP+5n_1+512M+|\mathsf{T}|$ products in $K$;
- for the public weights, $`O(n_1+\sum_m|\mathrm{supp}\,\omega_m|+t(P+J+k)\log_2|F|)`$ products, work proportional to the size of the glue, and three applications of the transpose of $\mathsf{A}$ to a vector over $K$.

The degree of $\mathsf{S}$ does not enter.

*Proof.* Step 1 extends $`x,q_i,\bar{l}_i`$ from $H$ to $H'$. Each of these $G(2t+1)$ families takes two additive Fourier transforms, of $(k/2)\log_2k$ constant products each. The step then forms $t$ products at each of $kG$ points, sums the bits of these $t$ arrays over $r$ and $i$ with public weights, and contracts with $b$.

Step 2 folds the bits of $x$ and $y$, with one public weight per copy and bit, and scales $B$ once. A halving of length $n$ takes $2n$ products, which comes to less than $4n_1$ in all. After step 3, the weights on a read's one-hot vector $v$ are the combination of the rows of $\mathsf{T}$ with coefficients $c_p$. The reads share these coefficients up to a scalar, so one pass over the table serves them all.

Step 4 forms the $Z_m$ and halves from length $128M$. Together with step 5, its messages stay within $512M$ products. Lemma 5(c) gives the last pass over the cells. ∎

The saving is a constant factor: for $|F|=256$ we have $k\le 128$, so $n_1\ge N/128$. The verifier computes all the public weights too, so its work is linear in the wiring and the table.

Uniform wiring saves time rather than bytes. For other wiring Theorem 6 holds with $M=128$, which sends only four cells more than our benchmark's $M=32$. But computing the coefficients for step 4 can then cost up to the square of the number of committed bits.

## C. One message over a subspace-VOLE commitment

It remains to build the box. A tree of eight seeds gives three bits of soundness, so 43 trees would do, but the witness would have to be sent 43 times, once under each tree's mask. The *subspace VOLE* of [Roy](https://eprint.iacr.org/2022/192) and [Baum et al.](https://eprint.iacr.org/2023/996) replaces that repetition by an error-correcting code. [Lin, Xing and Yao](https://eprint.iacr.org/2024/1431) run sumcheck, a relative of our halving, over VOLE commitments, as do [Ding and Huang](https://doi.org/10.1109/sp61157.2025.00055) in Phecda (IEEE S&P 2025).

Picture a matrix of cells with 114 columns, each the vector $u$ of one tree. The first 72 columns supply the pads and mask the witness. The prover corrects the other 42 so that every row is a codeword. It folds the rows into one, by more halving, and reveals that row. The codewords of a false row and the true one differ in at least 43 positions, and at each of them a liar must guess which of eight seeds will stay closed. That makes 129 bits.

### Parameters

Let $`\mathbb{F}=\mathbb{F}_{256}\subset K`$, so that a cell is also a vector of 16 elements of $\mathbb{F}$.

| Symbol | Meaning | Our value |
|---|---|--:|
| $n$ | Length of the code, with one tree per *position* | 114 |
| $\kappa$ | Dimension of the code | 72 |
| $\nu$ | Depth of a tree | 3 |
| $n_2$ | Cells in a column, and so the number of rows | 23 |
| $\phi$ | Halvings over the rows, with $n_2\le 2^{\phi}$ | 5 |
| $h$ | Bytes in a column's check part, at most 32 | 29 |
| $\sigma$ | Bits in a seed | 128 |
| $z$ | Corrections that the proof skips | 12 |

$\mathrm{Enc}:\mathbb{F}^{\kappa}\to\mathbb{F}^n$ is a systematic code of the greatest possible distance, $d=n-\kappa+1$, and is applied row by row. On vectors over $K$ it acts coordinate by coordinate, is $K$-linear and keeps distance $d$. The leaves of a tree are labeled by a set $\mathcal{L}\subset\mathbb{F}$, which has $2^{\nu}$ elements and contains 0.

A *column* $u\in\mathbb{F}^{\ell}$ consists of $n_2$ cells $u[b]$ and a *check part* $u^{\mathrm{ck}}\in\mathbb{F}^h$, so ours have $\ell=397$ bytes. The check part masks a hash of the column, with which the verifier tests the corrections. For a key $\varrho\in K^{2\times n_2}$, the hash $\Theta(u)$ is $u^{\mathrm{ck}}$ plus the first $h$ coordinates of $`(\sum_b\varrho_{1b}u[b],\sum_b\varrho_{2b}u[b])`$. It is $\mathbb{F}$-linear.

Seeds are expanded by a generator $\mathsf{G}(\text{seed};\text{tweak})$, whose tweaks are the salt, the position and the node in the tree. $\mathrm{Adv}^{\mathrm{prg}}(U)$ is the advantage in telling its outputs on $U$ independent seeds, at chosen tweaks, from uniform strings. A hybrid argument bounds it by $U$ times the advantage for one seed.

The oracle types $`\mathsf{Leaf}_{i,\xi}`$, $\mathsf{Root}$, $`\mathsf{Col}_i`$, $\mathsf{Chk}$ and $\mathsf{Opn}$ make commitments, and each takes the salt and a string. Messages are *absorbed* by a chain of queries. $`\mathsf{Ch}_1`$ takes the salt and a string. For $i\ge 2$, $`\mathsf{Ch}_i`$ takes a state, a message and a nonce, and $\mathsf{Fin}$ takes a state and a nonce. The state is the digest of the previous query in the chain. It is a slot, as is every digest named below. The challenge and the grinding bits of $`\mathsf{Ch}_i`$ are the part of its value after the digest.

The verifier fixes the parameters. The statement $\mathsf{st}$ holds everything that the verifier reads: the parameters ($z$ included), the numbers of grinding bits, the wiring, the public values and the table. A table may be replaced by its digest under a further type, if the verifier has made that query on the table that it uses.

### The prover

The prover refuses an invalid $w$. Its randomness is a 256-bit salt and two seeds per position.

**Step 1: commit to the columns.** For $i\le n$, expand the two seeds by $\mathsf{G}$ through $\nu-1$ binary levels, to leaves $`sd_{i\xi}`$ for $\xi\in\mathcal{L}$. Put $`com_{i\xi}=\mathsf{Leaf}_{i,\xi}(sd_{i\xi})`$ and $`r_{i\xi}=\mathsf{G}(sd_{i\xi})\in\mathbb{F}^{\ell}`$, and let

```math
u_i=\sum_{\xi}r_{i\xi},\qquad v_i=\sum_{\xi}\xi\,r_{i\xi},\qquad c_i=u_i+\mathrm{Enc}(u_1,\ldots,u_{\kappa})_i.
```

The *correction* $c_i$ is 0 for $i\le\kappa$. Absorb $\mathsf{st}$, $\mathsf{Root}(com)$ and the digests $`dg_i=\mathsf{Col}_i(c_i)`$ for $i>\kappa$. The challenge is $\varrho$.

**Step 2: run the gates.** Row $b$ is $`\mathbf{W}_b=(u_i[b])_{i\le\kappa}\in K^{\kappa}`$. Two rows, $`\mathbf{M}_0`$ and $`\mathbf{M}_1`$, are set aside as *mask rows*, to hide step 3. The entries of the other rows serve as pads, or mask the cells of the witness. The one special pad is $`\pi_{*}=\mathbf{M}_0(1)+\mathbf{M}_1(2)`$, which puts both mask rows into the final claim.

Absorb the hashed columns $`\tilde{u}=(\Theta(u_i))_{i\le\kappa}`$, the $\mathsf{Chk}$ digest of $`\tilde{v}=(\Theta(v_i))_{i\le n}`$, the differences $`df_{\iota}=w_{\iota}+\text{its entry}`$, and $`m_{*}`$. Then run section B. The challenge $\zeta$, which has the largest error at our parameters, gets four grinding bits, and the prover takes the least nonce that passes.

**Step 3: fold the rows.** Arrange the rows in $2^{\phi}$ places: $`\mathbf{M}_0`$ first, then the other rows, then zero rows, and $`\mathbf{M}_1`$ last. Add $\langle\vartheta,df\rangle$ to the claimed value $v$. The claim now reads $`v=\sum_b\langle\mathbf{W}_b,\mathbf{B}_b\rangle`$, with public rows of weights $`\mathbf{B}_b`$. Among them, $`\mathbf{B}_{\mathrm{first}}=\varsigma\mathbf{e}_1`$ and $`\mathbf{B}_{\mathrm{last}}=\varsigma\mathbf{e}_2`$, for the unit vectors $`\mathbf{e}_1,\mathbf{e}_2`$. Halve over the places, without pads, under challenges $`\tau_1,\ldots,\tau_{\phi}`$. This leaves one row $`\mathbf{y}=\sum_b\varpi_b\mathbf{W}_b`$ and one row of weights $\mathbf{B}$.

The mask rows have to hide $\mathbf{y}$ and all these cross terms, and a public test makes sure that they do. In round $q$, number the $2h_q$ places from 0. The *partners* are the current rows $`\mathbf{B}_{h_q}`$ and $`\mathbf{B}_{h_q-1}`$, which meet the mask rows in the two cross terms. The run is *good* if $`\eta,\varsigma,\tau_1,\ldots,\tau_{\phi}`$ are nonzero and the $2\phi-2$ partners of the rounds $`q<\phi`$ are linearly independent on coordinates $3,\ldots,\kappa$. Any stronger public test may be used instead.

If the run is not good, output $\bot$. Otherwise absorb $\mathbf{y}$ and the $\mathsf{Opn}$ digest of $`v^{\varpi}=(\sum_b\varpi_bv_i[b])_{i\le n}`$.

**Step 4: open.** The last challenge is $\Delta\in\mathcal{L}^n$, read from $\mathsf{Fin}$. Where $\Delta_i=0$ the verifier has no use for $c_i$, so the prover grinds for zeros and sends digests in place of those corrections. [Katz, Kolesnikov and Wang](https://eprint.iacr.org/2018/475) omit an unneeded correction in a similar way. [Baum et al.](https://eprint.iacr.org/2024/490) and [Beullens, Katsumata and Pintore](https://eprint.iacr.org/2020/646) favor challenges that have short answers.

Take the least nonce for which $\Delta$ has at least $z$ zeros at positions above $\kappa$. The first $z$ of these positions are *skipped*. Nonces have at least 32 bits, and an exhausted range gives $\bot$. The proof has a fixed length, and consists of:

- the salt, the clear messages, the nonces, the skipped set and the digests of $\mathsf{Root}$, $\mathsf{Chk}$ and $\mathsf{Opn}$;
- for each $i>\kappa$, the digest $dg_i$ if $i$ is skipped, and $c_i$ if not;
- for every position, $`com_{i\Delta_i}`$ and the $\nu$ sibling seeds along the path to leaf $\Delta_i$.

### The verifier

The verifier recomputes the chain, the grinding bits, $\Delta$ and all the opened leaves, and checks the skipped set against $\Delta$. For each position it forms

```math
q_i=\Delta_ic_i+\sum_{\xi}(\Delta_i+\xi)r_{i\xi}.
```

It checks that $\langle\mathbf{y},\mathbf{B}\rangle=v$, and it checks the three digests: $\mathsf{Root}$ on $com$, $\mathsf{Chk}$ on the values $`\Theta(q_i)+\Delta_i\mathrm{Enc}(\tilde{u})_i`$, and $\mathsf{Opn}$ on the values $`\sum_b\varpi_bq_i[b]+\Delta_i\mathrm{Enc}(\mathbf{y})_i`$. Since $q_i=v_i+\Delta_i(u_i+c_i)$, every output of the honest prover other than $\bot$ is accepted.

### Knowledge

**Theorem 8 (knowledge).** The knowledge error, also beside the simulator of Theorem 10, is at most $Q\varepsilon+Q^2/2^{257}$, where

```math
\varepsilon=\max\left\{\binom{n}{\kappa+1}256^{-h},\ \frac{d_0}{2^{128}},\ \frac{2k-1}{2^{132}},\ \frac{2}{2^{128}},\ 2^{-\nu d}\right\}.
```

No property of $\mathsf{G}$ is used.

The five terms belong to $\varrho$, the top challenges, $\zeta$, the halvings and $\Delta$. Our benchmark has $k=32$ and $d_0=5$, so the second is the largest, and $\varepsilon=5/2^{128}$. [A script](../../code/short-proofs/inversion-gates/reference.py) evaluates the bound.

*Proof.* We apply Lemma 1. The boxes are the leaf seeds, the $c_i$, $\tilde{v}$ and $v^{\varpi}$. Each holds the input of the entry to which its slot resolves, or $\bot$ if the slot does not resolve or the salt differs.

An entry has at most one slot per type and none of its own type. So each older entry forbids one digest, and $\Pr[\mathrm{Clash}]\le\binom{Q}{2}/2^{256}$. Conditions (i) to (iii) hold by the format: challenges are independent of digests, and the queries of an accepting verifier are the entries to which the slots resolve. The simulator makes its chain queries before it writes, which gives (iv). It remains to find the round errors.

*The challenge $\varrho$.* If $\tilde{v}$ or $v^{\varpi}$ is $\bot$, no $\Delta$ is accepted. Call a position *defined* if none of its leaf boxes, nor its correction, is $\bot$, and there put $`u'_i=u_i+c_i`$. A set of $\kappa+1$ positions has one parity check, up to scaling, and its *syndrome* is that combination of the $`u'_i`$. After $\varrho$, the prefix is doomed if $\Theta$ sends no nonzero syndrome of defined positions to zero.

A nonzero syndrome whose cells are all zero never hashes to zero, and the hash of any other nonzero syndrome is uniform in $\mathbb{F}^h$. A union bound gives the first term. Every later definition of doomed includes this condition, until $\Delta$. After $\Delta$, doomed means rejected.

*The committed rows.* Given $\tilde{u}$, let $\mathcal{A}$ be the set of defined positions with $`\Theta(u'_i)=\mathrm{Enc}(\tilde{u})_i`$. A position outside $\mathcal{A}$ passes for at most one $\Delta_i$. Indeed, a leaf box $\bot$ is read unless it is leaf $\Delta_i$, and a box $c_i=\bot$ is read unless $\Delta_i=0$. Otherwise the check reads $`\Delta_i(\Theta(u'_i)+\mathrm{Enc}(\tilde{u})_i)=\tilde{v}_i+\Theta(v_i)`$, with a nonzero bracket.

If $`|\mathcal{A}|<\kappa`$, the prefix stays doomed until $\Delta$, where $d$ positions pass for at most one value each. Otherwise $\Theta$ sends all syndromes inside $\mathcal{A}$ to zero, so they vanish, and $u'$ agrees on $\mathcal{A}$ with the encoding of unique rows $`\mathbf{W}^{*}`$. These rows and $df$ fix all the cells before the top challenges. From there we use the doomed prefixes and the extractor of Theorem 6, and then Lemma 4 for the rows.

*The challenge $\Delta$.* If the last error is nonzero and $\langle\mathbf{y},\mathbf{B}\rangle=v$, then $\mathbf{y}$ differs from the true row $`\mathbf{y}^{*}=\sum_b\varpi_b\mathbf{W}_b^{*}`$. The support of $`\mathrm{Enc}(\mathbf{y}+\mathbf{y}^{*})`$ has at least $d$ positions. Each of them either lies outside $\mathcal{A}$ or has a check $`\Delta_i\mathrm{Enc}(\mathbf{y}+\mathbf{y}^{*})_i=\text{const}`$. So a uniform $\Delta$ is accepted with probability at most $2^{-\nu d}$. The rule on zeros only adds a condition. ∎

### Zero knowledge

Pads hide the messages of section B, which leaves those of the fold. The idea is that one mask row is spent on hiding $\mathbf{y}$. The other is seen only through its inner products with the partners, and these are uniform when the partners are independent.

**Lemma 9 (mask rows).** Fix all rows but the masks, and fix the challenges and weights of a good run. For uniform $`\mathbf{M}_0,\mathbf{M}_1`$, the $2\phi$ cross terms of the fold and $\mathbf{y}$ are jointly uniform in $K^{2\phi+\kappa}$. Also $\mathbf{B}\ne 0$.

*Proof.* $`\mathbf{M}_0`$ stays in the first place with coefficient 1. In round $q$ it enters only the first cross term, through the partner $`\mathbf{B}_{h_q}`$. $`\mathbf{M}_1`$ stays in the last place, with coefficient $`\tau_1\cdots\tau_{q-1}`$, and enters only the second, through $`\mathbf{B}_{h_q-1}`$. At the end $`\mathbf{y}=\mathbf{M}_0+\tau_1\cdots\tau_{\phi}\mathbf{M}_1+\text{const}`$, so $`(\mathbf{y},\mathbf{M}_1)`$ is uniform. Given $\mathbf{y}$, each cross term is a nonzero multiple of $`\langle\mathbf{M}_1,\text{partner}\rangle`$ plus a constant.

It remains to see that all $2\phi$ partners are independent. The first row of weights folds as $`\tau_q\mathbf{B}_0+\mathbf{B}_{h_q}`$, and the last as $`\tau_q\mathbf{B}_{h_q-1}+\mathbf{B}_{\mathrm{last}}`$. So the partners of round $\phi$ are $`\varsigma\mathbf{e}_2`$ and $`\varsigma\tau_1\cdots\tau_{\phi-1}\mathbf{e}_1`$, each plus a combination of earlier partners. In a good run the earlier partners, $`\mathbf{e}_1`$ and $`\mathbf{e}_2`$ are independent, hence so are all the partners. Finally, $\mathbf{B}$ is a nontrivial combination of the last two. ∎

The simulator chooses the last challenge first, so it knows which leaves will stay closed.

1. It draws the salt, and then uniform values for $\mathsf{Fin}$ at nonces $0,1,\ldots$ until one has enough zeros or the range ends. The last of them is $\Delta$.
2. It draws the sibling seeds, and uniform values for $`com_{i\Delta_i}`$, for $c_i$ at all $i>\kappa$, and for $\tilde{u}$, $df$, $`m_{*}`$ and the later messages.
3. It runs the chain, computing the three digests as the verifier does, and outputs $\bot$ by the prover's rules. It draws $\mathbf{y}$ uniformly subject to $\langle\mathbf{y},\mathbf{B}\rangle=v$.
4. It writes the drawn values of $\mathsf{Fin}$. If none had enough zeros, it outputs $\bot$.

**Theorem 10 (zero knowledge with true randomness).** If the prover draws its randomness uniformly for each run, and $S$ counts all runs, those that output $\bot$ included, the zero-knowledge error is at most

```math
(\nu+1)\,\mathrm{Adv}^{\mathrm{prg}}(nS)+2SQ/2^{256}+nS2^{\sigma-8\ell}.
```

The distinguishers run the adversary and the $S$ provers, sample the oracle, and evaluate $\mathsf{G}$ once per query.

At our parameters the last term is $114S/2^{3048}$, far below $SQ/2^{256}$. So the error is at most $`4\,\mathrm{Adv}^{\mathrm{prg}}(114S)+3SQ/2^{256}`$.

*Proof.* We pass from the prover to the simulator through four games. A *session* is one run of the prover.

*Game 1.* Each session draws its values of $\mathsf{Fin}$ first, and writes them in step 4. This is the real game unless one of those inputs is old. If the salt is in no older entry, the first chain input is new. Then each passing state is uniform, and the next inputs are new unless an older entry of that type holds this state. An entry holds a salt or a state for only one type, so the loss is $SQ/2^{256}$. If no value has enough zeros, the last one serves as $\Delta$ below, and both worlds write and output $\bot$.

*Game 2.* The path to leaf $\Delta_i$ is now known in advance. For levels $1,\ldots,\nu-1$ in turn, the seeds on the paths are uniform and used only by $\mathsf{G}$. Replace their outputs by uniform strings, at a cost of $\mathrm{Adv}^{\mathrm{prg}}(nS)$ per level.

*Game 3.* Draw $`com_{i\Delta_i}`$ without a query. This changes nothing unless two salts are equal, with probability at most $S^2/2^{257}$, or some query, at any time, is at a hidden leaf's input. In Game 3 a hidden seed is used only for $`r_{i\Delta_i}`$. Consider a distinguisher that tests whether the seed in any leaf query expands to $`r_{i\Delta_i}`$. It accepts whenever such a query is made. On uniform strings it accepts only if one lies in the range of $\mathsf{G}$. So that event has probability at most $\mathrm{Adv}^{\mathrm{prg}}(nS)+nS2^{\sigma-8\ell}$.

*Game 4.* Replace the $`r_{i\Delta_i}`$ by uniform strings, at a cost of one more $\mathrm{Adv}^{\mathrm{prg}}(nS)$.

We claim that Game 4 is the simulation. Fix the oracle as a function, and for each session fix the salt, the drawn values, the siblings and all of $com$. The $u_i$ are uniform and independent, and hence so are the corrections, the check parts and the rows. Call $`(c,\tilde{u},df,m_{*},\text{messages},\mathbf{y})`$ the *view*. The $q_i$ are functions of the $c_i$, and all digests, challenges and nonces are functions of earlier parts of the view.

A session yields a given view exactly if the view is good and accepted, and the prover produces it when run on that view's challenges. The parts $c$, $\tilde{u}$ and $df$ are uniform. The messages of section B after $`m_{*}`$ are uniform by Theorem 6, and the rest by Lemma 9. Then $`m_{*}`$ is forced, since its coefficient $`\varsigma\tau_1\cdots\tau_{\phi}`$ in the last check is nonzero.

The simulator instead draws $`m_{*}`$ freely and $\mathbf{y}$ on a hyperplane. So it gives each such view the same probability, and therefore gives $\bot$ the same probability too. The proof and the writes are functions of the view, and induction over the sessions finishes the argument. ∎

Theorems 8 and 10 together make the proof non-malleable for new statements: even after seeing honest proofs, whoever proves a new statement must know a witness. Unlike plain knowledge, this relies on the generator.

**Restarts.** Any run that is not good starts over as a new session, and $S$ includes these sessions. Restarting is safe: whether a run is good is public, and the simulator reproduces that outcome without $w$. How often restarts occur is measured and not bounded, since the weights $`\vartheta_{\iota}`$ depend on the challenge bits and for that reason fall outside the Schwartz–Zippel argument. Across 100,000 proofs, the prototype [never restarted](../../code/short-proofs/inversion-gates/gates/gates.out). The rows also have to reach into the second half of the places, for if $`n_2<2^{\phi-1}+2`$, one of the first partners is a zero row, and no run is good.

### Seeded randomness

Theorem 10 needs fresh randomness. A prover that is cloned or rolled back might open the same trees under two different challenges, which can reveal the witness. The usual remedy is to derive the randomness from everything that the prover reads. That includes the large table, and the next lemma shows that a fast keyed hash of it is enough.

**Lemma 11 (seeded randomness).** Let a prover be a deterministic function of its randomness and of a string $(in,\mathsf{T})$ that lists all it reads. Here $\mathsf{T}$ is cached data, and $in$ holds a digest of the prover's code, a nonce, the attempt number, the statement, the witness, the parameter set and the shape of $\mathsf{T}$. Let the randomness be $`\mathrm{PRF}_{key}(in,\mathrm{UH}_{key'}(\mathsf{T}))`$, where $\mathrm{UH}$ is $\epsilon$-almost universal and the keys are uniform and used nowhere else.

For $S$ chosen requests, this prover is within $\mathrm{Adv}^{\mathrm{prf}}+\binom{S}{2}\epsilon$ of one that draws true randomness for each new string and otherwise repeats its output. For a matrix $\mathsf{T}$ over $K$, the tag $a^{\top}\mathsf{T}b$ with key $(a,b)$ has $\epsilon=2/2^{128}$.

*Proof.* Replace the PRF by a random function. The two provers agree until two different $\mathsf{T}$ with the same $in$, and so of the same shape, have equal tags. The second prover never reads $key'$, so each pair of requests collides with probability at most $\epsilon$. For the matrix tag, the difference of two tags is a nonzero polynomial of degree 2 in $(a,b)$. ∎

At $S=2^{64}$ the bound needs two independent tags. If a nonce repeats, an observer learns only whether the whole request repeated. That one bit can depend on the witness, when supplied data have two valid encodings, and a fresh nonce removes it.

## D. Local challenges

We turn to the device, which is short of memory as well as time. To check products, a VOLE proof *merges* its trees, so that their small challenges become the bits of one field element. A quadratic check that should fail then passes for at most two values of that element, and an error of $2^{-128}$ takes 129 bits. The catch is that the prover has a vector as long as the witness for each of those bits. It needs them all again to answer the inner challenges, which arrive only after every tree is committed.

So we merge just a few trees at a time. Eight trees of four seeds give 16 bits, and make a complete proof whose last round has error $2/2^{16}$. Nine such proofs are enough, and the question is how to schedule them. Here are two copies, $A$ and $B$, of a protocol with two rounds.

| Schedule | Order of events |
|---|---|
| Global challenges | $A$ and $B$ commit; inner challenge; $A$ and $B$ answer; last challenge |
| Local challenges | $A$ commits; its inner challenge; $A$ answers; $B$ commits; its inner challenge; $B$ answers; last challenge |

In the second schedule, the prover can forget the vectors of $A$ before it starts on $B$, since the final opening needs only seeds. The last challenge has to be shared. If each copy had its own, a cheater could retry the hash for one copy after another, at about $2^{15}$ tries each. When they share it, the cheater must be lucky in all copies at once.

**Theorem 12 (local challenges).** Take finitely many box protocols, the *copies*, for one relation and one statement. Let copy $g$ have round errors $`\varepsilon_{1,g},\ldots,\varepsilon_{r,g}`$. Run rounds $1,\ldots,r-1$ of the copies one at a time, interleaved in any fixed order, and let copy $g$ send its last message $`m_{r,g}`$ at any time after its round $r-1$. All the last challenges are drawn together at the end, and all copies must accept.

This protocol has error $`\varepsilon_{i,g}`$ in round $`i<r`$ of copy $g$, and error $`\prod_g\varepsilon_{r,g}`$ in the last round. If each copy sends all its messages before the next begins, the prover needs the space of one copy, plus what the openings need.

*Proof.* Before the last challenge, call a prefix doomed if the prefix of *every* copy is doomed. After it, call a prefix doomed if that of *some* copy is. This gives (a) and (b) of Definition 1. An inner challenge changes the prefix of only one copy, so (c) follows with that copy's extractor.

In the last round, the extractor runs those of all the copies and tests the results. If none gives a witness, copy $g$ escapes for at most a fraction $`\varepsilon_{r,g}`$ of its challenges. All must escape, and their challenges are independent. As for space, no message of a later copy reads the working memory of an earlier one. ∎

The round errors are proved in Lean, as [`compose`](../../lean/short-proofs/inversion-gates/ZeroBitTest.lean), with every last message put at the end, the point at which a cheater knows the most. The same file shows that the product is attained, and that the inner errors do not multiply.

The copies need not be consistent with one another, since one valid copy yields a witness. But the inner errors do not multiply, so every inner round needs full strength by itself. If each of nine copies had an inner challenge that escaped with probability $2^{-6}$, a cheater would need only about $9\cdot 2^6=576$ runs of a single copy. [Kales and Zaverucha](https://eprint.iacr.org/2020/837) divide a forger's work between rounds in a similar way.

The idea is related to the round elimination of [Aguilar-Melchor et al.](https://eprint.iacr.org/2023/756), generalized by [Hülsing, Joseph, Majenz and Narayanan](https://eprint.iacr.org/2024/904), which folds the inner rounds into the prover's first message. Aguilar-Melchor et al. note that their three-round scheme can be repeated independently, each repetition deriving its inner challenge from its own commitments. They hash the commitments of all repetitions together instead, which makes the inner test harder to cheat. Local challenges are a form of that independent repetition, under one last challenge, and we choose them for the memory that they save.

In our application a copy is a *group* of trees. Every group loses a little to its own product check, and the next count weighs that loss against the saving in memory.

**Corollary 13 (counts).** Let a group merge $b$ bits of the last challenge, with last error $`d'/2^b<1`$. Then $\lceil\lambda_0/(b-\log_2d')\rceil$ groups give a last error of at most $2^{-\lambda_0}$. The last challenge has about $\lambda_0b/(b-\log_2d')$ bits, against $\lambda_0+\log_2d'$ for one global merge. A one-pass prover holds $b$ vectors of the witness's length, instead of $\lambda_0+\log_2d'$.

*Proof.* Apply Theorem 12. ∎

Section E has $\lambda_0=128$, $d'=2$ and $b=16$, with a smaller last group. It uses 69 trees where a global merge would use 65, and needs 16 vectors at a time instead of 129. At 392 bytes each, that is 6.3 kB against 51 kB. This counts only the trees, and each group also pays for its own masks, hash keys and product check.

There are other ways to save memory. [Benadjila and Feneuil](https://eprint.iacr.org/2026/078) fit MQOM in under 10 kB with little recomputation. [Bettaieb et al.](https://eprint.iacr.org/2024/088) trade time for memory in PERK by recomputing, as do [Aranha et al.](https://eprint.iacr.org/2025/1261) in FAEST. In that spirit we could keep the groups, use global challenges and expand the seeds twice. Section G estimates the cost.

## E. The streamed proof of two AES blocks

The device proves that it knows the secret $x$ behind two AES outputs. The first serves as its public key. The second depends on the request, and stands in for a value such as a nullifier, which marks a note as spent.

### The relation

The statement is a *header* of fixed length, which holds a message and a *role tag* that says what the proof is for. It determines five 16-byte values $k_0,k_1,w_0,y_0,y_1$ by a fixed function, which is the same for all firmware builds and parameter sets and is independent of the oracle. A witness is an $x$ with

```math
y_0=\mathrm{AES}_{k_0}(x)+x,\qquad y_1=\mathrm{AES}_{k_1}(x+w_0)+x+w_0.
```

The AES keys are public, so the key schedules need no proof. That leaves ten rounds of 32 S-boxes, counting both blocks.

Let $`\mathbb{F}=\mathbb{F}_2(\mathsf{x})`$ be the AES field. We use three extensions, whose moduli [a script](../../code/short-proofs/inversion-gates/reference.py) shows to be irreducible, and we identify $\mathbb{F}^{32}=K_1$ and $E^8=K_2$.

| Field | Elements | Use |
|---|---|---|
| $E=\mathbb{F}[\mathsf{y}]/(\mathsf{y}^2+\mathsf{y}+\mathsf{x}^5)$ | $2^{16}$ | Merging a group's trees |
| $K_1=\mathbb{F}[\mathsf{z}]/(\mathsf{z}^{32}+\mathsf{z}^{15}+\mathsf{z}^5+\mathsf{x}+1)$ | $2^{256}$ | The first linear hash |
| $K_2=E[\mathsf{z}]/(\mathsf{z}^8+\mathsf{z}^5+\mathsf{z}^3+\mathsf{y})$ | $2^{128}$ | The second linear hash |

An inversion with input $s$ and output $t$ satisfies $st=1$, except at zero. That case needs care, since [Liu et al.](https://eprint.iacr.org/2026/2235) show how an equation that goes slack at zero can allow forgeries. We borrow a trick from masked implementations of AES, such as that of [De Meyer, Reparaz and Bilgin](https://eprint.iacr.org/2018/865): a *zero bit* $\mathsf{b}$ moves the pair $(0,0)$ to $(1,1)$. The bit must then be checked too. As the group works in $E$ anyway, one product there can carry both equations.

**Lemma 14 (zero bit).** For $s,t\in\mathbb{F}$ and a bit $\mathsf{b}$, put $s'=s+\mathsf{b}$ and $t'=t+\mathsf{b}+\mathsf{yb}$. Then $s't'=1+\mathsf{yb}$ exactly if $t=s^{254}$ and $\mathsf{b}$ indicates whether $s=0$.

*Proof.* The coefficient of $\mathsf{y}$ says that $s\mathsf{b}=0$, and the other coefficient that $(s+\mathsf{b})(t+\mathsf{b})=1$. If $\mathsf{b}=1$, this means $s=t=0$. If $\mathsf{b}=0$, it means $st=1$. ∎

The prover commits to a vector $U$ of 3,136 bits, or 392 bytes, which holds:

- a mask $\mu\in K_1$;
- the outputs $t^1,\ldots,t^9\in\mathbb{F}^{32}$ of the inversions in the first nine rounds;
- the secret $x\in\mathbb{F}^{16}$, and a second mask $m\in K_2$;
- the zero bits $`\mathsf{b}^1,\ldots,\mathsf{b}^{10}\in\{0,1\}^{32}`$.

The rest follows from these. The first key addition gives the inputs $s^1$ from $x$, and the affine remainder of round $r$ gives $s^{r+1}$ from $t^r$. Inverting the affine remainder of round 10 gives $t^{10}$ from $x,y_0,y_1$. So all the $s^{\prime r},t^{\prime r},\mathsf{b}^r$ are $`\mathbb{F}_2`$-affine in $U$, and none reads a mask.

Put $\mathrm{er}(U)=s't'+1+\mathsf{yb}\in E^{10\times 32}$, entry by entry. By Lemma 14, $\mathrm{er}(U)=0$ exactly if $x$ is a witness and $t,\mathsf{b}$ are its trace, and then we call $U$ *valid*. No key or header has to be excluded.

### One group

A group makes two checks. The first ties its trees to a single vector, and the second tests that this vector is valid. Each is shortened by a linear hash, and the keys of those hashes are the inner challenges.

A *first key* is $`g_1,\ldots,g_{12}`$, each uniform among the $2^{136}$ elements of $K_1$ of degree below 17. An injective $`\mathbb{F}_2`$-linear layout reads a vector as rows $`U_0=\mu,U_1,\ldots,U_{12}\in K_1`$. The first hash, defined on all of $K_1^{13}$, is $\mathcal{G}(U)=U_0+\sum_rg_rU_r$. It is $\mathbb{F}$-linear.

The second hash takes an array $a\in E^{10\times 32}$ in two stages. Stage 1 applies $`a_1+\sum_{r\ge 2}g'_ra_r`$ to each of the array's two halves over $\mathbb{F}$, where the $`g'_r`$ are nine of the $g_r$. The result is read as four blocks $`\bar{a}_0,\ldots,\bar{a}_3\in K_2`$. A *second key* is $h_1,h_2,h_3\in K_2$, and $`\mathcal{H}(a)=\bar{a}_0+\sum_ih_i\bar{a}_i`$. This hash is $E$-linear.

Let the group have $n'\le 8$ trees, indexed by $`j<n'`$. Each tree gives two vectors $`v_{ji}`$, one for each bit $`i\in\{0,1\}`$ of its challenge. To merge them, fix $`\mathbb{F}_2`$-independent elements $`e_{ji}\in E`$. For an affine map $\varphi=\varphi^{\mathrm{lin}}+\varphi^0$ into an $E$-vector space, write $`[\varphi]_v=\sum e_{ji}\varphi^{\mathrm{lin}}(v_{ji})`$. The group is the following box protocol.

1. The prover takes a valid $U$ with fresh masks. Tree $j$ has four boxes, which hold vectors $`r_{ja}`$ for $`a<4`$. The prover sends $`c_j=U+\sum_ar_{ja}`$, and keeps $`v_{ji}=\sum_a\mathrm{bit}_i(a)\,r_{ja}`$. The challenge is a first key.
2. It sends $R=\mathcal{G}(U)$ and $`P_j=\mathcal{G}(v_{j0}+\mathsf{x}v_{j1})`$. The challenge is a second key.
3. With $`a_0=[s']_v[t']_v`$ and $`a_1=s'[t']_v+t'[s']_v+\mathsf{y}[\mathsf{b}]_v`$, it sends $`A_0=\mathcal{H}(a_0)+[m]_v`$ and $A_1=\mathcal{H}(a_1)+m$. The challenge is an index $`\Delta_j<4`$ for each tree, with bits $`\delta_{ji}`$.

The verifier reads $`r_{ja}`$ for $a\ne\Delta_j$, which is enough to compute

```math
q_{ji}=\delta_{ji}c_j+\sum_a(\mathrm{bit}_i(a)+\delta_{ji})r_{ja}.
```

For an honest prover this is $`v_{ji}+\delta_{ji}U`$. The verifier puts $`D_j=\delta_{j0}+\mathsf{x}\delta_{j1}`$ for each tree, and forms the merged challenge $`D=\sum e_{ji}\delta_{ji}`$ and the merged values $`Q_{\varphi}=[\varphi]_q+D\varphi^0`$. It checks that

```math
P_j=\mathcal{G}(q_{j0}+\mathsf{x}q_{j1})+D_jR,\qquad A_0=\mathcal{H}(Q_{s'}Q_{t'}+D^2+\mathsf{y}DQ_{\mathsf{b}})+Q_m+DA_1.
```

To read the second check, think of $`Q_{\varphi}`$ as the value at $D$ of a line whose slope is the secret $\varphi(U)$. Combining the lines as in Lemma 14 gives a quadratic in $D$, with leading coefficient $\mathrm{er}(U)$. The prover supplies only the two lower coefficients, so it is claiming that the leading one is zero. This is the QuickSilver check of [Yang, Sarkar, Weng and Wang](https://eprint.iacr.org/2021/076).

**Lemma 15 (one group).**

- (a) If $`q_{ji}=v_{ji}+\delta_{ji}U`$ for all $j,i$, the second check reads $`\mathcal{H}(\mathrm{er}(U))D^2+(\mathcal{H}(a_1)+m+A_1)D+\mathcal{H}(a_0)+[m]_v+A_0=0`$. The group is perfectly complete.
- (b) Its round errors are $36/2^{136}$, $2^{-128}$ and $2/4^{n'}$.
- (c) Fix all of a valid $U$ but its masks. Fix also all $`q_{ji}`$ and $\Delta_j$, the first key, and any function from $R$ to second keys. Then $(\mu,m)\mapsto(R,A_1)$ is a bijection.

*Proof.* (a) We have $`Q_{\varphi}=[\varphi]_v+D\varphi(U)`$. Expand, and use that $\mathcal{H}$ is $E$-linear.

(b) Call a tree *full* if none of its boxes is $\bot$. For a full tree put $`U_j=c_j+\sum_ar_{ja}`$, so that $`q_{ji}=v_{ji}+\delta_{ji}U_j`$. The extractor tests these $U_j$. Suppose that none is valid.

*First key.* The prefix stays doomed if $\mathcal{G}$ separates different $U_j$, and stage 1 sends no $\mathrm{er}(U_j)$ to zero. So at most 36 nonzero inputs must survive: 28 differences, and one fixed nonzero half from each of 8 error arrays. An input always survives if only its unkeyed row is nonzero. Otherwise some $g_r$ multiplies a nonzero row. With the rest of the key fixed, at most one value of $g_r$ gives zero, since $K_1$ is a field.

*Second key.* Now at most one value $U$ among the $U_j$ has $\mathcal{G}(U)=R$. A doomed prefix stays doomed if there is none, or if $\mathcal{H}(\mathrm{er}(U))\ne 0$. The same argument in $K_2$ gives the error $2^{-128}$.

*Last challenge.* After it, doomed means rejected. A tree that is not full passes for at most one $\Delta_j$. So does a full tree with $\mathcal{G}(U_j)\ne R$, since its check is $D_j(\mathcal{G}(U_j)+R)=\text{const}$. If all trees are of these two kinds, at most one challenge passes.

Otherwise $U$ exists, and the remaining trees hold it. For a tree of those two kinds, with passing value $`\Delta_j^{*}`$, redefine $`v_{ji}`$ as $`q_{ji}+\delta_{ji}^{*}U`$ at that value. Then (a) applies to all passing challenges, with one fixed polynomial of degree exactly 2 over the field $K_2\supset E$. It has at most two roots, and $\Delta\mapsto D$ is injective.

(c) $R$ fixes the second key, and $a_1$ is fixed because $`[\varphi]_v=Q_{\varphi}+D\varphi(U)`$. So $A_1$ gives $m$, and then $R$ gives $\mu$. Both sides have 384 bits. ∎

Parts (a) and (b) are [proved in Lean](../../lean/short-proofs/inversion-gates/OneGroup.lean), for any injective layouts and any affine maps in place of those of AES. Of part (c), Lean has the shape of the bijection.

### The device

The device runs eight groups of 8 trees and one of 5, and feeds its messages into a hash chain as it goes. It uses four oracle types.

| Type | Use |
|---|---|
| $\mathsf{Abs}(\text{label};\text{state},\text{block})$ | *Absorbs* a block of at most 576 bits; the digest is the next state |
| $\mathsf{X}(\text{key})$ | Expands a seed or a state to a long value |
| $\mathsf{Fin}(\text{state})$ | Gives the last challenge |
| $\mathsf{Coin}(\text{key};\text{string})$ | Derives the prover's randomness |

The states and keys of $\mathsf{Abs}$, $\mathsf{X}$ and $\mathsf{Fin}$ are slots for $\mathsf{Abs}$. No slot names $\mathsf{Coin}$, and Clash ignores that type. The chain starts from the constant slot $iv$, a digest of the verifier's specification. Labels follow a fixed schedule, and name each block's role and its index inside a tree or group.

The device holds $x$ and an independent, uniform 256-bit key $rt$. Both belong to one account and are the same for all builds. Deriving them from a seed adds one PRF term to the bounds. It answers a request as follows, with no search and no retry.

1. *Header.* It copies the request once into private memory. It fixes $k_0$ and the role tag itself, and computes and emits $y_0,y_1$, so it never proves a false header. Absorbing the header from $iv$ gives the state $st_0$.
2. *Randomness.* It sets $kc=\mathsf{Coin}(rt;st_0,rnd,build)$. Here $build$ is a digest of its code and tables, which we assume to differ between builds. The string $rnd$ is arbitrary: it can carry fresh randomness, though Theorem 17 does not need it to. Disjoint parts of $\mathsf{X}(kc)$ give all the masks and all the 256-bit seeds $`sd_{ja}`$.
3. *Each tree.* The value $`\mathsf{X}(sd_{ja})`$ begins with a digest $`com_{ja}`$ and the vector $`r_{ja}`$. The device absorbs the four digests in two blocks, whose halves are slots for $\mathsf{X}$. It absorbs $c_j$ in six blocks, the last of 576 bits, and emits $c_j$.
4. *End of each group.* It reads the first key from $\mathsf{X}(\text{state})$, and absorbs $R,P_0,P_1,\ldots$, two to a block. It reads the second key from $\mathsf{X}(\text{state})$, and absorbs $(A_0,A_1)$. Then it emits $R$ and $A_1$, and forgets the group.
5. *Opening.* It emits $\Delta=\mathsf{Fin}(\text{state})$, which has 160 bits, of which 138 are used. For each tree it emits the three opened seeds and $`com_{j\Delta_j}`$. Recomputing these from $kc$ takes three hash calls, against 28 for the tree's vectors.

The verifier sets the specification and the role tag itself, and compares $(k_0,y_0)$ with the public key that it expects. The proof leaves out $P_j$ and $A_0$, since the checks determine them. The verifier solves for them, runs the chain, and accepts if $\Delta$ reappears.

### Knowledge and zero knowledge

The device's answer is a function of the *tuple* (device, build, header, $rnd$). For a new tuple, the simulator draws $\Delta$, the opened seeds, and all $`com_{j\Delta_j}`$, $c_j$, $R$ and $A_1$ uniformly. It runs the verifier's chain and writes $\Delta$ at the end. For an old tuple it repeats its answer.

**Theorem 16 (knowledge).** For $Q\ge 2$, the knowledge error, also beside the simulator, is at most $Q/2^{128}+3Q^2/2^{257}$.

*Proof.* By Theorem 12 and Lemma 15(b), the nine groups have inner errors $36/2^{136}$ and $2^{-128}$, and last error $2^{-(8\cdot 15+9)}=2^{-129}$. We bound Clash and apply Lemma 1.

For a new $\mathsf{Abs}$ entry, an older $\mathsf{Abs}$ entry forbids two values, its digest and its state. Any other older entry forbids at most its key or state, and $iv$ and the new entry's own state add two more. For a new $\mathsf{X}$ entry, an older $\mathsf{X}$ entry forbids one value and an $\mathsf{Abs}$ entry two. So query number $s$ costs at most $2s/2^{256}$, for a total of $Q(Q+1)/2^{256}\le 3Q^2/2^{257}$.

To read an entry, follow its state slots back. If they reach $iv$ with the labels of the schedule, they give the header and all clear messages, and box $`r_{ja}`$ is read from the entry to which $`com_{ja}`$ resolves. Among such entries, the challenge entries are those of type $\mathsf{Fin}$, and those of type $\mathsf{Abs}$ at a place where a key follows. The challenge of the latter is read from $\mathsf{X}(\text{digest})$.

The adversary need not have asked for that challenge. So for condition (ii), let the analysis look at $\mathsf{X}(\text{digest})$ as soon as an $\mathsf{Abs}$ entry is made, without logging it. Without Clash, the digest differs from all older $\mathsf{Abs}$ digests and all keys of $\mathsf{X}$ in the log, so this value has not been seen and is uniform. Clash is an event of the log alone, and its bound is unchanged. Conditions (iii) and (iv) follow as in Theorem 8. ∎

**Theorem 17 (zero knowledge under replays, clones and builds).** Let there be at most $S$ devices and $S$ distinct tuples, all chosen by the adversary, and no faults. Let the simulator get each header with its $y_0,y_1$. The zero-knowledge error is at most $71SQ/2^{256}+Q^2/2^{257}$, where $Q$ includes the devices' queries.

*Proof.* Since an answer is a function of its tuple, replays, restores and clones only repeat bytes. The device reads nothing between emissions, so we may let it make all its queries at once. A run that is cut off shows a prefix of the answer.

Consider a game $I$ in which each new tuple privately draws $kc$, the value $\mathsf{X}(kc)$, the challenge $\Delta$ and the 69 values $`\mathsf{X}(sd_{j\Delta_j})`$, and writes $\Delta$ at its last state. This is the real game until one of four things happens.

- (i) Two headers give the same $st_0$.
- (ii) A $\mathsf{Coin}$ query other than a device's own has that device's key $rt$.
- (iii) Another $\mathsf{X}$ query, logged or private, has some $kc$ or hidden seed as its key.
- (iv) The input at which $\Delta$ is written is old.

Event (i) needs two $\mathsf{Abs}$ entries with one digest, which costs $\binom{Q}{2}/2^{256}$. Without it, distinct tuples of a device have distinct $\mathsf{Coin}$ inputs. Game $I$ never reads $rt$, $kc$ or the hidden seeds, so a query costs $S/2^{256}$ in (ii) and $70S/2^{256}$ in (iii).

For (iv), the last block of the last $c_j$ is uniform on 576 bits given the past, so that input is new except with probability $Q/2^{576}$. The five later queries of the chain differ in label or type. An older entry is therefore a target for only one of them, at a cost of $2^{-256}$ per tuple. Each query has one type, so (ii) to (iv) together cost less than $71SQ/2^{256}$.

Now in game $I$ fix the oracle, $\Delta$, the opened seeds and the hidden seeds' digests. The hidden vectors $`r_{j\Delta_j}`$ make all the $c_j$ uniform and independent of the masks. The $`q_{ji}`$ and the first key are functions of the earlier view. By completeness, $P_j$ and $A_0$ are what the verifier computes, so the second key is a function of $R$. Then $(R,A_1)$ is uniform by Lemma 15(c), and game $I$ has the same distribution as the simulation. ∎

With $2^{64}$ requests to each of $2^{30}$ devices, the first term is $Q/2^{155.8}$. The second term is the larger at this $S$. The devices' own oracle queries, about 900 a run, [bring it to about $2^{-49}$](../../code/short-proofs/inversion-gates/reference.out), and it reaches $1/2$ at $Q=2^{128}$.

We expand seeds without a salt, so one guess can be tested against all the hidden seeds at once, an effect that [Delgado](https://eprint.iacr.org/2026/1808) analyzes in version 2 of SDitH. That is why our seeds need 256 bits.

### As a signature

**Corollary 18 (signature of knowledge).** Keep the hypotheses of Theorem 17, and let $Q$ bound the queries of all parties, with the devices or with the simulator. Let a forger win if it outputs an accepted proof on a header that carries an honest $(k_0,y_0)$ and on which no device began a run. It wins with probability at most the sum of the errors of Theorems 16 and 17 and the success probability of an *inverter*. The inverter may send requests to the devices, adaptively, and gets each header with its $k_0,y_0,y_1$. It must output an $x'$ with $`\mathrm{AES}_{k_0}(x')+x'=y_0`$ for the key of some device. It runs the forger once, and its other work is to sample $Q$ values of the oracle, run the simulator and read the log.

*Proof.* Pass to the simulator, which the inverter can run on the headers that it gets. The simulator is called only on headers of runs that began, so the forger's header is new, and we extract. ∎

That an inverter with these resources rarely succeeds is an assumption about AES. [Guo et al.](https://eprint.iacr.org/2019/1168) analyze a related function in the ideal-cipher model. In the intended use, the device fixes $k_0$, and $(k_1,w_0)$ is a hash of $k_0$ and the request. A host that could choose $k_0$ could give all devices the same one, and we would expect to lose the logarithm of their number in bits of security. For the same reason $k_1$ should not repeat under a different $w_0$ or on another device. If $\ell$ requests share $k_1$ but not $w_0$, one AES call tests $\ell$ guesses for $x$, and Theorem 2 of Guo et al. has the number of uses of one cipher key as a factor. The hash makes repeats rare: a host that searches for them needs about $2^{64}$ hashes for $\ell=2$.

More is needed before $y_1$ could be a nullifier. In our relation it is not unique to the public key and the request: $y_0$ has 128 bits, so with a birthday search of about $2^{64}$ steps, a malicious owner can generate a public key that has two secrets, and so two values of $y_1$. Also, the host learns $y_1$ for every request, and every answer signs the host's message. A real signer would need a separate role that returns $y_1$ without a proof, and the user's approval before it signs.

## F. Randomness, state and faults

The two proofs are vulnerable in the same place. Opening one tree under two different challenges exposes all of its seeds, together with the mask it supplies. The specifications guard against this by sampling new randomness, or by deriving it from everything that the prover reads, its code and tables included. To show why these rules are there, we turn each one off on its own in our prototypes. FAEST shares this weakness, and [note 000006](../../../000006-faest/README.md#recommendations-for-signers) lists the corresponding rules for its signers.

### The gate prover

The gate prover keeps no state. With true randomness, or with Lemma 11, clones and rollbacks are harmless as long as the witness is valid. Nothing is proved for invalid witnesses, so the prover must check its table against the digest in the statement. That check also ties the randomness to the table. The alternative is an authenticated cache, which is state. A refusal to prove shows one bit to whoever supplied the data.

The prototype checks the table, and refuses a statement that names other parameters than its own. It computes its salt and seeds from a 256-bit key, the witness, the statement with its parameters and the table's digest, the attempt number and a digest of its source files. We [ran the prototype twice on the same key and the same valid witness](../../code/short-proofs/inversion-gates/gates/gates.out), and between the two runs we either lowered $z$ from 12 to 10 or flipped one bit of an unused table entry. The resulting proofs have nothing in common. A seed that ignores the changed input is another matter: the trees repeat under a new $\Delta$. Around 100 of the 114 trees are then open, 72 suffice to decode the rows, and all 100 runs of each kind exposed the full witness. A prover that lowered $z$ under an unchanged statement exposed it in 85 of 100 runs.

The running time varies with the amounts and positions. None of our theorems for the gate prover handle injected faults.

### The streamed prover

Two of the rules of section E keep the same trees from being opened under a new $\Delta$, and [both have been tested](../../code/short-proofs/inversion-gates/streaming/faults.out) on the emulated firmware. The first requires $build$ to differ between builds. Two builds that differed in one label of the chain yet carried the same digest yielded $x$ in every one of 200 runs, and in none when each build carried a separate digest. The second requires the device to copy the request and to derive its randomness from $st_0$. A variant that reads the request twice, once for the randomness and once more for the header, yielded $x$ in all 200 runs where the host altered the message between the two reads, even in the two-pass mode that comes next.

### Faults

Injected faults can leak the key of the streamed prover, even though it obeys every rule of section E. When $rnd$ repeats, the device behaves deterministically, so an attacker can replay a request and perturb the second run. If the fault alters $\Delta$ but not the seeds, $x$ can be computed from the two openings. A single bit flip in RAM [achieved this in 158 of 400 replays](../../code/short-proofs/inversion-gates/streaming/faults.out), and in most of the remaining replays the proof came out unchanged. Such attacks on Fiat–Shamir signatures are studied by [Aranha, Orlandi, Takahashi and Zaverucha](https://eprint.iacr.org/2019/956). A faulty proof may not even look wrong: [311 of 4,000 simulated bit flips](../../code/short-proofs/inversion-gates/streaming/stream.out) produced a different proof that still verified.

The first defense that comes to mind is to compute everything twice, and to output each chunk only when both passes agree. This *two-pass mode* runs in 8.81 million cycles, and [it can be broken in three ways](../../code/short-proofs/inversion-gates/streaming/faults.out).

- Whether the device aborts shows whether a fault had any effect, and that depends on the secret. Skipping one instruction per run gave one bit of $x$ each time, and 128 runs gave $x$ in all 20 trials. Such *ineffective fault* attacks are due to [Clavier](https://doi.org/10.1007/978-3-540-74735-2_13) (CHES 2007), and Dobraunig et al. develop a statistical form of them against [redundant computation](https://eprint.iacr.org/2018/071) and [masked AES](https://eprint.iacr.org/2018/357).
- A persistent fault affects both passes identically. A single bit flipped in the code recovered $x$ in 149 of 600 replays.
- The passes compare their headers through a short public tag, and a match for that tag can be searched for offline. After the tag was shortened from 48 to 14 bits, about 1,000 faults gave $x$ in all 4 trials.

An effective countermeasure remains open, as does resistance to power analysis.

## G. Parameters and measurements

### The gate benchmark

The workload has the shape of a payment with two spends and two outputs. Its hash is the permutation of Grøstl-256, with feed-forward and truncation. A call has ten layers of 64 S-boxes, of which the last layer needs only half, so the 31 calls have $31\cdot 608=18{,}848$ gates.

Nine calls compute keys, note commitments and nullifiers, and the other 22 climb two Merkle paths. Above the leaves, digests are cut to 168 bits so that three fit in one block, and each is offset by a public random value. Those values and the roots fill a table of 328 kB, or 374 kB as laid out in memory, which is read with the one-hot vectors of Lemma 3. Adders for the amounts and selectors for the paths complete the glue.

This measures the prover, and is not a design for a ledger. Its hash is nonstandard, and its resistance to collisions, and its safety when keyed or truncated, are open. The tree of notes would need a randomness beacon, and a ledger would need rules for issuance and spend authority. With the full Grøstl-256 hash, the statement would take at least 49 calls, more than our 32 copies.

### Gate parameters and errors

The gates work in the field of 256 elements, and the commitment has the parameters of section C. Section B runs with these.

| Width $t$ | Copies $k$ | Layers $J$ | Positions $P$ | Pairs $n_1$ | Terms $M$ | Degree $d_0$ | $s_0$ |
|--:|--:|--:|--:|--:|--:|--:|--:|
| 2 | 32 | 10 | 64 | 1,024 | 32 | 5 | 66 |

The five errors of Theorem 8 [then come to](../../code/short-proofs/inversion-gates/reference.py) the following.

| Challenge | $\varrho$ | Top | $\zeta$, with four grinding bits | Each halving | $\Delta$ |
|---|--:|--:|--:|--:|--:|
| $-\log_2$ of the error | 128.25 | 125.68 | 126.02 | 127 | 129 |

Bringing them all up to 128 would be cheap. Going by Lemma 1, three grinding bits at the top, six at $\zeta$ and one at each of the 17 halvings would do it, adding 72 queries on average.

The seeds, in contrast, set the limit on hiding. Suppose the generator's advantage on one seed is $Q/2^{128}$; then Theorem 10's bound reaches 1 at $Q=2^{119.17}/S$. Each run adds its 912 leaf digests to $Q$, so this happens by $S=2^{54.7}$, with no work by an attacker. With 32-byte seeds the proof would grow to 54,506 bytes and the proving time to 255 µs. Part of the generator's advantage does not shrink with longer seeds. Our generator is AES in counter mode, keyed by the seed, so the 25 blocks of a leaf never repeat, whereas uniform blocks can. That is an advantage of about $\binom{25}{2}/2^{128}$ on one seed of any length, and it adds $S/2^{110.9}$ to Theorem 10's bound.

### Gate costs

| Part of the proof | Count | Bytes |
|---|---|--:|
| Differences | $1{,}309\cdot 16$ | 20,944 |
| The 195 cells of section B, and a nonce | $196\cdot 16$ | 3,136 |
| Corrections, with 12 replaced by digests | $30\cdot 397+12\cdot 32$ | 12,294 |
| $\tilde{u}$ and $\mathbf{y}$ | $72\cdot 45$ | 3,240 |
| Openings of the trees | $114\cdot 80$ | 9,120 |
| Cross terms of the fold | $10\cdot 16$ | 160 |
| Salt, three digests, last nonce and skipped set | | 140 |
| Total | | 49,034 |

Skipping 12 of the 42 corrections saves 4,380 bytes, for $2^{7.87}$ queries on average.

[The times](../../code/short-proofs/inversion-gates/gates/times.out) use the parameters of section C and one core of a Xeon 8375C. The figures for the first proof are medians over 21 processes. The rest are medians from the middle one of three runs, each with 5,001 proofs and 101 verifications.

| Task | Time |
|---|--:|
| Checking the table against its digest | 48 µs |
| Computing the witness | 3 µs |
| The commitment, with its opening | 100 µs |
| Steps 1 to 5 of section B, without glue | 60 µs |
| The glue, with the pass over the table | 22 µs |
| Proving when warm, in all | 236 µs |
| The keyed hash of the table in Lemma 11, one tag | 16 µs |
| Proving for the first time | 0.7 ms |
| Setting up tables before the first proof | 2.7 ms |
| Verifying, outside the circuit | 5.1 ms |

Reducing the gates to one claim thus works out to 3.2 ns per S-box, under the cost of committing to them. A prover holding a key and the tag of an already checked table could recompute that tag instead of the digest, saving about 30 µs. This is the authenticated cache of section F. The tag is linear in the table, so the prover must keep it, with its key and the digest that it stands for, where the host can neither read nor change them.

The prototype relies on AVX-512 and the binary-field instructions. It takes the input blocks of the 22 path calls as the wallet has stored them, so the times leave out rebuilding the Merkle paths. They also leave out true randomness: the prototype expands a key (section H), where Theorem 10 takes 3,680 fresh bytes for each run. At the [9.0 MB/s of RDSEED](../../code/zero-knowledge/hiding-binary-iop/wallet.out) on a Xeon 8488C, drawing them would take 0.4 ms. They can be drawn ahead if they stay secret and serve one run only. Stored bytes are state, which a clone or a rollback would reuse (section F).

The host learns nothing beyond the statement. Its circuit has to compute roughly 20,900 AES blocks, 1,250 key schedules and 2,200 hash calls, on top of the field arithmetic and the table's digest. [A script](../../code/short-proofs/inversion-gates/circuit.py) tallies the AND gates. It counts 32 per S-box, as in [Boyar and Peralta](https://eprint.iacr.org/2009/191), and tries two prices for a field product. The whole is equivalent to 24,000–29,000 hash calls, with 10,000 of them going to AES and 7,500–10,000 to the table. This tally gives XORs no weight.

Other routes than inversion reach times of this order. Our [proof of hidden hash calls](hidden-hash-call-proof.md) steps through Keccak a layer at a time and, on 324 calls, also gets to a few microseconds per call. For the gate prover the figure is 7.6 µs per permutation, on 31. Our [short standalone proof](standalone-leaf-proof.md) is at the opposite end of the trade-off between bytes and time. For a payment with 55 Keccak calls it comes to about 15 kB and under 20 ms.

### Streamed costs

The proof consists of $y_0,y_1$, a $c_j$ for each tree, $R$ and $A_1$ for each group, $\Delta$, and an opening for each tree. In bytes, that is

```math
32+69\cdot 392+9\cdot 48+20+69\cdot 128=36{,}364.
```

The zero bits account for $69\cdot 40=2{,}760$ of these. The pair of equations in Lemma 2 would save them, and it too fits in one product in $E$, as $s(\sqrt{t}+\mathsf{y}t^2)=\sqrt{s}+\mathsf{y}t$. In exchange, the device would take squares and square roots of every tree's vectors before merging them.

The device makes 2,942 hash calls: 41 per tree and 113 on top of that. [Our emulator's timing model](../../code/short-proofs/inversion-gates/streaming/emulate.py) puts its run at [4.44 million cycles](../../code/short-proofs/inversion-gates/streaming/emulate.out). The model has zero wait states and counts no time for transmission. Expansion uses 1.49 million of these cycles, the hash chain 0.60 million and the linear hashes roughly 1.3 million.

The firmware fills 26 kB of flash. It uses 8,044 bytes of RAM. Static data fill 7,440 of these, the copy of the request among them, and the stack fills the other 604. The seed is read from outside RAM. Transport buffers and an exception frame come in addition.

With global challenges, a second expansion of the seeds would cost $69\cdot 30$ hash calls of 637 cycles each, or about 1.5 million cycles once the vectors are summed. So we estimate that local challenges save about a quarter. Global challenges would allow shorter hash keys, which lowers that saving.

The verifier's work is 2,102 hash calls, 29 per tree and 101 on top of that, and 990 products in $K_1$. Our [line signature](../signing/aes-line-signatures.md) makes 174 calls, and the verifier's count is 12 times that. Once the arithmetic is added, [the count of AND gates](../../code/short-proofs/inversion-gates/circuit.out) equals that of 2,300–2,700 hash calls for each input spent. Keeping the use of such a device hidden would force this cost onto every wallet's circuit. As bare signatures, MQOM and ML-DSA are much shorter, but neither proves a second value such as $y_1$, and each would need a circuit designed for it.

## H. Lean and code

[The Lean files](../../lean/short-proofs/inversion-gates/) prove Lemmas 2 to 4, 5(a) to 5(c) and 14. They state section B as one interactive protocol, for gates of width 2, any glue and $d_0=5$, and prove that it is complete and sound against every prover, for any layout that meets `Layout.Good` (distinct nodes and distinct non-constant weights among its conditions), and that its pads map bijectively to its messages whenever $\eta\ne 0$. At the shape of our benchmark, with any rule of $M=32$ terms in step 4, an invalid witness passes with probability at most $96/2^{128}$, the sum of the round errors. Lean constructs the rule with $M=128$, and a layout at that shape for any glue with at most 384 products and degree at most 4 in $\alpha$. That 20 terms suffice for the gates, in the order of pairs that Lemma 5(d) prescribes, is argued on paper, and the prototype fits the glue in 12 more.

Theorem 12 is proved except for its claim about space, together with a bound against provers that return to earlier states and never hand the extractor a witness. In Lean, extractors are arbitrary functions, so this theorem says what the composition inherits: its extractor returns the output of one copy's extractor. Its instance is the group of section E, whose extractor tests the vectors that the trees hold. With Lemma 15(a) and (b), nine groups at our sizes have the bound $q_i/2^{128}+q_l/2^{129}$ after $q_i$ inner and $q_l$ last challenges. Theorem 16 takes the round errors from here to the non-interactive proof on paper, through Lemma 1. The AES circuit is not written out in Lean: the maps $s'$, $t'$ and $\mathsf{b}$ are parameters.

For Theorem 8 and Lemmas 9, 11 and 15(c) the files prove single steps, each with its context as a hypothesis. The commitment of section C, and the arguments about the oracle and the simulators, are on paper.

[The code](../../code/short-proofs/inversion-gates/) contains both provers and verifiers together with their tests, plus a script that runs section B over toy fields. The streamed prototype's oracles are raw BLAKE3 compressions. The gate prototype uses these for the digests in its commitment and for $\Delta$, and raw SHA-256 compressions for the chain that draws the other challenges.

Most challenges in the gate prototype are derived from the chain's state itself, not from a separate part of the value. A good run is detected by leading minors. The entries of $\Delta$ above position $\kappa$ are read from one digest, and the others from an expansion keyed by that digest. A valid witness is detected by checking the last claim before anything is opened. A keyed hash supplies its salt and seeds, and this contributes a PRF term to Theorem 10. It takes no nonce, so under one key a repeated request repeats its proof, with the leak described after Lemma 11. Its prover and verifier use common code for the relation and exchange the proof in memory.

In the streamed prototype, $x$, $k_0$ and $rt$ are all expanded from a single seed. The oracle's types are distinguished by the compression flags, and $(k_1,w_0)$ is derived under a label used nowhere else in the protocol. Its $build$ is set to a digest of the firmware's source. To accommodate its 576-bit blocks, the chain carries 64 bits of data in the counter. Giving up those bits would require 69 extra calls of the chain, which take [990 cycles each](../../code/short-proofs/inversion-gates/streaming/emulate.out), or 68,000 in all.
