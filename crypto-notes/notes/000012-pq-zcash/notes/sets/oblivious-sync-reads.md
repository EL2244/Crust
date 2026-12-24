# Oblivious sync with logarithmic reads, in theory

To spend a *note*, a hidden coin, a wallet must show that it has not been spent before. In Tachyon the value that marks a note as spent, its *nullifier*, changes with every *epoch*, a fixed run of blocks, as [Bowe and Miers](https://eprint.iacr.org/2025/2031) propose. If a transaction is broadcast and then dropped, a late enough retry shows fresh nullifiers that cannot be linked to the exposed ones, and we say that the note *heals*. The price is that any epoch of the note's life could hold a spend, each under a different nullifier, so someone must check them all. Tachyon hands that work to a third party, the *sync service* ([Chapter 5](../../05-sets.md)).

Must every note be checked against every epoch? In principle, no. We build a ledger in which a note heals in two epochs, a wallet makes a number of lookups logarithmic in the chain's age, however long it has slept, and no third party holds a secret. The count needs someone to build public tables on time. The ledger rests on LWE and on *decomposed LWE*, a variant due to [Abram, Malavolta and Roy](https://eprint.iacr.org/2025/339).

This is a feasibility result. Over 4,096 epochs the lookups number a few dozen at most, but by our sizing one spend takes more than $2^{381}$ bits (Section 8). Its interest is that it passes through a gap that [our lower bounds on healing](healing-exposed-nullifiers.md) leave open (Section 7).

## The idea

Arrange the epochs as the leaves of a binary tree, and give a note a secret *label* for each node. Once the epochs under a node have passed, a *builder*, who can be anyone, makes a public *table* of the labels of the notes spent in them. With eight epochs, a wallet that spends in epoch 7 needs three lookups, or *probes*: in the tables for epochs 0–3, 4–5 and 6. What it reads in this way, to show that its note is unspent, we call its *exclusion reads*.

The difficulty lies in filling the tables. A spend in epoch 5 must put the note's labels into the tables for 5, 4–5, 4–7 and 0–7. If it simply showed them and was dropped, a retry in epoch 7 would show the last two again. So a spend shows a pseudorandom *tag* and a *release key*, both new in each epoch, and a label is made to depend on a public *digest* of all the tags included under its node. If the spend's tag is among them, anyone can compute the label from the release key. If the spend is dropped, the key looks random.

Lattices can do this. Write $[M]$ for an LWE sample $s^TM+\text{noise}$ under the note's secret $s$. Samples can be added, and multiplied by short matrices. Let $G$ be the gadget matrix of powers of two, and $G^{-1}(X)$ the matrix of binary digits of $X$, which is short and satisfies $`G\,G^{-1}(X)=X`$. The tags of one epoch can be hashed to a matrix $P$ in such a way that the release key yields

```math
[P]\quad\text{if its tag is included},\qquad[P-G]\quad\text{if it is not}.
```

The label is essentially $s^TPG^{-1}(V)$, rounded, for a random matrix $V$. Whoever has $[P]$ multiplies it by $G^{-1}(V)$ and rounds. Whoever has only $[P-G]$ falls short by $[V]$, a fresh LWE sample, and to them the label looks random.

Now join an earlier range with digest $P_l$ to a later one with digest $P_r$, and try $P=P_lG^{-1}(P_r)$ as the digest of both. A spend included on the left yields $[P_l]$, and so $[P]$. A spend included on the right yields $[P_r]$, and needs one more ingredient:

```math
[P_l-G]\,G^{-1}(P_r)+[P_r]=[P].
```

The rule $P_lG^{-1}(P_r)$ is that of the tree PRF of [Banerjee and Peikert](https://eprint.iacr.org/2014/074), and the identity is a case of the product rule in the constrained PRF of [Brakerski and Vaikuntanathan](https://eprint.iacr.org/2015/032), which is secure for one constrained key. Here one secret $s$ must serve many release keys.

The wallet could supply $[P_l-G]$, since the left range is over by the time it spends. But then every attempt in the right range would show nearly the same sample, and the link would be back. So the wallet masks this sample afresh in each epoch, and *seals* the mask so that it comes off only in the combination that is needed. The seal must work for a $P_r$ that does not exist yet. That is the hard part, and it takes a second, far larger modulus. Sections 2 and 3 build the seal, Section 4 the tree and Section 5 the ledger.

## What we prove

Take $T=2^{J+1}$ epochs of $n$ spends each, $N=nT$ in all, and let $\tilde{O}$ hide a polynomial in $\log N$ and the security parameters. A *version* is one attempt to spend a note, and is valid for one epoch. These are the main guarantees of Theorem 3.

- **Cost.** A version is one message of $\tilde{O}(1)$ bits, sent after at most $2J$ probes, or $4J-2$ if tables lag as much as Lemma 5 allows. With tables on that schedule, all third-party work, proofs included, averages $\tilde{O}(n)$ per epoch, plus $\tilde{O}(1)$ for each session or dropped version, except with the error of Lemma 4. It does not depend on the number of unspent notes.
- **Safety.** A note is spent at most once, even if the service and the builders are malicious. This needs only collision resistance and extraction from the proofs.
- **Healing.** After any number of drops, a version that lies at least two epochs from every other version of its note cannot be linked to them. The service may even present false chains. But no later session may meet the version's tag, either by probing a chain that includes it or by sending it in place of a label when a table is missing. Section 5.2 gives the exact game.

Section 6 gives a second scheme, which can do without decomposed LWE if LWE and the other tools are subexponentially secure. For $\mathsf{b}\ge\log N$ bits of security it is safe and heals, with $\mathrm{poly}(\mathsf{b})$ reads and versions of $\mathsf{b}^{O(\log\mathsf{b})}$ bits, but its third-party work per epoch is $nN$ times a factor of that size (Theorem 5).

The proofs cover classical attackers in the random-oracle model. They take both lattice assumptions at a subexponential ratio of modulus to noise, and the proof systems in the forms stated in Section 5.1.

Healing holds on the chain, and not at the service. The service can link the sessions of one note by their probes, and a restored wallet that asks about a spent note reveals which spend that was, unless the probes use private information retrieval (Proposition 3). A malicious service can likewise link a dropped version to a later session, by presenting a chain that includes it or by withholding tables. Withheld tables can also make the reads linear again.

Healing further needs a clock that never runs ahead and, in the first scheme, the true hash of the public parameters. We do not count the cost of finding a note or of fetching its position and Merkle path.

Nothing is pruned, either: the tables keep an entry for every spend. So the scheme leaves open [Conjecture 6](../../13-open-problems.md), which says roughly that unlimited healing for sleeping wallets needs either stored history or third-party work linear in the number of unspent notes.

Three hash-based approaches cost far less, and each gives up either quick healing or few reads. The static nullifiers of Zerocash ([Ben-Sasson et al.](https://eprint.iacr.org/2014/349)) need one probe and, as is well known, never heal. [Routed nullifiers](routed-nullifiers.md) need at most seven lookups at ages up to 252 epochs, and heal in 129. A spend that shows the nullifiers of two consecutive epochs can show a fresh pair two epochs later, at proving work linear in the note's age (Section 9 of [the page on healing](healing-exposed-nullifiers.md)). Others change the ledger itself: [Szepieniec and Værge](https://eprint.iacr.org/2023/1208) propose mutator sets, and [O'Grady, Meier and Policharla](https://eprint.iacr.org/2026/1987) a design with accounts in which validators store no nullifiers.

## 1. Notation, assumptions and tools

Logarithms are to base 2. The statistical parameter is $\lambda\ge 2$, and $\ell$ is the length of hashes, keys and tags. The notation $\tilde{O}$ hides a fixed polynomial in $\lambda$, $\ell$ and the logarithm of the ledger's size.

We use a collision-resistant hash $\mathsf{H}$, and a keyed hash $`F_{\kappa}(x)`$ on strings of any length, with a counter for longer outputs. We assume that $F$ is a PRF, with advantage $`\varepsilon_{prf}`$, and that it is collision resistant jointly in $(\kappa,x)$. The probability of finding a collision in either is at most $`\varepsilon_{cr}`$. Both are concrete circuits. Random oracles are separate objects, and are never evaluated inside a circuit.

**Samples and gadgets.** For an integer matrix $Z$, let $|Z|$ be the largest $\ell_1$ norm of a column, so that $|ZZ'|\le|Z||Z'|$. A sample $`[M]_s`$ *with noise $b$* is a row $s^TM+e$, where $e$ is integral and $`\Vert e\Vert_{\infty}\le b`$. We drop $s$ when it is clear. Noise adds under sums, and $[M]Z=[MZ]$ with noise $b|Z|$.

The labels live at a modulus $q$, in dimension $k$. There $g=(1,2,\ldots,2^{\lceil\log q\rceil-1})$, and the gadget matrix $`G=\mathrm{Id}_k\otimes g`$ has $\gamma=k\lceil\log q\rceil$ columns. The maps $G^{-1}$ and $g^{-1}$ take canonical binary digits, so $|G^{-1}(X)|\le\gamma$. The seal lives at a larger modulus $Q$, in dimension $K$, and bars mark its objects. Its gadget matrix $\bar{G}$ has $\bar{n}=KL$ columns, where $L=\lceil\log Q\rceil$.

**LWE.** Let $`\varepsilon_{lwe}`$ be the advantage against LWE with dimension $k$, modulus $q$, a uniform secret, a standard noise distribution $\chi$ truncated at $\beta$, and as many samples as the reduction uses. The hardness results of [Peikert, Regev and Stephens-Davidowitz](https://eprint.iacr.org/2017/258) cover any modulus.

**Decomposed LWE.** This is LWE on a grid of products $A_iR_j$, with the gadget matrix added along the diagonal (Definition 4.1 of [Abram, Malavolta and Roy](https://eprint.iacr.org/2025/339)). For $i,j\le\bar{t}$, let $A_i$ be uniform in $`\mathbb{Z}_Q^{K\times m}`$, and draw $R_j$ and $`e_{ij}`$ from the discrete Gaussians $`D_{\sigma}^{m\times\bar{n}}`$ and $`D_{\tilde{\sigma}}^{\bar{n}}`$. The assumption is that, for uniform $\bar{s}$, the rows

```math
\bar{s}^TA_iR_j+[i=j]\,\bar{s}^T\bar{G}+e_{ij}
```

are pseudorandom given all $A_i$ and $R_j$. Call the advantage $`\varepsilon_{dl}^0(\bar{t})`$.

We take $Q$ prime, $m=2\bar{n}$, $\sigma\ge 3$ and $v=m\bar{n}$. We put $W_i=-A_i$ and negate the rows, so that they read $`[Z_{ij}]_{\bar{s}}`$ with

```math
Z_{ij}=W_iR_j-[i=j]\,\bar{G}.
```

Let $`pk=(W_i,R_j)_{i,j\le 2v}`$, and let $Z$ be all the $`Z_{ij}`$ with $i,j\le 2v$, side by side. The samplers are truncated at $\varrho$ for the entries of $R_j$ and at $\beta_z$ for the noise, and they read finitely many random bits, as do those for uniform values modulo $Q$. We choose them so that an instance of the size used moves by at most $2^{-\lambda}$ in total variation.

Abram, Malavolta and Roy show (their Theorem 4.2) that the assumption follows from [Wee's](https://eprint.iacr.org/2024/1416) succinct LWE when $Q$ is prime, $m\ge 2\bar{n}$, $`\sigma=\sqrt{\bar{n}}\,\omega(\sqrt{\log m})`$ and $\tilde{\sigma}/\sigma$ is superpolynomial. [Abram et al.](https://eprint.iacr.org/2026/1829) prove a converse (their Theorem 1.2).

**The regime.** Our bounds are concrete in $`\varepsilon_{lwe}`$ and $`\varepsilon_{dl}^0`$. The asymptotic claims need both to be negligible for $k=(\log q)^{1/\epsilon}$ and $K=L^{1/\epsilon}$, with some constant $\epsilon>0$, and with $\log\varrho=O(\log\bar{n})$ and $\log\beta_z\le\lambda+O(\log\bar{n})$.

**Public matrices.** Every random public matrix, and the reference string of Section 5.1, is expanded from a random oracle on a fixed public seed, so no party holds a secret. A reduction plants a matrix by programming the oracle. For the Gaussian $R_j$ it follows [Lu and Waters](https://eprint.iacr.org/2022/1227), and picks the oracle's bits uniformly among those that the inverse-distribution sampler maps to the wanted entry. Because of this programming, the bounds do not cover an attacker with advice that depends on the oracle. In the first scheme every reduction also computes the root $pp$ of Section 4 itself, which adds $\tilde{O}(T)$ to its time.

A seal will show ordinary LWE samples beside the decomposed ones, under the same secret. These come almost free, since spare blocks of a larger grid look uniform. Abram, Malavolta and Roy make a similar extension (their Theorem 4.4).

**Lemma 1 (extra samples).** Let $`\varepsilon_{dl}`$ be the advantage against $`(pk,U,[Z]_{\bar{s}},[U]_{\bar{s}})`$ for uniform $`U\in\mathbb{Z}_Q^{K\times c}`$, with the truncated samplers and the same noise distribution on both parts. If $Q\ge 4\varrho$, then

```math
\varepsilon_{dl}\le\varepsilon_{dl}^0(2v+1+\lceil c/\bar{n}\rceil)+2^{1-\lambda}+c\,2^{-\bar{n}/2}.
```

*Proof.* Truncating the samplers in both the real and the uniform case costs $2^{1-\lambda}$. Let $a=2v+1$. Output the blocks with $i,j\le 2v$, and let $U$ be $c$ columns of the matrices $W_aR_j$ with $j>a$, together with their samples. Neither $W_a$ nor these $R_j$ is output, and they are independent of the rest.

It remains to see that $U$ is nearly uniform. Each entry of $R_j$ takes any value modulo $Q$ with probability at most $1/2$, because the Gaussian mass of $\mathbb{Z}$ is at least $\sigma\ge 3$ by Poisson summation, and truncation changes little. So a column has collision probability at most $2^{-2\bar{n}}$. For prime $Q$ the maps $x\mapsto W_ax$ are universal, with a range of size $Q^K\le 2^{\bar{n}}$. By the leftover hash lemma, each column of $U$ is within $2^{-\bar{n}/2-1}$ of uniform given $W_a$. We pay this once in each case. ∎

The wallet will round an exact value $x$, and a builder a noisy copy $x'$. They agree unless the value is close to a rounding boundary, and even then the builder can name two candidates.

**Lemma 2 (rounding and flooding).** Let $q=p\Delta$ and $2\eta\le\Delta$, and write $`\lfloor x\rfloor_{\Delta}=\lfloor x/\Delta\rfloor\bmod p`$. Call $`x\in\mathbb{Z}_q`$ *near* if $x\in[b\Delta-\eta,b\Delta+\eta)$ for some $b$. Let $x'=x+e$ with $|e|\le\eta$.

- (a) $`\lfloor x\rfloor_{\Delta}`$ is $`\lfloor x'-\eta\rfloor_{\Delta}`$ or $`\lfloor x'+\eta\rfloor_{\Delta}`$.
- (b) These two differ only if $x'$ is near.
- (c) $`\lfloor x'\rfloor_{\Delta}\ne\lfloor x\rfloor_{\Delta}`$ only if $x$ is near.
- (d) If $\Delta\ge 2^{\lambda+1}w\eta$, a uniform vector in $`\mathbb{Z}_q^w`$ has a near coordinate with probability at most $2^{-\lambda}$.
- (e) If $f$ is uniform on $[-\phi,\phi)$, then $f$ and $f+c$ are within $|c|/2\phi$ in total variation.

*Proof.* (a) We have $x'-\eta\le x\le x'+\eta\le x'-\eta+\Delta$, so the floors are monotone and span at most two values. (b) They differ only if $`x'-\eta<b\Delta\le x'+\eta`$ for some $b$. (c) Either $`x'<b\Delta\le x`$ or $`x<b\Delta\le x'`$. (d) Near values have density $2\eta/\Delta$ in each coordinate. (e) The supports differ in at most $|c|$ of $2\phi$ points. ∎

For a vector $x'$, its *list* $\mathrm{List}(x')$ is the set of vectors whose $`i`$th coordinate is $`\lfloor x'_i-\eta\rfloor_{\Delta}`$ or $`\lfloor x'_i+\eta\rfloor_{\Delta}`$ for every $i$. By (a) it always holds the rounding of $x$.

## 2. The key equation

A seal must serve an input that is unknown when the seal is made. The tool for this is a small matrix $`M_{\mathsf{g}}`$ that commits to all $2^d$ values of a function $\mathsf{g}$ on $d$ bits. Multiplying it by a public matrix $`\bar{P}_a`$ selects the value $\mathsf{g}(a)$, up to a short combination of the columns of $Z$. This is the key equation of [Abram, Malavolta and Roy](https://eprint.iacr.org/2026/741) (their Section 1.2), and we prove it here in our notation. It is related to [Wee's](https://eprint.iacr.org/2025/509) matrix commitments, and its authors go on to tree encodings of unbounded depth, for [time and space hardness](https://eprint.iacr.org/2026/2093) and for [attribute-based encryption](https://eprint.iacr.org/2026/2094).

Let $\theta=2v\varrho$. Let $`(\bar{V}_0\mid\bar{V}_1)\in\{0,1\}^{v\times 2v}`$ be the matrix whose $`i`$th column is $`\bar{v}_i=\mathrm{vec}\,\bar{G}^{-1}(W_i)`$, where $\mathrm{vec}$ stacks the columns of a matrix. For a bit string $a$, put $`\bar{P}_a=\bar{V}_{a_1}\cdots\bar{V}_{a_d}`$. It depends only on $pk$ and $a$, and $`|\bar{P}_a|\le\theta^d`$.

**Lemma 3 (key equation).** Let $d\ge 1$ and $`\mathsf{g}:\{0,1\}^d\to\mathbb{Z}_Q^{K\times v}`$. Suppose that a NAND circuit of depth $\delta$, with constants that may depend on $pk$, computes the bits of $\bar{G}^{-1}(\mathsf{g}(a))$. Then there are a matrix $`M_{\mathsf{g}}\in\mathbb{Z}_Q^{K\times v}`$, which depends only on $pk$ and that circuit, and integral matrices $H_a$ with

```math
M_{\mathsf{g}}\bar{P}_a-\mathsf{g}(a)=ZH_a\pmod Q,\qquad|H_a|\le\theta^{(d+2)(\delta+5)}\qquad\text{for all }a.
```

Each is computed deterministically in time $`|\mathsf{g}|\,\mathrm{poly}(d,\delta,v)`$, where $|\mathsf{g}|$ is the size of the circuit.

*Proof.* The commitment is the root of a hash tree with one leaf for each input $a$, under a linear hash. The tree is far too large to write down, but linearity lets us compute its root gate by gate. Write $X\approx_bX'$ if $X-X'=ZH$ with $|H|\le b$.

*One step.* Take integral $\bar{n}\times v$ matrices $X_0,X_1$ of norm at most $b$, with columns $`x_1,\ldots,x_{2v}`$. Put $h=\sum_jR_jx_j\in\mathbb{Z}^m$, and let their hash be $`\mathcal{L}(X_0,X_1)=h^T\otimes\mathrm{Id}_{\bar{n}}`$. It is linear, and $`|\mathcal{L}|=\Vert h\Vert_{\infty}\le\theta b`$. Since $`(h^T\otimes\mathrm{Id})\,\mathrm{vec}\,Y=Yh`$,

```math
\bar{G}\mathcal{L}\bar{v}_i=W_ih=\bar{G}x_i+\sum_jZ_{ij}x_j.
```

So $`\bar{G}\mathcal{L}\bar{V}_c\approx_{\theta b}\bar{G}X_c`$: multiplying by $`\bar{V}_c`$ steps down to child $c$.

*A path.* Take a tree of depth $d$, with leaves $X_a$ of norm at most $b$ and with $`X_u=\mathcal{L}(X_{u0},X_{u1})`$ at each prefix $u$. A node at depth $j$ has norm at most $\theta^{d-j}b$. If $u_j$ are the prefixes of $a$, then

```math
\bar{G}X_{\emptyset}\bar{P}_a-\bar{G}X_a=\sum_{j<d}(\bar{G}X_{u_j}\bar{V}_{a_{j+1}}-\bar{G}X_{u_{j+1}})\bar{V}_{a_{j+2}}\cdots\bar{V}_{a_d}.
```

So $`\bar{G}X_{\emptyset}\bar{P}_a\approx_{d\theta^{2d}b}\bar{G}X_a`$, and computing $H$ takes only the path and its siblings.

*Wires.* Let $\bar{E}$ select the first $\bar{n}$ of $v$ columns. Say that $`C_f\in\mathbb{Z}_Q^{K\times v}`$ *encodes* a bit $f(a)$ with bound $b$ if $`C_f\bar{P}_a\bar{E}\approx_bf(a)\bar{G}`$ for all $a$. We encode every wire of depth $i$ with bound $b_i=d\theta^{4d+2}(\theta^{d+1}+3)^i$. For a constant or an input, take leaves $f(a)\bar{E}^T$ and $`C_f=\bar{G}X_{\emptyset}`$. Each level of this tree has at most two distinct nodes, so it is easy to compute, and the bound $b_0$ holds.

For a wire $f$ put $`U_f=\bar{G}^{-1}(C_f)\bar{P}_a\bar{E}`$, which has norm at most $\theta^{d+1}$ and satisfies $\bar{G}U_f\approx f\bar{G}$. For a gate on wires $f,f'$ with bound $b_i$, take the tree with leaves $`U_fU_{f'}\bar{E}^T`$, of norm at most $\theta^{2d+2}$. Its path costs $b_0$, and

```math
\bar{G}U_fU_{f'}-ff'\bar{G}=(\bar{G}U_f-f\bar{G})U_{f'}+f(\bar{G}U_{f'}-f'\bar{G}).
```

So $`C_1-\bar{G}X_{\emptyset}`$ encodes $1-ff'$, with bound $`2b_0+b_i\theta^{d+1}+b_i\le b_{i+1}`$.

*Time.* A gate's tree can have $2^d$ distinct leaves, but each node is a bilinear function of two small matrices. Define $`\mathcal{B}_d(X,X')=X\bar{E}X'\bar{E}\bar{E}^T`$ and

```math
\mathcal{B}_j(X,X')=\mathcal{L}\big(\mathcal{B}_{j+1}(X\bar{V}_0,X'\bar{V}_0),\ \mathcal{B}_{j+1}(X\bar{V}_1,X'\bar{V}_1)\big).
```

By induction, the node at prefix $u$ is $`\mathcal{B}_{|u|}(\bar{G}^{-1}(C_f)\bar{P}_u,\bar{G}^{-1}(C_{f'})\bar{P}_u)`$. For $`j<d`$ the map $`\mathcal{B}_j`$ is bilinear with $m$ free outputs. So it is a tensor of $m(\bar{n}v)^2$ integers of $O(d\log\theta)$ bits, which we compute from $`\mathcal{B}_{j+1}`$ and $pk$.

*Output.* Write $\bar{G}^{-1}(\mathsf{g}(a))=\sum_if_i(a)D_i$, over the $\bar{n}v\le\theta^2/2$ matrices $D_i$ with a single entry 1. For each $i$ take the tree with leaves $`U_{f_i}D_i`$. By the same recursion, its nodes are linear in $`\bar{G}^{-1}(C_{f_i})\bar{P}_u`$. Let $`M_{\mathsf{g}}`$ be $\bar{G}$ times the sum of the roots. Since $d\le\theta^d$ and $\theta^{d+1}+3\le\theta^{d+2}$, the bound is $`\bar{n}v(b_0+b_{\delta})\le\theta^2\theta^d\theta^{4d+2}\theta^{(d+2)\delta}`$. ∎

We will need one more feature, which Abram, Malavolta and Roy also use. As a balanced product, with arithmetic modulo a fixed number, $`\bar{P}_a`$ has circuit depth $O(\log d\cdot\log(vL))$, whatever $\delta$ is. So $\mathsf{g}$ may itself compute $`\bar{P}_a`$, the matrix that will select its value.

## 3. The committed switch

Here is the seal. The holder of $s$ has a secret row $\mu$, and there is a public program that maps an input $a$ to a binary matrix $Y(a)$. From one message, made before $a$ is known, anyone should be able to compute

```math
[X(a)]_s-\mu Y(a),
```

where $X(a)$ is a public matrix, the *pad*. So the product $\mu Y(a)$ comes out, but only under cover of an LWE sample. The message itself should look uniform.

The key equation nearly gives this. Commit to $\mathsf{g}(a)=BY(a)$ for a uniform matrix $B$, draw a new secret $\bar{s}$, and publish $`z=[Z]_{\bar{s}}`$ and $`\hat{y}=[B]_{\bar{s}}+\mu`$. In $zH_a+\hat{y}Y$ the terms $\bar{s}^TBY$ cancel, which leaves $`\bar{s}^TM_{\mathsf{g}}\bar{P}_a+\mu Y`$ and noise.

Two things remain. The noise is exponential in $d$, and our input $a$ will hold whole matrices modulo $q$, so the noise dwarfs $q$. We therefore work modulo $Q$, scale $\mu$ up by $Q/q$, and round the result back down, as in the modulus switching of [Brakerski and Vaikuntanathan](https://eprint.iacr.org/2011/344). And the leftover term is under $\bar{s}$, where we want a sample under $s$. So we also publish an encryption under $s$ of the bits of $`\bar{s}^TM_{\mathsf{g}}`$, with which anyone can exchange that term for a sample of the pad. [Liu and Liu](https://eprint.iacr.org/2026/2159) make such an exchange in their Construction 9.

**Pads.** Let $q$ be a power of two and $w'\le v$ a width. Where needed, a matrix with $v$ columns is restricted to its first $w'$. Let $\mathrm{rnd}(x)$ be the integer nearest to $qx/Q$. For a row $`\xi\in\mathbb{Z}_Q^v`$, let $`\mathrm{bits}(\xi)\in\{0,1\}^{vL}`$ be its binary digits. Let $\mathrm{Pow}(\bar{P})$ have the rows $`2^i\bar{P}_j\bmod Q`$, for the rows $`\bar{P}_j`$ of $\bar{P}$, so that $`\mathrm{bits}(\xi)\,\mathrm{Pow}(\bar{P})=\xi\bar{P}\bmod Q`$. With $\Omega=vL\log q$, take public uniform matrices $`B\in\mathbb{Z}_Q^{K\times\gamma}`$ and, for each *index* $i$, $`C_i\in\mathbb{Z}_q^{k\times\Omega}`$. The pad of index $i$ is

```math
X_i(a)=C_i\Pi_a,\qquad\Pi_a=g^{-1}(\mathrm{rnd}\,\mathrm{Pow}(\bar{P}_a))\in\{0,1\}^{\Omega\times w'}.
```

**Programs.** The pads do not depend on the program, so the program may read them. A *program* is a circuit of depth $\delta$ that computes $`Y(a)\in\{0,1\}^{\gamma\times w'}`$ from $a$ and from the pads $X_i(a)$ that it names. Put $\mathsf{g}(a)=(BY(a)\mid 0)$. Fix a circuit for the bits of $\bar{G}^{-1}(\mathsf{g}(a))$, and let $\delta'$ be its depth, which can be $\delta+O(\log d\log(vL)+\log(\gamma\Omega))$. We set $\bar{h}=\theta^{(d+2)(\delta'+5)}$. The *program commitment* is $`M=M_{\mathsf{g}}`$, and its *opening* at $a$ is $H_a$. There are three algorithms.

- $\mathrm{Check}(M,a,Y,H)$ tests that $Y$ is binary, that $`M\bar{P}_a-BY=ZH`$ and that $|H|\le\bar{h}$.
- $`\mathrm{Seal}(s,\mu,(i,M_i)_i)`$ takes a row $`\mu\in\mathbb{Z}_q^{\gamma}`$ and some indices, each with a program commitment. It draws $\bar{s}$, and lets $u$ be the integer row nearest to $Q\mu/q$. It outputs $`z=[Z]_{\bar{s}}`$ and $`\hat{y}=[B]_{\bar{s}}+u`$, both with noise $\beta_z$, and for each index $`ks_i=[C_i]_s+\mathrm{bits}(\bar{s}^TM_i)\otimes g`$, with noise $\beta$.
- $`\mathrm{Eval}_i(a)=ks_i\Pi_a-\mathrm{rnd}(zH+\hat{y}Y)`$.

**Theorem 1 (the switch).**

- (a) *Correctness.* Let $Q/q\ge\beta_z\bar{h}+(\beta_z+1)\gamma$ and $\nu=(\beta+1)\Omega+2$. For all $s$, $\bar{s}$ and $\mu$, all noise within the bounds and all $(M_i,a,Y,H)$ that pass Check, $`\mathrm{Eval}_i(a)=[X_i(a)]_s-\mu Y`$ with noise $\nu$.
- (b) *Pseudorandomness.* Let $s$ be uniform. An adversary sees all public matrices, gets samples $`[U]_s`$ on further uniform matrices $U$, and makes $Q_e$ calls to Seal with $\mu$ and $M_i$ of its choice, using each index $i$ at most once. It tells the samples and seals from uniform with advantage at most $`\varepsilon_{lwe}+Q_e\varepsilon_{dl}`$, where $`\varepsilon_{dl}`$ is taken at $c=\gamma$.

*Proof.* (a) Let $\xi=\bar{s}^TM_i$. By Check, $`zH+\hat{y}Y=\xi\bar{P}_a+uY+e\bmod Q`$ with $`\Vert e\Vert_{\infty}\le\beta_z(\bar{h}+\gamma)`$. Over the integers, one coordinate of this is $x=\mathrm{bits}(\xi)\varpi+uY+e+Qc$, where $\varpi$ is the matching column of $`\mathrm{Pow}(\bar{P}_a)`$. Multiply by $q/Q$. Rounding $x$ costs $1/2$, rounding $\varpi$ costs $vL/2$, and $(q/Q)(u-Q\mu/q)Y+(q/Q)e$ is at most 1. So

```math
\mathrm{rnd}(x)=\mathrm{bits}(\xi)\,\mathrm{rnd}(\varpi)+\mu Y\pmod q,
```

up to an error of $(vL+3)/2$. On the other side, $`ks_i\Pi_a=[X_i(a)]+\mathrm{bits}(\xi)\,\mathrm{rnd}\,\mathrm{Pow}(\bar{P}_a)`$ with noise $\beta\Omega$. Subtract.

(b) We remove $s$ first and the $\bar{s}$ afterward. A reduction to LWE receives all $C_i$ and $U$ with their samples, and draws each $\bar{s}$ itself. When the samples are uniform, so is each $ks_i$, because its sample is used once. Now each $\bar{s}$ occurs only in $[Z]$ and $[B]$. By Lemma 1 we replace these with uniform rows, one seal at a time, and the reduction adds $u$ to what it receives. No matrix depends on $\xi$ or $\mu$, so there is no key cycle. ∎

Our seal does fail if an index is used twice. Two program commitments sealed on one $(s,C_i)$ with the same randomness give away $\mathrm{bits}(\xi)-\mathrm{bits}(\xi')$ exactly, and in [toy runs](../../code/sets/oblivious-sync-reads/README.md) such differences reveal $\bar{s}$.

## 4. Labels on a balanced tree

### Two leaves

Return to a node $I$ with two leaves $l$ and $r$, and a spend at $r$. The wallet publishes the *sibling row* $`\mathbf{y}_l=[P_l-G]+t^TO_l`$, where $O_l$ is a public random matrix and $t$ is a secret for this epoch alone. It also seals $\mu=t^TG$. For a matrix $\Theta$ that we are about to choose, the program $Y=G^{-1}(O_lG^{-1}(\Theta))$ has $\mu Y=t^TO_lG^{-1}(\Theta)$. So the switch cancels the mask, and leaves its pad $X$ behind:

```math
\mathbf{y}_lG^{-1}(\Theta)+\mathrm{Eval}=[P_lG^{-1}(\Theta)-\Theta+X].
```

We let the digest absorb the pad. Put $\Theta=X+P_rG^{-1}(G-X)$ and $P_I=P_lG^{-1}(\Theta)$, which for $X=0$ is the product that we first tried. The right side above becomes $[P_I-P_rG^{-1}(G-X)]$. If the spend is included, adding $[P_r]G^{-1}(G-X)$ gives $[P_I]$, and so the label. If it is dropped, the same step with $[P_r-G]$ gives $[P_I-G+X]$, with the pad still on. Since $\Theta$ is made from $X$, the program has to read its own pad.

Higher in the tree, the right child has many leaves, each with its own pad, while the digest must be the same for all of them. So a node merges the pads into one matrix, which a spend can reach from its own pad given samples that encode the bits of its leaf's position. Those samples are carried up the tree along with $[P]$.

### The public side

The leaves are *places* $`e<2^J`$, with bits $e_1,\ldots,e_J$ from the least significant, and $J\ge 1$. A node $I$ of level $j$ is a dyadic interval of $2^j$ places, with children $l$ and $r$. So $e_j=1$ exactly if $e$ lies in the right child of its level-$`j`$ node. The left children at those levels are the *left siblings* of $e$, and they partition $[0,e)$.

Place $x$ has a set $S_x$ of $\ell$-bit tags, and uniform matrices $`A_{x,1},\ldots,A_{x,\ell}\in\mathbb{Z}_q^{k\times\gamma}`$. It also has one index $(x,j)$ of the switch for each level, with matrix $`C_{x,j}`$ and pad $`X_{x,j}(a)`$. The *parameter root* $pp$ is a hash of the seeds, the parameters, the sampler circuits with the layout of their random bits, and a Merkle root of all $A$, all $C$ and the program commitments $M_I$ below.

A label will have $w$ digits modulo $p$, where $q=p\Delta$ and $p^w=2^{\ell}$. For any string $ch$ and matrix $P$, the random oracle gives

```math
(O,V,\rho)=\mathrm{RO}(pp,I,ch,P)\in\mathbb{Z}_q^{k\times\gamma}\times\mathbb{Z}_q^{k\times w}\times\mathbb{Z}_q^w.
```

In the ledger, $ch$ will be the *content hash* of the node, which binds everything included under it. The total number of oracle queries is $Q_H$.

Digests are built from *multiplexers*. A multiplexer with children $X',X''$ and *selector* $E$ has the value $X'+ED$, where $D=G^{-1}(X''-X')$. Since $GD=X''-X'$, this equals the child on side $`c\in\{0,1\}`$ plus $(E-cG)D$. Summing along a path in a tree of multiplexers,

```math
\text{root}=\text{leaf}+\sum(E-cG)D.
```

So whoever has a sample $[E-cG]$ for each turn $c$ of a path can compute $[\text{root}-\text{leaf}]$.

**The digest of a leaf.** Following [Dong et al.](https://eprint.iacr.org/2024/897), let $P_x$ be the root of a tree of multiplexers on all $\ell$ tag bits, with selectors $`A_{x,i}`$. Tags in $S_x$ have the value 0, and empty subtrees have the value $G$. For a tag $\tau$ with bits $\tau^{(i)}$, its path gives binary matrices $D_i$, which we take to be zero below an empty subtree. They satisfy the *leaf identity*

```math
\sum_i(A_{x,i}-\tau^{(i)}G)D_i=\begin{cases}P_x&\text{if }\tau\in S_x,\\P_x-G&\text{otherwise.}\end{cases}
```

**The digest of an inner node.** A node $I=(l,r)$ of level $j$ has as its *data* a digest $P_I$ and selectors $`E_{I,1},\ldots,E_{I,j}`$, one for each bit of a place inside it, all in $`\mathbb{Z}_q^{k\times\gamma}`$. They are computed from the children's data and a matrix $O_l$. The input of the switch is $a=(P_r,E_l,E_r,O_l)$, padded to $d=2Jk\gamma\log q$ bits. Its width is $w'=(j+1)\gamma$, in blocks $0,\ldots,j$, which we write as superscripts. Block 0 serves the digest, and the others the selectors.

Let $X$ be the root of the tree of multiplexers over the pads $`X_{x,j}(a)`$ with $x\in r$, under the selectors $`E_{r,b}`$. Then $`X=X_{x,j}+\sum_{b<j}(E_{r,b}-x_bG)D_b(x)`$ for every $x\in r$. The matrix $\Theta$ and the node's data are as follows.

| Block | $\Theta$ | Data |
|-|-|-|
| $0$ | $\Theta^0=X^0+P_rG^{-1}(G-X^0)$ | $P_I=P_lG^{-1}(\Theta^0)$ |
| $`0<b<j`$ | $`\Theta^b=X^b+E_{r,b}-E_{l,b}`$ | $`E_{I,b}=P_lG^{-1}(\Theta^b)+E_{l,b}`$ |
| $j$ | $\Theta^j=X^j+G$ | $`E_{I,j}=P_lG^{-1}(\Theta^j)`$ |

The program of $I$ is $Y_I(a)=G^{-1}(O_lG^{-1}(\Theta))$, and $M_I$ is its commitment. It does not depend on the ledger, so it is computed once, at setup.

A *record* for $I$ is one possible history under it. It consists of sets $S_x$ for $x\in I$, arbitrary matrices $O_l$ for the left children inside $I$, the data computed from these, and openings that pass Check.

**Noise.** Three bounds grow with the level: $\alpha_j$ for the samples that the security proof simulates, $\phi_j$ for the noise that floods them, and $\zeta_j$ for the samples that a builder derives. We set $\alpha_j=\ell\gamma\beta(2\gamma)^j$, let $\phi_j$ be the least power of two with $\phi_j\ge 2^{\lambda}\alpha_j$, and put

```math
\zeta_0=\alpha_0,\qquad\zeta_j=(j+1)\gamma\zeta_{j-1}+\gamma\phi_{j-1}+\nu,\qquad\eta=\gamma\zeta_J.
```

We require $\Delta\ge 2^{\lambda+1}w\eta$, and the condition on $Q/q$ of Theorem 1(a).

### The wallet's side

Everything comes from a key $\kappa$, through the sampler circuits named in $pp$. The tag at place $x$ is $`\tau_x=F_{\kappa}(0,x)`$, and the secret $`s\in\mathbb{Z}_q^k`$ comes from $`F_{\kappa}(1)`$. A release key has a static part, and sibling rows that tie it to one history.

- $\mathrm{Stat}(e)$ draws $`t\in\mathbb{Z}_q^k`$ and all its randomness from $`F_{\kappa}(2,e)`$. It outputs the rows $`c_i=[A_{e,i}-\tau_e^{(i)}G]_s`$, with noise $\beta$. It also outputs $\mathrm{Seal}(s,t^TG,((e,j),M_I))$, taken over the levels $j$ with $e_j=1$, where $I$ is the level-$`j`$ node above $e$.
- $\mathrm{Anc}(e;l,ch,P)$ takes a left sibling $l$ of level $j-1$, and outputs the sibling row $`\mathbf{y}_l=s^T(P-G)+t^TO+f`$. Here $O$ comes from the oracle, and $f$ is drawn uniformly from $`[-\phi_{j-1},\phi_{j-1})^{\gamma}`$ using $`F_{\kappa}(3,e,l,ch,P)`$.
- $`\mathrm{Lab}(I,ch,P)=\lfloor s^TPG^{-1}(V)+\rho\rfloor_{\Delta}`$ is the label.

The *release key* at $e$ is $`rk=(\mathrm{Stat}(e),(\mathbf{y}_l)_l)`$. A spender will have to prove that it is well formed, in two senses. The relation $`\mathrm{Form}(\kappa;e,\tau,rk,(P_l,O_l)_l)`$ holds if $\tau=\tau_e$ and $s$ are derived from $\kappa$, and some $t$, $\bar{s}$ and noise within the bounds give $rk$. The stronger $\mathrm{Form}^{+}$ also has the $ch_l$ in its statement. It adds that $t$, $\bar{s}$, all noise and each $f$ are the outputs of the circuits in $pp$ on $`F_{\kappa}(2,e)`$ and $`F_{\kappa}(3,e,l,ch_l,P_l)`$, so that $rk$ is exactly what Stat and Anc return.

### The builder's side

Given a record and a release key at $e$, anyone can climb from the leaf $e$ to a node $I$ above it. At level $j$ this *derivation* holds a row $\mathbf{p}$ for the digest and rows $`\mathbf{e}_1,\ldots,\mathbf{e}_j`$ for the selectors, which form blocks $0,\ldots,j$.

- At the leaf, $\mathbf{p}=\sum_ic_iD_i$.
- To go up to level $j$ from a left child, take $\mathbf{p}G^{-1}(\Theta)$. Add $`\mathbf{e}_b`$ on each block $`0<b<j`$.
- To go up from a right child, take $`\mathbf{y}_lG^{-1}(\Theta)+\mathrm{Eval}_{(e,j)}(a)+\sum_b\mathbf{e}_bD_b(e)`$. Add $\mathbf{p}G^{-1}(G-X^0)$ on block 0, and $`\mathbf{e}_b`$ on each block $`0<b<j`$.

At $I$, the key's *center* is $\mathbf{p}G^{-1}(V)+\rho$. It is the builder's noisy copy of the value that the wallet rounds.

### Security

It is safe to give a sibling row or a label for a digest $P$ when $P$ provably holds none of the wallet's tags, and the following is the evidence that we ask for. A *clean tree* for $(I,P)$ assigns a matrix $`P_{I'}`$ to each node inside $I$, with $P_I=P$, so that two relations hold.

- *Leaf relation.* Each leaf $x$ has binary $D_i$ with $`P_x-G=\sum_i(A_{x,i}-\tau_x^{(i)}G)D_i`$.
- *Inner relation.* Each inner node $I'=(l,r)$ has some $X^0$ with $`P_{I'}=P_lG^{-1}(X^0+P_rG^{-1}(G-X^0))`$.

A record with $\tau_x\notin S_x$ for all $x\in I$ contains a clean tree.

**Game PR (pseudorandomness).** The adversary adaptively asks for any tags, for Stat, for Anc at $Q_a$ inputs, and for Lab. Anc and Lab answer only if it supplies a clean tree. Let $Q_e\le 2^J$ be the number of places used in Stat or Anc. In the ideal world every answer is an independent uniform string, repeated on the same input, and the oracles are not programmed. The advantage in telling the two worlds apart is $`\varepsilon_{PR}`$.

**Theorem 2 (labels).**

- (a) *Release.* Take a record for $I\ni e$ with $\tau_e\in S_e$, and a release key for which Form holds for $\kappa$ against the record's $(P_l,O_l)$. Left siblings outside $I$ may be arbitrary. Then the center is $`[P_IG^{-1}(V)]_s+\rho`$ with noise $\eta$, so $\mathrm{Lab}(I,ch,P_I)$ is in its list. This uses no assumption.
- (b) *Pseudorandomness.* $`\varepsilon_{PR}\le\varepsilon_{prf}+\varepsilon_{lwe}+Q_e(\varepsilon_{dl}+\varepsilon_{lwe})+(\gamma Q_a+Q_H)2^{-\lambda}`$.
- (c) *Size.* In the regime of Section 1, all the conditions can be met with $\log q$, $L$, keys, openings, Stat, Anc, Lab and one step of the derivation, given the node's opening and its tree of pads, polynomial in $(\lambda,\ell,J)$. A leaf costs $\ell|S_x|$ matrix products. The data, tree of pads, program commitment and opening of a level-$`j`$ node cost $\tilde{O}(2^j)$.
- (d) *Digests must be checked.* Together with $\mathrm{Stat}(e)$, one sibling row $`\mathbf{y}_l`$ for $P=0$ reveals $s$. So does one for the digest of a record for $l$ with $\tau_x\in S_x$, given a release key of $\kappa$ at $x$ as in (a).

*Proof of (a).* We claim that at the level-$`j`$ node $I$,

```math
\mathbf{p}=[P_I]\qquad\text{and}\qquad\mathbf{e}_b=[E_{I,b}-e_bG],
```

with noise $\zeta_j$. At a leaf this is the leaf identity.

From a left child, $\mathbf{p}G^{-1}(\Theta)=[P_lG^{-1}(\Theta)]$. This is already right on block 0, and on block $j$ because $e_j=0$. On block $b$, adding $`[E_{l,b}-e_bG]`$ gives $`[E_{I,b}-e_bG]`$. The noise is $`\gamma\zeta_{j-1}+\zeta_{j-1}`$.

From a right child, Theorem 1(a) gives $`\mathrm{Eval}=[X_{e,j}]-t^TO_lG^{-1}(\Theta)`$, which cancels the mask in $`\mathbf{y}_lG^{-1}(\Theta)`$. The sum $`\sum_b\mathbf{e}_bD_b(e)`$ is $`[X-X_{e,j}]`$. So the three terms add up to $[P_lG^{-1}(\Theta)-\Theta+X]$, with noise $`\gamma\phi_{j-1}+\nu+(j-1)\gamma\zeta_{j-1}`$. The last addition costs further noise $`\gamma\zeta_{j-1}`$, and works block by block.

| Block | $\Theta-X$ | We add | Result |
|-|-|-|-|
| $0$ | $P_rG^{-1}(G-X^0)$ | $[P_rG^{-1}(G-X^0)]$ | $[P_I]$ |
| $`0<b<j`$ | $`E_{r,b}-E_{l,b}`$ | $`[E_{r,b}-e_bG]`$ | $`[E_{I,b}-e_bG]`$ |
| $j$ | $G$ | nothing | $`[E_{I,j}-G]`$ |

This proves the claim. Multiply $\mathbf{p}$ by $G^{-1}(V)$ and apply Lemma 2(a).

*Proof of (b).* A clean tree lets us compute $[P-G]$ from plain LWE samples, without $s$. We first rewrite every answer in that way, and then remove the secrets one by one. [Abram, Malavolta and Roy](https://eprint.iacr.org/2026/741) order their hybrids in a similar way, as they do again in [later work](https://eprint.iacr.org/2026/2094).

*H1.* Make $`F_{\kappa}`$ random, draw all tags first, and set $`A_{x,i}=A'_{x,i}+\tau_x^{(i)}G`$ with $A'$ uniform. Then $A$ is still uniform and independent of the tags. Define $`c_{x,i}=[A'_{x,i}]_s`$ for every place, whether asked for or not. Given a clean tree, put $`\hat{\mathbf{p}}_x=\sum_ic_{x,i}D_i`$ at a leaf. At an inner node put $`\hat{\mathbf{p}}_I=\hat{\mathbf{p}}_lZ_1+\hat{\mathbf{p}}_rZ_2`$, where $Z_2=G^{-1}(G-X^0)$ and $Z_1=G^{-1}(X^0+P_rZ_2)$. By induction,

```math
\hat{\mathbf{p}}_I=[P_I-X^0-P_rZ_2+P_rZ_2-G+X^0]=[P_I-G],
```

with noise $\alpha_j$ at level $j$.

*H2.* At the first call of Anc on an input, answer $`\hat{\mathbf{p}}_l+[O]_t+f`$, with a fresh sample $`[O]_t`$. This shifts the fresh $f$ by at most $`\alpha_{j-1}+\beta\le 2\alpha_{j-1}`$, which costs $\gamma 2^{-\lambda}$ per input by Lemma 2(e).

*H3.* At the first call of Lab on an input, answer $`\lfloor\hat{\mathbf{p}}_IG^{-1}(V)+[V]_s+\rho\rfloor_{\Delta}`$. The value rounded is $[PG^{-1}(V)]+\rho$, with noise $\gamma\alpha_J+\beta\le\eta$. By Lemma 2(c), nothing changes unless $s^TPG^{-1}(V)+\rho$ has a near coordinate for some oracle query. Each query contains its $P$ and returns a fresh $\rho$, so this costs $Q_H2^{-\lambda}$.

*H4.* Now $s$ occurs only in $[A']$, in $[V]$ and in the seals, and Theorem 1(b) makes them all uniform. The reduction draws each $t$, plants its matrices $U$ in $A'$ and in every $V$, and seals once per place. Since $pp$ fixes $M_I$, each index $(e,j)$ is used once.

*H5.* Now each $t$ occurs only in its samples $`[O]_t`$. For one place at a time, plant an LWE instance in all the $O$, and make these samples uniform.

At the end Stat is uniform, and each first answer of Anc or Lab contains a uniform row that is used nowhere else. The labels are uniform because $p$ divides $q$.

*Proof of (c).* The definitions are not circular, since they can be computed in the order $a,\Pi_a,X,\Theta,Y,\mathsf{g},M$. The program $Y_I$ has depth $O(J\log(\gamma\log q))$ and names $2^{j-1}$ pads. One step of the derivation reads one opening and $j$ matrices $D_b$.

The two moduli constrain each other, but $\log q$ depends on $L$ only through its logarithm. Let $\upsilon=\log q$, so that $d=2J\upsilon^{2+2/\epsilon}$. Theorem 1 needs

```math
L\ge(d+2)(\delta'+5)\log\theta+\upsilon+\log\beta_z+3,
```

where $\log\theta$ and $\log\Omega$ are $O(\epsilon^{-1}\log(L\upsilon))$ and $`\delta'\le d\,\mathrm{polylog}(L)`$. For large $d$ the choice $L=d^3$ satisfies this, and $w'\le d\le v$. Then $\log\nu=O(\epsilon^{-2}\log(J\upsilon))+\log\beta$. For $p=2$ the condition on $\Delta$ reads

```math
\upsilon\ge 2\lambda+O(J\log(J\gamma))+\log\nu+O(\log(\ell\beta)),
```

which holds for $\upsilon=(\lambda+\ell+J)^2$ once that is large.

*Proof of (d).* The switch accepts any input, whether or not it comes from a record. Choose $a$ with $`E_{r,b}=e_bG`$, so that $`X=X_{e,j}`$, and compute its opening. Block $j$ of $`\mathbf{y}_lG^{-1}(\Theta)+\mathrm{Eval}`$ is then $[PG^{-1}(\Theta^j)-G]$. For $P=0$ this is $[-G]$. In the other case (a) gives $\mathbf{p}=[P]$, and subtracting $\mathbf{p}G^{-1}(\Theta^j)$ again leaves $[-G]$. The noise is below $q/4$, so the columns $q/2,q/4,\ldots$ of $G$ give $s$ bit by bit. ∎

The ideal world of Game PR programs nothing, so for several independent keys a hybrid argument adds the bounds.

A table will hold the whole list of every center, and a list doubles with each near coordinate. The shift $\rho$ stops a spender from aiming for that, because it is drawn only after $ch$ has fixed the release keys.

**Lemma 4 (short lists).** Let $ch$ be a Merkle root, under $\mathsf{H}$, of a content that fixes at most $N$ rows $\mathbf{p}$, and so, with $(V,\rho)$, their centers $\mathbf{p}G^{-1}(V)+\rho$. Suppose that with probability $\varepsilon$ an adversary finds an oracle query, and a content under its $ch$, for which some list has more than one element. Then

```math
\varepsilon\le Q_HN2^{-\lambda}+\sqrt{Q_H\varepsilon_{cr}},
```

where $`\varepsilon_{cr}`$ is taken for a collision finder that runs the adversary twice.

*Proof.* For a state just before the answer to query $i$, let $a_i$ be the probability of success at that query, so that $\varepsilon=\sum_i\mathrm{E}a_i$. Run the adversary, rewind to the query that it names, and run it again with fresh answers. Both runs succeed at $i$ with probability $a_i^2$. By Lemma 2(b) and (d), the first content has a long list under the second answer with probability at most $N2^{-\lambda}$. Otherwise the two contents differ, and give a collision. So $`\varepsilon_{cr}\ge\sum_i\mathrm{E}a_i^2-N2^{-\lambda}\varepsilon\ge\varepsilon^2/Q_H-N2^{-\lambda}\varepsilon`$. ∎

## 5. The tree in a ledger

### 5.1 Construction

The ledger runs two trees, one on the even epochs and one on the odd, which we call *lanes*. The left siblings of an epoch then end at least two epochs before it, which leaves an epoch for computing their digests and tables. A spend in epoch $y$ excludes the epochs up to $y-2$ by probes, and validators check epochs $y-1$ and $y$, the *window*, directly.

**Notes and epochs.** About $n$ inputs are spent in each of $T=2^{J+1}$ epochs, and $N=nT$. Epoch $y$ has lane $y\bmod 2$ and place $\lfloor y/2\rfloor$, and the name of a node includes its lane. The parameter root $pp$ is a consensus constant.

A note has a commitment $cm$, at position $pos$ in the note tree. Through $\mathsf{H}$, it binds a spend key, a per-note string $\psi$ and the hash $`F_{nk}(\mathrm{addr})`$, which fixes the owner's key $nk$. On the network named $net$, the note's key, its *lane key* and its *window tag* are

```math
mk=F_{nk}(\psi,cm,pos),\qquad\kappa(y)=F_{mk}(\mathrm{lane},net,pp,y\bmod 2),\qquad\omega_y=F_{mk}(\mathrm{win},net,y).
```

Here $\mathrm{addr}$, $\mathrm{lane}$ and $\mathrm{win}$ are fixed domain separators. The note's *filing tag* $\tau_y$ is the tag of Section 4, under $\kappa(y)$, at the place of $y$. We write $S_y$ for the set at that place. A dummy input has value zero, a fresh $mk$ and the same size as a real one. No circuit can check that its $mk$ is fresh, so a dummy must use other separators in place of $\mathrm{lane}$ and $\mathrm{win}$. Otherwise a holder of a note's $mk$ could publish its tags through a dummy, and block the note for good.

**Tools.** We assume three proof systems in the following forms.

- The spend proof $\pi_1$ is a succinct, hash-based, zero-knowledge argument of knowledge with perfect completeness. Extraction fails on a chain with probability at most $`\varepsilon_{ext}`$. Simulating $\pi_1$ and the signatures, value commitments and ciphertexts of honest versions, without the note, has error $`\varepsilon_{zk}`$. A valid version of an honest note that its owner did not sign appears with probability at most $`\varepsilon_{auth}`$, even if the adversary holds $mk$.
- A *certificate* is a succinct argument with its own oracle, a quasi-linear prover and a straight-line extractor. The extractor's output is the *content*, and it fails on some accepted proof with probability $`\varepsilon_{cert}`$. The usual ingredients are the RAM reductions of [Ben-Sasson, Chiesa, Genkin and Tromer](https://eprint.iacr.org/2012/071), the interactive oracle proofs of [Ben-Sasson, Chiesa and Spooner](https://eprint.iacr.org/2016/116), and the STARKs of [Ben-Sasson, Bentov, Horesh and Riabzev](https://eprint.iacr.org/2018/046).
- The proof $\pi_2$ is a simulation-extractable NIZK in the standard model, so that a certificate can verify it without an oracle. It has a uniform reference string and perfect completeness, and statements may be chosen after the string. Its adaptive, multi-proof zero-knowledge error is $`\varepsilon_{nizk}`$. With probability at most $`\varepsilon_{se}`$, the trapdoor extracts no witness from some accepted proof that the simulator did not output for that statement. [Peikert and Shiehian](https://eprint.iacr.org/2019/158) build NIZKs from LWE, and [Champion and Wu](https://eprint.iacr.org/2026/1464) describe how to get the simulation-extractable form with a uniform string.

**Validators.** When an epoch is final, validators fix its set of tags and register its *epoch tree*, a sorted Merkle tree of that set. For every node $I$ that closes they compute, outside any circuit, its data, its content hash $ch_I$ and $(O_I,V_I,\rho_I)$. The content hash is a Merkle root, under $\mathsf{H}$, of the sets, of the included versions with their statements, and of the $(P,E,O)$ inside the node. It is built along the tree, so that $ch_I$ hashes $ch_l$, $ch_r$, $O_l$ and the data of $I$.

**Tables.** The table $`\mathrm{Tab}_I`$ is a sorted Merkle tree. It has an entry $(\mathsf{H}(I,\mathrm{lab}),x,\tau)$ for every $x\in I$, every $\tau\in S_x$ and every lab in the list of the release key filed under $\tau$. So a version must be kept until the highest table above it is built. Anyone can build a table and its certificate, and validators check the certificate and register the table's root. The certificate's public input is $(pp,pk,B,I,ch,P,V,\rho,\mathrm{root})$ and the reference string of $\pi_2$. The computation that it proves has five steps, calls no oracle and verifies no $\pi_1$.

1. Check the content against $ch$, and the $A$, $C$ and $M$ that are used against $pp$.
2. Recompute the record, with the canonical openings of Lemma 3, run Check, and compare the digest of $I$ with $P$.
3. Check that every $\tau\in S_x$ has exactly one included version, whose $\pi_2$ statement names $\tau$, $x$, the lane and $pp$.
4. Verify every $\pi_2$ against the left siblings and matrices inside $I$.
5. Rebuild the table.

**Covers.** The *cover* of epoch $y$ is the set of nodes that its spends must probe. Start from the left siblings of $y$ and of $y-1$, each in its lane. Recursively replace by its children any inner node that has no table registered before $y$. A leaf with no such table is *late*, and is read from its epoch tree. The cover is public, and the same for all spends of the epoch.

**Versions.** A version for epoch $y$ shows $\omega_y$, $`\omega_{y-1}`$, $\tau_y$, a release key $rk$ for this chain's left siblings, and two proofs, both with fresh randomness. The proof $\pi_2$ shows Form, with the witness $\kappa(y)$ and not $mk$. The proof $\pi_1$ shows that:

1. the note lies under the root of the note tree, or the input is a dummy;
2. all keys and tags are correctly derived, with a dummy's separators exactly if the input is a dummy, and $\mathrm{Form}^{+}$ holds;
3. for each late leaf $x$, the epoch tree has a gap where the note's tag $\tau_x$ would be;
4. for each other node $I$ of the cover, the full range of entries under $\mathsf{H}(I,\mathrm{Lab})$ has at most $a_0$ entries, for a constant $a_0\ge 0$, and none has the form $(\cdot,x,\tau_x)$ with the note's own tag.

Both statements take $A$, $C$ and $M$ as checked against $pp$. Validators fill in the chain's own values for the left siblings and the cover. Validators and the wallet also compare the $A$ and $C$ of place $\lfloor y/2\rfloor$ with the oracle.

Validators include a version only in its epoch $y$, and check both proofs outside any circuit. They keep a set of window tags for each of the epochs $y$ and $y-1$. They reject the version if $\omega_y$ or $`\omega_{y-1}`$ is already in the set of its epoch, or if $\tau_y\in S_y$. Otherwise they insert $\omega_y$ and $\tau_y$.

**Wallets.** A session needs no memory of earlier ones. It starts from the seed, the note's position, $pp$ and a clock that never runs ahead. By Theorem 2(d), a single sibling row for a forged digest can give away $s$, so the wallet checks everything that the service sends, and stops at the first failure.

1. Receive a cover, with $(ch,P,\mathrm{root})$ and certificates. Expand $(O,V,\rho)$, $A$, $C$, $pk$, $B$ and the reference string of $\pi_2$ from the oracle, since a service that chose that string could forge $\pi_2$. Check the $M_I$ that are needed against $pp$, and verify everything received.
2. For each replaced node in the lane of $y$, fetch $ch$, $P$ and $X^0$, and check the inner relation of a clean tree, with the digests that the session uses for its children.
3. Go through the cover with one round per probe, starting from the node that ends latest. At a node with a table, send $\mathsf{H}(I,\mathrm{Lab})$ and check the range returned. At a late leaf, send $\tau_x$ and check the gap, and in the lane of $y$ also check the leaf relation.
4. Make the version, verify its $\pi_1$, and output it.

Large tables take time to build. The next lemma gives a builder as long again as the node took to fill, at the price of at most doubling the bound on probes.

**Lemma 5 (covers).** The cover of epoch $y$ partitions $[0,y-2]$, and has at most $2J$ nodes if no table is missing. Suppose instead that each level-$`j`$ table with last place $x$ is registered in time for all places $e\ge x+2^j$. Then no leaf is late, the cover has at most $4J-2$ nodes, and at most $J$ nodes per lane are replaced.

*Proof.* For $`z\in\{y,y-1\}`$, the left siblings of $z$ partition the earlier epochs of its parity, with at most one node per level.

Let tables arrive exactly at the bound, since earlier tables only coarsen the cover, and consider one lane at place $e$. The last places of level-$`j`$ nodes are $2^j$ apart. So at most one has $`x<e<x+2^j`$ and awaits its table, and none does for $j=0$. A cover node of level $j$ is therefore either the left sibling $[c,c+2^j)$, or a child of the one replaced node of level $j+1$. If that left sibling exists, the level-$`(j+1)`$ node in question ends at $c-1$. It lacks its table exactly if $`e<c-1+2^{j+1}`$, which is exactly when the left sibling is replaced too. So each level has at most two nodes, and level $J-1$ at most one. ∎

### 5.2 The privacy game and the main theorem

Healing is a guessing game. The adversary watches two notes for as long as it likes, sees any number of their versions dropped, and is then shown one more version. It has to say which note made it.

The adversary runs all miners, builders, payers and other owners. There are two distinct honest notes, 0 and 1, whose owners are never corrupted. As payer and miner, the adversary may choose their strings $\psi$, values and positions, each once, before the note's first session. Timing and network data are outside the game. More notes and more challenges are treated after the proof.

1. At any time the adversary may start a session of any honest note, for any epoch and any payment. It plays the service, with arbitrary data under the true $pp$, and supplies the Merkle path of $cm$. It sees every probe, knowing which note sent it, and receives the version.
2. In the *challenge*, both notes run a session for one epoch $`y^{*}`$ on the same public data. If both succeed, the adversary receives the version of note $b$, for a random bit $b$.
3. It ends with a guess $b'$, and its advantage is $|\Pr[b'=b]-1/2|$.

Three restrictions exclude the ways of winning that the scheme does not try to stop.

- *Distance.* Neither note ever outputs another version within one epoch of $`y^{*}`$. Two such versions of one note would share a window tag.
- *Late leaves.* Neither note ever sends its tag $`\tau_{y^{*}}`$ at a late leaf.
- *Refusal.* After the challenge, both notes refuse, before any probe, a cover whose content holds the challenge's filing tag in $`S_{y^{*}}`$. On a valid chain this means that the challenge was included, so that one of the two wallets would find its note spent.

The game enforces the first two by refusing a challenge, and later any session of either note, that could break them. A session for epoch $y$ sends only tags of epochs up to $y-2$. So if its clock never runs ahead, a wallet cannot send $`\tau_{y^{*}}`$ at a late leaf before epoch $`y^{*}+2`$, by which time a version for $`y^{*}`$ can no longer be included. It needs no memory to ensure this.

Let $Q_L$ be the number of probes, $N_c$ the number of tags in all contents, and $N_t$ a bound on the expected size of a table that is probed. With short lists (Lemma 4), a table has one entry per tag. An *own tag* of a note is its filing tag for some epoch, listed under that same epoch. Each $`\varepsilon_{cr}`$ is taken for a finder that also runs the honest parties and the extractors. The errors of simulating the two wallets add up to

```math
\varepsilon_{sim}=\varepsilon_{zk}+\varepsilon_{nizk}+4\varepsilon_{prf}+\varepsilon_{cert}+2\varepsilon_{cr}+\varepsilon_{se}+2Q_H2^{-\lambda}+4\varepsilon_{PR}.
```

**Theorem 3 (the ledger).**

- (a) *Safety.* Even if the service and all builders are malicious, two versions of a note are included on one chain with probability at most $`\varepsilon_{ext}+\varepsilon_{cert}+\varepsilon_{cr}`$.
- (b) *No blocking.* Call a note *untouched* if the chain includes no version of it that its owner signed. Even against a holder of $mk$, the event that a note is untouched and yet a set, epoch tree or table holds an own tag, or an epoch $y$ holds its window tag $\omega_y$, has probability at most $`\delta_0=\varepsilon_{ext}+\varepsilon_{cert}+\varepsilon_{cr}+\varepsilon_{auth}`$. Against parties without $mk$, the event that the note is untouched and a session on honest data fails has probability at most $`\delta_0+\varepsilon_{sim}+\varepsilon_{cr}+Q_LN_t2^{-\ell}`$.
- (c) *Healing.* The advantage in the game is at most $`\varepsilon_{sim}+2N_c2^{-\ell}`$.
- (d) *Cost.* Let tables keep to the schedule of Lemma 5. Then a version, the wallet's work and all its exclusion reads are $\tilde{O}(1)$. A session makes at most $2J$ probes, or $4J-2$ with lag, and fetches as many digests and certificates, at most $J$ triples $(ch,P,X^0)$, $J$ program commitments, and the $A$ and $C$ of one place, with their Merkle paths. All third-party work, proofs included, averages $\tilde{O}(n)$ per epoch, plus $\tilde{O}(1)$ for each session or version that is not included, except with the error of Lemma 4. The validators' worst epoch costs $\tilde{O}(n+T)$. Setup is deterministic and costs $\tilde{O}(T)$.

Lemma 4 serves only to bound the size of the tables. It does not bound the expectation $N_t$, since one long list can have $2^w$ elements. But if we set aside the runs with a long list, the last term of (b) becomes $Q_LN2^{-\ell}$ plus the error of Lemma 4. With the generic $`\varepsilon_{cr}=t^22^{-\ell}`$ for $t$ evaluations of $\mathsf{H}$, that error is vacuous once $Q_Ht^2$ reaches $2^{\ell}$, at total work of about $2^{\ell/3}$.

*Proof of (a).* Extract the witnesses, and exclude collisions. The note fixes $nk$ and $\psi$, and with its position $mk$ and all its tags. Let two versions be included, the first in epoch $y_1$ and the second in $y_2\ge y_1$. If $y_1\ge y_2-1$, the second shows $`\omega_{y_1}`$ and is rejected. Otherwise $y_1$ lies in a node of the cover of $y_2$, by Lemma 5. If that node is a late leaf, its epoch tree holds $`\tau_{y_1}`$, and there is no gap to show.

If the node $I$ has a table, the content of its certificate is the chain's, because validators computed $ch_I$ themselves. Its $A$, $C$ and $M$ are checked against the same $pp$ as those in the versions' statements, so they agree even if $pp$ is a false root, as long as its parameters meet the conditions of Section 4. The first version's $\pi_1$ gives Form against the left siblings of this record. By Theorem 2(a), the table then has the entry $`(\mathsf{H}(I,\mathrm{Lab}),x,\tau_{y_1})`$, where $x$ is the place of $y_1$. So the second $\pi_1$ has no witness.

*Proof of (c).* We want to reach Game PR, which answers only for clean trees. But the service may present a certified chain that holds one of the wallet's tags, copied from a dropped version. Step G3 shows that the wallet's label can then be computed from that chain, and that the wallet stops. This is what $\pi_2$ is for. Without it, our scheme would let the service file the copied tag with a useless release key. The probe would miss, and the wallet would give out the sibling row of Theorem 2(d).

*G1.* Simulate $\pi_1$ and the rest of each honest version, at a cost of $`\varepsilon_{zk}`$. Plant a reference string and simulate every honest $\pi_2$, at a cost of $`\varepsilon_{nizk}`$.

*G2.* Make $`F_{nk}`$ random for both owners, and then $`F_{mk}`$ for both notes, at a cost of $`4\varepsilon_{prf}`$. The four lane keys and all window tags can now be drawn at the start.

*G3.* Extract the content of each accepted certificate. End the game with a random guess if a content is invalid, or if the contents, the paths served and the true matrices show a collision in $\mathsf{H}$. This costs $`\varepsilon_{cert}+\varepsilon_{cr}`$. If the content of a node holds an own tag, first at place $x$, let the wallet use the rounded center of the release key filed there in place of Lab, and end the session.

Consider the first node at which this differs from G2, which a reduction that knows the lane keys can find. The $\pi_2$ of that release key is either a simulated proof of an honest wallet's true statement, or one from which we extract, except with probability $`\varepsilon_{se}`$. Either way Form holds for a known key $\kappa'$. It gives the same tag as the lane key $\kappa$, so $\kappa'\ne\kappa$ would be a collision, which costs $`\varepsilon_{cr}`$. Now Theorem 2(a) applies, whatever the matrices $O$ inside the node are. The entry is therefore in the table, and the session ends in G2 as well. Lab equals the rounded center unless a fresh $\rho$ makes a coordinate near, which costs $Q_H2^{-\lambda}$ per note, since a query names its lane. At all other nodes no entry has an own tag, so the wallet checks only paths and counts.

*G4.* Lab is now called only on contents without own tags, and these contain clean trees. A version is output only if each left sibling is such a node, a late leaf whose leaf relation was checked, or a replaced node whose inner relations were checked down to these. So every call of Anc has a clean tree too. Each lane key is thus used only through the oracles of Game PR, and we apply Theorem 2(b) four times.

*G5.* End the game with a random guess if a content holds an own tag of either note that has not yet been shown. Such tags are uniform, so this costs $2N_c2^{-\ell}$.

In G5, swap between the two notes the tags $`\omega_{y^{*}}`$, $`\omega_{y^{*}-1}`$ and $`\tau_{y^{*}}`$, and the random strings that answer Stat and Anc for $`y^{*}`$. By the restrictions, these are read only in the challenge, in the refusal and in the test of G5, which is symmetric in the notes. The swap preserves the view up to the challenge. So it is a measure-preserving involution that maps the run with $b$ to the run with $1-b$.

*Proof of (b).* On a valid chain, such a filing tag or window tag comes from an included version. Unless there is a collision, its extracted keys are the note's, with the domain separators of a real input. Then $mk$ agrees, and so does $(nk,\psi,cm,pos)$, and the version is a valid version of this note. The tags in a table all lie in the sets.

On honest data all relations hold, so a session can fail only if a content without own tags has an entry under the wallet's probe. This event can be observed in each of the games above. In G4, the label for an input is drawn once the first content for that input is fixed. Later contents are equal to it, and the table is a function of the content and $(V,\rho)$. So the table lists the label with probability at most $N_t2^{-\ell}$, and any other match is a collision.

*Proof of (d).* The sizes follow from Theorem 2(c), and the public inputs of the proofs are $\tilde{O}(1)$. A level-$`j`$ node closes once in $2^j$ places. Its data cost $\tilde{O}(2^j)$, its content hash $\tilde{O}(1)$ more, and both are needed by the next place. Its certificate redoes $2^j$ leaves, the openings of all inner nodes and $j$ steps for each release key. That is $\tilde{O}(n2^j)$, spread over $2^j$ places. Setup computes $2^{J-j}$ program commitments at level $j$. ∎

**More notes and challenges.** The bound of (c) stands if the two owners hold and spend other notes. Step G1 simulates those versions too, and after G2 their keys $mk$ are independent of the two notes' keys. If the adversary picks the pair at the challenge from $Q_n$ honest notes, take G2 to G5 for all of them, which multiplies the bound by at most $Q_n/2$. The pair is then fixed by the view up to the challenge, which the swap preserves. If the adversary may also corrupt owners outside the pair as it goes, we guess the pair instead, and lose a factor $\binom{Q_n}{2}$.

Several challenges on one pair with the same bit $b$ cost nothing more, if each is under the three restrictions and counts as a version of both notes. Their epochs are then at least two apart, so their strings are distinct, and we swap them all.

**Why the randomness is fixed.** The proof used only Form, yet $\pi_1$ shows the stronger $\mathrm{Form}^{+}$. The reason is that one seed may be loaded into several implementations of the wallet. In the game, a release key is a function of $(\kappa,pp,e)$ and of the $(l,ch,P)$ of the left siblings. Two implementations that drew their randomness differently would seal twice on one index $(e,j)$, which Theorem 1(b) and step H4 do not cover. With $\mathrm{Form}^{+}$, any implementation that verifies $\pi_1$ before it outputs a version gives exactly the answers of Game PR, except with error $`\varepsilon_{ext}`$. Other samplers mean another $pp$, and so independent lane keys in G2. This costs $\tilde{O}(1)$, and protects only versions: it does not cover the probes of an implementation that computes Lab wrongly.

**What the theorem leaves out.** The game tells the service which note sends each probe, because the service can link probes in any case. A label repeats for as long as its node stays in the cover, so the service can recognize a note's sessions, and refuse them. If a restored wallet asks about a note that is already spent, its label or tag points to the included version, so [reads do not stay safe after a restore](../../goals.md#r44). A service that declares leaves late sees the filing tags of those epochs. It can then link their dropped versions to the session, and it makes the reads linear.

The game also hands the wallet the true $pp$. A false root gives an independent lane key, but Theorem 2(d) may reveal that key's $s$, and then the versions made under the false root can be linked. Anyone can recompute $pp$ in time $\tilde{O}(T)$, so the setup has no secret, but a light wallet takes the root as a constant. Could it check the root with much less work? Proposition 1 and Theorem 5 each avoid the constant, at a price.

Finally, we cannot exclude that a holder of $mk$ pays to put more than $a_0$ entries under one of the note's labels. The note would then need a larger $a_0$, or reads of epoch trees that are linear in its age.

### 5.3 Extensions

**Eras.** One pair of trees has a fixed horizon, needs its whole setup at the start, and keeps every version until the top table is built. So cut time into *eras*, each with trees of its own. Fix $J$. An era of *height* $i\le J$ has $2^{i+1}$ epochs and its own $pp$, which also hashes its first epoch. Heights never decrease from one era to the next, and eras may share matrices. Parameters change only between eras, and a label uses the $pp$ and the lane key of its node. For each $`z\in\{y,y-1\}`$, the cover of $y$ also starts from the root, in the lane of $z$, of every era before that of $z$.

Count places from the start of the chain, so that the schedule of Lemma 5 also applies to the root of an era that has ended. Since a cover may now be long, validators hash it once per epoch, with the $(pp,ch,P,V,\rho,\mathrm{root})$ of each node. A late leaf is marked as late, and its root is that of its epoch tree. The proof $\pi_1$ takes that hash as its public input, and opens it.

**Proposition 1 (eras).** Parts (a) to (c) of Theorem 3 hold with $`4\varepsilon_{PR}`$ multiplied by the number of eras. Against false chains the wallet needs the true $pp$ of every era, which for height $i$ can be recomputed in time $\tilde{O}(2^i)$. Let tables keep to the schedule of Lemma 5. Then a session in an era of height $i$, after $E$ earlier eras, makes at most $6i+2E$ probes, a version has $\tilde{O}(1)$ bits, and the following hold, except with the error of Lemma 4.

- With one era of each height $1,2,\ldots,J$, setup grows only with the time elapsed, so the horizon of $2^{J+2}-4$ epochs can be out of reach. A session at time $T'$ makes $O(\log T')$ probes.
- Let $\iota=\tilde{O}(1)$ bound the bits that an open era keeps per entry, counting the data of the entry's epoch, and let $\ell\ge J$. With $\iota$ eras of each height, a session makes $O(\iota J)$ probes, and for steady $n$ all the state kept for exclusion at time $T'$ is $O(\ell nT')+\tilde{O}(n)$ bits.
- With $2^i$ eras of each height $i$, sharing matrices, the wallet can recompute every parameter root. At time $T'$, probes, wallet work and setup are $\tilde{O}(\sqrt{T'})$, the validators' worst epoch costs $\tilde{O}(n+\sqrt{T'})$, and serving the probes costs $\tilde{O}(n\sqrt{T'})$ per epoch.

In the first two schedules, if eras of one height share their matrices, a light wallet takes one root per height as a constant. The third needs none.

*Proof.* *Security.* In each lane, the roots of the earlier eras and the left siblings in the current one partition the earlier places, and replacing a node by its children keeps this. So the cover still partitions $[0,y-2]$. The noise at the root of an era is within $\eta$, since $i\le J$, and window tags do not depend on $pp$. The proofs of (a) and (b) use nothing else about the cover, once a collision in its hash is excluded.

For (c), each note has two lane keys per era. Eras have different $pp$, so in G2 all these keys are independent. A release key uses left siblings of its own era only, and a label uses the key of its node's era. So G3 to G5 go through node by node, and in G4 we apply Theorem 2(b) once per key. That hybrid argument allows shared matrices, because the ideal world of Game PR programs nothing.

*Probes.* An era of height $i'$ has its root tables $2^{i'}$ places after it ends, and the next era is at least that long. So only the era just before the current one can lack a table. By the count in Lemma 5, at most one of its nodes per level and lane awaits its table, so it adds at most $i+1$ nodes per lane. Every other era adds one node per lane, and the current one at most $2i-1$. The total is at most $2(2i-1)+2(i+1)+2E$.

*State and work.* An era is open until its two root tables are registered, so at most two are open. A closed era needs only those tables, at $O(\ell)$ bits per entry when lists are short, and $\tilde{O}(1)$ bits of data. In the second schedule an era of height $i$ starts at a time $T'\ge\iota(2^{i+1}-4)$, so it has at most $T'/\iota+4$ epochs, and the open eras hold at most $`2(T'/\iota+4)\,n\iota`$ bits. In the third schedule, height $i\ge 2$ starts after at least $2^{i-1}2^i$ epochs. So $2^i\le\sqrt{2T'}$, and there are fewer than $2^{i+1}$ eras. Validators spend $\tilde{O}(\sqrt{T'})$ per epoch on the hash of the cover and on node data, and $\tilde{O}(1)$ on each version. ∎

**Fresh labels.** A release key yields $[P]$, and the label comes from that and $(V,\rho)$. So builders can move every entry to a new label, with no help from the spenders, and probes can heal too.

Divide time into periods of $h\le T$ epochs. Keep $O$ as it is, and draw $(V,\rho)$ from a second oracle that also takes the period. Keep all included versions. A table serves the cover of $y$ only if it was built for the period of $y$, and the wallet accepts no other. The values $(V,\rho)$ of a later period can be computed ahead, so let builders register each table by the start of its period, or on the schedule of Lemma 5 if that is later.

To test the probes, change the challenge of Section 5.2. The adversary supplies valid paths for both notes, and only note $b$ runs the session. The adversary sees its probes, and its version if there is one. Neither note ever has another session for an epoch of that period, and the challenge is refused if a leaf of its cover is late or a content holds a filing tag that either note has shown.

**Proposition 2 (probes that heal).** Theorem 3 holds for this ledger, with third-party work of $\tilde{O}(n+N/h)$ per epoch. Its part (c) holds for the changed challenge too.

*Proof.* Theorem 2(a) holds for any $(V,\rho)$, and a cover uses registered tables only, so (a) and (b) are unchanged. Steps H3 and H4 use one $(V,\rho)$ for each input of Lab, which now names the period, so Theorem 2(b) and games G1 to G5 are unchanged too. A node has a table at least whenever Lemma 5 asks for one, which keeps the bounds on probes. In one period the certificates of each level cover at most $N$ entries, so rebuilding them costs $\tilde{O}(N)$, or $\tilde{O}(N/h)$ per epoch.

In the changed challenge, no content holds an own tag of either note unless G5 ends the game. So each probe hashes a uniform label, on an input that names the period and is read in no other session. Whether a version follows depends on the note only through these labels. Add them to the strings that G5 swaps. ∎

A probe that finds the note's own spend does not heal. Nor does a tag sent at a late leaf, so the wallet must wait until no leaf is late.

**Hidden probes.** *Private information retrieval* reads an entry of a table without showing which. It is *doubly efficient* if, after preprocessing, the server too does only polylogarithmic work per query. [Lin, Mook and Wichs](https://eprint.iacr.org/2022/1703) build this from Ring-LWE with quasi-polynomial approximation factors (their Theorem 4.4 and the remark after it). Our subexponential statements take that premise against classical attackers, since against quantum ones we take it [only below quasi-polynomial time](../../conventions.md#block-sizes). We use their passive form, in which a query is just a list of cells to return. Preprocessing is deterministic, needs no key, and takes time $\tilde{O}(N^{1+\epsilon'})$ for any constant $\epsilon'>0$. Retrieval is perfectly correct, and a query hides its index with error $`\varepsilon_{pir}`$.

Give the certificate a sixth step, which preprocesses the table and outputs a Merkle root of the result. The wallet waits while a leaf is late, and reads every node of the cover with a fixed number of queries, first for a binary search and then for the paths. It reads the whole cover even if it meets its own spend, and acts on the entries found only at the end. It checks the Merkle path of every cell returned, and aborts if one fails.

**Proposition 3 (hidden probes).** For $Q_p$ queries in all, the service can tell its view of the sessions' reads from one computed without the note with advantage at most $`Q_p\varepsilon_{pir}+\varepsilon_{cert}+\varepsilon_{cr}`$. Whether a version follows depends on the note only through the entries under its labels. Theorem 3 holds for this wallet, with third-party work of $\tilde{O}(nN^{\epsilon'})$ per epoch and tables of $\tilde{O}(N^{1+\epsilon'})$ bits. The second claim of its part (b) is for sessions in which no leaf is late.

*Proof.* Extract the contents and exclude collisions, as in G3. Then the cells returned are those of the preprocessed table, so decoding gives the true item. Let the game take that item from the content instead. The decoding keys are now unused, and an abort depends only on the cells asked for and the answers. So we can switch each query's index to 0 in turn. What a session fetches without using its key is the same for all wallets.

The proofs $\pi_1$ and $\pi_2$ are as before, so parts (a) and (b) of Theorem 3 stand. For (c), let the wallet of G3 use the rounded center at every node whose content holds an own tag, finish its reads and output no version. The argument of G3 applies at each such node, and its queries are functions of the labels and the data served. Each level's tables hold at most $N$ entries in all, and are preprocessed once. ∎

The probes of a repeated, cloned or restored wallet now show only the number and times of its sessions, and whether each ends in a version. The price is that it can spend only if some builder is on time. Propositions 2 and 3 both give up the bound on state in Proposition 1. Fetching the path of $cm$ still shows the note. As a sketch, that path could be hidden in the same way, by preprocessing each closed dyadic part of the note tree once and reading all the parts.

## 6. A separable scheme, and ladders from LWE

The tree scheme above needs decomposed LWE, and a parameter root that a light wallet takes on trust. Our second scheme trusts no root, but takes much more third-party work. It can also do without decomposed LWE, if we accept versions of quasi-polynomial size. It is *separable*: a release key depends on the note's key and the epoch, and on nothing else in the ledger.

### Ladders

Decomposed LWE entered at one point. In the row $`\bar{s}^TW_iR_j-[i=j]\,\bar{s}^T\bar{G}`$ the same secret stands in both terms, rather as if it encrypted itself. With two independent secrets there, plain LWE can make the row pseudorandom. Each step of the key equation then leads from one secret to the next, so we need a chain of them, which we call a *ladder*. [Abram, Malavolta and Roy](https://eprint.iacr.org/2025/336) chain keys in a similar way for their adaptive lattice encodings.

The following interface lets us use either version of the key equation. A *bridge* at $(Q,K)$, for a class of functions, samples an upper key $\bar{s}^{\uparrow}$, a lower key $\bar{s}^{\downarrow}$ and a row $z$, with two properties.

- Each $\mathsf{g}$ in the class has public matrices $`M_{\mathsf{g}}`$ and $H_a$ such that, for all keys and all noise within the bounds, $`zH_a=\bar{s}^{\uparrow T}M_{\mathsf{g}}\bar{P}_a-\bar{s}^{\downarrow T}\mathsf{g}(a)+e`$ with $`\Vert e\Vert_{\infty}\le\beta_z\theta^{(d+2)(\delta+5)}`$.
- Given $pk$ and a uniform $U$, the rows $z$ and $`[U]_{\bar{s}^{\downarrow}}`$, with noise at most $\beta_z$, can be told from uniform with advantage at most $`\varepsilon_{br}`$.

Lemmas 1 and 3 give a bridge with $\bar{s}^{\uparrow}=\bar{s}^{\downarrow}$ and $`\varepsilon_{br}=\varepsilon_{dl}`$. A *path bridge* is a weaker object, which serves only the identity for one path of a tree, from the proof of Lemma 3.

**Lemma 6 (ladder).** Take any $Q$, with $m=\bar{n}$ and $\theta=2v$, and let each $R_j$ be $\bar{G}^{-1}$ of a uniform matrix. Let $\mathrm{len}=d2^{\delta+1}$, or $\mathrm{len}=d$ for a path bridge, and draw independent uniform keys $`\bar{s}_0,\ldots,\bar{s}_{\mathrm{len}}`$. For $`o<\mathrm{len}`$, *rung* $o$ consists of the rows

```math
z_{ij}^{(o)}=\bar{s}_{o+1}^TW_iR_j-[i=j]\,\bar{s}_o^T\bar{G}+f,
```

where the entries of each $f$ are uniform in $[-\beta_z,\beta_z)$, and $\beta_z$ is a power of two with $`\beta_z\ge 2^{\lambda}\,\mathrm{len}\cdot 4v^2\bar{n}(\bar{n}+1)\beta`$. With $`\bar{s}^{\uparrow}=\bar{s}_{\mathrm{len}}`$ and $`\bar{s}^{\downarrow}=\bar{s}_0`$, the rungs form a bridge for functions of depth $\delta$ on $d$ bits or, for $\mathrm{len}=d$, a path bridge for trees of depth $d$. In either case

```math
\varepsilon_{br}\le(\mathrm{len}\,(2v+1)+1)\,\varepsilon_{lwe}+2^{-\lambda}
```

for LWE at $(K,Q,\chi)$. Computing $`M_{\mathsf{g}}`$ takes polynomial time, and $H_a$ takes a further factor $\mathrm{len}$.

*Proof.* *The identity.* We repeat the proof of Lemma 3, and count rungs. Let $\hat{z}$ be the rungs without their noise $f$. Write $X\to_b^cX'$ if there are matrices $H^{(0)},\ldots,H^{(c-1)}$, which when stacked have norm at most $b$, such that for every offset $o$

```math
\bar{s}_{o+c}^TX-\bar{s}_o^TX'=\sum_i\hat{z}^{(o+i)}H^{(i)}.
```

These relations compose, adding their $c$ and their $b$, and two with the same $c$ can be added. One step of Lemma 3 holds with $c=1$, since $`\bar{s}_{o+1}^TW_ih=\bar{s}_o^T\bar{G}x_i+\sum_j\hat{z}_{ij}^{(o)}x_j`$. So a path holds with $c=d$.

Make the circuit layered, carrying a wire $f$ up a layer by the product $f\cdot 1$, and the constant by $1\cdot 1$. Suppose that the wires of layer $i$ have $`C_f\bar{P}_a\bar{E}\to_{b_i}^{c_i}f\bar{G}`$, where $c_0=d$ and $b_0$ is as in Lemma 3, so that it also bounds the path of a gate's tree. A product has to descend for its two factors one after the other:

```math
\bar{G}X_{\emptyset}\bar{P}_a\bar{E}\to^d\bar{G}U_fU_{f'}\to^{c_i}f\bar{G}U_{f'}\to^{c_i}ff'\bar{G}.
```

So $`c_{i+1}=2c_i+d`$. A NAND is the difference of two products, and so $`b_{i+1}\le 2b_i(\theta^{d+1}+2)\le b_i\theta^{d+2}`$, which is the bound that Lemma 3 used. We reach $`c_{\delta}=(2^{\delta+1}-1)d`$, and the output takes $d$ more rungs.

*Security.* Replace each noise row $f$ by $`f+e_iR_j+e'_{ij}`$, with $e_i$ and $`e'_{ij}`$ drawn from $\chi$ afresh for each rung. By Lemma 2(e) this costs $2^{-\lambda}$ in all. Now go down from the top rung, whose upper key $`\bar{s}_{o+1}`$ occurs nowhere else. LWE makes the rows $`u_i=\bar{s}_{o+1}^TW_i+e_i`$ uniform.

The rung then consists of rows $`u_iR_j+e'_{ij}`$, shifted by known amounts. These are LWE samples on binary matrices, which [Boneh, Lewi, Montgomery and Raghunathan](https://eprint.iacr.org/2015/220) show to be as hard as ordinary ones (their Theorem 4.3). For each $i$ in turn, take an instance $`(A_j,s^{\prime T}A_j+e'_j)`$, put $R_j=\bar{G}^{-1}(A_j)$, and add $u'R_j$ for a uniform $u'$. The result is $`u_iR_j+e'_{ij}`$ with the uniform row $u_i=s^{\prime T}\bar{G}+u'$. So the rung becomes uniform, and $`\bar{s}_o`$ is left only in the rung below. A last use of LWE deals with $`[U]_{\bar{s}_0}`$. ∎

The ladder doubles with each level of depth, so it cannot serve the tree scheme. The programs of Section 4 have depth $\Omega(J\log\gamma)$, which would take more than $T$ rungs. We need labels that use the bridge for one shallow function, and leave all deep computation to a tool in which depth only lengthens the modulus.

### Encodings

That tool is a standard one. It hides an input $x$, and lets anyone turn it into an LWE sample that is shifted by $\varphi(x)$, for a circuit $\varphi$ of their choice. It runs the homomorphic encryption of [Gentry, Sahai and Waters](https://eprint.iacr.org/2013/340) inside the attribute encodings of [Boneh et al.](https://eprint.iacr.org/2014/356), with one secret for both, a technique due to [Brakerski, Tsabary, Vaikuntanathan and Wee](https://eprint.iacr.org/2017/795). [Quach, Wee and Wichs](https://eprint.iacr.org/2018/409) apply it to laconic function evaluation, and [Abram, Malavolta and Roy](https://eprint.iacr.org/2026/741) use related encodings for the shift-hiding functions that [Peikert and Shiehian](https://eprint.iacr.org/2017/1094) introduced.

**Lemma 7 (encodings).** There are an algorithm $\mathrm{Encode}(s,x)$ over public uniform matrices, a public algorithm $\mathrm{Ev}$ and public matrices $`A_{\varphi}`$ as follows. For $`\varphi(x)\in\mathbb{Z}_q^c`$ of depth $\delta\ge 1$, and all randomness whose noise is at most $\beta$,

```math
\mathrm{Ev}(\mathrm{Encode}(s,x),\varphi)=[A_{\varphi}]_s+\varphi(x)
```

with noise $`\beta\,(2\gamma+1)^{O(\delta\log\gamma)}`$, in time $`|\varphi|\,\mathrm{poly}(\gamma)`$ and depth $O(\delta\log^2\gamma)$. If $x$ is independent of the matrices, then the matrices and the encoding are an efficient function of $x$ and of $`(U,[U]_s)`$ for uniform $U$, and they are uniform when the samples are.

*Proof.* Let $G^{+}$ be the gadget matrix of dimension $k+1$, and $s^{+}=(-s,1)$. Encrypt each bit as $`\Psi_i=\binom{B_i}{[B_i]_s}+x_iG^{+}`$, where the uniform $B_i$ is part of the randomness and is not published. Then $s^{+T}\Psi_i=x_is^{+T}G^{+}+e$. The encoding consists of $\Psi$, and of $`[A_j-\psi_jG]_s`$ for each bit $\psi_j$ of $\Psi$.

On ciphertexts, $G^{+}-\Psi_1(G^{+})^{-1}(\Psi_2)$ computes a NAND and multiplies the noise by at most $2\gamma+1$. For an output $\sum 2^if_i$, add up the columns of the $`\Psi_{f_i}`$ in which $G^{+}$ has $2^i$ in its last row. The sum $(\bar{c},\underline{c})$ satisfies $\underline{c}-s^T\bar{c}=\varphi(x)+e$, and the bits of $\bar{c}$ have depth $O(\delta\log\gamma)$ in the $\psi_j$. Now compute those bits on the samples. The identity

```math
[A_1-\psi_1G]G^{-1}(A_2)+\psi_1[A_2-\psi_2G]=[A_1G^{-1}(A_2)-\psi_1\psi_2G]
```

gives a NAND with the matrix $G-A_1G^{-1}(A_2)$, and multiplies the noise by $\gamma+1$. Adding one column for each bit gives $[a-\bar{c}]$ for a public column $a$, and adding $\underline{c}$ decrypts. For the last claim, put $U=(B,A')$ and $`A_j=A'_j+\psi_jG`$. ∎

### Labels in three layers

Suppose that the wallet could publish an encoding $\mathcal{K}$, under $s$, of the key that makes its tags. A builder would run on it a circuit that searches the content $x$ of a node for those tags, and outputs zero if it finds one and a pseudorandom mask if not. The result would be a sample $`[C_x]_s`$ for an included spend and a masked one otherwise, and the rounded sample would be a fine label. This is the *inner* layer.

But $\mathcal{K}$ is the same in every attempt. So in the *middle* layer each release key encodes $\mathcal{K}$ once more, under a fresh secret $t$, and the builder runs the first evaluation inside the second. Its result now comes out under a further mask $`t^TA'_x`$.

The *outer* layer removes that mask as the switch of Section 3 did, and has the same leftover term $\bar{s}^TM\bar{P}$. To cancel it we need an encryption under $s$ of the bits of $\bar{s}^TM$. The inner circuit can supply nearly that. When it finds the tag of epoch $e$ it outputs, in place of zero, the bits of a pseudorandom row $\vartheta_e$, and the release key shows the difference $\bar{s}^TM-\vartheta_e$. All those bits make $`A'_x`$ too long to be the input of the switch. So we hash it to a short $h$ with the tree of Lemma 3, and use a path bridge to trade the mask for one that depends on $h$ alone. The switch then needs only one fixed, shallow function of $h$.

In detail, the inner layer has parameters $(q,k)$, with $q=p\Delta$ a power of two. The middle layer has $(q',k')$, primed letters and a path bridge, and the outer layer has $(Q,K)$ and a bridge. From a key $\kappa_0$, the function $`F_{\kappa_0}`$ gives $s$, a key $\kappa$, the randomness of $\mathcal{K}=\mathrm{Encode}(s,\kappa)$, and that of each release key. Put $`\tau_e=F_{\kappa}(0,e)`$, and let $`\vartheta_e\in\mathbb{Z}_Q^v`$ be $`F_{\kappa}(1,e)`$, reduced modulo $Q$ with bias $2^{-\lambda}$. An *input* $x$ names a node and holds its sets $S_e$ and other data, with Merkle root $ch$. It *selects* the least $e$ with $\tau_e\in S_e$, or nothing if there is none.

- *Inner layer.* The circuit $`\varphi_x(\kappa)\in\mathbb{Z}_q^{\Omega+w}`$ outputs $`(\mathrm{bits}(\vartheta_e)\otimes g,\,0)`$ if $x$ selects $e$, and $`(0,\,F_{\kappa}(2,ch))`$ if it selects nothing. With $`C_x=A_{\varphi_x}`$, let $`ks_x=\mathrm{Ev}(\mathcal{K},\varphi_x)=[C_x]_s+\varphi_x(\kappa)`$, which has noise $\nu_1$.
- *Middle layer.* The circuit $\psi_x(\mathcal{K})$ outputs the integer row nearest to $`(q'/q)\,ks_x`$, and its matrix is $`A'_x`$. Take the tree of depth $d'=\lceil\log(\Omega+w)\rceil$ whose leaf $i$ holds, in its first column, $G^{\prime-1}$ of column $i$ of $`A'_x`$. Its root is $h^T\otimes\mathrm{Id}$, and we read $h\bmod q'$ as $d=m'\lceil\log q'\rceil$ bits. Column $i$ of the matrix $\Phi(h)$ is the first column of $`G'(h^T\otimes\mathrm{Id})P'_i`$.
- *Outer layer.* Let $`\Pi=\binom{\Pi_h}{\mathrm{Id}_w}`$, with $\Pi_h$ as in Section 3 and $w'=w$. Put $Y(h)=G^{\prime-1}(\Phi(h)\Pi)$ and $\mathsf{g}(h)=(BY(h)\mid 0)$. Its program commitment $M$ serves every node.

The *label matrix* is $\Lambda_x=C_x\Pi$. With $\rho=\mathrm{RO}(pp,ch,\Lambda_x)$, the label is $`\mathrm{Lab}(x)=\lfloor s^T\Lambda_x+\rho\rfloor_{\Delta}`$.

For the release key at $e$, the wallet draws a path bridge $(t^{\uparrow},t^{\downarrow},z')$ and a bridge $(\bar{s}^{\uparrow},\bar{s}^{\downarrow},z)$, and lets $u$ be the integer row nearest to $`(Q/q')\,t^{\uparrow T}G'`$. It shows $z'$, $z$ and

```math
ec=\mathrm{Encode}(t^{\downarrow},\mathcal{K}),\qquad\hat{y}=[B]_{\bar{s}^{\downarrow}}+u,\qquad dl=\bar{s}^{\uparrow T}M-\vartheta_e.
```

Here Form says that $s$, $\kappa$, $\tau_e$ and $\vartheta_e$ are derived from $\kappa_0$, and that $\mathcal{K}$ and the release key are made in this way from some randomness, with all noise within its bounds. $\mathrm{Form}^{+}$ adds that the randomness comes from $`F_{\kappa_0}`$, through the circuits in $pp$. We need it because a second release key at $e$, with other randomness, would reuse the mask $\vartheta_e$.

With the openings $H'$ of the paths and $H_h$ of $M$, the builder computes

```math
a_x=\mathrm{Ev}(ec,\psi_x)+z'H'=[\Phi(h)]_{t^{\uparrow}}+\psi_x(\mathcal{K}),\qquad a'=zH_h+\hat{y}Y-dl\,\bar{P}_h,
```

where $a_x$ has noise $\nu_2$. Let $\mathrm{out}$ be the integer row nearest to $`q\,(a_x\Pi/q'-a'/Q)`$. The center is $\mathrm{out}+\rho$. With $\bar{h}$ the bound on $|H_h|$, and $\eta=(\nu_1+1)(\Omega+1)+3$, we require

```math
q'/q\ge(\nu_2+1)(\Omega+1),\qquad Q/q\ge\beta_z\bar{h}+(\beta_z+1)\gamma',\qquad\Delta\ge 2^{\lambda+1}w\eta.
```

**Theorem 4 (separable labels).**

- (a) *Release.* If the release key at $e$ satisfies Form and $x$ selects $e$, then its center is $`[\Lambda_x]_s+\rho`$ with noise $\eta$, and so $\mathrm{Lab}(x)$ is in its list.
- (b) *Pseudorandomness.* Let an adversary ask for tags and release keys at $Q_e$ places, and for Lab on any input $x$ over those places that it supplies. In the ideal world, the tags, the release keys (asked for or not) and the labels of inputs that select nothing are independent and uniform, and are repeated on the same input. Any other label is the rounded center of the release key selected. Take $`\varepsilon_{br}`$ for the outer bridge with $U=B$, and $`\varepsilon'_{br}`$ for the path bridge with the $U$ that Lemma 7 needs to encode $\mathcal{K}$. With ladders, let the moduli be powers of two. The advantage is $`\varepsilon_S\le 2\varepsilon_{prf}+\varepsilon_{cr}+\varepsilon_{lwe}+Q_e(\varepsilon_{br}+\varepsilon'_{br}+2^{-\lambda})+Q_H2^{-\lambda}`$.
- (c) *Size.* For a parameter $\mathsf{b}$, let $\lambda,\ell,\log|x|\le\mathrm{poly}(\mathsf{b})$, and let the dimensions follow the regime of Section 1. Then all public matrices, $M$, $\Lambda_x$ and Lab are $\mathrm{poly}(\mathsf{b})$. Release keys and openings have size $`\mu_{\mathsf{b}}=\mathrm{poly}(\mathsf{b})`$ under decomposed LWE, with $q'$ and $Q$ prime, and $`\mu_{\mathsf{b}}=\mathsf{b}^{O(\log\mathsf{b})}`$ with ladders. One center costs $`|x|\,\mathrm{poly}(\mathsf{b})+\mathrm{poly}(\mu_{\mathsf{b}})`$.

*Proof.* (a) Divide each layer by its modulus, and work modulo 1. By the bridge, $a'$ is $`\vartheta_e\bar{P}_h+uY`$ plus noise. So, each up to an error of $1/q$,

```math
a'/Q=t^{\uparrow T}\Phi\Pi/q'+\vartheta_e\bar{P}_h/Q,\qquad a_x\Pi/q'=t^{\uparrow T}\Phi\Pi/q'+ks_x\Pi/q.
```

Since $x$ selects $e$, we also have $`ks_x\Pi=s^T\Lambda_x+q\vartheta_e\bar{P}_h/Q`$, up to $\nu_1(\Omega+1)+vL/2$. Both masks cancel, and $`\mathrm{out}=[\Lambda_x]_s`$ with noise $\eta$.

(b) Make $`F_{\kappa_0}`$ random, and stop if two inputs share $ch$. Compute each label from the center of the selected release key or, if there is none, from $`ks_x\Pi-F_{\kappa}(2,ch)+\rho=[\Lambda_x]+\rho`$. Since $\rho$ is fresh, this costs $Q_H2^{-\lambda}$. Now $s$ occurs only in $\mathcal{K}$, which LWE and Lemma 7 make uniform.

Next make $`F_{\kappa}`$ random. The tags and the labels of inputs that select nothing become uniform, and so does each $dl$, since $\vartheta_e$ is used nowhere else. Then take one release key at a time. The outer bridge, with $U=B$, makes $(z,\hat{y})$ uniform, which removes $u$. The path bridge and Lemma 7, on the input $\mathcal{K}$ drawn first, then make $(z',ec)$ uniform.

(c) The definitions can be computed in the order $`x,C_x,A'_x,h,\Pi,Y`$, and $\mathsf{g}$ holds only public matrices. The circuit $\varphi_x$ has depth $\mathrm{poly}(\ell)+O(\log|x|+\log\Omega)$. Let $L=\mathsf{b}^c$, so that $\log\Omega=O(c\log\mathsf{b})$ if $\log q\le L$. The inner and middle moduli depend on $\Omega$ only through $\log\Omega$, so $\log q,\log q',d\le(\mathsf{b}c)^{c_0}$ with $c_0$ independent of $c$. The depth of $\mathsf{g}$ is

```math
\delta=O(\log d\log(vL)+\log d'\log v'+\log\Omega)=O(\log^2\mathsf{b}),
```

and $\log\beta_z\le\lambda+O(\log^2\mathsf{b})$. So the condition on $Q$ holds for $c>c_0$ and large $\mathsf{b}$, and $\mathrm{len}=d2^{\delta+1}=\mathsf{b}^{O(\log\mathsf{b})}$. ∎

### The ledger

The ledger is that of Section 5.1 with several parts taken out. There are no lanes, sibling rows, node data or $\pi_2$. There is one tree on the epochs, and the cover of $y$ starts from the left siblings of $y-1$. The key is $`\kappa_0=F_{mk}(\mathrm{lane},net,pp)`$, which keeps the separator so that a dummy can replace it. As before, $p^w=2^{\ell}$. The root $pp$ hashes only the seeds, sampler circuits and parameters. These fix $M$, which the wallet recomputes, so it takes nothing about $pp$ on trust.

Validators compute only the epoch trees and content hashes. The input $x$ of a node is its content, which includes the node's name, so that $ch$ binds the name too. A certificate has all public matrices, $M$, $ch$, $\Lambda$, $\rho$ and the table's root as public input. To check it, validators and wallets take the matrices and $M$ that $pp$ fixes and $\rho=\mathrm{RO}(pp,ch,\Lambda)$ from the oracle, and validators use their own $ch$. The computation that it proves checks the content against $ch$, checks that every tag has exactly one included version, and recomputes $\Lambda_x$, the centers and the table. It does not check that release keys are well formed. A version shows $\omega_y$, $`\omega_{y-1}`$, $\tau_y$, the release key at $y$ and $\pi_1$, which has the matrices and $M$ that $pp$ fixes and the $(\Lambda,\rho,\mathrm{root})$ of the cover in its statement (for a late leaf, the root of its epoch tree), and shows the four items listed for it in Section 5.1, with this section's $\mathrm{Form}^{+}$ and Lab. The wallet skips step 2 and the leaf relation.

**Theorem 5 (the separable ledger).** Parts (a) to (c) of Theorem 3 hold with $`\varepsilon_{sim}=\varepsilon_{zk}+4\varepsilon_{prf}+\varepsilon_{cert}+\varepsilon_{cr}+2\varepsilon_S`$, where $\varepsilon_S$ is taken at $Q_e=T$. Let the parameters be as in Theorem 4(c), with $\log N\le\mathrm{poly}(\mathsf{b})$. Then a spend makes at most $\log T$ probes if no table is missing, or twice that with the lag of Lemma 5, and each reads $\mathrm{poly}(\mathsf{b})$ bits. Third-party work averages $`nN\,\mathrm{poly}(\mu_{\mathsf{b}})`$ per epoch, except with the error of Lemma 4.

*Proof.* *Own tags.* Extract the witnesses of the chain's versions, and exclude collisions. Suppose that an included version of epoch $e$ shows the note's tag $\tau_e$. Its witness derives that tag through keys $mk'$, $\kappa_0'$ and $\kappa'$, each an output of $F$ under the one before. Going backward, each of them equals the note's key, with the separators of a real input. So the version is one of this note, and Form holds for the note's $\kappa_0$. The same goes for a window tag. This gives the first claim of (b).

*Safety.* Let versions of the note be included in epochs $y_1\le y_2$. The window and late leaves work as in Theorem 3(a). Otherwise $y_1$ lies in a node of the cover of $y_2$ that has a table, whose content $x$ is the chain's. Let $e\le y_1$ be the epoch that $x$ selects. Its tag comes from a version of the note, so Theorem 4(a) puts $\mathrm{Lab}(x)$ in the list of that release key. The table then has the entry $`(\mathsf{H}(I,\mathrm{Lab}),e,\tau_e)`$, and the second $\pi_1$ has no witness.

*Healing.* Take G1 without $\pi_2$, and G2, after which the two keys $\kappa_0$ and all window tags are drawn at the start. In G3, extract each content, and end the game with a random guess on an invalid content or a collision. This costs $`\varepsilon_{cert}+\varepsilon_{cr}`$. Now every $\Lambda$ that a wallet accepts is $\Lambda_x$ for the extracted $x$. What the wallet sends, and whether it outputs a version, is a function of Lab on these inputs, its tags, its release keys and the data served. So in G4 a reduction asks for all $T$ tags and applies Theorem 4(b) to each key. No clean tree is needed: if a content holds a copied tag, with any release key, the label is the rounded center of the wallet's own release key for that epoch.

In G5, end the game if a content holds an own tag that has not been shown. Until then the view depends on such tags in no way, so this costs $2N_c2^{-\ell}$. An input can select $`y^{*}`$ only if it holds $`\tau_{y^{*}}`$. Before the challenge, and for note $1-b$ after it, that tag has not been shown, and the game ends. For note $b$ after the challenge, the cover is refused. So the release keys of $`y^{*}`$ are read only in the challenge. Swap them between the notes, with $`\omega_{y^{*}}`$, $`\omega_{y^{*}-1}`$ and $`\tau_{y^{*}}`$, and conclude as in Theorem 3(c).

*No blocking.* On honest data without own tags, every input selects nothing. In G4 its label is uniform and independent of the content and $\rho$, which fix the table. The second claim of (b) follows as in Theorem 3.

*Cost.* The count of Lemma 5 for one lane gives the probes. Lemma 4 applies with $\mathrm{out}$, which the content fixes, in place of $\mathbf{p}G^{-1}(V)$. A node of $2^j$ epochs computes $n2^j$ centers, each on an input of $n2^j$ entries, and $\sum_j(T/2^j)(n2^j)^2\le 2n^2T^2$. ∎

## 7. What a lower bound cannot prove

[Our lower bounds on healing](healing-exposed-nullifiers.md) say, roughly, that if nullifiers come from a PRF and heal in $h$ epochs, then a note that is checked alone needs lookups that grow like its age divided by $h$. One might guess that no cryptography does better.

To make that a question, take any ledger in which no third party holds a secret, a spend is one short message, and a note heals in $h$ epochs however often it is dropped. Allow any polynomial amount of preprocessing and storage. Let the service link repeated requests, and [recognize a spend inside the range that it is asked about](../../goals.md#r15). Must a wallet that has only its seed and its note's position make $\mathrm{age}/h$ exclusion reads, up to polylogarithmic factors? Asymptotically, under the following assumptions, it need not.

**Corollary (few reads at any age).** In the random-oracle model, and given the tools of Section 5.1 that each theorem uses, there are such ledgers with $h=2$. Healing is meant as in the game of Section 5.2, and reads are counted with tables on the schedule of Lemma 5.

- (a) Assume LWE and decomposed LWE in the regime of Section 1, and let $T$ be polynomial. Then a session makes $O(\log T)$ probes, and versions and exclusion reads take $\mathrm{poly}(\lambda,\ell,\log N)$ bits, for a polynomial that does not depend on $T$. Theorem 3 gives this for a fixed $T$ with $pp$ as a constant, and Theorem 5 with no such constant.
- (b) Assume that, for some constant $\epsilon>0$, LWE at a ratio $2^{k^{\epsilon}}$ of modulus to noise resists time $2^{k^{\epsilon}}$ with advantage $2^{-k^{\epsilon}}$, and that $F$, $\mathsf{H}$ and the tools are subexponentially secure. Then for $N\le 2^{\mathsf{b}}$ and any constant $c$ there is a ledger that is secure against time $2^{c\mathsf{b}}$, with $\mathrm{poly}(\mathsf{b})$ reads and versions of $\mathsf{b}^{O(\log\mathsf{b})}$ bits. In particular, if we ask only for security against time polynomial in a parameter $\kappa'$, and $N\le\kappa^{\prime\log\kappa'}$, then versions can take $\kappa^{\prime o(1)}$ bits, with reads polylogarithmic in $\kappa'$.

*Proof.* (a) In both theorems the reads are polynomial in $(\lambda,\ell,\log N)$ at every age. (b) In Theorems 4 and 5, use ladders, and take $\lambda$, $\ell$ and the logarithms of all moduli to be at least a large power of $\mathsf{b}$. The loss $Q_e\mathsf{b}^{O(\log\mathsf{b})}$ and all honest work are $2^{O(\mathsf{b})}$. For the last claim put $\mathsf{b}=\log^3\kappa'$, so that versions take $2^{O((\log\log\kappa')^2)}$ bits. ∎

So subexponential LWE answers the question without decomposed LWE, if messages and attackers may both be polynomial in $\kappa'$. That answer comes from rescaling the security parameter: the ledger has about $\mathsf{b}=\log^3\kappa'$ bits of security, and its versions remain quasi-polynomial in $\mathsf{b}$. If a message has to be polynomial in $\log N$ alone, the versions of (b) are too long. Those of (a) are short enough only if $\lambda$ is polynomial in $\log N$, and against attackers who take time polynomial in $N$ its assumptions must then hold subexponentially. Ladders also give nothing under polynomial hardness, or when $T=\mathrm{poly}(\mathsf{b})$. We count only exclusion reads: hiding the fetch of the path of $cm$ takes private retrieval (Section 5.3), and finding a note is still a scan.

**Where the barriers give way.** One escape that the page on healing leaves open is to give entries public-key structure, and to use builders that are not *local*, so that one entry may change much of a table. Our Theorem 3 takes that way out, asymptotically and for exclusion reads. The theorems in this table are that page's.

| Theorem | What it needs or gives | In our scheme |
|-|-|-|
| 1, 2(a), 4 | Needs versions that are statistically independent, or built from PRFs alone | A lane's versions are LWE samples under one $s$, and builders compute on them |
| 5 | Needs versions built from a random oracle alone | The same |
| 2(b), 8 | Needs queries that are statistically unlinked from versions (for 8, from later ones) | Labels and versions share $s$ |
| 2(c) | Gives a linear lower bound on state | The state is linear |
| 6 | Gives key agreement, if one short query beats Theorem 1 | LWE provides it |
| 7 | Needs local builders | One included tag changes $ch$, and so every label above it |
| 10 | Says that healing takes at least a version's life plus the lag of the evidence | A version lives one epoch, and the evidence lags one more |

The [three barriers to private witness upkeep](../wallets/private-witness-upkeep.md) are respected too. Even Proposition 1 keeps an $\ell$-bit tag per spend, above the lower bound on pruning. The barrier on blind exclusion yields oblivious transfer, which LWE provides. The one on hidden inclusion concerns the path of $cm$, which we do not count.

**Open problems.** Can the ladder of Lemma 6 be replaced by one of polynomial size, from LWE at a ratio $2^{K^{\epsilon}}$? Through Theorem 5 that would give part (a) of the Corollary without decomposed LWE, at third-party work of about $nN$, and would supersede part (b). We also leave open near-linear work under the assumptions of (b), and whether a fixed string can replace the oracle's $\rho$. Is there a variant from circular LWE? [Hsieh, Lin and Luo](https://eprint.iacr.org/2023/1716) use such an assumption to bootstrap attribute encodings to unbounded depth.

## 8. Sizes

To see what $\tilde{O}(1)$ hides, [a script](../../code/sets/oblivious-sync-reads/sizes.py) sizes the tree scheme in the textbook way, with binary gadgets, worst-case norms, $p=2$ and $w=\ell$. The *small set* chooses the dimension $k$ and the statistical parameter for a target of 128 bits, with $\lambda=192$, and the *large set* for 256, with $\lambda=320$. The extra 64 bits of $\lambda$ allow for the factors $\gamma$ and $N$. The two sets have hashes of $\ell=256$ and $\ell=384$ bits, so the collision resistance on which safety rests is at most 128 and 192 bits.

The dimension $k$ is the least power of two at which the guidelines of [Bossuat et al.](https://eprint.iacr.org/2024/463) allow our $q$ (their Table 5.2, for a classical cost model). We use their column for ternary secrets, since a uniform secret is at least as hard. The noise is the centered binomial distribution of 42 coin tosses, which they offer in place of their Gaussian, so $\beta=21$.

We do not size the large modulus for security at all. We impose only the correctness condition of Theorem 1(a), with $K=1$, depth 0 and unit bounds. So the sizes here are lower bounds for this way of choosing parameters.

| | 32 epochs, small set | 4,096 epochs, small set | 4,096 epochs, large set |
|-|-|-|-|
| Probes, at most; with lag | 8; 14 | 22; 42 | 22; 42 |
| $\log k$; $\log q$ | 15; 559 | 15; 756 | 17; 1,045 |
| The rows $c_i$ of one version | 328 GB | 599 GB | 6,870 GB |
| One digest $P$, fetched for each probe | 42 TB | 77 TB | 2,345 TB |
| $L$, the length of $Q$ in bits | $2^{60.5}$ | $2^{62.9}$ | $2^{67.9}$ |
| One program commitment, in bits | $2^{182.6}$ | $2^{189.7}$ | $2^{204.8}$ |
| The row $z$ of one version, in bits | $2^{367.1}$ | $2^{381.4}$ | $2^{411.7}$ |

The table leaves out a version's two proofs, and the seal accounts for nearly all the rest. The input of the switch holds whole digests, the bound of Lemma 3 calls for a modulus longer than that input, and even at $K=1$ the row $z$ takes $16L^6$ bits. Writing a version down would take more than the $2^{128}$ or $2^{256}$ steps for which we chose $k$ and $\lambda$, so the security bounds are vacuous at these parameters.

Nor do the reads pay off at these ages. A lookup in [routed nullifiers](routed-nullifiers.md) takes 4.0 or 4.8 kB, depending on the load. So we estimate that looking a tag up directly in each of 4,096 epoch trees takes about 20 MB, against 77 TB for a single probe.

## 9. Lean and code

[The Lean files](../../lean/sets/oblivious-sync-reads/README.md) check the algebra and the noise bounds. They prove Lemma 2(a), the key equation of Lemma 3 for NAND formulas, Theorem 1(a), Theorem 2(a) given the samples of Theorem 1(a), and the identity of step H1 given the samples at the leaves. For the ledger they prove Lemma 5 lane by lane, apart from the count of replaced nodes. They also show that the covers of the two lanes and the window miss no epoch, which is the case split of Theorem 3(a); that the first spend is in the tables, and that the second found nothing there, are hypotheses. For Lemma 6 they check the identity up to the output step and the number of rungs, with their own padding, which raises the norm bound to $\theta^{(d+3)(\delta+5)}$. The rest, including all probabilities, reductions and costs, is proved only here.

[The scripts](../../code/sets/oblivious-sync-reads/README.md) run the key equation, the ladder and the switch at toy sizes, and the tree on 16 places with an ideal switch. [One of them](../../code/sets/oblivious-sync-reads/covers.py) computes the covers of Lemma 5 for every epoch, up to $J=11$, and those of the three schedules of Proposition 1, and checks that the covers and the window leave no room for a second spend. The toys have ideal certificates and no separate window tags. They leave out $\mathrm{Form}^{+}$ and its samplers, the check that each tag has one included version, private retrieval, and the three layers of Section 6.
