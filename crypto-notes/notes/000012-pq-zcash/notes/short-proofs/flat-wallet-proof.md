# Halving a hash-based wallet proof without recursion

A shielded payment carries a zero-knowledge proof, and a proof built from hashes alone is long. In our [tower design](../systems/tower-specification.md), an experimental ledger that stacks four fixed levels of such proofs, a wallet proves one statement about values and one about its signature. The two proofs total 145 kB and take about 0.2 s to make.

A wallet that spends a second or two can save about half of those bytes. The *flat proof* on this page brings the two proofs down to 60–74 kB, and a single proof of both statements from 97 kB to 34 kB, at 2.6 to 11 times the pair's proving time. It is flat in that it proves a circuit of BLAKE3 calls directly, with no second proof wrapped around it.

## 1. The idea

As in [Ames, Hazay, Ishai and Venkitasubramaniam](https://eprint.iacr.org/2022/1608)'s Ligero, the prover writes its witness into polynomials and evaluates them at many points. This gives a table with one row per polynomial, and the prover commits to its columns with a Merkle tree. Later it sends one more polynomial, the *test row*, which the verifier compares with a few random columns. A column and its Merkle path take about a kilobyte, so we want to open as few as we can.

Our running example is a *test circuit* of [1,532 hash calls](../../code/short-proofs/flat-wallet-proof/figures.out). Its table has 174 rows of degree below $k=1{,}165$, evaluated at $n\approx 1.5$ million points of $\mathrm{GF}(2^{32})$, a Reed–Solomon code of rate about $2^{-10}$. So low a rate is slow for the prover, but it makes each opened column count for more.

How much more depends on the analysis. If soundness needs the test row to agree with $a$ of the $n$ columns, then a prover who falls short survives a random column with probability below $a/n$. At the Johnson bound, $a=\sqrt{nk}\approx 42{,}000$, a column is worth 5.2 bits. We take $a=2{,}582$, where it is worth 9.2. With 22 bits supplied by *grinding*, a small proof of work, reaching 132 bits takes 12 columns rather than 22.

At such low agreement, many candidate witnesses may be close to the same table, and our bound on their number is exponential. The [projected-quotient test](projected-quotient-testing.md) deals with them in two moves. Straight after committing, the prover evaluates random combinations of its rows at some 200 random points outside the table. Except with tiny probability, these answers single out at most one candidate. A sumcheck then reduces the circuit to one linear claim about that candidate. Only now does the verifier choose the random combination that defines the test row, and this one row checks both that the table is close to the candidate and that the candidate meets the claim.

Section 4.1 builds a zero-knowledge proof on this plan, with one tree. The answers and the test row are long, so section 4.3 commits to them too, in a second table with two more trees. Across the parameters of Appendix A, the first table has a rate of about $2^{-7}$ to $2^{-10}$ and takes 200 to 1,000 answers, and 12 to 18 of its columns are opened.

The Merkle trees and the Fiat–Shamir challenges use SHAKE128, with a tag in every call. The circuit calls only BLAKE3, which is what lets us model those SHAKE128 calls as a random function.

**Main theorem.** Let $\mathsf{Rel}$ be the relation of a *layout*, a list of BLAKE3 calls with the constraints that connect them (section 4.1). A layout is derived from a *circuit file*, the description of a statement that the tower's existing proofs read.

- (a) With one tree or three, the flat proof is a round-by-round knowledge-sound interactive oracle proof for $\mathsf{Rel}$. It is perfectly honest-verifier zero knowledge on challenges that pass the prover's tests (Theorems 7 to 11, Corollary 12 and Lemma 13).
- (b) If a mechanical check passes on the layout and the circuit file, then a witness for $\mathsf{Rel}$ gives a witness for the file (Lemma 6).
- (c) Suppose that this check passes and that every round has error at most $2^{-132}$. In the non-interactive proof, model the tagged SHAKE128 calls as a random function, and let each tag serve only one set of parameters. Then, in the setting of section 5, a ledger that checks these proofs behaves as one that is handed the witnesses, except with probability at most about $C2^{-132}+C^22^{-257}+2^{-128}$ when all parties make $C$ classical calls (Proposition 15). The bound doubles if a payment's two proofs share their tags instead.

For the parameters of Appendix A and uniform challenges, we [compute](../../code/short-proofs/flat-wallet-proof) that every round does have error at most $2^{-132}$ after grinding. That figure rests on Theorem 1 below. The published coding theorems that we cite give a weaker guarantee for the same protocol, under 48 bits (section 6).

Soundness is proved against classical attackers. Section 5 sketches a bound that reaches 1 at about $2^{65}$ quantum queries, provided that all parties together make at most $2^{80}$ classical calls. It also shows that the non-interactive proof is witness indistinguishable: for any hash when the prover's randomness is uniform, and under a PRF assumption when it is expanded from a seed, as in our prototypes, provided that each proof brings a fresh uniform word that is used nowhere else. The simulator given there is a sketch.

## 2. Setting and measurements

The [tower design](../systems/tower-specification.md) is a hash-based counterpart to [Tachyon](../../01-tachyon.md), Zcash's proposed next protocol. A payment is a *group* of four actions, each of which can spend or create a note (a coin). Its *value* statement, of 2,512 BLAKE3 calls, includes the check of a hidden *history proof* that the notes were not spent earlier. Its *signature* statement has 2,720 calls. These counts take every block of [a circuit file](../../code/systems/tower-specification/circuits/) as a call, and 2,510 and 2,719 of the blocks hold one. A wallet sends a *pair* of proofs, one for each. A miner checks incoming proofs in bulk, proves in a *batch proof* that their verifier accepts, and covers the batches with one *block proof*.

We compare with the tower's own wallet proof, the *base proof*, which opens 25 columns (section 4 of [the tower's inner protocols](tower-inner-protocols.md)). We also try one proof for both statements. A *joined proof* uses a single circuit of 5,236 calls, in which a further call, padded to four, hashes the two statements into one, and a *product proof* sets the two circuits side by side (section 4.4).

### One payment

The table gives [measurements](../../code/short-proofs/flat-wallet-proof/timing.out) of our [prototypes](../../code/short-proofs/flat-wallet-proof). A *shape* is a choice of all parameters, made by the chain and not by the wallet, and most rows give a faster and a slower shape. A proof is sent in a compact encoding, which the receiver expands to a *record* before checking it. The prototype with three trees also puts a *separator* in every hash tag, so that the two proofs of a pair share no tags.

| Proof | Sent, kB | Record, kB | Proving, s | Decoding and checking, ms | Batching, ms |
| --- | --- | --- | --- | --- | --- |
| Base pair | 145 | 145 | 0.19 | 2.8 | 4.9 |
| Flat pair, one tree (4.1) | 74.2 / 68.2 | 77.7 / 71.4 | 0.58 / 1.9 | 2.2 / 2.1 | 5.9 / 5.5 |
| Flat pair, with options (4.2) | 67.4 / 62.6 | 72.8 / 67.1 | 0.66 / 2.1 | 2.5 / 2.4 | 6.6 / 5.3 |
| Flat pair, three trees (4.3) | 63.0 / 60.2 | 75.1 / 71.3 | 1.0 / 2.1 | 3.8 / 3.5 | 8.7 / 8.4 |
| The same, other shapes | 62.4 / 60.1 | 74.5 / 71.3 | 1.1 / 2.0 | 3.5 / 3.5 | 8.3 / 8.7 |
| Base joined ([computed](../../code/shared/wallet-proof/shapes.py)) | 97 | 97 | – | – | – |
| Flat joined, three trees | 36.2 / 33.9 | 43.5 / 41.1 | 0.50 / 1.0 | 3.0 / 2.4 | 5.6 / 5.7 |
| Flat product, three trees (4.4) | 35.7 / 33.6 | 43.4 / 40.4 | 0.55 / 1.1 | 2.4 / 2.5 | 5.9 / 5.7 |

Times are for one core of a Xeon Platinum 8488C. Proving is a mean of 24 warm runs, or a median of 25 runs for base proofs. It leaves out [the history proof](../sets/pruned-epoch-nonspend.md#the-proofs), which takes 0.01 to 0.84 s by the age of the notes. It also leaves out the signing device, loading the circuit file and testing its shape, and, for section 4.1, any self-check or wiping. On AVX2 without GFNI, the three-tree prover is 2.4 to 2.6 times slower. Batching is a miner's time per payment, in batches of 1,024.

![Proof size against proving time for six circuits. The flat proof is roughly half the size of the base proof, and shrinks only slowly with more time.](figures/flat-wallet-proof-1.svg)

*Figure 1. Bytes sent against proving time, as in the table.*

Most of the saving comes cheaply. With the options of section 4.2, the signature proof falls from 72.0 to 37.6 kB in the same 0.10 s. Most of it is also available without a new test. On the test circuit, the base proof takes 61 kB, and the flat proof sends 30.2 kB in 0.3 s or 28.1 kB in 1 s. We also kept the flat table and its rounds, and opened it with the base proof's own test. At the same times, an encoding of that proof would send 37.1 and 34.8 kB. By that comparison, the low rate, grinding and the flat table account for 78–80% of the gain.

Here is [where the bytes go](../../code/short-proofs/flat-wallet-proof/figures.py) in two shapes of Appendix A.

| Part | Test circuit, one tree | Joined proof, three trees |
| --- | --- | --- |
| Columns and their salting | 9,392 | 9,844 |
| Merkle paths | 6,496 | 17,056 |
| Sumcheck rounds | 3,536 | 3,920 |
| Answers sent | 3,216 | 1,088 |
| Test rows and fold messages sent | 5,424 (test row 4,656) | 1,892 |
| Other | 68 | 106 |
| Total | 28,132 | 33,906 |

### What it costs elsewhere

**Miners.** A batch proof reads records, so a compact encoding does not help it, and for a pair three trees are worse than one. For [the next table](../../code/short-proofs/flat-wallet-proof/timing.out), six cores each handled the same 1,024 distinct payments at once, with three trees and the other shapes for pairs. Times are core-milliseconds per payment.

| Wallets send | Bulk check | Batching | Block proof, kB |
| --- | --- | --- | --- |
| Base pairs | 0.6 | 5.1 | 101.8 |
| Flat pairs | 2.8 / 2.9 | 8.9 / 8.5 | 105.9 / 106.0 |
| Flat product proofs | 2.3 / 1.9 | 5.6 / 5.3 | 103.5 |

So the wallet's shorter upload costs the miner time. Here 5.7 core-milliseconds per payment become 11.4–11.7 for pairs and 7.2–7.9 for product proofs. On one core, a flat pair takes 1.1 to 1.8 times as long to batch as a base pair. Memory grows too: a batch of 1,024 payments takes 4.9 GB with base pairs, 5.9–8.9 GB with flat pairs (8.7 for those of this table) and 5.8–5.9 GB with product proofs. What stays on chain grows slightly.

**The rest of the tower.** A flat proof can be batched, but not merged, moved to a newer ledger state or rerandomized. The tower's block formats are fixed for base proofs. To measure block proofs over flat ones, we compiled the verifier of the flat batch outside the tower's checked circuit file, kept the code lengths and grinding, and solved again for the numbers of queries. The product proof keeps the two statements intact, which matters because the tower's block proof that hides *anchors*, the ledger states against which payments are proved, takes those two statements and not the joined circuit. Flat proofs use the same circuit files as base proofs, but a *loader* must turn each file into a layout. [The mechanical check of the tower's circuits](../systems/proof-tower-machine-checks.md) does not cover that step, so Appendix B gives a checker for it. The checker shows that no constraint is lost. That none is added is checked only for section 4.1 (section 6). For the other layouts the loader is trusted on this point: an added constraint could block honest payments, and each accepted proof would reveal that its witness meets it.

**Joining.** Whoever makes one proof of both statements sees the account's verification key, its signing policy and the signature. Proving must follow the user's approval, and is redone in full, with the same signature, for each new anchor or fee. So joining gives up [handing the proving to another machine](../../goals.md#r4) privately, and [signing and proving in either order](../../goals.md#r6). A pair leaves both as they are in the tower design.

## 3. Tools

We write P for the prover and V for the verifier. A protocol is *round-by-round knowledge sound* if two things hold. Each prefix of a transcript, oracle included, fixes a set of *bad* values for the next challenge, whose density is at most that round's error. And an efficient extractor, reading the oracle and the transcript, finds a witness in every accepted run with no bad challenge.

The notion of [Chiesa, Manohar and Spooner](https://eprint.iacr.org/2019/834) asks more, and implies this one (Lemma 1(b) of [the page on depth-bounded attackers](../quantum-proofs/depth-bounded-quantum-soundness.md)). Their extractor reads only a prefix of the transcript, while ours needs the test row. So their compilation theorem does not apply as stated, and section 5 compiles the proof directly.

### 3.1 The projected-quotient test

Suppose that P says that a row $f$ has the value $y$ at a point $\xi$ of an extension field. If so, the quotient $(f(x)-y)/(x-\xi)$ is a polynomial in $x$, and V can compute its value from any opened column. There is one quotient for every such point, each with values in the extension. So V *projects* them all down to the base field by one random linear map. P sends the projected polynomial as its test row, and V compares it with the columns.

A small field lets some cheating through. If P commits to rational functions with one common simple pole, one projection to $\mathrm{GF}(2^{32})$ cancels the pole with probability $2^{-32}$. So the test cannot promise that the table is close to polynomials. It promises that the table is close to one vector of rational functions with a small denominator, and the rest of the protocol has to be sound for those.

**Parameters.** The field $F$ has $Q$ elements. The oracle defines at most $n$ *points* $(x,v)\in F\times F^w$, and a set of points always has distinct $x$. For an honest P, $v=f(x)$ for $w$ rows $f$ of degree below $k=d+1\ge 2$. Fix a number $\eta$ of test rows with $n\le Q^{\eta}$, a bound $s_0$ on denominators, an agreement $a$ and a cutoff $1\le t_0\le m=a-d$.

**Claims and fractions.** A *claim* $(\mathcal{R},\psi,y)$ says that $\sum f_i\psi_i=y$ in a finite $F[X]$-module $\mathcal{R}$, where $\psi\in\mathcal{R}^w$ and $y\in\mathcal{R}$. Evaluation at $\xi$ is the case in which $X$ acts as $\xi$. The claim has *gap* $D\ge 2$ if the minimal polynomial of $X$ on $\mathcal{R}$ has no factor of degree below $D$. Its *quotient* at a point is $(x-X)^{-1}(\sum v_i\psi_i-y)$.

A pair $(p,g)\in F[X]^{1+w}$ stands for the rows $g_i/p$. Its *norm* is $\max(\deg p,\deg g-d)$, and a claim's *defect* there is $\sum g_i\psi_i-py$. The pair is a *fraction* if $p$ is monic and its entries have gcd 1. It *fits* a point if $g(x)=p(x)v$, and otherwise *misses* it.

**Samples.** Let $[K:F]=D$, and let $K^{\circ}$ be a set of generators of $K$ over $F$. Row $i$ has an exponent $`e_i<w'`$ and a coefficient $\beta_i\in K$, and rows with the same exponent have coefficients that are independent over $F$. V draws $\ell$ uniform *samples* $(\xi_j,a_j)\in K^{\circ}\times K$. P sends *answers* $y_j$, honestly $\sum_i\beta_ia_j^{e_i}f_i(\xi_j)$. Together they make a claim $`(\mathcal{R}_0,\varphi,y)`$, where $`\mathcal{R}_0=K^{\ell}`$, $X$ acts as $\xi_j$ on factor $j$, and $`\varphi_i=(\beta_ia_j^{e_i})_j`$. We may take $K^{\circ}=K$ if V refuses non-generators.

**The test.** At any later time, a *final claim* $(\mathcal{R},\psi,y')$ is fixed, with gap $D'$ and defect $\Delta$. V draws a uniform linear map $`\gamma:\mathcal{R}_0\oplus\mathcal{R}\to F^{\eta}`$. P sends test rows $`z\in F[X]_{<d}^{\eta}`$, which *agree* at a point if $z(x)$ is $\gamma$ applied to the two quotients there. For a set $E$ of $a$ points, let $N(E)$ be the space of pairs of norm below $m$ that have $g=pv$ on $E$ and both defects zero. An extractor can find it by linear algebra.

**Theorem 1 (projected-quotient test).** Outside a set of samples of density $\varepsilon_1$, each $y$ names at most one fraction $`\pi^{*}`$, with the following property. For every final claim, outside a set of $\gamma$ of density $\varepsilon_2$, if some $z$ agrees on a set $E$ of $a$ points, then $`\pi^{*}`$ exists, has norm at most $s_0$ and has $`\Delta(\pi^{*})=0`$, and $`0\ne N(E)\subset F[X]\pi^{*}`$.

This is Theorems 1G and 4, with Lemma 6, of [the analysis of the test](projected-quotient-testing.md), which calls $z$ the response. To state the errors, choose shares $\alpha>0$ and $`0<\mu\le\bar{\mu}\le\mathsf{e}=\exp(n/Q^{\eta})`$ such that $\mathsf{o}=Q^{-\eta D}\mathsf{e}/\bar{\mu}\le 1$. For each $`\rho<\min(t_0,m-1)`$ choose $`j_{\rho}`$ with $`\rho+2\le j_{\rho}\le m`$. Put $c_0=(w'-1)/|K|+\mathsf{o}$ and

```math
\mathsf{w}(s,u)=\min\Big(\bar{\mu},\ \mathsf{e}Q^{-\eta(s+u)}\frac{n^u}{u!}\Big),\qquad\mathcal{E}(j,c)=\prod_{i<\ell}\Big(\frac{j+Di}{|K^{\circ}|}+c\Big),
```

```math
\Lambda(s,u)=\min_{s<j\le\min(2s+1,m-u)}\frac{Q^{2s+2-j}-1}{Q-1}\binom{n}{d+j}\Big/\binom{a-u}{d+j},
```

```math
\mathsf{s}_{\rho}=(\ell+1)(\rho+2)\Big(\frac{Q}{Q-1}\Big)^{\ell+2}Q^{\max(\rho,\,3\rho-j_{\rho}+2D^2-2D+1)}\,\mathcal{E}(j_{\rho},w'/|K|).
```

Then, summing over $`s+u<t_0`$, over $`s'+u'<t_0`$ and over these $\rho$,

```math
\varepsilon_1=\sum\frac{(\Lambda\mathsf{w})(s,u)\,(\Lambda\mathsf{w})(s',u')}{\mu^2}\mathcal{E}(d+s+s',c_0)+\sum\frac{\mathsf{s}_{\rho}}{\alpha Q^{\eta\rho}}\binom{n}{d+j_{\rho}}\Big/\binom{a-\rho-2}{m-j_{\rho}},
```

```math
\varepsilon_2=Q^{-\eta t_0}\binom{n}{d+t_0}\Big/\binom{a-t_0}{d}+\alpha+\mu+\mathsf{e}Q^{-\eta\min(s_0+1,D')}.
```

Both sums in $\varepsilon_1$ carry a factor $\mathcal{E}$, which falls exponentially in $\ell$. That is how a few hundred samples pay for an exponential list. Our computed errors use a form with larger constants, Theorem A1 of [the page on short proofs](short-hash-proofs.md), which also allows the basic term of Theorem 1G in the second sum. The oracle binds P to nothing before $y$ is sent. In the non-interactive proof, the samples and $\gamma$ must be expanded from a 256-bit state.

Section 4.3 also needs two steps from the proof of Theorem 1, which are Lemmas 3(ii) and 4 of [the same analysis](projected-quotient-testing.md).

**Lemma (fractions and misses).** For $`s+u<t_0`$, at most $\Lambda(s,u)$ fractions have norm $s$ and fit $a-u$ points, where $u\ge 0$ is the least such number. Now fix a fraction of norm $s$ and a set of $u$ points. Consider the event that some $z$ agrees on a set $E$ in which the fraction misses just these points, and whose $N(E)$ is nonzero and consists of multiples of the fraction. Its probability over $\gamma$ is at most $Q^{-\eta(s+u)}$, and at most $Q^{-\eta D}$ times that if the fraction fails a sample. Summed over the sets of misses with $s+u\ge j$, for $j\le n$, it is at most $`\mathsf{w}_0(j)=\mathsf{e}Q^{-\eta j}n^j/j!`$.

### 3.2 The fold

A sumcheck ends in an inner product of public weights with all the committed coefficients. The *fold* turns it into a claim that the test can take. Just as $f(X)=f_0(X^2)+Xf_1(X^2)$, a polynomial $\sigma$ of degree $\kappa$ splits each row into $\kappa$ short *components*. P sends one weighted sum $h$ of all the components, from which V reads off the inner product. V then checks $h$ at a random $\zeta$. The components' values at $\zeta$ are the coordinates of the row modulo $\sigma-\zeta$, so this check is a claim in the sense above.

From here on, fields have characteristic 2 and $K=\mathrm{GF}(2^{128})$. Let $\sigma\in F[X]$ be monic of degree $\kappa\le d$, and let $\zeta$ generate $K$ over $F$. Then $\mathcal{R}=K[X]/(\sigma+\zeta)$ has gap $D'=D$. For $r\in\mathcal{R}$, let $`\{r\}`$ be its representative of degree below $\kappa$, and $\mathrm{top}(r)$ the coefficient of $X^{\kappa-1}$ there. For each $`c<\kappa`$ fix $X_c\in F[X]$ of degree $c$, and let $`X_c^{*}`$ be the dual basis under $\mathrm{top}$.

A fraction has components too. Let $\bar{p}$ be the characteristic polynomial of $\sigma$ on $F[X]/p$, so that $p$ divides $\bar{p}(\sigma)$, and write $`g_i\bar{p}(\sigma)/p=\sum_cX_c\Gamma_{ic}(\sigma)`$. The components of $g_i/p$ are the $`\Gamma_{ic}/\bar{p}`$. For norm at most $s_0$, $`\deg\Gamma_{ic}\le d/\kappa+s_0`$.

The next lemma follows Lemma 5 and Theorem 3 of [the analysis of the test](projected-quotient-testing.md). It says how V computes the test, and what the final claim achieves.

**Lemma 2 (the test after a fold).** (a) Let $\mathrm{t}:K\to F$ be a nonzero $F$-linear map. With uniform $\gamma_j\in K$ and $\gamma'\in\mathcal{R}$, one row of the test reads $`z(x)=\mathrm{t}\,\Theta(x,v)`$, where

```math
\Theta(x,v)=\sum_j\gamma_j\frac{\langle\varphi_j,v\rangle+y_j}{x+\xi_j}+\frac{\sum_i\{\gamma'\psi_i\}(x)\,v_i+\{\gamma'y'\}(x)}{\sigma(x)+\zeta}
```

and $\langle\varphi_j,v\rangle=\sum_i\beta_ia_j^{e_i}v_i$.

(b) Let $`h,B_{ic}\in F[Y]`$, and put $`\psi_i=\sum_cB_{ic}(\zeta)X_c^{*}`$ and $`\Psi=h\bar{p}+\sum B_{ic}\Gamma_{ic}`$. If $\Delta=0$ and $\mathrm{top}(y')=h(\zeta)$, then $\Psi(\zeta)=0$.

*Proof.* (a) The kernel of $\mathrm{t}\circ\mathrm{top}$ holds no nonzero ideal, so $`r\mapsto\mathrm{t}\,\mathrm{top}(\gamma'r)`$ is a uniform linear form. For $r_1=r/(x+X)$ we have $`(x+X)\{r_1\}+\{r\}=\mathrm{top}(r_1)(\sigma+\zeta)`$, and putting $X=x$ gives $\mathrm{top}(r_1)$. (b) Multiply $\Delta$ by $\bar{p}(\sigma)/p$ and apply $\mathrm{top}$. ∎

The polynomial $\Psi$ is zero exactly when $h$ is the true weighted sum of the fraction's components. So a protocol only has to force a cheating prover to send a false $h$.

**Corollary 3 (from a sumcheck to an oracle proof).** Consider the following protocol.

1. P sends the oracle, V draws the samples, and P sends $y$.
2. They run a protocol $\Pi$ that does not read the oracle, and ends in $B$, $h$ and some checks on its messages.
3. V draws $\zeta$ from a set $Z$ of generators. P sends $y'$ with $\mathrm{top}(y')=h(\zeta)$, and the final claim has the $\psi$ of Lemma 2(b).
4. V draws $\gamma$, P sends $z$, and V checks that $z$ agrees at $q$ random positions.

Let an efficient *reader* be defined on every fraction of norm at most $s_0$. Suppose that whenever it gives no witness, $\Pi$ has bad sets outside which passed checks imply $\Psi\ne 0$. Then the protocol is round-by-round knowledge sound. Its errors are $\varepsilon_1$, those of $\Pi$, $\deg\Psi/|Z|$, $\varepsilon_2$, and a last error for the positions. This is $(\frac{a-1}{n_0})^q$ if they are uniform among $n_0$ values, and $(\frac{a-1}{q})^q/\prod n_s$ if one is drawn from each of $q$ disjoint sets, or *strata*, of sizes $n_s$.

*Proof.* If V accepts and the positions are not bad, then $z$ agrees on a set $E$ of $a$ points. Theorem 1 gives $`\Delta(\pi^{*})=0`$, and Lemma 2 gives $\Psi(\zeta)=0$. Since $\zeta$ is not bad, $\Psi=0$, so the reader gives a witness on $`\pi^{*}`$. The extractor finds $`\pi^{*}`$ by reducing a nonzero element of $N(E)$ to lowest terms. ∎

### 3.3 Rounds

Our $\Pi$ keeps a running claim $v$ about a fixed array of values, and each round shrinks the array. We mark a round $\langle j\rangle$ if its error is at most $j/|K|$. To *grind* $g$ bits is to give a challenge $g$ extra bits that V requires to be zero, so that P must search for a nonce. A marked round is ground by $4+\lceil\log_2j\rceil$ bits, which brings its error to at most $2^{-132}$. Where a challenge must avoid some values, V draws it from all of $K$ and refuses those values, so they are not bad and the density is still counted in $K$.

There are three kinds of round. In each, terms of the claim that the round does not fold pass through unchanged. We write $\mathrm{eq}(r,c)=\prod_b(1+r_b+c_b)$, and $y^{(t)}=y^{2^t}$ for the Frobenius powers.

- $`\mathsf{E}_e(\tau)`$ is a sumcheck round on one bit of $\sum_c\mathrm{eq}(\tau,c)P(c)$, where $P$ has degree $e$ in that bit. P sends the nonconstant coefficients $h_1,\ldots,h_e$, V draws $r$, and $v$ gains $\sum(r^j+\tau)h_j$. The mark is $\langle e\rangle$. The product of two such rules takes two bits at once, with mark $\langle 2e\rangle$.
- $\mathsf{H}$ halves an inner product $\langle A,B\rangle$. P sends $`c_0=\langle A_{lo},B_{hi}\rangle`$ and $`c_2=\langle A_{hi},B_{lo}\rangle`$, V draws $x\ne 0$, and $v$ gains $c_0/x+xc_2$. The new vectors are $`A_{lo}+xA_{hi}`$ and $`B_{lo}+B_{hi}/x`$. The mark is $\langle 2\rangle$, or $\langle 2b-2\rangle$ for a split into $b$ parts.
- $`\mathsf{S}_h`$ halves a sum $`\sum_{t<2h}Q_t`$. P sends $`\epsilon=(\sum_{t\ge h}Q_t)^{(-h)}`$, V draws $b$, and $v$ gains $\epsilon^{(h)}+b\epsilon$. The new terms are $`Q_t+bQ_{t+h}^{(-h)}`$. The mark is $\langle 1\rangle$, also for a split into more parts with one challenge each.

The $\mathsf{S}$ rounds let P commit to 128 bits as a single element $`\Omega=\sum e_u\mathrm{bit}_u`$ of $K$. With $`e_u^{*}`$ the trace-dual basis, $`\mathrm{bit}_u=\sum_{t<128}(e_u^{*}\Omega)^{(t)}`$. So a linear claim on the bits is a sum of 128 terms, where $Q_t$ is linear in $\Omega^{(t)}$. Each round moves the upper half of the powers onto the lower half, and after seven the claim is $K$-linear in $\Omega$.

**Lemma 4 (a false claim stays false).** Let $\mathrm{err}$ be $v$ plus its true value on a fixed array. In each of these rounds, $\mathrm{err}\ne 0$ survives outside a set of challenges of the marked density.

*Proof.* Let $\delta$ be a sent value plus the true one, and $\mathrm{err}'$ the new error. For $\mathsf{E}$, the polynomial $\mathrm{err}'(X)=\mathrm{err}+\sum(X^j+\tau)\delta_j$ is nonzero, because $`(1+\tau)\,\mathrm{err}'(0)+\tau\,\mathrm{err}'(1)=\mathrm{err}`$. For $\mathsf{H}$, $`x\,\mathrm{err}'=\delta_0+x\,\mathrm{err}+x^2\delta_2`$. For $\mathsf{S}$, $\mathrm{err}'=\mathrm{err}+\delta^{(h)}+b\delta$, which vanishes for at most one $b$. For two bits at once, apply the identity for $\mathsf{E}$ in each: $\mathrm{err}'$ is a nonzero polynomial of total degree at most $2e$ in two independent challenges. For a split of $\mathsf{H}$ into $b$ parts, $`x^{b-1}\mathrm{err}'`$ has degree at most $2b-2$ and middle coefficient $\mathrm{err}$. For a split of $\mathsf{S}$ into more parts, $\mathrm{err}'$ is affine in the challenges, and it is constant only if every $\delta$ is zero, when it equals $\mathrm{err}$. ∎

## 4. The flat proof

From here on, $F=\mathrm{GF}(2^{32})\subset L=\mathrm{GF}(2^{64})\subset K$, so $D=D'=4$. V refuses any $\xi_j$ or $\zeta$ that lies in $L$. We specify the protocol up to the order of positions and bytes, and the theorems are about this specification.

### 4.1 One tree

The less P commits to, the shorter a column is. So P commits to the inputs of each hash call and to only every fourth carry. Four quadratic layers recompute the rest. A masked sumcheck walks down through the layers to one linear claim on the committed values, and Corollary 3 proves that claim. We describe the circuit, then the table, then the protocol.

#### BLAKE3 in four layers

A BLAKE3 call has 56 quarter-rounds, each with six 32-bit additions and rotations by 16, 12, 8 and 7. Over $`\mathbb{F}_2`$ only its 10,416 carries are nonlinear. Sort the bit positions into four *planes* by their residue mod 4. XORs and the rotations by 16, 12 and 8 stay within a plane. Only a carry and a rotation by 7 cross over, and both go to the next plane up. So, given the inputs, what enters plane 0 determines what enters plane 1, and so on around to plane 0 again. P commits to what enters plane 0, and V checks that the circle closes.

Layer $`l<4`$ handles plane $l$. Its *wires* are the carries into these positions, and the bits there of each word that has just been rotated by 7. All other bits of the plane are $`\mathbb{F}_2`$-linear forms in the wires and inputs. Its gates are $T_l=AB+C$ for such forms $A,B,C$. For an addition with bits $p,p'$ and carry $\mathsf{c}$, the gate with $A=p+\mathsf{c}$, $B=p'+\mathsf{c}$ and $C=\mathsf{c}$ gives the next carry. For a rotation by 7, $C$ is bit $i+8$ of the operand, which is bit $i+1$ of the result (mod 32).

The wires of layer $l>0$ are the gates $`T_{l-1}`$. Those of layer 0 are committed, in 44 words of 64 bits, except that the carry into bit 0 is 0. In layer 3, $C$ also adds the committed wire one position up, and the *closing constraints* say that $T_3=0$. Bit 31 of an addition has no such constraint.

**Lemma 5 (the circle closes).** The closing constraints hold if and only if all wires have their true values.

*Proof.* $(p+\mathsf{c})(p'+\mathsf{c})+\mathsf{c}$ is the majority of the three bits. Induct over operations, and within an addition over bit positions. Each wire is a gate on bits already known to be true, or is equated with one. ∎

#### Calls and layouts

Besides the compression, each call has room for a 64-bit addition, an AND, and a choice among its inputs. Its 64-bit words are the wires, the counter, flags $\mathsf{F}$, message $`M_{0..7}`$, key $`\mathsf{K}_{0..3}`$, spare words $`\mathsf{C}_{0..3}`$ and adder words $\mathsf{X},\mathsf{Y},\mathsf{c},\mathsf{c}',\mathsf{a}$. The state starts from the key, the IV times bit 56 of $\mathsf{F}$, the counter, and bytes 0 and 4 of $\mathsf{F}$. It ends as 64-bit words $`v_{0..7}`$. Bit $z$ of a word lies in layer $z\bmod 4$. The following gates are the same for every call. They have no constant terms, so the all-zero call meets every constraint.

- *Check constraints* must vanish. The adder has $`(\mathsf{X}+\mathsf{c})_z(\mathsf{Y}+\mathsf{c})_z+\mathsf{c}_z+\mathsf{c}_{z+1}`$, with carry out $`\mathsf{c}_{64}=\mathsf{c}'_0`$. It also has $`\mathsf{c}_0+\mathsf{c}'_1`$ for the carry in, and $`\mathsf{c}'_z`$ for $z>1$. The AND has $`\mathsf{X}_z\mathsf{Y}_z+\mathsf{a}_z`$.
- *Selectors* $`\mathsf{F}_{57+2j+\lfloor w/2\rfloor}(\mathsf{C}_w+\mathrm{src}_{j,w})_z`$ are further check constraints, present if a bit $\mathrm{sel}$ of the layout is 1. They let the flags copy any of the three sources $`\mathsf{K}_w,M_w,M_{4+w}`$ to a spare word.
- *Outputs* are the gates $`o_w=v_w+v_{4+w}`$ and $`o_{4+w}=\mathsf{F}_{63}(\mathsf{K}_w+v_{4+w}+\mathrm{sel}\cdot\mathsf{C}_w)`$, for $`w<4`$.
- The last four rotations by 7 have no committed wires. Their gates in layer 3 are not closing constraints. They are terms of the layer-0 bits of $o_2$ and $o_3$, and take the weights of those bits.

A layer has at most 3,069 products and 368 check or output positions.

A circuit has calls $`I<2^N`$. Its witness is a list of *slots*, each an element of $L$ that can also be read as 64 bits. The calls are tied together by *glue constraints* over $L[\Upsilon]/\mathsf{m}$, where $\mathsf{m}=\Upsilon^3+\Upsilon+1$. A *layout* gives $\mathrm{sel}$, a distinct place in the table's data rows for each slot, and the following.

- Each word $W(I,u)$ of call $I$, as a constant plus an XOR of slots.
- Sixteen glue constraints per call, in factors $a,b$ and linear terms $c$. Four are sums of eight products, four are single products and five are linear. The other three have the form $ab+c+\sum\Upsilon^{t\bmod 3}o_t(I)$, on three, three and two outputs.
- $L$-affine forms in any slots for every $a$, $b$ and $c$, and four more for the public words $x_1,\ldots,x_4$.

$\mathsf{Rel}(x)$ is the set of slot values that meet the closing, check and glue constraints, including the selectors if $\mathrm{sel}=1$, and on which the last four forms equal $x$. V reads only the layout. The layout, the shape and the circuit file are hashed into a *format digest*.

**Lemma 6 (from layout to circuit file).** If the checker of Appendix B passes on a circuit file, a layout and any hints, then an element of $\mathsf{Rel}(x)$ gives a witness for the file.

Appendix B has the proof, and sketches the converse for the loader's layouts.

#### The table

The witness has to be readable from a fraction as well as from a polynomial. So we store it as the residues of the components modulo a fixed polynomial $M$, whose factors all have too high a degree to divide a denominator. That leaves multiples of $M$ free to carry masks.

Let $X_i$ be the Cantor-basis polynomial of degree $i$, as used in additive FFTs. Let $\varpi$ generate $K$, put $\beta_a=X_a(\varpi)$ for $`a<4`$, and let $\mathrm{pr}:K\to F$ take the $\beta_0$-coordinate. A *symbol* $\sum\beta_aw_a\in K$ holds two slots. Write $e_c$ for the image of its bit $`c<128`$, and $`e_c^{*}`$ for the trace dual.

A row has $`\kappa\in\{16,32\}`$ components of $J$ symbols each. Put $`Y=\sigma(X)=X_{\kappa}`$ and $\varrho=X_J(Y)$. Let $M\in F[Y]$ be the minimal polynomial of $\varpi$ evaluated at $\varrho$, so that $F[Y]/M=K[Y]/(\varrho+\varpi)$ holds exactly $J$ symbols. To open $`q<\kappa`$ columns, take $k=4\kappa J+q+1$, with $4J\ge q+4$ and $2\ell\le k-q$. Row $i$, with symbols $`\Omega_{icj}`$ for $`c<\kappa`$ and $`j<J`$, is

```math
f_i=\sum_cX_cf_{ic}(Y),\qquad f_{ic}=\sum_{j,a}w_aX_j(Y)X_a(\varrho)+Mt_{ic},
```

where the $w_a$ are the coordinates of $`\Omega_{icj}`$. The *tails* $`t_{ic}\in F`$ are uniform for $c\le q$ and zero otherwise.

Inner products of symbols become products of polynomials. Let $\lambda_0$ take the $`X_{J-1}`$-coordinate modulo $\varrho+\varpi$, and let the $`X'_j\in F[Y]_{<J}`$ be dual to the $X_j$ under it. Weights $`B_{icj}=\sum B_a\beta_a`$ lift to $`\hat{B}_{ic}=\sum_{j,a}B_aX_a(\varrho)X'_j`$, and then $`\lambda_0(\sum\hat{B}_{ic}f_{ic})=\langle B,\Omega\rangle`$.

The tails hide the opened columns, and every other kind of message gets a mask of its own. In order, the $w$ rows are as follows.

- $P_0,\ldots,P_3$, uniform of degree below $k$, which hide the answers and the test row.
- The data rows, which hold the slots.
- Rows of uniform *pads*, which hide the sumcheck. The last seven pads are for the $\mathsf{S}$ rounds, and are named $`\mathsf{p}_o`$ for $o=64,32,\ldots,1$.
- $R$, which hides the fold. It has degree below $k$ and components $R_c$. With $`b_1=X_{4J-1}`$ and $b_3=X_4$, it is uniform subject to $`\partial:=\lambda_0(b_1R_1+R_2+b_3R_3)+\sum\mathsf{p}_o^{(o)}=0`$.

In the samples, row $i$ has coefficient $`\beta_{i\bmod 4}`$ and exponent $\lfloor i/4\rfloor$.

The rows are evaluated at the first $n$ elements of $F$ in the Cantor basis. These are split into $q$ aligned strata of $2^{\bar{h}}$ or $2^{\bar{h}+1}$ points, with $2^{\bar{h}}\ge\kappa$, so that $Y$ takes different values in different strata. Each stratum has a binary Merkle tree, and we count this forest as the one tree. Every hash call is a single SHAKE128 block, whose tag holds its kind, its height or block number, and its position.

A chain of blocks hashes column $x$ to a digest $\upsilon_x\in K^2$. To hide the unopened columns, the leaf is the digest of $`(\upsilon_x+\mathsf{s}+\mathsf{A}s,\ s)`$, for a fresh *salt* $s\in K^{\nu}$ with $`\nu\in\{4,5\}`$. The *key* $(\mathsf{A},\mathsf{s})$ is a uniform $2\times\nu$ Hankel matrix with a uniform shift. No call of the tree reads it.

#### The protocol

An element is *padded* if P sends it plus the next unused pad. That pad then joins the claim with the element's weight, so the claim stays true. We write $x(\cdot)$ and $x'(\cdot)$ for the tensor products of $(1,x)$ and of $(1,1/x)$ over a run of $\mathsf{H}$ challenges.

**Step 0 (commit, and weigh the constraints).** The transcript hash absorbs the format digest, $x_1,\ldots,x_4$, the key and then the roots. P sends the resulting state, which V checks, and the samples are squeezed from it. P sends $y$. The hash then makes four empty calls, the *lag*, a precaution that section 5 explains. V draws $r\in K^N$, $c'$, $c''$ and six challenges with tensor product $\lambda(\cdot)$. They come eight to a hash call, each call marked $\langle 10\rangle$.

Closing or check constraint $64j+i$ of layer 3 gets the weight $U_3=c'\lambda(j)\varpi^i$, glue constraint $j$ gets $c''\lambda(j)$, and call $I$ gets $\mathrm{eq}(r,I)$. Let $\Phi$ be the weighted sum, a polynomial in $\Upsilon$. The claim is $\Phi+\partial\equiv 0\pmod{\mathsf{m}}$.

**Step 1 (remove the modulus).** P sends the quotient $\mu_0+\mu_1\Upsilon$ of $\Phi$ by $\mathsf{m}$, padded. V draws $\theta$, marked $\langle 4\rangle$, and sets $v=\mathsf{m}(\theta)(\mu_0+\theta\mu_1)$. From now on the glue is read at $\Upsilon=\theta$. The gate for bit $z$ of an output $o_t$ gets the weight of its glue constraint, times $\theta^{t\bmod 3}$, times the $z$-th basis element of $L$.

**Step 2 (descend the layers).** For $l=3,\ldots,0$, the claim has the form

```math
v=\sum_I\mathrm{eq}(r,I)\big[\langle U_l,AB+C\rangle+\mathrm{lin}(I)\big]+\text{riders}.
```

The weights $U_l$ do not depend on $I$, and the glue products of call $I$ count as further positions of layer 3. The term $\mathrm{lin}$ holds all the weights placed so far on the words $W(I)$ and on output gates of lower layers, both read as arrays indexed by $I$. The *riders* are the terms that do not depend on $I$: the pads, $\partial$, and the term in $\mathsf{g}$ below. So the bracket has degree 2 in each bit of $I$. A layer takes four moves.

1. $N$ padded rounds $`\mathsf{E}_2`$ sum out $I$, and their challenges replace $r$.
2. Ten padded rounds $\mathsf{H}$ fold $\langle A,U_lB\rangle$, in three slices of 1,024 positions. Each slice of $A$ ends in a pad, the same for all $I$, at a position where $B=0$.
3. P sends the three folded values $`A_s^{*}`$, which those pads hide. V draws $c_0,\ldots,c_6$, marked $\langle 4\rangle$, and $v$ gains $`\sum c_sA_s^{*}`$.
4. The claim is now linear, with weights $c_sx(\cdot)$ on $A$, $`A_s^{*}x'(\cdot)U_l`$ on $B$, and $U_l$ on $C$. Substituting the forms $A,B,C$ pulls these weights back to $W$ and to $`T_{l-1}`$. Those on $`T_{l-1}`$, with that layer's output weights, make $`U_{l-1}`$. The check constraints of layer $l-1$ join it with weights $c_3x(\cdot)$.

At $l=3$, the weights on the glue forms, times $\mathrm{eq}(r,I)$, pull back to a rider $\langle\mathsf{g},\text{slots}\rangle$. The public words enter here too. With $i_0,i_1$ the low bits of $i$, form $i$ joins this rider with weight $c_4c_5^{i_0}c_6^{i_1}$, and $x_i$ joins $v$ with the same weight.

**Step 3 (from bits to symbols).** All weights on $W$ now stand at the last $r$, and the claim is linear in the bits of the slots. The $\mathsf{S}$ rounds take a claim that weighs the bits of every symbol alike, up to a scalar, so we first bring it to that form. The pads pass through unfolded.

Tabulate $`\sum_I\mathrm{eq}(r,I)\,\mathrm{bit}_zW(I,u)`$ against its weight, with a line for each word $u$ and one more for $\mathsf{g}$. Padded $\mathsf{H}$ rounds on $u$ leave a weight for each $u$, times one vector on $z$. Substitute slots for words, move the constants to $v$, and run padded $\mathsf{H}$ rounds on the position of a slot within its row. This leaves

```math
\sum_{i,c,j}A'(i)\,\tau(c,j)\,\langle\mathsf{u},\mathrm{bits}(\Omega_{icj})\rangle
```

with $A'$, $\tau$ and $\mathsf{u}$ public. It equals $`\sum_{t<128}Q_t`$, where $`Q_t=(\sum_c\mathsf{u}_ce_c^{*(t)})\sum A'\tau\,\Omega^{(t)}`$. Move each $`\mathsf{p}_o^{(o)}`$ from $\partial$ into $Q_o$, and run $`\mathsf{S}_{64},\ldots,\mathsf{S}_1`$. Now $v$ claims $`\langle B,\Omega\rangle+\lambda_0(\hat{B}_RR)`$, with $B$ public and $`\hat{B}_R=(0,b_1,1,b_3,0,\ldots)`$. The rows $P_a$ have weight $`\hat{B}_P=0`$.

**Step 4 (fold and test).** P sends $`h=\sum\hat{B}_{ic}f_{ic}`$, of degree below $8J$, and V checks that $\lambda_0(h)=v$. V draws $\zeta\notin L$, marked $\langle 8J+3\rangle$. With $`\psi_i=\sum_c\hat{B}_{ic}(\zeta)X_c^{*}`$, P sends $y'$ without its top coefficient, which is $h(\zeta)$. After $`g_{\gamma}`$ bits of grinding, V draws $\gamma$. P sends the test row $z$ of Lemma 2(a), with $\mathrm{t}=\mathrm{pr}$. After $g_q$ bits of grinding, V draws a position $x_s$ in each stratum.

**Step 5 (open).** P opens the columns $v_s$ at the $x_s$. V could now compute each $\Theta(x_s,v_s)$ itself, but a batch proof must run V as a circuit, and *helper messages* keep that circuit small. P sends values $\Theta_s$, and V checks that $`\mathrm{pr}\,\Theta_s=z(x_s)`$. V draws $\rho$, marked $\langle q\rangle$. The claim $\sum\rho^{s+1}(\Theta_s+\Theta(x_s,v_s))=0$ is an inner product of columns and weights over the row index $i$, plus known terms. Four-way $\mathsf{H}$ rounds, marked $\langle 6\rangle$, fold $i$ down to length 1. V compares the end value with the folded columns times the folded $\varphi$ and $\psi$.

**The prover's tests.** A few challenges would make a mask fail. P tests each challenge before sending the message that it guards, and aborts unless the challenges lie in the set *Good*, defined as follows. Let $\Xi=\prod(X+\xi_j)$, $\mathsf{G}=\sum\gamma_j\Xi/(X+\xi_j)$ and $`\mathsf{G}_a=\mathrm{pr}(\beta_a\mathsf{G})`$.

- The $\mathsf{H}$ and $\mathsf{S}$ challenges are nonzero, $\zeta$ and the $\xi_j$ lie outside $L$, the $\xi_j$ are distinct, and $\psi_R$ is a unit.
- The four $`\mathsf{G}_a`$ have gcd 1, and one of them has degree $\ell-1$.
- Every nonce is under a cap.
- $\mathrm{pr}(\mathsf{G}/\Xi)(x_s)\ne 0$ at every position.

Good is a condition on the challenges alone. An attempt aborts with probability [about $2^{-28}$](../../code/short-proofs/flat-wallet-proof/figures.py), nearly all of it the $q2^{-32}$ of the last test. The caps add $2^{-39}$, the gcd $2^{-96}$ since $\mathsf{G}$ is uniform, and the first line about $(\ell+1)2^{-64}$.

P takes the least nonce that works. Its randomness is derived from a seed, the format digest, a digest of its code, 32 fresh bytes and a digest of all the slots. A prover that retries after an abort also hashes the number of the attempt.

**Record and encoding.** V checks the record, in which the roots follow from the paths. The encoded proof omits what a decoder can rebuild: the helper messages, $\mathsf{s}+\mathsf{A}s$, nonces of at most 8 bits and the low bits of the others, and four coefficients of $h$. It also omits the entry of $P_0$ in each column, which the test equation determines, by the last test of Good. At the shapes of Appendix A, decoding and checking take about 6,000 hash calls, most of them in the search for nonces. The sumcheck sends $n_p=21+4(2N+23)+2\lceil\log_2 2\kappa J\rceil$ elements, or two more with selectors. With $j_2$ strata of the larger size, the encoded proof has

```math
68+16(\nu+2+\ell+n_p+\kappa)+4(8J+k-5)+q(4w-4+16\nu+32\bar{h})+32j_2
```

bytes, where $\bar{h}$ is the height of the smaller strata.

#### Soundness

**Theorem 7 (soundness).** The flat proof is complete on Good, and round-by-round knowledge sound for $\mathsf{Rel}$. The samples are not ground, and have error $\varepsilon_1$, with $\eta=1$, $w'=\lceil w/4\rceil$ and $s_0=3$. Each marked round has error $2^{-132}$, the round of $\gamma$ has $`2^{-g_{\gamma}}\varepsilon_2`$, and the positions have $2^{-g_q}(\frac{a-1}{q})^q/\prod n_s$.

*Proof.* Every step is an identity on an honest table, which gives completeness. For soundness we apply Corollary 3.

*The reader.* A root of $M$ maps under $\varrho$ to a conjugate of $\varpi$, so it has degree at least $4>s_0$ over $F$. Hence $`\Omega^{*}=\Gamma_{ic}/\bar{p}\bmod M`$ is defined on every fraction of norm at most $s_0$. Every element of $K$ is a valid symbol, so $y$ fixes the slots, the pads and a value $`\partial^{*}`$ of $\partial$ before the sumcheck's first challenge. Suppose that the slots are not in $\mathsf{Rel}(x)$. Then (i) a constraint of layer 3 or a glue constraint fails, or (ii) a check constraint of a lower layer fails, or (iii) a public word is wrong.

*The claim becomes false.* In case (i), $`\Phi+\partial^{*}`$ modulo $\mathsf{m}$ is multilinear in the challenges of step 0. It has a nonzero coefficient of $c'$ or $c''$, because the $\varpi^i$ are independent over $`\mathbb{F}_2`$. So outside the bad sets, step 1 compares two different polynomials of degree at most 4, and leaves $\mathrm{err}\ne 0$. Cases (ii) and (iii) enter in the round on the $`A_s^{*}`$, after which the error is

```math
\mathrm{err}+\sum\delta_s(c_s+B_s)+c_3\tilde{R}+c_4\sum c_5^{i_0}c_6^{i_1}\mathrm{err}_i.
```

Here $B_s$ is the folded slice of $U_lB$, $`\mathrm{err}_i`$ is the error in public word $i$, and $\tilde{R}$ is the fold of the next layer's check constraints. If one of those fails, $\tilde{R}$ is nonzero outside one root for each bit folded. The monomials in the $c$'s are distinct, so no term can cancel another. These roots do not add to the marks. Up to this round it is enough that one of $\mathrm{err}$, the partial fold of the check constraints and the $`\mathrm{err}_i`$ is nonzero. A challenge is bad only if it clears all of them, so the bad set lies among the roots of any one that was nonzero.

*It stays false.* Lemma 4 covers the other rounds. The pull-backs and the rewriting in step 3 are identities on bits, and the $`\mathsf{p}_o^{(o)}`$ only move out of $\partial$. In step 4, $\Psi$ has degree at most $8J+2$, and $\Psi=0$ would make $\lambda_0(h)$ the true value of the claim. So if V's check passes, $\mathrm{err}\ne 0$ gives $\Psi\ne 0$.

*The helper messages.* If an opened column disagrees with $z$, then a $\Theta_s$ that passes V's check is false. The columns are fixed before $\rho$, so the combined claim is false for all but $q$ values of $\rho$. In a four-way round, $x^3\mathrm{err}'$ is a polynomial of degree at most 6 whose middle coefficient is $\mathrm{err}$. ∎

#### Zero knowledge

**Theorem 8 (perfect honest-verifier zero knowledge on Good).** Fix any challenges in Good. The helper messages are functions of the rest of V's view of the oracle proof, and that rest is uniform subject to $\lambda_0(h)=v$ and the $q$ tests.

*Proof.* We take the parts of the view in turn. For each we find masks that map onto all its allowed values and leave the earlier parts alone, with fibers whose size does not depend on the witness.

(1) The slice pads determine the $`A_s^{*}`$. (2) Each other pad of steps 1 to 3 determines its own padded element. (3) $`\mathsf{p}_o`$ determines the message of $`\mathsf{S}_o`$. (4) The tails map onto the opened entries of the data and pad rows, since $M(Y(x))\ne 0$ for $x\in F$.

(5) The row $R$ covers $h$, $y'$ and its own opened entries. First, $b_1R_1+R_2$ maps onto the polynomials of degree below $8J$, and $\partial=0$ fixes only $\lambda_0(h)$. To move $y'$ and keep $h$, divide $b_1=b_3u+u'$ and shift $R$ by

```math
R_1=\alpha_1,\qquad R_3=u\alpha_1+\alpha_2,\qquad R_2=b_3\alpha_2+u'\alpha_1,
```

with $`\deg\alpha_i<4`$ and the other $R_c$ free. Since $\psi_R$ is a unit, these shifts reach every $y'$ with the same top. Last, add multiples of the minimal polynomial of $\zeta$ to $R_0$. They keep $h$ and $y'$, and they reach any opened entries of $R$, because the $Y(x_s)$ differ and $4J\ge q+4$.

(6) The rows $P_a$ cover $y$, $z$ and their own opened entries. The polynomial $P=\sum\beta_aP_a$ has $\psi=0$, and takes any values at the $q+\ell$ points $x_s$ and $\xi_j$. To keep those values, let $Z=\prod(X+x_s)$ and shift $P$ by $Z\Xi g$, where $g=\sum\beta_ag_a$ has degree below $k'=k-q-\ell$. This moves $z$ by $`Z\sum\mathsf{G}_ag_a`$. The $q$ tests fix $z$ modulo $Z$, so it remains to reach every multiplier of degree below $k'+\ell-1$. Since the $`\mathsf{G}_a`$ have gcd 1, we can write it as $`\sum\mathsf{G}_au_a`$. Say that $`\deg\mathsf{G}_0=\ell-1`$, and reduce $u_1,u_2,u_3$ modulo $`\mathsf{G}_0`$, adjusting $u_0$. As $\ell-1\le k'$, all four $u_a$ then have degree below $k'$. ∎

### 4.2 Options

Six options refine the one-tree proof. With all but the lean rounds, a pair takes 63–67 kB, against 68–74 kB without options. The first three commit to less.

**Gates in the glue.** An intermediate result of the glue can be recomputed, just as the carries are. Such a *gate* is an uncommitted variable $`g_t=c_t((\sum a_ib_i)_t+\mathrm{rest}_t)`$, where $c_t$ is a constant and $t$ picks a coordinate in $\Upsilon$. It comes from a *defining constraint*, which has a level $`l<3`$. Defining constraints are separate from the sixteen of each call. They have no output and are not part of $\Phi$, and $\mathsf{Rel}$ asks nothing more of them.

The factors $a_i,b_i$ read slots and gates of lower level. The gates that $`\mathrm{rest}_t`$ reads come earlier in the order by level and then index, and gates are opened in the reverse of that order. No gate occurs in a word $W$.

To *open* a gate, at layer $l$, is to replace its weight by weights on its definition. Let $\omega_t$ be $c_t$ times the weight of $g_t$. Then $`\mathrm{rest}_t`$ becomes a rider with weight $\omega_t$. For the products, put $\mathsf{h}=(\omega_0,\omega_1,\omega_2,\omega_0+\omega_1,\omega_1+\omega_2)$. Coordinate $u$ of $a_i$ enters the layer at a position of some call $I$, multiplied by $`\sum_s\mathsf{h}_{u+s}b_{is}/\mathrm{eq}(r,I)`$, and each position of a call is used only once. The weights that come back to the factors' slots join $\mathsf{g}$. For the sake of the division, V refuses $`r_b\in\{0,1\}`$, and Good excludes it.

**Bits.** Single bits of slots may enter forms and words, so that many bits can share a slot. Their weights are collected like $\mathsf{g}$, in lines of their own in step 3.

**Dropped outputs.** In section 4.1 every output appears in a glue constraint, so a slot must hold it even if the circuit file never uses it. Here, any unused output among $o_1,o_2,o_3$ carries a public factor 0 in the $\mathsf{E}$ rounds of layer 3. That takes it out of its glue constraint, in $\mathsf{Rel}$ too, and it needs no slot. The other outputs are *kept*.

**Uniform positions.** In place of strata, at most 16 trees hold $n\le 2^H$ points. V reads $q$ fields of $H$ bits, and refuses any value of $n$ or more. Paths can now share nodes. Good requires that the $Y(x_s)$ are distinct and that the paths need at most a fixed number of siblings, and P arranges both by its choice of nonce.

**Lean rounds.** This option sends more bytes in fewer rounds. $\mathsf{E}$ takes two bits of $I$ at once, marked $\langle 4\rangle$. $\mathsf{H}$ splits four ways, marked $\langle 6\rangle$, with tensor products of $(1,x,x^2,x^3)$. The $\mathsf{S}$ rounds split by 8, 8 and 2, with 15 masks $`\mathsf{p}_o`$.

**Two mask rows.** If $4\ell\le k-q+1$, then $P_0$ and $P_1$ can do the work of all four $P_a$. Let $`M_{\xi}`$ be the product of the conjugates of $\Xi$, and put $`\mathsf{c}_a=M_{\xi}\,\mathrm{pr}(\beta_a\mathsf{G}/\Xi)`$. Good then requires that no two $\xi_j$ are conjugate, that $`\gcd(\mathsf{c}_0,\mathsf{c}_1)=1`$, and that one of $`\mathsf{c}_0,\mathsf{c}_1`$ has degree $4\ell-1$.

**Theorem 9 (options).** With $\mathsf{Rel}$ so extended, Theorems 7 and 8 hold under these options. Uniform positions have error $2^{-g_q}((a-1)/2^H)^q$.

*Proof.* For soundness, $y$ fixes the slots, and so the bits and gates. Everything that reads a gate has passed its weight on before the gate is opened. For products modulo $\mathsf{m}$ we have $`\sum_t\omega_t(ab)_t=\sum\mathsf{h}_{u+s}a_ub_s`$. So opening a gate is an identity, as is moving a bit, and the right-hand factors are fixed before the layer's challenges. The gates behind dropped outputs have no product, so the degree stays 2. The lean rounds are among those of Lemma 4.

For zero knowledge, each new element has its own pad, and we solve for the pads layer by layer, slice pads first. The rule for the nonce reads only challenges. With two mask rows, their contributions to $y$ and $z$ obey

```math
\mathsf{c}_0P_0+\mathsf{c}_1P_1=zM_{\xi}+c(y),\qquad c(y)=M_{\xi}\,\mathrm{pr}\sum\frac{\gamma_jy_j}{X+\xi_j}.
```

The gcd condition forces $\gamma_j\ne 0$ and non-conjugate $\xi_j$, so $c$ is a bijection onto the polynomials of degree below $4\ell$. Thus the left side determines $y$ and $z$, and conversely. Shifts $P_a=Zg_a$ keep the opened entries, and move the left side by $Z$ times any polynomial of degree below $k-q+4\ell-1$. That is every change that the $q$ tests allow. ∎

### 4.3 Three trees

In the one-tree proof of the test circuit, the answers $y$ and the test row $z$ take 7.9 of the 28.1 kB. Both grow with $k$, which keeps us from making the rows longer and the columns shorter. So we let P commit to $y$ and $z$ rather than send them. V uses them only in the $q$ tests, which are linear in both, and a linear claim on committed values is just what step 4 proves.

Take the value proof with the options of section 4.2. Its $k$ can now grow from 1,165 to 3,857, and a column shrinks from 261 entries to 84. Sending $y$ and $z$ would take 25 kB at that size. Committing to them and proving the claim takes 13 kB, and the whole proof falls from 32.4 to 30.5 kB.

The difficulty is timing. The answers single out the witness, so they must be fixed before the sumcheck. But at our low agreement a commitment leaves P many candidates. So the commitment to $y$ gets samples of its own, whose answers *pin* it to one candidate. The new table is small, so 20 to 35 such answers are enough, and P sends them. The test row comes much later and needs a third tree. One more projected-quotient test, at the very end, covers both new trees.

#### The protocol

Three trees can be combined with the options of section 4.2. We always take uniform positions, and our shapes also use gates and bits. The *first table* holds the witness as before, with $32\le\kappa\le 128$ and $k=4\kappa J+4\lceil q/4\rceil+1$. A row must have at most $\kappa$ tails. The *second table* is built in the same way, with $k'=4\kappa'J'$ and no tails, pads, mask rows or salts. Its test has $\eta=s_0=2$ and $`t'_0\ge 3`$. Primes mark its parameters, except that $\gamma'$, $w'$, $y'$ and $D'$ keep their meanings, and $M'$ and $v'$ are defined below.

The second table's rows form two parts, each with its own tree. Part A holds $y$, one answer to a symbol, and its rows have $w_A$ exponents in the samples. Part B holds a polynomial $\hat{z}$, four coefficients to a symbol. For now $\hat{z}=z$, of degree below $k-1$, and $M'=1$. Theorem 11 will change both. V checks every transcript state that P sends.

**Step 0′ (commit to the answers).** After the samples are squeezed, the hash absorbs A's roots in place of $y$. V draws $\ell_A$ samples on A's rows, and P answers them. The lag follows, and then the rest of steps 0 to 3.

**Step 4′ (commit to the test row).** Step 4 runs up to $\gamma$, and the hash absorbs B's roots in place of $z$. V draws $\ell_B$ samples on the rows of A and B together, and P answers them. After $g_q$ bits of grinding, V draws the positions $x_s$.

**Step 5′ (open the first table).** P opens the columns. Now $\Theta_s$ stands for $\Theta(x_s,v_s)$ without its terms in the $y_j$, and is proved as in step 5. The same $\rho$ also combines the $q$ tests. V computes $`v'=\sum\rho^{s+1}M'(x_s)\,\mathrm{pr}\,\Theta_s`$, and the claim is

```math
v'=\sum_s\rho^{s+1}\Big[\hat{z}(x_s)+M'(x_s)\,\mathrm{pr}\sum_j\frac{\gamma_jy_j}{x_s+\xi_j}\Big].
```

**Step 6′ (open the second table).** This claim is $F$-linear in the second table's symbols, with weight 0 on unused ones. So it involves only four Frobenius powers, and $`\mathsf{S}_{64}`$ and $`\mathsf{S}_{32}`$ make it $K$-linear, with weights $B'$. Step 4 then runs on the second table. P sends $h'$, V draws $\zeta'$, and P sends $y''$ for the final claim. After $`g_{\gamma}`$ bits of grinding, V draws independent projections for two test rows, each covering both sets of samples. P sends the two rows. After $`g'_q`$ bits of grinding, V draws $q'$ positions. P opens A and B there, and V tests both rows directly.

#### Soundness

The last test speaks of one fraction on all the rows of the second table, which is named only after B is committed. We must show that its part on A is the one that was pinned before the sumcheck.

A point of the second table joins the columns of A and B at one $x$. Call a fraction on A's rows *pinned* if it has norm $s$ and fits $a'-u$ of A's columns, with $s+u\le 2$, and has zero defect at A's samples and answers. The *array* of a fraction is $`\Gamma_{ic}/\bar{p}`$ modulo the second table's $M$, as in the proof of Theorem 7.

**Lemma (second table).** Let A and B each have at most $n'\ge 3$ columns, and let V accept all the samples.

- (a) Whatever P answers, at most one fraction is pinned, outside a set of A's samples of density $`\varepsilon_A=(\sum_{s+u\le 2}\Lambda'(s,u))^2\,((d'+3+w_A)/|K|)^{\ell_A}`$.
- (b) Let B's samples lie outside Theorem 1's set of density $`\varepsilon'_1`$. Fix any answers, and any claim $(\mathcal{R},\psi,y'')$ as in section 3.2. Outside a set of projections of density $`\varepsilon'_2+\mathsf{w}'_0(3)`$, the following holds if both test rows agree on $a'$ points. The fraction $(p,g)$ named by B's samples exists and meets the claim. Its part on A, in lowest terms, is pinned and has the same array.

*Proof.* (a) Since $`t'_0\ge 3`$, Lemma (fractions and misses) counts the fractions with $s+u\le 2$, and A's columns fix them. Two pinned fractions give a vector $G=g_1p_2+g_2p_1\ne 0$ of degree at most $d'+4$. Put $`\hat{G}_e=\sum_{e_i=e}\beta_iG_i`$. Then $`\sum_ea_j^e\hat{G}_e(\xi_j)=0`$ at each of A's samples $(\xi_j,a_j)$. But some $`\hat{G}_e`$ is nonzero, and unless $\xi_j$ is one of its roots, fewer than $w_A$ values of $a_j$ solve this equation. Sum over the pairs of fractions.

(b) The idea is to treat A's samples as part of the final claim. Extend them by 0 on B's rows. Since V refuses $\xi_j\in L$, they form a claim of gap 4, and so does their direct sum with $(\mathcal{R},\psi,y'')$. By Lemma 2(a), the two test rows apply a uniform linear map to B's samples and to this sum. So for the agreeing set $E$, Theorem 1 gives a fraction $(p,g)$ of norm $s\le 2$, with zero defect at both A's samples and the claim, and with $`0\ne N(E)\subset F[X](p,g)`$. This fraction is fixed before the projections. By Lemma (fractions and misses), it misses $u\ge 3-s$ points of such an $E$ with probability at most $`\mathsf{w}'_0(3)`$.

Let $g^A$ be the part of $g$ on A, and let $\mathsf{d}=\gcd(p,g^A)$, of degree at most 2. At a fitted point $p(x)\ne 0$, and $\mathsf{d}(\xi_j)\ne 0$ because $\xi_j$ has degree 4. So $(p/\mathsf{d},g^A/\mathsf{d})$ has norm at most $s$, fits $a'-u$ columns and has zero defect at A's samples. Its components are the same rational functions as before, and both denominators are units modulo $M$. Hence the array is unchanged. ∎

**Theorem 10 (soundness with three trees).** Theorem 7, as extended by Theorem 9, holds for this protocol, with the following errors in the new rounds. A's samples have error $\varepsilon_A$, and B's have $`\varepsilon'_1`$. The rounds of $\rho$, $`\mathsf{S}_{64}`$, $`\mathsf{S}_{32}`$ and $\zeta'$ are marked $\langle q\rangle$, $\langle 1\rangle$, $\langle 1\rangle$ and $\langle 8J'+1\rangle$. Before grinding, the second table's projections have error $`\varepsilon'_2+\mathsf{w}'_0(3)`$, and its positions have $((a'-1)/2^{H'})^{q'}$.

*Proof.* By part (a) of the lemma, at most one fraction is pinned. Let $`y^{*}`$ be its array, or 0 if there is none, and follow the proof of Theorem 7 as if P had sent $`y^{*}`$. By part (b), if V accepts then B's samples name a fraction, with arrays $y_0$ on A and $z_0$ on B, and $`y_0=y^{*}`$.

Call $z_0$ *false* if it agrees at fewer than $a$ points of the first table. If $`\pi^{*}`$ gives no witness, then $z_0$ is false, as in Corollary 3. It is fixed before the $x_s$, so outside their bad set it disagrees at an opened column. If some $\Theta_s$ is false, the helper messages fail, as in Theorem 7. Otherwise the claim of step 5′ is false for all but $q$ values of $\rho$, and by Lemma 4 and the proof of Corollary 3, V rejects in step 6′.

The bad sets of Theorem 1, and those of the second table's samples, projections and positions, count after every prefix. Those of the rounds from the $x_s$ to $\zeta'$ count whenever $z_0$ is false. The extractor finds $(y_0,z_0)$ from any $a'$ agreeing points of the second table, and then $`\pi^{*}`$ from any $a$ of the first. ∎

#### Leaving out the residue

P still sends the residue $y'$, which takes 2 kB when $\kappa=128$. Suppose that it leaves $y'$ out of the quotient. Then the test row is no longer a polynomial. It has poles at the roots of $\sigma+\zeta$ and of its conjugates, and $y'$ can be read off from those poles. Clearing the denominators lengthens the row by $4\kappa$ coefficients, which are committed rather than sent. All the three-tree shapes of Appendix A use this *merged residue*.

Let $`m_{\zeta}`$ be the minimal polynomial of $\zeta$, with derivative $`\dot{m}_{\zeta}`$, and write $`\mathrm{pr}=\mathrm{Tr}_{K/F}(u_0\,\cdot)`$. Put $`M'=m_{\zeta}(\sigma)`$ and $k^{+}=k+4\kappa$. P sends no $y'$, so V draws $\zeta$ and $\gamma$ in one round. Part B holds $`\hat{z}=M'\,\mathrm{pr}\,\Theta`$, computed with $y'=0$, which has degree below $k^{+}-1$. The condition $\mathrm{top}(y')=h(\zeta)$ becomes

```math
\mathrm{top}(\hat{z}/\gamma')=u_0\,\dot{m}_{\zeta}(\zeta)\,h(\zeta),
```

and this *residue claim* joins the claim of step 5′ with weight 1. The record carries $1/\gamma'$ as a hint, which V checks. The earlier challenges determine the hint, and the hash absorbs it with the message of $`\mathsf{S}_{64}`$ in step 6′.

**Theorem 11 (merged residue).** Evaluate $\varepsilon_1$, $\varepsilon_2$ and $\Lambda$ with $k^{+}$ in place of $k$, and let $t_0\ge 14$, so that $a\ge k^{+}+13$. Then Theorem 10 holds for this variant, with two changes. The first table's samples have error

```math
|K|\,\varepsilon_1+\Big(|K|\sum_{s\le 3,\,u\le 10}\Lambda(s,u)\Big)^2\Big(\frac{k^{+}+4\kappa+4+w'}{|K|}\Big)^{\ell}.
```

The round of $(\zeta,\gamma)$, which we grind by 14 or 15 bits, has error before grinding

```math
\frac{8J+4\kappa+5}{|K|}+\varepsilon_2+\mathsf{w}_0(11)+\mathsf{e}Q^{-4}+\frac{4\ell}{|K|^2}.
```

*Proof.* Lemma (second table) does not depend on what B holds, so it still applies. Now call $z_0$ false also if it fails the residue claim. We show that $z_0$ is false when there is no witness, outside bad sets that count after every prefix.

*One candidate for every $\zeta$.* A sample's term $M'(x)(\langle\varphi,v\rangle+y)/(x+\xi)$ equals $(\langle\varphi,M'(x)v\rangle+yM'(\xi))/(x+\xi)$ plus a polynomial of degree below $4\kappa$. So for each $\zeta$, the test is that of Theorem 1 on the points $(x,M'(x)v)$, with final claim $(\psi,0)$. The samples come before $\zeta$, and we take the union over its $|K|$ values.

Take a fraction $(p',g')$ on those points with norm at most 3, at most 10 misses and no failed sample, and read it as the rows $g'/(p'M')$. Two different readings, for any values of $\zeta$, give a nonzero vector that vanishes at every sample. Counting as in part (a) of the lemma, $`y^{*}`$ leaves at most one reading. Call it $(p_0,g_0)$ in lowest terms, so that $\deg p_0\le 4\kappa+3$. It plays the part of $`\pi^{*}`$ in Theorem 7.

*Agreement gives that candidate.* Suppose that $z_0$ agrees on $a$ points. Theorem 1 gives a fraction $(p',g')$, which has more than 10 misses with probability at most $`\mathsf{w}_0(11)`$, and fails a sample with probability at most $\mathsf{e}Q^{-4}$. Otherwise it reads as $(p_0,g_0)$. For all but $4\kappa+3$ values of $\zeta$ we have $\gcd(p_0,M')=1$. Then $M'$ divides $g'$, and the fraction is $(p_0,M'g_0)$. So $(p_0,g_0)$ has norm at most 3, and a candidate of larger norm is never accepted.

*The residue.* The polynomial $z_0p_0$ and the projected numerator $`p_0M'\,\mathrm{pr}\,\Theta(X,g_0/p_0)`$ agree at $a-10$ points. Both have degree at most $`k^{+}+1<a-10`$, so they are equal. Reduce them modulo $\sigma+\zeta$. The terms of the samples vanish, unless some $M'(\xi_j)=0$. For those $4\ell$ values of $\zeta$, a false $y_j$ moves the top coefficient by a bijective function of $\gamma_j$, so the residue claim holds with probability $1/|K|$. Otherwise only one conjugate of the last term remains, and $\Delta=0$ for $`y'=z_0/(u_0\dot{m}_{\zeta}(\zeta)\gamma')`$. By Lemma 2(b), the residue claim then implies $\Psi(\zeta)=0$. With no witness $\Psi\ne 0$, and it has at most $8J+2$ roots.

The extractor works as before, and divides by $M'$. ∎

#### Zero knowledge and size

Without $z$, a decoder cannot rebuild the entries of $P_0$, so they are sent and Good drops the test for them. The encoded proof instead omits two entries of each opened column of A. Good now requires that the two test equations determine those entries, and that $\gamma'$ is a unit. The first asks that a $2\times 2$ determinant over $F$ be nonzero at each of $q'\le 11$ columns, so an attempt aborts with probability about $q'2^{-32}\le 2^{-28.5}$.

**Corollary 12 (zero knowledge with three trees).** On challenges in Good, V's view is perfectly simulated.

*Proof.* With the merged residue, $`\hat{z}=M'z+M'\,\mathrm{pr}(\{\gamma'y'\}/(\sigma+\zeta))`$. So in both variants the second table is a function of the challenges and of $y$, $y'$ and $z$, which Theorems 8 and 9 simulate. ∎

That is why the second table needs no masks. For the size, let the paths have at most $D_1$ siblings in the first tree and $D_2$ in each of the others, and let A and B have $w''$ rows in all. Put $n_p=23+4(2N+23)+2\lceil\log_2 2\kappa J\rceil$. With the merged residue, without lean rounds, and with the round of $(\zeta,\gamma)$ ground by 14 bits, the encoded proof has

```math
74+16(\nu+4+\ell_A+\ell_B+n_p+\kappa')+4(8J+8J'+2k'-3)+q(4w+16\nu)+q'(4w''-8)+32D_1+64D_2
```

bytes. Grinding that round by 15 bits adds two more.

### 4.4 The product proof

A proof's length grows slowly with its circuit, so one proof of both statements is much shorter than a pair. The product proof gets this saving from the two existing circuit files, by setting them side by side. The one obstacle is that a file has room for four public words, and now there are eight.

As Appendix B describes, a file has a *block* of words for each hash call, and keeps its public words in the message of block 0. We need two files in which block 0 is not *real*, meaning that no glue constraint reads its flags or outputs. Its four BLAKE3 key words are then free to hold the extra public words. A file may store a glue constraint once and repeat it at shifted blocks. Every glue constraint, in every repetition, must stay inside its own file's blocks, and must not read $`M_{5..7}`$ of block 0.

Place the files side by side, sharing the constant 1. In their blocks 0, swap the second file's $`M_{1..4}`$ with the first file's key words, which become $x_5,\ldots,x_8$. Step 0 absorbs all eight public words, and in step 2 form $i$ gets the weight $c_4c_5^{i_0}c_6^{i_1}c_7^{i_2}$. The encoded proof gains 32 bytes. The checker counts the four key words as *named*, like the other public words and those that the glue reads, and requires the four new forms to be their hints $\mathsf{D}$.

**Lemma 13 (product).** On named words, the witnesses of the product file are the pairs of witnesses of the two files. Lemma 6, Theorems 7 to 11, Corollary 12, Proposition 15 and Corollary 16 carry over to the product proof.

*Proof.* The renaming is one-to-one on named words, apart from the shared 1. A block's constraints read only that block. In a block that is not real, put $\mathsf{F}=0$, which meets the selectors and makes $`o_{4+w}=0`$, and compute the outputs from the new message and key. The adder and the AND read neither, so their words stay as they are. In step 2, the new monomials are distinct and have degree at most 4, as the round's mark allows. ∎

The loader's layout for the product is not a product of layouts, so the checker must pass on the product file itself. And a prover must refuse eight public words on any other file, where they would reveal 32 bytes of the witness.

## 5. The non-interactive proof

The Merkle trees and the transcript hash turn the oracle proof into a string. We show that if the proof's hash calls are ideal, a ledger that checks such strings is nearly as safe as one that is handed the witnesses. The argument adapts [the analysis of a short tower of proofs](../recursion/short-proof-tower.md), first to squeezed challenges and then to salts.

### The model

We idealize only the kind of call that the proof makes. The tagged one-block SHAKE128 calls form a *slice* of the inputs of Keccak-f, of density $\nu_0=2^{-264}$. On the slice we put a random function. The slice is ordered, and an inverse call returns the least preimage in it, if there is one. Keccak-f elsewhere, and all other code, is *background*, and can be anything. From here on a *call* is classical and a *query* is quantum, and $C$ counts the calls of all parties.

A call has a *class*, read from its tag, such as "node 5 at height 3". It *names* pairs of a class and a 256-bit value, as that node names its two children. Classes are ranked, and a call names only lower classes, each at most once. The extractor logs all calls, and the *walk* from a call follows its names to logged calls with matching class and digest, and so on down. The *round calls* of the transcript hash form a chain from the format digest. A nonce enters the call that gives the challenge, or the state from which it is squeezed.

A new digest *clashes* if it equals an earlier digest or name of its class. Each logged call gives only one value to clash with, so clashes are as rare as collisions. Everything rests on the following fact.

- (W) Unless it clashes, a new call changes no walk.

So the prefix that a round call's walk reads, with unmatched columns erased, is fixed when the call is made. Its challenge is fresh, just as in the oracle proof.

We state the theorem for any *format*, by which we mean a verifier with the files that its format digest covers. A format must meet two conditions.

- (R) Its oracle proof is round-by-round knowledge sound, with every error at most $2^{-132}$.
- (C) The extracted table decodes to a witness. V reads nothing public but the statement and the hashed files. The relation, the checker and the decoding call no point of the slice.

Its calls must follow four rules.

- (M1) V's calls include the chain, its squeezes, and the paths and blocks of the opened columns. On an accepted string, all but the squeezes have a class, and each digest that V follows is a name. The chain holds the statement, messages, roots and nonces in order. Walks below the roots meet only tree calls. (R) holds even with erased columns, which V refuses.
- (M2) In every log, the walks below the roots of one proof name each class at most once.
- (M3) The format digests are computed first, by $C_0$ calls with no class. If two formats have the same digest, then two different such calls have the same 256-bit value. The first round call holds the format digest as data.
- (M4) A round takes all its challenges from the value of one round call and from squeezes on its state, the uniform 256-bit digest of that value. Squeezes have no class, are not among the $C_0$ calls, and come last in the slice's order. Different pairs of a state and an index give different points.

### Extraction

The ideal ledger has a *box* in place of the proof system. The box accepts a statement only when it is given a witness. It shows the attacker the witnesses of honest parties, and may abort when they ask for a proof.

**Theorem 14 (extraction from an ideal slice).** Take a finite menu of formats of one shape, fixed independently of the random function. Let them meet (R), (C) and (M1)–(M4), with at most $2^{30}$ columns, and with bad sets described by fewer than $2^{86}$ bits. Let P test its witness and run V. Let a classical ledger reach the slice and the proofs only by making and checking proofs. Then for every background, a straight-line simulator turns an attacker on this ledger into one on the ledger with the box. With $\varepsilon=2^{-132}(1+2^{-18})$, the two probabilities of any event of the ledger are related as follows.

- (a) If all access to the slice is classical, $`|P_{\mathrm{real}}-P_{\mathrm{box}}|\le C\varepsilon+C^22^{-257}+C\nu_0+2^{-128}`$.
- (b) With $T$ quantum queries and $`n_{\mathrm{acc}}`$ accepted pairs of a format and a statement, $`\sqrt{P_{\mathrm{real}}}\le 2\delta_0+2\delta_2+\sqrt{P_{\mathrm{box}}+\Phi'^2+C_0^22^{-257}+2^{-128}}`$, and likewise with the two swapped.

Here $\delta_0$, $\delta_2$ and $\Phi'$ are the terms of Theorem 1 of [the short tower](../recursion/short-proof-tower.md), at our $\nu_0$, $`n_{\mathrm{acc}}`$ and $\varepsilon$. The bound in (a) reaches 1 at $2^{128.4}$ calls. For $C\le 2^{80}$, $T\le 2^{65}$ and $`n_{\mathrm{acc}}\le 2^{40}`$, [we compute](../../code/short-proofs/flat-wallet-proof/figures.py) $`\delta_0<2^{-56}`$, $`2\delta_2<2^{-32}`$ and $`\Phi'<2^{-13}+1.0002(2T+2^{40})2^{-66}`$. So the bound in (b) reaches 1 just short of $2^{65}$ queries, which we write as 64.9 bits, rounding down.

*Proof.* We follow the proof of that theorem, and cite the lemmas of its page. Its list, children, check and game are our statement, witness, relation and ledger. Then (R) and (C) make a format admissible, and (W), (M1) and (M2) are what it asks of the calls. The $C_0$ calls come first, so they are simulated exactly, and the format digests are distinct unless two of these calls collide. A round call is *bad* if its walk is a chain from one of those digests, which picks the format, and its value is bad for the prefix read.

Fix the table of all squeezes. Lemma Q is a Chernoff bound with a union over the bad sets, and allows descriptions of $2^{218}2^{-132}=2^{86}$ bits. By that lemma and (M4), for all but a share $2^{-128}$ of the tables, the bad values of any round call have density at most $\varepsilon$.

(a) The simulator logs all calls, squeezes included, and answers inverse calls from the log. Its run parts from the real one only if the preimage is an unlogged point, which costs $C\nu_0$. In its run, given the table, all other new values are uniform, and the $j$-th call has fewer than $j$ values to avoid. With no clash and no bad call, the walks from V's calls read the accepted transcript, and (R) and (C) give a witness. This is Lemma 4(a) there.

(b) The log is now [Zhandry](https://eprint.iacr.org/2018/276)'s compressed oracle, which records queries in superposition. The squeezes come last in the slice's order, so their table can join the background, which Lemma 2 there uses only as a fixed answer. Run the proof for each table, and average. Beyond the classical calls, the simulator reads only tree calls. So keeping its own record of the squeezes costs one more $\delta_0$, by Lemma 2 again, as in the proof of Theorem 1 of [graded towers](../recursion/graded-proof-towers.md). ∎

The flat proof fits this model in all but one place. A call's names must be read from its input. But the salt call at $x$ holds $\upsilon_x+\mathsf{s}+\mathsf{A}s$, and to find the column's digest $\upsilon_x$ there, one needs the key.

**Proposition 15 (extraction for the flat proof).** Take the flat proof, with one tree or three. Let the checker of Lemma 6 pass, let every round have error at most $2^{-132}$, and let each tag serve only one shape. Then, under Theorem 14's other hypotheses on the menu, the prover and the ledger, its bound (a) holds, also for a menu of several shapes.

*Proof.* Section 4 gives (R). For (C), the constraints compute only BLAKE3, and Lemma 6 does the decoding. Expanding an encoded proof is part of checking it, so those calls count in $C$. The classes are (block $j$, $x$), (salt, $x$), (height, index) and (round call $i$), tagged by tree. The format digest is a chain of calls on the slice, made first. A bad set is described by the table and the transcript, in fewer than $2^{35}$ bits. A tree's classes hold their positions, so a walk below the roots names each at most once, which is (M2). For (M4), the samples and the projections are squeezed, by calls that hold the state and an index, and every other challenge is read from the value of a round call. The proof of Theorem 14 uses the single shape only to read a call's class and names from its input. When a tag serves one shape, the tag fixes that reading, so the proof applies to all shapes at once.

Charge the missing name $\upsilon_x$ to the round call $e$ that holds the root above $x$. The walk from $e$ runs back to the key, and down to one salt call at $x$. So $e$ names one value in the class of that column's last block. This value is either fixed when $e$ is made, or undefined until there is a clash. Hence (W) and the count of clashes stand.

With three trees, (W) shows that tree A reads the same from a later state as from its own. Under Theorem 11, one call gives both $\zeta$ and the state from which $\gamma$ is squeezed. Lemma Q covers this round as it stands, with $\zeta$ and the ground bits among the bits $r$ that are read beside the digest. ∎

**Time.** The bounds of Theorem 14 and Proposition 15 count calls and queries, and leave the simulator's time free. So the ledger with the box must be safe against an attacker that has this time as well. The simulator extracts once for each accepted statement that no honest party proved. For the flat proof, it tests up to $n$ logged columns against the test row, at about $\ell w'+w\kappa$ products in $K$ each, and then solves a linear system for the $m$ coefficients of a denominator. Done directly, [this takes](../../code/short-proofs/flat-wallet-proof/figures.out) $2^{33}$ to $2^{38}$ products at the shapes of Appendix A, or up to $2^{78}$ for $2^{40}$ statements. In Theorem 14(b) the record of calls costs more, over $2^{97}$ gates at $C=2^{80}$ (section 6 of [the short tower](../recursion/short-proof-tower.md)).

**Two shapes.** The two proofs of a pair have different shapes. If they share tags, one call can have different names in the two. We then read each proof's roots in its own shape, and a failure of extraction makes the log bad for one of the shapes. Adding the two bounds turns 128.4 into 127.9, and the 64.9 of Theorem 14(b) into 64.4.

A separator in every tag makes the classes disjoint, and nothing is lost. Tags hold the separator and not the shape, so a chain must allow only one shape for each separator, across all versions of its rules. In the three-tree prototype, the value proof has the same separator as the base proofs, so a chain would have to choose between them.

**Quantum attackers (a sketch).** Theorem 14(b) does not cover the flat proof, because of the salts. We expect that it extends, for $C\le 2^{80}$, with two additions to Lemma 3 of [the short tower](../recursion/short-proof-tower.md). The round calls $e$ that have not yet been made classically name values of density $T2^{-256}$. Those that have been made have frozen walks, so their clashes can be read on the final log. The sketch stops at $2^{80}$ calls.

The flat proof would also weigh more on the tower's quantum bounds, whose simulator must repeat the honest parties' hashing. A one-second flat proof makes about [$2^{24}$](../../code/short-proofs/flat-wallet-proof/figures.out) calls, against [$2^{19.3}$](../../code/shared/wallet-proof/times.out) for a base proof. Those bounds also assume a cap of $2^{50}$ calls over 50 years on checking relayed proofs (Appendix B of [the short tower](../recursion/short-proof-tower.md)). It allows all validators together about 1,000 checks of base proofs per second, but only 120 of one-tree flat proofs, and fewer if an attacker grinds junk that decodes slowly.

### Real SHAKE128

Passing from the ideal slice to real SHAKE128 is the random-oracle heuristic. The flat proof's soundness uses it once, as the base proof's does, and the history, batch and block proofs each use it once more. At the top of the tower it has the usual justification, that a black-box attacker's calls can be rerouted to the oracle. We cannot do that for a wallet proof, since the batch proof above it contains SHAKE128 as code. At every level, the heuristic only carries over the probability that an attack on the ledger succeeds, and makes no claim of knowledge (section 5 of [the short tower](../recursion/short-proof-tower.md)).

Our circuits have uncommitted wires. [Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118) show that Fiat–Shamir can fail for such protocols, when a circuit is deep enough to compute its own challenge. So the heuristic is granted case by case, and the flat proof is a new case. We assume it on the same two grounds as for the base proof. The value and signature circuits interpret no program, and they never evaluate Keccak-f on the slice, since they call only BLAKE3. The interactive verifier tests only equations in a field.

Against their attack, the three authors suggest making the hash deeper than the circuit, and the lag of step 0 is a heuristic guard of that kind. Its four empty calls stand against four layers, which leaves no margin. The format digest must also hash the layout in full, in the expanded form of Appendix B.

A prover has several free nonces, and our theorems do not stop a stranger from altering an encoded proof and keeping it valid. So in any ledger, the identifier under which a transaction is signed or mined must not depend on the bytes of its proof. In the tower design only the $\mathsf{wtxid}$ of a version in the mempool depends on them (section 8 of [the specification](../systems/tower-specification.md)).

### Hiding

A Merkle path shows digests of unopened columns, which the oracle proof never shows. The salts make those digests nearly independent of the columns, whatever the hash is. For the proof of section 4.1, Appendix B.1 of [the page on short proofs](short-hash-proofs.md) has a simulator that programs the opened leaves instead, with Keccak-f an ideal permutation and classical calls.

**Corollary 16 (hiding).** (a) With true randomness and any function in place of Keccak-f, $N_p$ attempts are witness indistinguishable up to $\sqrt{2N_pn2^{256-128\nu}}$. Suppose instead that each proof expands its randomness under a fresh uniform 32-byte word that is used nowhere else, at a different input for each attempt. Then add $`2N_p\,\mathsf{prf}`$, where $\mathsf{prf}$ is the advantage against the expansion as a function keyed by that word, for a program that runs the viewer and the provers.

(b) *(A sketch, under the assumptions below.)* With the slice ideal, proofs made from seeded randomness can be simulated by committing to zero data and programming one point of the oracle.

*Proof of (a).* For $s\ne s'$, the pair $(\mathsf{s}+\mathsf{A}s,\mathsf{s}+\mathsf{A}s')$ is uniform. So on average over the key, a leaf's digest has $\chi^2$-divergence at most $2^{256-128\nu}$ from a fixed distribution. By Theorems 8 and 9 and Corollary 12, the distribution of each prefix does not depend on the witness, which covers adaptive challenges. An opened salt depends only on its column and digest. Add the divergences, and use Pinsker's inequality. For seeds, replace the expansion by a random function, one proof at a time, in the world of each witness. The reduction knows the witnesses and computes everything else itself. The attempts of one proof call the function at different inputs, so their randomness is then uniform and independent. ∎

At the shapes of Appendix A, the bound is at most $2^{-161}$ for $2^{40}$ attempts. But the salts of one proof take $16\nu n$ bytes, which is 29–168 MB of true randomness. So our prototypes expand a seed by a chain of SHAKE128 calls, and rely on the term $\mathsf{prf}$, which then dominates the bound. A search for the 32-byte word already makes that term about $C2^{-256}$, or $T^22^{-256}$ by Grover's algorithm. So for $2^{40}$ proofs $`2N_p\,\mathsf{prf}`$ is at least about $2^{-87}$ at $C=2^{128}$ or $T=2^{64}$, and reaches 1 by $T=2^{107.5}$.

*Proof sketch of (b).* The simulator chooses $\zeta$ in advance, commits to a whole table with zero data, and sends uniform sumcheck messages. Its true $h$ then fails the check $\lambda_0(h)=v$. Since $\lambda_0$ kills no nonzero ideal, adding a suitable multiple of $`m_{\zeta}`$ repairs the check and keeps $h(\zeta)$. The simulator programs $\zeta$ into the call with the least working nonce, leaving the ground bits zero, and finishes honestly. Under Theorem 11, that call also determines $\gamma$.

Let each attempt hold a hidden seed or fresh word that is then wiped, let equal inputs give equal bytes, and let each tag serve one shape. Of the pairs in section 2, only those with three trees could qualify, on a chain with no base proofs. We assume two things. First, given the view before $h$, the programmed call takes any one input with probability at most $2^{-256}$. Second, Theorems 14 and 15 of [the hiding analysis of the base proof](../zero-knowledge/masked-proof-hiding.md) extend to the flat proof and to inverse queries, and those queries make collisions no easier to find.

If no hidden word repeats, the distance against $T$ queries is then at most the bound of (a), plus a term for the seed and a term for the programmed point, each $O(T\sqrt{N_p2^{-256}}+CN_p2^{-256})$. With the constants of that analysis, this comes to about $2^{-41}$ for $N_p=2^{40}$, $T=2^{64}$ and $C\le 2^{107}$. If one does repeat, two witnesses with the same digest can share their masks, so we add the probability of a collision. [Hamoudi, Liu and Sinha](https://eprint.iacr.org/2024/360) bound it by $O((C^2+CT^2+T^3)2^{-256})$. With the constants of Lemma 3C of [the quantum tower theorem](../quantum-proofs/tower-quantum-theorem.md), the distance is still about $2^{-41}$ for $C\le 2^{80}$.

Extraction survives for statements that were not simulated. With real SHAKE128, part (b) needs a second use of the heuristic on the same slice. A simulated proof fails the constraints of a batch proof, which compute the real hash.

## 6. Limits, prototypes and related work

**What the 132 bits rest on.** The round errors of one proof sum to about $2^{-125}$, and both tables need Theorem 1. At the Johnson bound, the positions would give 75–84 bits. Published proximity-gap bounds, such as those of [Ben-Sasson et al.](https://eprint.iacr.org/2020/654), give the projection less still. For a single test row over our field their error is no smaller than $2^{-32}$, so they guarantee at most 39 bits with 7 bits of grinding, or 47 with the 15 of the 35.7 kB product proof. The base proof is in the same position, with 37–39 bits (section 6 of [the tower's opening tests](folded-tower-openings.md)).

With separators, the tower would keep [its heuristic bound](short-tower-block.md) against creating value, provided that batch and block proofs keep their own bounds over flat proofs. Whether they do is one of the open problems below.

**How much shorter?** Theorem E6 of [the page on short proofs](short-hash-proofs.md) is a lower bound for two classes of one-tree proofs that are sound against unlimited computation. At the test circuit's size, with $2^{24}$ calls for each tree or grinding, [it says](../../code/short-proofs/short-hash-proofs/lower_bounds.out) that a fifth of all proofs must take at least 14.2 kB in the narrower class and 11.6 kB in the wider. Ours, which are similar but in neither class, take 28.1 kB, or 26.6 with options. Recursion goes further. In Appendices C and F.2 there, proving the verifier of a base pair gives 26.7 kB, and a second such layer 17.1–18.4 kB, for [9.2 to 12 core-seconds](../../code/short-proofs/short-hash-proofs/wrap/run.out). Each layer uses the heuristic once more, mostly on a hash that its own circuit computes, and the result is linkable to the proofs inside it.

**Pitfalls.** Three small changes would undo our protocol.

- The closing and check constraints need their own challenge $c'$ in step 0. Without it, constraint $i<64$ has the weight $\varpi^i$, since $\lambda(0)=1$. If it fails in all $2^N$ calls, it adds $\varpi^i\sum_I\mathrm{eq}(r,I)=\varpi^i$ to $\Phi$ for every challenge. So P commits to a row $R$ with $\partial=\varpi^i$, and the claim is true.
- No call of the tree may read the key. Corollary 16(a) averages over the key for a fixed function. A salt call that read the key could strip the mask from $\upsilon_x$. If it read a 256-bit digest of the key, the proof would need a union over the digests, which multiplies the divergence by $2^{256}$ and turns $2^{-161}$ into $2^{-33}$.
- One proof of both statements must wait for the signature. The masks depend on a digest of all the slots. Rows committed before the signature is known have masks that do not depend on it. If the fresh bytes repeat, as in a restored wallet, two signatures give two sets of positions on the same rows, and $2q$ columns are opened under tails made for $q$.

A fault attack applies to our protocol as it stands, because V does not test that nonces are least. Suppose that P proves the same witness twice with the same fresh bytes, and a fault changes a nonce. Then it can open $2q$ columns under masks made for $q$, which leaks. [Aranha, Orlandi, Takahashi and Zaverucha](https://eprint.iacr.org/2019/956) study such faults in signatures, and [Abdolmaleki et al.](https://eprint.iacr.org/2026/1036) in proof systems.

**The prototypes.** In [our tests](../../code/short-proofs/flat-wallet-proof) on small circuits, cheating provers and altered bytes are refused, and the masks have full rank, less the four field elements that the residue claim fixes. For each of V's checks but the range of positions, which the check of roots implies, some test fails when the check is left out. For one tree, [the extractor of Corollary 3](../../code/short-proofs/flat-wallet-proof/extract.sh) finds a witness for the file in tables that are junk on all but $a$ columns, or whose rows have up to three poles. The simulator of Corollary 16(b) passes with one programmed call and fails without it. No prototype is constant-time.

The one-tree prover does not check its own proof, retry, wipe its memory or bind the network. The provers for sections 4.2 and 4.3 do, though the first reads a non-boolean flag as its bit. The bulk check is a separate program, which we test against the check of single proofs. One shape for each separator is a rule for the chain, which no prover can enforce.

**Lean.** [The Lean development](../../lean/short-proofs/flat-wallet-proof) treats the oracle proof, with a classical prover and uniform challenges, and without hashes, salts or the extractor's time. It proves Theorem 1 with larger constants and for $D'\le D$, Lemma 2, Corollary 3 and the $\chi^2$ step of Corollary 16(a). It proves Theorem 7 for any four layers of gates with glue constraints, and Theorem 8 as equality in distribution with an explicit simulator, for fixed challenges in Good. For 34 shapes of section 4.1, each up to a stated number of rows, the kernel evaluates the bounds of Theorem 1 in that form. They include the first four rows of Appendix A and [every shape that the one-tree prototype lists](../../code/short-proofs/flat-wallet-proof/lean_shapes.out), at its number of rows. So for any tables and domain of these sizes it is proved, with no other hypothesis, that, with the rounds ground as specified above, the probability that a prover who can return to earlier states is accepted while the extractor finds no witness is at most $2^{-132}$ per move. The instances that show the hypotheses can be met have the test circuit's sizes and toy tables: gates that are all zero, one product gate (`flat_closed`), or a check that two bits agree (`simulates_hyps`).

Theorems 10 and 11 are proved in [the development for our commit-first block proof](../../lean/short-proofs/commit-first-block-proof), for the merged residue and any weights on the symbols. They assume a sound sumcheck and, for both tables, the conclusions of Theorem 1 and of Lemma (fractions and misses). [We prove those conclusions](../../lean/short-proofs/flat-wallet-proof/three-trees) for the shapes of 30,518, 29,634, 33,906 and 33,562 bytes, with $2^{-132}$ per move, so only the sumcheck with options remains a hypothesis there. That the pads and the row $R$ are weights of this kind is by inspection. Theorem 9, Corollary 12 and section 5 are argued on paper, and the errors at the other shapes of sections 4.2 and 4.3 are computed.

For checkers written in Lean, Lemmas 5 and 6 are proved in both directions for section 4.1 and joined to Theorem 7. The converse assumes the block constraints for calls whose bit 56 is off. With options, with three trees and for the product, the direction from layout to file is proved, without the clause $M_6=M_7=0$. That a checker passes on a given file is a hypothesis of these theorems, which we check by a run that trusts Lean's compiler. [The checkers pass](../../code/short-proofs/flat-wallet-proof/lean_check.out) on 22 layouts, among them those of all the shapes in Appendix A. They refuse layouts with a changed constraint, slot, constant or gate. A planted term that only adds a constraint is refused by the checker for the converse alone. That Lean's relation is the prototype's is by inspection, for layouts that are well formed as the Lean README describes.

**Related work.** [Feneuil and Rivain](https://eprint.iacr.org/2025/1085)'s SmallWood also proves small statements under one masked low-rate tree, building on their [threshold computation in the head](https://eprint.iacr.org/2023/1573). [Ben-Sasson, Goldberg, Kopparty and Saraf](https://eprint.iacr.org/2019/336) sample outside the domain in DEEP-FRI, and Arnon, Chiesa, Fenzi and Yogev do so for each new oracle in [STIR](https://eprint.iacr.org/2024/390) and [WHIR](https://eprint.iacr.org/2024/1586). WHIR and [Novakovic and Angeris](https://eprint.iacr.org/2025/1187)'s Ligerito commit to a long response, as our second table does. [The analysis of the test](projected-quotient-testing.md) discusses the coding literature.

Descending the layers by sumchecks follows the GKR protocol of [Goldwasser, Kalai and Rothblum](https://doi.org/10.1145/1374376.1374396). Running it on quadratic layers, with padded messages and the pads committed beside the inputs in a Ligero table, is the plan of [Frigo and shelat](https://eprint.iacr.org/2024/2010). Our fold is a relative of the one in [Eagen and Gabizon](https://eprint.iacr.org/2025/385)'s Mercury, and the $\mathsf{S}$ rounds do the job of [Diamond and Posen](https://eprint.iacr.org/2024/504)'s ring switching. [Diamond](https://eprint.iacr.org/2025/1015) makes their commitment zero knowledge and leaves ring switching for later work; our masks $`\mathsf{p}_o`$ hide the corresponding step. [Xie et al.](https://eprint.iacr.org/2019/317) also mask sumchecks. The $\mathsf{E}$ rounds follow [Gruen](https://eprint.iacr.org/2024/108), and the $\mathsf{H}$ rounds the inner-product argument of [Bootle et al.](https://eprint.iacr.org/2016/263)

Our salted leaves resemble [Halevi and Micali](https://doi.org/10.1007/3-540-68697-5_16)'s commitments, which [Unruh](https://eprint.iacr.org/2015/361) discusses. [Chiesa, Manohar and Spooner](https://eprint.iacr.org/2019/834) and [Chiesa and Fenzi](https://eprint.iacr.org/2024/724) prove zero knowledge for compiled oracle proofs. The compilation in section 5 follows [Ben-Sasson, Chiesa and Spooner](https://eprint.iacr.org/2016/116), and section 8 of [the short tower](../recursion/short-proof-tower.md) compares the results on extracting from it, by these and later authors. [Arnon and Yogev](https://eprint.iacr.org/2025/329) propose another guard for Fiat–Shamir, and [Fenzi](https://eprint.iacr.org/2026/1838) extends the attack that motivates the lag.

**Open problems.** Two questions are open: a full proof of the quantum bound, including the honest parties' load, and the soundness of batch and block proofs over flat proofs.

## Appendix A. Shapes

These are the main shapes, named by their statement and the bytes sent. The [scripts](../../code/short-proofs/flat-wallet-proof) list more, and compute the errors in the form with larger constants (section 3.1). The column "Bits" is $-\log_2$ of the bound on the samples' error. A semicolon separates the value and signature proofs where they share a row.

| Proof | Bytes | $\kappa$, $J$ | $k$ | $w$ | $n$ | $\ell$ | $t_0$ | $a$ | $q$ | $g_q$ | Bits |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| One tree, test circuit | 28,132 | 32, 9 | 1,165 | 174 | $23\cdot 2^{16}$ | 201 | 539 | 2,582 | 12 | 22 | 174 |
| One tree, pair | 34,588; 33,600 | 32, 12 | 1,550 | 230; 211 | $18\cdot 2^{16}$ | 242 | 652 | 3,154 | 13 | 22 | 211; 212 |
| One tree, value | 37,732 | 32, 12 | 1,553 | 230 | $22\cdot 2^{14}$ | 217 | 534 | 2,543 | 16 | 19 | 215 |
| One tree, signature | 36,468 | 32, 13 | 1,681 | 196 | $25\cdot 2^{14}$ | 234 | 583 | 2,773 | 16 | 18 | 172 |
| Options, value | 32,437 | 32, 9 | 1,165 | 261 | $11\cdot 2^{17}$ | 213 | 553 | 2,298 | 12 | 14 | 215 |
| Options, signature | 30,181 | 32, 10 | 1,293 | 197 | $12\cdot 2^{17}$ | 232 | 608 | 2,579 | 12 | 16 | 190 |
| Options, value | 34,965 | 32, 14 | 1,809 | 170 | $13\cdot 2^{15}$ | 242 | 618 | 3,024 | 16 | 13 | 172 |
| Options, signature | 32,417 | 32, 12 | 1,552 | 165 | $2^{19}$ | 219 | 570 | 2,702 | 15 | 18 | 140 |
| Three trees, pair | 30,518; 29,634 | 64, 15 | 3,857 | 84; 71 | $2^{21}$ | 620 | 1,635 | 7,417 | 14 | 18 | 152 |
| Three trees, value | 31,990 | 64, 18 | 4,625 | 71 | $2^{20}$ | 678 | 1,648 | 7,842 | 16 | 19 | 138 |
| Three trees, signature | 30,990 | 64, 15 | 3,857 | 71 | $9\cdot 2^{17}$ | 766 | 1,544 | 6,206 | 15 | 6 | 159 |
| Three trees, joined | 33,906 | 128, 12 | 6,161 | 95 | $2^{21}$ | 944 | 2,417 | 11,316 | 15 | 19 | 140 |
| Three trees, joined | 36,190 | 128, 12 | 6,165 | 95 | $6\cdot 2^{17}$ | 992 | 2,048 | 9,553 | 18 | 10 | 219 |

The second tables all have $\kappa'=8$. The last row below is the 33,562-byte product proof, whose first table has the parameters of the 33,906-byte joined proof, apart from the cap $D_1$.

| Bytes | $J'$ | $k'$ | Rows of A, B | $n'$ | $\ell_A$, $\ell_B$ | $`t'_0`$ | $a'$ | $q'$ | $`g'_q`$ | $D_1$, $D_2$ | Bits for A, B |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 30,518 | 3 | 96 | 26, 43 | $7\cdot 2^{16}$ | 22, 24 | 27 | 128 | 10 | 12 | 224, 136 | 143, 374 |
| 29,634 | 3 | 96 | 26, 43 | $7\cdot 2^{17}$ | 24, 25 | 30 | 128 | 9 | 15 | 226, 136 | 185, 294 |
| 31,990 | 3 | 96 | 29, 51 | $6\cdot 2^{15}$ | 21, 22 | 25 | 121 | 11 | 10 | 242, 137 | 233, 345 |
| 30,990 | 3 | 96 | 32, 43 | $6\cdot 2^{15}$ | 21, 22 | 25 | 121 | 11 | 10 | 231, 138 | 233, 346 |
| 33,906 | 5 | 160 | 24, 42 | $5\cdot 2^{16}$ | 33, 35 | 40 | 199 | 11 | 7 | 243, 145 | 180, 405 |
| 36,190 | 4 | 128 | 31, 53 | $2^{18}$ | 27, 28 | 32 | 165 | 11 | 15 | 262, 145 | 231, 340 |
| 33,562 | 4 | 128 | 30, 53 | $9\cdot 2^{16}$ | 29, 29 | 35 | 169 | 10 | 6 | 242, 140 | 182, 169 |

All shapes have $\nu=5$, and $N$ is 11 for the test circuit, 12 for one statement and 13 for both. The value and signature proofs of section 4.1 have $\mathrm{sel}=1$. First tables take $\bar{\mu}=\mathsf{e}$, and second tables $\bar{\mu}=\mu$. With $`g_{\gamma}=7`$, we take $\mu=4\alpha=2^{-126}$ and the least $t_0$ for which $\varepsilon_2\le 2^{-125}$. Under Theorem 11, the round of $(\zeta,\gamma)$ is ground by $g$ bits, and the shapes above have $g=14$. The first table's target is then $\varepsilon_2\le 2^{g-134}$, and $\mu$ is again half of it.

The shapes with options or three trees have uniform positions, with $H=\lceil\log_2n\rceil$, and each round of positions gives 132.0–132.1 bits. Fields that V refuses also make P search, and counting those, P grinds 14–21 bits for its positions. Meeting the caps on siblings costs it 0.3–6.3 bits more, which the error bounds do not count.

## Appendix B. The checker

The loader shrinks a circuit file by eliminating words, so its layout looks quite different from the file. The checker confirms that no constraint was lost. It takes untrusted *hints* that say how to rebuild each word of the file from the layout's variables, and tests that the layout then implies each of the file's constraints.

**Files.** Block $b$ of a *circuit file* holds the outputs $`\mathsf{O}_{0..3}`$ of call $b$, all of the call's words except its wires, and also some further words. The *block constraints* say that $`\mathsf{O}_w=o_w`$ and $`o_{4+w}=0`$ on the true state, with $\mathrm{sel}=1$, and that the check constraints vanish, selectors included. The file's glue constraints are sums of products of $L[\Upsilon]/\mathsf{m}$-forms in any words. The words $`M_{0..7}`$ of block 0 are $(1,x_1,\ldots,x_4,\mathrm{id},0,0)$, where $\mathrm{id}$ is a constant of the shape. A word is *named* if it is one of these eight or a glue constraint reads it. A block is *real* if its $\mathsf{F}$ or one of its outputs is named.

**Hints.** The hints map each word $w$ to $\mathsf{D}(w)$, which is either a form in the layout's variables or a free symbol. Let $`w^{*}`$ be $\mathsf{D}(w)$ if $w$ is named, and otherwise the layout's word $W$. The set $\mathcal{K}$ collects polynomials that vanish on $\mathsf{Rel}$: zero, the coordinates of each call's 13 glue constraints without outputs, and each gate plus its definition. They are taken up to nonzero scalars, and modulo $b^2=b$ for bits. The three glue constraints with outputs are tested by coordinates, and $c_w$ is the linear term of the coordinate that holds $o_w$.

**The tests.** The first two say that the layout is well formed. The others cover the glue, a call's inputs, its outputs and its selectors, in that order.

- (C0a) The blocks fit in $2^N$ calls, and no XOR lists a slot twice. Each gate is defined once, from lower ones, and is in no word $W$. $\mathsf{D}(M_0)=1$.
- (C0b) Each position is used once, and no single bit enters a word of wires. Files and layouts are read in expanded form, and the code also tests its compressed form.
- (C1) Under $\mathsf{D}$, the following lie in $\mathcal{K}$ and have no free symbol: $M_5+\mathrm{id}$, $M_6$ and $M_7$; coordinate 0 of each glue constraint of the file; and two of its coordinate 1, its coordinate 2 and their sum. Public form $i$ is $\mathsf{D}(M_i)$.
- (C2) In a real block, the counter, message and key have $`w^{*}=W`$. So do all the adder words of any block in which $\mathsf{c}$, $\mathsf{c}'$ or $\mathsf{a}$ is named.
- (C3) For a named output, either $o_w$ is kept, with $`c_w=\mathsf{D}(\mathsf{O}_w)`$ and no product, or $`\mathsf{D}(\mathsf{O}_w)`$ is a free symbol of its own. In the second case the output is *fused*.
- (C4a) A real block has $\mathrm{sel}=1$, has $`W=w^{*}`$ on $\mathsf{F}$ and $\mathsf{C}$, and has coordinates that say just $`o_{4+w}=0`$. Or else the glue does the selectors' work, and the block meets all of (C4b)–(C4d).
- (C4b) $W(\mathsf{C})=0$. The variables of $`\mathsf{F}^{*}`$ that reach bits 57–63 take values in a set that $\mathcal{K}$ forces, either by a product $(au+b)(cu+d)$ in one word $u$, with $ac\ne 0$, or by constraints in bits alone.
- (C4c) At each such value, $W(\mathsf{F})$ is $`\mathsf{F}^{*}`$ without bits 57–62. If bit 63 is set, the coordinate of $`o_{4+w}`$ has only the linear term $`\mathsf{D}(\mathsf{C}_w)`$, which has no free symbol.
- (C4d) At each such value, each selector that is set meets one of three conditions. The sum $`\mathrm{src}_{j,w}^{*}+\mathsf{D}(\mathsf{C}_w)`$ is in $\mathcal{K}$. Or an element of $\mathcal{K}$ becomes that sum at this value. Or $`\mathsf{D}(\mathsf{C}_w)`$ is the symbol of a kept, fused output $o$, whose coordinate becomes $`\mathrm{src}_{j,w}^{*}+o`$.

*Proof of Lemma 6.* Take slots in $\mathsf{Rel}(x)$, and give each word $w$ the value of $`w^{*}`$. Under (C4b), the spare words take the value of $\mathsf{D}$. A free symbol takes the value of its output, or 0 if it has none, and unnamed outputs are computed. The elements of $\mathcal{K}$ vanish, so by (C1) the glue constraints hold and the public words are right.

In a real block, Lemma 5 with (C2) and (C4) makes the state the true one for the file's inputs, bit 56 included. The constraints on the $`\mathsf{O}_w`$ hold by (C3). Those on the $`o_{4+w}`$ and the selectors hold by (C4), at the value that the slots take. In the other blocks, put $\mathsf{F}=0$. The adder and the AND remain, in every block. Where (C2) applies to them, their constraints are among the layout's check constraints. Elsewhere $\mathsf{c}$, $\mathsf{c}'$ and $\mathsf{a}$ are not named, and we compute them from $`\mathsf{X}^{*}`$ and $`\mathsf{Y}^{*}`$, with no carry in. ∎

*Sketch of the converse.* The loader only substitutes equations that every witness meets: linear constraints, two-valued words written as bits, and gates. It sets the carries of constant words to their values, and fills idle calls with zeros. So a witness for the file gives an element of $\mathsf{Rel}(x)$.
