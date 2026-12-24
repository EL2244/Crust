# A lattice proof with field challenges lets stateless strangers prove balance

A shielded transaction must show that its hidden values add up. In [Tachyon](../../01-tachyon.md), Zcash's proposed next protocol, each *action* (one spend or one output) carries a 32-byte Pedersen commitment to its value. Validators add the commitments, whoever made them, and a 64-byte signature shows that the sum opens to the public balance. Hash commitments do not add, so without curves the simplest course is to move the sum inside a proof ([Chapter 2](../../02-commitments.md)).

This page takes a case where that is awkward. Several *strangers*, who share no secret or session, want to build one transaction. Each has already proved its own actions, before knowing who its partners will be. Each is also *stateless*: it has a seed, and its files are only a cache that may be lost or copied. Can they show that their hidden values balance, without a second general-purpose proof?

They can, in two flows of messages, using a small lattice proof built for the purpose. It proves linear relations over a field of more than $2^{133}$ elements with a single response. For two to five parties the verifier reads 6.4 to 7.7 kB per party, on top of the proofs that they made earlier. If those proofs are ideal, balance needs only a uniform setup and a random oracle. Hiding rests on Module-LWE, a KEM and symmetric primitives.

## The idea

### An LWE sample has room for a hidden word

Start with a toy over the integers. Let $b=as+E$ be an LWE sample modulo 100, and let $r$ be random between 0 and 6. If $b$ is uniform from 0 to 99, then $7b+r$ is uniform from 0 to 699. Publish its last two digits. They say nothing about the hundreds digit, which is a hidden element of the field with seven elements.

Yet that digit is fixed by $s$, as long as the noise $E$ is small. Say $a=19$, $s=3$, $E=1$ and $r=3$, so that $7b+r=409$ and we publish 09. Someone who knows $s$ computes $7as=399$, finds that the nearest number ending in 09 is 409, and reads off the 4.

In general we multiply a Module-LWE sample over a ring $R$ by a short element $g$, chosen so that $F=R/gR$ is a field, add a random remainder, and divide by the modulus. The fractional part is published, and we call it a *row*. The integer part, taken modulo $g$, gives the row's hidden *word*. The gain from a ring of high degree is that a very short $g$ can give a very large field: in $R=\mathbb{Z}[X]/(X^{128}+1)$, our $g$ has five nonzero coefficients, all $\pm 1$, and gives a field of 138 bits.

### One response proves relations among the words

Collect the prover's secrets in a vector $S=(1,s,\text{noise})$. Each row gives a linear function that sends $S$ exactly to the row's integer part. In the toy the noise is $7E+r=10$, and the function $(133x_1+x_e-9x_0)/100$ sends $(x_0,x_1,x_e)=(1,3,10)$ to 4.

The prover draws a mask $y$, and commits to the fractional parts of these functions at $y$. It receives a challenge $c\in F$, and responds with $z=y+\kappa'S$ for a ring element $\kappa'\equiv c\pmod g$. Adding $\kappa'S$ changes each of these functions by an integer. So the fractional parts stay as they were, and the verifier can check them against the commitment. Meanwhile an integer part that was $\eta$ modulo $g$ becomes $\eta+c\mu$, where $\mu$ is the word. That is a Schnorr response over $F$, and any linear relation among the words can be checked on it.

Only $\kappa'$ modulo $g$ matters, so the prover has a whole coset of responses to choose from. It draws one with roughly Gaussian weights. A rejection step, which uses the exact probabilities of that draw, then removes all but a negligible dependence on $S$.

### Counting makes the words binding

A cheating prover need not have made its rows from any secret, and a lattice proof extracts only a relaxed secret, a short vector divided by a short ring element. Two different relaxed secrets could read two different words from one row.

We exclude this by counting. The prover first posts a *key*, a batch of LWE samples on a public matrix. For almost every matrix, any key at all has a limited number of relaxed secrets, fewer than $2^{476}$ at our parameters. A few further rows then take their vectors $a$ from a hash of the key. Two candidates are so unlikely to agree on those rows that, by a union bound over all pairs, almost every hash output leaves at most one. The survivor fixes the word of every later row that is posted precisely enough. This argument counts bad hash outputs and never rewinds the prover, which is why it extends to quantum queries.

### From the proof to a balance check

Each party publishes an *advert* ahead of time. It holds a key and a row for the party's net value, and comes with an *early proof* that ties this value to the party's notes. Later, someone picks a *roster* of adverts.

In the first flow every two members exchange random words, their *pads*, under a KEM. In the second, each member *answers* a *context*: the roster, the public balance and a message. The answer reveals the member's value plus its pads, with a proof, and it stays locked until the partners have answered too. Anyone can then assemble the answers into the *close*, from which a verifier checks that the padded values, less the pads, add up to the balance.

## What we prove

The model has a uniform setup, a random oracle and static corruption. The early proof is ideal, with extraction error $`\varepsilon_{ext}`$ and zero-knowledge error $`\varepsilon_{zk}`$, and the sampler's tables have error at most $2^{-15}$. Section A defines the other advantages. The statement below evaluates Theorems 1 to 6 [in ball arithmetic](../../code/commitments/field-challenge-stateless-balance/certify.py), with every constant rounded to the safe side.

**Theorem (the bounds at our parameters).** Take a parameter set from the tables of Section F, for rosters of 2 to $K$ parties, and the scheme of Section C.2 with that set's extensions (Section D). Let there be $Q$ oracle queries and $n_h$ honest adverts, each of which receives at most $Q_s\le 2^{64}$ requests. Put

```math
\varepsilon_1=\varepsilon_{zk}+n_h(2\varepsilon_{prf}+3\varepsilon_{prg}+\varepsilon_{lwe})+n_hQ_s2^{-127.9}+2^{-131}+Q^22^{-254}.
```

1. *Balance.* Even if every party is corrupt, an imbalance passes with probability at most $`\varepsilon_{ext}+2^{-130}+Q2^{-129.2}`$, plus $Q^22^{-256}$ if $K\ge 8$. For $K\le 5$ and quantum queries, $Q2^{-129.2}$ becomes $8(Q+1)^22^{-128.9}$. For the two sets that also hide asset types ($K=2,5$, with up to 16 assets in the public balance), the constants $2^{-129.2}$ and $2^{-128.9}$ become $2^{-128.2}$ and $2^{-127.4}$.
2. *Hiding.* Of the honest values, a classical attacker learns only their sum, per asset, in each context that all its honest members have answered. The error is at most $`\varepsilon_1+n_h\varepsilon_{cca}+n_hQ_s(2^{-128}+K\delta_{kem})`$.
3. *Non-malleability.* A classical attacker closes a context that some honest member has not answered with probability at most $\varepsilon_1+n_h2^{-938}+Q2^{-129.2}$.

For one asset, the balance bound [reaches 1/2](../../code/commitments/field-challenge-stateless-balance/limits.out) at about $2^{128}$ classical queries or $2^{62}$ quantum ones if $K\le 5$, and at about $2^{127}$ classical queries if $K\ge 8$. The bounds on hiding and non-malleability reach 1/2 by $Q=2^{126.5}$, through the last term of $\varepsilon_1$. In the hiding bound, a full $2^{64}$ requests cost $2^{-62.9}$ per advert, besides the KEM's failures. The honest parties' own queries then add at most $n_h^22^{-110}$ (Section C.3), which is the larger cost from about $2^{47}$ adverts on. Lean proves the classical bounds of part 1, given the witnesses of the early proofs, and some steps of the rest (Section F.5).

## What it costs

The table gives what the verifier reads per party, without the early proof, when the roster is as large as its parameter set allows. The totals are [measured in a prototype](../../code/commitments/field-challenge-stateless-balance/closes.out), at the fixed length that the scheme uses, and the adverts are [computed](../../code/commitments/field-challenge-stateless-balance/parameters.out).

| Parties | 2 | 3 | 5 | 8 | 16 |
| --- | --- | --- | --- | --- | --- |
| Total, kB | 6.4 | 7.1 | 7.7 | 8.3 | 9.4 |
| Of which the advert, kB | 3.9 | 3.9 | 4.2 | 4.2 | 4.3 |

Hiding the asset type adds 0.5 kB per party for two parties and 0.3 kB for five. In the prototype, whose KEM and early proof are ideal, an answer [takes](../../code/commitments/field-challenge-stateless-balance/closes_times.out) 0.3 to 0.4 s and verifying 6 to 9 ms per party, for up to five parties. With sixteen they take 0.5 s and 17 ms.

The nearest alternative is Construction 3 of [stateless sums among strangers](stateless-sums-balance.md), which runs the same two flows with a hash-based proof. With 128-bit keys, up to eight parties and Keccak as the function inside its proof, it takes 11 to 20 kB per party and answers in only 12 to 39 ms. With the lighter function Xoofff in Keccak's place it takes 7.3 to 8.0 kB, level with ours. But it has no hidden assets and no proved quantum bound. Section G has more comparisons.

## Where it stops

**The setting is narrow.** The scheme helps only when the proofs come before the roster, the parties are stateless, and the close is checked outside any circuit. If the proofs can follow the roster and wallets may keep state, [committed pads](masked-sum-balance.md) add just 40 to 152 bytes per transaction for 2 to 16 parties, with one more exchange. Even in proofs of their own, they take less room on chain than our close once those proofs are merged.

**Hiding needs a partner known to be honest.** If a roster has one honest member, the sum of the honest values is that member's value. Anyone who can get a party to answer a roster of made-up partners, of any size, therefore reads its value, and no transaction has to reach the chain. Overlapping rosters likewise reveal differences of values.

**Statelessness needs exact arithmetic.** Lost files, rollbacks and clones are harmless only if implementations agree bit for bit, as Section C.2 specifies. Running time is outside the model, and it can test a guess of a value. Section E shows this, and attacks our own scheme with one rule at a time left out.

**It does one job.** Each advert fixes the largest roster, holds one asset and needs at least one spend. The close carries no spend authority, and does not name a party who spoils it. The link from a value to its notes still rests on collision resistance.

## What it builds on

Closing value commitments with a binding signature is the pattern of Sapling and Orchard. [Esgin et al.](https://eprint.iacr.org/2019/1287) and [Esgin, Steinfeld and Zhao](https://eprint.iacr.org/2021/545) prove balance on lattices for a single prover, and [Ruffing and Moreno-Sanchez](https://eprint.iacr.org/2017/238) use pairwise pads to balance a transaction among strangers. Our check on the pads and our lock are those of Construction 3 above. The lock is a relative of the all-or-nothing encapsulation that [Chotard et al.](https://eprint.iacr.org/2020/197) define for decentralized functional encryption.

A challenge that matters only as a coset appears, modulo 2, in the BLISS signature of [Ducas, Durmus, Lepoint and Lyubashevsky](https://eprint.iacr.org/2013/383), and [Ducas](https://eprint.iacr.org/2014/874) uses the freedom to choose a good representative. [Devevey, Passelègue and Stehlé](https://eprint.iacr.org/2023/1477) sample such a coset with a Gaussian, in a signature whose mask is shaped by the key. [Gärtner](https://eprint.iacr.org/2024/2052) rejects iteratively, and [Jipeng Zhang et al.](https://eprint.iacr.org/2026/1790) make that practical. [Wang and Ling](https://eprint.iacr.org/2019/660) treat the ratio of our Lemma B2 on one lattice. [Brakerski et al.](https://arxiv.org/abs/1306.0281) make Klein's sampler exact by a one-sided rejection. [Shiduo Zhang et al.](https://eprint.iacr.org/2025/1940) use this for signatures at narrow widths, and [Yan and Zhao](https://eprint.iacr.org/2026/2226) clip the test to save trials.

Reducing modulo a short polynomial is the encoding that [Chen, Laine, Player and Xia](https://eprint.iacr.org/2017/809) use for homomorphic encryption. The commitments of [Baum et al.](https://eprint.iacr.org/2016/997) have a statistically binding mode, and the lattice verifiable random functions of [Esgin, Steinfeld, Liu and Ruj](https://eprint.iacr.org/2022/141) and [Malavolta](https://eprint.iacr.org/2024/643) are other relatives of our rows. We count short vectors as [Nguyen](https://eprint.iacr.org/2019/973) does. [Lyubashevsky and Neven](https://eprint.iacr.org/2017/122) show in their Lemma 2.2 that elements of small maximum norm are units when $q\equiv 5\bmod 8$, and our Lemma A2(d) is the Euclidean form. Posting a key at low precision and correcting the verifier's estimate by a hint follows the compression that [Ducas et al.](https://eprint.iacr.org/2017/633) use in Dilithium. Non-malleability is the lossy-key argument of [Abdalla, Fouque, Lyubashevsky and Tibouchi](https://eprint.iacr.org/2013/856) and [Kiltz, Lyubashevsky and Schaffner](https://eprint.iacr.org/2017/916).

## A. Notation, tools and assumptions

**Ring.** We work in $R=\mathbb{Z}[X]/(X^d+1)$ with $`d\in\{64,128\}`$, and in $`R_{\mathbb{R}}=R\otimes\mathbb{R}`$. A vector $x$ over the ring is identified with its coefficients, and has Euclidean norm $|x|$ and maximum norm $`|x|_{\infty}`$. The *places* of a ring element $x$ are its values $`x_{\iota}`$ at the $d$ complex roots of $X^d+1$. Then $|x|^2$ is the mean of the $`|x_{\iota}|^2`$, and multiplication by $x$ has singular values $`|x_{\iota}|`$. Also $`\mathrm{Norm}(x)=\prod|x_{\iota}|\le|x|^d`$ and $`|xx'|_{\infty}\le|x|\,|x'|`$. Rounding $\lfloor x\rceil=\lfloor x+1/2\rfloor$, div and mod act on coefficients, with nonnegative remainders.

**Field.** We fix $g\in R$ so that $F=R/gR$ is a field, of order $N=\mathrm{Norm}(g)$ and characteristic $p_0>2^{64}$, and write $\phi:R\to F$ for the quotient map. *Words* are elements of $F$, and integers are read in its prime field. A word $r$ with any lift $\tilde{r}$ has the short representative $\mathrm{rep}(r)=\tilde{r}-g\lfloor\tilde{r}/g\rceil$. This does not depend on the lift, and $\mathrm{rep}(r)/g$ has coefficients in $[-1/2,1/2)$.

**Modulus.** The modulus $q\equiv 5\bmod 8$ is a prime that does not divide $N$, so $g$ is a unit modulo $q$. Since $q$ has order $d/2$ modulo $2d$, it splits as $`qR=\mathfrak{p}_1\mathfrak{p}_2`$ into two primes of norm $q^{d/2}$.

**Gaussians.** $`\mathcal{D}_s`$ is the distribution on $\mathbb{Z}$ with weight $\rho_s(x)=\exp(-x^2/2s^2)$. The weight of a set is the sum of the weights of its points.

**Oracle.** $H$ is a random oracle with separated domains, written $`H_{row},H_c,\ldots`$. It is independent of the setup and of the parties' randomness. Its inputs have bounded length, its outputs in $F$ or $R_q$ are exactly uniform, and its digests have 256 bits. A quantum query xors a fixed-length encoding of $H(\xi)$ into its output register. $Q$ bounds the number of queries in every run of a game, including those of honest parties and of the verifier. So a run of the prover counts for all the passes that it may make.

**Assumptions.** Hiding and non-malleability use the following. Each advantage is taken at the running time of the whole game, the honest parties included.

- *Module-LWE.* $`\varepsilon_{lwe}`$ is the advantage in telling pairs $(a,\langle a,s\rangle+E\bmod q)$ from uniform, where $a$ is uniform in $R_q^n$ and all coefficients of $s$ and $E$ come from $`\mathcal{D}_{\sigma}`$. There are up to $Q+M+M_2$ pairs, where $M+M_2$ is the number of rows in an advert. This is decision Module-LWE in normal form, with discrete noise and any number of samples. It is Definition 4.23 of [Langlois and Stehlé](https://eprint.iacr.org/2012/090), whose Lemma 4.24 reduces the problem with a uniform secret to it.
- *Symmetric primitives.* $`\varepsilon_{prf}`$ is the advantage against a PRF, and $`\varepsilon_{prg}`$ the advantage against a pseudorandom generator $`\mathsf{G}=(\mathsf{G}_1,\mathsf{G}_2)`$ that does not query $H$. The PRF outputs a stream of any length, as exact samplers need, and its inputs name their purpose, so that no two uses in Sections C and D share an input. The generator's seeds have 192 bits, against the 256-bit keys of our [profile P1](../../conventions.md#security-bounds). The factor $n_h$ on $`\varepsilon_{prg}`$ cannot be removed. A guess of the seed fixes the advert's string $cw$ (Section C.2) up to a public subspace, the image of $v$ under $M_c$. One lookup then tests it against every advert, so each guess reads some value with probability about $n_h2^{-192}$.
- *A KEM.* It has 256-bit keys, failure rate $`\delta_{kem}`$ and many-challenge IND-CCA advantage $`\varepsilon_{cca}`$ per key. Two encapsulations to an honest key collide with probability at most $2^{-255}$. One key may receive up to $n_hQ_s$ challenges, and all keys together up to $n_hQ_sK$. A hybrid from the usual notion with one challenge would put $n_hQ_sK$ times its advantage in the place of $`n_h\varepsilon_{cca}`$, a loss of 68 bits at $Q_s=2^{64}$ and $K=16$. The attacker sees the keys before it picks its rosters, so $`\delta_{kem}`$ bounds the rate over the coins for each honest key. For a rate $\delta$ that is [averaged over keys as well](../../conventions.md#decryption-failures), read $n_h\delta$ for $`K\delta_{kem}`$. With ML-KEM-1024 the failures [then cost](../../code/commitments/field-challenge-stateless-balance/limits.out) $n_h^22^{-110.8}$ at $Q_s=2^{64}$.

Three lemmas collect the standard tools. The first says that a discrete Gaussian has tails like a continuous one, however coarse its lattice.

**Lemma A1 (Gaussians).** Let $x$ have weight $\exp(-|x|^2/2)$ on a lattice $\mathcal{L}$ of dimension $\ell$, and write $\rho(\cdot)$ for total weight.

(a) $\rho(\mathcal{L}+t)\le\rho(\mathcal{L})$ for every shift $t$.

(b) $`\mathbb{E}\,e^{\langle t,x\rangle}\le e^{|t|^2/2}`$, so $\Pr[|\langle t,x\rangle|>r]\le 2e^{-r^2/2}$ for $|t|=1$ and $r>0$.

(c) Let a real matrix $C$ have squared singular values $`\lambda_{\iota}`$, let $t>0$ with all $`2t\lambda_{\iota}<1`$, and fix a vector $\omega$. Then

```math
\mathbb{E}\,e^{t|C(x+\omega)|^2}\le\prod_{\iota}(1-2t\lambda_{\iota})^{-1/2}\cdot\exp\Big(t|\omega|^2\max_{\iota}\frac{\lambda_{\iota}}{1-2t\lambda_{\iota}}\Big).
```

(d) $\Pr[|x|>2\sqrt{\ell}]\le 2^{-\ell}$.

(e) Put $`\vartheta_b(\xi)=\sum_{j\in\mathbb{Z}}e^{-b^2(\xi+j)^2/2}`$ and $`e(b)=2\sum_{j\ge 1}e^{-2\pi^2j^2/b^2}`$. Then $\vartheta_b(\xi)\in(\sqrt{2\pi}/b)[1-e(b),1+e(b)]$, with the upper end at $\xi=0$. The terms with $|b(\xi+j)|>r$ sum to at most $2e^{-r^2/2}\vartheta_b(0)$.

*Proof.* (a) Poisson summation writes $\rho(\mathcal{L}+t)$ as a cosine series with positive coefficients. In dimension one this is the first part of (e).

(b) Completing the square gives $e^{|t|^2/2}\rho(\mathcal{L}-t)/\rho(\mathcal{L})$. Then use Markov's inequality at $rt$. The same step on $b(\xi+\mathbb{Z})$ gives the rest of (e).

(c) For a standard normal vector $\xi$ we have $`e^{t|y|^2}=\mathbb{E}_{\xi}e^{\sqrt{2t}\langle\xi,y\rangle}`$. By (b) the expectation is therefore at most $`\mathbb{E}_{\xi}\exp(t|C^T\xi|^2+\sqrt{2t}\langle\xi,C\omega\rangle)`$. In singular coordinates this is $`\prod(1-2t\lambda_{\iota})^{-1/2}\exp(t\lambda_{\iota}\omega_{\iota}^2/(1-2t\lambda_{\iota}))`$.

(d) Take $C=I$ and $t=3/8$ in (c). Markov's inequality gives $(2e^{-3/2})^{\ell}$. $\square$

The second lemma does our counting. Put $\mathrm{rk}(\ell)=\sqrt{2\ell/(\ell-1)}$, which falls from 2 towards $\sqrt{2}$ as $\ell$ grows.

**Lemma A2 (points and ideals).**

(a) Among $\ell\ge 2$ points of a ball of radius $r$, some two are within $\mathrm{rk}(\ell)r$ of each other.

(b) In dimension $\ell$, at most $\ell+1$ points of a ball of radius $r$ are pairwise further than $\sqrt{2}r$ apart.

(c) At most $(1+2r/r')^{\ell}$ points of that ball are pairwise at least $r'$ apart.

(d) A nonzero $`x\in\mathfrak{p}_i`$ has $|x|\ge\sqrt{q}$. So every $c\in R$ with $`0<|c|<\sqrt{q}`$ is a unit modulo $q$.

(e) If $\omega\in R^n$ is nonzero modulo $q$, its entries and $q$ generate an ideal $`J\in\{R,\mathfrak{p}_1,\mathfrak{p}_2\}`$. For uniform $a$ and $`G\in\{1,g\}`$, the element $G\langle a,\omega\rangle$ is uniform on $J/qR$.

(f) The lattice $q^{-1}J$ has covolume $1/|J/qR|$ and covering radius at most $d/(2\sqrt{q})$.

*Proof.* Center the ball at 0. (a) The squared distances of the $\ell(\ell-1)/2$ pairs sum to $\ell\sum|x_i|^2-|\sum x_i|^2\le\ell^2r^2$.

(b) Such points have negative inner products. Any $\ell+2$ points have a relation $\sum\lambda_ix_i=0$ with $\sum\lambda_i=0$ and $\lambda\ne 0$. Its positive and negative parts give the same vector, whose squared norm is then a positive combination of negative products, which is absurd.

(c) Compare the volumes of disjoint balls of radius $r'/2$. (d) $|x|^d\ge\mathrm{Norm}(x)\ge q^{d/2}$. (e) The map is a group homomorphism onto $J/qR$.

(f) The covolume is $[R:J]/q^d$. By Minkowski's theorem for a cube, $J$ holds a nonzero $x$ with $`|x|_{\infty}\le\sqrt{q}`$, so $|x|\le\sqrt{dq}$. Nearest-plane rounding in the basis $X^ix$ leaves an error of at most $`\sqrt{d}\,|x|/2`$, which we divide by $q$. $\square$

The third lemma turns a count of bad hash outputs into a security bound.

**Lemma A3 (bad outputs).** (a) Suppose that each input $\xi$ has a set of bad outputs of density at most $\varepsilon$. Let that set depend only on the setup, the parties' randomness, the queries made before $\xi$ is first queried and the values of $H$ at other inputs. Then some classical query returns a bad output with probability at most $Q\varepsilon$. In a game that overwrites $H$ at some inputs, this holds for the original outputs.

(b) Suppose that the bad sets of one domain have density at most $\lambda$, and depend only on the setup and on other domains. Then $Q$ quantum queries find an input of that domain with a bad output with probability at most $8(Q+1)^2\lambda$. In particular, this bounds the probability that one of the verifier's own queries has a bad output.

*Proof.* (a) Neither the bad set of $\xi$, nor the event that the $t$-th new query is $\xi$, depends on $H(\xi)$. Sum over $\xi$ and $t$.

(b) Fix the setup and the other domains. Write $H(\xi)=H_0(\xi)\oplus\chi(\xi)(H_0\oplus H_1)(\xi)$, where $\chi$ indicates a bad output and $H_0,H_1$ are drawn from the good and bad sets. In the Hadamard basis of the output register, a query to $H$ is one controlled phase query to $\chi$. A searcher with unlimited time can run the game and the verifier, and pick out a query of the verifier whose output is bad. Now apply the bound on generic search of [Kiltz, Lyubashevsky and Schaffner](https://eprint.iacr.org/2017/916), Lemma 2.1, which allows each input its own probability up to $\lambda$. $\square$

## B. The proof system

### B.1 Rows, statements, prover and verifier

**Rows.** The prover holds $s\in R^n$, with coefficients from $`\mathcal{D}_{\sigma}`$. A row has a vector $a\in R_q^n$, with a fixed lift to $R^n$, and a *type*. The type gives a multiplier $`G\in\{1,g\}`$, two integer precisions $D$ and $m$, a mask width $s_y$ and a norm bound. A *plain* row has $G=1$ and noise $\epsilon=E$. A *word* row has $G=g$ and noise $\epsilon=gE+\mathrm{rep}(r)$. Here $E$ has coefficients from $`\mathcal{D}_{\sigma}`$, and $r$ is uniform in $F$. Without reducing modulo $q$, put

```math
\Gamma=G\langle a,s\rangle+\epsilon,\qquad h=\lfloor D\Gamma/q\rceil,\qquad u=h\bmod D,\qquad\psi=h\ \mathrm{div}\ D,
```

```math
\hat{t}=\Gamma-q\psi,\qquad\mu=-\phi(\psi).
```

So $\Gamma/q$ has integer part $\psi$ and fractional part $\hat{t}/q$. The row is posted as $u$, which gives the fractional part approximately: $`|\hat{t}/q-u/D|_{\infty}\le 1/2D`$. Proofs reveal the exact $\hat{t}$, so the analysis treats it as public too. The word of a word row is $\mu$. To commit to a chosen word $x$, the prover posts a word row together with the *offset* $x-\mu$.

**Statements.** The *key* $t_1$ is $M$ plain rows, whose vectors form a uniform matrix $A$ from the setup. A second block $t_2$ has $M_2$ rows, whose vectors come from one query $`H_{row}(pp,t_1,cw)`$. Here $pp$ is the public parameters and $cw$ is any string; in Section C it will commit to the party's value. A *statement* holds all rows of $t_1$ and $t_2$, any further rows, and an affine system $L\mu=U$ over $F$ on the vector of words. It fixes the vector and the type of each row. It is *true* for the prover if all its rows are made as above from $s$ and their noise, and their words satisfy the system.

The witness is $S=(1,s,\epsilon)\in\mathcal{Z}=R^{1+n+\text{rows}}$, which has dimension $d_1$ over the integers. Masks and responses $x=(x_0,x_1,x_e)$ have the same three parts. Their widths are $s_0$, $s_z$ and each row's $s_y$, all with rational squares, and we put

```math
\Vert x\Vert^2=|x_0|^2/s_0^2+|x_1|^2/s_z^2+\sum_{\text{rows}}|x_e|^2/s_y^2,\qquad\rho(x)=e^{-\Vert x\Vert^2/2}.
```

We want responses to follow $`\mathcal{D}^{*}`$, which is $\rho$ normalized on $\mathcal{Z}$. Masks come from the sublattice $\mathcal{Y}=gR\times R^{n+\text{rows}}$. Since $S$ begins with 1, the first entry of a response will then be the challenge, modulo $g$.

Each row gives the linear function that we met in the toy. We round it to precision $1/m$, and split it into a fractional part $W$ and a word:

```math
h(x)=\lfloor m(G\langle a,x_1\rangle+x_e-x_0\hat{t})/q\rceil,\qquad W(x)=h(x)\bmod m,\qquad\mathrm{wd}(x)=-\phi(h(x)\ \mathrm{div}\ m).
```

Last, a *kernel* is the prover's way of choosing within a coset: $\mathsf{Kn}(\cdot\mid x)$ is a distribution on $x+gRS$ with a rational mass function.

**Prove** takes a label $lb$. It makes at most $T=2^{13}$ *passes* through these steps, and outputs $\bot$ if none succeeds.

1. Draw $y\in\mathcal{Y}$ with weight $\rho$, and put $W=W(y)$ and $\eta=\mathrm{wd}(y)$. The challenge is $c=H_c(pp,lb,\text{statement},W,L\eta)\in F$, and $\tilde{c}=\mathrm{rep}(c)$.
2. Draw $z\gets\mathsf{Kn}(\cdot\mid y+\tilde{c}S)$. Keep it with probability $\min(1,\varrho)$, for the ratio $\varrho$ below, and otherwise start again.
3. The proof is $z_0$, $z_1$ and one *hint* $h(z)-\lfloor m\bar{h}\rceil$ per row, in a canonical encoding, where $\bar{h}=G\langle a,z_1\rangle/q-z_0u/D$. Start again if one of the verifier's norm checks fails, or if the encoding exceeds a length fixed in $pp$.

The ratio compares the move from $y$ to $z$ with the move back, as in the Metropolis–Hastings rule:

```math
\varrho=\frac{\rho(z)\,\mathsf{Kn}(y\mid z-\tilde{c}S)}{\bar{M}\,\rho(y)\,\mathsf{Kn}(z\mid y+\tilde{c}S)},\qquad\bar{M}=32.
```

A pass with $\varrho>1$ is *clipped*, and the prover never refuses for that reason. The part $z_e$ is not sent. The verifier can compute $\bar{h}$, which estimates $h(z)/m$, and the hint corrects the estimate.

**Verify** uses exact integer arithmetic, with no overflow. It writes $s_f$ for the bound of the key's type and $\beta$ for that of any other row.

1. Check that there is one hint per row, and that $`|z_0|_{\infty}\le\tau`$, $`|z_1|_{\infty}\le Bs_z`$ and $`|\text{hint}|_{\infty}\le m/2`$, for the parameters $\tau$ and $B$. In the sets of Section F the norm checks imply these ranges, so no proof is lost. Check that the coefficients of each $u$ lie in $[0,D)$.
2. Put $c=\phi(z_0)$. For each row put $h=\lfloor m\bar{h}\rceil+\text{hint}$, $f=h/m-\bar{h}$, $W=h\bmod m$ and $`\zeta=-\phi(h\ \mathrm{div}\ m)`$.
3. Let $`f_{key}`$ collect $f$ over the key's rows, and put $`\Vert(z_1,f_{key})\Vert_{*}^2=|z_1|^2/s_z^2+|f_{key}|^2/s_f^2`$. The *norm checks* are $|z_0|\le\tau$, $`\Vert(z_1,f_{key})\Vert_{*}\le B`$, and $|f|\le\beta$ on each other row.
4. Check that $c=H_c(pp,lb,\text{statement},W,L\zeta-cU)$.

**Correctness.** An honest response is $z=y+\kappa'S$ with $\phi(\kappa')=c$, and each row has $G\langle a,s\rangle+\epsilon-\hat{t}=q\psi$. So $h(z)=h(y)+m\kappa'\psi$, which gives $W(z)=W(y)$ and $\zeta=\eta+c\mu$. Hence $L\zeta-cU=L\eta$. Also $\phi(z_0)=c$, so neither $c$ nor $\zeta$ needs to be sent.

**Samplers.** We draw $y_1$, $y_e$, $s$ and $E$ with an exact sampler; the prototype uses that of [Canonne, Kamath and Steinke](https://arxiv.org/abs/2004.00010). Each rejection test is an exact Bernoulli draw, whose probability is a rational times the exponential of a rational. The entry $y_0$ comes from a public table kernel $`\mathsf{K}_0`$ on $gR$, that of Lemma B3 with $S=1$ and start 0. It is kept with probability $`\rho_{s_0}(y_0)/(M_0\mathsf{K}_0(y_0))`$, where the rational constant $M_0$ makes this at most 1. So its distribution is $`\rho_{s_0}`$ conditioned on the support of $`\mathsf{K}_0`$, which misses a mass $\delta_y\le 2de^{-128}$ by Lemma A1(b).

### B.2 Zero knowledge

Two things must hide the words: the rows and the proofs. For the rows, Module-LWE lets us replace each sample by a uniform value, and the argument of the toy does the rest.

**Lemma B1 (a word is independent of its row).** On a word row put $\bar{b}=\langle a,s\rangle+E$. Then $\mu$, $\hat{t}$ and $u$ are functions of $(\bar{b}\bmod q,r)$. If that pair is uniform and independent of some data $\mathcal{V}$, such as the vectors $a$ and the other rows, then $\mu$ is uniform and independent of $(\mathcal{V},\hat{t},u)$. On a plain row, $(\hat{t},u)$ is a function of $\bar{b}\bmod q$, and $\hat{t}\equiv\bar{b}\pmod q$.

*Proof.* Fix $\mathcal{V}$. We have $\Gamma=g\bar{b}+\mathrm{rep}(r)$. If two pairs $(\bar{b},r)$ give the same $\Gamma$ modulo $qg$, then applying $\phi$ shows that they have the same $r$, and canceling $g$ shows that they have the same $\bar{b}$ modulo $q$. There are $Nq^d$ pairs and as many residues, so $\Gamma$ is uniform modulo $qg$. Adding $q\kappa'$ to $\Gamma$ adds $\kappa'$ to $\psi$ and leaves $(\hat{t},u)$ alone. So $(\hat{t},u)$ depends only on $\Gamma\bmod q$, and $\mu$ only on $\Gamma\bmod qg$. Given the residue modulo $q$, $\phi(\kappa')$ is uniform, and it shifts $\mu$. $\square$

The term $\mathrm{rep}(r)$ is essential. Without it, $\Gamma$ is a multiple of $g$, and $\mu=\phi(\hat{t})/q$.

For the proofs, we need a kept response to follow $`\mathcal{D}^{*}`$ whatever $S$ is. With our ratio, the kernel need not be close to any ideal distribution. Every kernel gives $`\mathcal{D}^{*}`$ exactly, apart from the mass that clipping removes.

To measure that mass, run a pass backwards. Draw $`z\gets\mathcal{D}^{*}`$, put $c=\phi(z_0)$, and draw $y\gets\mathsf{Kn}(\cdot\mid z-\tilde{c}S)$. Let $`\delta_{clip}(S)`$ be the probability that $\varrho>1$, where $\varrho=\infty$ if the move from $y$ to $z$ has mass 0.

**Lemma B2 (exact for any kernel).** Let $y$ have weight exactly $\rho$ on $\mathcal{Y}$, and let $c$ be uniform and independent of it. Then step 2 keeps $z$ with probability $`C\mathcal{D}^{*}(z)(1-\chi(z))`$, where $\chi\ge 0$, $`\mathbb{E}_{\mathcal{D}^{*}}\chi\le\delta_{clip}(S)`$ and

```math
C=\frac{\rho_{s_0}(R)}{\bar{M}N\rho_{s_0}(gR)}\le\frac{1}{\bar{M}}.
```

*Proof.* Only the challenge $c=\phi(z_0)$ reaches $z$, and only from a mask $y\in z-\tilde{c}S+gRS\subseteq\mathcal{Y}$. The pair $(y,z)$ is drawn and kept with probability

```math
\frac{\min\big(\rho(y)\mathsf{Kn}(z\mid y+\tilde{c}S),\ \rho(z)\mathsf{Kn}(y\mid z-\tilde{c}S)/\bar{M}\big)}{N\rho(\mathcal{Y})}=C\mathcal{D}^{*}(z)\,\mathsf{Kn}(y\mid z-\tilde{c}S)\min(1,1/\varrho).
```

Sum over $y$. The bound on $C$ is Lemma A1(a), applied to the $N$ cosets of $gR$. $\square$

It remains to find a kernel that almost never clips. We use Klein's sampler, which chooses one Gram–Schmidt coordinate at a time, with Gaussian weights. Let $`\tilde{b}_i`$ be the Gram–Schmidt vectors of the basis $X^igS$, $i=0,\ldots,d-1$, for the norm $\Vert\cdot\Vert$. Write $b_i$ for their norms, and $`\xi_i(x)=\langle x,\tilde{b}_i\rangle/b_i^2`$ for the coordinates of a point. For $i=d-1,\ldots,0$, the sampler draws an integer $j$ by weight, and adds $jX^igS$ to the current point $x$. Ideally $j$ has weight $e^{-b_i^2(\xi_i(x)+j)^2/2}$.

A *table kernel* of error $\eta_0$ uses integer weights instead, which obey three rules at every step of a run whose starting point has norm at most $2^{10}$. The weight is positive if $b_i|\xi_i(x)+j|\le 16$. It is zero if that quantity exceeds 32. And each positive weight is within a factor $e^{\pm\eta_0}$ of a common multiple of the ideal one. If all $`b_i<64`$, such kernels exist for every $\eta_0>0$, and they can be computed, since $b_i^2$ and $\xi_i$ are rational. For other witnesses, and from other starting points, any kernel will do.

The total ideal weight at step $i$ is $`\vartheta_{b_i}(\xi_i)`$, which ripples as the point moves. The rejection step has to absorb these ripples, and together they come to a factor of at most

```math
\mathcal{M}(S)=\prod_i\frac{1+e(b_i)}{1-e(b_i)},
```

which we take to be $\infty$ if some $e(b_i)\ge 1$.

**Lemma B3 (Klein kernel).** Take a table kernel of error $\eta_0$, and let $d_1\le 5400$. If $\bar{M}\ge\mathcal{M}(S)e^{4d\eta_0}(1+2^{-100})$, then $`\delta_{clip}(S)\le 2de^{-128}+2^{-d_1}`$.

*Proof.* Take ideal weights first. The vectors added after step $i$ are orthogonal to $`\tilde{b}_i`$, so the coordinate chosen at step $i$ is $\xi_i$ of the output. Hence $z$ has mass $`\rho(z_{\parallel})/\Pi(z)`$, where $`\Pi(x)=\prod\vartheta_{b_i}(\xi_i(x))`$ and $`z_{\parallel}`$ is the part of $z$ in the real span of $gRS$. That span holds $z-y\in RS$, so the orthogonal parts of $y$ and $z$ agree. By Lemma A1(e), $\varrho=\Pi(z)/(\bar{M}\Pi(y))\le\mathcal{M}(S)/\bar{M}$.

Now take tables. By Lemma A1(b) and (d), except with the stated probability, $\Vert z\Vert\le 2\sqrt{d_1}\le 147$ and all $b_i|\xi_i(z)|\le 16$. Since $\mathcal{M}(S)\le\bar{M}=32$, every $e(b_i)$ is at most $31/33$. With $1+e(b_0)\ge b_0/\sqrt{2\pi}$ this gives $`b_0<5`$, so $\Vert\tilde{c}S\Vert\le db_0/2\le 320$. Also $\Vert y\Vert\le 147+32\sqrt{d}$, so both starting points are in range. Each factor of the forward mass is then at least $e^{-2\eta_0}$ times the ideal one. By the tail bound in Lemma A1(e), and since $`\vartheta_{b_i}(0)\le 32\,\vartheta_{b_i}(\xi)`$, each factor of the reverse mass is at most $e^{2\eta_0}/(1-64e^{-128})$ times the ideal one. Hence $\varrho\le 1$. $\square$

The factor $\mathcal{M}(S)$ depends on neither the challenge nor the chosen words, which are not part of $S$. It does depend on the secret and the noise. The next lemma bounds it for almost all of them, so the prover never has to test or discard a secret.

**Lemma B4 (the rejection constant).** For each $`i<d`$ fix a monic real polynomial $\pi_i$ of degree $i$ and a real $t_i>0$, and put $`w_{i\iota}=|(\pi_ig)_{\iota}|^2`$. Let $`\lambda_{\iota}`$ be $`\sigma^2w_{i\iota}/s_z^2`$ for an entry of $s$, $`\sigma^2w_{i\iota}/s_y^2`$ for a plain row, and $`\sigma^2w_{i\iota}|g_{\iota}|^2/s_y^2`$ for a word row, and suppose that always $`2t_i\lambda_{\iota}<1`$. With the first sum over the entries of $s$ and of the noise, put

```math
\upsilon_i=\frac{|\pi_ig|^2}{s_0^2}+\frac{1}{t_i}\Big(\ln\frac{d}{\delta_T}-\frac{1}{2}\sum_{\text{entries}}\sum_{\iota}\ln(1-2t_i\lambda_{\iota})\Big)+\sum_{\text{word rows}}\frac{d}{4\sigma^2}\max_{\iota}\frac{\lambda_{\iota}}{1-2t_i\lambda_{\iota}}.
```

Let $`\mathcal{M}^{*}=\prod_i(1+e(\sqrt{\upsilon_i}))/(1-e(\sqrt{\upsilon_i}))`$, or $\infty$ if some $e(\sqrt{\upsilon_i})\ge 1$. Except with probability $\delta_T$ over independent $s$ and noise, every witness $S'$ made from a subset of the rows has $`\mathcal{M}(S')\le\mathcal{M}^{*}`$.

*Proof.* The Gram–Schmidt norm $b_i$ is the minimum of $\Vert\pi gS'\Vert$ over monic $\pi$ of degree $i$. So $b_i^2\le\Vert\pi_igS'\Vert^2\le\Vert\pi_igS\Vert^2$. Fix every $r$. A word row has $\epsilon=g\sigma(E/\sigma+\omega)$ with $|\omega|^2\le d/4\sigma^2$. Lemma A1(c) on each entry, with Markov's inequality, shows that $\Vert\pi_igS\Vert^2>\upsilon_i$ with probability at most $\delta_T/d$. Finally, $e(b)$ increases with $b$. $\square$

The simulator will program the oracle, so the hash input must be hard to predict. That follows from a property of $A$ which will also give binding. Put $d_0=(n+M)d$, and take the lattice

```math
\Lambda=\{(z,f)\in R^n\times(q^{-1}R)^M:Az/q+f\in R^M\}
```

with the norm $`\Vert\cdot\Vert_{*}`$. Call $A$ *sparse* if every nonzero point of $\Lambda$ has norm above $\sqrt{2}B'$. Here $B'$, about $1.5B$, is the bound that Lemma B7 gives for extracted vectors. Lemma B8 bounds the probability that $A$ is not sparse.

**Lemma B5 (entropy).** Let $A$ be sparse, and let the key's type have $s_y\le qs_f$ and $2B'-\sqrt{Md}/(2ms_f)\ge 2\sqrt{d_0}$. Then for every $y_0$, each value of $W(y)$ has probability at most $\varepsilon_W=(1+\sqrt{8})^{d_0}(\sqrt{2\pi}s_z)^{-nd}+2^{-d_0}$.

*Proof.* On the key's rows put $f=y_e/q+r'$, where $r'$ is the rounding error and $`|r'|_{\infty}\le 1/2m`$. Then $Ay_1/q+f\in W/m+y_0\hat{t}/q+R^M$, so two pairs $(y_1,f)$ with the same $W$ differ by a point of $\Lambda$. By Lemma A2(c), at most $(1+\sqrt{8})^{d_0}$ such pairs have norm up to $2B'$. By Lemma A1(e), each $y_1$ has probability at most $(\sqrt{2\pi}s_z)^{-nd}$. A larger norm forces $`\Vert(y_1,y_{e,key})\Vert>2\sqrt{d_0}`$, which Lemma A1(d) bounds. $\square$

**The simulator** is given the statement and the values $\hat{t}$ of its rows, but no secret, noise or word. It also makes at most $T$ passes. In each it draws a mask $y$ and a uniform $c$, and runs step 2 of Prove with the dummy witness $S_0=(1,0,0)$ and a table kernel of error $\eta_0$. If $z$ is kept, it forms the proof from $(z,a,\hat{t},u)$, and stops if the checks in step 3 pass. It then sets $H_c$ at the verifier's input to $\phi(z_0)$.

**Lemma B6 (simulation).** Under the conditions of Lemma B5, consider $`n_{\pi}`$ runs of Prove on true statements, with independent randomness that is used nowhere else, and with witnesses that meet the conditions of Lemma B3. Replacing them by the simulator changes any game with classical queries by at most $`n_{\pi}2^{-163}+3Q^2\varepsilon_W`$. If the hash input and the proof also hold a function of $\eta$ and the words, the same holds for a simulator that is given the words.

*Proof.* First, let each pass draw $c$ uniformly and overwrite $H_c$. This shows only if the input was queried before, which has probability at most $Q\varepsilon_W$ in each of at most $Q$ passes.

Next, overwrite only for a pass that outputs a proof. This shows only if a later query meets the input of a discarded pass. In the new game, the rest of the view depends on that pass only through its being discarded, which has probability above 1/2 by Lemma B2. So each pair of a pass and a query costs $2\varepsilon_W$.

Last, the proof, the checks and the hash input $(W,L\eta)=(W(z),L\zeta-cU)$ are functions of $(z,a,\hat{t},u)$ and the statement. Given the words, so is $\eta=\zeta-c\mu$. It remains to compare the distributions of $z$. We have $\Vert\pi gS_0\Vert\le\Vert\pi gS\Vert$ for every polynomial $\pi$, so $\mathcal{M}(S_0)\le\mathcal{M}(S)$ as in the proof of Lemma B4, and Lemma B3 bounds the clipping of both witnesses by one $\delta$. Let $\bar{\delta}\le\delta_y$ be the mass that the sampler of $y_0$ misses. By Lemma B2, a real pass and a simulated pass both keep each $z$ with probability at most $`C\mathcal{D}^{*}(z)/(1-\bar{\delta})`$, and fall short of this by at most $(C\delta+\bar{\delta})/(1-\bar{\delta})$ in total. That bounds their distance. Over $T$ passes it comes to at most $`2^{13}\cdot\frac{33}{32}\cdot 2^{-176.6}<2^{-163.5}`$. $\square$

The challenge of a kept pass is not uniform, as in the accepting form of zero knowledge of [Barbosa et al.](https://eprint.iacr.org/2023/246), Definition 1, who showed how a proof for Fiat–Shamir with aborts must treat the discarded passes. [Devevey et al.](https://eprint.iacr.org/2023/245) found the same gap concurrently. The simulator of Barbosa et al. makes accepted transcripts only. Ours also simulates the number of passes and the output $\bot$, so the bound does not depend on how often a pass succeeds. Devevey et al. analyze a loop with a bounded number of passes, like ours, with a simulator that covers the discarded passes too.

The prover outputs $\bot$ with probability about $`(1-Cr_{pass})^T`$, where $`r_{pass}`$ is the rate at which $`z\gets\mathcal{D}^{*}`$ passes step 3. This rate bears on completeness only, and we measure it. In [the prototype](../../code/commitments/field-challenge-stateless-balance/closes.out) it is 0.50 to 0.68 at a full roster, depending on the set. Section F.2 shows that $\bar{M}C\ge 0.95$, and that even a rate of 0.45 gives a failure probability of at most $2^{-159}$.

### B.3 Binding and soundness

Now the prover is malicious, and its rows are arbitrary strings. Fix a hash input, consisting of a statement, a value $W$ and a vector $\Theta$ in the place of $L\eta$. An *answer* to the challenge $c$ at this input is a proof that passes the norm checks and gives $\phi(z_0)=c$, this $W$, and $L\zeta-cU=\Theta$.

Subtracting two answers will give a relaxed secret, which explains a short multiple of each row. An *opening* of a set of rows that includes the key is a tuple $(c,z,f,I)$. Here $c$ is now a ring element, $z\in R^n$, and each row has an error $f$ and an integer part $I\in R$, such that

```math
c\,u/D=G\langle a,z\rangle/q+f-I,\qquad\phi(c)\ne 0,\quad|c|\le\tau',\quad\Vert(z,f_{key})\Vert_{*}\le B',
```

and $|f|\le 2\beta$ on each row outside the key. The opening's word on a row is $-\phi(I)/\phi(c)$. The fraction $z/c$ plays the part of $s$, and we say that two openings have *one slope* if $c'z=cz'$. Multiplying an opening by $\pm X^i$ keeps its norms, slope and words.

Put $`n_c=\#\{c\in R:|c|\le\tau'\}`$ and $B_z=B's_z$, and write $`\mathrm{vol}_{\ell}`$ for the volume of the unit ball in dimension $\ell$. Throughout, the parameters satisfy $`\sqrt{2}B's_f<1`$, $`1\le\tau'<\sqrt{q}`$ and $`2\tau'B_z<q`$.

The difference of two arbitrary answers could be twice as long as either, and in thousands of dimensions our counts are very sensitive to that length. So we ask for more answers, and pick two that lie close together. Among 17 points of a ball, two are within 1.46 times its radius. The price is that a false statement may have 16 answerable challenges in place of one.

**Lemma B7 (extraction).** Let $`(n^{*},\tau',B')`$ be $(17,2\tau,\mathrm{rk}(17)B)$ or $(165,\mathrm{rk}(4)\tau,\mathrm{rk}(9)B)$. Among answers to $`n^{*}`$ distinct challenges at one input, the difference of some two is an opening of all rows. If these two answer the challenges $c$ and $c'$, its words are $`\mu^{*}=(\zeta-\zeta')/(c-c')`$, and they satisfy $`L\mu^{*}=U`$.

*Proof.* Two answers have the same $W$, so $h-h'=mI$ for some $I\in R$, and $\zeta-\zeta'=-\phi(I)$. Subtracting their equations $f=h/m-\bar{h}$ gives

```math
(z_0-z'_0)u/D=G\langle a,z_1-z'_1\rangle/q+(f-f')-I.
```

Also $`\phi(z_0-z'_0)=c-c'\ne 0`$ and $L(\zeta-\zeta')=(c-c')U$. It remains to find a pair that meets the norm bounds. For the first triple, apply Lemma A2(a) to the points $`(z_1,f_{key})`$.

For the second, color a pair red if $`|z_0-z'_0|>\mathrm{rk}(4)\tau`$. By Lemma A2(a), no four answers are pairwise red. The Ramsey bound $R(4,9)\le\binom{11}{3}=165$ then gives nine answers with no red pair, and two of those have their points $`(z_1,f_{key})`$ within $\mathrm{rk}(9)B$. $\square$

The next lemma is the counting argument. Call $(t_1,cw)$ *straight* if, for every $t_2$, all openings of $(t_1,t_2)$ have one slope.

**Lemma B8 (an unproved key has one slope).** (a) A uniform $A$ is sparse except with probability $\delta_A=\delta^0+\delta'$, where, with $\varsigma=B'\min(s_z,qs_f)/\sqrt{d_0}$,

```math
\delta^0=(4\pi eB^{\prime 2}/d_0)^{d_0/2}s_z^{nd}s_f^{Md}(1+e(1/\varsigma))^{d_0},
```

```math
\delta'=2(1+\sqrt{8/q}B_z)^{nd}(1+\sqrt{8q}B's_f)^{Md}q^{-Md/2}.
```

(b) If $A$ is sparse, every string $t_1$ has at most $n_1=n_c(d_0+1)/2d$ openings, up to the units $\pm X^i$.

(c) If $A$ is sparse, the outputs of $`H_{row}(pp,t_1,cw)`$ for which $(t_1,cw)$ is not straight have density at most

```math
\delta_2=n_1^2\prod_{\text{rows of }t_2}\mathrm{vol}_d\,\big(4\tau'\beta+d/(2\sqrt{q})\big)^d.
```

*Proof.* (a) Put $r=\sqrt{2}B'$, and take a pair $(z,f)$ of norm at most $r$. If it lies in $\Lambda$ with $z=0$, then $f\in R^M$ and $`|f|<1`$, so $f=0$. Otherwise $`0<|z|<q`$, and Lemma A2(e) applies to $z$ with some ideal $J$. If $J=R$, the pair lies in $\Lambda$ with probability $q^{-Md}$. The number of pairs is at most $`e^{d_0/2}\sum\exp(-d_0\Vert(z,f)\Vert_{*}^2/2r^2)`$, a product of one-dimensional sums that Lemma A1(e) evaluates. This gives $\delta^0$. If $`J=\mathfrak{p}_i`$, the entries of both $z$ and $qf$ must lie in $`\mathfrak{p}_i`$, and the probability is $q^{-Md/2}$. Lemma A2(c) and (d) count those pairs, which gives $\delta'$.

(b) Fix $c$. Two pairs $(z,f)$ that open $t_1$ with this $c$ differ by a point of $\Lambda$, so by Lemma A2(b) there are at most $d_0+1$ of them. The $2d$ units act freely on $c\ne 0$.

(c) Take representatives $(c,z)$ and $(c',z')$ of two classes from (b), with $\omega=c'z-cz'\ne 0$. They do not depend on the hash output, and $`|\omega|_{\infty}\le 2\tau'B_z<q`$. If both extend to a row of $t_2$, then eliminating $u$ gives

```math
G\langle a,\omega\rangle/q+x\in R,\qquad x=c'f-cf'.
```

So the random point $G\langle a,\omega\rangle/q$ must fall near $R$, whatever $u$ the prover chooses. By Cauchy–Schwarz, $`|x_{\iota}|^2\le(|c_{\iota}|^2+|c'_{\iota}|^2)(|f_{\iota}|^2+|f'_{\iota}|^2)`$. Put $`\epsilon_{\iota}^2=8\beta^2(|c_{\iota}|^2+|c'_{\iota}|^2)`$, which has mean at most $(4\tau'\beta)^2$. Then $x$ lies in the ellipsoid $\mathcal{E}$ on which the mean of $`|x_{\iota}|^2/\epsilon_{\iota}^2`$ is at most 1.

By Lemma A2(e) and (f), the probability is at most the number of points of $q^{-1}J$ in $\mathcal{E}$, times the covolume. That is the volume of their Voronoi cells, which lie in the sum of $\mathcal{E}$ and a ball of radius $r_0=d/(2\sqrt{q})$. Comparing support functions shows that, for any $t>0$, this sum lies in the ellipsoid with squared axes $`(1+t)\epsilon_{\iota}^2+(1+1/t)r_0^2`$. Take $t=r_0/4\tau'\beta$, and bound its volume by the inequality of arithmetic and geometric means. The rows are independent, and there are at most $n_1^2$ pairs of classes. $\square$

Once the slope is fixed, later rows need no randomness to be binding.

**Lemma B9 (one word per row, for any $a$ and $u$).** If a row has $`4\tau'\beta<1`$, then two openings with one slope give it the same word.

*Proof.* Eliminating $u$ now also cancels $a$, and leaves $c'f-cf'=c'I-cI'\in R$. The coefficients of this element are integers of size at most $`|c'||f|+|c||f'|\le 4\tau'\beta<1`$. So $c'I=cI'$, and we apply $\phi$. $\square$

Fix a straight pair and a block $t_2$, and consider openings that include them. Every word row $(a,u)$ with $`4\tau'\beta<1`$ then has at most one word, its *bound word*, which is a function of $A$, the rows and their vectors. This holds for any number of rows, posted at any time, and the prover never has to prove that its key is well formed.

The condition $`4\tau'\beta<1`$ forces a row to be posted with high precision. A prover with many rows can save bytes by posting them coarsely, so that their words are confined only to a list. A few precise rows, holding random combinations of those words, then single out one member of the list. Section D.2 uses this for large rosters.

A *list row* is a word row that is checked only by $`|f|_{\infty}\le\beta_{\infty}<1/4`$, and opened with the bound $`2\beta_{\infty}`$. Take $R_1$ list rows, with word vector $\mu$. Draw $\chi\in F^{T_0\times R_1}$ by a query whose input fixes $t_1$, $t_2$, $cw$ and these rows. Post $T_0$ *ties*, which are word rows as in Lemma B9 that hold $\chi\mu$ by offsets. Then draw $\chi'\in F^{R_1}$ by a query that also reads the ties and their offsets, and post one more tie for $\chi'\mu$.

**Lemma B10 (ties).** Let $n_L=n_c/2d$. There are bad sets of density at most $n_L^3/(6N^{2T_0})$ for $\chi$ and $1/N$ for $\chi'$ with the following property. If $(t_1,cw)$ is straight and neither output is bad, then all openings that satisfy the $T_0+1$ relations of the ties have the same word vector.

*Proof.* Two openings with one slope and equal $c$ have equal $z$. On a list row, $f-f'=I-I'\in R$ then has coefficients below 1, so it vanishes. Hence the openings give the list rows at most $n_L$ word vectors, and this list is fixed before $\chi$. Call $\chi$ bad if three affinely independent members have the same image, which happens to a given triple with probability $N^{-2T_0}$. The bound words of the ties and their offsets name one fiber of $\chi$, and the members in that fiber lie on a line. Call $\chi'$ bad if it vanishes on the direction of that line. Otherwise the last tie leaves one member. $\square$

The last lemma is for non-malleability. Under Module-LWE an honest key looks uniform, and a uniform key almost never has an opening.

**Lemma B11 (a uniform key has no opening).** Let $A$ and the values $\hat{t}\bmod q$ of the key's rows be uniform and independent. Then $t_1$ has an opening with probability at most

```math
\delta_{op}=n_c\Big(2^{-d_0/2}\delta^0+\delta'+\mathrm{vol}_{Md}\big(B's_f+d\tau'\sqrt{M}/2D+\sqrt{Md}/2q\big)^{Md}\Big).
```

*Proof.* Fix $c$. For $z\ne 0$, fix $u$ and repeat the proof of Lemma B8(a) at radius $B'$. Now $f$ lies in the shifted lattice $cu/D+q^{-1}J^M$, which Lemmas A1(a) and A2(c) allow. For $z=0$, write $u/D=\hat{t}/q+r'$ with $`|r'|_{\infty}\le 1/2D`$, so that $`|cr'|_{\infty}\le\tau'\sqrt{d}/2D`$. Then $c\hat{t}/q$ lies, modulo $R^M$, in a ball of radius $B's_f+d\tau'\sqrt{M}/2D$. By Lemma A2(d) it is uniform on $q^{-1}R^M/R^M$, and we count the points of the ball by cubes of side $1/q$. $\square$

## C. The balance argument

### C.1 Model and games

Party $i$ holds its net value, an integer $v_i\in[-2^{51},2^{51})$, and makes its advert early and alone. A roster is a list of $k$ adverts, sorted by identifier, with $2\le k\le K\le 2^{11}$. The limit $K$ is the *class* of the parameter set. A member's position is its *rank*, and a pair of members is an *edge*. The members run a first flow, which does not involve the $v_i$. Each then answers a context, made of the roster, the public balance $V$ and a message. Anyone may act as the *finisher*, who assembles the close. All channels are public, and parties keep no state. We write Adv for the algorithm that makes an advert, Resp for the one that answers, and Ver for the verifier of a close.

The early proof is a labeled proof about what the advert commits to. It is part of the proof of the party's actions, which ties $v_i$ to notes, and it uses fresh randomness each time. We take it to be ideal: zero knowledge with total error $`\varepsilon_{zk}`$, and exactly extractable with total error $`\varepsilon_{ext}`$. Statements about attackers with unlimited time or quantum queries take $`\varepsilon_{ext}`$ against such attackers.

**Balance.** All parties are corrupt. The attacker wins if Ver accepts and the extracted values have $\sum v_i\ne V$.

**Hiding.** The attacker has to guess a random bit $\mathsf{b}$. It asks for up to $n_h$ adverts, each on a pair of values $(v^0,v^1)$ and under its own *note label*, a string that names the party's notes. It gets the advert of $v^{\mathsf{b}}$. A label keeps its pair, since the notes fix the value. Repeating a label returns the same advert and tag (defined below), with a new early proof. For each advert the attacker makes up to $Q_s\le 2^{64}$ requests to the first flow and to Resp. It chooses every other input, and may repeat requests.

A member of a roster is honest if its advert string is one of these $n_h$. A context is *complete* once every honest member has answered it without refusing, whatever each of them was sent in the first flow. A complete context reveals the sum of its honest values. So if a context whose honest sums of $v^0$ and of $v^1$ differ is about to become complete, the game stops and is decided by a coin toss. The advantage is the distance of the winning probability from 1/2.

**Non-malleability.** With the same oracles and no stopping rule, the attacker wins if Ver accepts a context that some honest member has not answered so far. A refusal is not an answer.

### C.2 The scheme

The scheme has four parts, which we explain before giving its rules.

*The tag links the two proofs.* We want no lattice arithmetic inside the early proof. So the advert commits twice to $v$ and to a random word $w$: once in a string $cw$, made from the generator in the manner of [Naor](https://doi.org/10.1007/bf00196774)'s commitment, and once in two rows. It is then hashed to a word $x_0$, and the party publishes $tag=w+x_0v$. The early proof shows this equation for $cw$, and the lattice proof shows it for the rows. If the two commitments hold different values $v$, only one $x_0$ lets both succeed.

*Pads hide the values.* Party $i$ makes a row for each partner $j$, whose word is the pad $`p_{ij}`$, and proves the value of $`Z_i=v_i+\sum_jp_{ij}`$. The two ends of an edge send each other their pads, and publish only the sum $`P=p_{ij}+p_{ji}`$. Then $\sum Z_i-\sum P=\sum v_i$.

*A challenge checks each edge.* Neither end can prove $P$ alone, since the two pads lie under different keys. So each end makes a second row, whose word $`\nu_{ij}`$ is a *blinder*. They exchange these too, and publish $`\Upsilon=\nu_{ij}+\nu_{ji}`$. The edge is hashed to a word $x$, and each end proves the value of $`Y_{ij}=\nu_{ij}+xp_{ij}`$. If $P$ is wrong, $`Y_{ij}+Y_{ji}=\Upsilon+xP`$ holds for only one $x$.

*A lock protects the answer.* The channels are not authenticated. If answers were sent in the clear, an attacker could forge every pad sent to party $i$, subtract them from its sums $P$, and so strip the party's own pads from $Z_i$. The answer is therefore encrypted under one *share* per partner, derived from the key that $i$ encapsulated to that partner. An honest partner releases the share only when it answers the same context, having seen the same first flow on that edge.

A party needs no state because it derives all its randomness, apart from that of the early proof, from its seed and its inputs. The exact rules follow.

**Public parameters.** $pp$ names the network, the rule set, the class $K$, the ring, $g$, $q$, $A$ and a uniform $`\mathbb{F}_2`$-linear map $M_c$. It names $H$, the PRF, $\mathsf{G}$ and the KEM, with the KEM's key derivation and use of randomness. It also fixes the extensions of Section D, their limit $n_A$ on listed assets, and all distributions, samplers, types, bounds, encodings and lengths. All word rows other than list rows have $`4\tau'\beta<1`$.

Given $pp$, the first flow and all of Adv but the early proof are determined bit for bit. So is Resp, given $pp$ and a *build name* that identifies the implementation.

The *mode* says which extensions apply, and whether the two-party form below does, as it does exactly when $k=2$. The mode is computed from $pp$ and $k$, and never read from a message. It fixes the number, type and length of all rows and words in an advert, a post or a body, and a string of any other shape is not canonical.

**Adv.** The note label consists of the party's input nullifiers, of which there is at least one, and its output commitments.

1. Put $sk=\mathrm{PRF}(seed;pp,v,\text{note label})$. From $\mathrm{PRF}(sk;\cdot)$ derive $s$, a KEM key pair with public key $pk$, the noise of $t_1$ and $t_2$, and the first seed $sd$ for which $`w=\mathsf{G}_2(sd)`$ encodes a word. Here $`\mathsf{G}_2`$ has $\lceil\log_2N\rceil$ bits, and the integers below $N$ encode the words.
2. Put $`cw=\mathsf{G}_1(sd)\oplus M_c(v,w)`$, which has 568 bits, with $v$ written in 52. The block $t_2$ has rows for the chosen words $v$ and $w$, and any plain rows that its parameter set calls for (Section F).
3. The advert is $adv=(t_1,t_2,\text{offsets},cw,H(pk))$. Put $id=H(pp,adv)$, $`x_0=H_{x_0}(pp,adv)\in F`$ and $tag=w+x_0v$.
4. The early proof, labeled $id$, shows knowledge of $(sd,v)$, with $sd$ of 192 bits and $v$ in range, that give $cw$ and $tag$.

**Refusals.** In both flows a party recomputes every $id_j$. It outputs nothing unless its own advert is listed, say at rank $i$, and all of the following hold: $2\le k\le K$; the adverts are canonical; the identifiers are strictly increasing; each $pk_j$ matches its digest; and the keys $t_1$ are distinct, as are the keys $pk$. These tests come before anything is posted. Resp also refuses posts that are not canonically encoded, which anyone can test.

**First flow.** The roster's label is $lab=H(pp,\text{mode},\text{ids})$. For each $j\ne i$, party $i$ does the following.

1. Make two word rows, with vectors $`H_{row}(id_i,lab,j,\cdot)`$ and noise from $\mathrm{PRF}(sk;lab,j,\cdot)$. Their words are $`p_{ij}`$ and $`\nu_{ij}`$.
2. Encapsulate $(ct,kk)=\mathrm{Enc}(pk_j;\mathrm{PRF}(sk;lab,j,pk_j))$, and define $`\mathsf{F}_{ij}(\cdot)=H_{edge}(kk,ct,lab,i,j,\cdot)`$.
3. Send the *post* $`post_{ij}`$. It holds both rows $u$, the ciphertext $ct$, the *seal* $`(p_{ij},\nu_{ij})+\mathsf{F}_{ij}(\mathrm{pad})\in F^2`$, and a 128-bit check $`\mathsf{F}_{ij}(\mathrm{mac},\text{rest of the post})`$.

**Resp** takes the context, the incoming posts and a public nonce. The nonce is a build name, with optional fresh bits, and a build refuses a nonce that does not name it. The empty name stands for the kernel, samplers and tests fixed in $pp$.

1. Put $ctx=H(lab,V,msg)$. The party recomputes its own advert, tag, $pk$ and posts from its seed, and reads none of them from the roster.
2. Decapsulate each incoming post to get a function $`\mathsf{F}'_{ji}`$. Refuse if the post's check fails, and otherwise unseal $(p',\nu')$.
3. For each edge put $`P=p_{ij}+p'`$ and $`\Upsilon=\nu_{ij}+\nu'`$. Form the string $X=(pp,\text{both ranks},\text{both }adv,lab,\text{four }u,P,\Upsilon)$ in rank order, and put $x=H_x(X)$ and $`Y_{ij}=\nu_{ij}+xp_{ij}`$. Put $`Z_i=v+\sum_jp_{ij}`$.
4. Let $L\mu=U$ express the equations for $tag$, all $`Y_{ij}`$ and $Z_i$. The statement is the full string $(adv_i,lab,k,i,\text{all the party's }u,L,U)$. Put $st=H(pp,ctx,\text{statement},\text{all }X,\text{nonce})$, and run Prove with label $ctx$ and randomness $\mathrm{PRF}(sk;st)$.
5. The *body* holds the statement's data, every $(P,\Upsilon)$, and the proof or $\bot$. Pad it to a length fixed by $pp$ and $k$.
6. Put $`sh_{ij}=\mathsf{F}_{ij}(\mathrm{share},ctx,post_{ij},post_{ji})`$, which has 256 bits. Send the body xored with $`H_{lock}(ctx,i,\text{nonce},(post_{ij},post_{ji},sh_{ij})_j)`$, and release the partners' shares $`\mathsf{F}'_{ji}(\mathrm{share},ctx,post_{ji},post_{ij})`$. The posts here are those that the party itself recomputed or received.

**Failures.** A locked $\bot$ is sent only for a failure that the request determines: running out of passes, or $x=0$ in Section D.1. On any other, such as a crash, a timeout or the owner's declining, the party sends nothing, neither body nor shares. Otherwise a retry would put a second body under the same lock. Any part of the true answer that did leave the party counts as the answer.

**Ver** reads the adverts, tags and rows, one $`(P,\Upsilon,Y_{ij})`$ per edge, the $Z_i$ and the proofs.

1. Check the early proofs, each under its label $id$. Check the order of the identifiers, $2\le k\le K$ and $`|V|<2^{63}`$.
2. Make the *shape checks*. Every advert, edge end and statement has exactly the rows of the mode. Every advert, post, answer and close has exactly the layout fixed by $(pp,k,\text{rank})$, under Ver's own $pp$: one term per listed party and edge, words reduced, and nothing left over. All integers are range-checked before norms are taken over $\mathbb{Z}$. The refusals apply the same test.
3. Rebuild $lab$, $ctx$, all vectors, $x_0$, $x$, $L$ and $U$, with $`Y_{ji}=\Upsilon+xP-Y_{ij}`$. Relations name their rows by label, and sums run over the ranks and edges computed from $k$.
4. Verify the $k$ proofs, and check that $\sum Z_i-\sum P=V$ in $F$.

**The two-party form.** At $k=2$ the edge check can be run on the values themselves, so there is no $p$, $P$ or $Z$. Instead $V$ enters $lab$ and $X$, each party proves $Y_i=\nu_i+xv_i$, and Ver sets $Y_2=\Upsilon+xV-Y_1$.

An honest, balanced run is accepted unless a decapsulation fails or a prover outputs $\bot$.

**What a ledger must add.** The theorems hold for any public $msg$, but an identifier $id$ does not bind a party's notes. So a ledger that uses the scheme must put each action in one advert, and compute $msg$ from the transaction so that it covers every nullifier, output commitment and ciphertext, by rank. Only then does non-malleability fix the partners' notes. Also, these adverts carry no spend authority. A ledger that accepts the adverts of [one answer for spend authority and balance](../signing/authority-balance-answer.md) as well must not let ours spend notes that are held under that scheme.

### C.3 Theorems

Balance holds because, after a good setup, every way of cheating in the close needs a lucky hash output. Four hashes matter: the one that draws the vectors of $t_2$, and the challenges $x_0$, $x$ and $c$. In each case the input already fixes what the attacker has committed to, so very few outputs can help.

**Theorem 1 (balance).** Put $`\delta_{cw}=2^{-133}`$, and let $\mathsf{G}$ be any generator that is independent of the setup. In both the general and the two-party form, an attacker with unlimited time wins the balance game with probability at most

```math
\varepsilon_{ext}+\delta_{cw}+\delta_A+Q\max\big(\delta_2,(n^{*}-1)/N\big).
```

With quantum queries the last term becomes $`8(Q+1)^2(\delta_2+(n^{*}+1)/N)`$. If the attacker can pick the setup from several tries, $`\delta_{cw}+\delta_A`$ is multiplied by their number.

*Proof.* Suppose that one string $cw$ comes from two different pairs $(v,w)$ and $(v',w')$. Then $M_c$ takes a prescribed value at a nonzero point, and both are determined by $`\{sd,sd'\}`$ and $v\oplus v'$. All cases with $sd=sd'$ prescribe the value 0 at a point $(v\oplus v',0)$, so they count as a single pair of seeds. This leaves at most $2^{383}\cdot 2^{52}=2^{435}$ cases, each of probability $2^{-568}$. So, except with probability $`\delta_{cw}+\delta_A`$, every $cw$ fixes at most one pair and $A$ is sparse.

We now define the bad outputs. A star marks a bound word, with its offset added if it has one. Where a word is undefined, no output is bad.

- At $`H_{row}(pp,t_1,cw)`$, the bad outputs are those for which the pair is not straight. They have density at most $\delta_2$.
- At $x_0$, the input fixes $(v,w)$ and, if the pair is straight, $`(v^{*},w^{*})`$. If $`v^{*}\ne v`$, the one root of $`w+x_0v=w^{*}+x_0v^{*}`$ is bad.
- At $x$, the input fixes the vectors of its rows, through $id$, $lab$ and the ranks. For straight pairs it therefore fixes their bound words. If $`p_{ij}^{*}+p_{ji}^{*}\ne P`$, the one root of $`(\nu_{ij}^{*}+\nu_{ji}^{*}-\Upsilon)+x(p_{ij}^{*}+p_{ji}^{*}-P)=0`$ is bad. In the two-party form, read $`v_1^{*}+v_2^{*}`$ for the sum of the pads, and $V$ for $P$.
- At $c$, if no opening of the statement satisfies $`L\mu^{*}=U`$, the challenges that have an answer are bad. By Lemma B7 there are at most $`n^{*}-1`$ of them.

Each bad set depends only on the setup and on other domains, so Lemma A3 applies. For quantum queries we sum its part (b) over the four domains.

Suppose that Ver accepts, that extraction succeeds, and that none of Ver's queries has a bad output. By the shape checks, each statement holds all rows of $t_1$ and $t_2$, and the relations for a tag and for an edge read exactly the rows that were hashed into $x_0$ and into that edge's $x$. The final sum has one proved $Z_i$ per rank and one hashed $P$ per edge.

Every pair is then straight, and every statement has an opening that satisfies its system, whose words are the bound words. So $`v_i^{*}=v_i`$, every edge has $`p_{ij}^{*}+p_{ji}^{*}=P`$, and $\sum v_i=\sum Z_i-\sum P=V$ in $F$. Since $`|\sum v_i-V|<2^{64}<p_0`$, equality holds over the integers. $\square$

The bound has no term for hash collisions. The challenges hash the adverts and rows in full, so the proof never has to recover a string from its digest.

The setup may also come from the oracle. The prototype takes $A$ and $M_c$ from further domains of $H$, at a seed that $pp$ names. Suppose that both come from one query, and that the attacker picks its seed. Call its output bad if $A$ is not sparse or some $cw$ has two pairs. Every other query with bad outputs reads $pp$, so Lemma A3 still applies, now to one more domain. Then $`\delta_{cw}+\delta_A`$ leaves the sum, and joins the maximum or the quantum factor. At our parameters it is below the maximum, and it [turns](../../code/commitments/field-challenge-stateless-balance/limits.out) the quantum constants $2^{-128.9}$ and $2^{-127.4}$ into $2^{-128.7}$ and $2^{-127.3}$. Theorems 2 and 3 below hold as stated for a seed that is fixed before the game, since step 6 of their proofs can then set $A$ in that domain at the start.

For hiding, the lock keeps a body unreadable until its context is complete. The pads between honest members then make their $Z_i$ uniform, apart from their sum. The proof removes the cryptography one layer at a time, until only this piece of linear algebra is left.

The next two theorems assume that every build uses a table kernel of error $\eta_0$, and that $`\bar{M}\ge\mathcal{M}^{*}e^{4d\eta_0}(1+2^{-100})`$. Here $`\mathcal{M}^{*}`$ is the bound of Lemma B4 for the rows of a full roster, at $\delta_T=2^{-128}$. They also assume $d_1\le 5400$ and the two inequalities on the parameters in Lemma B5. Put

```math
\varepsilon_1=\varepsilon_{zk}+n_h(2\varepsilon_{prf}+3\varepsilon_{prg}+\varepsilon_{lwe})+n_hQ_s(2^{-128}+2^{-163})+\delta_A+3Q^2(2^{-256}+\varepsilon_W).
```

**Theorem 2 (hiding).** With classical queries, the advantage in the hiding game is at most $`\varepsilon_1+n_h\varepsilon_{cca}+n_hQ_s(2^{-128}+K\delta_{kem})`$.

*Proof. Step 1: the seeds.* Replace both layers of the PRF by random functions, and simulate the early proofs. Now $sd$ is used only in $\mathsf{G}$. Replace $\mathsf{G}(sd)$ by a uniform string, conditioned on its second part encoding a word, an event of probability $p_U>1/2$. A test with advantage $\varepsilon$ between the two conditioned distributions gives a test of $\mathsf{G}$, which tosses a coin outside the event. The event's own probability differs by at most $`\varepsilon_{prg}`$, so $`p_U\varepsilon\le 1.5\varepsilon_{prg}`$, and the cost is $`3\varepsilon_{prg}`$ per advert. Now $cw$ and $w$ are uniform and independent of $v$.

*Step 2: collisions.* Stop the game in any of three events.

- Two queries give one digest. This has probability at most $Q^2/2^{257}$.
- An honest $cw$ or $id$ appears in its slot of a query to $`H_{row}`$, or of a query for an identifier, before it is made. Each pair of a query and an advert costs just over $2^{-256}$, and $2n_h\le Q$, so the total is at most $Q^2/2^{256}$.
- Two encapsulations by honest parties to one honestly generated key collide, which costs $Q^2/2^{256}$.

Then $lab$ names one mode and roster, $ctx$ one context and $st$ one statement, and the only key accepted for an honest $adv_j$ is $pk_j$. An advert that copies only part of an honest one counts as corrupt, and everything sent to it is computed as specified.

*Step 3: the seals.* A ciphertext between honest members has fresh randomness for each $(lab,i,j)$. Let its receiver look the key up instead of decapsulating, at a cost of $`\delta_{kem}`$ each. Then replace these keys by uniform strings, one receiver at a time, sending all other ciphertexts to the decapsulation oracle. Replace $`H_{edge}(kk,ct,\cdot)`$ by a private table. A query names $ct$ and, through $lab$ and the rank, its receiver. So it guesses at only one key, which makes the cost $Q2^{-256}$.

Next let the receiver refuse any post that carries such a $ct$ and is not the true post for its own $(lab,i,j)$. Other parties decapsulate that $ct$ as usual. The games differ only if every such post in a request passes its check, a table value that is never output. So this costs $2^{-128}$ per request. The value $`\mathsf{F}_{ij}(\mathrm{pad})`$ is now used only once. So seals between honest members are uniform, and their receivers look the words up.

*Step 4: the locks.* Distinct requests that Resp answers have distinct inputs to $`H_{lock}`$. A repeated request has the same body, $\bot$ included, because Resp is deterministic. So each value of $`H_{lock}`$ covers one body.

Take an answer of $i$, and an honest partner $j$. The share $`sh_{ij}`$ is a table value. It is output only if $j$ answers $ctx$ on the true $`post_{ij}`$, and then with the true $`post_{ji}`$ as input. If all the honest shares of an answer have been output already, or it has none, answer as specified. Otherwise send a uniform string as the locked body. When the last of those shares is output, compute the body and set $`H_{lock}`$ to match.

The change shows only on a query that holds a share not yet output. A query names the context and posts that it concerns, so this costs $Q2^{-256}$. Call a body *open* once it has been computed. An open body has a complete context, and true posts on its honest edges. Refusals and released shares depend only on public data, the tables, and decapsulations of the attacker's ciphertexts.

*Step 5: the proofs.* For each advert and each $t\le Q_s$, draw in advance the noise of all rows of a full roster, to be used for the advert's $t$-th new $lab$, partner by partner in rank order. By Lemma B4, all $n_hQ_s$ witnesses meet the conditions of Lemma B3, except with probability $n_hQ_s2^{-128}$. Each $st$ has one true statement and independent randomness, and is proved once. So Lemma B6 lets us simulate the proofs. By Lemma B1, $s$ and $E$ now occur only in the samples $\bar{b}\bmod q$.

*Step 6: the rows.* Apply Module-LWE to one advert at a time. For advert $i$, the challenge samples supply $A$, the output $`H_{row}(pp,t_1,cw)`$ and every later output $`H_{row}(id_i,\cdot)`$. These inputs are new, by step 2. Each vector meets only one noise, because both are derived from the same label. Later adverts use their own secrets with the same $A$. After $n_h$ such steps every $\bar{b}$ is uniform. So all words are uniform, and independent of each other and of all $(a,\hat{t},u)$.

*The last step.* The offsets are uniform, because the words of their rows are, and $tag$ is uniform because $w$ is. Fix $lab$. The words sent to corrupt members, and the values unsealed from them, do not involve the bit $\mathsf{b}$. On an honest edge $`i<j`$, the map

```math
(p_{ij},p_{ji},\nu_{ij},\nu_{ji})\mapsto(p_{ij},P,\Upsilon,Y_{ij})
```

is a bijection, since $(P,\Upsilon)$ gives $x$. Also $`Y_{ji}=\Upsilon+xP-Y_{ij}`$, and these values are the same in all open bodies of $lab$. So each honest edge keeps one uniform pad $`p_{ij}`$ that is independent of what is published about the edge.

Up to terms that we have accounted for, $Z_i$ is $`v_i+\sum_{j>i}p_{ij}-\sum_{j<i}p_{ji}`$, with sums over honest $j$. The pads map linearly onto the vectors that sum to zero, so the vector of these values is uniform given the honest sum. In the two-party form, $(\nu_1,\nu_2)\mapsto(\Upsilon,Y_1)$ is a bijection and $Y_2=\Upsilon+x(v_1+v_2)-Y_1$; with a corrupt partner, the honest sum is the value itself.

The game needs these values only for open bodies, where the honest sums of $v^0$ and $v^1$ agree. Different labels $lab$ use independent words, and $st$, the proofs and the repeats are functions of open data. So the view does not depend on $\mathsf{b}$. The costs of the collisions in step 2, and of guessing a key or a share in steps 3 and 4, sum to $(2.5Q^2+2Q)2^{-256}$, which $\varepsilon_1$ covers because one advert already makes four queries. $\square$

The requests themselves count in $Q$, at $2^{13}$ passes each. But no event of probability about $2^{-256}$ in steps 2 to 4 involves $H_c$, and neither do the advert's four queries. So the term $3Q^22^{-256}$ need count only the queries to other domains, and a request makes [fewer than $2^8$](../../code/commitments/field-challenge-stateless-balance/limits.out) of those for $K\le 16$, in every mode. By themselves, $n_h$ adverts with $2^{64}$ requests each make this term at most $n_h^22^{-110}$, which reaches 1/2 at $n_h=2^{54.5}$. The term in $\varepsilon_W$ counts the passes too, but $\varepsilon_W\le 2^{-2559}$ in every set of Section F.

To close a context that an honest member has not answered, the attacker must make a proof under that member's key. Under Module-LWE it cannot tell that key from a uniform one, and under a uniform key almost no challenge has an answer.

**Theorem 3 (non-malleability).** With classical queries, an attacker wins the non-malleability game with probability at most $`\varepsilon_1+n_h\delta_{op}+Q(n^{*}-1)/N`$.

*Proof.* A win gives an accepted proof, labeled $ctx$, of a statement that holds an honest $adv_i$ which has not answered $ctx$. This event can be tested in every game. Apply steps 1, 2, 5 and 6 above, with each body computed at once. By Lemma B11 no honest key now has an opening, except with probability $`n_h\delta_{op}`$. At an input of $H_c$ whose key $t_1$ has no opening, call a challenge bad if it has an answer. By Lemma B7 at most $`n^{*}-1`$ are bad. The simulator overwrites an input that holds $adv_i$ only if it carries a context that $adv_i$ has answered. So the winning input keeps its original output, which is bad. Apply Lemma A3(a). $\square$

Two questions remain open. The first is hiding and non-malleability against quantum queries. Step 6, for one, answers each new query $`H_{row}(id_i,\cdot)`$ with a fresh Module-LWE sample, which presumes classical queries. The second is strong unforgeability, which would exclude a second proof for a context that has been answered.

## D. Extensions

There are three extensions. The first hides which asset each party holds, and the other two make large rosters cheaper. A parameter set uses none of them, the first on its own (Theorem 4), the second on its own (Theorem 5), or the second and third together (Theorem 6).

The first and third need a few fresh words for each answer. These come from *late rows*, which are made in Resp, with vectors $`H_{row}(id_i,st,\cdot)`$ and noise from $\mathrm{PRF}(sk;st,\cdot)$. The digest $st$ omits the late rows and everything computed from them, while the statement that is hashed into $c$ gains both them and $st$. Ver must now recompute $st$, so a nonempty nonce goes on chain.

Late rows multiply the number of witnesses, so they need a stronger hypothesis. With them, Theorems 2 and 3 assume the inequality on $\bar{M}$ with the late rows included in $`\mathcal{M}^{*}`$, and with $\delta_T=2^{-192}$. In step 5 of the proof of Theorem 2 we then also draw in advance the late noise for the $t'$-th new $st$. The union bound over $(i,t,t')$ gives $n_hQ_s^22^{-192}\le n_hQ_s2^{-128}$, as before. Step 6 stands, since one $st$ gives one vector, one noise and one proof. The limit on $d_1$ counts the late rows too. Theorem 3 then holds under all three extensions, with the same bound. Its proof changes only for hidden assets, where step 5 uses the simulator that is given the words, and the input of $c$ has two more fields.

### D.1 Hidden assets

Suppose that party $i$'s value is in an asset with a secret index $\alpha_i\in[0,2^{32})$. Each asset must balance separately, yet we have only one sum to check. So each party contributes the fraction $v/(\gamma-\alpha)$, for a random word $\gamma$. Fractions with different poles cannot cancel as functions of $\gamma$. For example, spending five units of asset 1 and creating five of asset 2 leaves $5/(\gamma-1)-5/(\gamma-2)$, which is not zero. This check is the reciprocal argument with which [Eagen, Kanjalkar, Ruffing and Nick](https://eprint.iacr.org/2022/510) balance amounts of hidden types in Bulletproofs++. The first version of that paper, by Eagen alone, notes in Section 6.2.1 that the argument is linear in the fractions, so that several provers can run it together. The same sum is the logarithmic derivative that [Haböck](https://eprint.iacr.org/2022/1530) uses for lookups.

**The advert.** The index $\alpha$ enters $sk$, $M_c$ and the early proof's range check. The string $cw$ grows to 600 bits, $t_2$ gains a row for $\alpha$, and $tag=w+x_0v+x_0^2\alpha$.

**The sum.** The public balance $V$ lists at most $n_A$ indices in $[0,2^{32})$, in strictly increasing order, each with an amount $`|V_{\alpha}|<2^{63}`$, and it enters $lab$. Put $`\gamma=H_{\gamma}(pp,\text{all }adv,V)`$. Resp and Ver refuse any other list, and refuse $\gamma\in[0,2^{32})$. Put

```math
\bar{v}=\frac{v}{\gamma-\alpha},\qquad\bar{V}=\sum_{\alpha}\frac{V_{\alpha}}{\gamma-\alpha}.
```

These replace $v$ and $V$ in $Z_i$ and in the final sum. In the two-party form they replace them in $Y_i$ and in Ver's formula for $Y_2$. In that form $X$ also holds $\gamma$, the body is $\bot$ if $x=0$, and Ver refuses $x=0$.

**The product check.** A party must now prove that $\bar{v}(\gamma-\alpha)=v$, which is not linear. But each $\zeta=\eta+c\mu$ is linear in the challenge, so a product of two is a quadratic in $c$, whose leading coefficient is the product of the words. The prover fixes the two lower coefficients before it sees $c$. This is the check of [Attema, Lyubashevsky and Seiler](https://eprint.iacr.org/2020/517), and of QuickSilver by [Yang, Sarkar, Weng and Wang](https://eprint.iacr.org/2021/076).

In detail, the statement holds $\gamma$ and $Z_i$ (or $x$ and $Y_i$, for two parties), and the relation for that value leaves $L$. That relation now defines $\bar{v}$, which therefore needs no row of its own. For a chosen word, let $\zeta$ include $c$ times its offset. Put $`\zeta_{\bar{v}}=cZ_i-\sum_j\zeta_{p_{ij}}`$, or $`(cY_i-\zeta_{\nu})/x`$ for two parties, and let $`\eta_{\bar{v}}`$ be the same expression in $\eta$ at $c=0$.

One late row holds $`g_1=\eta_{\bar{v}}(\gamma-\alpha)-\bar{v}\eta_{\alpha}-\eta_v`$, by an offset $o$ that is sent. The input of $c$ also holds $o$ and $`\omega=-\eta_{\bar{v}}\eta_{\alpha}-\eta_{g_1}`$. Ver computes $\omega$ as $`\zeta_{\bar{v}}(c\gamma-\zeta_{\alpha})-c\zeta_v-\zeta_{g_1}`$. Whenever $\zeta=\eta+c\mu$, this equals

```math
c^2\big(\bar{v}(\gamma-\alpha)-v\big)+c\big(\eta_{\bar{v}}(\gamma-\alpha)-\bar{v}\eta_{\alpha}-\eta_v-g_1\big)-\eta_{\bar{v}}\eta_{\alpha}-\eta_{g_1},
```

and for an honest prover the first two terms vanish.

The balance game now asks that $`\sum_{\alpha_i=\alpha}v_i=V_{\alpha}`$ for every $\alpha$, with $`V_{\alpha}=0`$ for an unlisted asset. The hiding game compares the honest sums asset by asset.

**Theorem 4 (hidden assets).** With hidden assets, Theorem 1 holds with last term

```math
Q\max\big(\delta_2,(2n^{*}-2)/N,(K+n_A-1)/N\big),
```

or $`8(Q+1)^2(\delta_2+(2n^{*}+K+n_A)/N)`$ for quantum queries. Theorem 2 holds with the same bound, under the hypothesis for late rows.

*Proof.* We take balance first. The value and index together have 84 bits, so $`\delta_{cw}=2^{383+84-600}`$, which is unchanged. At $x_0$, a nonzero quadratic has at most two roots. At $x$ nothing changes, except that the two-party form reads $`v_i^{*}/(\gamma-\alpha_i^{*})`$ and $\bar{V}$.

At $c$, for a straight pair, put $`\bar{v}^{*}=Z_i-\sum p_{ij}^{*}`$, or $`(Y_i-\nu^{*})/x`$. The challenges that have an answer are bad, unless the statement has an opening whose words satisfy both $`L\mu^{*}=U`$ and $`\bar{v}^{*}(\gamma-\alpha^{*})=v^{*}`$. To see that at most $`2n^{*}-2`$ are bad, take answers to $`2n^{*}-1`$ challenges, and join two if their difference is an opening. If no answer had two neighbors, some $`n^{*}`$ of them would have no joined pair, against Lemma B7. So three answers form a path. Both its links give the bound words, so $`\zeta-c\mu^{*}`$ is one vector $`\eta^{*}`$ for all three. The quadratic above then takes the value $\omega$ at three points, and its leading coefficient is 0.

At $\gamma$, the strings $cw$ fix all $(v_i,\alpha_i)$. They therefore fix the imbalances $`\Delta_{\alpha}`$, at up to $k+n_A$ indices, with $`|\Delta_{\alpha}|<p_0`$. If one is nonzero, the numerator of $`\sum\Delta_{\alpha}/(\gamma-\alpha)`$ is nonzero at that index, and has degree below $k+n_A\le K+n_A$. Its roots are bad. With no bad output, $`\sum\bar{v}_i=\bar{V}`$, and so every $`\Delta_{\alpha}=0`$.

For hiding, use the last sentence of Lemma B6. After step 6 the word of the late row is uniform, and it occurs only in $o$, once per $st$. So $o$ is uniform, while $\omega$ is a function of the proof. The word $\gamma$ is public and fixed by $lab$, so the honest sum of the $\bar{v}$ depends only on the honest sum in each asset. $\square$

### D.2 Ties

Each partner costs a party two precise rows and a few words, [about 270 bytes](../../code/commitments/field-challenge-stateless-balance/parameters.out) at $d=64$. With the coarse list rows of Lemma B10 this falls to 148 bytes, in return for ties that take 692 bytes in all.

So let the rows for $p$ and $\nu$ be list rows, with $T_0+1=5$ ties. The ties are made in the first flow, each under a label that no other row has, with vectors $`H_{row}(id_i,lab,\cdot)`$ and noise from $\mathrm{PRF}(sk;lab,\cdot)$. The query for $\chi$ reads $(pp,adv_i,lab,k,i)$ and the list rows in full, and the query for $\chi'$ also reads the first $T_0$ ties and their offsets. Every statement holds the relations of the ties.

Ties pay off only on large rosters, so $pp$ may turn them on from some size $k$ upwards. A smaller roster makes precise pads and blinders, of the same type as the ties and no more of them than there are ties. Its rows are then a subset, by type, of those of a full roster, which is what Lemma B4 asks. The mode is part of $lab$, so the theorems cover a game that mixes both kinds of roster.

It now takes all of a party's rows to fix the words on one edge, so the edge's challenge must depend on them all. Let $\Phi_i$ be $(pp,adv_i,lab,k,i)$ together with all the party's first-flow rows and offsets, and put $`dg_i=H_{dg}(\Phi_i)`$. In $`post_{ij}`$ and in $X$, these digests replace the rows $u$. The rows travel in the body, and Ver recomputes the digests. Our proof of balance must now recover a string from its digest, and it covers only classical queries.

**Theorem 5 (ties).** With ties and classical queries, Theorem 1 holds with $n_L^3/(6N^{2T_0})$ as a further entry in the maximum, and with $Q^22^{-256}$ added to the bound. Theorem 2 holds as stated.

*Proof.* Exclude a collision among the digests $dg$, which has probability at most $Q^2/2^{257}$. Exclude also a query that returns a digest already held by an earlier $X$. The two kinds of query lie in different domains, so there are at most $Q^2/4$ such pairs, with two slots in each $X$, so this costs the same. Then Ver's $\Phi_i$ and $\Phi_j$ were hashed before $X$, and $X$ names them.

Define the bad root at $x$ from the word vectors of $\Phi_i$ and $\Phi_j$, when these are unique, as Lemma A3(a) allows. Add the bad sets of Lemma B10, of which the one for $\chi'$ is below the maximum already. Lemma B7 holds for list rows with the bound $`2\beta_{\infty}`$, and its openings satisfy the relations of the ties, so the proof of Theorem 1 goes through.

For hiding, the words of the ties occur only in their offsets, which are therefore uniform. The digest $dg_j$ is part of $`post_{ji}`$, so it is the true one on the honest edges of open bodies. Hence $x$ is again fixed by $lab$, $P$ and $\Upsilon$. $\square$

### D.3 Digits

A blinder must be a whole word, since it hides a multiple of the challenge $x$. A pad hides only a value, for which a field of a little over 64 bits is enough. So, on top of the ties, we can fit two pads into one row. This brings the cost of a partner to [113 bytes](../../code/commitments/field-challenge-stateless-balance/parameters.out), in return for two late rows that take 277.

Let $N=p_0^2$, let $(1,\theta)$ be a basis of $F$ over $`\mathbb{F}_{p_0}`$, and let $\mathrm{Tr}$ be the trace. A word $\mu$ has two coordinates, its *digits*, each of the form $\mathrm{Tr}(\lambda\mu)$. Digits apply to the general form. A party makes $\lceil 3(k-1)/2\rceil$ list rows, labeled by their index in place of a partner's rank. Each end of an edge uses three of their digits: one for $`p_{ij}\in\mathbb{F}_{p_0}`$ and two for $`\nu_{ij}\in F`$. No digit serves twice, and the layout is fixed by $(pp,k,\text{rank})$. A seal holds only these three, and $x$ is still in $F$. The shape checks require each $P$, each $Z_i$ and the values $T_b$ below to lie in $`\mathbb{F}_{p_0}`$.

The relations for the tag and the ties stay in $L$. There remain two relations for each $`Y_{ij}`$, and one for $`Z_i\in\mathbb{F}_{p_0}`$, which reads the first digit of the word $v$. These are linear only over $`\mathbb{F}_{p_0}`$. They have the form $\mathrm{Tr}\langle l_r,\mu\rangle=U_r$, and $st$ covers them. We prove them by revealing masked random combinations, as [Lyubashevsky, Nguyen and Plançon](https://eprint.iacr.org/2022/284) do for constant coefficients.

The masks $m_1$ and $m_2$ are the words of the two late rows. For $b=1,2$ put $`T_b=\mathrm{Tr}\,m_b`$. Draw all $`\gamma_{br}\in\mathbb{F}_{p_0}`$ by one query on $`(\Phi_i,st,\text{late rows},(l_r,U_r)_r,T_1,T_2)`$, and add to $L$ the relations

```math
h_b=m_b+\sum_r\gamma_{br}\langle l_r,\mu\rangle.
```

The party sends $T_b$ and $h_b$, and Ver checks that $`\mathrm{Tr}\,h_b=T_b+\sum_r\gamma_{br}U_r`$. That equation fixes one digit of $h_b$, so the pair takes two digits to send.

**Theorem 6 (digits).** With digits, Theorem 5 holds with the same bounds. For hiding it takes the hypothesis for late rows.

*Proof.* At the query for the $`\gamma_{br}`$, the input fixes $\Phi_i$ and the late rows. If their words $`\mu^{*}`$ and $`m_b^{*}`$ are not unique, or do not exist, no output is bad. Otherwise suppose that some defect $`e_r=\mathrm{Tr}\langle l_r,\mu^{*}\rangle-U_r`$ is nonzero. Check $b$ reads $`\mathrm{Tr}\,m_b^{*}-T_b+\sum_r\gamma_{br}e_r=0`$. The outputs that pass both checks have density $p_0^{-2}=1/N$, which is below the maximum in the bound. At $x$, a wrong $P$ makes the coefficient $`p_{ij}^{*}+p_{ji}^{*}-P`$ a nonzero scalar, so one root is bad, as before. With no bad output every defect vanishes, so the relations for $`Y_{ij}`$ and $Z_i$ hold. The tag gives $`v_i^{*}=v_i`$, which lies in the prime field and is its own first digit. The final sum then holds in $`\mathbb{F}_{p_0}`$, and $p_0>2^{64}$.

For hiding, all digits are independent and uniform. Each $T_b$ is uniform, and together with $st$ they fix the $`\gamma_{br}`$. Then $h_b$ is uniform given its trace, which is public. $\square$

## E. Statelessness, and rules that cannot be dropped

### E.1 Lost and copied files

A party that derives everything from its seed and its inputs cannot be confused by a rollback. To the attacker, a restored or cloned party is just the same party receiving one more request. This holds as long as all its copies really compute the same function.

**Proposition E1 (no state is needed).** Let the early proof use fresh randomness. Let every build follow the rules of Sections B to D, with a kernel that meets the hypotheses of Theorem 2. Let crashes, timeouts and the owner's declining depend on no secret, and let builds agree bit for bit as follows.

- Under one $pp$, they agree on the rest of Adv and on the first flow, including KEM keys, ciphertexts and $cw$.
- Under one build name, they agree on all of Resp, including the kernel, the samplers of $y$, $`\mathsf{K}_0`$, the tests, the limit on passes and the encoding.

Then every output but the early proof is a function of $pp$, the seed, the value (with its asset), the note label and the request. Theorems 1 to 6 hold however a party's files are lost, rolled back, restored or cloned.

*Proof.* All builds with one $pp$ amount to one Adv, one first flow and one deterministic Resp, in which the nonce selects the build. A party that falls silent has only withheld an answer. Ties belong to the first flow, and late rows to Resp. Distinct build names give distinct $st$ and distinct lock inputs, and hence independent randomness. So copies of a party only repeat or vary requests, which the games allow, and step 1 simulates a repeated early proof. The bounds on balance need no honest party. $\square$

Nor must a party remember which keys it has used. Different note labels give independent adverts, up to the security of the PRF, and equal labels give the same advert. Every label holds a nullifier, so the party's advert for a label is mined at most once, and so is at most one of its adverts that spend the same note. A wallet that loses the label of an unmined action can no longer answer for it, and makes a new advert.

A build that changes Adv must change $pp$, and with it $sk$. Our games fix one $pp$, so they do not cover a note label that is used under two. The theorems ask only that the seed be a uniform key that serves nothing but the PRF. If only a signing device holds it, Resp must run on that device.

### E.2 What a party reveals

The class, the size of the roster, the mode and the division of actions among the parties are all public, and each complete context shows its honest sum. A value that was read through a roster of made-up partners stays attached to its advert, should that advert later reach the chain. Resp could verify the partners' early proofs, at no harm to the theorems, but anyone who holds notes would pass that test. If a secret $s$ leaks, it reveals $v$ and ends the protection of Theorem 3 for that one advert.

Running time, which the games leave out, reveals more. Suppose that $i$ is the only honest partner of $j$, and that they have completed one true session. Given $j$'s body, a guess of $v_j$ determines the pad and blinder that $j$ sent to $i$. The attacker seals these, beside $j$'s true rows, in a *forged post*, one whose key it has encapsulated itself. It asks $i$ to answer again with that post in the place of $j$'s. Exactly when the guess is right, $i$ computes the same $st$ as before, and so its prover repeats the same passes. The new body stays locked, but the time taken to make it tests the guess. So does silence, if Resp runs against a deadline.

An optional hardening removes this repeat: hash a digest of all the party's incoming and outgoing posts into $st$. The proofs still hold, since the request determines the digest and each $st$ still has one statement and one proof. The digest is free without late rows. With them it adds 32 bytes per party to the sizes of Section F, because Ver recomputes $st$.

### E.3 Attacks on our scheme with a rule left out

Each attack below works against the scheme with one rule left out. Except where we argue by inspection, we ran each case on the prototype, with the rule switched off and on ([rules.py](../../code/commitments/field-challenge-stateless-balance/rules.py), [leaks.py](../../code/commitments/field-challenge-stateless-balance/leaks.py)). No attack succeeded with its rule in place.

**Builds that disagree** reuse part of their randomness.

- *Two kernels under one build name.* In each pass both draw the same mask and challenge. Whenever they also keep the same pass, their responses differ by $z-z'=\kappa'gS$. Since $S$ begins with 1, dividing by the first entry gives $s$. Six contexts were enough in each of our runs, for two kernels that have the same distribution and only consume their randomness differently. [Lin, Tibouchi, Yu and Zhang](https://eprint.iacr.org/2024/1709) show a hazard of the same kind in derandomized Falcon.
- *Two ways to derive the KEM key.* The rows, $cw$ and $w$ agree, but $x_0$ does not. The two public adverts give $`v=(tag-tag')/(x_0-x'_0)`$. So it is not enough for the rows alone to agree.
- *Two noises on one vector.* The difference of the two words can be read from the posted rows. If those rows differ, as they did in 10 of 21 runs at $k=2$, so do the challenges $x$, and the two values of $Y_i$ give $v$.

By inspection, a different $\mathsf{G}$ puts one noise of $t_2$ on two vectors, and a different $`\mathsf{K}_0`$ under one name repeats $y_1$ under two challenges.

An optional hardening stops the second attack at no cost in bytes. Derive $sd$ from $sk_1=\mathrm{PRF}(sk;H(pk))$, and everything else but the KEM key pair from $\mathrm{PRF}(sk_1;cw)$. Step 1 of the proof then replaces four keys in turn (the seed, $sk$, $sk_1$ and the key derived from $cw$), so the term $`2\varepsilon_{prf}`$ becomes $`4\varepsilon_{prf}`$.

**A weaker lock** lets an attacker who forges posts read a body, or at least test a guess. Suppose that it has forged all of a party's incoming posts, and can read the body that answers them. It chose each $p'$ and $\nu'$ itself, so it gets $`p_{ij}=P-p'`$ and $`v=Z_i-\sum p_{ij}`$, or $v=(Y_i-\Upsilon+\nu')/x$ for two parties.

- *A share that does not hash both posts* can be taken from a true session, and used to open the answer to a forged post.
- *A share derived from the incoming key* is known to whoever forged the post.
- *A share that hashes $x$* tests a guess of the value. After one true session in which $i$ has one honest partner, a guess of $v_i$ gives the words that $i$ sent to it, as in Section E.2. For two parties this is $\nu_i=Y_i-xv_i$. These words give the challenge that $i$ computes for a forged post in that partner's place. The share that $i$ releases for that post is under the forger's key, which lets the forger check it.
- *Anything visible that depends on $st$* gives the test that running time gave in Section E.2. We ran it with $\mathrm{PRF}(sk;st)$ sent in the clear, and with an unpadded body. The body's length repeated on all 12 right guesses, and on 1 of 12 wrong ones.
- *A filler sent under the lock,* after a crash or when the owner declines, reuses a one-time pad. The attacker repeats the request, and xors the two answers with the known filler. This gives the body with no honest partner answering at all.

By inspection, milder ways of reporting a failure leak too. A $\bot$ in the proof field alone gives away the proof, which tests a guess of $v_i$ after one true session with one honest partner. Shares sent without a body open the partners' bodies, and two such contexts of one $lab$ show the honest sum although neither is complete. Silence is just a withheld answer, provided that the failure depends on no secret.

**Words used twice or sent astray** reveal the value.

- *A KEM key that is not checked against its digest* can be replaced by the attacker's, who then unseals the pad and blinder.
- *An unsorted roster.* If $lab$ sorts the identifiers, and the first flow asks only that they differ, a reordered roster keeps its $lab$. The pad meant for an honest rank is then sealed to a corrupt key.
- *A digest $dg$ outside the post* can be changed without disturbing the lock. The party then answers for the same pads under a second challenge $x$, and two equations give each pad.
- *A late row that does not depend on $st$* masks two different words $g_1$, which tests a guess of the value and the asset. With digits, the masks $m_1$ and $m_2$ repeat under new coefficients, and the answers to eight messages give a linear system that fixes $v$.
- *A balance $V$ outside $lab$,* with hidden assets, puts the same pads under two words $\gamma$. The pads cancel in the difference of the two values $Z_i$, which leaves $v$ times a factor that depends only on the asset.

**A prover outside the lemmas** loses the guarantee of zero knowledge.

- *An oversized roster* lengthens the witness. At $k=65$ in class 5, ten witnesses had $\mathcal{M}(S)$ between 82 and 124, where Lemma B3 needs less than 32.
- *The posted $u/D$ in place of $\hat{t}/q$ in $h(y)$.* A prover that makes this change can still get its proofs to verify by taking $h(z)=h(y)+m\kappa'\psi$, but its hints then depend on $\kappa'$. Given $\hat{t}$, a regression on 400 answers under one key estimates $s$ with correlation 0.87 to 0.94, against at most 0.05 in size for the correct prover.

**A trusting verifier** accepts an imbalance.

- *No check that $k\ge 2$.* If the sum is tested only for $k>2$, a roster of 0 or 1 passes any $V$.
- *A surplus answer.* A fourth $Z$ at $k=3$ enters the sum unproved.
- *Norms in 64-bit integers* wrap for entries near $2^{31}$. A prover whose key is zero can then pick its word after seeing $c$.
- *A wrong number of rows.* If one end of an edge may have no rows, its relation reads rows that $x$ did not hash. If an advert may be one row short, the tag's relation reads a row chosen after $x_0$.
- *An input left out of a challenge* can be chosen afterwards. We ran this for $\Upsilon$ and the rows in $x$, and for the offsets and $cw$ in $x_0$. For $cw$ we made $`\mathsf{G}_2`$ a projection, to stand in for an attacker with unlimited time. With hidden assets we ran it for $\omega$ and $o$ in $c$, and for $V$ and the adverts in $\gamma$, where lattice reduction finds small amounts whose fractions cancel. With digits we ran it for the $T_b$ in the coefficients $`\gamma_{br}`$, and for the $U_r$ in these and in $st$.
- *A check left out of an extension.* A digest $dg$ that Ver does not recompute lets a list row be chosen after $x$. Without the check on $`\mathrm{Tr}\,h_b`$, any $Z_i$ passes. A tag without the term in $\alpha$ lets the asset's row differ from $cw$.

Beyond these attacks, [checks.py](../../code/commitments/field-challenge-stateless-balance/checks.py) cuts the checks of Ver and of the ideal early proof, and the refusals of a party, from the prototype one at a time, building for each an input that passes only without it.

Our attacks that choose a row after its challenge use a zero key, under which they can make rows for only some words. So we rehash until the word that is needed is one of those. This took at most $2^{20}$ hashes at $d=128$. We tried one such attack at $d=64$, where the [program's](../../code/commitments/field-challenge-stateless-balance/attacks_on_balance.py) limit of $2^{18}$ hashes did not suffice.

Last, if $msg$ omits the nullifiers and output commitments, a partner can wait for the answers and then prove other outputs under the same $id$.

## F. Parameters, sizes and prototype

### F.1 The parameter sets

There are seven sets. Classes 2, 3 and 5 run the scheme of Section C.2 as it stands. Class 8 adds ties, and class 16 adds ties and digits, in both cases only for $k>3$. The last two sets are classes 2 and 5 with hidden assets, at $n_A=16$.

All have $q=180990077$, $\sigma=32$, $nd=1152$, $\bar{M}=32$ and $\eta_0=2^{-15}$. The Module-LWE instance has [BKZ block size 624](../../code/commitments/field-challenge-stateless-balance/parameters.out) by the [core-SVP estimate](../../conventions.md#lattices) of the primal attack, at its best number of samples, against 624 for ML-DSA-65. The next smaller $n$ would give 580 at $d=64$, or 537 at $d=128$.

A reader of the chain sees at most 60 rows per advert. But a party makes new rows for every roster that it is sent, so our assumption allows about $Q$ samples. The [Arora–Ge](https://doi.org/10.1007/978-3-642-22006-7_34) and BKW algorithms can use many samples, at a cost that grows with the width of the noise, as [Albrecht, Player and Scott](https://eprint.iacr.org/2015/046) explain. By [the published formulas](../../code/delivery/lwe-diversified-addresses/many_samples.out), coded-BKW costs at least $2^{410}$ on this instance, with about $2^{394}$ samples, and Arora–Ge more than $2^{1200}$. We chose the width $\sigma$ without optimizing it.

The degree and the length of $g$ trade against each other. Since $N\le|g|^d$, a field of order above $2^{130}$ needs $|g|^2\ge 5$ at $d=128$, $|g|^2\ge 17$ at $d=64$ and $|g|^2\ge 280$ at $d=32$. A longer $g$ in turn needs wider masks (Lemma B4). Ours have $|g|^2=5$ and 19:

| Classes | $d$ | $g$ | $N$ | $\log_2N$ |
| --- | --- | --- | --- | --- |
| 2 and 3 | 128 | $1+X+X^{31}-X^{32}-X^{64}$ | $p_0$ | 138.12 |
| 5 and 8 | 64 | $4-X^9-X^{55}+X^{60}$ | $p_0$ | 133.29 |
| 16 | 64 | $4+X^2+X^6+X^{62}$ | $p_0^2$ | 133.56 |

[Lucas certificates](../../code/commitments/field-challenge-stateless-balance/primes.py) show that $q$ and each $p_0$ are prime. In class 16, $p_0\equiv 65\pmod{128}$ has order 2, so an ideal of norm $p_0^2$ is prime and $F$ is a field there too.

The remaining parameters follow. In the sets with $d=64$, the block $t_2$ has one plain row beside its word rows.

| Set | $n$ | $M$ | $`n^{*}`$ | $256s_0^2$ | $s_z$ | $\tau^2$ | $B^2$ |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 2 | 9 | 11 | 165 | 873 | 2299.5 | 492 | 2715 |
| 3 | 9 | 12 | 165 | 588 | 2427.8 | 331 | 2851 |
| 5 | 18 | 27 | 17 | 2012 | 5081.7 | 594 | 3055 |
| 8 | 18 | 27 | 17 | 2010 | 4986.6 | 594 | 3055 |
| 16 | 18 | 27 | 17 | 1839 | 6150.8 | 543 | 3055 |
| 2, assets | 9 | 12 | 165 | 617 | 2535.3 | 348 | 2849 |
| 5, assets | 18 | 27 | 17 | 2129 | 4995.9 | 629 | 3055 |

A type of row is written $(D,m,s_y,10^4\cdot\text{bound})$, where the bound is $s_f$ for the key, $`\beta_{\infty}`$ for list rows and $\beta$ otherwise. The other precise rows are the ties, the late rows, and any pads and blinders that are not list rows. A count in parentheses is the number of rows at a full roster. We give $s_f$ to five figures because $\delta_A$ grows as its $Md$-th power.

| Set | Key | Word rows of $t_2$ | Plain row of $t_2$ | Other precise rows | List rows |
| --- | --- | --- | --- | --- | --- |
| 2 | 333062, 16856, 3175, 0.30476 | 129387, 5733, 7936, 9.935 |  | 15268, 829, 36278, 68.74 (1) |  |
| 3 | 137760, 7888, 4881, 0.57934 | 67683, 3947, 10664, 14.84 |  | 10229, 699, 39301, 83.78 (4) |  |
| 5 | 123953, 5588, 8079, 0.85957 | 158388, 4472, 18114, 11.78 | 670943, 18940, 4276, 2.780 | 17165, 1031, 50463, 51.09 (8) |  |
| 8 | 122861, 5531, 8253, 0.87047 | 141874, 4478, 18102, 11.78 | 600990, 18966, 4273, 2.782 | 16266, 1033, 47593, 51.11 (5) | 128, 5, 2834391, 2499 (14) |
| 16 | 138016, 6499, 7559, 0.75685 | 128299, 4690, 20218, 12.71 | 545068, 19922, 4758, 2.992 | 14399, 1116, 50230, 53.45 (7) | 128, 5, 2753234, 2499 (23) |
| 2, assets | 142643, 8085, 4472, 0.56115 | 25980, 1467, 15695, 36.07 |  | 11173, 630, 23630, 81.72 (2) |  |
| 5, assets | 126274, 5456, 8047, 0.86936 | 61217, 2651, 25715, 19.65 | 265739, 11508, 5830, 4.494 | 19851, 856, 41936, 49.64 (9) |  |

The sets are listed in [sets.py](../../code/commitments/field-challenge-stateless-balance/sets.py). The two with assets come from [a local search](../../code/commitments/field-challenge-stateless-balance/search.py) for the fewest bytes, whose starting points and targets are fitted to the other five.

### F.2 The bounds in numbers

We evaluate the constants of Section B [in ball arithmetic](../../code/commitments/field-challenge-stateless-balance/certify.py), and round every figure to the safe side. The count $n_c$ is an exact coefficient sum of a theta series. In Lemma B4 we take the $\pi_i$ that are optimal for the mean spectrum, with $\delta_T=2^{-192}$ if there are late rows. The last two columns give $\log_2$ of the factor that multiplies $Q$, or $8(Q+1)^2$, in the balance bound.

| Set | $\log_2n_1$ | $\log_2\delta_A$ | $\log_2\delta_2$ | $`\log_2\delta_{op}`$ | $`\mathcal{M}^{*}`$ | Classical | Quantum |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 2 | 476.0 | −131.6 | −132.5 | −939 | 31.0 | −130.7 | −130.3 |
| 3 | 439.4 | −131.6 | −132.9 | −1039 | 31.0 | −130.7 | −130.4 |
| 5 | 298.6 | −131.8 | −132.2 | −1277 | 30.9 | −129.2 | −128.9 |
| 8 | 298.6 | −131.8 | −132.2 | −1277 | 31.5 | −129.2 | no bound |
| 16 | 294.5 | −131.8 | −132.3 | −1281 | 30.8 | −129.5 | no bound |
| 2, assets | 444.1 | −131.7 | −132.2 | −1035 | 31.0 | −129.7 | −129.4 |
| 5, assets | 301.2 | −131.9 | −132.7 | −1275 | 31.1 | −128.2 | −127.4 |

The same program checks the constants of the theorem under [What we prove](#what-we-prove), and that every set meets the conditions of Sections B to D. In particular $4\tau'\beta\le 0.997$ on the precise word rows, $`2\tau'B_z<2^{25.5}<q`$, $`\mathcal{M}^{*}e^{4d\eta_0}\le 31.67`$, $\varepsilon_W\le 2^{-2559}$ and $`\delta_{cw}+\delta_A<2^{-130}`$. In classes 8 and 16, the ties' term $n_L^3/(6N^{2T_0})$ is below $2^{-207}$.

For the rate of failures we need a lower bound on the constant $C$ of Lemma B2. Let $b_i$ be the Gram–Schmidt norms of the vectors $X^ig/s_0$, whose product is $N/s_0^d$. Lemma A1(e) gives $`\rho_{s_0}(R)\ge(\sqrt{2\pi}s_0)^d`$ and, one coordinate at a time, $`\rho_{s_0}(gR)\le\prod_i(\sqrt{2\pi}/b_i)(1+e(b_i))`$. So $\bar{M}C\ge 1/\prod_i(1+e(b_i))$, which is at least 0.95 in every set. In [a simulation](../../code/commitments/field-challenge-stateless-balance/parameters.py) with uniform rounding errors, an ideal response at a full roster passes the norm checks at a rate of 0.63 to 0.66 up to class 5, with or without assets. In classes 8 and 16 the rate is 0.50 to 0.51. At a rate of 0.45, with [the unrounded bound](../../code/commitments/field-challenge-stateless-balance/certify.out) on $C$, the failure rate $`(1-Cr_{pass})^T`$ is at most $2^{-159}$ in every set.

### F.3 Sizes

The table gives the bytes that the verifier reads per party, without the early proof. The totals include the advert. They leave out the list $V$ of assets, and take the nonce to be empty.

| Set | Advert | Total, $k=2$ | Total, $k=3$ | Total, $k=K$ | Measured, variable length | Measured, fixed length |
| --- | --- | --- | --- | --- | --- | --- |
| 2 | 3,927 | 6,353 |  | 6,353 | 6,353 | 6,380 |
| 3 | 3,946 | 6,355 | 7,092 | 7,092 | 7,091 | 7,119 |
| 5 | 4,239 | 6,716 | 7,133 | 7,672 | 7,668 | 7,698 |
| 8 | 4,232 | 6,707 | 7,122 | 8,313 | 8,304 | 8,339 |
| 16 | 4,265 | 6,793 | 7,208 | 9,355 | 9,347 | 9,382 |
| 2, assets | 4,167 | 6,836 |  | 6,836 | 6,839 | 6,864 |
| 5, assets | 4,360 | 6,976 | 7,391 | 7,926 | 7,924 | 7,953 |

We [compute](../../code/commitments/field-challenge-stateless-balance/parameters.out) the first four columns as entropies of ideal responses. The last two are [the prototype's encodings](../../code/commitments/field-challenge-stateless-balance/closes.out) at $k=K$. Its variable-length code averages within 10 bytes of the entropy, with a standard deviation of 10 to 16. The scheme needs the fixed length, which is 26 to 28 bytes above the entropy.

An advert has $d\log_2D$ bits per row, three words (two offsets and the tag), 71 bytes of $cw$ and a 32-byte digest. With assets it has four words and 75 bytes of $cw$. A proof has $z_0$, $z_1$ and the hints, and takes 2.2 to 2.4 kB for the advert's rows. A hint costs only 0.7 to 1.4 bits per coefficient, given the fractional part of $m\bar{h}$, which Ver knows. In the general form each partner then adds two rows and 1.5 words, which come to 480 to 500 bytes at $d=128$ and 270 at $d=64$. Ties bring this down to 148 bytes for a fixed 692, and digits to 113 bytes for a further 277.

Three costs lie outside the table.

- *The early proof* gains the generator, the map $M_c$ and one product in $F$. The generator's output of about 700 bits takes two hash calls of 64 bytes, and we estimate the rest at one more.
- *Off chain,* a party sends its KEM key, and each partner costs it a ciphertext, about 50 bytes of seal and check, and a 32-byte share. With ML-KEM-1024, whose keys and ciphertexts have 1,568 bytes, that is 1.7 kB per partner. Each member also fetches every partner's advert, and its rows or their digest. The finisher needs all $k(k-1)$ posts and shares in order to open the locks. At a full roster [these come to](../../code/commitments/field-challenge-stateless-balance/limits.out) 3.7 kB in class 2, 38 kB in class 5 and 0.40 MB in class 16.
- *The verifier* expands 3 to 33 vectors per party, of 3.95 kB each, beside a matrix $A$ of 43 to 107 kB per class.

Seeds of 256 bits in place of 192 would add 16 bytes per advert. The error per query would still be near $2^{-130}$, far from the $2^{-256}$ that [profile P2](../../conventions.md#security-bounds) asks for.

**Inside a circuit.** We [count](../../code/commitments/field-challenge-stateless-balance/parameters.out) the hashing of a recursive verifier in calls of 64 bytes. One vector takes 62 calls. In classes 2 and 5 respectively, the advert takes 61 and 66, $W$ on its rows takes 45 and 47, and each further row takes 5.9 and 3.0. Each end of an edge takes 2. Let the advert be hashed once and afterwards named by its digest, which adds a collision term. Then the totals are 299 and 824 calls per party, or 114 and 145 if the last verifier expands the vectors outside the circuit. The ring arithmetic is extra. Such a circuit computes its own challenges, so it leaves the random-oracle model of our theorems ([Chapter 7](../../07-recursion.md)).

**Sketch: a narrower secret.** About 1.1 kB could be saved by drawing $s$ from the binomial distribution of variance 1, as ML-KEM-768 does, and leaving the noise unchanged. Apart from the assumption itself, the distribution of $s$ enters our proofs only in Lemma B4, through the bound of Lemma A1(b). A coefficient of the binomial secret meets that bound at width 1, since $\cosh(t/2)^4\le e^{t^2/2}$. At the same modulus, block size 624 then needs $nd=1408$, with the secret rescaled to the width of the noise in the estimate. For classes 2, 3 and 5, [our search](../../code/commitments/field-challenge-stateless-balance/search.out) gives masks with $s_z$ of only about 73, 78 and 154, keys of 9, 10 and 22 rows, and computed totals of 5.2, 6.0 and 6.6 kB. The price is a different assumption, since the reduction from uniform secrets in Section A does not cover this distribution.

### F.4 The prototype

[The prototype](../../code/commitments/field-challenge-stateless-balance/README.md), in Python with a core in C, runs all seven sets. Its seals, locks, refusals and shape checks are real, and its KEM and early proof are ideal. It uses SHAKE, with distinct tags, for $H$, the PRF and $\mathsf{G}$, and draws the outputs in $F$ and $R_q$ by rejection. It expands the setup from a seed, and the keys of its randomness by ChaCha20. It is not constant-time.

Rows, samplers and Verify use integers. The rejection tests are exact: each compares a uniform number with a ball that encloses the probability, and reads more digits until the comparison is decided.

**The kernel.** For each witness the prover computes the Gram–Schmidt data in ball arithmetic, and raises the precision until it can round them to fixed-point tables with an error below one unit. A step then computes $b_i^2(\xi_i+j)^2/2$ in units of $2^{-16}\ln 2$, and looks up the exponential in two tables of 256 entries. [An error analysis](../../code/commitments/field-challenge-stateless-balance/kernel_error.py) follows each rounding, and checks all $2^{16}$ products of the two tables. It covers every witness with $`b_0<5`$ and every starting point of norm up to $2^{10}$, which is what the proof of Lemma B3 uses. It shows that the three rules of a table kernel hold with error at most $2^{-17.5}$, below the $\eta_0=2^{-15}$ of our theorems.

**Runs.** In [our runs](../../code/commitments/field-challenge-stateless-balance/closes.out), all 257 honest closes were accepted. They cover every set at $k=K$, and once at each smaller $k$. None of 2,883 closes with one altered field was accepted, and none of the 65,204 passes was clipped. The largest $\mathcal{M}(S)$ at a full roster was 5.8, well below $\bar{M}=32$, which has to cover all but a $2^{-128}$ fraction of witnesses. A proof took 47 to 55 passes on average up to class 5, and 64 to 66 in classes 8 and 16. The table gives averages per party at $k=K$, with [times](../../code/commitments/field-challenge-stateless-balance/closes_times.out) on one core of an Intel Xeon 8375C, as medians of three runs. The pass rate is that of step 3 of Prove.

| Set | Pass rate | Answer, ms | Decode and verify, ms |
| --- | --- | --- | --- |
| 2 | 0.68 | 331 | 5.6 |
| 3 | 0.67 | 409 | 6.9 |
| 5 | 0.63 | 290 | 8.1 |
| 8 | 0.50 | 485 | 10.4 |
| 16 | 0.50 | 533 | 17.0 |
| 2, assets | 0.64 | 350 | 6.7 |
| 5, assets | 0.62 | 337 | 9.1 |

### F.5 Lean

[Our Lean proofs](../../lean/commitments/field-challenge-stateless-balance/README.md) cover balance against classical queries. They define the rows, the verifier and the openings of Section B in the ring $R$, and Ver in the forms of Sections C.2 and D. They prove Lemmas B7 to B10 and the bound of Lemma A3(a), and from these the classical balance bounds of Theorems 1, 4, 5 and 6, over the setup and the oracle. The early proof enters as its extracted witness, so these bounds have no term $`\varepsilon_{ext}`$. Ver is modeled without some of its checks, such as the range checks in step 1 of Verify and the order of the identifiers, which only lets it accept more, and the oracle reads structured inputs in place of strings.

For each of the seven sets, the kernel checks that $q$ and $p_0$ are prime, that $R/gR$ is a field of the stated order, that the conditions of Section B.3 hold, and that $\delta_A\le 2^{-131}$, $\delta_2\le 2^{-132}$ and $`\delta_{op}\le 2^{-938}`$. This gives the classical figures in part 1 of the opening theorem. Lean also shows that Ver accepts honest closes whose proofs pass the norm checks, with and without ties and digits, and that the product check of Section D.1 accepts an honest proof. With the secret and the noise set to 0, Ver accepts any balanced values in every form and at every set, whatever the oracle returns, apart from a $\gamma$ or $x$ that Section D.1 refuses. A lucky challenge wins each balance game.

For hiding and non-malleability, Lean proves correctness, Lemmas B1, B2 and B11, the last step of Theorem 2 for one roster, the count of answered challenges in Theorem 3, and the masking of the digits in Theorem 6. The quantum bounds, the tail bounds of Lemma A1, Lemmas B3 to B6 and the hybrid steps of Theorems 2 and 3 are argued on this page, and so is the case of a setup drawn from the oracle.

## G. Comparison

[Stateless sums among strangers](stateless-sums-balance.md) has other ways to close a balance in two flows, after the parties have proved their actions. The table gives times and bytes read, per party. All figures come from prototypes, timed on one core of the same processor model, and the times range over 2 to 16 parties.

| Scheme | 2 parties, kB | 16 parties, kB | Answer, ms | Verify, ms |
| --- | --- | --- | --- | --- |
| This page | 6.4 | 9.4 | 290–530 | 6–17 |
| Construction 3, with Keccak | 11–20 | 17–35 | 12–65 | 6–26 |
| Construction 3, with Xoofff | 7.3 | 9.2 | 7.5–15 | 3.6–4.8 |
| Committed pads, as a separate late proof | 31 | 38 | 17–22 | 1.3–1.4 |

Our sizes include the advert. Those of Construction 3 leave out its 128-byte advert, with which the Xoofff version is level with ours at 16 parties.

**Construction 3** has the same edge check and lock, with a hash-based proof and 128-bit keys. Its small advert serves every size of roster, and its hiding needs only a PRF and a KEM. But with Keccak its verifier evaluates the permutation 139,000 times or more per party, which makes it a poor fit for recursion. Construction 2 of that page uses lattices and needs only one flow, but the verifier reads 23.7 to 184 kB per party in its larger set and 16.2 to 124 kB in its smaller, for 2 to 16 parties.

**Committed pads** are [pairwise pads that are hashed, and then opened inside a proof](masked-sum-balance.md). If the actions are proved early, the pads need a *late proof* of their own. In [our prototype of it](../../code/commitments/stateless-sums-balance/committed-pads/sizes.out), a circuit needs 672 to 779 hash calls per party to verify it, for 2 to 16 parties. Ours takes 299 for two parties and 824 for five, before ring arithmetic. The pads' balance bound needs collision resistance, as does our link from a value to its notes. As analyzed on their page, they need a party to remember the sessions that it has answered, and a stateless form is an open problem.

**If the proofs can follow the roster and wallets may keep state,** the pads go inside those proofs. They then cost only 40 to 3,960 bytes per transaction for 2 to 16 parties with the same two flows, or 40 to 152 after one more exchange. Under the same two conditions, [masked sums](masked-sum-balance.md) can hide an asset among all possible assets, at 32 bytes per masked value. [Joint payments with session memory](../wallets/session-memory-joint-payments.md) also prove late and keep a record of the session. They pass a running sum through one 32-byte link between consecutive *cells* of two spends and two outputs, and add further links to hide the values of three parties, or of up to seven in some layouts, from one another.

**If one party may learn the others' values,** it can make the close alone. [An addable lattice commitment](lattice-value-commitment.md) allows this, with commitments of 594 bytes that bind under Module-SIS and a close of 38 to 42 kB. With two parties the partner learns the value anyway, so one could send its opening to the other under a KEM. A single proof in the style of Construction 3 would then take an estimated 11 to 20 kB and give no non-malleability, against 12.8 kB for our two parties together.

**As a signature.** An advert and an answer resemble a key and a signature. Those take 3.7, 5.3 and 7.2 kB together for ML-DSA-44, -65 and -87, and only 2.2 kB for the set of [Gärtner](https://eprint.iacr.org/2024/2052) whose block size is closest to ours. Our masks are 72 to 192 times as wide as the secret, against 55 in that set, and our prover needs a Gram–Schmidt basis of its secret. So what the field challenge buys is the linear relations, and not a shorter signature. But the resemblance can be put to work: [one answer for spend authority and balance](../signing/authority-balance-answer.md) makes the advert's key by shifting the owner's, so that the same response also authorizes the spend.
