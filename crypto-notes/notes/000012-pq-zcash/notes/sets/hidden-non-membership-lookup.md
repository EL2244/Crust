# Hidden non-membership in one message, by trial decryption

A wallet wants a proof that its secret value is absent from a large public set, which it does not hold. The value might be a *nullifier*, which marks a note (a shielded coin) as spent, and the set all the nullifiers published so far ([Chapter 5](../../05-sets.md)). The wallet could hand the value to a *sync service*, a server that holds the set and proves on its behalf, but the service [may then recognize the spend](../../goals.md#r15). Or it could fetch a Merkle path and make the proof itself, but a request in the clear names the part of the set where the value would lie.

Can the server prove the claim without learning the value? We show how, from Module-LWE and two assumed proof systems. The wallet reads a digest of the set and sends one message, a ciphertext that the server can decrypt only if the value is a member. The server tries it against the whole set, and proves that nothing decrypts. The ciphertext has 32 to 58 kB for sets of up to $2^{28}$ members.

The two proof systems, the wallet's argument and the server's, are assumed. We neither build nor price them, and no size or time on this page includes them. The server's argument has to cover a test of millions of rows, so it may well dominate the cost. The scheme also needs one message for each digest, sent after the digest exists. That suits blocklists and nullifiers that stay fixed. A note with a new nullifier in each epoch needs a message per epoch, about 6 MB for a year.

## The idea

Hash each member to a *row* and a *tag*, so that the set becomes a table. The wallet hashes its own value to a row $z$ and a tag $\tau$, and its claim is now that row $z$ does not hold $\tau$. Start with a toy table whose tags are small integers, with one tag $\tau(j)$ in each row $j$.

We work in the ring $`\mathbb{Z}_q[X]/(X^d+1)`$ for a prime $q$, with a public random matrix $B$, a public random column $p$ and an integer $b$ near $\sqrt{q}$. Write $\approx$ for equality up to small noise. The digest is a single column, $\mathsf{root}$, built so that every row $j$ has a short column $v(j)$ with

```math
\mathsf{root}\approx\tau(j)\,p+(B-bX^jI)\,v(j).
```

This has the shape of an opening of a polynomial commitment: the value at the point $X^j$, plus a linear factor times a quotient. The server computes and stores all the $v(j)$.

The wallet draws a short secret $s$ and sends two things:

```math
c\approx s\,(B-bX^zI),\qquad D\approx s\,(\mathsf{root}-\tau p).
```

The first is a vector of Module-LWE samples, which hides $z$. Not knowing the row, the server tries them all, and computes the *residue* $`D-c\,v(j)`$ for each. At the wallet's own row the linear factors match and cancel, leaving

```math
D-c\,v(z)\approx(\tau(z)-\tau)\,sp.
```

For a member the tags are equal, so this residue is just noise, and the server sees a small value. For a non-member a multiple of $sp$ remains. With its noise, $sp$ is one more Module-LWE sample, and it masks $D$. The whole message then looks uniform, and so does the residue at every row, the wallet's own included.

The wallet need not send all of $D$. At our parameters a uniform coefficient looks small about one time in ten, so 13 or 14 coefficients are enough to make a false alarm unlikely among four million rows.

Two changes take this to large sets. There are only $2d$ monomials $X^j$, so we stack the construction into a tree, with one $c$ for each level (Section C). And we *pack* dozens of tags into each row, as the roots of a polynomial, so that one residue tests them all (Section E).

It remains to convince a third party. A cheating wallet could send random bytes, which would pass. So the wallet attaches a zero-knowledge argument $\Pi$ that its message is well formed and matches a public *statement*, such as a commitment to the value. The server then gives an argument $\Psi$ that every residue is large. In the *open form* of the protocol, the message and $\Pi$ are published beside $\Psi$. In the *closed form*, $\Psi$ verifies $\Pi$ and is published alone, a recursion that is heuristic if $\Pi$ is hash-based. Both arguments are assumed, with the properties listed in Section G.

## What we prove

Call the wallet's input *true* if its tag is not in its row, and *false* otherwise. A member always gives a false input, and a non-member does so only through a hash collision (Lemma 10). Call a digest *authentic* if it has short columns, like the $v(j)$ above, for every row of the right table. In the protocol the digest also carries the verification key for $\Psi$, and is authentic only if that key is correctly built (Section G).

**Main theorem.** Take the packed scheme at the parameters of Section I, with $|U|$ rows and authentic digests. Let $\mathrm{Adv}$ bound the advantage of Module-LWE distinguishers. Assume the two arguments of Section G, with errors $`\kappa_{\Pi}`$ and $`\kappa_{\Psi}`$, and let $`\varepsilon_{\mathrm{zk}}`$ be the zero-knowledge error of $\Pi$.

1. *Soundness.* The server's test rejects every well-formed message for a member, unconditionally. The protocol has knowledge error $`\kappa_{\Pi}+\kappa_{\Psi}`$.
2. *Hiding.* Any $Q$ sessions, on adaptively chosen sets and values, can be simulated up to advantage $`Q(|U|\mathrm{Adv}+2^{-127})+\varepsilon_{\mathrm{zk}}`$. For a true input the simulator needs only the public set and the statement. For a false input it also needs the row. A wallet refuses an input that does not match its statement, and the refusal is visible.
3. *Completeness.* An honest session on a true input that matches its statement fails with probability at most $2^{-20}+|U|\mathrm{Adv}+2^{-127}$.

Our results on the ciphertext itself (Theorems 1 and 2) hold against quantum attackers, and Section G says when those on the whole protocol do. Bounds that count oracle queries are classical.

The same tree supports other hidden tests, such as acceptance by a public decision tree (Section F).

## What it costs

We size the packed scheme at four parameter sets (Section I).

| Members | Rows $\vert U\vert$ | Message, without $\Pi$ |
| --- | --- | --- |
| $2^{17.4}$ | $2^{11}$ | 32 kB |
| $2^{24.2}$ | $2^{18}$ | 52 kB |
| $2^{26.8}$ | $2^{22}$ | 47 kB |
| $2^{28.2}$ | $2^{22}$ | 58 kB |

The third message is shorter than the second because its rows hold fewer tags. The largest set is about what [Tachyon](../../01-tachyon.md), Zcash's proposed next protocol, would publish in one *epoch*, a period of the chain that we take to be 3.6 days, at 100 transactions per second and about nine values for each (Section I).

The wallet downloads the digest's root, which has 8 kB. It also needs the public matrices, which are a one-time download of 0.1 to 0.7 MB or are expanded from a seed.

All four use Module-LWE of total dimension 3,072, with $q\approx 2^{51}$ and Gaussian width 3.19. That gives [block size 668](../../code/sets/hidden-non-membership-lookup/size.py) by the core-SVP estimate, against 624 for ML-DSA-65. The parameters are not enlarged to pay for the factor $Q|U|$ in the hiding bound.

The [wallet's encoder](../../code/sets/hidden-non-membership-lookup/encoder.c) takes 0.07 to 0.18 ms. The heavy work falls on the server, which tests every row for every message. For the largest set it stores 65 GB, and [its test](../../code/sets/hidden-non-membership-lookup/server.c) costs about 8 core-seconds for one wallet, or 1.5 per wallet in batches of 32. These are measured times per row, multiplied by the number of rows, and they leave out $\Psi$. Validators also recompute each new digest to know that it is authentic, and [building it](../../code/sets/hidden-non-membership-lookup/digest.c) takes about 700 core-seconds at this size.

The message sizes are for a $\Pi$ that proves exact norm bounds on the wallet's secret and noise. With random projection, the proof is looser by a factor of about 3.35, and the sizes grow to 40–73 kB. These sizes count neither $\Psi$ nor its verification key.

The natural competitor is private information retrieval: the wallet privately fetches the part of the set around its value, and makes a hash-based proof itself. For a 32 kB record out of 8 GB, about the size of our largest set, [Akhavan Mahdavi, Patel, Seo and Yeo](https://eprint.iacr.org/2025/1352) report 320 to 712 kB of traffic at 5.2 to 1.3 core-seconds, unbatched and at their own parameters. Our message and root come to 66 kB before $\Pi$, so trial decryption gains at most a factor of 5 to 11 in traffic, and nothing if $\Pi$ has a few hundred kB. In return, retrieval needs no $\Psi$ and lets the wallet discover a false input in private, and its traffic falls further if the server stores keys for each client (Section I).

## Where it stops

*A false input leaks.* The wallet has no table, so it cannot check its claim before sending, and a small residue shows the server its row. The wallet keeps no state for this protocol, and restoring or cloning it does not affect soundness. But a restored or cloned wallet may submit a value that is already spent, so the scheme misses our goal of [reads that stay safe after a restore or a clone](../../goals.md#r44).

*Each digest needs its own message,* sent after the digest exists. That suits blocklists and *static* nullifiers, which are fixed for the life of a note. It does not suit Tachyon, which gives a note a new nullifier in each epoch. With our epochs and 100 transactions per second, a note would need 103 messages of 58 kB per year, about 6 MB before $\Pi$ (Section H).

*The server recognizes what it produced.* If the statement or the proof is published, the server can link it to the session. To keep them hidden, the wallet has to verify $\Psi$, and in the open form also $\Pi$, inside a hiding spend proof, and for hash-based arguments that step is heuristic.

## Related work

The message is a form of *laconic private set intersection*, studied by [Alamati et al.](https://eprint.iacr.org/2021/728), in which a server publishes a short hash of its set and a client's one message reveals its value only if that value is a member. [Döttling et al.](https://eprint.iacr.org/2023/404) give efficient algebraic constructions of this and other laconic primitives from LWE. Bartusek, Garg, Jain and Policharla apply one-message matching to [traceable messaging](https://eprint.iacr.org/2022/1643), with a public key that grows with the set, and make it laconic for [authenticated inputs](https://eprint.iacr.org/2025/1108). [Scheffler, Kulshrestha and Mayer](https://eprint.iacr.org/2023/029) add public verification to private hash matching.

Trial tests paired with a proof of well-formedness appear in lattice-based revocation, in the work of [Langlois, Ling, Nguyen and Wang](https://eprint.iacr.org/2014/033) and of [Jeudy and Sanders](https://eprint.iacr.org/2025/1225). Masked vanishing polynomials, which we use for packing, are the tool of [Chen, Laine and Rindal](https://eprint.iacr.org/2017/299) for set intersection under homomorphic encryption. [Chen, Huang, Laine and Rindal](https://eprint.iacr.org/2018/787) and [Cong et al.](https://eprint.iacr.org/2021/1116) build on their protocol. [Fiore and Nitulescu](https://eprint.iacr.org/2016/112) study extraction from a prover that has an oracle, which our non-malleability bound for the closed form asks of $\Psi$ (Section G), and show that, given one-way functions, no succinct argument in the standard model has it for every oracle.

Others reach similar goals by different means: [Rosenberg, Maller and Miers](https://eprint.iacr.org/2021/1577) for anonymous blocklists, [Soóki-Tóth, Glasz, Kavousi and Seres](https://eprint.iacr.org/2026/832) for delegated updates of accumulator proofs, [Farber Brodsky, Choudhuri, Jain and Paneth](https://eprint.iacr.org/2026/909) for private membership and lookup with malicious security, and [Edalatnejad et al.](https://eprint.iacr.org/2026/1189) for credential revocation.

## A. Notation and assumptions

**The ring.** Let $d$ be a power of two, $R=\mathbb{Z}[X]/(X^d+1)$, $q$ an odd prime and $R_q=R/qR$. The module rank is $n$, and the total dimension is $\nu=nd$. We identify $R^a$ with $\mathbb{Z}^{ad}$ by coefficients, and write $\Vert\cdot\Vert$ for the Euclidean norm of a vector and the spectral norm of a real matrix. Multiplication by a monomial is a signed permutation of coefficients, so it preserves norms. The map $`w\mapsto w^{*}`$ sends $X$ to $X^{-1}$, and multiplication by $`w^{*}`$ is the transpose of multiplication by $w$.

**Windows.** For $y\in R_q$, let $y_t$ be coefficient $t$. The *window* $`\mathrm{Win}_k(y)=(y_0,\ldots,y_{k-1})`$ keeps the first $k$ coefficients. Each scheme sets a threshold $\beta$, and a vector over $`\mathbb{Z}_q`$ is *far* if some entry has no integer lift of size at most $\beta$. This is what it means for a residue to be large.

**Window families.** We will need many short pseudorandom windows. One Module-LWE sample has $d$ coefficients, so we cut several windows from each. For a length $w\le d$ and a count $N_w$, let $n_w=\lfloor d/w\rfloor$ and draw $\lceil N_w/n_w\rceil$ uniform columns $P^{(0)},P^{(1)},\ldots\in R_q^n$, which form a matrix $P$. The *window family* consists of their shifts

```math
P_p=X^{-w(p\bmod n_w)}P^{(\lfloor p/n_w\rfloor)},\qquad 0\le p<N_w.
```

For ring elements $\psi^{(0)},\psi^{(1)},\ldots$, let $\psi[p]$ be the $w$ coefficients of $\psi^{(\lfloor p/n_w\rfloor)}$ that start at $w(p\bmod n_w)$. These windows are disjoint and do not wrap around, and $`\mathrm{Win}_w(sP_p)=(sP)[p]`$ for every row vector $s$.

**Gaussians.** Put $`\rho_{\Sigma,c}(x)=\exp(-\frac{1}{2}(x-c)^{\top}\Sigma^{-1}(x-c))`$, and let $`\mathcal{D}_{\Sigma,c}`$ be the distribution on $\mathbb{Z}^a$ proportional to it. The center $c$ is 0 unless stated, and *width* $s$ means $\Sigma=s^2I$. We take one-dimensional discrete Gaussians as sampled exactly, and the reduction's real arithmetic as exact. Section B uses the following constants.

- From width $\eta=2.37$ up, a Gaussian's total mass on the integers hardly depends on its center. The error is measured by $`\varepsilon=4.01e^{-2\pi^2\eta^2}<2^{-157.9}`$.
- The assumption has width $`s_{*}=3.19`$. The reduction adds noise of width $s_1$, where $`s_{*}^{-2}+s_1^{-2}=\eta^{-2}`$, and so reaches the width $s_0=4.77$ given by $`s_0^2=s_{*}^2+s_1^2`$.
- The wallet uses a larger width $s_x>s_0$. Let $s'$ solve $s_x^{-2}+s^{\prime-2}=s_0^{-2}$, and put $r=s'/\sqrt{1-\eta^2/s^{\prime 2}}$. The packed parameter sets have $s_x=5.5$ and $r=9.86$.

**Closeness.** We write $e^{\pm a}$ for a factor in $[e^{-a},e^a]$. Two distributions are *$`a`$-close* if their ratio is $e^{\pm a}$ at every point, and their statistical distance is then at most $a$. If $P(x)=\gamma P'(x)e^{\pm a}$ for distributions $P,P'$ and a constant $\gamma$, then summing gives $\gamma=e^{\pm a}$, so the two are $2a$-close.

**Tails.** A real random vector $\xi$ has subgaussian *proxy* $\Sigma$ if $\mathbb{E}\exp\langle a,\xi\rangle\le\exp(a^{\top}\Sigma a/2)$ for all vectors $a$. For reals $a,x>0$, let $\Upsilon(a,x)>1$ solve $\frac{a}{2}(\Upsilon-1-\ln\Upsilon)=x$. This is the margin that Lemma 3 puts on a squared norm in $a$ dimensions, for a failure probability of $e^{-x}$.

**Dropping bits.** The wallet shortens its message by dropping low bits. For an integer $\Delta\ge 1$ and $y\in[0,q)$, put $`[y]_{\Delta}=\Delta\lfloor y/\Delta\rfloor+\lfloor\Delta/2\rfloor`$. The error $`[y]_{\Delta}-y`$ has size at most $\lfloor\Delta/2\rfloor$. With tail parameters $x_G,x_R>0$, our bounds on the norm of $a$ Gaussian entries and of $a$ rounding errors are

```math
\mathrm{gs}(a)=s_x\sqrt{\Upsilon(a,x_G)\,a},\qquad\mathrm{rd}(\Delta,a)^2=a\,(1+\Delta/q)\frac{\Delta^2+2}{12}+\frac{\Delta^2}{4}\sqrt{a\,x_R/2}.
```

**Module-LWE.** For $A$ uniform in $R_q^{n\times N}$ and row vectors $s\in R^n$, $e\in R^N$ of width $`s_{*}`$, the problem is to tell $(A,sA+e)$ from $(A,\text{uniform})$. This is the normal form, with Gaussian secret and error, as in Definition 3 of [Hwang et al.](https://eprint.iacr.org/2026/1585), and the width is that of the homomorphic encryption standard of [Albrecht et al.](https://eprint.iacr.org/2019/939) Each theorem gives its number $N$ of samples. $\mathrm{Adv}$ is the largest difference of acceptance probabilities over distinguishers of the reduction's size, which covers the adversary, all its sessions and a pass over every table that it lists.

Public matrices are uniform. Lemma 9 plants a shift in them, so expanding them from a seed needs a random oracle, programmed once before the adversary starts.

## B. Gaussian tools

The wallet's $D$ contains $`s\,\mathsf{root}`$, which is not a fresh Module-LWE sample, because the root depends on the public matrices and on a table that the attacker may choose. The hiding proofs will rewrite it as a combination of real samples plus a leftover $Mx$, where $x$ lists the secret and the errors, and $M$ is a known integer matrix. The wallet covers the leftover with extra noise $f$, and $Mx+f$ is called a *hint*.

Noise wide enough to hide $Mx$ statistically would need a far larger modulus. Lemma 4 shows that width $r\Vert M\Vert$ is enough. The hint may then say something about $x$, but it leaves enough Gaussian uncertainty to hold a fresh Module-LWE secret. We follow the reductions of [Kim, Lee, Seo and Song](https://eprint.iacr.org/2023/623) and [Hwang et al.](https://eprint.iacr.org/2026/1585), with the explicit constants that our parameter sets use.

**Lemma 1 (mass and sampler).** Let $\Sigma\succeq\eta^2I$ have dimension $a$. There is a $\gamma$, depending only on $\Sigma$, such that for all $c$ we have $`\rho_{\Sigma,c}(\mathbb{Z}^a)=\gamma e^{\pm a\varepsilon/2}`$, and an efficient sampler outputs $x$ with probability $`\rho_{\Sigma,c}(x)\gamma^{-1}e^{\pm a\varepsilon/2}`$.

*Proof.* In one dimension, for $s\ge\eta$, Poisson summation gives

```math
\sum_ke^{-(k-c)^2/2s^2}=s\sqrt{2\pi}\,\Big(1+2\sum_{j\ge 1}e^{-2\pi^2s^2j^2}\cos 2\pi jc\Big)=s\sqrt{2\pi}\,e^{\pm\varepsilon/2}.
```

In general, write $\Sigma^{-1/2}=OT$ with $O$ orthogonal and $T$ upper triangular with positive diagonal $t_i$. The columns of $\Sigma^{-1/2}$ have length at most $1/\eta$, so $t_i\le 1/\eta$. The exponent of $`\rho_{\Sigma,c}(x)`$ is $`-\frac{1}{2}\sum_it_i^2(x_i-c'_i)^2`$, where $`c'_i`$ depends only on $`x_{i+1},\ldots,x_a`$. The sampler draws $x_a,\ldots,x_1$ in turn, with $x_i$ of width $1/t_i$ and center $`c'_i`$. Each normalizer is $`\sqrt{2\pi}\,t_i^{-1}e^{\pm\varepsilon/2}`$, which gives the second claim with $\gamma=\prod_i\sqrt{2\pi}/t_i$. Summing over $x$ gives the first. ∎

A linear image of a Gaussian is lopsided. The next lemma makes it spherical by adding noise of the complementary shape.

**Lemma 2 (rerandomization).** Let $M\in\mathbb{Z}^{a'\times a}$, $\varsigma>\eta$, $s_f>0$ and $\Vert M\Vert^2\varsigma^2/s_f^2\le 1-\eta^2/\varsigma^2$. Put $F=s_f^2I-\varsigma^2MM^{\top}$. Let $y\in\mathbb{Z}^a$ have width $\varsigma$, and let $`f'\sim\mathcal{D}_{F,c}`$. Then $My+f'$ is $a\varepsilon$-close to the Gaussian of width $s_f$ and center $c$. If $s_f\ge\varsigma$, then $f'$ can come from the sampler of Lemma 1, and the result is $(a+a')\varepsilon$-close.

*Proof.* We have $F\succeq(\eta^2/\varsigma^2)s_f^2I\succ 0$, and so $F\succeq\eta^2I$ when $s_f\ge\varsigma$. Completing the square in $y$ gives

```math
\rho_{\varsigma^2I}(y)\,\rho_{F,c}(x-My)=\rho_{s_f^2I,c}(x)\,\rho_{\Gamma,c'}(y),
```

where $c'$ depends on $x$ and $\Gamma=(\varsigma^{-2}I+M^{\top}F^{-1}M)^{-1}=\varsigma^2I-\varsigma^4s_f^{-2}M^{\top}M$. The hypothesis says that $\Gamma\succeq\eta^2I$. Sum over $y$ and use Lemma 1. ∎

**Lemma 3 (tails).**

- (a) $`\mathcal{D}_{\Sigma}`$ has proxy $\Sigma$. A scalar with proxy $s^2$ exceeds $s\sqrt{2x}$ in size with probability at most $2e^{-x}$.
- (b) If $\xi$ has proxy $\Sigma$ with $\Vert\Sigma\Vert\le p$ and $`\mathrm{tr}\,\Sigma\le ap`$, then $`\Pr[\Vert\xi\Vert^2\ge\Upsilon(a,x)\,ap]\le e^{-x}`$.
- (c) For $y$ uniform in $[0,q)^a$, $`\Pr[\Vert[y]_{\Delta}-y\Vert>\mathrm{rd}(\Delta,a)]\le e^{-x_R}`$.

*Proof.* (a) Completing the square gives $`\mathbb{E}e^{\langle\alpha,x\rangle}=e^{\alpha^{\top}\Sigma\alpha/2}\rho_{\Sigma,\Sigma\alpha}(\mathbb{Z}^a)/\rho_{\Sigma,0}(\mathbb{Z}^a)`$. By Poisson summation the first mass is a sum of positive terms times phases, and the second is the same sum without phases, so their ratio is at most 1. The scalar bound is Markov's inequality.

(b) Let $\gamma$ be standard normal, and let $p_i$ be the eigenvalues of $\Sigma$. For $`0<2\theta p<1`$,

```math
\mathbb{E}e^{\theta\Vert\xi\Vert^2}=\mathbb{E}e^{\sqrt{2\theta}\langle\gamma,\xi\rangle}\le\mathbb{E}e^{\theta\gamma^{\top}\Sigma\gamma}=\prod_i(1-2\theta p_i)^{-1/2}.
```

The function $-\ln(1-2\theta y)$ is convex and vanishes at 0, so the product is at most $(1-2\theta p)^{-a/2}$. Markov's inequality with $2\theta p=1-1/\Upsilon$ gives $(\Upsilon e^{1-\Upsilon})^{a/2}=e^{-x}$.

(c) Each remainder modulo $\Delta$ has probability at most $(1+\Delta/q)/\Delta$, and the mean squared error over the remainders is at most $(\Delta^2+2)/12$. The squared errors are independent and lie in $[0,\Delta^2/4]$, so Hoeffding's inequality applies. ∎

In the next lemma the adversary chooses $M$ after seeing the public matrix. It may also stop early, which Lemma 9 will use when it guesses the wallet's row wrongly.

**Lemma 4 (one hint).** Let $x=(s,e)\in R^{n+N}$ have width $s_x$ and dimension $a=(n+N)d$, and let $s_f\ge r$. An adversary sees the uniform matrix $A$. It either stops with output 0, or names an integer matrix $M$ with $a'$ rows and $r\Vert M\Vert\le s_f$. Let $\pi_0$ be the probability of the second case, in which it gets a row vector $b$ and the hint $Mx+f$, with $f$ of width $s_f$. It tells $b=sA+e$ from a uniform $b$, independent of $(x,f)$, with advantage at most $\mathrm{Adv}+\pi_0(3a+2a')\varepsilon$.

*Proof.* First we show that the hint can be computed from a noisy copy of $x$, whatever $M$ is. Draw $y$ of width $s'$ and put $h=x+y$. Replace the hint by $Mh+f'=Mx+(My+f')$, with $f'$ from the sampler for $s_f^2I-s^{\prime 2}MM^{\top}$. Lemma 2 with $\varsigma=s'\le r$ bounds the change by $(a+a')\varepsilon$ for every $A,M,x$. Make this change in both worlds. The view is now a function of $(A,b,h)$ and independent randomness.

Given $h$, each coordinate of $x$ has a distribution proportional to $\exp(-x^2/2s_x^2-(h-x)^2/2s^{\prime 2})$, which is the Gaussian of width $s_0$ and center $c_0=s_0^2s^{\prime-2}h$. The reduction can reach that distribution from a Module-LWE secret by adding noise. On input $`(A,b^{*})`$ it draws its own $x',y$ and sets $h=x'+y$. It then draws $\delta=(\delta_s,\delta_e)$ of width $s_1$ and center $c_0$, and sets $`b=b^{*}+\delta_sA+\delta_e`$.

If $`b^{*}`$ has secret $`x^{*}`$, then $b$ has secret $`x^{*}+\delta`$. Lemma 2 with $M=I$, $`\varsigma=s_{*}`$ and $s_f=s_0$ has $\Gamma=\eta^2I$, so $`x^{*}+\delta`$ is $a\varepsilon$-close to the conditional distribution. If $`b^{*}`$ is uniform, then $b$ is uniform and independent of $h$. The three statistical steps change nothing when the adversary stops, which gives the factor $\pi_0$. ∎

## C. The tree and its digest

The digest reuses the tree of [monomial-tree laconic encryption](../delivery/monomial-tree-laconic-encryption.md), with every node full. To see how a node works, give it just two children, at the points $\mu=1$ and $\mu=-1$. Let $f_0+f_1\mu$ be the line through their values. Split its slope into two digits, $f_1=bh+l$, which are both short if $b$ is near $\sqrt{q}$. The node's value is $f_0+Bh$, for a public matrix $B$, and at either point

```math
f_0+Bh=(f_0+f_1\mu)+(B-b\mu I)\,h-\mu l.
```

That is the child's value, plus the linear factor times a short column, minus a short error. A real node has $2d$ children, at the points $\mu=X^a$, and repeats this step along Horner's rule. Monomials are the right points because their powers never lengthen a digit.

**Shape.** The index set is $`U=\{0,\ldots,2d-1\}^L`$. The public data are uniform matrices $B_1,\ldots,B_L\in R_q^{n\times n}$ and integers $b,b_0$. Put $\bar{b}=\lceil q/b\rceil$ and $d'=2d-1$. In a *tree*, every inner node has $2d$ children and reads a variable $`l\in\{1,\ldots,L\}`$, and no path reads a variable twice. An index $z\in U$ *reaches* one leaf, by taking child $z_l$ at a node that reads $l$. Each leaf $j$ holds a value $y(j)\in R_q^n$. In a *table*, level $l$ reads variable $l$, so the leaves are the elements of $U$, and these are its rows. The more general shape serves the decision trees of Section F.

**Authentic digests.** For a column $w$ over $R$, let $M_k(w)$ be the integer matrix of the map $`x\mapsto\mathrm{Win}_k(xw)`$ on row vectors $x$. Take a vector $\mathsf{root}\in R_q^n$, with columns $V(j)=(v_1,\ldots,v_L)\in R^{Ln}$ and $\lambda(j)\in R^n$ for *every* leaf $j$. It is *authentic* for the leaf values if, for every $z\in U$ and the leaf $j$ that it reaches,

```math
\mathsf{root}=y(j)+\sum_l(B_l-bX^{z_l}I)v_l-\lambda(j),
```

```math
\Vert V(j)\Vert\le B_v,\qquad\Vert\lambda(j)\Vert\le B_{\lambda},\qquad\Vert M_k(V(j),\lambda(j))\Vert<B_M.
```

We call the first line the *digest equation*. The bounds $B_v$ and $`B_{\lambda}`$ will keep a member's residue small, and $B_M$ will bound the hint. Their squares are rounded up to integers. Theorems 1 to 3 use nothing else about the digest, and the rest of this section shows how to build one for any leaf values.

**Building the digest.** Each column is a sum of hundreds or thousands of digits. We round at random, so that the digits have mean zero whatever the table holds, and their sum grows only like a random walk.

For integers $w,m$, let $`\mathrm{Rd}_m(w)`$ be the pair $(h,l)$ with $w=mh+l$, where $h=\lfloor w/m\rfloor+1$ with probability $(w\bmod m)/m$ and $h=\lfloor w/m\rfloor$ otherwise. So $l$ has mean 0 and lies in an interval of length $m$. $\mathrm{Split}$ acts on each coefficient $w\in[0,q)$ with fresh randomness. It takes the second component $\tilde{w}$ of $`\mathrm{Rd}_q(w)`$, which is a lift of $w$ with mean 0, and outputs $`\mathrm{Rd}_b(\tilde{w})`$.

A node that reads variable $l$ and has child values $`y_0,\ldots,y_{d'}`$ does the following.

1. Interpolate: put $f_i=(2d)^{-1}\sum_aX^{-ia}y_a$ for $0\le i\le d'$.
2. Run Horner's rule from $`w_{d'}=f_{d'}`$. For $i=d',\ldots,1$, put $(h_i,l_i)=\mathrm{Split}(w_i)$ and $`w_{i-1}=f_{i-1}+B_lh_i`$. The node's value is $w_0$.
3. Give child $a$ the columns $`v(a)=\sum_{i\ge 1}X^{a(i-1)}h_i`$ and $`\lambda'(a)=\sum_{i\ge 1}X^{ai}l_i`$, computed over $R$.

The top node's value $w_0$ is shortened by dropping low bits: let $`(h_0,l_0)=\mathrm{Rd}_{b_0}(w_0)`$ and $\mathsf{root}=b_0h_0$. For a leaf $j$, let $v_l$ be the $v(a)$ of the edge on its path that reads $l$, or zero if there is none. Let $\lambda(j)$ be $l_0$ plus the $\lambda'(a)$ along the path. Finally, check the three norms at all leaves, and if one fails, repeat everything with new randomness.

**Lemma 5 (path identity).** The output satisfies the digest equation.

*Proof.* For $a$ not divisible by $2d$ we have $X^a\ne 1$ and $`(X^a-1)\sum_{i\le d'}X^{ia}=X^{2da}-1=0`$. Since $R$ is a domain, the sum is 0. Hence step 1 interpolates: $\sum_if_iX^{ia}=y_a$.

Let $\mu=X^a$. Since $bh_i\equiv w_i-l_i$, we have $B_lh_i=(B_l-b\mu I)h_i+\mu(w_i-l_i)$, and so

```math
\mu^{i-1}w_{i-1}=\mu^{i-1}f_{i-1}+(B_l-b\mu I)\mu^{i-1}h_i+\mu^iw_i-\mu^il_i.
```

The sum over $i$ telescopes to $w_0=y_a+(B_l-b\mu I)v(a)-\lambda'(a)$. Induct along the path and subtract $l_0$. ∎

The third check concerns a spectral norm, but it can be made exactly from $k$ inner products.

**Lemma 6 (window norm).** Let $a_t=\langle X^tw,w\rangle$.

- (a) Every row of the matrix $M_k(w)$ is a signed permutation of $w$, and $`\Vert M_k(w)\Vert\le\sqrt{k}\,\Vert w\Vert`$.
- (b) $M_k(w)M_k(w)^{\top}$ has entries $`a_{|i-i'|}`$. So $`\Vert M_k(w)\Vert<B_M`$ holds exactly when all leading minors of the integer matrix $`B_M^2I-(a_{|i-i'|})`$ are positive. It is enough that $`a_0+\sum_{1\le t\le i}|a_t|+\sum_{1\le t<k-i}|a_t|<B_M^2`$ for all $`0\le i<k`$.
- (c) For stacked matrices, $\Vert(M_1;\ldots;M_J)\Vert^2\le\sum_i\Vert M_i\Vert^2$, and the same holds for matrices side by side.

*Proof.* For (c), use $\Vert Mx\Vert^2=\sum_i\Vert M_ix\Vert^2$, and transpose for the other case. Next, $`(xw)_i=\langle X^i,xw\rangle=\langle X^iw^{*},x\rangle`$, so row $i$ of the matrix is $`X^iw^{*}`$. This and (c) give (a). For (b), the map $`*`$ preserves inner products, so $`\langle X^iw^{*},X^{i'}w^{*}\rangle=\langle X^{-i}w,X^{-i'}w\rangle=a_{i'-i}`$, and $`a_{-t}=a_t`$ by symmetry. Then use Sylvester's criterion and Gershgorin's theorem. ∎

**Lemma 7 (the checks pass for every table).** Let $p_v=d'(\bar{b}^2+b+1)/4$, $`p_{\lambda}=Ld'(b^2+b)/4+b_0^2/4`$, $`T=L\nu p_v+\nu p_{\lambda}`$ and $x=\ln(6|U|)$, and set

```math
B_v^2=\Upsilon(L\nu,x)L\nu p_v,\qquad B_{\lambda}^2=\Upsilon(\nu,x)\nu p_{\lambda},
```

```math
B_M^2=\Big(\frac{32}{31}\Big)^2\Upsilon\Big(\frac{T}{k\max(p_v,p_{\lambda})},x+k\ln 9\Big)T.
```

For all leaf values and all $B_l$, one run with uniform randomness passes with probability at least $1/2$.

*Proof.* Fix a leaf. We first find a proxy for its columns. Order the random choices as they are made, children before parents, so that each $w_i$ is fixed by earlier choices. Given the past, $\tilde{w}$ has mean 0 and range $q$, and then the low digit $l$ has mean 0 and range $b$. For reals $\alpha_1,\alpha_2$ we have $\alpha_1h+\alpha_2l=\alpha_1\tilde{w}/b+(\alpha_2-\alpha_1/b)l$. By Hoeffding's lemma, four times its conditional proxy is at most

```math
\alpha_1^2\bar{b}^2+(\alpha_2b-\alpha_1)^2\le\alpha_1^2(\bar{b}^2+b+1)+\alpha_2^2(b^2+b).
```

A linear form in $(V,\lambda)$ is a sum of such terms. Each weight on $V$ occurs $d'$ times up to sign. Each weight on $\lambda$ occurs at most $Ld'$ times, and once more for $l_0$. Peeling off conditional expectations from the last choice to the first shows that $(V,\lambda)$ has a diagonal proxy with entries $p_v$ and $`p_{\lambda}`$. By Lemma 3(b), each of the first two checks fails with probability at most $e^{-x}$.

For the third check, let $w=(V,\lambda)$ and $M=M_k(w)$, and consider one direction at a time. Read a unit vector $\alpha\in\mathbb{R}^k$ as a polynomial of degree below $k$, so that $`\Vert M^{\top}\alpha\Vert=\Vert\alpha w^{*}\Vert=\Vert\alpha^{*}w\Vert`$. The matrix of multiplication by $`\alpha^{*}`$ on one ring element has rows of length 1 and norm at most $\Vert\alpha\Vert_1\le\sqrt{k}$. So $`\alpha^{*}w`$ has a proxy of trace $T$ and norm at most $`k\max(p_v,p_{\lambda})`$.

Now take a maximal $1/4$-separated set on the unit sphere. It has at most $9^k$ points, by comparing the volumes of balls of radius $1/8$ and $9/8$. By Lemma 3(b), all its points have $`\Vert M^{\top}\alpha\Vert<\frac{31}{32}B_M`$, except with probability $e^{-x}$. Let $\alpha_0$ be a top unit eigenvector of $MM^{\top}$, and $\alpha$ a point within $1/4$ of it. Then $\langle\alpha,\alpha_0\rangle\ge 31/32$ and $\Vert M^{\top}\alpha\Vert\ge\langle\alpha,\alpha_0\rangle\Vert M\Vert$, so $`\Vert M\Vert<B_M`$. A union bound over at most $|U|$ leaves and three checks gives $1/2$. ∎

To make the digest deterministic, take the randomness of run $i$ from a hash of the parameters, the leaf values and $i$. Suppose that the hash is a random oracle with $Q_H$ classical queries, the builder's included. By a union bound over the tables queried, a table that needs more than $i$ runs is found with probability at most $Q_H2^{-i}$. Such a table would only delay the digest.

## D. Fail-open encodings

All our schemes share one interface, which is all that the protocol of Section G uses. We call such a scheme a *fail-open encoding*, because it hides a true input but opens visibly on a false one.

**Syntax.** The public data $\mathsf{pub}$ are uniform. A *digest* $\mathsf{dg}$ belongs to a *table* $\mathsf{tb}$, which here stands for all that the server holds, including $\mathsf{dg}$ and the columns $V(j),\lambda(j)$. The table defines a predicate $\mathcal{R}$ on hidden inputs $\omega$, and $\omega$ is true if $\mathcal{R}(\omega)=1$. Both $\mathcal{R}(\omega)$ and the authenticity of $(\mathsf{dg},\mathsf{tb})$ can be computed from $\mathsf{tb}$. An encoding has four parts.

- The wallet's $\mathrm{Enc}(\mathsf{dg},\omega)$ outputs a message $m$, which may be $\bot$, and a witness $\varrho$.
- The server's $\mathrm{Test}(\mathsf{tb},m)$ accepts or rejects, and always rejects $\bot$.
- The relation $`\mathrm{WF}_{\sigma}(\mathsf{dg},m,\omega,\varrho)`$ says that $m$ is well formed. The *slack* $\sigma\ge 1$ allows for an argument that proves norm bounds only up to that factor, and $`\mathrm{WF}_1`$ implies $`\mathrm{WF}_{\sigma}`$.
- The *leak* $\mathrm{lk}(\omega)$ is what the message may reveal. On every true input it is the constant $\top$.

We ask for four properties, each for authentic digests.

- *Opening.* For all $m,\omega,\varrho$, if $`\mathrm{WF}_{\sigma}(\mathsf{dg},m,\omega,\varrho)`$ holds and $\mathcal{R}(\omega)=0$, then $\mathrm{Test}$ rejects $m$.
- *Honest messages,* with error $`\delta_{\mathrm{wf}}`$. For every $\omega$, the encoder's output has $`\Pr[m\ne\bot\text{ and }\mathrm{WF}_1\text{ fails}]\le\delta_{\mathrm{wf}}`$.
- *Hiding,* with error $\varepsilon_h$. The adversary sees $\mathsf{pub}$ and outputs an authentic $(\mathsf{dg},\mathsf{tb})$ and an input $\omega$. It gets $m$ either from $\mathrm{Enc}(\mathsf{dg},\omega)$ or from a simulator $\mathrm{Sim}(\mathsf{tb},\mathrm{lk}(\omega))$, and tells which with advantage at most $\varepsilon_h$. In the *selective* game it must name the index $z$ in $\omega$ before seeing $\mathsf{pub}$.
- *False alarm,* with error $\varepsilon_c$. $\mathrm{Test}$ rejects $\mathrm{Sim}(\mathsf{tb},\top)$ with probability at most $\varepsilon_c$.

**Encoding the index.** Every scheme hides its index $z$ in the same way, with $n$ Module-LWE samples for each level. The encoder draws fresh row vectors $s,e_1,\ldots,e_L\in R^n$ of width $s_x$ and sets

```math
c_l=s(B_l-bX^{z_l}I)+e_l.
```

Write $c=(c_1,\ldots,c_L)$ and $e=(e_1,\ldots,e_L)$. The message carries the rounded $`\bar{c}=[c]_{\Delta_c}`$, and the encoder outputs $\bot$ if $\Vert\bar{c}-c\Vert>\mathrm{rd}(\Delta_c,L\nu)$.

Put $B_s=\mathrm{gs}(\nu)$ and $B_e=\mathrm{gs}(L\nu)+\mathrm{rd}(\Delta_c,L\nu)$. Every $`\mathrm{WF}_{\sigma}`$ demands $z\in U$ and integer $s,\bar{e}$ with $`\bar{c}_l=s(B_l-bX^{z_l}I)+\bar{e}_l`$, $\Vert s\Vert\le\sigma B_s$ and $\Vert\bar{e}\Vert\le\sigma B_e$. By the next lemma, the tree then adds noise of size at most $`\beta_0=\sigma(B_eB_v+B_sB_{\lambda})`$ to each coefficient of the residue at the wallet's leaf. We need this worst-case bound because a cheating wallet chooses its own noise.

**Lemma 8 (residue).** Let $z$ reach leaf $j$ of an authentic digest, and let $c_l=s(B_l-bX^{z_l}I)+e_l$ for any $s,e$. Then

```math
s\,\mathsf{root}=s\,y(j)+cV(j)-\big(eV(j)+s\lambda(j)\big),
```

and every coefficient of the last bracket has size at most $`\Vert e\Vert B_v+\Vert s\Vert B_{\lambda}`$.

*Proof.* Multiply the digest equation by $s$. Use Lemma 6(a) and the Cauchy–Schwarz inequality on each of the two products. ∎

The hiding proofs must make $c$ look uniform while the attacker holds a hint. But $c$ consists of samples for the matrices $B_l-bX^{z_l}I$, and the reduction has to publish the $B_l$ before it learns $z$. So it guesses $z$, and this guess is the source of the factor $|U|$.

**Lemma 9 (planting the index).** Consider an encoding whose unrounded message is an efficient function of the adversary's output, fresh randomness, $c$, further samples $\psi=sP+e'$ and a hint $Mx+f$. Here $P$ is a fixed block of $\mathsf{pub}$ that holds all its $N_P$ *mask columns*, $e'$ has width $s_x$, and $x=(s,e,e')$. The matrix $M$ is fixed by the adversary's output, and $f\in\mathbb{Z}^{a'}$ has width $s_f\ge r\max(1,\Vert M\Vert)$. Then replacing $(c,\psi)$ by uniform values, independent of $(x,f)$, is noticed with advantage at most $`|U|\,\mathrm{Adv}+(3a+2a')\varepsilon`$, with $N=Ln+N_P$ samples and $a=(n+N)d$. In the selective game the factor $|U|$ is absent.

*Proof.* Draw $`z^{*}`$ uniformly from $U$. Given $`A=[B_1^{*}\,\Vert\cdots\Vert\,B_L^{*}\,\Vert\,P]`$, set $`B_l=B_l^{*}+bX^{z_l^{*}}I`$. Then $\mathsf{pub}$ is uniform and independent of $`z^{*}`$. Stop with output 0 unless the adversary names $`z=z^{*}`$. This multiplies both acceptance probabilities by $1/|U|$, and makes $\pi_0\le 1/|U|$. When $`z=z^{*}`$ we have $(c,\psi)=sA+(e,e')$. Apply Lemma 4 and multiply by $|U|$. In the selective game, take $`z^{*}=z`$. ∎

## E. Packed non-membership

The server's work grows with the number of rows, so we want one residue to test many tags. Suppose that a row holds the tags 3 and 5, the roots of $Z(t)=15-8t+t^2$. A wallet with tag $t$ picks a uniform *mask* $\kappa$ and encrypts the masked powers of $t$, using public columns $P_0,P_1,P_2$:

```math
K_0\approx sP_0+\kappa,\qquad K_1\approx sP_1+t\kappa,\qquad K_2\approx sP_2+t^2\kappa.
```

The server combines them with the coefficients of $Z$, and gets $15K_0-8K_1+K_2\approx sy+Z(t)\kappa$, where $y=15P_0-8P_1+P_2$. We make this $y$ the row's leaf value. If the row is the wallet's, then $c$ and $`D\approx s\,\mathsf{root}`$ give the server $sy$ up to noise, by Lemma 8, and it is left with $Z(t)\kappa$. That is zero if $t$ is 3 or 5, and uniform otherwise. The same three ciphertexts serve every row with up to two tags.

The full scheme refines this in two ways. A real row's coefficients can be of size $q/2$ and would blow up the noise, so we split each into two digits. And a tag has $u$ entries, to make collisions rare. Only the first needs its powers, and the others are compared with values interpolated from the row. The $u$ comparisons use shifted windows of one mask vector, so that they can share their ciphertexts without canceling each other.

**Table.** Fix integers $C\ge 2$, $u\ge 1$ and $k$, with $k'=k+u-1\le d$. A *tag* is $`t=(t_1,\ldots,t_u)\in\mathbb{Z}_q^u`$. Row $j\in U$ holds a set $S_j$ of fewer than $C$ tags with distinct first entries. The hidden input is $\omega=(z,t)$, and it is true if $t\notin S_z$. The leak of a false input is $z$.

Let $Z_j$ be the monic polynomial whose roots are the first entries of the tags in $S_j$. For $`1\le i<u`$, let $`I_{j,i}`$ be the polynomial of degree below $|S_j|$ with $`I_{j,i}(\tau_1)=\tau_{i+1}`$ for all $\tau\in S_j$. An empty row has $Z_j=1$ and $`I_{j,i}=0`$. The row's $u$ comparisons are

```math
\alpha_0=Z_j(t_1),\qquad\alpha_i=t_{i+1}-I_{j,i}(t_1).
```

They all vanish exactly when $t\in S_j$. Indeed, $\alpha_0=0$ says that $t_1$ is the first entry of some member, and the other equations then say that $t$ equals that member.

Each $\alpha_i$ is a linear form, with at most $C$ nonzero coefficients, in the vector $\phi(t)=(1,t_1,\ldots,t_1^{C-1},t_2,\ldots,t_u)$. Let $`g=\lceil\sqrt{q}\,\rceil`$, and write each centered coefficient as $w_0+gw_1$ with $|w_0|\le g/2$, so that $|w_1|\le(g+1)/2$. To match, take each entry $`\phi_{\iota}`$ of $\phi(t)$ twice: put $`\phi'_p=g^l\phi_{\iota}`$ for $p=(\iota,l)$ with $`l\in\{0,1\}`$. Number these indices $0,\ldots,N_w-1$, where $N_w=2(C+u-1)$. The digits then form integer vectors $W_j^i$ with

```math
\alpha_i=\sum_pW_j^i[p]\,\phi'_p,\qquad\Vert W_j^i\Vert\le B_W=\sqrt{2C}\,(g+1)/2.
```

Take a window family $P_p$ of length $k'$ and count $N_w$, on $N_P$ mask columns. The leaf values are

```math
y(j)=\sum_{i<u}X^{-i}\sum_pW_j^i[p]\,P_p.
```

The digest is one root. It counts as authentic only for these leaf values, computed from the sets $S_j$.

**Encode.** Encode $z$ as in Section D. Draw also a uniform mask $`\kappa\in\mathbb{Z}_q^{k'}`$, errors $e_p^K\in\mathbb{Z}^{k'}$ of width $s_x$, and $f\in\mathbb{Z}^k$ of width $s_f$. Put

```math
K_p=\mathrm{Win}_{k'}(sP_p)+\phi'_p\kappa+e_p^K,\qquad D=\mathrm{Win}_k(s\,\mathsf{root})+f,\qquad\bar{K}=[K]_{\Delta_K}.
```

In all, $K$ has $n_K=N_wk'$ entries. Output $\bot$ if $\Vert\bar{K}-K\Vert>\mathrm{rd}(\Delta_K,n_K)$, and otherwise $m=(\bar{c},\bar{K},D)$.

**Well-formedness.** Beyond the conditions of Section D, $`\mathrm{WF}_{\sigma}`$ demands a single $t$, a single $\kappa$ and integer $\bar{e}^K,f$ that satisfy the equations for $K_p$ and $D$, with $\bar{K},\bar{e}^K$ in place of $K,e^K$. The bounds are $\Vert\bar{e}^K\Vert\le\sigma B_K$ and $`\Vert f\Vert_{\infty}\le B_f`$, where $B_K=\mathrm{gs}(n_K)+\mathrm{rd}(\Delta_K,n_K)$ and $B_f=s_f\sqrt{2(x_G+\ln 2k)}$.

**Test.** The residue at row $j$ is the vector with entries

```math
D_{\tau}-(\bar{c}V(j))_{\tau}-\sum_{i<u}\sum_pW_j^i[p]\,\bar{K}_{p,\tau+i},\qquad 0\le\tau<k.
```

Accept if the residue at every row is far, for the threshold $`\beta=\beta_0+\sigma B_K\sqrt{u}\,B_W+B_f`$.

**Theorem 1 (packed non-membership).** Let $s_f\ge r\sqrt{B_M^2+u^2B_W^2}$. The packed scheme has the opening property, and its errors are

```math
\delta_{\mathrm{wf}}\le 4e^{-x_G},\qquad\varepsilon_c\le|U|\Big(\frac{2\beta+1}{q}\Big)^k+2e^{-x_R},\qquad\varepsilon_h\le|U|\,\mathrm{Adv}+(3a+2k)\varepsilon,
```

with $N=Ln+N_P$ samples and $a=(n+N)d$. In the selective game the factor $|U|$ is absent from $\varepsilon_h$.

*Proof.* Opening and hiding both come from one identity. For $`\tau<k`$ and $`i<u`$ we have $`\tau+i<k'\le d`$, so no window wraps around, and

```math
(X^{-i}sP_p)_{\tau}=(sP_p)_{\tau+i}=K_{p,\tau+i}-\phi'_p\kappa_{\tau+i}-e_{p,\tau+i}^K.
```

Substitute this into Lemma 8 at $j=z$. With the $\alpha_i$, $V$ and $\lambda$ of row $z$,

```math
D_{\tau}=(cV)_{\tau}+\sum_{i,p}W_z^i[p]K_{p,\tau+i}-\sum_i\alpha_i\kappa_{\tau+i}+\Big[f_{\tau}-(eV+s\lambda)_{\tau}-\sum_{i,p}W_z^i[p]e_{p,\tau+i}^K\Big].
```

Rounding aside, the first two terms are what the server subtracts. The third is the mask, and the bracket is noise.

*Opening.* The identity holds equally with $\bar{c},\bar{K},\bar{e},\bar{e}^K$. For a member all the $\alpha_i$ vanish, so the residue at row $z$ is the bracket, whatever $\kappa$ is. The bracket's last sum pairs $`(W_z^i)_i`$, of norm at most $`\sqrt{u}\,B_W`$, with distinct entries of $\bar{e}^K$. Its other two terms are bounded by $B_f$ and $\beta_0$. So every entry has a lift of size at most $\beta$.

*Honest messages.* Take $\bar{e}=e+\bar{c}-c$ and $\bar{e}^K=e^K+\bar{K}-K$. Parts (a) and (b) of Lemma 3 bound $s$, $e$, $e^K$ and $f$, each except with probability $e^{-x_G}$. The rounding errors are within their bounds whenever $m\ne\bot$.

*Hiding.* Rounding and the rule for $\bot$ form a public function of $(c,K,D)$, which the simulator applies too, so we may ignore them. Let $e_p^K=e'[p]$, so that $`K_p=\psi[p]+\phi'_p\kappa`$.

The bracket is a hint $Mx+f$, where $M$ depends only on the table and $z$. The part of $M$ on $(e,s)$ is $-M_k(V,\lambda)$. Its part on $e'$ is a sum of $u$ matrices, of which matrix $i$ has orthogonal rows of length $\Vert W_z^i\Vert$. So $\Vert M\Vert^2\le B_M^2+u^2B_W^2$ by Lemma 6(c), and Lemma 9 makes $(c,\psi)$ uniform and independent of $(x,f,\kappa)$. The windows are disjoint, so $(c,K)$ is then uniform for every value of $(x,f,\kappa)$, and hence independent of it.

Suppose that $t\notin S_z$, and let $i_0$ be the least index with $`\alpha_{i_0}\ne 0`$. Consider the $k\times k'$ matrix of the map $`\kappa\mapsto(\sum_i\alpha_i\kappa_{\tau+i})_{\tau}`$. Its entry at position $(\tau,i_0+\tau')$ is 0 for $`\tau'<\tau`$ and $`\alpha_{i_0}`$ for $\tau'=\tau$. This triangular block gives it rank $k$, so $D$ is uniform given $(c,K,x,f)$. Hence $\mathrm{Sim}(\mathsf{tb},\top)$ can draw all of $(c,K,D)$ uniformly.

If $t\in S_z$, the mask term vanishes. Then $\mathrm{Sim}(\mathsf{tb},z)$ draws a uniform $(c,K)$ and its own $(x,f)$, and computes $D$ from the identity.

*False alarm.* By Lemma 3(c), $\bot$ has probability at most $2e^{-x_R}$. Given $(\bar{c},\bar{K})$, each row's residue is uniform in $`\mathbb{Z}_q^k`$, and a union bound over the rows gives the other term. ∎

**From a set to a table.** It remains to hash the members to rows and tags. The hash needs a salt that nobody can predict, or an attacker could overflow a row on purpose. At the largest parameter set a row holds 72 tags on average and at most 127, so about 56 chosen members would do it, at $2^{22}$ hashes each. We therefore derive the salt from the whole set.

Let $H(\mathsf{salt},\cdot)$ map values to $`U\times\mathbb{Z}_q^u`$, and let $H'$ output 256-bit salts, both domain-separated by parameter set. For a set $S$ of at most $N_S$ values, take $\mathsf{salt}=H'(S,i)$ for the least $i$ such that the hashes of the members form a valid table. The digest contains the salt, and it is authentic for $S$ only if its table is this one. A value $\mathsf{v}$ is encoded as $\omega=H(\mathsf{salt},\mathsf{v})$.

**Lemma 10 (hashing to a table).**

- (a) If $\mathsf{v}\in S$ then $\mathcal{R}(\omega)=0$, for any functions $H,H'$.
- (b) Let $H,H'$ be random oracles with $Q_H$ classical queries in all, including those that build the final table and encode the final value. Let $p_0=|U|\Pr[\mathrm{Bin}(N_S,1/|U|)\ge C]+N_S^2/(2|U|q)$. A set that needs more than $i$ salts is found with probability at most $Q_Hp_0^i+Q_Hi(Q_H+i)2^{-256}$. A set $S$ and a value $\mathsf{v}\notin S$ with $\mathcal{R}(\omega)=0$ are found with probability at most $Q_HN_S/(|U|q^u)+Q_H^22^{-256}$.

*Proof.* (a) The hash of $\mathsf{v}$ is in the table.

(b) Consider the first query $H'(S,\cdot)$ for a set $S$. Given the past, its first $i$ salts are uniform. They are distinct, and unused in earlier queries to $H$, except with probability $i(Q_H+i)2^{-256}$. The $i$ functions $H(\mathsf{salt},\cdot)$ are then fresh and independent. Each gives an invalid table with probability at most $p_0$, by a union bound over rows that might overflow and over pairs of members that might share a row and a first entry.

For the last claim, every new salt $H'(S,i)$ differs from all earlier salts and is unused in earlier queries to $H$, except with probability $Q_H^22^{-256}$. Draw the hashes of the members of $S$ at that moment. Each later new query $H(\mathsf{salt},\mathsf{v})$ with $\mathsf{v}\notin S$ hits one of them with probability at most $N_S/(|U|q^u)$. ∎

Soundness needs only part (a). Part (b) bounds delays and accidental false inputs, and it idealizes a hash that the wallet's argument also evaluates.

Deriving the salt this way has a price: every change to the set gives a new table with new rows, so every root needs a complete message. And the salt does not remove the factor $|U|$. By varying the set, an attacker can still steer a known value to a chosen row in about $|U|$ tries, so the selective bound does not apply to sets.

## F. One tag per row, and decision trees

The tree does not care what its leaf values mean. Trial decryption needs only a leaf value that cancels on a false input and leaves a mask on a true one. Here are two more ways to arrange that, which we call the *variants*.

Each variant has a window length $k\le d$ and $J$ trees, with roots $`\mathsf{root}_i`$, leaf values $y_i$ and columns $V_i,\lambda_i$. The trees share the matrices $B_l$, so one $c$ serves them all, but each has its own uniform mask columns. An updated table may reuse a mask column in other messages, but one message never uses it for two roots (Proposition 1 shows why).

The encoder encodes $z$ as in Section D, and draws $f_i\in\mathbb{Z}^k$ of width $s_f$ for each tree. It computes the windows $D$ given below, and sends $m=(\bar{c},\bar{D})$ with $`\bar{D}=[D]_{\Delta_D}`$. The leak of a false input is $\omega$ itself.

**Non-membership with one tag per row.** This is the toy scheme that we began with, using short polynomials as tags. A tag is a $\tau\in R$ with coefficients in $`\{0,1\}`$. Row $j$ of table $i$ either holds a tag $\tau_i(j)$ or is empty, and then we put $\tau_i(j)=2$, which equals no tag. The leaf values are $y_i(j)=\tau_i(j)p_i$, for a mask column $p_i\in R_q^n$. The input $(z,\tau)$ is true if $\tau\ne\tau_i(z)$ for all $i$. The wallet computes

```math
D_i=\mathrm{Win}_k(s(\mathsf{root}_i-\tau p_i))+f_i,
```

and the server tests the residue $`\bar{D}_i-\mathrm{Win}_k(\bar{c}V_i(j))`$ at every filled row. For this variant we assume $d\ge 2$ and $k\le d(1-\log(2\sqrt{d})/\log q)$.

**Decision trees.** Now the input is $z$ itself, read as $L$ variables, and every leaf either accepts or rejects. The input is true if it reaches an accepting leaf in every tree. In tree $i$ an accepting leaf has the mask column $p_i$ as its value, and a rejecting leaf has 0. The wallet computes $`D_i=\mathrm{Win}_k(s\,\mathsf{root}_i)+f_i`$, and the server tests $`\bar{D}_i-\mathrm{Win}_k(\bar{c}V_i(j))`$ at every rejecting leaf.

**Test and well-formedness.** In both variants, $\mathrm{Test}$ accepts if all $N_t$ tested residues are far. Beyond the conditions of Section D, $`\mathrm{WF}_{\sigma}`$ demands that $\omega$ is in its domain, and that every window of $\bar{D}$ differs from its noiseless term $`\mathrm{Win}_k(\cdot)`$ by a vector of maximum norm at most $B_f$. This bound and the threshold are

```math
B_f=s_f\sqrt{2(x_G+\ln 2Jk)}+\lfloor\Delta_D/2\rfloor,\qquad\beta=\beta_0+B_f.
```

The proof needs one new fact. In the first variant the masking sample is multiplied by the difference of two tags, which need not be invertible in $R_q$. A short enough window of the product is uniform all the same.

**Lemma 11 (windows of an ideal).** Let $0\ne\alpha\in R$ have $\Vert\alpha\Vert\le 2\sqrt{d}$, and let $k\le d(1-\log(2\sqrt{d})/\log q)$. Then $`\psi\mapsto\mathrm{Win}_k(\alpha\psi)`$ maps $R_q$ onto $`\mathbb{Z}_q^k`$.

*Proof.* Let $\chi=\gcd(\alpha,X^d+1)$ over $`\mathbb{Z}_q`$, of degree $j_0$. The integer matrix of multiplication by $\alpha$ has a nonzero determinant, since $R$ is a domain, and its size is at most $(2\sqrt{d})^d$ by Hadamard's inequality. Modulo $q$ the image of this matrix is the ideal generated by $\chi$, of dimension $d-j_0$. By the Smith normal form, $q^{j_0}$ divides the determinant, and so $k\le d-j_0$.

The ideal contains $X^i\chi$ for $`i<d-j_0`$, and these products do not wrap around. Since $\chi$ divides $X^d+1$ we have $\chi(0)\ne 0$, so the windows of $\chi,X\chi,\ldots,X^{k-1}\chi$ form a triangular basis. ∎

**Theorem 2 (the variants).** Put $B'=2\sqrt{kd}$ for non-membership and $B'=1$ for decision trees, and let $s_f\ge r\sqrt{JB_M^2+B^{\prime 2}}$. Each variant has the opening property, and its errors are

```math
\delta_{\mathrm{wf}}\le 3e^{-x_G},\qquad\varepsilon_c\le N_t\Big(\frac{2\beta+\Delta_D+1}{q}\Big)^k+e^{-x_R},\qquad\varepsilon_h\le|U|\,\mathrm{Adv}+(3a+2Jk)\varepsilon,
```

with $N=Ln+J$ samples and $a=(n+N)d$. In the selective game the factor $|U|$ is absent from $\varepsilon_h$.

*Proof.* Let $z$ reach leaf $j$ of tree $i$, and write $V,\lambda$ for that leaf's columns.

*Opening.* On a false input, the leaf value in some tree $i$ is exactly what the wallet subtracted from the root. It is $\tau p_i$ at a filled row, or 0 at a rejecting leaf. That leaf is tested, against a window of $\bar{D}$ that $`\mathrm{WF}_{\sigma}`$ constrains. By Lemma 8 the window's noiseless term is $`\mathrm{Win}_k(\bar{c}V-\bar{e}V-s\lambda)`$, so the residue has a lift of maximum norm at most $\beta_0+B_f$.

*Honest messages.* This is as in Theorem 1, without $e^K$.

*Hiding.* On a false input the simulator runs the encoder, so the two worlds agree and the reduction may stop. Take a true input, and ignore rounding as before. Let $\psi_i$ be the sample for the mask column of tree $i$, with error $`e'_i`$. For non-membership let $\alpha=\tau_i(z)-\tau$, which is nonzero and has $\Vert\alpha\Vert^2\le d+3\le 4d$, and for decision trees let $\alpha=1$. In both cases Lemma 8 gives

```math
D_i=\mathrm{Win}_k(cV)+\mathrm{Win}_k(\alpha\psi_i)+\big[f_i-\mathrm{Win}_k(eV+s\lambda+\alpha e'_i)\big].
```

The $J$ brackets together form one hint. By parts (a) and (c) of Lemma 6, its matrix has squared norm at most $JB_M^2$ on $(e,s)$, and on $e'$ it is block diagonal with norm at most $B'$. Lemma 9 makes $(c,\psi)$ uniform and independent of the hint.

Each $D_i$ then has its own uniform term, by Lemma 11 or because $\alpha=1$. So $(c,D)$ is uniform.

*False alarm.* If an entry of a residue is within $\beta$ of 0, then a uniform entry of $D$ is within $\beta+\lfloor\Delta_D/2\rfloor$ of a value fixed by $\bar{c}$. Take a union bound over the residues, and add the probability of $\bot$. ∎

Hiding needs the norm bounds even at empty rows, so the trees are dense and the digest costs time for every row. For decision trees the loss $|U|=(2d)^L$ is exponential in the number of variables, so with many variables only the selective bound is useful (Section G says when Theorem 3 can take it).

**Remark (lookups).** Trial decryption shows that two things differ, while a lookup, which proves that a hidden value is a table's entry at a hidden index, must show that two are equal. One can sketch a lookup by elimination. Cut each entry into $J$ symbols from an alphabet of size $A$, and give each position a tree whose leaf values, named by the symbols, come from a window family of its own (Section A). Windows that wrapped around the ring would pair up and expose the claimed symbol. The wallet sends $A$ windows per position, a uniform one for the symbol that it claims and a real one, with the tree's wide noise $f_i$ and an error of its own, for each other symbol, and at each row the server tests the window of that row's symbol.

This is expensive for a reason. Suppose that, over one field, $x=x'$ holds exactly when $`\langle u_i(x),v_i(x')\rangle\ne 0`$ for all $i$, where $u_i(x)$ and $v_i(x')$ have $C_i$ coordinates. The matrix of test $i$ has rank at most $C_i$, and the entrywise product of these matrices is an invertible diagonal matrix. So the number of values is at most $\prod_iC_i$, whereas inequality of field elements needs one test with two coordinates. In the sketch a test costs the server one column per row, and a coordinate costs the wallet one window. For 256-bit entries, $J$ tests need at least $J2^{256/J}$ coordinates in all, by the inequality of arithmetic and geometric means, and the sketch attains this. At $J=64$ and $A=16$ the wallet sends 1,024 windows, and the server stores 64 columns, or about 0.8 MB, for each entry of 32 bytes.

## G. From an encoding to a delegated proof

So far only the server is convinced, and only if it trusts the message to be well formed. Two arguments turn this into a proof that anyone can check. The wallet's argument $\Pi$ says that the message is well formed for its hidden input, and the server's argument $\Psi$ says that the test accepted it. By the opening property, the input must then be true. This works for any fail-open encoding.

**The relation.** The public statement is $\mathsf{x}$, and the witness $\mathsf{w}=(\omega,\omega')$ consists of the hidden input and whatever ties it to the statement. The tie is an efficient predicate $\mathrm{Link}(\mathsf{dg},\mathsf{x},\mathsf{w})$ that the wallet can evaluate, such as "$`\omega=H(\mathsf{salt},\mathsf{v})`$ and $\mathsf{x}$ commits to $\mathsf{v}$". The relation proved is $\mathrm{Link}\wedge\mathcal{R}(\omega)$.

In every game, $\mathsf{pub}$ and the parameters of $\mathrm{Link}$ are drawn honestly and handed to all simulators and extractors. None of these programs a function that $\mathrm{Link}$ uses, and no simulator observes the queries to such a function.

**The wallet's argument.** We assume a labeled non-interactive argument $\Pi$ with label $(\mathsf{dg},\mathsf{x})$, statement $m$ and witness $(\mathsf{w},\varrho)$, which is perfectly complete for $`\mathrm{WF}_1\wedge\mathrm{Link}`$. Its setup can be drawn, with the same distribution, together with trapdoors for a simulator $\mathcal{S}$ and a straight-line extractor $`\mathcal{E}_{\Pi}`$. We need two properties.

- *Zero knowledge.* Any $Q$ adaptive proofs for valid witnesses are told from those of $\mathcal{S}$ with advantage at most $`\varepsilon_{\mathrm{zk}}`$.
- *Simulation extraction.* An adversary makes $Q$ queries to $\mathcal{S}$ on any statements, true or false. It wins if it then outputs an accepted proof for a new pair of label and statement, and the extracted witness violates $`\mathrm{WF}_{\sigma}\wedge\mathrm{Link}`$. It wins with probability at most $`\kappa_{\Pi}`$.

The slack $\sigma$ loosens only the norm bounds. A proof system that extracts just a short multiple of the witness does not give $`\mathrm{WF}_{\sigma}`$.

**The server's argument.** We assume a perfectly complete argument $\Psi$ whose *verification key* fixes $\mathrm{Test}(\mathsf{tb},\cdot)$, that is, all the tested columns and linear forms. The key is part of $\mathsf{dg}$, and a digest is authentic only if its key is correctly built. We need no hiding from $\Psi$. What it proves depends on the form of the protocol.

- In the *open form* the server outputs $\pi=(m,\Pi,\Psi)$. The verifier checks $\Pi$ itself, and $\Psi$ proves only that $\mathrm{Test}$ accepts $m$. Here $`\kappa_{\Psi}`$ is its adaptive soundness error.
- In the *closed form* the server outputs $\pi=\Psi$. The statement is $(\mathsf{dg},\mathsf{x})$, and the witness is a pair $(m,\Pi)$ such that $\Pi$ verifies and $\mathrm{Test}$ accepts. For every efficient prover, some efficient extractor that reads only the prover's input, randomness and oracle transcript must fail with probability at most $`\kappa_{\Psi}`$, and $`\kappa_{\Pi}`$ is then taken for adversaries that include this extractor. For knowledge soundness the prover is given only the setup. For non-malleability it also has an oracle, which supplies the list and the simulated sessions of that game below, and $`\kappa_{\Psi}`$ is for that oracle only.

Both errors are for adaptively chosen, correctly built keys.

**The protocol.** The wallet and the verifier accept only digests on a list of authentic ones. A session has three steps.

1. The wallet evaluates $\mathrm{Link}$. If it is false, the wallet refuses and sends nothing.
2. The wallet runs $\mathrm{Enc}$ with fresh randomness. It sends $(\mathsf{dg},\mathsf{x},\bot)$ if $m=\bot$ or $`\mathrm{WF}_1`$ fails, and $(\mathsf{dg},\mathsf{x},m,\Pi)$ otherwise.
3. The server outputs $\pi$ if $\Pi$ verifies and $\mathrm{Test}$ accepts.

The wallet pads its running time to a constant, reads no message from the server and keeps no state. A retry is a new session.

**The games.** An efficient adversary $\mathcal{Z}$ sees the setup, and adds authentic pairs $(\mathsf{dg},\mathsf{tb})$ to the list at will, with one table for each digest.

- *Knowledge soundness.* $\mathcal{Z}$ plays both wallet and server, and outputs an accepted $(\mathsf{dg},\mathsf{x},\pi)$. It wins if the extracted $\mathsf{w}$ violates the relation.
- *Hiding.* $\mathcal{Z}$ starts $Q$ sessions on inputs $(\mathsf{dg},\mathsf{x},\mathsf{w})$ of its adaptive choice, and sees what the wallet sends. It must tell this from an ideal world, in which a simulator gets only "refuse" if $\mathrm{Link}$ is false, and $(\mathsf{dg},\mathsf{tb},\mathsf{x},\mathrm{lk}(\omega))$ otherwise.
- *Non-malleability.* This game asks whether a server can turn wallets' messages into a proof of something else. $\mathcal{Z}$ picks the inputs in the ideal world of hiding. A separate efficient server sees the setup, the list and the messages. It outputs an accepted $(\mathsf{dg}',\mathsf{x}',\pi')$ such that $(\mathsf{dg}',\mathsf{x}')$ is not the label of any session on a true input, and it wins if the extracted witness violates the relation. The extractors observe only the server, and if $\Pi$ has a random oracle then $\mathcal{Z}$ does not query it.

**Theorem 3 (delegated proofs).** Take a fail-open encoding and the two arguments above. In both forms of the protocol,

- knowledge soundness has error $`\kappa_{\Psi}+\kappa_{\Pi}`$;
- hiding has error $`\varepsilon_{\mathrm{zk}}+Q(\delta_{\mathrm{wf}}+\varepsilon_h)`$;
- non-malleability has error $`\kappa_{\Psi}+\kappa_{\Pi}+Q(\delta_{\mathrm{wf}}+\varepsilon_h)`$;
- if $\mathcal{Z}$ chooses a listed table and a true input for which $\mathrm{Link}$ holds, an honest session fails with probability at most $`\varepsilon_c+\varepsilon_h+\delta_{\mathrm{wf}}`$.

*Proof.* *Soundness.* Except with probability $`\kappa_{\Psi}`$, we extract or read from $\pi$ a pair $(m,\Pi)$ such that $\Pi$ verifies and $\mathrm{Test}(\mathsf{tb},m)$ accepts. Except with probability $`\kappa_{\Pi}`$, the extractor $`\mathcal{E}_{\Pi}`$ then gives $(\mathsf{w},\varrho)$ that satisfy $`\mathrm{WF}_{\sigma}\wedge\mathrm{Link}`$. The opening property gives $\mathcal{R}(\omega)=1$.

*Hiding.* Refusals are the same in both worlds. First replace every $\Pi$ by a proof from $\mathcal{S}$. The wallet proves only with valid witnesses, so this costs $`\varepsilon_{\mathrm{zk}}`$. Next drop the check of $`\mathrm{WF}_1`$, at a cost of $`Q\delta_{\mathrm{wf}}`$, after which $\varrho$ is unused. Now replace $m$ by $\mathrm{Sim}(\mathsf{tb},\mathrm{lk}(\omega))$, one session at a time. Sessions share no secret, so the reduction can run the others itself, using the tables and the trapdoor of $\mathcal{S}$. Each step costs $\varepsilon_h$, and the last game uses only the stated leak.

*Non-malleability.* Treat the simulated sessions as the server's oracle, and obtain $(m',\Pi')$ as above. This uses $\mathcal{S}$ only through its answers. If the label and $m'$ form a new pair, argue as for soundness. Otherwise $m'$ is the simulated message of a session on a false input, and $\mathrm{Test}$ accepts it. By the opening property, a real message for a false input is accepted with probability at most $`\delta_{\mathrm{wf}}`$. Since $\mathrm{Test}$ is a distinguisher, a simulated one is accepted with probability at most $`\delta_{\mathrm{wf}}+\varepsilon_h`$. Take a union bound over the sessions.

*Completeness.* The session fails only if $`\mathrm{WF}_1`$ fails with $m\ne\bot$, or if $\mathrm{Test}$ rejects $m$. These events have probability at most $`\delta_{\mathrm{wf}}`$ and $\varepsilon_c+\varepsilon_h$. ∎

So soundness rests on the two arguments alone, and Module-LWE enters the other three bounds through $\varepsilon_h$. Some public-key assumption is to be expected. Showing membership or non-membership with a short download and negligible errors, while hiding the value among candidates that the server is shown, already yields oblivious transfer, by Theorem 8 of [the barriers for private witness upkeep](../wallets/private-witness-upkeep.md).

The games are adaptive, so $\varepsilon_h$ is the adaptive error, with its factor $|U|$. The selective error serves if $\mathcal{Z}$ names the index of every session before it sees $\mathsf{pub}$ or queries the oracle that expands it: the reduction for one session passes that index on, and the proof is unchanged. For a decision tree the index is the whole input.

**The server's oracle in the closed form.** For our schemes and the example of $\mathrm{Link}$ above, a $\Psi$ much shorter than $m$ cannot have extractors for every oracle. Let $\mathsf{x}$ be a hiding and binding commitment to a random value, and let the oracle run an honest session on a true input and hand over only $\mathsf{dg}$, $\mathsf{x}$ and $\Psi$. By the hiding bound of Theorem 3, the extractor also succeeds when $m$ and $\Pi$ are simulated. The simulated $m$ is uniform before rounding, so the extractor cannot guess it from $\Psi$ and outputs a proof $\Pi$ for a new message. Then $`\mathcal{E}_{\Pi}`$ turns that proof into an opening of $\mathsf{x}$, which is infeasible.

In the non-malleability game $\mathcal{Z}$ could play this oracle, by making a proof $\Psi$ itself and passing it to the server inside a listed set or a statement. So the closed form's bound has content only where that is excluded, as it is when $\Psi$ has a random oracle of its own, whose queries its extractor reads, and $\mathcal{Z}$ queries it only to build the keys that it lists.

**Seeded randomness.** The wallet can also derive its randomness from a secret key, provided that the whole request goes into the derivation.

**Corollary 1 (seeded randomness).** Let all the randomness of a session be $F(\mathsf{ak};\mathsf{id},\mathsf{n},\mathsf{dg},\mathsf{x},\mathsf{w})$. Here $F$ is a pseudorandom function with error $\varepsilon_F$, the key $\mathsf{ak}$ is used for nothing else and is independent of the inputs, $\mathsf{id}$ is a string, and $\mathsf{n}$ is a nonce that $\mathcal{Z}$ may choose or repeat. Assume that the bytes sent are one fixed function of the input and output of $F$, the same for every implementation that holds $\mathsf{ak}$. Then hiding holds with $\varepsilon_F$ added for each key, and with a leak that also names the earlier equal requests under the same key.

*Proof.* Replace $F$ by a random function, so that new requests have fresh randomness. By the assumption a repeated request repeats its bytes, which the simulator copies. ∎

To meet the assumption, $\mathsf{id}$ must name the parameter set, the variant, $\mathsf{pub}$, the setup of $\Pi$, the parameters of $\mathrm{Link}$, and a canonical form of $\mathrm{Enc}$, the samplers and the prover of $\Pi$. (If $\mathsf{id}$ is a hash of this list, add its collision error.) Two implementations that share $\mathsf{id}$ but parse the randomness differently could repeat $s$ with another mask $\kappa$. If the errors are as small as Proposition 1(b) asks, that reveals the wallet's tag. And if $\mathsf{ak}$ comes from the same seed as secrets in $\mathsf{w}$, their independence needs domain-separated derivation and one more pseudorandomness step.

Clones, rollbacks and restores only issue further requests, so both Theorem 3 and the corollary cover them, up to the leak on false inputs. With seeded randomness, a retry after a false alarm needs a new nonce. Seeding also lets an attacker recognize equal requests, which matters if it supplies a part of $\mathsf{w}$ that has two valid forms and repeats the nonce. A wallet that draws its nonces freshly avoids this.

**Hash-based arguments.** In the open form, both arguments may be random-oracle arguments on separate oracles. The trapdoors are then the rights to program and to read the oracle of $\Pi$, and the proof is unchanged. The price is publishing $\Pi$ and $m$, and $m$ alone has 32 to 58 kB. In the closed form, the circuit of $\Psi$ contains the verifier of $\Pi$. If $\Pi$ is hash-based, that leaves the random-oracle model ([Barbara, Chiesa and Guan](https://eprint.iacr.org/2024/728)), and our hypotheses become a heuristic.

**Linkability at spend time.** The server sees $\mathsf{x}$ and makes $\pi$, so it recognizes either one if it is published, and a proof for a batch names all its statements. Theorem 3 does not help, since it leaks $\mathsf{x}$ by definition. To hide them, the wallet must verify $\Psi$, and in the open form also $\Pi$, inside a hiding spend proof.

**Quantum attackers.** The reductions of Theorems 1 and 2 run the attacker once and read only its classical messages, so the [one-run lift](../../12-quantum-proofs.md#the-one-run-lift) carries them to quantum distinguishers. If the public matrices are expanded from a seed, the reduction plants uniform values at points of the oracle that are fixed in advance, a case that the lift covers. For the protocol, suppose that the arguments have their trapdoors in a reference string, that $`\mathcal{E}_{\Pi}`$ reads only the trapdoor, label, statement and proof, and that all errors are taken against quantum attackers. Then Theorem 3 in the open form, its hiding and completeness bounds in the closed form, and Corollary 1 hold against quantum attackers, by the same lift.

If $\mathrm{Link}$ uses a random oracle, the reductions answer its $Q_H$ queries with a $2Q_H$-wise independent function and do not read them. The rest of the seed's oracle is answered in the same way. Either use adds $2Q_H^2$ field multiplications to the size at which $\mathrm{Adv}$ is taken, and Section I gives a value. Theorem 3 holds for any fixed efficient $H$ and $H'$, so these need not be oracles. For the seed's oracle the added cost is linear in $Q_H$ if $\mathrm{Adv}$ is taken over distinguishers with a random oracle of their own, as in Section A of [monomial-tree laconic encryption](../delivery/monomial-tree-laconic-encryption.md).

The other cases are classical. The closed form's extractor reads the prover's randomness, the trapdoors of hash-based arguments read and program an oracle, and the oracle bounds of Sections C and E count queries.

## H. Why the rules are needed, and where the scheme fits

Each part of the next proposition attacks our own schemes with one rule dropped. The rules are a separate mask column for each root in (a), a fresh secret $s$ for each message in (b) and (c), and a digest of the right table in (d).

**Proposition 1 (dropping a rule).**

- (a) In the variant with one tag per row, suppose that two roots share a mask column $p$ in one well-formed message, and that $y_1(z)=y_2(z)$. Then $`\bar{D}_1-\bar{D}_2-\mathrm{Win}_k(\bar{c}(V_1(z)-V_2(z)))`$ has maximum norm at most $2\beta$, even on a true input.
- (b) If $\bar{K}$ and $\bar{K}'$ share $s$, $P$ and $t$, with $\kappa\ne\kappa'$ and all errors below $g/8$, then $t$ can be computed from them.
- (c) If $\bar{c}$ and $\bar{c}'$ share $s\ne 0$, with $`4b\Vert s\Vert_{\infty}+b<q`$ and all errors below $b/4$, then they show for each $l$ whether $`z_l=z'_l`$.
- (d) If the digest is authentic for an efficiently chosen table that omits a member, then that member's honest message passes $\mathrm{Test}$, except with probability $\varepsilon_c+\varepsilon_h$.

*Proof.* (a) Subtract the two instances of Lemma 8.

(b) Take an entry at which $\kappa'-\kappa$ has a value $\delta\ne 0$. For each $\iota$, the two windows of $\bar{K}'-\bar{K}$ that belong to $`\phi_{\iota}`$ give $`a_0=\phi_{\iota}\delta+\epsilon_0`$ and $`a_1=g\phi_{\iota}\delta+\epsilon_1`$ at that entry, with $`|\epsilon_l|<g/4`$. Then $ga_0-a_1=g\epsilon_0-\epsilon_1$ has size below $q/2$, and dividing by $g$ and rounding gives $\epsilon_0$. So $`\phi_{\iota}\delta`$ is known for all $\iota$, and we divide by $\phi_0\delta=\delta$.

(c) The difference $`\bar{c}_l-\bar{c}'_l`$ is $`b(X^{z'_l}-X^{z_l})s`$ plus errors below $b/2$, and it does not wrap around modulo $q$. Since $R$ is a domain, the first term vanishes only if $`z_l=z'_l`$.

(d) This is completeness for the smaller table. ∎

In (a) it is enough that row $z$ is empty in both tables. The server can then search for the wallet's row by computing this difference at every row.

One more rule matters. The verification key must fix the true short columns, because the opening property says nothing about a long column that also solves the digest equation.

The rest of this section sketches what the scheme would mean for a wallet.

**False inputs.** A false input shows the server its row, and the wallet cannot evaluate $\mathcal{R}$ before it sends. Here are two ways in which this leak arises.

- After a restore, a clone or a reorganization of the chain, a wallet submits a value that is already spent. That ties $\mathsf{x}$ to the members of one row, at most $C-1$ of them.
- The owner of a blocklist traces any value that it knows, by listing it.

To avoid these leaks, the wallet must already know that its input is true, which takes some other way of syncing. The choice of digest and parameter set is also visible, so it must depend on the time and not on the note.

**Per-epoch and static nullifiers.** Suppose that a note has a new nullifier in each epoch, as in Tachyon. A year has 103 of our epochs of 4,096 blocks of 75 s, each with its own set and its own value to check. At the fourth parameter set these messages come to about 6 MB per note before $\Pi$, and the number of messages shows the note's age unless it is padded.

Those bytes would also hide the wrong values. An unspent note's nullifier for a closed epoch never reaches the chain, so hiding it gains little. The nullifiers by which a sync service [may recognize a spend](../../goals.md#r15) are those that it is given ahead of time. They are out of our reach, because the digest must exist before the message.

The scheme helps with values that are revealed later, such as static nullifiers. Even there the gain is narrow. A static nullifier can be checked in the clear at spend time (Section C of [the barriers for private witness upkeep](../wallets/private-witness-upkeep.md)), so only earlier checks benefit. And the server must keep the whole history. A year of two static nullifiers per transaction, at 100 transactions per second, has $2^{32.6}$ values. They fill 21 tables at the fourth parameter set, so one check takes 1.2 MB of messages and the server stores 1.4 TB.

## I. Parameters and costs

**The packed parameter sets.** All four use the prime $q=2^{51}-45055$, which is 1 modulo 2048, and the digest bounds of Lemma 7. They share $\nu=3072$, $u=3$, $s_x=5.5$, $b_0=2^{30}$, $x_G=130\ln 2$ and $x_R=24\ln 2$. They take exact norms ($\sigma=1$), and $s_f$ at its lower bound from Theorem 1. [A script](../../code/sets/hidden-non-membership-lookup/params.py) computes the tables of this section from the formulas above. The first table rounds the digest bounds and $s_f$ to the nearest digit shown, so an implementation takes them from the formulas.

| | First | Second | Third | Fourth |
| --- | --- | --- | --- | --- |
| $d,n,L,C$ | 1024, 3, 1, 128 | 256, 12, 2, 128 | 1024, 3, 2, 64 | 1024, 3, 2, 128 |
| Rows $\vert U\vert$ | $2^{11}$ | $2^{18}$ | $2^{22}$ | $2^{22}$ |
| Mean tags per row | 84 | 76 | 27 | 72 |
| Members $N_S$ | $2^{17.4}$ | $2^{24.2}$ | $2^{26.8}$ | $2^{28.2}$ |
| $k,N_P$ | 9, 3 | 10, 13 | 14, 3 | 13, 4 |
| $b/10^7$ | 5.64 | 6.71 | 6.71 | 5.64 |
| $\Delta_c,\Delta_K$ | 16, 2048 | 16, 1024 | 16, 1024 | 8, 256 |
| $`(B_v,B_{\lambda},B_M)/10^{10}`$ | 5.29, 8.10, 11.9 | 3.12, 7.11, 9.99 | 6.27, 13.2, 20.3 | 7.46, 11.2, 18.0 |
| $s_f/10^{12}$ | 1.169 | 0.984 | 2.005 | 1.774 |
| $2\beta/q$ | 0.090 | 0.069 | 0.121 | 0.105 |
| $\log_2$ of the first term of $\varepsilon_c$ | −20.29 | −20.54 | −20.68 | −20.23 |
| Message, in bytes | 32,406 | 52,150 | 47,010 | 57,910 |

A message has $L\nu(51-\log_2\Delta_c)+n_K(51-\log_2\Delta_K)+51k$ bits. At the fourth parameter set that is 37 kB to encode the row, 21 kB to encode the tag, and 83 bytes for $D$. A root has about 8.1 kB, and the public matrices of the four parameter sets have 118, 725, 176 and 196 kB.

At all four, Theorem 1 gives $`\varepsilon_c<2^{-20}`$ and $`\delta_{\mathrm{wf}}\le 2^{-128}`$, and its term $(3a+2k)\varepsilon$ is below $2^{-142}$. With Theorem 3, this proves the main theorem.

Block size 668 is 13 bits above ML-DSA-65's 624 at the classical core-SVP rate, while the factor $|U|$ costs 11, 18, 22 and 22 bits. Model $\mathrm{Adv}$ as the reduction's running time $T$ over the [core-SVP cost](../../conventions.md#block-sizes), $2^{195}$ classical or $2^{177}$ quantum. At the fourth set the Module-LWE term of the hiding bound is then $QT2^{-173}$ or $QT2^{-155}$, which for $Q=2^{40}$ sessions reaches 1 at $T=2^{133}$ or $2^{115}$. If $T$ includes the $2Q_H^2$ multiplications that answer $Q_H=2^{64}$ quantum queries (Section G), the term is at least $2^{129-155}=2^{-26}$ for a single session.

The mean number of tags per row is the largest integer that keeps Lemma 10's bound on an overflow, the first term of $p_0$, below 1%. The second term is below $2^{-17}$. Tags have 153 bits, so the same lemma's rate of accidental false inputs is $`N_S/(|U|q^u)<2^{-146}`$ per query.

The fourth parameter set covers one epoch at an assumed 100 transactions per second. We estimate that a Tachyon payment with three new notes publishes about nine 32-byte values, or 0.3 kB. These nullifiers and commitments look alike, so absence must be shown from all of them. An epoch then has about $2^{28}$ values, or 9 GB.

**Other choices.** Each line below makes one change, keeps $d,n,L,C$, and chooses $k$, $b$, $\Delta_c$ and $\Delta_K$ again. The last two are for a $\Pi$ that commits to a separate projection of each of $s$, $\bar{e}$ and $\bar{e}^K$ onto 256 random rows, whose entries are 0 with probability $1/2$ and $\pm 1$ with probability $1/4$ each, drawn after the vectors are committed, and proves each projection's norm exactly. By the bounds of [Gentry, Halevi and Lyubashevsky](https://eprint.iacr.org/2021/1397), which rest on a normal approximation, such a projection stretches a squared norm by a factor between 30 and 337, except with probability $2^{-128}$ on each side. So the slack is $\sqrt{337/30}$. The lower bound, on which soundness rests, is proved in Lean with 25 in place of 30 ([note 000001](../../../000001-threshold-ml-dsa/proofs/moulin-unaided-engine.md#3-tools), and [note 000005](../../../000005-pq-voprf/writeup/app/construction.tex) for general parameters), and the last line takes that value. The bound $B_f$ stays exact, by a range proof on $k$ entries.

| Message, in kB | First | Second | Third | Fourth |
| --- | --- | --- | --- | --- |
| As above | 32 | 52 | 47 | 58 |
| Tags of 255 bits ($u=5$) | 35 | 56 | 49 | 61 |
| False alarms at $2^{-40}$ (with $x_R=44\ln 2$) | 40 | 59 | 52 | 67 |
| Slack $\sigma=3.35$ | 40 | 61 | 56 | 73 |
| Slack $\sigma=3.67$ | 41 | 62 | 57 | 76 |

**The wallet.** From sampling to the finished message, [the encoder takes](../../code/sets/hidden-non-membership-lookup/encoder-times.out) 0.07 to 0.11 ms with cached matrices, and 0.08 to 0.18 ms if it expands them from a seed. It is a benchmark, with the shortcuts listed in Section J. Our times are for a Xeon Platinum 8375C, on one core or summed over cores.

**The server.** The upper levels of the tree are shared between rows, so the first coefficient of a residue costs $\nu+2uC$ products, which is 3,840 at $C=128$. It usually settles the row: only a fraction $2\beta/q$ of the rows needs a further coefficient. [The test](../../code/sets/hidden-non-membership-lookup/server.c) is exact modulo $q$, and can batch the first coefficients of wallets that use the same root. These are the medians of five runs, from [its times](../../code/sets/hidden-non-membership-lookup/server-times.out).

| Per member | First | Second | Third | Fourth |
| --- | --- | --- | --- | --- |
| One wallet alone, in ns | 20 | 21 | 63 | 26 |
| Per wallet in a batch of 32, in ns | 4.1 | 4.1 | 13 | 5.1 |
| Bytes stored | 185 | 194 | 529 | 215 |

For storage we count a row's last-level column, at 34 bits per entry (32 at the second parameter set), and the coefficients of its linear forms.

**The digest.** [The builder](../../code/sets/hidden-non-membership-lookup/digest.c) hashes the members to a table, interpolates each row, and builds the tree of Section C with its norm checks. The tree costs about one product by $B_l$ per row, plus the row's share of the length-$`2d`$ transforms in steps 1 and 3. It [takes](../../code/sets/hidden-non-membership-lookup/digest-times.out) 120 to 145 µs per row, or 34 core-seconds at $2^{18}$ rows and 585 at the fourth parameter set, where hashing the members into rows adds 120. These figures leave out committing to the table for the verification key. By Lemma 7, a table needs at most two runs on average under the exact test of Lemma 6(b). The lemma does not cover the stricter sufficient condition that the builder tests, and validators must share one test to be sure of reaching the same digest.

On full tables at all four parameter sets, the first run passed, with the largest norms at about 81% of $B_v$ and $`B_{\lambda}`$ and 66 to 71% of $B_M$. At each set, the message of each of four members was rejected at its own row and nowhere else, with a residue below 5% of the worst-case threshold $\beta$, and the messages of four non-members passed at every row.

Every validator repeats this work for each new table. It could instead check a proof of the digest equation, the three norms and the forms $W_j^i$. Building such a proof is an open problem, and slack in it would add several kB to each message.

**The two arguments.** $\Pi$ has to cover $s$, the monomials $X^{z_l}$, the mask $\kappa$ and the powers of $t_1$, and the norms of 9,000 to 13,000 short entries in $s$, $\bar{e}$ and $\bar{e}^K$. These are norms of integer vectors, so a sum of squares taken modulo $q$ counts only once wrap-around is excluded. $\Pi$ must bound each of the $k$ entries of $f$ by $B_f$, or a wallet could send a random $D$ for a member. It must also prove $\mathrm{Link}$ for the same $\omega$, which means hashing the value, since with an empty $\mathrm{Link}$ a cheating wallet could encode any non-member.

An argument that tests norms at random may fail on a valid witness. Suppose that it fails with probability at most $`\delta_{\Pi}`$ on every valid witness, that the wallet then sends $\bot$ in place of $m$, and that $`\varepsilon_{\mathrm{zk}}`$ compares the simulator with the prover conditioned on success. Conditioning changes a session by at most $`\delta_{\Pi}`$ in statistical distance, so Theorem 3 holds with $`Q\delta_{\Pi}`$ added for hiding and $`\delta_{\Pi}`$ for completeness.

$\Psi$ has to prove linear claims on the committed table and a range condition at every row. One proof can serve a batch of 32 statements, where Theorem 3 covers one. With $`\kappa_{\Psi}`$ defined for the list, a union bound gives knowledge error $`\kappa_{\Psi}+32\kappa_{\Pi}`$.

**Against retrieval.** A wallet that holds a Merkle path can prove non-membership itself, so what trial decryption saves it is the retrieval. A record of 32 kB holds about 1,000 members of 32 bytes, with the hash path above them. On 8 GB of such records, [Akhavan Mahdavi, Patel, Seo and Yeo](https://eprint.iacr.org/2025/1352) report 320, 488 or 712 kB of total traffic, at 5.2, 1.9 or 1.3 s on one core. Their server preprocesses for 9 to 10 minutes and stores no client key. A query costs it 5 to 19 ns per member unbatched, against about 26 at our fourth parameter set, where the message and the root have 66 kB before $\Pi$.

A server that stores 14 MB of keys for each client can cut the traffic much further: [Li et al.](https://eprint.iacr.org/2026/1814) report 2.9 kB and 4.0 s on 4 GB of 256-byte records. With retrieval the wallet checks its record against a hash root, so validators build no further digest.

Set intersection under homomorphic encryption is another point of comparison. For one item against $2^{28}$, [Cong et al.](https://eprint.iacr.org/2021/1116) report about 4 MB of traffic and tens of seconds on one core, or over 100 ns per member. The processors and the security parameters differ, and our times leave out both arguments, so the figures do not show which is faster.

## J. Lean and code

[The Lean proofs](../../lean/sets/hidden-non-membership-lookup) check the algebra, with the digest equation and the norms of the tree's vectors as hypotheses. They prove Lemma 8 and the opening property of Theorem 1 (`packed_opening`). For hiding they check that all the $\alpha_i$ vanish exactly on members, that the map on masks is otherwise onto, and that an onto map gives a uniform output. They also prove the rank bound in the remark on lookups. The other results, including the games and probability bounds, are proved only here.

[The code](../../code/sets/hidden-non-membership-lookup) has, besides the two scripts for the parameters, three programs for the four parameter sets. The builder makes real digests, and runs the encoder and a plain form of the test on them, as described in Section I. The other two are benchmarks on random data. One times the encoder, confirms the message sizes and checks sampled entries against schoolbook arithmetic. The other times the test, checks sampled residues in the same way, and finds one row at which a small residue was planted.

The encoder uses 63-bit tables to sample width $s_x$, and samples $f$ as a rounded normal, where the theorems take sampling as exact (Section A). If a session's randomness is within statistical distance $`\delta_{\mathrm{smp}}`$ of exact, Theorem 3 holds with $`Q\delta_{\mathrm{smp}}`$ added for hiding and $`\delta_{\mathrm{smp}}`$ for completeness. A message draws 9,000 to 13,000 values of width $s_x$, and such a table is $2^{-60}$ [from exact](../../code/sets/hidden-non-membership-lookup/params.out), so these values alone put $2^{-47}$ to $2^{-46}$ per message into the bound, before $f$ is counted. A distance of $2^{-142}$ for each value, those of $f$ included, keeps the $2^{-127}$ of the main theorem. The encoder's times do not include that precision.

The encoder hashes no value: the row and the tag are supplied to it directly. Its only checks are on the rounding norms, and it does not run in constant time. The builder's norm checks use double precision and test the sufficient condition of Lemma 6(b). For the timed test, the table is kept in memory. It contains every row at the first parameter set and $2^{17}$ rows at the others. The test does not include the upper level, which $2d$ rows share.
