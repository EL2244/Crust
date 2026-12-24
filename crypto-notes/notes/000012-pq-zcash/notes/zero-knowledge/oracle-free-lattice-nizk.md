# A concrete lattice NIZK with no random oracle

When a recursive system verifies wallets' Fiat–Shamir proofs inside a circuit, one hash plays two parts. The security proof treats it as a random oracle, while the circuit needs its code, and only the *random-oracle heuristic* reconciles the two ([Chapter 7](../../07-recursion.md)). What would it cost for a wallet's proof to use no oracle at all?

[Peikert and Shiehian](https://eprint.iacr.org/2019/158) showed that LWE gives non-interactive zero knowledge (NIZK) for NP, with a hash built for the purpose. Here we design the protocol and the hash together, so that the result is small enough to run. Its only setup is a long uniform reference string. We prove knowledge soundness from Ring-LWE, Module-LWE and SIS, and, separately, zero knowledge from the first two. Both proofs cover quantum attackers whose queries are classical. At parameters that meet the theorems' conditions, the string takes 0.55–1.2 GB. Our prototype makes proofs of 19 MB in 8 s for a small relation, and of 86 MB in 84 s for one as large as a payment's hash calls, apart from its signature checks. It runs a close variant of the scheme, with floating-point samplers among other shortcuts, and neither theorem covers that variant (Section I). So for the wallet's proof we can replace the heuristic with a theorem, at about a thousand times the size of a hash-based proof, and with bounds that are still weak at that size.

## The idea

**A statement becomes a claim about distance.** The prover encrypts its witness under a fresh Ring-LWE secret $S$, which an extractor can recover with a trapdoor for the string. From the ciphertexts and the statement, anyone can compute a vector $u$ and a matrix $P$. For an honest prover,

```math
u=PS+\eta\pmod q,
```

with $S$ and the noise $\eta$ both short. So $u$ is close to the lattice that $P$ generates modulo $q$. We arrange the converse too: any short enough solution yields a witness.

The prover shows that it has a short solution much as a Dilithium signer does. It sends a first message $H\approx Py$ for a short mask $y$, receives an integer challenge $c$, and responds with $z=y+cS$. The verifier checks that $z$ is short and that $Pz-cu\approx H$. The prototype runs 256 copies in parallel, with challenges modulo a prime $C\approx2^{18}$. Our task is to find a hash that can safely choose these challenges.

**A probe reads the challenge off the first message.** Take a short random vector $\psi$ for which $\psi^{\top}P$ is also short modulo $q$. We call it the *probe*. Apply it to the verifier's equation, and the response drops out:

```math
\frac{\langle\psi,H\rangle}{q}\approx-cx\pmod 1,\qquad\text{where }x=\frac{\langle\psi,u\rangle}{q}.
```

We call $x$ the *phase*. For an honest prover the phase is near 0, and the equation says nothing. But suppose that the phase is $1/3$. Then $H$ already determines, modulo 3, every challenge that can be answered. We want this effect modulo $C$. If the phase is very near $-\upsilon/C$ for some $\upsilon\ne0$ in $`\mathbb{Z}_C`$, then a linear function of $H$ predicts $\upsilon c$ modulo $C$, up to a small error.

**Only a small denominator escapes the probe.** Being far from the lattice is not quite enough to give such a phase. If $u=(PS+\eta)/2$, with the division taken modulo $q$, then the phase stays near 0 or $1/2$, and the prover can answer every even challenge. So we tolerate such provers, as [Couteau, Goudarzi, Klooß and Reichle](https://eprint.iacr.org/2022/1153) do in their range proofs. The ciphertexts then hold fractions with one small denominator. The witness lives in a prime field whose order exceeds that denominator, and there a fraction is as good as an integer.

Lemma 6 shows that there is no other exception. Either some small multiple $\delta u$ is close to the lattice, and we can extract a witness, or the phase lands where we want it with noticeable probability.

**The hash can be made to predict itself.** Our hash is a few layers, each of which cuts its input into digits and multiplies them by a uniform key. LWE ciphertexts look uniform, so a reduction can *plant* an encryption of $\psi$ in a key without the prover noticing. That layer then outputs an encryption of $\langle\psi,H\rangle$, as with the trapdoor hashes that [Brakerski, Koppula and Mour](https://eprint.iacr.org/2020/258) use. Two more layers shrink the ciphertexts of all the copies, by the key and modulus switching of [Brakerski and Vaikuntanathan](https://eprint.iacr.org/2011/344). What remains is a vector of bits, which a secret matrix $\mathsf{F}$ decrypts. When the phase has landed well, and with $c$ now the vector of all the challenges,

```math
\mathsf{F}\,\mathrm{bits}\approx\upsilon c\pmod C.
```

The last layer outputs $`c=K_4\,\mathrm{bits}+k_0`$, and here we follow Peikert and Shiehian. Given an SIS instance $[A'\mid a_0]$, the reduction guesses $\upsilon$ and chooses the key so that $\upsilon K_4=A'+\mathsf{F}$ and $\upsilon k_0=a_0$. Then $`\upsilon c=A'\,\mathrm{bits}+\mathsf{F}\,\mathrm{bits}+a_0`$. The prediction cancels the left side and leaves $`A'\,\mathrm{bits}+a_0\approx0`$, which is an SIS solution.

**A salt lets a simulator in.** The prover also feeds the hash a random salt. A simulator with a trapdoor for the salt's key can pick the challenge first, and then find a salt that produces it. This is in the spirit of [Libert, Nguyen, Passelègue and Titiu](https://eprint.iacr.org/2019/908), whose simulator hashes a lossy ciphertext and only then opens it to a simulated first message.

## What we prove

Both theorems fix the relation before the string is drawn, and let the attacker choose statements afterward. Their conditions on the parameters are in Sections D and F.

Theorem 1, in Section E, is knowledge soundness. It uses a string with a trapdoor, which can be told from the uniform one with advantage at most $\varepsilon_T$. The extractor decrypts each accepted proof, without rewinding, and the probability that it misses a witness for any of them is at most

```math
\frac{16C^2}{B}\,\mathrm{SIS}+\frac{16C}{B}\,(\varepsilon+\xi_S).
```

Here $\mathrm{SIS}$ is the probability of solving SIS, $\varepsilon$ is the sum of five LWE advantages, and $\xi_S$ is a tail probability. The factor $16C/B$ pays for the phase landing well, and the further $C$ for guessing $\upsilon$. The parameter $`B<C/2`$ sets how near the phase must land: raising it lowers the loss, but lengthens the SIS solution. At the prototype's parameters the two factors are $2^{36}$ and $2^{18}$, $\xi_S\le2^{-124}$, and $\varepsilon_T$ is four Ring-LWE advantages plus $2^{-128}$. The guarantee carries over to the uniform string only for wins that can be recognized efficiently without the trapdoor, such as proving a false statement that was fixed in advance.

Theorem 2, in Section F, is zero knowledge. The prover sometimes restarts, so we count its attempts. At the prototype's parameters, the advantage over $N_a$ attempts is at most

```math
N_a\big((1+1/p_g)\,\varepsilon_R+2^{-125}\big)
```

plus 120 Module-LWE advantages and two tail terms. Here $\varepsilon_R$ is a Ring-LWE advantage, and $p_g$ is the probability that a string passes a setup check, as over 99% of sampled strings do. The hiding is computational, so the privacy of a stored proof goes on resting on these assumptions.

The two theorems use different trapdoors, and they do not combine into simulation-extractability, that is, extraction from an attacker who has also seen simulated proofs. So if a spending key is part of the witness, they do not rule out theft. The authority to spend can come instead from a signature, checked outside the proof or inside it, or from the usual transformation that adds an encrypted witness and an OR branch to the relation. Theorem 1 covers a signature checked inside the proof (Section F). The measured sizes include none of these routes.

## What it costs, and where it stops

We measured [the prototype](../../code/zero-knowledge/oracle-free-lattice-nizk/) on a synthetic relation at four sizes, on one core. A *cell* is one entry of the witness, here an element of $`\mathbb{F}_{65537}`$. The proving time is that of one attempt, multiplied by the estimated number of attempts.

| Cells | Proof | Proving | Verifying |
| --- | --- | --- | --- |
| 156,000 | 18.6 MB | 8 s | 5.7 s |
| 352,000 | 23.0 MB | 14 s | 9.8 s |
| 516,000 | 26.7 MB | 18 s | 13 s |
| 3,162,000 | 85.6 MB | 84 s | 58 s |

The last size holds a payment's hash calls. In [the cell design](../systems/cell-design.md), a payment with two inputs and two outputs makes 166 BLAKE3 calls apart from its signature checks, and in our relation these take 3.2 million cells. With the signature checks the calls take 13.8 million, for which we estimate a proof of 320 MB (Section G). [Our hash-based wallet proof](hiding-binary-iop.md) has room for 1,983 calls in 89 kB, and takes 0.18 s. It is about a thousand times smaller than the last size, and 3,600 times smaller than that estimate. But verifying it in a circuit takes the random-oracle heuristic that we set out to avoid.

The bounds are weak at these sizes. The prototype's SIS instance has block size 483 by [the core-SVP estimate](../../code/zero-knowledge/oracle-free-lattice-nizk/block_sizes.py), against 638 for ML-DSA-65, and its weakest LWE instance has 494, against 624. The reductions' losses and running times then take a large share of what the instances offer, as Section G works out.

Each relation needs its own string, and whoever writes the string can hide a trapdoor that reads witnesses or forges proofs. So it must come from trusted public randomness. Expanding it from a seed, as the prototype does, brings back an oracle, though one that is programmed only at fixed inputs (Section G).

Finally, the theorems are about the wallet's proof alone. Its verifier calls no oracle, so an *outer argument* can prove that it accepts, as for any other computation, and nothing of the wallet's proof need stay public. Section H sketches a single level of such aggregation, whose outer argument does use a random oracle.

## A. Notation, assumptions and games

### Rings and norms

We write $\mathbb{T}=\mathbb{R}/\mathbb{Z}$, and $|\cdot|$ for the Euclidean norm, or on $\mathbb{T}$ for the distance to 0. For a power of two $n$, the ring $R_n=\mathbb{Z}[X]/(X^n+1)$ is identified with $\mathbb{Z}^n$ by its coefficients. Our main ring is $R=R_d$.

The adjoint of a ring element is $`x^{*}(X)=x(X^{-1})`$. The inner product $\langle x,y\rangle$ is the constant coefficient of $`x^{*}y`$, so $`\langle ax,y\rangle=\langle x,a^{*}y\rangle`$, and every coefficient of $xy$ is at most $|x||y|$. A vector $x=(x_i)$ of ring elements has the operator norm given by $`|x|_{\mathrm{op}}^2=\max_{\zeta}\sum_i|x_i(\zeta)|^2`$, where $\zeta$ runs over the roots of $X^n+1$. By Parseval's identity and Cauchy–Schwarz at each root, $`|\sum_ix_iy_i|\le|x|_{\mathrm{op}}|y|`$.

For $`x\in\mathbb{Z}_q`$, $\bar{x}$ is its representative in $(-q/2,q/2)$. Its high part $`\mathrm{Hi}_{\Delta}(x)`$ is the integer nearest to $\bar{x}/\Delta$, and $`\lfloor x\rceil_{q\to Q}`$ is the integer nearest to $Q\bar{x}/q$. Ties round up, and all three maps act coefficient by coefficient. A bar also marks some norm bounds, which are defined where they appear.

### Gaussians

For positive definite $\Sigma$, put $`\rho_{\Sigma}(x)=\exp(-\pi x^{\top}\Sigma^{-1}x)`$. The discrete Gaussian $`\mathcal{D}_{Y,\Sigma}`$ is the distribution on the lattice coset $Y$ that is proportional to $`\rho_{\Sigma}`$. It has *width* $s$ if $\Sigma=s^2I$, and then its standard deviation is about $s/\sqrt{2\pi}$. We take one-dimensional samplers and real-valued tests to be exact.

Two functions will carry the error terms: $`\vartheta(x)=\sum_{n\in\mathbb{Z}}\exp(-\pi n^2x^2)`$ and $\varpi(\epsilon)=(1-\epsilon)/(1+\epsilon)$. If two distributions satisfy $P\ge\varpi Q$ pointwise, their statistical distance is at most $1-\varpi$. We write $\mathrm{GS}(T)$ for the largest Gram–Schmidt norm of the ordered basis $T$, and $`\mathcal{L}^{*}`$ for the dual of a lattice $\mathcal{L}$.

### Assumptions

$\mathrm{LWE}(n,r,m,Q;\chi,\chi')$ is the best advantage in telling $(A,As+e)$ from uniform, where $A$ is uniform in $(R_n/Q)^{m\times r}$, the coefficients of $s$ come from $\chi$, and those of $e$ come from $\chi'$. Rank $r=1$ is Ring-LWE, which [Peikert, Regev and Stephens-Davidowitz](https://eprint.iacr.org/2017/258) treat for any modulus. Two distributions recur. One is $`\chi_8=\mathcal{D}_{\mathbb{Z},8.02}`$, of standard deviation 3.2. The other is $\chi_3$, uniform on $`\{0,\pm1\}`$, a choice of secret familiar from homomorphic encryption ([Albrecht et al.](https://eprint.iacr.org/2019/939); [Bossuat et al.](https://eprint.iacr.org/2024/463)).

$\mathrm{SIS}(G,n,C,\beta)$ is the best probability of finding $v\ne0$ with $[I_G\mid A]v=0$ modulo $C$ and $|v|\le\beta$, for $A$ uniform in $`\mathbb{Z}_C^{G\times n}`$.

In both, the time allowed is the attacker's plus one run of the game. That run writes the string, makes all proofs, verifications and extractions, and samples the probe once. Sampling the probe is cubic in $(l+1)d$, with $l$ as in Section D, which is about $2^{47}$ real operations at the prototype's $l=5$ and $d=8192$. Loops that redraw a value are counted in expected time.

### The relation

Let $p\equiv1$ modulo $2d$ be prime. Then evaluation at the roots of $X^d+1$ is a ring isomorphism $`\mathrm{sl}:R/p\to\mathbb{F}_p^d`$. So one ring element holds $d$ field elements, in its *slots*, and one ring product multiplies $d$ pairs at once.

A relation has $k$ *wires* $`\mu_{\alpha}\in R/p`$, a list $\mathcal{P}$ of $`n_{*}`$ triples $\varrho=(\alpha,\alpha',\alpha'')$ of wire indices, and a matrix $`L\in\mathbb{F}_p^{n_Ld\times kd}`$. A statement is a vector $`\tau\in\mathbb{F}_p^{n_Ld}`$. A witness is a vector $`w=(\mathrm{sl}(\mu_{\alpha}))_{\alpha\le k}`$ of $kd$ cells, with $`\mu_{\alpha}\mu_{\alpha'}=\mu_{\alpha''}`$ for each triple and $Lw=\tau$.

This covers NP. The triple $(\alpha,\alpha,\alpha)$ forces a wire to hold bits. Put the inputs of a NAND circuit in such wires, and each gate in one slot of a triple. Then let $L$ state the copies, the public values, and the rule that a gate's output is one minus its product.

### The games

In both games the relation is fixed first. The algorithms are defined in Sections D to F.

In the *knowledge game*, ExtSetup makes a string and a trapdoor $T$. The attacker gets the string and outputs a list of pairs $(\tau,\Pi)$ of a statement and a proof. It wins if, for some pair, Verify accepts and the extractor $`\mathrm{Ext}_T`$ does not return a witness for $\tau$. It sees no simulated proofs.

In the *zero-knowledge game*, the attacker gets a string and makes adaptive queries $(\tau,w)$, where $w$ is a witness for $\tau$. In the real world the string comes from Setup, and Prove answers. In the ideal world the string comes from SimSetup, and Sim answers without $w$. Each answer includes the number of attempts used.

Every reduction below runs the attacker once, on classical inputs, and reads its classical output. That is why the bounds hold for quantum attackers with classical queries, when the LWE and SIS terms are taken against quantum algorithms too.

## B. Gaussian tools

The five lemmas of this section restate known facts, from [Gentry, Peikert and Vaikuntanathan](https://eprint.iacr.org/2007/432), [Peikert](https://eprint.iacr.org/2010/088), [Micciancio and Peikert](https://eprint.iacr.org/2011/501), [Lyubashevsky](https://eprint.iacr.org/2011/537), and [Genise, Micciancio, Peikert and Walter](https://eprint.iacr.org/2020/337). We prove them because we need explicit constants. A reader can skip to Section C and return as they are used.

The first says that a Gaussian a few times wider than a lattice's basis gives every coset nearly the same mass.

**Lemma 1 (smoothing and sampling).** Let the lattice $\mathcal{L}\subset\mathbb{R}^m$ have a basis $T$. Let $\Sigma\ge s^2I$, $x=s/\mathrm{GS}(T)$ and $`\epsilon=\vartheta(x)^m-1<1`$.

- (i) Every nonzero $`v\in\mathcal{L}^{*}`$ has $v^{\top}\Sigma v\ge x^2$, and $`\sum_{v\in\mathcal{L}^{*}}\exp(-\pi v^{\top}\Sigma v)\le1+\epsilon`$.
- (ii) For every $c$, $`\rho_{\Sigma}(\mathcal{L}+c)\in[1-\epsilon,1+\epsilon]\sqrt{\det\Sigma}/\det\mathcal{L}`$. Whatever the value of $\epsilon$, $`\rho_{\Sigma}(\mathcal{L}+c)\le\rho_{\Sigma}(\mathcal{L})`$.
- (iii) If $`\epsilon<1/2`$, then $`\mathcal{D}_{\mathcal{L}+c,\Sigma}`$ can be sampled exactly from $T$, in at most $1/(1-2\epsilon)$ expected passes.

*Proof.* A Gram–Schmidt norm is the distance from a basis vector to the span of the earlier ones, so a linear map of norm $1/s$ scales it by at most $1/s$. After applying $\Sigma^{-1/2}$, we may therefore take $\Sigma=I$ and a basis $b_i$ whose Gram–Schmidt vectors $`\tilde{b}_i`$ have norm at most $1/x$.

(i) A dual vector $v$ is determined by the integers $n_i=\langle v,b_i\rangle$, and $`|v|^2=\sum_i\langle v,\tilde{b}_i\rangle^2/|\tilde{b}_i|^2`$. Here $`\langle v,\tilde{b}_i\rangle`$ is $n_i$ plus a linear function of $`n_1,\ldots,n_{i-1}`$. So the first nonzero $n_i$ gives $|v|\ge x$. Summing over $n_m$, then $`n_{m-1}`$, and so on, each shifted sum is at most $\vartheta(x)$.

(ii) Poisson summation gives $`\rho(\mathcal{L}+c)=(\det\mathcal{L})^{-1}\sum_{v\in\mathcal{L}^{*}}\exp(-\pi|v|^2)\cos(2\pi\langle v,c\rangle)`$. This is largest at $c=0$, and (i) bounds the terms with $v\ne0$.

(iii) Draw the coefficients of $b_m,\ldots,b_1$ in turn. The $`i`$th comes from the integer Gaussian of width $`s_i=1/|\tilde{b}_i|`$, centered at the point $c_i$ that cancels the current component along $`\tilde{b}_i`$. The output $y$ has probability $`\rho(y)/\prod_i\rho_{s_i}(\mathbb{Z}-c_i)`$. To cancel the denominator, accept it with probability $`\prod_i\rho_{s_i}(\mathbb{Z}-c_i)/\rho_{s_i}(\mathbb{Z})\ge\varpi(\vartheta(x)-1)^m\ge1-2\epsilon`$. ∎

For tail bounds, call a random vector $x$ $(\kappa,V)$-*subgaussian* if $\mathbb{E}\exp\langle\lambda,x\rangle\le\kappa\exp(\lambda^{\top}V\lambda/2)$ for all $\lambda$.

**Lemma 2 (tails).**

- (i) $`\mathcal{D}_{\mathcal{L},\Sigma}`$ is $(1,\Sigma/2\pi)$-subgaussian, and $`\mathcal{D}_{\mathcal{L}+c,\Sigma}`$ is $(1/\varpi(\epsilon),\Sigma/2\pi)$-subgaussian, with $\epsilon$ as in Lemma 1. The distribution $\chi_3$ is $(1,2/3)$-subgaussian.
- (ii) If $x$ is $(\kappa,V)$-subgaussian and $\gamma\ge0$, then $\Pr[\langle\lambda,x\rangle>\gamma\sqrt{\lambda^{\top}V\lambda}]\le\kappa\exp(-\gamma^2/2)$.
- (iii) If also $AVA^{\top}$ has trace at most $\mathrm{Tr}$ and eigenvalues at most $\Lambda$, and $\gamma\ge1$, then $\Pr[|Ax|^2>\gamma^2\mathrm{Tr}]\le\kappa(\gamma\exp((1-\gamma^2)/2))^{\mathrm{Tr}/\Lambda}$.
- (iv) With $\Lambda=\mathrm{Tr}$ and $\gamma^2=1+2\sqrt{t}+2t$, that bound is at most $\kappa\exp(-t)$.
- (v) If $x\in R_n^m$ is $(1,vI)$-subgaussian, with $n\ge2$, and $\gamma\ge1$, then $`\Pr[|x|_{\mathrm{op}}^2>\gamma^2vmn]\le(n/2)(\gamma\exp((1-\gamma^2)/2))^{2m}`$.

*Proof.* (i) Completing the square gives $`\mathbb{E}\exp(2\pi\langle\lambda,x\rangle)=\exp(\pi\lambda^{\top}\Sigma\lambda)\rho_{\Sigma}(\mathcal{L}+c-\Sigma\lambda)/\rho_{\Sigma}(\mathcal{L}+c)`$, and Lemma 1(ii) bounds the ratio. For $\chi_3$, the inequality $(1+2\cosh\lambda)/3\le\exp(\lambda^2/3)$ holds term by term, as $(2j)!/j!\ge2\cdot3^{j-1}$. Part (ii) is Markov's inequality.

(iii) For a standard normal vector $g$, $`\exp(\varsigma|y|^2)=\mathbb{E}_g\exp(\sqrt{2\varsigma}\langle g,y\rangle)`$. Hence $\mathbb{E}\exp(\varsigma|Ax|^2)\le\kappa\prod_i(1-2\varsigma\lambda_i)^{-1/2}$, over the eigenvalues $\lambda_i$ of $AVA^{\top}$. The map $\lambda\mapsto-\ln(1-2\varsigma\lambda)$ is convex and vanishes at 0, so the product is at most $(1-2\varsigma\Lambda)^{-\mathrm{Tr}/2\Lambda}$. Take $1-2\varsigma\Lambda=\gamma^{-2}$ in Markov's inequality. Part (iv) follows because there $\gamma^2\le\exp(2\sqrt{t})$.

(v) At a root $\zeta$, the real and imaginary parts of the $x_i(\zeta)$ are $2m$ orthogonal functionals of squared norm $n/2$. Use (iii) and a union bound over the $n/2$ conjugate pairs of roots. ∎

The reduction will draw the probe in pieces, before it has seen the proof, and put them together afterward. The next two lemmas compare the result with a true Gaussian. Combining wide enough Gaussians costs almost nothing, and a small shift costs about a factor of two.

**Lemma 3 (convolution).** Let $\mathcal{L}\subset\mathbb{R}^m$ have a basis $T$, let the linear maps $`\mathsf{B}_1,\ldots,\mathsf{B}_r`$ send $\mathcal{L}$ into itself, and put $`\mathsf{B}=[\mathsf{B}_1\mid\ldots\mid\mathsf{B}_r]`$. Draw $`x_0\gets\mathcal{D}_{\mathcal{L}+c_0,\Sigma_0}`$ and $`w_n\gets\mathcal{D}_{\mathcal{L}+c_n,s}`$ for $1\le n\le r$, independently. Suppose that $s^{-2}I+\mathsf{B}^{\top}\Sigma_0^{-1}\mathsf{B}\le s_3^{-2}I$, and put $\epsilon=\vartheta(s_3/\mathrm{GS}(T))^{rm}-1$. Then the distribution of $x_0-\mathsf{B}w$ is at least $\varpi(\epsilon)$ times $`\mathcal{D}_{Y,\Sigma}`$ pointwise, where $`Y=\mathcal{L}+c_0-\sum_n\mathsf{B}_nc_n`$ and $\Sigma=\Sigma_0+s^2\mathsf{B}\mathsf{B}^{\top}$.

*Proof.* For $x\in Y$ and every $w$ in the product coset, $x+\mathsf{B}w\in\mathcal{L}+c_0$. So $\Pr[x]$ is proportional to $`\sum_w\rho_{\Sigma_0}(x+\mathsf{B}w)\rho_s(w)`$. The exponent is quadratic in $w$, with matrix $\Sigma_3^{-1}=s^{-2}I+\mathsf{B}^{\top}\Sigma_0^{-1}\mathsf{B}$, and by the Woodbury identity its minimum is $x^{\top}\Sigma^{-1}x$. So the sum is $`\rho_{\Sigma}(x)\rho_{\Sigma_3}(\mathcal{L}^r+c(x))`$ for some shift $c(x)$, and Lemma 1(ii) makes the second factor constant up to $1\pm\epsilon$. ∎

**Lemma 4 (recentering).** Let $Y$ be a coset of $\mathcal{L}$, let $\epsilon$ be as in Lemma 1, and let $o^{\top}\Sigma^{-1}o\le23^{-2}$. Let $`P=\mathcal{D}_{Y,\Sigma}`$, and let $P'$ be the distribution of $x-o$ for $`x\gets\mathcal{D}_{Y+o,\Sigma}`$. Then $P'\ge\varpi(\epsilon)P/2$ outside a set of $P$-mass at most $2^{-28.68}/\varpi(\epsilon)$.

*Proof.* We have $`P'(y)/P(y)=\exp(-\pi(2y^{\top}\Sigma^{-1}o+o^{\top}\Sigma^{-1}o))\,\rho_{\Sigma}(Y)/\rho_{\Sigma}(Y+o)`$. The last ratio is at least $\varpi(\epsilon)$, by Lemma 1(ii). The exponential is at least $1/2$ when $y^{\top}\Sigma^{-1}o\le(\ln2/\pi-23^{-2})/2=0.10937\ldots$ By Lemma 2(i) and (ii), this fails on a mass of at most $\exp(-\pi(23\cdot0.10937)^2)/\varpi(\epsilon)$. ∎

The extractor's trapdoor and the simulator's are both gadget trapdoors, after Micciancio and Peikert.

**Lemma 5 (trapdoor basis).** Let $\mathsf{g}=(1,B_t,\ldots,B_t^{\kappa-1})$ and $\mathsf{G}=I_r\otimes\mathsf{g}$. Let $\bar{A}\in(R_n/Q)^{r\times m}$, $E\in R_n^{m\times r\kappa}$ and $A=[\bar{A}\mid\bar{A}E+\mathsf{G}]$. Split $[-E;I]$ into $r$ blocks of $\kappa$ consecutive columns $T_i$, and let $\gamma_E$ be the largest norm of $\sum_ix_iT_i$, over the blocks and over real unit vectors $x\in\mathbb{R}^{\kappa}$. Then $A$ is onto, and $`\{y:Ay=0\bmod Q\}`$ has an explicit basis with $\mathrm{GS}\le B'\gamma_E$, where $B'=\max(\sqrt{B_t^2+1},Q/B_t^{\kappa-1})$.

Suppose also that the coefficients of $E$ are independent, and $(1,v_i)$-subgaussian in row $i$. Then for $\gamma\ge1$ and $`0<\epsilon_0<1`$, we have $\gamma_E^2\le(\gamma^2n\sum_iv_i+1)/(1-\epsilon_0)^2$ except with probability

```math
r(1+2/\epsilon_0)^{\kappa}\big(\gamma\exp((1-\gamma^2)/2)\big)^{n\sum_iv_i/\max_iv_i}.
```

*Proof.* We have $A[-E;I]=\mathsf{G}$, which is onto. Write $`\mathbf{1}_i`$ for the unit vectors. In the lattice $`\{y\in\mathbb{Z}^{\kappa}:\langle\mathsf{g},y\rangle=0\bmod Q\}`$, take $`\sigma_i=B_t\mathbf{1}_i-\mathbf{1}_{i+1}`$ for $`i<\kappa`$, and let $`\sigma_{\kappa}`$ be the digits of $Q$. These have determinant $Q$, so they are a basis. Its last Gram–Schmidt vector is parallel to $\mathsf{g}$, with norm $Q/|\mathsf{g}|$, so all $`|\tilde{\sigma}_i|\le B'`$.

For the kernel of $A$, take first the vectors $X^jT\sigma_i$ for each block $T$, ordered by $i$. Then take the vectors $`X^j(\mathbf{1}_i-[-E;I]W_i)`$ for $i\le m$, where $`\mathsf{G}W_i=\bar{A}\mathbf{1}_i`$. Now $`\mathbf{1}_1,\ldots,\mathbf{1}_m`$ and the columns of $[-E;I]$ form an $R_n$-basis of $R_n^{m+r\kappa}$. So subtracting vectors of the second kind from a kernel vector leaves $[-E;I]y$ with $\mathsf{G}y=0$, and we have a basis. The distance from $X^jT\sigma_i$ to the earlier span is at most $`|X^jT\tilde{\sigma}_i|\le B'\gamma_E`$. The vectors of the second kind are unit vectors modulo the real span of the first.

For the tail, apply Lemma 2(iii) to $Ex$ at each point of an $\epsilon_0$-net of the sphere, which has at most $(1+2/\epsilon_0)^{\kappa}$ points. ∎

## C. The probe lemma

We now make the probe precise. Let $\Lambda$ be a lattice with $q\mathbb{Z}^M\subseteq\Lambda\subseteq\mathbb{Z}^M$. Then $`\Lambda^{\perp}=q\Lambda^{*}`$ consists of the integer vectors orthogonal to $\Lambda$ modulo $q$, and the probe is $`\psi\gets\mathcal{D}_{\Lambda^{\perp},\Sigma}`$. We measure a vector by how far it tends to move the phase, with the norm $\Vert v\Vert=\sqrt{v^{\top}\Sigma v}/q$. In this norm, put

```math
\mathrm{dist}(y)=\min_{v\in\Lambda}\Vert y-v\Vert,\qquad\lambda_1=\min_{0\ne v\in\Lambda}\Vert v\Vert,\qquad\epsilon_{\Lambda}=\sum_{0\ne v\in\Lambda}\exp(-\pi\Vert v\Vert^2/4).
```

Picture a window of radius $a/C$ around each multiple of $1/C$ on the circle. A uniform phase would land in some window with probability $2a$. For a vector with no small denominator, the lemma promises about a fifth of that, without counting the useless window at 0.

**Lemma 6 (one common denominator).** Let $C$ and $K$ be positive integers, $`0<a<1/2`$ and $r_0>0$. Put $D=2.6/a$ and $\theta=1/(0.39aK-1)$, and suppose that

```math
4D\le K\le\frac{C}{4a},\qquad\exp(-\pi r_0^2)+\epsilon_{\Lambda}\le\frac{a}{100},\qquad2Kr_0<\lambda_1.
```

Let $y\in\mathbb{Z}^M$ and $x=\langle\psi,y\rangle/q\in\mathbb{T}$. If $\mathrm{dist}(\delta y)\ge\theta$ for all integers $1\le\delta\le D$, then with probability at least $0.39a$ there is $\upsilon\ne0$ in $`\mathbb{Z}_C`$ with $|x+\upsilon/C|\le a/C$. This $\upsilon$ is unique.

The proof looks at the Fourier coefficients of the phase. They are all positive, which forces the phase into some window with probability at least $a$. The $`j`$th is large only when $jy$ is close to the lattice, and such $j$ are too sparse for the window at 0 to take all of that.

*Proof.* The dual of $\Lambda^{\perp}$ is $\Lambda/q$, so Poisson summation gives

```math
f(j):=\mathbb{E}\exp(2\pi\mathrm{i}jx)=\sum_{v\in\Lambda}\exp(-\pi\Vert v+jy\Vert^2)\Big/\sum_{v\in\Lambda}\exp(-\pi\Vert v\Vert^2)>0.
```

Let $y'$ be a shortest vector of $jy+\Lambda$. Every $v\in\Lambda$ has $\Vert v+y'\Vert\ge\max(\Vert y'\Vert,\Vert v\Vert-\Vert y'\Vert)\ge\Vert v\Vert/2$, so $`f(j)\le\exp(-\pi\,\mathrm{dist}(jy)^2)+\epsilon_{\Lambda}`$.

*Some window is hit.* The tent function $\max(0,1-|t|/a)$ on $\mathbb{T}$ has mean $a$ and nonnegative, summable Fourier coefficients. Since $f>0$, its expectation at $t=Cx$ is at least $a$, and so $\Pr[|Cx|\le a]\ge a$. This is the event that some $\upsilon$ works, with zero allowed, and that $\upsilon$ is unique because $`a<1/2`$. It remains to show that $\Pr[|x|\le a/C]\le0.61a$.

*The window at 0.* The Fejér kernel

```math
\sum_{|j|<K}(1-|j|/K)\exp(2\pi\mathrm{i}jt)=\frac{\sin^2(\pi Kt)}{K\sin^2(\pi t)}
```

is nonnegative. It is at least $8K/\pi^2>0.81K$ when $K|t|\le1/4$, which holds for $|t|\le a/C$. So

```math
0.81K\Pr[|x|\le a/C]\le\sum_{|j|<K}(1-|j|/K)f(j).
```

Let $`J=\{0<j<K:\mathrm{dist}(jy)\le r_0\}`$ index the multiples that are close to the lattice. For $j\ne0$, $f(j)$ is at most $a/100$, plus $`\exp(-\pi\,\mathrm{dist}(jy)^2)`$ if $|j|\in J$. The terms $a/100$ contribute at most $aK/100$ to the sum. Let $S$ be the rest, including $f(0)=1$. We show that $S\le0.481aK$, which is enough since $`0.491/0.81<0.61`$. We will use $aK\ge10.4$. If $J$ is empty, then $S=1\le0.1aK$.

*The close multiples share a denominator.* Otherwise write $jy=v_j+o_j$, with $v_j\in\Lambda$ and $\Vert o_j\Vert=\mathrm{dist}(jy)$. For $j,j'\in J$, the vector $`j'o_j-jo_{j'}=jv_{j'}-j'v_j`$ lies in $\Lambda$ and is shorter than $\lambda_1$, so it is 0. Hence there is one vector $o$ with $o_j=jo$ and $j(y-o)\in\Lambda$ for all $j\in J$. For $g=\gcd J$ it follows that $g(y-o)\in\Lambda$, so $\mathrm{dist}(gy)\le g\Vert o\Vert$.

If $g\le D$, the hypothesis gives $g\Vert o\Vert\ge\theta$, so the multiples move steadily away from the lattice, and $`S\le\sum_{m\in\mathbb{Z}}\exp(-\pi m^2\theta^2)\le1+1/\theta=0.39aK`$. If $g>D$, there are few of them, and

```math
S\le1+2\sum_{1\le m<K/g}(1-mg/K)\le1+K/g\le aK/10.4+aK/2.6<0.481aK.
```

So the bound on $S$ holds in every case. ∎

## D. The scheme

### From a witness to a linear system

The prover encrypts each wire as $`t_{\alpha}=a_{\alpha}s+\phi_{\alpha}`$ in $R/q$. Here $`a_{\alpha}`$ comes from the string, $s$ is a short secret, and $`\phi_{\alpha}`$ is short and congruent to $`\mu_{\alpha}`$ modulo $p$.

Each constraint now says that some short expression in the $`\phi_{\alpha}`$ is a multiple of $p$. To test that, we divide by $p$ modulo $q$. A small multiple of $p$ stays small, while any other small integer becomes large. With $p=5$ and $q=1009$, for example, $10/5$ is 2 but $11/5$ is 204. So we apply each constraint to the ciphertexts and divide by $p$. For a linear constraint that holds, the result is a linear function of $s$ plus short noise.

A product takes one more step, because $`t_{\alpha}t_{\alpha'}-t_{\alpha''}`$ leaves a term in $`a_{\alpha}a_{\alpha'}s^2`$. As in Brakerski and Vaikuntanathan's relinearization, the prover publishes helper ciphertexts to remove it. They are $f_i$ and $`f'_i`$, made with a second secret $s'$ and a base $B_g$ so that

```math
f'_is-f_is'\approx(B_g^i/p)\,s^2.
```

The left side is linear in $S=(s,s')$. Writing $`a_{\alpha}a_{\alpha'}`$ in base $B_g$ turns the quadratic term into a combination of such left sides, with small coefficients.

### Parameters

Section G gives the prototype's values.

| For | Parameters |
| --- | --- |
| Ciphertexts | a modulus $q=q_0q_1q_2$, with primes $`q_0<q_1<q_2`$ other than $p$; a length $l$ and a base $B_g$ with $B_g^l\ge2q$ |
| Challenges | a prime modulus $C$; the number $G$ of responses, a power of two; the norm bound $\bar{c}=C\sqrt{G/12}$ |
| First messages | integer rounding steps $`\Delta_w,\Delta_e,\Delta_{*},\Delta_L`$ |
| The hash | moduli $Q_2=q_0$ and a prime $Q_3$; ranks $r_2,r_3$; integer rounding steps $\Delta_X,\Delta_v$; bases $B_b,B_e$ |
| The setup check | bounds $\Gamma_1,\Gamma_2,\Gamma_3$ |
| The prover | widths $`s_1,s_{*},s_L,s_{\sigma}`$; a rejection constant $M_0\ge1$; a cap $`M_{\sigma}`$ on draws of the salt |
| The verifier | norm bounds $`b_s,b_w,b_e,b_{*},b_L,\bar{b},b_2,b_{\sigma},b_3`$ |

All digits are balanced, except the final bits. When an integer is split into a fixed number of digits, the top one takes whatever remains. Division by $p$ is in $`\mathbb{Z}_q`$. We write $\tilde{L}$ for the integer matrix of $L$, and $\tilde{N}$ for that of $\mathrm{sl}$ applied to each wire, both with entries in $(-p/2,p/2)$. The statement $\tau$ is lifted in the same way.

### Setup

The string consists of the following values, all uniform.

- The elements $`a_1,\ldots,a_k,h_0,\ldots,h_{l-1}\in R/q`$, for the ciphertexts.
- Hash keys $`K'_v`$, $K_v$ and $K_1$, whose columns are pairs $(A_c,B_c)\in(R/q)^2$. They have $3l$, $n_v=3(k+l)+5$ and $`n_1=k+12l+n_{*}+n_L`$ columns.
- Hash keys $K_2\in(R_G/Q_2)^{(r_2+1)\times3d}$ and $K_3\in(R_G/Q_3)^{(r_3+1)\times17r_2}$.
- The salt key $`Z\in(R_G/Q_2)^{(r_2+1)\times m_{\sigma}}`$, with $`m_{\sigma}=12(r_2+1)`$.
- The last key $`K_4\in\mathbb{Z}_C^{G\times n_4}`$ and $`k_0\in\mathbb{Z}_C^G`$, with $n_4=(r_3+1)G\lceil\log_2C\rceil$.

For each triple $\varrho$, write $`a_{\alpha}a_{\alpha'}=\sum_{i<l}g_{\varrho,i}B_g^i`$, with digits $`g_{\varrho,i}\in R`$ whose coefficients have size at most $B_g/2$. The string is conditioned on two public checks, both used in the proof of zero knowledge.

- **(S1)** The digits satisfy $`\sum|g_{\varrho,i}|^2\le\Gamma_1`$. At every root $\zeta$, the matrix $`(g_{\varrho,i}(\zeta))`$ has squared Frobenius norm at most $\Gamma_2$ and squared spectral norm at most $\Gamma_3$. We write $p_g$ for the probability that this holds.
- **(S2)** The first $r_2+1$ columns of $Z$ form an invertible matrix. With $Q_2\equiv1$ modulo $2G$, this fails with probability at most $G/(Q_2-1)$, which we assume is below $2^{-10}$.

### The rows

Ciphertexts $t\in(R/q)^k$ and $f,f'\in(R/q)^l$, with the statement, define the system $u=PS+\eta$. A *row* of it is one ring element of $u$, with a $`\mathbb{Z}_q`$-linear function of $S=(s,s')\in R^2$. The rows fall into four classes, each with its own rounding step and norm bound.

| Class | Rows | $u$ | $PS$ |
| --- | --- | --- | --- |
| $w$ | $k$ wire rows | $`t_{\alpha}`$ | $`a_{\alpha}s`$ |
| $e$ | $l$ helper rows | $f_i$ | $h_is$ |
| $e$ | $l$ more helper rows | $`f'_i`$ | $h_is'+(B_g^i/p)s$ |
| $`*`$ | $`n_{*}`$ product rows | $`(t_{\alpha}t_{\alpha'}-t_{\alpha''})/p`$ | $`P_{\varrho}s+P'_{\varrho}s'`$ |
| $L$ | $n_L$ linear rows | $(\tilde{L}\tilde{N}t-\tau)/p$ | $`\tilde{L}\tilde{N}(a_{\alpha}s)_{\alpha}/p`$ |

The vectors of class $L$ are cut into $n_L$ rows of length $d$. In the product rows,

```math
P_{\varrho}=(a_{\alpha}t_{\alpha'}+a_{\alpha'}t_{\alpha}-a_{\alpha''})/p-\sum_ig_{\varrho,i}f'_i,\qquad P'_{\varrho}=\sum_ig_{\varrho,i}f_i.
```

### The hash

The hash takes the ciphertexts $(t,f,f')$, first messages $H_1,\ldots,H_G$ and a salt $`\sigma\in R_G^{m_{\sigma}}`$. Each $H_j$ has one integer vector per row, and $H_j[f_i]$ is the one on the row of $f_i$.

Its first three steps deal with a difficulty that we passed over. The matrix $P$ contains the prover's ciphertexts, so the probe depends on them, and yet it has to be planted before they exist. The reduction therefore fixes most of the probe in advance, and corrects it afterward on the helper rows. The part fixed in advance leaves a large term in $\psi^{\top}P$, which the correction must cancel.

That term is linear in the ciphertexts, so a planted key can compute it under encryption. The high parts of that encryption are cut into four short ring elements, the *summaries*, and the correction combines four fixed vectors with the summaries as coefficients. This happens twice, once for $s'$ and once for $s$. Step 3 multiplies the first messages by the summaries, so that a fixed key can apply the corrected probe.

1. Let the $x_c$ be the mixed-radix digits of the $`f_i^{*}`$, with weights $1,q_0,q_0q_1$ and size at most $q_2/2$. With the columns of $`K'_v`$, define the summaries $`\beta'_n`$ by splitting each high part into its low digit in base $B_b$ and the quotient: $`\mathrm{Hi}_{\Delta_v}(\sum B_cx_c)=\beta'_1+B_b\beta'_2`$ and $`\mathrm{Hi}_{\Delta_v}(\sum A_cx_c)=\beta'_3+B_b\beta'_4`$.
2. Compute summaries $\beta_1,\ldots,\beta_4$ from $K_v$ in the same way. The inputs are the digits of all the $`t_{\alpha}^{*}`$ and $`(f'_i)^{*}`$, then $`\beta'_1,\ldots,\beta'_4`$, and the constant 1.
3. Form the *extra rows* $`X_{j,n,i}=\mathrm{Hi}_{\Delta_X}(\beta_n^{*}\Delta_eH_j[f_i])`$ and $`X'_{j,n,i}=\mathrm{Hi}_{\Delta_X}((\beta'_n)^{*}\Delta_eH_j[f'_i])`$.

The other steps are the layers described at the start. With planted keys, step 4 makes one LWE ciphertext for each response, step 5 packs all $G$ of them into one ciphertext over $R_G$, and step 6 brings that down to the modulus $C$. A subscript $b$ marks the last ring entry of a vector, and $h$ the others.

4. Let the $`x_{j,c}`$ list $H_j$ on classes $w$, $`*`$ and $L$, then the low digit in base $B_e$ and the quotient of $H_j$ on class $e$, and then $`X_j,X'_j`$. With the columns of $K_1$, put $`\mathsf{a}_j=\lfloor\sum_cA_cx_{j,c}\rceil_{q\to2^{36}}\in R`$ and $`\mathsf{b}_j=\lfloor\langle1,\sum_cB_cx_{j,c}\rangle\rceil_{q\to Q_2}\in\mathbb{Z}`$.
5. Write coefficient $i$ of $`\mathsf{a}_j`$ as $`\sum_{\kappa<3}2^{12\kappa}\mathsf{a}_{j,i,\kappa}`$ modulo $2^{36}$. Let $`x_{i,\kappa}^{(2)}\in R_G`$ have the coefficients $`(\mathsf{a}_{j,i,\kappa})_j`$, and let $\mathsf{b}\in R_G$ have the coefficients $`(\mathsf{b}_j)_j`$. Put $o_0=K_2x^{(2)}+(0;\mathsf{b})$, and add the salt: $o=(o_h;o_b)=o_0+Z\sigma$.
6. Let $x^{(3)}$ be the 17 digits in $`\{0,\pm1\}`$ of $`\lfloor o_h\rceil_{Q_2\to3^{17}}`$ modulo $3^{17}$, and put $`o'=K_3x^{(3)}+(0;\lfloor o_b\rceil_{Q_2\to Q_3})`$. Round this to $`\mathrm{val}=\lfloor o'\rceil_{Q_3\to C}`$, with the error $\mathrm{res}=C\bar{o}'/Q_3-\mathrm{val}$. Let $`\mathrm{bits}\in\{0,1\}^{n_4}`$ be the binary digits of $\mathrm{val}$ modulo $C$.
7. Output the challenge $`c=K_4\,\mathrm{bits}+k_0`$ modulo $C$, as a centered vector.

The predicate $\Phi(o)$ says that the last rounding error and the challenge are short: $`|\mathrm{res}_h|_{\mathrm{op}}\le b_3`$ and $|c|\le\bar{c}$. Both $c$ and $\Phi$ depend on the input only through $o$.

### Verify

A proof for $\tau$ is $(t,f,f',c,z,\iota,\sigma)$, canonically encoded. It has responses $z_j\in R^2$, and *hints* $\iota_j$ with entries in $`\{0,\pm1\}`$, which let the verifier recompute the first messages, as in [Dilithium](https://eprint.iacr.org/2017/633). Row by row, with the step $\Delta$ of the row's class, the verifier computes the first message and the *remainder*,

```math
H_j=\mathrm{Hi}_{\Delta}(Pz_j-c_ju+\Delta\iota_j),\qquad\nu_j=(z_j;\overline{Pz_j-c_ju-\Delta H_j}).
```

The part $z_j$ of the remainder counts as a fifth class, $s$. The verifier accepts if and only if all of the following hold.

- For every $j$ and every class $x$, the part of $\nu_j$ in that class has norm at most $b_x$.
- $`|\beta|_{\mathrm{op}},|\beta'|_{\mathrm{op}}\le\bar{b}`$, $|x^{(2)}|\le b_2$ and $`|\sigma|\le b_{\sigma}`$.
- $\Phi(o)$ holds, and $c$ is the output of the hash.

### Prove

The prover makes attempts, each with fresh randomness, until one succeeds. An attempt has five steps.

1. Draw $`s,s',e_i,e'_i`$ of width $s_1$ on $R$, and $`\phi_{\alpha}`$ of width $ps_1$ on $`\mu_{\alpha}+pR`$. Put $`t_{\alpha}=a_{\alpha}s+\phi_{\alpha}`$, $f_i=h_is+e_i$ and $`f'_i=h_is'+(B_g^i/p)s+e'_i`$. The noise $\eta$ is the integer vector with the parts $\phi$, $(e,e')$, $`\eta_{\varrho}=(\phi_{\alpha}\phi_{\alpha'}-\phi_{\alpha''})/p+\sum_ig_{\varrho,i}(e'_is-e_is')`$ and $\eta_L=(\tilde{L}\tilde{N}\phi-\tau)/p$ on the four classes. For a witness these divisions are exact, and $u-PS=\eta$ modulo $q$ by Lemma 7 with $\delta=1$.
2. Draw integer masks $y_j\in R^2$ of width $s_1\bar{c}$, and $m_j$ of widths $ps_1\bar{c}$, $s_1\bar{c}$, $`s_{*}`$ and $s_L$ on classes $w$, $e$, $`*`$ and $L$. Put $`H_j=\mathrm{Hi}_{\Delta}(Py_j+m_j)`$, and run the hash as far as $o_0$.
3. Draw $\sigma$ of width $`s_{\sigma}`$ until $\Phi(o)$ holds. Fail after $`M_{\sigma}`$ draws.
4. Put $z_j=y_j+c_jS$ and $`m'_j=m_j+c_j\eta`$. Let $\mathsf{m}$ and $\mathsf{m}'$ be the parts of $`(m_j)_j`$ and $`(m'_j)_j`$ on classes $`*`$ and $L$, and let $\Sigma_m$ be the Gaussian parameter of $\mathsf{m}$. Continue with probability $`\min(1,\rho_{\Sigma_m}(\mathsf{m}')/(M_0\rho_{\Sigma_m}(\mathsf{m})))`$, and otherwise fail.
5. Let $\iota_j$ be the integer vector nearest to $-\overline{(Pz_j-c_ju-\Delta H_j)}/\Delta$. Succeed if Verify accepts and the encoding fits a fixed length, to which it is padded.

Step 4 is [Lyubashevsky's](https://eprint.iacr.org/2011/537) rejection sampling, and no other step tests a secret. It is needed only on the product and linear rows. The remaining secrets are independent Gaussians, which keep enough randomness for Ring-LWE even after the responses are seen, by the argument of [Kim, Lee, Seo and Song](https://eprint.iacr.org/2023/623) (Lemma 10).

By step 5, every proof that Prove outputs is accepted. Section G estimates the rate at which attempts succeed. Theorem 2 does not rest on that estimate, since it takes a bound on the number of attempts as a parameter. The proving times and the value of that parameter in Section G do.

### Parameters of the analysis

The rest of this section serves Theorem 1. Fix reals $B,B_1,B_2,B_3>0$, an integer $K$ and a base $B_t$. The number $B$ sets the windows of Lemma 6. The other three reals are budgets for the error in the predicted challenge: $B_1$ for the probe applied to the remainders, $B_2$ for the hash's inner layers, and $B_3$ for its last rounding. Lemma 6 is applied in dimension $`M=(2+k+2l+n_{*}+n_L)d`$, with

```math
a=B/C,\qquad D=2.6/a,\qquad r_0^2=\ln(101/a)/\pi,\qquad\theta=1/(0.39aK-1).
```

A wider probe detects smaller departures from the lattice, but it also magnifies the remainders. So we give it a width on each class in inverse proportion to the verifier's bound there. With $t_0=\ln(10/a)$, $\gamma_0^2=1+2\sqrt{t_0}+2t_0$ and $\Omega=1.1\gamma_0C/(B_1\sqrt{2\pi})$, the widths are

```math
U_x=\frac{q}{2.1b_x\Omega}\quad\text{for }x\in\{s,w,e,*\},\qquad U_L=\frac{q}{3.28b_L\Omega}.
```

Let $\Sigma_0$ be diagonal, with the entry $U_x^2$ on class $x$, and put $U_h=\min(U_s,U_e)$. The number $\Theta_x=\theta q/U_x$ will bound what the extractor finds on class $x$.

### ExtSetup

The extractor's string hides a trapdoor in the $h_i$. ExtSetup is Setup, except that $`h_i^{*}=E_i+h_0^{*}E'_i+B_t^{i-1}`$ for $`1\le i<l`$, with $`E'_i`$ from $\chi_3$ and $E_i$ from $\chi_8$. This is the form of Lemma 5, with $r=1$, $\kappa=l-1$ and $`\bar{A}=(1,h_0^{*})`$. The $E_i$ and $`E'_i`$ are redrawn until $\gamma_E$ is at most a fixed bound $\gamma_T$, and $\xi_T=\Pr[\gamma_E>\gamma_T]$ is the probability that one draw misses it.

For $`x=(x_{\mathrm{id}},x_0,\ldots,x_{l-1})\in R^{l+1}`$, define the syndrome $`\mathrm{syn}(x)=x_{\mathrm{id}}+\sum_ih_i^{*}x_i`$ modulo $q$. The trapdoor $T$ is the basis that Lemma 5 gives for $\Lambda_h=\ker\mathrm{syn}$. The reduction samples with it at the width $s_T=1.1\eta_TB'\gamma_T$, for a parameter $\eta_T\ge1$.

### The conditions

Section E bounds the norms of the values that it plants by $`\bar{s},\bar{e},\bar{w},\bar{e}_1,\bar{e}_2,\bar{e}_{\sigma},\bar{s}_2,\bar{e}_3,\bar{s}_3`$. The first two serve twice, which makes eleven bounds, and $\xi_S$ is the sum of the probabilities that they fail. Theorem 1 needs five conditions, which Section G checks at the prototype's parameters.

**(o)** The parameters lie in the ranges that the lemmas need, and every denominator up to $D$ is a unit modulo $p$:

```math
2^{-22}\le a<1/2,\quad p>D,\quad4D\le K\le\frac{C}{4a},\quad M\le2^{100},\quad\bar{b}\le q_2/2,\quad\vartheta(\eta_T)^{4(l+1)d}-1\le2^{-10}.
```

**(a)** The modulus is so large that the extractor's identities modulo $q$ hold over the integers. With $\ell_L$ the largest row norm of $\tilde{L}\tilde{N}$,

```math
q>\Theta_w^2+D\Theta_w+p\sqrt{l}\,dB_g\Theta_e\Theta_s/4+Dp\Theta_{*},\qquad q>\ell_L\Theta_w+Dp+p\Theta_L.
```

**(b)** The probe is wide compared with the trapdoor basis and the summaries: $U_x>2Kr_0$ for every class, $2Kr_0s_T\le U_h$ and $2.2s_T\bar{b}\le U_h$.

**(c)** The error of hash steps 1 and 2 is a shift that Lemma 4 can absorb: $`\Delta_v\sqrt{d}(1+\bar{s})/2+\bar{e}\sqrt{n_vd}\,q_2/2\le U_s/23`$.

**(d)** The errors of hash steps 3 to 6 fit their budgets. Let $\bar{x}$ be the largest possible norm of $`(x_{j,c})_c`$, which follows from $`|\mathrm{Hi}_{\Delta}|\le q/(2\Delta)+1`$. We need $`b_3\bar{s}_3\le B_3\sqrt{G}`$ and

```math
\frac{\bar{w}\Delta_X\sqrt{2ld}+\bar{e}_1\bar{x}}{q}+\frac{d}{2^{37}}+\frac{1}{2Q_2}+\frac{(\bar{e}_2+\sqrt{3d}/2)b_2+\bar{e}_{\sigma}b_{\sigma}}{Q_2\sqrt{G}}+\frac{\bar{s}_2\sqrt{r_2}}{2\cdot3^{17}}+\frac{1/2+\bar{e}_3\sqrt{17r_2}}{Q_3}\le\frac{B_2}{C}.
```

## E. Knowledge soundness

The extractor looks for a small multiple of $u$ near the lattice. If there is one, it gives a witness. If there is none, Lemma 6 applies, and we turn the accepted proof into an SIS solution. Throughout this section the $h_i$ come from ExtSetup.

### The lattice and the probe

Being close to the lattice should mean that the secret is short, as well as the noise. So we put two *identity coordinates*, $\mathrm{id}$ for $s$ and $\mathrm{id}'$ for $s'$, ahead of the rows. They form class $s$. With $\hat{P}=[I;P]$ and $\hat{u}=(0;u)$, the lattices of Section C are

```math
\Lambda=\hat{P}\mathbb{Z}^{2d}+q\mathbb{Z}^M,\qquad\Lambda^{\perp}=\{\psi\in\mathbb{Z}^M:\hat{P}^{\top}\psi=0\bmod q\}.
```

A probe therefore has to satisfy just two ring equations, one for each secret. We choose it freely on classes $w$, $`*`$ and $L$, its *free part*, and use the trapdoor to solve the equations on the other coordinates. The equation for $s$ is solved on the *block* $`(\mathrm{id},f_0,\ldots,f_{l-1})`$, where the probe's part is called $\psi^{\circ}$. The equation for $s'$ is solved on the *primed block* $`(\mathrm{id}',f'_0,\ldots,f'_{l-1})`$, where its part is $\psi'$.

The probe's Gaussian parameter $\Sigma$ is $\Sigma_0$, widened on the two blocks to match the corrections that the reduction will make there. On each ring coordinate of the block we add multiplication by $`s_T^2\sum_n\beta_n\beta_n^{*}`$, and on the primed block, multiplication by $`s_T^2\sum_n\beta'_n(\beta'_n)^{*}`$. So $\Sigma$ depends on the string and the ciphertexts, though only mildly: for an accepted proof, (b) gives $\Sigma_0\le\Sigma\le1.21\Sigma_0$.

### The extractor

The first lemma says that the noise on the product and linear rows is determined by the secret and the other noise. When everything is short, that relation holds over the integers, and modulo $p$ it is the constraint that we wanted.

**Lemma 7 (algebra).** Let $\delta$ be an integer, let $\delta\hat{u}=\hat{P}S+o$ modulo $q$, and call the parts of $o$ on the wire and helper rows $\phi$, $e$ and $e'$. Then, modulo $q$,

```math
\delta p\,o_{\varrho}=\phi_{\alpha}\phi_{\alpha'}-\delta\phi_{\alpha''}+p\sum_ig_{\varrho,i}(e'_is-e_is'),\qquad p\,o_L=\tilde{L}\tilde{N}\phi-\delta\tau.
```

If also $1\le\delta\le D$, $o\in\mathbb{Z}^M$, $`\Vert o\Vert<\theta`$, $p>D$ and (a) holds, then $\mathrm{sl}(\phi)/\delta$ is a witness for $\tau$.

*Proof.* From $`\phi_{\alpha}=\delta t_{\alpha}-a_{\alpha}s`$ we get

```math
\phi_{\alpha}\phi_{\alpha'}-\delta\phi_{\alpha''}=\delta^2(t_{\alpha}t_{\alpha'}-t_{\alpha''})-\delta(a_{\alpha}t_{\alpha'}+a_{\alpha'}t_{\alpha}-a_{\alpha''})s+a_{\alpha}a_{\alpha'}s^2.
```

On the helper rows the terms $h_iss'$ cancel, leaving $`\delta(f'_is-f_is')=e'_is-e_is'+(B_g^i/p)s^2`$. Hence

```math
\delta p\sum_ig_{\varrho,i}(f'_is-f_is')=p\sum_ig_{\varrho,i}(e'_is-e_is')+a_{\alpha}a_{\alpha'}s^2.
```

Inserting both in $`\delta p\,o_{\varrho}=\delta p(\delta u_{\varrho}-P_{\varrho}s-P'_{\varrho}s')`$ gives the first identity. The second follows from linearity.

Now take $S=-o_s$ as integers. Since $\Sigma\ge\Sigma_0$, we have $`\sum_x|o_x|^2/\Theta_x^2<1`$, and in particular $|o_e||S|\le\Theta_e\Theta_s/2$. Each coefficient of $`\sum_ig_{\varrho,i}(e'_is-e_is')`$ is at most $`|g_{\varrho}|_{\mathrm{op}}(|e'||s|+|e||s'|)\le\sqrt{l}\,d(B_g/2)|o_e||S|`$. So by (a), the two sides of each identity differ by less than $q$, and they are equal over $\mathbb{Z}$. Reduce modulo $p$, and divide the first by the unit $\delta^2$ and the second by $\delta$. ∎

The prover chooses part of $P$, so we must check that it cannot spoil the lattice. The second lemma writes out the probe's two equations, and shows that the trapdoor gives a good basis whatever the ciphertexts are.

**Lemma 8 (lattice).** For all ciphertexts $(t,f,f')$, an integer vector $\psi$ lies in $\Lambda^{\perp}$ if and only if $\mathrm{syn}(\psi')=-V'$ and $\mathrm{syn}(\psi^{\circ})=-V$, where

```math
V'=\sum_i\pi_if_i^{*},\qquad V=\pi_0^{\circ}+\sum_{\alpha}\pi_{\alpha}^{\circ}t_{\alpha}^{*}-\sum_i\pi_i(f'_i)^{*}+\sum_i(B_g^i/p)\psi'_i.
```

Here $`\pi_i=\sum_{\varrho}g_{\varrho,i}^{*}\psi_{\varrho}`$, while $\pi_0^{\circ}$ and the $`\pi_{\alpha}^{\circ}`$ depend only on the $`a_{\alpha}`$, the relation and the free part of $\psi$. Under (o) and (b), the following also hold.

- $\lambda_1>2Kr_0$ and $`\epsilon_{\Lambda}\le2^{-3000}`$.
- Lemma 1 applies to $\Lambda_h$ under either block of $\Sigma$, with $\epsilon\le2^{-3000}$.
- With $T$, one can decide whether $`\mathrm{dist}(\delta\hat{u})<\theta`$, and if so find the vector $o$ of Lemma 7.

*Proof.* The two equations are the two ring entries of $\hat{P}^{\top}\psi=0$. The part of $V$ that involves neither the ciphertexts nor $\psi'$ is

```math
\pi_0^{\circ}=\sum_{\alpha}a_{\alpha}^{*}\big(\psi_{\alpha}+(\tilde{N}^{\top}\tilde{L}^{\top}\psi_L)_{\alpha}/p\big)-\sum_{\varrho}a_{\alpha''}^{*}\psi_{\varrho}/p,
```

and $`\pi_{\alpha}^{\circ}`$ collects the terms $`a^{*}\psi_{\varrho}/p`$ that multiply $`t_{\alpha}^{*}`$.

This gives a basis of $\Lambda^{\perp}$ in three groups. First comes $T$ on the block. Next comes $T$ on the primed block, corrected on $\mathrm{id}$. Last come the unit vectors of the free part, corrected on $\mathrm{id}$ and $\mathrm{id}'$. The ciphertexts affect only the corrections. Each correction lies in the real span of the earlier groups, and still does after scaling by the diagonal matrix $\Sigma_0^{-1/2}$, so Gram–Schmidt removes it. The scaled basis therefore has Gram–Schmidt norms at most $s_T/(1.1U_h)$ or $1/U_x$, and by (b) these are below $1/(2Kr_0)$.

The dual of the scaled lattice is $\Sigma_0^{1/2}\Lambda/q$. So Lemma 1(i), with the parameters $I$ and $I/4$, gives the bound on $\lambda_1$ and $`\epsilon_{\Lambda}\le\vartheta(Kr_0)^M-1`$. By (o), $Kr_0>27$ and $M\le2^{100}$. The same norms give the claim for $\Lambda_h$.

To decode, let $b_i$ be the scaled basis, and suppose that $o$ exists. Then $\check{o}=\Sigma_0^{1/2}o/q$ has norm below $`\theta<1/3`$. We know each $\langle b_i,\check{o}\rangle$ modulo 1, because $\Lambda^{\perp}$ annihilates $\Lambda$ modulo $q$. Given the products of $\check{o}$ with the earlier Gram–Schmidt vectors, we then know $`\langle\tilde{b}_i,\check{o}\rangle`$ modulo 1. Its size is below $1/2$, so we know it exactly. This yields the only candidate for $o$, and we test it. ∎

The extractor $`\mathrm{Ext}_T`$ tries $\delta=1,\ldots,\lfloor D\rfloor$. At the first $\delta$ with $`\mathrm{dist}(\delta\hat{u})<\theta`$, it outputs $\mathrm{sl}(\phi)/\delta$. By Lemma 7 it fails only if no $\delta$ passes, and that is the hypothesis of Lemma 6 for $y=\hat{u}$.

### The theorem

**Theorem 1 (knowledge soundness).** Under (o) and (a)–(d), every attacker wins the knowledge game with probability

```math
\pi\le\frac{16C^2}{B}\,\mathrm{SIS}(G,n_4+1,C,\beta_S)+\frac{16C}{B}(\varepsilon'_v+\varepsilon_v+\varepsilon_1+\varepsilon_2+\varepsilon_3+\xi_S),
```

where $\beta_S^2=G(B/\sqrt{12}+B_1+B_2+B_3+1/2)^2+n_4+1$. The LWE advantages have secrets from $\chi_3$ and errors from $\chi_8$. The first three are $\mathrm{LWE}(d,1,m,q)$ for $m=3l$, $n_v$ and $n_1$, and the others are $`\varepsilon_2=\mathrm{LWE}(G,r_2,3d+m_{\sigma},Q_2)`$ and $\varepsilon_3=\mathrm{LWE}(G,r_3,17r_2,Q_3)$. The strings of ExtSetup and Setup can be told apart with advantage at most $`\varepsilon_T=(l-1)\,\mathrm{LWE}(d,1,1,q)+\xi_T`$.

The proof starts by drawing the probe after the attacker has finished, when Lemma 6 applies directly. Games 1 to 4 move the probe's randomness to before the string is published, one block at a time, and each block costs about a factor of two. Games 5 to 7 then plant it, so that the hash predicts its own output.

*Proof.* The claim about the strings is a hybrid over $i$, in which $`(h_0^{*},h_0^{*}E'_i+E_i)`$ is a single LWE sample. In the rest of the proof, every reduction samples the $`a_{\alpha}`$, the $h_i$ and $T$ for itself.

Drop the conditioning on (S2), and write $\Pr_i$ for probability in Game $i$. Let $F$ be the event that (S2) holds and some pair is accepted with no $\delta$ passing, and fix the first such pair. This event can be decided with $T$, and $\Pr_0[F]\ge(1-2^{-10})\pi$. The *good event* $E$ is that three things hold.

- $F$ occurs.
- The phase $x=\langle\psi,\hat{u}\rangle/q$ lands in a nonzero window of Lemma 6, which defines $\upsilon$.
- The probe is small on the remainders: $\sum_j\langle\psi,\nu_j\rangle^2\le q^2B_1^2G/C^2$.

To *plant* payloads in a key is to draw a fresh secret, and replace the last entry of each column by the inner product of its other entries with that secret, plus an error $e_c$, plus the column's payload. Suppose that the payloads are computed before the string is published, and that the secret and errors are used nowhere else. Then planting moves the probability of any efficiently decidable event by at most the LWE advantage. We abbreviate $\varpi(2^{-10})$ to $\varpi$.

*Game 0: a probe drawn afterward.* After the attacker's output, draw the free part of $\psi$ on the integers, then $\psi'$ on its coset, then $\psi^{\circ}$ on its coset, all with parameter $\Sigma$. Since $\Sigma$ is block diagonal, Lemma 1(ii) makes this distribution at least $`\varpi^2\mathcal{D}_{\Lambda^{\perp},\Sigma}`$ pointwise. Fix a view in $F$, and consider that true Gaussian. By Lemmas 6 and 8, the phase lands well with probability at least $0.39a$. The verifier's bounds give

```math
\nu_j^{\top}\Sigma\nu_j\le1.21(q/\Omega)^2(4/2.1^2+1/3.28^2)\le1.21(q/\Omega)^2,
```

so by Lemma 2(iv) the third condition fails with probability at most $a/10$. Hence $\Pr_0[E]\ge0.29\varpi^2a\Pr_0[F]$.

*Game 1: the hash computes $V'$ under encryption.* The distribution of the free part does not depend on the view, so draw it first. That fixes the $\pi_i$ of Lemma 8. Plant in $`K'_v`$, under a secret $s_A$, the payloads $\pi_i$ times the digits' weights. Then $`\Pr_1[E]\ge\Pr_0[E]-\varepsilon'_v`$ and $`\Pr_1[F]\le\Pr_0[F]+\varepsilon'_v`$.

The sums of hash step 1 now satisfy $\sum B_cx_c-s_A\sum A_cx_c=V'+\sum e_cx_c$. The summaries are the high parts of those sums, and we call the low parts $r_B$ and $r_A$, with coefficients at most $\Delta_v/2$. So

```math
V'=\sum_n\beta'_n\kappa'_n+o'_v,\qquad\kappa'=\Delta_v(1,B_b,-s_A,-B_bs_A),\qquad o'_v=r_B-s_Ar_A-\sum e_cx_c.
```

If $`|s_A|_{\mathrm{op}}\le\bar{s}`$ and $`|(e_c)|_{\mathrm{op}}\le\bar{e}`$, then (c) gives $`|o'_v|\le U_s/23`$ for every output. So, up to a small offset, $V'$ is a short combination of four elements that are known in advance.

*Game 2: the primed block is drawn in advance.* Before publishing the string, draw $`\psi'_0`$ on $\Lambda_h$ with parameter $\Sigma_0$, and draw $`w'_n`$ of width $s_T$ on the coset $`\{\mathrm{syn}=\kappa'_n\}`$. Afterward put

```math
\psi'=\psi'_0-\sum_n\beta'_nw'_n-(o'_v;0),
```

so that $\mathrm{syn}(\psi')=-V'$, and draw $\psi^{\circ}$ as before. The attacker's view is unchanged, and given $s_A$ it is independent of $`\psi'_0`$ and the $`w'_n`$.

Fix a view in $F$, with both norm bounds. Lemma 3 applies to $\Lambda_h$, which is closed under multiplication by the summaries. We can take $s_3=s_T/1.1$, by (b) and $1+2.2^{-2}\le1.21$, and then $\epsilon\le2^{-10}$ by (o). Lemma 4 absorbs the offset, since $\Sigma^{-1}\le\Sigma_0^{-1}$, and its exceptional set has mass at most $a/100$ for $a\ge2^{-22}$. So $\Pr_2[F]=\Pr_1[F]$, and if $\xi'$ is the probability that one of the two norm bounds fails,

```math
\Pr\nolimits_2[E]\ge\frac{\varpi^2}{2}\Big(\Pr\nolimits_1[E]-\frac{a}{100}\Pr\nolimits_1[F]-\xi'\Big).
```

*Games 3 and 4: the same for the block.* Now $`\psi'_i=\psi'_{0,i}-\sum_n\beta'_nw'_{n,i}`$. So $V$ is linear in the inputs of hash step 2, with coefficients that are fixed before the string is published. They are $`\pi_{\alpha}^{\circ}`$ on $`t_{\alpha}^{*}`$, $-\pi_i$ on $`(f'_i)^{*}`$, $`-\sum_i(B_g^i/p)w'_{n,i}`$ on $`\beta'_n`$, and $`\pi_0^{\circ}+\sum_i(B_g^i/p)\psi'_{0,i}`$ on the constant 1.

Game 3 plants these in $K_v$, under a secret $s_B$, as Game 1 did. Condition (c) bounds the new offset $o_v$ too, because the coefficients of $\beta'$ are at most $\bar{b}\le q_2/2$. Game 4 draws $\psi_0^{\circ}$ and the $w_n$ in advance, as Game 2 did. The same inequalities hold, with $\xi''$ for $\xi'$. Combining them, and using $0.0725\varpi^6-0.0075>0.0641$,

```math
\Pr\nolimits_4[E]+\varepsilon'_v+\varepsilon_v+\xi'+\xi''\ge0.0641\,a\Pr\nolimits_0[F]\ge\frac{a\pi}{16}.
```

*Games 5 to 7: the probe is planted.* Let $\psi_0$ be the uncorrected probe, which is $\psi$ on the free rows, and $\psi_0^{\circ}$ and $`\psi'_0`$ on the helper rows. We plant it in the first layer, and then plant each layer's secret in the next.

- Game 5 plants in $K_1$, under $s_C$. The payload is $`\Delta\psi_0^{*}`$ on the column of each row, times 1 and $B_e$ for the two digits on class $e$. On the extra rows it is $`-\Delta_Xw_{n,i}^{*}`$ and $`-\Delta_X(w'_{n,i})^{*}`$.
- Game 6 plants in $[K_2\mid Z]$, under $S_2$. The payload is the constant $`-\lfloor Q_22^{12\kappa-36}\rceil(s_C^{*})_i`$ on column $(i,\kappa)$, and 0 on $Z$.
- Game 7 plants in $K_3$, under $S_3$. The payload is $`-\lfloor Q_33^{\kappa-17}\rceil S_{2,i}`$ on digit $\kappa$ of entry $i$.

The event $E$ uses none of these secrets, and at each switch the later keys are still uniform. So $\Pr_7[E]\ge\Pr_4[E]-\varepsilon_1-\varepsilon_2-\varepsilon_3$.

*The hash predicts the challenge.* In Game 7, assume $E$ and the remaining seven norm bounds.

- The $`w_{n,i}`$ and $`w'_{n,i}`$ together have norm at most $\bar{w}$, the errors of $K_1$ at most $`\bar{e}_1`$, and $S_3$ at most $`\bar{s}_3`$.
- The errors of $K_2$ have operator norm at most $`\bar{e}_2`$, those of $Z$ at most $`\bar{e}_{\sigma}`$, and $S_2$ at most $`\bar{s}_2`$.
- The vector $`(e_{i,\kappa}+\varphi_{\kappa}S_{2,i})`$ has operator norm at most $`\bar{e}_3`$, where the $`e_{i,\kappa}`$ are the errors of $K_3$ and $`\varphi_{\kappa}=Q_33^{\kappa-17}-\lfloor Q_33^{\kappa-17}\rceil`$.

Since $`\langle w,\beta^{*}y\rangle=\langle\beta w,y\rangle`$, the extra rows supply the probe's corrections. The offsets $o_v$ and $`o'_v`$ do not matter, as they sit on the identity coordinates. So the sums of hash step 4 decrypt to the corrected probe, applied to the first message:

```math
\Big\langle1,\sum_cB_cx_{j,c}\Big\rangle-\Big\langle s_C^{*},\sum_cA_cx_{j,c}\Big\rangle=\langle\psi,(0;\Delta H_j)\rangle+n_j\pmod q,
```

with $`|n_j|\le\bar{w}\Delta_X\sqrt{2ld}+\bar{e}_1\bar{x}`$. The verifier's equation is $(0;\Delta H_j)=\hat{P}z_j-c_j\hat{u}-\nu_j$, and $\psi$ annihilates $\hat{P}z_j$. So the decrypted value, divided by $q$, is $-c_jx-\langle\psi,\nu_j\rangle/q+n_j/q$. These $G$ values form a vector in $\mathbb{T}^G$, which each later stage carries along with a little more error.

| Stage | The vector, decrypted | Bound on the norm of the added error |
| --- | --- | --- |
| Rounding in hash step 4 | $`(\mathsf{b}_j/Q_2-\langle s_C^{*},\mathsf{a}_j\rangle/2^{36})_j`$ | $`\sqrt{G}\,(1/(2Q_2)+d/2^{37})`$ |
| Hash step 5 | $`(o_b-\sum_iS_{2,i}o_{h,i})/Q_2`$ | $`((\bar{e}_2+\sqrt{3d}/2)b_2+\bar{e}_{\sigma}b_{\sigma})/Q_2`$ |
| Hash step 6, up to $o'$ | $`(o'_b-\sum_iS_{3,i}o'_{h,i})/Q_3`$ | $`\sqrt{G}\,(\bar{s}_2\sqrt{r_2}/(2\cdot3^{17})+(1/2+\bar{e}_3\sqrt{17r_2})/Q_3)`$ |
| The last rounding | $`(\mathrm{val}_b-\sum_iS_{3,i}\mathrm{val}_{h,i})/C`$ | $`(\sqrt{G}/2+b_3\bar{s}_3)/C`$ |

The last numerator is linear in the bits. So it equals $`\mathsf{F}\,\mathrm{bits}`$ modulo $C$, for a matrix $`\mathsf{F}\in\mathbb{Z}_C^{G\times n_4}`$ that $S_3$ determines. Since the phase landed well, $Cx$ is within $a$ of $-\upsilon$ modulo $C$, and replacing $-Cxc$ by $\upsilon c$ adds an error of norm at most $a\bar{c}=B\sqrt{G/12}$. The event $E$ and condition (d) bound the other errors, so

```math
\mathsf{F}\,\mathrm{bits}=\upsilon c+\mathrm{err}\pmod C,\qquad|\mathrm{err}|\le(B/\sqrt{12}+B_1+B_2+B_3+1/2)\sqrt{G}.
```

The vector $\mathrm{err}$ is integral, because the other terms are.

*The SIS step.* Given an instance $[A'\mid a_0]$, draw a guess $\upsilon'$ uniformly from $`\mathbb{Z}_C^{\times}`$, and run Game 7 with $K_4=(A'+\mathsf{F})/\upsilon'$ and $k_0=a_0/\upsilon'$. For each $\upsilon'$ and $\mathsf{F}$, this is a bijection from instances to keys. So $(K_4,k_0)$ is uniform, and $\upsilon'$ is independent of everything else in the game. As $C$ is prime, $\upsilon'=\upsilon$ with probability $1/(C-1)$. In that case $`\upsilon c=A'\,\mathrm{bits}+\mathsf{F}\,\mathrm{bits}+a_0`$, and so

```math
[I\mid A'\mid a_0]\,(\mathrm{err};\mathrm{bits};1)=0\pmod C,
```

a solution of norm at most $\beta_S$. For $\mathrm{err}$ the reduction outputs the centered value of $`-A'\,\mathrm{bits}-a_0`$, which is at least as short. Hence $`(C-1)\,\mathrm{SIS}\ge\Pr_7[E]-(\xi_S-\xi'-\xi'')`$, and the theorem follows. We never conditioned a secret on its norm bound, but subtracted the probability that the bound fails, so the LWE instances have the stated distributions. ∎

The real string has no trapdoor, so there we can speak only of what the attacker visibly achieves.

**Corollary (uniform string).** Let $W$ be an event that can be decided in the allowed time without $T$. Its probability under Setup is at most $\varepsilon_T+\pi+\Pr[W\text{ and all extractions succeed}]$, where the last probability is under ExtSetup.

If $W$ is that the attacker proves a false statement fixed in advance, the last term is 0. The corollary does not give soundness under Setup for adaptively chosen statements whose falsity cannot be recognized efficiently.

### Two conditions that matter

**The first messages must stay in range.** The proof uses this through $\bar{x}$, and Verify ensures it by reducing modulo $q$ before it takes high parts. Suppose that our verifier instead accepted any integer $H_j$ whose remainder is short modulo $q$. At the prototype's parameters $q_0$ divides $`\Delta_{*}`$, so adding multiples of $q/q_0$ to $H_j$ on a product row leaves the remainder unchanged. Take two such rows. Their columns of $K_1$ form a $2\times2$ matrix that is almost always invertible modulo $q_0$, so a forger can move both sums of hash step 4 to within $q/(2q_0)$ of 0, where they round to 0. Then $o_0=0$, and the challenge depends only on the salt. The forger could compute it first, and prove any statement.

**The field must be larger than about $C/B$.** Suppose that $\delta\hat{u}\in\Lambda$, for some $`\delta<C/B`$ prime to $C$. Then $Cx$ is a multiple of $1/\delta>a$, so the only window that the phase can hit is the one at 0. The extractor must therefore handle every such denominator, and Lemma 7 cannot divide by $\delta=p$.

## F. Zero knowledge

The simulator runs an attempt backward. It picks the hash's intermediate value $o$, and with it the challenge. It invents ciphertexts and responses, and solves the verifier's equation for the first messages. Last, it uses a trapdoor to find a salt that takes the hash to $o$.

### The simulator

Put $r=r_2+1$. SimSetup is Setup, except that $Z=[\bar{Z}\mid\bar{Z}E+\mathsf{G}]$, in the form of Lemma 5. Here $\bar{Z}$ is the first $2r$ columns, the gadget has base 32 and length $\kappa=10$, and $E$ comes from $\chi_8$. It is redrawn until $\gamma_E$ is at most a fixed bound $\gamma_Z$, and we put $\xi_Z=\Pr[\gamma_E>\gamma_Z]$.

Like Prove, Sim makes attempts until one succeeds. An attempt goes as follows.

- Draw $o$ uniformly until $\Phi(o)$ holds, failing after $`M_{\sigma}`$ draws, and compute $c$ from it.
- Continue with probability $1/M_0$, and otherwise fail.
- Draw $t$, $f$ and $f'$ uniformly. Draw $z_j$, and $`m'_j`$ on classes $w$ and $e$, as Prove does, but from independent dummy secrets with $\mu=0$. On classes $`*`$ and $L$, let $\mathsf{m}'$ be a fresh mask.
- Put $`H_j=\mathrm{Hi}_{\Delta}(Pz_j-c_ju+m'_j)`$, and run the hash as far as $o_0$.
- With the trapdoor, draw $\sigma$ of width $`s_{\sigma}`$ on the coset $`\{Z\sigma=o-o_0\}`$. Then run step 5 of Prove.

The analysis uses

```math
s_e=s_1/2,\qquad\chi_e=\mathcal{D}_{\mathbb{Z},s_e},\qquad\epsilon_1=\vartheta(s_1/\sqrt{8})-1,\qquad\epsilon_{\sigma}=\vartheta\big(s_{\sigma}/(B'\gamma_Z)\big)^{m_{\sigma}G}-1,
```

with $B'$ from Lemma 5, and it assumes that $`\epsilon_1<1/8`$. The prover's secrets have $N=(k+2l+2)d$ coefficients in all.

### What the responses reveal

On the product and linear rows the noise depends on the other secrets, and rejection sampling hides it outright. Choose $`\bar{\eta}_{*}`$, $`\bar{\eta}_L`$ and $`\xi_{\eta}`$ so that, for every string that passes (S1) and every witness, $`|\eta_{*}|\le\bar{\eta}_{*}`$ and $`|\eta_L|\le\bar{\eta}_L`$ except with probability $`\xi_{\eta}`$. Lemma 11 gives such values. The shift to be hidden is then at most $\omega$ mask widths, where $`\omega^2=\bar{c}^2(\bar{\eta}_{*}^2/s_{*}^2+\bar{\eta}_L^2/s_L^2)`$.

**(z)** The rejection constant covers that shift: $M_0\ge\exp(\pi(2t_1\omega+\omega^2))$, where $\exp(-\pi t_1^2)=2^{-128}$.

**Lemma 9 (rejection).** Let $v$ be an integer vector with $v^{\top}\Sigma_m^{-1}v\le\omega^2$, and draw $\mathsf{m}$ from $`\mathcal{D}=\mathcal{D}_{\mathbb{Z}^n,\Sigma_m}`$. One experiment outputs $\mathsf{m}'=\mathsf{m}+v$ if it passes the test in step 4 of Prove, and otherwise fails. Another outputs a fresh sample of $\mathcal{D}$ with probability $1/M_0$, and otherwise fails. Under (z), the two are within statistical distance $2^{-128}$.

*Proof.* The first outputs $y$ with probability $\min(\mathcal{D}(y-v),\mathcal{D}(y)/M_0)$, and the second with probability $\mathcal{D}(y)/M_0$. These differ only where $\exp(\pi(v^{\top}\Sigma_m^{-1}v-2y^{\top}\Sigma_m^{-1}v))>M_0$, which forces $-y^{\top}\Sigma_m^{-1}v>t_1\omega$. By Lemma 2(ii), that set has $\mathcal{D}$-mass at most $\exp(-\pi t_1^2)$. ∎

The other masks are much narrower in proportion to what they cover, and the responses do leak something about the secrets under them. But all $G$ responses together take away at most half of a secret's variance. What is left contains a fresh sample of $\chi_e$, which is all that Ring-LWE needs. The next lemma says so for one coefficient.

**Lemma 10 (what the responses leave).** Let $\mathsf{p}\ge1$ and $\mu$ be integers, and let $c\in\mathbb{Z}^G$ have $|c|\le\bar{c}$. Draw $\phi$ of width $\mathsf{p}s_1$ on $\mu+\mathsf{p}\mathbb{Z}$, draw integers $m_j$ of width $\mathsf{p}s_1\bar{c}$, and put $m'=m+c\phi$. Then $(m',\phi)$ is within statistical distance $3\epsilon_1$ of a pair in which $m'$ is drawn as for $\mu=0$, and $\phi=\mu+\mathsf{p}(e+e'')$. Here $e\gets\chi_e$ is independent of $m'$ and $e''$, and $e''$ can be sampled from $m'$, $\mu$ and $c$.

*Proof.* Completing the square, the joint weight is $`\mathsf{g}(m')\rho_{\mathsf{p}s_0}(\phi-\mathsf{c}(m'))`$, for functions $\mathsf{g}$ and $\mathsf{c}$ that do not depend on $\mu$. Here $s_0^{-2}=s_1^{-2}(1+|c|^2/\bar{c}^2)$, so $s_0^2\ge2s_e^2$. By Lemma 1(ii), for every $\mu$ the marginal of $m'$ is proportional to $\mathsf{g}$ up to a factor $1\pm\epsilon_0$, where $\epsilon_0=\vartheta(s_1/\sqrt{2})-1\le\epsilon_1^4/8$. Two such marginals are within $4\epsilon_0\le\epsilon_1$.

Given $m'$, the integer $(\phi-\mu)/\mathsf{p}$ is Gaussian, with width $s_0$ and center $\mathsf{c}'=(\mathsf{c}-\mu)/\mathsf{p}$. Let $e''$ have center $\mathsf{c}'$ and width $\sqrt{s_0^2-s_e^2}\ge s_e$. Lemma 3, with $\mathcal{L}=\mathbb{Z}$, $\mathsf{B}=-1$ and $s_3=s_e/\sqrt{2}$, puts $e+e''$ within $2\epsilon_1$ of that Gaussian. ∎

It remains to bound the noise that rejection sampling must hide, and this is where the check (S1) is used.

**Lemma 11 (size of $\eta$).** Let $v=s_1^2/2\pi$, and let $\gamma[m]$ be the solution $\gamma\ge1$ of $(\gamma\exp((1-\gamma^2)/2))^m=2^{-131}$. From Lemma 2, take a bound $\bar{S}$ on $`|S|_{\mathrm{op}}`$ and a common bound $\bar{\phi}$ on all the $`|\phi_{\alpha}|`$, each failing with probability at most $2^{-131}$. Put $`\mathrm{Tr}_{*}=2vd^2\Gamma_1\gamma[2d\Gamma_1/\Gamma_2]^2`$ and $`\Lambda_{*}=\Gamma_3\bar{S}^2`$, and let $`\mathrm{Tr}_L`$ and $\Lambda_L$ bound the squared Frobenius and spectral norms of $\tilde{L}\tilde{N}$. If $2N\epsilon_1\le1/2$, then $`\xi_{\eta}\le6\cdot2^{-131}`$ for

```math
\bar{\eta}_{*}=\gamma[\mathrm{Tr}_{*}/\Lambda_{*}]\sqrt{v\mathrm{Tr}_{*}}+\sqrt{n_{*}}(\sqrt{d}\,\bar{\phi}^2+\bar{\phi})/p,\qquad\bar{\eta}_L=\gamma[\mathrm{Tr}_L/\Lambda_L]\sqrt{v\mathrm{Tr}_L}+\sqrt{n_Ld}/2.
```

*Proof.* Given $S$, the map $`(e,e')\mapsto(\sum_ig_{\varrho,i}(e'_is-e_is'))_{\varrho}`$ is linear. Its squared spectral norm is at most $`\Gamma_3|S|_{\mathrm{op}}^2`$. Its squared Frobenius norm is $`\sum_{\zeta}\Gamma(\zeta)(|s(\zeta)|^2+|s'(\zeta)|^2)`$, where $`\Gamma(\zeta)=\sum|g_{\varrho,i}(\zeta)|^2`$. That is a quadratic form in $S$, with eigenvalues $d\Gamma(\zeta)\le d\Gamma_2$ and trace at most $2d^2\Gamma_1$. Applying Lemma 2(iii) to $S$, and then to $(e,e')$, gives the first term of $`\bar{\eta}_{*}`$. The second comes from $`|\phi_{\alpha}\phi_{\alpha'}|\le\sqrt{d}\,\bar{\phi}^2`$. Finally, $\phi/p$ is $(2,vI)$-subgaussian by Lemma 2(i), which gives $`\bar{\eta}_L`$ except with probability $2\cdot2^{-131}$. ∎

### The theorem

**Theorem 2 (zero knowledge).** Assume (z). Let $N_a$ be a number of attempts that the ideal game exceeds with probability at most $\xi_a$. Then the advantage in the zero-knowledge game is at most

```math
10r\,\mathrm{LWE}(G,r,r,Q_2;\chi_8,\chi_8)+\xi_Z+\xi_a+N_a\big((1+1/p_g)\,\varepsilon_R+\xi_1\big),
```

where $\varepsilon_R=\mathrm{LWE}(d,1,k+l,q;\chi_e,\chi_e)$ and $`\xi_1=2M_{\sigma}\epsilon_{\sigma}+\xi_{\eta}+2^{-128}+3N\epsilon_1`$.

*Proof.* Stop both games when attempt $N_a+1$ would start, so that every reduction runs at most $N_a$ attempts.

*The string.* By (S2) we can write $\bar{Z}=Z_0[I\mid A]$, with $Z_0$ invertible and $A$ uniform. Each of the $10r$ columns of $\bar{Z}E$ is then $Z_0$ times an LWE vector for $A$. A hybrid over the columns replaces Setup by SimSetup, at the cost of the first two terms.

*One attempt.* Fix the string and the query $(\tau,w)$. An attempt ends in a proof or a failure, and five changes turn Prove's attempt into Sim's.

1. *Draw the challenge first.* For every $o_0$, Lemmas 5 and 1(ii) put $o=o_0+Z\sigma$ within $`2\epsilon_{\sigma}`$ of uniform, since $Z$ is onto. Given $o$, the salt is exactly the Gaussian on its coset. So for a cost of $`2M_{\sigma}\epsilon_{\sigma}`$ over all the draws, we can pick $o$ and $c$ first, independently of the secrets and masks.
2. *Compute the first messages from the responses.* We have $`Py_j+m_j=Pz_j-c_ju+m'_j`$. So the rest of the attempt is a randomized function of $(t,f,f',o,z,m')$, and it is the function that Sim applies.
3. *Forget the noise on the product and linear rows.* The predicate $\Phi(o)$ gives $|c|\le\bar{c}$. So, except with probability $`\xi_{\eta}`$, Lemma 9 applies to the shift $`v=(c_j\eta)_j`$ on those rows, taken over all $G$ responses at once. After that, $`\eta_{*}`$ and $\eta_L$ are not used.
4. *Split the secrets.* Apply Lemma 10 to each of the $N$ independent coefficients, with $\mathsf{p}=p$ for $\phi$, and with $\mathsf{p}=1$ and $\mu=0$ for $S$, $e$ and $e'$. Now $z$ and $m'$ have Sim's distribution. Each secret is a fresh part from $\chi_e$, plus a part that a reduction can sample.
5. *Make the ciphertexts uniform.* The fresh part of $s'$ occurs only in the $`f'_i`$, as $l$ Ring-LWE samples for the $h_i$. So we can make $f'$ uniform, at a cost of $\varepsilon_R$. Then the fresh part of $s$ occurs only in the $`t_{\alpha}/p`$ and $f_i$, as samples for the $`a_{\alpha}/p`$ and $h_i$. This second reduction outputs 0 when its instance fails (S1), so it costs $\varepsilon_R/p_g$.

*All attempts.* In hybrid $i$, the first $i$ attempts are Sim's and the rest are Prove's. The reduction takes the $`a_{\alpha}`$ and $h_i$ from its instance, holds the trapdoor for $Z$, and runs all the other attempts itself. So the probability of any event of the stopped games moves by at most the theorem's bound without $\xi_a$.

Apply this to the events "the attacker outputs 1 or is stopped" and "it outputs 1 and is not stopped". In the real game, they bracket the event that it outputs 1. In the ideal game, each differs from that event by at most $\xi_a$. ∎

### The prover's randomness

Reusing randomness in our scheme gives away the witness. If two proofs share the masks $y_j$, then $`z_j-\hat{z}_j=c_jS-\hat{c}_j\hat{S}`$ is a system of $G$ equations in two unknowns, which reveals $S$ and hence $w$. If two proofs share $s$, their ciphertexts reveal $\mu-\hat{\mu}$ modulo $p$. So no secret or mask may be cached from one proof to the next.

Theorem 2 takes fresh uniform randomness. A wallet may instead derive it from its seed with a pseudorandom function. The inputs are a fresh nonce, $\tau$, $w$, the attempt's number, a digest of the string, the network, every parameter, $\mathcal{P}$, $L$ and an identifier of the prover's build. This adds the function's advantage once per wallet, and the probabilities that nonces or digests collide.

If a nonce does repeat, the wallet either repeats the whole proof or gets independent randomness, provided that the prover is bit-exact across devices. That rules out floating-point tests that can differ between two copies of a wallet. The simulator accounts for the number of attempts, but not for their timing.

Section A takes the samplers to be exact. Suppose instead that each coefficient that Prove draws, and each run of the test in its step 4, is within statistical distance $\xi_2$ of exact. Then the bound of Theorem 2 gains $\xi_2$ times their number. For the year of proofs in Section G, at the prototype's largest size, that number is below $2^{72}$. So $\xi_2\le2^{-156}$ keeps the term below $2^{-84}$, like $N_a\xi_1$, and this precision is needed at standard deviations up to about $2^{86}$.

### Why the theorems do not combine

The proof of soundness needs the salt key to encrypt zero, so that a short salt barely changes what the hash decrypts to. The simulator needs a salt key with which a short salt reaches any value. No key does both, so we cannot extract from an attacker who has seen simulated proofs. That is, we get no simulation-extractability, and proofs may be malleable.

This matters when a spending key is part of the witness. To rule out theft, a reduction must produce an honest user's proofs without knowing their key, and then extract that key from a thief's proof. Under ExtSetup it can extract, but it needs the key to run Prove. Under SimSetup it can do without the key, but its trapdoor also proves false statements, and Theorem 1 does not apply.

A signature in the witness, in place of the key, avoids this. Let $W$ be the event that an accepted proof shows an honest note's nullifier for a payment that its owner did not approve. Count the honest wallets as part of the attacker. Then $W$ can be decided without $T$, and the Corollary applies. For its last term, a reduction runs ExtSetup, guesses the owner, asks its signing oracle for that owner's signatures, and runs Prove on them. If $W$ occurs and extraction succeeds, the witness holds a forgery under the owner's key, or a collision in the hashes that tie the nullifier to the note and its key. This needs the signed message to name the payment that $\tau$ describes, and the rest of the witness to be computable without the signing key.

This route has three costs. The guess loses a factor of the number of keys. The attacker's time includes the honest wallets' proofs, and for a year of them Section G puts the SIS term at no less than $2^{-29}$, or $2^{-16}$ at the quantum cost, even at the smallest size. And the signature must be unforgeable with the concrete hash that the relation computes. For a Fiat–Shamir signature, such as [the cell design's](../systems/cell-design.md), that takes the random-oracle heuristic again.

The hash also takes no label. Any context to which a proof should be tied must enter through the relation, as wires that $\tau$ fixes.

## G. Parameters and costs

### The prototype's parameters

A width is given here by its standard deviation, taken as the width over $\sqrt{2\pi}$.

| For | Values |
| --- | --- |
| Ciphertexts | $d=8192$, $p=65537$, $l=5$, $B_g=2^{30}$; $q\approx2^{148.43}$, a product of three 49.5-bit primes that are 1 modulo $2d$ |
| Challenges | $C=262139$, $G=256$ |
| First messages | $\Delta_w=2^{48}$, $\Delta_e=2^{28}$; $`\Delta_{*}`$ and $\Delta_L$ are $q_0$ times powers of two |
| The hash | $Q_3=2147483137$, $r_2=11$, $r_3=6$, $n_4=32256$, $\Delta_X=2^{12}q_0$, $\Delta_v=2^{30}q_0$, $B_b\approx2^{34.5}$, $B_e=2^{16}$ |
| The prover | standard deviations 6.5 for $s_1$ and 96,000 for $`s_{\sigma}`$; $`M_{\sigma}=2000`$ |
| The verifier | $\bar{b}=2^{41.35}$, $b_2=0.30\cdot2^{12}\sqrt{3dG}$, $b_3=15.8$; $`b_{\sigma}`$ is 1.03 times the salt's mean norm |
| The analysis | $B=16$, $B_1=4$, $B_2=3.38$, $B_3=35.4$, $K=2^{23}$, $B_t=2^{37}$, $\eta_T=2.95$, $\gamma_T=2^{8.41}$, $\gamma_Z=319$ |

These give $a\approx2^{-14}$, denominators up to $D\approx42{,}598$, and an SIS bound of $\beta_S\approx787$.

The other parameters depend on the relation. Our synthetic one has $k-3$ wires of bits and one general product. Its matrix $L$ has one random entry per cell, and each row takes one cell, chosen at random, from each of at most $\lceil k/n_L\rceil$ wires. The table gives rounded base-2 logarithms at four sizes, and the script linked below it has the exact values.

| Cells $`(k,n_{*},n_L)`$ | 155,648 (19, 17, 4) | 352,256 (43, 41, 21) | 516,096 (63, 61, 24) | 3,162,112 (386, 384, 19) |
| --- | --- | --- | --- | --- |
| Standard deviations for $`s_{*},s_L`$ | 84.0, 76.5 | 84.6, 77.1 | 84.9, 77.4 | 86.2, 78.7 |
| $`\Delta_{*},\Delta_L`$ | 90.5, 83.5 | 91.5, 84.5 | 91.5, 84.5 | 92.5, 85.5 |
| $`b_s,b_w,b_e,b_{*},b_L`$ | 30.0, 54.9, 34.4, 97.3, 89.2 | 30.0, 55.4, 34.4, 98.9, 91.4 | 30.0, 55.7, 34.4, 99.2, 91.5 | 30.0, 57.0, 34.4, 101.5, 92.3 |
| $\Gamma_1,\Gamma_2,\Gamma_3$ | 75.6, 76.3, 75.3 | 76.8, 77.4, 76.1 | 77.4, 77.9, 76.5 | 80.1, 80.3, 78.5 |

[A script](../../code/zero-knowledge/oracle-free-lattice-nizk/conditions.py) checks conditions (o) and (a)–(d) at all four sizes. Condition (a) has more than three bits to spare, and (c) has one. The norm bounds come from Lemmas 2 and 5, or for $`\bar{s}_3`$ from Hoeffding's inequality, and each fails with probability at most $2^{-128}$. So $\xi_S\le2^{-124.5}$, which is $2^{-106.5}$ after the loss in Theorem 1. In Theorem 2, $`\xi_1<2^{-125}`$.

Lemma 11 needs the spectral norm of $\tilde{N}$, which the script computes exactly. On one wire, the entry in row $e$ and column $j$ is the centered value of $\zeta_p^{ej}$, where $\zeta_p$ has order $2d$ modulo $p$ and $e$ runs over the units modulo $2d$. Since $\zeta_p^d=-1$, a column with $j=2^tj'$ and $j'$ odd is a function of $e$ modulo $2d/2^t$ that changes sign when $d/2^t$ is added to $e$. So columns with different $t$ are orthogonal, to each other and to the constant column $j=0$. Those with the same $t$ form a convolution on the units, which a Fourier transform diagonalizes. The norm is $3.09p\sqrt{d/12}$.

Two rates are [sampled](../../code/zero-knowledge/oracle-free-lattice-nizk/estimates.out). The check (S1) held for 996 of 1,000 strings at the smallest size and for every string at the others, so $p_g\approx1$. The test on the summaries passed in 3,017 of 3,100 attempts, and it can be made before the expensive steps. We take the rest of an attempt to succeed with probability about $1/M_0$.

### Sizes and times

| Cells | 155,648 | 352,256 | 516,096 | 3,162,112 |
| --- | --- | --- | --- | --- |
| Proof, unpadded | 18.6 MB | 23.0 MB | 26.7 MB | 85.6 MB |
| String | 0.55 GB | 0.60 GB | 0.63 GB | 1.17 GB |
| One attempt | 6.7 s | 11.8 s | 15.6 s | 71.9 s |
| $1/M_0$, from (z) | 0.83 | 0.84 | 0.85 | 0.86 |
| Proving, at $M_0$ attempts | 8 s | 14 s | 18 s | 84 s |
| Verifying | 5.7 s | 9.8 s | 13 s | 58 s |

The responses take 13.1 MB at every size. The ciphertexts take 4.4–60.2 MB, the hints 1.0–12.1 MB and the salt 0.09 MB. The key $K_2$ takes 467 MB of the string.

The times are medians of [three runs](../../code/zero-knowledge/oracle-free-lattice-nizk/honest.out) on one core of a Xeon Platinum 8375C. They include expanding all hash keys but $K_1$ and $K_3$ from a seed, in place of reading them from storage. An attempt draws $2^{26.7}$ to $2^{30.6}$ mask coefficients, here with floating-point samplers, and drawing them exactly and reproducibly would take longer.

### A payment's hash calls

BLAKE3 alternates sums modulo $2^{32}$ with XORs and rotations, and these fit the relation well. Write a bit $\mathsf{b}$ as the cell $1-2\mathsf{b}$, and let $L$ fix one wire, $\alpha_1$, to hold ones. The triple $(\alpha,\alpha,\alpha_1)$ then forces a wire to hold bits, and the product of two wires of bits is their XOR. A sum is three linear equations, on limbs of 11, 11 and 10 bits, with carries written in bits. The inputs of a call, each sum and each carry lie on wires that such a triple forces to hold bits. Both sides then stay far below $p$, so the equations hold over the integers. We place each sum in the slots of the word with which it is next XORed, so that rotations only rename slots.

[A script](../../code/zero-knowledge/oracle-free-lattice-nizk/blake3_cells.py) builds this relation and tests it against the hash. One call takes 16,624 cells, and 64 calls share a group of wires. The 166 calls of the cell design's payment then need $`(k,n_{*},n_L)=(386,382,19)`$, which fits the last size. With its two signature checks inside the proof, the payment has [826 calls](../../code/shared/cell-prototype/counts.out), which need $(1689,1675,91)$, or 13.8 million cells. With the other parameters set by the same formulas, conditions (o) and (a)–(d) [still hold there](../../code/zero-knowledge/oracle-free-lattice-nizk/conditions.out), with two bits to spare in (a) and one each in (b) and (c). Then $\xi_1$ is about $2^{-124}$ and the string takes 3.4 GB. Scaling from the last size, with $\Gamma_2$ and $\Gamma_3$ extrapolated, we estimate a proof of 320 MB, made in about six minutes. These counts leave out the rules that are not hashes, such as the sums of values and the signature checks' arithmetic over binary fields.

The conditions see $L$ only through the largest row norm, the Frobenius norm and the spectral norm of $\tilde{L}\tilde{N}$. For these chains of BLAKE3 calls, [all three are below](../../code/zero-knowledge/oracle-free-lattice-nizk/conditions.out) the values assumed at their sizes. The triples enter through their number and through (S1), whose rate above is sampled for the synthetic relation's triples. Another relation needs the same checks. Since $L$ is fixed before the string, public data that arrives later cannot sit in its coefficients.

### Where the string comes from

The theorems need the string itself to be uniform. ExtSetup's trapdoor reads every witness, SimSetup's proves false statements, and under our assumptions neither can be detected. One choice is to store 4.4–9.4 billion bits of trusted public randomness.

The other is to expand a seed, and to model the expander as a programmable random oracle at those fixed inputs. The seed is public, so this calls for a function that is meant to be modeled as an oracle, such as a sponge, and not for a keyed generator like the prototype's. An outer argument must then take the string as fixed data, so that the expander never runs in a circuit. The seed must name the network, every parameter, $\mathcal{P}$, $L$, and the least counter for which (S1) and (S2) pass. Someone who can choose among $n$ seeds multiplies the bounds by $n$.

The inputs are fixed before the attacker runs, so programming them costs no advantage, even against quantum queries. The reduction draws strings until one passes, writes those that fail at the earlier counters, and writes its own string in place of the last. But it must also answer every other query. For $t$ quantum queries, a $2t$-wise independent function takes about $4t^2$ multiplications ([K6](../quantum-proofs/quantum-oracle-kit.md#k6-reductions)). In the model of the next subsection, at the quantum cost, Theorem 1 then gives nothing from $t=2^{45}$, and Theorem 2 nothing from $t=2^{54}$. A pseudorandom function that is secure against quantum queries avoids the square, and adds its advantage. Without quantum RAM each query still scans the string, at $2^{32}$ steps or more, so the two limits rise to at most $2^{60}$ and $2^{78}$.

### What the bounds are worth

The table gives [the core-SVP estimate](../../code/zero-knowledge/oracle-free-lattice-nizk/block_sizes.py) for each instance, with ternary secrets rescaled to the error's width. The last column is the factor by which the theorems multiply its advantage. For $\varepsilon_R$ we take $2^{40.5}$ proofs, a year at about 50,000 per second, and $N_a=1.25\cdot2^{40.5}$ attempts at the estimated success rate. Capping each proof at 64 attempts would make $\xi_a=0$ with no estimate, and cost 6 more bits.

| Term | Dimension | Modulus, in bits | Block size | Cost, classical and quantum | Loss |
| --- | --- | --- | --- | --- | --- |
| SIS | 256 rows | 18 | 483 | $2^{141}$, $2^{128}$ | $2^{36}$ |
| $\varepsilon_3$ | 1536 | 31 | 494 | $2^{144}$, $2^{131}$ | $2^{18}$ |
| $\varepsilon_2$ | 2816 | 49.5 | 589 | $2^{172}$, $2^{156}$ | $2^{18}$ |
| $`\varepsilon'_v,\varepsilon_v,\varepsilon_1`$ | 8192 | 148.4 | 561 | $2^{164}$, $2^{149}$ | $2^{18}$ |
| Ring-LWE in $\varepsilon_T$ | 8192 | 148.4 | 561 | $2^{164}$, $2^{149}$ | $2^{2}$ |
| The salt key | 3072 | 49.5 | 697 | $2^{204}$, $2^{185}$ | $2^{7}$ |
| $\varepsilon_R$ | 8192 | 148.4 | 572 | $2^{167}$, $2^{152}$ | $2^{42}$ |

ML-DSA-65 has block size 638 for SIS and 624 for LWE, which only the salt key reaches. Both $G$ and $d$ are ring degrees, so they move only by doubling.

To see what the theorems then guarantee, model an advantage as running time divided by the instance's cost. This is rough, because machine steps and core-SVP cost are different units. The running time includes the reduction's own run of the game (Section A), so even a very cheap attacker is charged for that.

In Theorem 1 the SIS term dominates. It reaches $1/2$ when the attacker and the game together take $2^{104}$ steps, or $2^{91}$ at the quantum cost. The game takes $((l+1)d)^3\approx2^{47}$ steps to sample the probe (Section A), and up to $D$ decodings for each proof that the attacker lists. So the bound is never below $2^{36+47-141}=2^{-58}$, or $2^{-45}$ at the quantum cost.

A long list raises this floor. The year's $2^{40.5}$ proofs take about $2^{76}$ steps to make and verify at the smallest size, which gives $2^{36+76-141}=2^{-29}$, or $2^{-16}$. The decodings can cost more: about $2((l+1)d)^2\approx2^{32}$ steps each, up to $2^{48}$ for one proof and $2^{88}$ for the year. The SIS reduction can skip them, and test the candidate solution of every accepted proof. The LWE reductions need them, but their largest term is then $2^{18+88-144}=2^{-38}$, or $2^{-25}$, so SIS still dominates.

In Theorem 2 the game makes the whole year's attempts, at about $2^{35}$ steps each for the smaller relations (ten seconds of one core), or $2^{76}$ in all. So the bound is never below $2^{42+76-167}=2^{-49}$, or $2^{-34}$ at the quantum cost, even for an attacker who looks at only one wallet. The statistical term $N_a\xi_1$ is far smaller, below $2^{-84}$.

If we count the square of a distinguishing advantage, as [Micciancio and Walter](https://eprint.iacr.org/2018/077) propose, then each LWE loss costs twice as many bits. For a short list, the term $\varepsilon_3$ lifts the floor of Theorem 1 from $2^{-58}$ to about $2^{-30}$, or from $2^{-45}$ to $2^{-24}$ at the quantum cost, though the SIS term still reaches $1/2$ first. Theorem 2 then gives nothing useful for the year's proofs.

## H. Aggregation, a sketch

Verify calls no oracle, so an outer argument can prove it like any other computation, and the wallet's proof can then be discarded. But Verify is large: it [recomputes](../../code/zero-knowledge/oracle-free-lattice-nizk/conditions.out) $2^{27.5}$ to $2^{30.7}$ coefficients modulo $q$.

**Sketch (fold).** Most of that work is linear. For each response, the digits of the first message and extra rows, together with all their remainders, satisfy a linear system. Its matrix is fixed, except that the equations of the extra rows have the proof's summaries $\beta,\beta'$ as coefficients. Its right side has degree at most 3 in $(t,f,f',z,c,\mathsf{a},\mathsf{b})$. A merger verifies $B_f$ proofs and commits to these short values, to the summaries and to everything that the right sides read. It then *folds* the many copies of the system, replacing them by a few random linear combinations, whose coefficients form a ternary matrix drawn from its own random oracle. On one ring equation, a combination of the coefficients is the constant term of a product with a public ring element. The $G$ responses of a proof share its summaries, so their terms can be summed first, and a combination has only $8l$ ring products with the summaries for each proof. The outer argument proves the folded system, lifted to its own field, the norms and ranges of the committed values, and the rest of Verify without folding. For the ranges it uses *lookups*, which check that values lie in a table.

Whether the fold is sound is open. A proof would have to limit the error that folding lets into every response's prediction, with a slack that grows with $B_f$. A bound on random ternary projections, of the kind that [Osadnik](https://eprint.iacr.org/2026/1809) and [note 000005](../../../000005-pq-voprf/writeup/app/construction.tex) prove, would be needed. The slack takes room from condition (a), so $B_f$ must be bounded, and a further setup check has to bound $`|g_{\varrho}|_{\mathrm{op}}`$ there. For such batches we expect Theorem 1 to hold with a constant larger than 16, plus the outer argument's terms. Lookup instances must be split into pieces of bounded size, and no proof may be dropped once the matrix is drawn. The sketch covers only one level of aggregation.

**Assumption (outer argument).** The outer argument has an extractor that does not rewind, in the quantum random-oracle model. Against $t$ queries, it errs with probability about $6t^2\cdot2^{-140}$ and runs in time about $t^2$.

A candidate is a hash-based proof in the unique-decoding regime ([Ben-Sasson et al.](https://eprint.iacr.org/2020/654); [Arnon, Chiesa, Fenzi and Yogev](https://eprint.iacr.org/2024/1586)), compiled as [Chiesa, Manohar and Spooner](https://eprint.iacr.org/2019/834) analyze. The error has the form of Theorem 2 of [the page on short-digest Merkle trees](../sets/short-digest-merkle-trees.md), at a round-by-round error of $2^{-140}$.

Even granting all this, we get no bound at $2^{60}$ quantum queries. The outer argument's own error there is $2^{-17.4}$. But its extractor's time enters the reduction, so in the model of Section G the SIS term is at least $2^{36}t^2/2^{128}$, which is vacuous from $t=2^{46}$.

## I. Related work, Lean and the prototype

### Related work

The idea of tolerating one short common denominator, and then making a quadratic check, comes from the Sharp range proofs of [Couteau, Goudarzi, Klooß and Reichle](https://eprint.iacr.org/2022/1153) (Lemma 3.12 and Theorem 3.3). There the verifier draws the random test in public. Here the test exists only in the reduction, hidden in the hash keys.

The hash draws on several works. In the line of [Canetti et al.](https://eprint.iacr.org/2018/1004), its aim is that of [Canetti, Lombardi and Wichs](https://eprint.iacr.org/2018/1248). They make it hard to find an input on which the hash agrees with a given function, and apply such a hash to three-move proofs with a trapdoor. [Peikert and Shiehian](https://eprint.iacr.org/2019/158), and [Chen, Lombardi, Ma and Quach](https://eprint.iacr.org/2020/915), reduce a linear last step to SIS. [Döttling et al.](https://eprint.iacr.org/2019/639) introduced trapdoor hashes. [Brakerski, Koppula and Mour](https://eprint.iacr.org/2020/258) use a key that hides a linear function and predicts the hash approximately, and [Jain and Jin](https://eprint.iacr.org/2021/514) apply such trapdoor hashing in several levels. Hash steps 4 to 6 are the key and modulus switching of [Brakerski and Vaikuntanathan](https://eprint.iacr.org/2011/344). We linearize products as they do, and as do [Agrawal and Rosen](https://eprint.iacr.org/2016/361) and [Couteau and Zarezadeh](https://eprint.iacr.org/2023/072).

For zero knowledge, the salt with a trapdoor adapts the lossy encryption with efficient opening that [Libert, Nguyen, Passelègue and Titiu](https://eprint.iacr.org/2019/908) put under the hash. Lemma 9 restates [Lyubashevsky's](https://eprint.iacr.org/2011/537) rejection sampling, and Lemma 10 the argument of [Kim, Lee, Seo and Song](https://eprint.iacr.org/2023/623).

Two other routes to lattice NIZKs without an oracle are well developed. One applies Fiat–Shamir with a general-purpose *correlation-intractable* hash, for which it is hard to find a first message that hashes to a bad challenge. It is taken by the proofs of Libert and coauthors, [Ma](https://eprint.iacr.org/2019/972), and [Ghosal, Lou and Sahai](https://eprint.iacr.org/2022/370), and by the [group signatures](https://eprint.iacr.org/2025/1702) and [ring signatures](https://eprint.iacr.org/2026/1885) of Tran et al. The other goes through the hidden-bits model, as in the work of [Waters](https://eprint.iacr.org/2024/340), [Waters, Wee and Wu](https://eprint.iacr.org/2024/1401), and [Branco et al.](https://eprint.iacr.org/2024/1514)

### Lean

[The Lean files](../../lean/zero-knowledge/oracle-free-lattice-nizk/) prove Lemma 6 for any $\Sigma$, with a one-dimensional example at the prototype's $a$, $C$ and $K$. They prove Lemma 7, given the inequalities of (a) and bounds on the public values, and show that these hold in the prototype's ring, for linear rows of norm up to $2^{38}$. They also treat the decoder and the chain of games in the abstract. The decoder is given vectors with small Gram–Schmidt norms. The chain names its distinguishers and its SIS solver. It takes as hypotheses the distinguishers' advantages, the probability of the good event, the closeness of the assembled probe to a true Gaussian, and the hash's prediction. The assembly of these parts into Theorem 1, the noise bounds, the running times and Theorem 2 are argued on paper.

### The prototype

[The prototype](../../code/zero-knowledge/oracle-free-lattice-nizk/) runs the whole prover, and verifies the proof from its bytes. It departs from the scheme in the following ways. They put it outside Theorem 2, and its test string and its rounding put it outside Theorem 1 as stated.

- It restarts when $|\eta|$ is large, which tests a secret, and it uses a smaller $M_0$.
- Its samplers are rounded floating point. The string and the prover's randomness both come from a fast test generator, with seeds that are not bound to the relation or the witness.
- It omits the checks (S1) and (S2), and does not pad proofs.
- It rounds slightly differently at steps divisible by $q_0$, and it redraws a salt whose norm is too large.

Three experiments test the proofs at the smallest size. The first runs [a simplified extractor and the probe](../../code/zero-knowledge/oracle-free-lattice-nizk/extractor.out) on 18 kinds of ciphertexts, with windows widened to $a=1/32$ and a narrower probe (see the second). For the four valid kinds with denominators up to 3, the phase never landed in a nonzero window in 320 draws. For the others it landed there 14–26 times, where a uniform phase would land 20 times and the bound of Lemma 6 is 4.

The second follows [six false statements](../../code/zero-knowledge/oracle-free-lattice-nizk/planted.out) through the planted keys, helping the reduction in three ways. The cheating prover may set $k_0$ after seeing the hash, which stands in for a forgery. The probe is shifted until its phase lands in a nonzero window, an event whose probability is otherwise of the order of $2^{-14}$. And, as in the first experiment, [the program](../../code/zero-knowledge/oracle-free-lattice-nizk/planted.cc) makes the probe 37 times narrower than in Section D, on every class but $s$. The planted keys then predict $\upsilon c$ closely on all 256 responses, and give SIS solutions of norm 188–205, against the bound of 787.

In the third, the prototype's simulator, given no witness, makes proofs that are accepted under the salt key with the trapdoor, and rejected under a uniform one. We compared the moments of [five real and five simulated proofs](../../code/zero-knowledge/oracle-free-lattice-nizk/simulate.out). The variances of their salts are within 4% of the target in both groups, and no salt's correlation with the trapdoor reaches two standard deviations.
