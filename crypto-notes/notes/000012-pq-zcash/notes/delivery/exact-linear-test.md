# An exact linear test for many addresses under one lattice key

A wallet that finds its payments by trying to decrypt all of them reads [about 2 GB per day](../systems/daily-reads.md) at ten payments per second. Oblivious message retrieval, due to [Liu and Tromer](https://eprint.iacr.org/2021/1256), hands that search to a server. Each payment carries a *clue*, a lattice encryption of zero under the recipient's key. In UnifOMR, by [Fisch, Liu, Tromer and Wang](https://eprint.iacr.org/2026/910) (Section 2.2), the server does only the linear part of decrypting each clue, working on an encryption of the wallet's key. The wallet then checks whether the result is small. We call that one bit the *verdict*.

The standard privacy notion keeps verdicts from the adversary, and UnifOMR's authors ask what can be done beyond it, since lattice decryptions may leak the key (their Appendix E). A wallet acts on its verdicts, so we suppose that a malicious sender learns them. We ask for a test that is *exact*: each clue names an address, and the verdict shows only whether this wallet issued that address. We want this for any number of unlinkable addresses under one key, as in [the diversified KEM](diversified-kem.md), so that one test per clue serves them all.

The test can be exact and stay linear. An address carries a short tag, the quotient of two secret digits, and decryption checks the tag along the way. Theorem 1 gives exactness from Module-LWE with many samples, in the random-oracle model, given a witness that each clue is well formed. A clue takes 4.6 kB, and an address grows by 5.3 kB. With one address per key, Theorem 3 needs no random oracle and few samples, and it also holds against quantum attackers. The other results cover classical attackers.

Around the test we sketch a protocol for [finding payments without a scan](../../goals.md#r28) from one server that may lie. If every clue comes with a proof, and an honest second node helps to check the final fetch, we estimate that a wallet with one key would move 36 to 40 MB per day at the same load. That is a fiftieth of the scan, but more than the 16.7 MB of [tag lookup](private-batch-lookup.md), in which whoever holds an address sees every payment to its key, and than the 6.1 MB of that page's baseline wallet, which keeps state. Theorem 6 gives, in a model, a lower bound on what a wallet must read without those proofs.

## The idea

Start with plain LWE. An address is a fresh matrix $A$ with $\mathbf{b}=A\mathbf{s}+\mathbf{e}$. A clue is $\mathbf{u}=\mathbf{r}A+\mathbf{e}'$ and $v=\mathbf{r}\cdot\mathbf{b}+e''$, for short $\mathbf{r},\mathbf{e}',e''$. It passes if $x=v-\mathbf{u}\cdot\mathbf{s}$ is small.

Suppose that the sender even proves that its clue has this form for some hidden address. Nothing stops it from making that address up. It can add an offset $d$ to entry $i$ of a real $\mathbf{b}$, let $\mathbf{r}$ select that entry, and add no noise. Then $x=e_i+d$, and the verdict compares the secret error $e_i$ with a threshold of the sender's choice. Enough verdicts reveal the errors and then $\mathbf{s}$, much as in [Fluhrer's](https://eprint.iacr.org/2016/085) attack on reused lattice keys. The trouble with this first try is that a slightly wrong address gives a slightly wrong $x$. We want any wrong address to give a random one.

So hash the address to a new row $`\mathbf{a}_0`$, and make the sender add that row to $\mathbf{u}$. Now $x$ contains $`-\mathbf{a}_0\cdot\mathbf{s}`$, which looks fresh for every altered address. But the real address needs a correction that cancels this term, and the correction is computed after the hash, so the hash cannot cover it. If it were just a number to add to $v$, the sender could add $d$ to that instead.

We need a correction that cannot be changed slightly. Cut $`\mathbb{Z}_q`$ into $p$ intervals, for a small prime $p$, and call the number of a value's interval its *top digit*. Let $z$ be the top digit of the LWE sample at $`\mathbf{a}_0`$, and $\gamma$ that of a sample at one more row $`\mathbf{a}_1`$. The wallet keeps both secret and publishes $h=-z/\gamma\bmod p$. It also publishes, under the hash, the remainder $\beta$ that lies below $\gamma$. The sender adds $`\mathbf{a}_0+h\mathbf{a}_1`$ to $\mathbf{u}$ and $h\beta$ to $v$. Up to noise and the remainder below $z$,

```math
x\approx-\frac{q}{p}\,(z+h\gamma)\pmod q,
```

which is zero at every address that the wallet issued.

For example, with $p=5$, $z=4$ and $\gamma=2$, the tag is $h=-2$. A sender who uses $h+1$ moves $x$ by $\gamma$ whole intervals, and as far as it knows $\gamma$ is any of 1, 2, 3 and 4. A sender who alters anything else draws a fresh $z$. One digit would still land near zero quite often, so the scheme tests $k$ of them at once. Our instance has 32 digits modulo 101.

## 1. The scheme

### Rings, digits and rounding

Let $\mathcal{R}=\mathbb{Z}[X]/(X^{\nu}+1)$. Vectors have $\kappa$ entries in $`\mathcal{R}_q`$, so the lattice dimension is $n=\kappa\nu$. The numbers $q,\nu,k$ are powers of two, with $k\ge 2$ and $t=\nu/k\ge 2$. Norms are Euclidean unless marked.

The test looks at every $t$-th coefficient of a ring element. Put $Z=X^t$, and split $w$ into blocks as $`w=\sum_{j<t}X^jw_j(Z)`$. The tested block is $[w]=w_0$, which lies in $`\mathcal{R}_k=\mathbb{Z}[Z]/(Z^k+1)`$.

Let $p\equiv 5\bmod 8$ be a prime with $`5p<q`$. For $`w\in\mathbb{Z}_q`$ and $`0\le y<p`$, put

```math
\mathrm{top}(w)=\lfloor pw/q\rceil\bmod p,\qquad\mathrm{up}(y)=\lfloor qy/p\rceil,\qquad\mathrm{low}(w)=w-\mathrm{up}(\mathrm{top}(w)),
```

with $\mathrm{low}(w)$ centered at zero. Since $p$ does not divide $q$, the intervals differ slightly, and a remainder at the very edge says something about the top digit. We call $w$ *inner* if $|\mathrm{low}(w)|\le q/2p-2$, and use only inner values.

The quotient needs some care, because $`\mathcal{R}_k/p`$ is not a field. Its nonzero elements of degree below $k/2$ are units, though, so the tag comes in two halves of that degree. Let $\mathcal{H}$ be the set of $h=h_0(Z)+Xh_1(Z)$, where $h_0$ and $h_1$ have degree below $k/2$ and coefficients in $(-p/2,p/2)$. Then $`[hw]=h_0w_0+Zh_1w_{t-1}`$, which reads two blocks of $w$. For $`\gamma\in(\mathcal{R}_k/p)^2`$, the product $h\gamma$ becomes

```math
\Phi_{\gamma}(h)=h_0\gamma_0+Zh_1\gamma_1,
```

a linear map on $`\mathbb{F}_p^k`$. For $`\beta\in\mathcal{R}_k^2`$, we write $[h\beta]$ for the same expression over $\mathbb{Z}$.

Addresses and clues are rounded to save space. For an even step $\Delta\mid q$ and a public offset $\tau\in[0,\Delta)$, the *dither*, a coefficient is rounded and restored by

```math
\mathsf{Rd}(y;\tau)=\lfloor(y+\tau\bmod q)/\Delta\rfloor,\qquad\mathsf{Lf}(b;\tau)=\Delta b+\Delta/2-\tau.
```

Rounding a uniform value gives a uniform value, and $\mathsf{Lf}$ is a bijection from the integer pairs $(b,\tau)$ in range onto $`\mathbb{Z}_q`$. So with a uniform dither, the restored value is uniform again.

### The assumption

We write $\mathsf{L}(\ell)$ for the advantage against decision Module-LWE with $\ell$ samples $`(\mathbf{a},\mathbf{a}\cdot\mathbf{s}+e)\in\mathcal{R}_q^{\kappa}\times\mathcal{R}_q`$. This is GLWE in Definition 8 of the homomorphic-encryption guidelines of [Bossuat et al.](https://eprint.iacr.org/2024/463), and the secret and error distributions $\chi_s,\chi_e$ come from one row of their tables. The coefficients of an error are independent and centered, with variance at most $\sigma^2$.

We also use a PRF $F$ with disjoint tags, a hash $H$ that is collision resistant on tuples, and random oracles $\mathsf{X}$ and $\mathsf{X}'$. All of them read a hash of the parameters.

### The algorithms

**Key.** A wallet holds a PRF key $\mathsf{dk}$, and draws $\mathbf{s}\gets\chi_s$ with the randomness $F(\mathsf{dk};\mathsf{key})$.

**Address.** $\mathsf{Addr}(\mathsf{dk},\alpha)$ takes any string $\alpha$, which payers will know. In use, it is a hash of the address's index and other fields. The errors below come from $F(\mathsf{dk};\mathsf{err},\alpha)$.

1. Derive a 256-bit seed $g=F(\mathsf{dk};\mathsf{seed},\alpha)$, and expand it to $`(A,\mathbf{a}_1,\tau)=\mathsf{X}(g)\in\mathcal{R}_q^{\kappa\times\kappa}\times\mathcal{R}_q^{\kappa}\times[0,\Delta_b)^n`$.
2. Compute $\mathbf{w}=A\mathbf{s}+\mathbf{e}$ and $\mathbf{b}=\mathsf{Rd}(\mathbf{w};\tau)$, at step $\Delta_b$.
3. Compute $`w'=\mathbf{a}_1\cdot\mathbf{s}+e_1`$. Let $\gamma$ and $\beta$ be the top and low parts of the blocks $`(w'_0,w'_{t-1})`$.
4. Hash the address so far to a *label* $\lambda=H(g,\mathbf{b},\beta,\alpha)$, and put $`\mathbf{a}_0=\mathsf{X}'(g,\lambda)`$.
5. Compute $`w''=[\mathbf{a}_0\cdot\mathbf{s}+e_0]`$. Let $z$ and $\rho$ be its top and low parts.
6. Output $\bot$ unless the $3k$ coefficients split in steps 3 and 5 are inner and $`\Phi_{\gamma}`$ is invertible. Otherwise put $`h=-\Phi_{\gamma}^{-1}z\in\mathcal{H}`$, and output $(g,\mathbf{b},\beta,h)$.

**Clue.** The sender draws $\mathbf{r}\gets\chi_s$ and $\mathbf{e}',e''\gets\chi_e$. With fixed steps $\Delta_u,\Delta_v$ and fixed dithers, it outputs

```math
\mathbf{u}=\mathsf{Rd}(\mathbf{a}_0+h\mathbf{a}_1+\mathbf{r}A+\mathbf{e}'),\qquad v=\mathsf{Rd}([\mathbf{r}\cdot\mathsf{Lf}(\mathbf{b};\tau)+e'']+[h\beta]).
```

**Relation.** A tuple $`(g,\mathbf{b},\beta,\alpha,h',\mathbf{r},\mathbf{f}_u,f_v)`$ is a *witness* for $(\mathbf{u},v)$ if $h'\in\mathcal{H}$, the bounds $\Vert\mathbf{r}\Vert\le B_r$, $`\Vert\mathbf{f}_u\Vert\le B_u`$ and $`\Vert f_v\Vert_{\infty}\le B_v`$ hold over the integers, and modulo $q$

```math
\mathsf{Lf}(\mathbf{u})=\mathbf{a}_0+h'\mathbf{a}_1+\mathbf{r}A+\mathbf{f}_u,\qquad\mathsf{Lf}(v)=[\mathbf{r}\cdot\mathsf{Lf}(\mathbf{b};\tau)]+[h'\beta]+f_v,
```

with $`A,\mathbf{a}_1,\tau,\lambda,\mathbf{a}_0`$ recomputed from the tuple. The witness *names* the pair $(\lambda,h')$. The relation checks no signature on the address, and does not ask how the short values were sampled.

The bounds cover the largest rounding errors, $\sqrt{n}\Delta_u/2$ and $\Delta_v/2$, plus the tails of the distributions. So at any address with $h\in\mathcal{H}$, honest randomness gives a witness, except with a small probability $\delta_c$.

**Test.** Compute $`x=\mathsf{Lf}(v)-[\mathsf{Lf}(\mathbf{u})\cdot\mathbf{s}]\in\mathbb{Z}_q^k`$. The clue *passes* a set $S\subset\mathbb{R}^k$ if some integer vector congruent to $x$ lies in $S$.

### How large the set must be

An ordinary decryption window fits typical noise. Ours must fit the worst noise that a witness allows, or a sender could probe the window's edge. So let $\mathrm{op}(\mathbf{y})$ be the operator norm of $\mathbf{y}'\mapsto[\mathbf{y}'\cdot\mathbf{y}]$, and $\mathrm{op}'$ the same norm on the span of $\mathcal{H}$. Let $`\mathbf{f}_b=\mathsf{Lf}(\mathbf{b};\tau)-\mathbf{w}`$, centered, be the address's rounding error.

Fix $\rho_s$ with $\Pr[\mathrm{op}(\mathbf{s})>\rho_s]\le\delta_s$. Fix four more bounds so that, for one address, $\mathrm{op}(\mathbf{e})\le\rho_e$, $\mathrm{op}'(e_1)\le\rho_1$, $\Vert[e_0]\Vert\le\rho_0$ and $`\mathrm{op}(\mathbf{f}_b)\le\rho_b`$ all hold except with probability $\delta_e$. Appendix C computes such bounds. Put

```math
B_h=\sqrt{k}\,(p-1)/2,\qquad\theta=1+k(p-1)/4,\qquad\tilde{R}=\rho_0+\rho_1B_h+\rho_eB_r+\rho_sB_u,
```

and take $R_1\ge\tilde{R}+\rho_bB_r$. Here $B_h$ bounds the norm of a tag, $\theta$ the rounding in arithmetic on digits, and $\tilde{R}$ the LWE noise.

A set is *admitted* if it has the form $S=C+\mathrm{ball}(R_1)$, where $C$ is a closed axis-parallel cube of a fixed side $\omega$ that contains $`\{y:\Vert y\Vert_{\infty}\le q/2p+B_v+\theta\}`$.

## 2. The test is exact

We compare the real scheme with an ideal one that has no keys at all. There, honest clues are uniform, and a verdict is looked up in the record of who issued what. If the two cannot be told apart, then verdicts show nothing more than that record, and addresses and honest clues do not show their owners.

Corruption is static: the adversary runs its own wallets itself. On honest wallets it makes the following calls, adaptively. A call is ignored if it refers to something unknown, breaks the condition in its row, or has a false witness or a set $S$ that is not admitted.

| Call | Real | Ideal |
| --- | --- | --- |
| New($W$), once per wallet | Draw $`\mathsf{dk}_W`$ | Nothing |
| Issue($W,\alpha$), once per pair | Run $\mathsf{Addr}$ | Run $\mathsf{Addr}$ with $g,\mathbf{w},w',w''$ uniform |
| Chal($i$), where address $i$ is not $\bot$ | An honest clue to $i$, numbered $j$ | Uniform $(\mathbf{u},v)$ |
| Test($W,j,S$) | Does clue $j$ pass under $`\mathbf{s}_W`$? | Does $W$ own that clue's address? |
| Test($W,\mathbf{u},v$, witness, $S$) | Does $(\mathbf{u},v)$ pass under $`\mathbf{s}_W`$? | Did $W$ issue the pair named? |

Let there be $n_W$ wallets and $D$ Issues, at most $D_1$ per wallet. Let there be $n_C$ Chals, at most $n_1$ per address. The $W$-th wallet answers at most $Q_W$ Tests, a budget fixed in advance, and $Q=\sum Q_W$. All parties together evaluate $\mathsf{X}$ and $\mathsf{X}'$ at $q_H$ points. An address uses $\kappa'=\kappa+2$ samples.

The bound has a *volume term*, roughly the probability that a random $x$ falls in a slightly enlarged $S$. For $M\ge 0$, let

```math
R_M=\tilde{R}+\sigma\sqrt{2k(M+1)(1+B_h^2+B_r^2)},\qquad p_M=\frac{I_M}{(q-5p)^{k}}\cdot\frac{p-1}{p-2},
```

where $I_M$ is the largest number of integer points in a translate of the sum of $\mathrm{ball}(R_1+R_M)$ and a cube of side $\omega+2\theta$.

**Theorem 1 (exactness).** Suppose that the samplers are exact, and read $F$ as a stream. Write $\mathrm{prf}$ and $\mathrm{cr}$ for the advantages against $F$ and $H$. Distinguishing advantages are gaps in acceptance probability, and all advantages are taken at about the running time of the game. With $`A_S=\min\{n_C\mathsf{L}((\kappa+1)D),\,Dn_1\mathsf{L}(\kappa+1)\}`$,

```math
|\mathrm{Real}-\mathrm{Ideal}|\le n_W(\mathrm{prf}+\delta_s+\mathsf{L}(\kappa'D_1)+2\mathsf{L}^{*})+2Qp_M+D\delta_e+n_C\delta_c+A_S+2\,\mathrm{cr}+q_HD2^{-255}.
```

The bound holds in two forms:

- (a) $M=0$ and $`\mathsf{L}^{*}=\mathsf{L}(\kappa'q_H)`$.
- (b) $M=n\log_2q+512$ and $`\mathsf{L}^{*}=\mathsf{L}(\kappa'D_1+\kappa'M+1)+\kappa'q_H2^{-258}`$, where the reduction makes $\kappa'Mn$ more additions per oracle point.

In both forms, $p_M$ is multiplied by the number of Tests and not by the number of oracle queries, so the adversary needs a verdict from the wallet for each guess. The reductions program $\mathsf{X}$ and $\mathsf{X}'$, and store the samples of every oracle point. The number of samples grows with the number of addresses. In (a) it also grows with the queries, which (b) avoids at the price of a larger volume term.

Exact samplers cost little to relax. The ranges of the oracles have sizes that are powers of two, so random bits give exactly uniform outputs. Samplers of $\chi_s$ and $\chi_e$ within statistical distance $\epsilon_0$ for each coefficient add at most $\epsilon_0n(n_W+3D+3n_C)$, since a key draws $n$ coefficients and an address or a clue at most $3n$.

The proof uses $H$ only to exclude a second tuple with an issued label. So for an ideal hash with 256-bit labels, as in our code, and $q_0$ queries in all, $\mathrm{cr}$ has order $q_0D2^{-256}$ and not $q_0^22^{-256}$.

The proof needs two facts about digits.

**Lemma 2 (digits and quotients).** (i) Given that a uniform $`w\in\mathbb{Z}_q`$ is inner, $\mathrm{top}(w)$ and $\mathrm{low}(w)$ are independent and uniform, the latter on at least $q/p-5$ values. The map $(y,l)\mapsto\mathrm{up}(y)+l$ is injective on such pairs. (ii) Let $\gamma$ be uniform. For any $`h^{*}\ne 0`$ in $\mathcal{H}\bmod p$, the value $`\Phi_{\gamma}(h^{*})`$ is uniform. The map $`\Phi_{\gamma}`$ is singular with probability below $1/(p-1)$.

*Proof.* (i) If $|l|\le q/2p-2$, then $w=\mathrm{up}(y)+l$ has $`|pw/q-y|<1/2`$, so each pair $(y,l)$ comes from exactly one $w$. (ii) Modulo $p$, the polynomial $Z^k+1$ has two irreducible factors of degree $k/2$ ([Lyubashevsky and Seiler](https://eprint.iacr.org/2017/523), Corollary 1.2). So a nonzero half of $`h^{*}`$ is a unit, and its product with a uniform block of $\gamma$ is uniform. Each of the $(p^k-1)/(p-1)$ lines through the origin therefore lies in the kernel with probability $p^{-k}$. ∎

*Proof of Theorem 1.* We pass through four games, with most of the work in the second.

**Game 1.** Replace $F$ by a random function. Stop at a collision of $H$. Stop also if a seed $g$ reaches an oracle before its Issue, or after it if that Issue gave $\bot$. An issued address's oracle points are now first met at its Issue.

**Game 2.** Answer Tests as Ideal does, treating an honest clue as if it came with its own witness. The two games agree until a real verdict differs from the ideal one. We bound the probability of this in Game 2, setting aside the tail events of $\delta_s$, $\delta_e$ and $\delta_c$.

Fix a wallet $W$, with secret $\mathbf{s}$. We give every oracle point LWE samples under $\mathbf{s}$. At points that $W$ issued, they are its own $\mathbf{w},w',w''$. Elsewhere they are *shadows*: samples of the same form that nobody sees. For any witness, the samples at its two points give $x=x_0+\xi$, where

```math
x_0=\mathsf{Lf}(v)-w''-[h'w']-[\mathbf{r}\cdot\mathbf{w}],\qquad\xi=[e_0]+[h'e_1]+[\mathbf{r}\cdot\mathbf{e}]-[\mathbf{f}_u\cdot\mathbf{s}].
```

The point of this split is that $\xi$ is short, and a reduction can compute $x_0$ without $\mathbf{s}$.

*An issued pair passes.* Suppose that $W$ issued $\lambda$, and hence $g,\mathbf{b},\beta$, with the tag $h$. Put $`\mu=z+\Phi_{\gamma}(h')=\Phi_{\gamma}(h'-h)`$. Then $`\mathrm{up}(z)+[h'\,\mathrm{up}(\gamma)]=\mathrm{up}(\mu)+\theta'\bmod q`$, with $`\Vert\theta'\Vert_{\infty}\le\theta`$, so

```math
x_0=[\mathbf{r}\cdot\mathbf{f}_b]+f_v-\rho-\mathrm{up}(\mu)-\theta'.
```

If $h'=h$, then $\mu=0$. The cube absorbs $f_v-\rho-\theta'$ and the ball absorbs $`[\mathbf{r}\cdot\mathbf{f}_b]+\xi`$, so $x$ passes every admitted set, whatever short values the sender chose. The first differing Test on $W$ must therefore be a pass for a pair that $W$ did not issue.

*Where the shadows come from.* In form (a), each is a fresh sample. In form (b), take $\kappa'$ pools of $M$ samples, one pool for each row of an address, and one more sample $`(\mathbf{a}^{*},b^{*})`$. At a point that $W$ did not issue, answer each row with the sum of the first parts of a fresh uniform subset of its pool, adding $`\mathbf{a}^{*}`$ if the oracle is $\mathsf{X}'$. The shadow is the same sum of second parts. Subset sums are a universal hash into $`\mathcal{R}_q^{\kappa}`$, and neither Game 2 nor a real verdict reads a shadow. So by the leftover hash lemma, each row changes the probability of a differing Test by at most $\frac{1}{2}(q^n2^{-M})^{1/2}$.

*Removing the secret.* In either form, the errors of these extra samples are independent of the run, the subsets and that first Test. Their part of $\xi$ has mean square norm at most $k\sigma^2(M+1)(1+B_h^2+B_r^2)$, and the rest of $\xi$ has norm at most $\tilde{R}$. By Markov's inequality, $\Vert\xi\Vert\le R_M$ with probability at least $1/2$. So a differing Test is at most twice as likely as the event $E_W$ that some Test on $W$ names a pair that $W$ did not issue, and its $x_0$ passes $S+\mathrm{ball}(R_M)$. Game 2 and $E_W$ use $\mathbf{s}$ only through samples, so we can make the samples' second parts uniform.

*Counting.* Fix a Test. If $W$ did not issue $\lambda$, then $w''$ (in form (b), $`b^{*}`$) is uniform and independent of everything else, and so $x_0$ is uniform. Otherwise $h'\ne h$. By Lemma 2(i), $\gamma$ is uniform among the values with $`\Phi_{\gamma}`$ invertible, and independent of $\beta$, $\rho$ and $\mathbf{w}$. It is independent of $h$ too, since the uniform $z$ makes $h$ uniform for each such $\gamma$. The adversary's view holds nothing more about $\gamma$ or $\rho$. By both parts of the lemma, $\mathrm{up}(\mu)+\rho$ takes each value with probability at most $(q-5p)^{-k}\frac{p-1}{p-2}$. In both cases $x_0$ passes with probability at most $p_M$, so $W$ contributes at most $`2\mathsf{L}^{*}+2Q_Wp_M`$.

**Game 3.** Verdicts no longer use the secrets, so make each wallet's issued samples uniform.

**Game 4.** Now $(A,\mathsf{Lf}(\mathbf{b};\tau))$ is uniform, and whether $\mathsf{Addr}$ gives $\bot$ does not depend on it. Before rounding, an honest clue is a shift of $\kappa+1$ samples under the secret $\mathbf{r}$. Replace the clues by uniform ones, one at a time. Planting the challenge at all addresses, or at one, gives the two terms of $A_S$. Dropping the stops of Game 1 leaves Ideal. ∎

The adversary hands over its witnesses because the relation itself calls the oracles. With a real proof in their place the theorem becomes a heuristic, of the kind discussed by [Beullens, Lyubashevsky, Nguyen and Seiler](https://eprint.iacr.org/2023/077) (Section 1). The game also issues each address once and delivers it intact. So two implementations of a wallet must have samplers that agree bit for bit, and payers must authenticate $(\lambda,h)$. Whoever holds $\mathbf{s}$ can test every clue and address.

Is the quotient needed? An address could publish $z$ itself, as a very coarse digit, redrawing until the sample sits well inside its interval. We conjecture that this is exact too. In [a small experiment](../../code/delivery/exact-linear-test/coarse_digit.py) with four intervals, it took about six draws per address and gave the right verdicts under extreme noise. If the conjecture holds, what the quotient buys is fewer redraws and a test that needs only a coarse view of $x$.

### One address per key

A wallet with only one address knows which $`\mathbf{a}_0`$ to expect, so it can cancel that term itself and needs no tag. Nor does it need a random oracle: it is enough to build $`\mathbf{a}_0`$ from fixed rows, selected by the bits of the label.

Let the parameters hold uniform $A$ and $\tau$, and $n_0=\lceil|\lambda|/t\rceil$ uniform rows $\mathbf{a}^{(a)}$, where labels have a fixed length $|\lambda|$. Arrange a label's bits as $`\lambda_{ab}`$, with $`b<t`$, and put

```math
\mathbf{a}_0=\sum_{a,b}\lambda_{ab}X^{-b}\mathbf{a}^{(a)}.
```

The call New($W,\alpha$), made once per wallet, replaces Issue. It gives $\mathbf{b}=\mathsf{Rd}(A\mathbf{s}+\mathbf{e};\tau)$, or a uniform $\mathbf{b}$ in Ideal, and every use of $F$ reads $\alpha$. The label is $\lambda=H(\mathbf{b},\alpha)$. The clue and the relation lose $g$, $\beta$ and $h$, and a witness names just a label $\lambda'$. The wallet tests $`x+[\mathbf{a}_0\cdot\mathbf{s}]`$, with $`\mathbf{a}_0`$ taken at its own label, and keeps this offset secret. The bounds and admitted sets of Section 1 lose the terms $e_0,e_1,\rho_0,\rho_1,\theta$ and $q/2p$.

**Theorem 3 (one address per key, without oracles).** Let $p''q^k$ be the largest number of integer points in a translate of the sum of $\mathrm{ball}(R_1+\tilde{R}+\sigma\sqrt{2k|\lambda|})$ and a cube of side $\omega$. With honestly drawn parameters, and otherwise as in Theorem 1, this variant has

```math
|\mathrm{Real}-\mathrm{Ideal}|\le n_W(\mathrm{prf}+\delta_s+\delta_e+\mathsf{L}(\kappa)+2\mathsf{L}(\kappa+n_0)+n_1\mathsf{L}(\kappa+1))+2Qp''+n_C\delta_c+2\,\mathrm{cr}+2n_W^2(\Delta_b/q)^n.
```

*Proof.* Use the same games. The shadows are now $y^{(a)}=\mathbf{a}^{(a)}\cdot\mathbf{s}+e^{(a)}$. Since $[X^{-b}y]=y_b$, each bit of a label selects one block of one shadow, and we write $`\Sigma(\lambda)=\sum\lambda_{ab}y_b^{(a)}`$. The tested value is

```math
\mathsf{Lf}(v)-[\mathbf{r}\cdot\mathbf{w}]-\Sigma(\lambda')+\Sigma(\lambda),
```

plus $`[\mathbf{r}\cdot\mathbf{e}]-[\mathbf{f}_u\cdot\mathbf{s}]`$, plus at most $|\lambda|$ signed blocks of shadow error. If $\lambda'=\lambda$, the shadows cancel and it passes. Otherwise use Markov's inequality and make the samples uniform. Some unseen block $y_b^{(a)}$ has coefficient $\pm 1$, so the displayed value is uniform. We count $E_W$ as holding also if another wallet has the same $\mathbf{b}$ as $W$, which gives the last term. In Game 4, plant $(A,\mathbf{b},\tau)$ for one clue at a time. ∎

One address per key is the setting of Definition 3.1 of Fisch, Liu, Tromer and Wang. The adversary still supplies witnesses, but the only hash in the relation is $H$.

Take Section 4's instance with $\nu=2048$ and 256-bit labels. Then $n_0=4$, so the assumption is taken at no more than five ring samples. [We compute](../../code/delivery/exact-linear-test/instance.py) an address of 5,120 bytes, and $p''\le 2^{-194}$ for the smallest cube. The parameters take 36 kB. They are stored whole, since expanding them from a seed brings back an oracle that the reductions program.

By [the one-run lift](../../12-quantum-proofs.md#the-one-run-lift), Theorem 3 also holds against quantum attackers that make classical calls, with $\mathrm{prf}$, $\mathrm{cr}$ and $\mathsf{L}$ taken against quantum algorithms. Each reduction runs the attacker once and reads only its calls. The other steps, the Markov step among them, hold for every strategy. For Theorem 1 the quantum case is open, since its reductions plant samples at oracle points one query at a time.

## 3. Retrieval from one lying server

A test is only part of retrieval. The server may lie, senders may post anything, and what the wallet found may become known. Fisch, Liu, Tromer and Wang ask for integrity and for a CCA-like notion of privacy with one server (their Appendix E). We leave that question open, and offer a definition, a barrier and a sketch.

Appendix A gives the definition as a game. A *board* lists $N$ entries, each with public data $\mathsf{ad}$ and a ciphertext $c$. A sender may also give servers *evidence* that its entry is well formed. A stateless wallet, one that keeps only its key, knows the board's hash, or *root*, and syncs with the server. The server names a set $U$ of entries to be read whole, which for an honest server are those without valid evidence. The wallet then outputs its payments, or *overflow* if more than a bound $K$ of entries count toward it, or aborts. The adversary may see the result. A wallet that scans the whole board, with the diversified KEM and authenticated encryption, meets this definition in the random-oracle model (Proposition 4).

In the ideal world, a simulator that is not told who owns which address must *aim* each malicious entry at one address or at none. It does so once and for all, when the entry first lies outside a set $U$, and again when it first lies inside one. The entry then counts toward overflow only for that address's owner. Overflow leaks even there. Someone who pays a wallet $K$ times learns whether it had another payment, and $K+1$ payments link two addresses or block a sync.

### Clues without evidence

Clues can be added. Take an honest clue $c$ to an address $a$, take two more, $c'$ and $c''$, to an address $a'$, and post the *mix* $c+c'-c''$. A wallet that owns both addresses computes a sum of three small values, which passes a coarse test. A wallet that owns only one of them computes a random value. [Our own clues behave this way](../../code/delivery/exact-linear-test/mix_toy.py) when no witness is required, so the verdict on a mix says whether two addresses share an owner.

Could a careful wallet hide this, by fetching the entries that pass and discarding the bad ones? Bury one real payment among many mixes. A wallet that owns both addresses and reads few entries will probably miss the payment, and so must abort or report overflow. A wallet that owns one address sees nothing in the mixes. No way of aiming each mix at a single address makes the first wallet overflow and leaves the second alone, whichever address it owns.

Theorem 6, in Appendix B, shows this in a model where ciphertexts add and carry no evidence, and the wallet glimpses every entry and reads a few. A factor $\Lambda$ measures how well the wallet's view of an unread entry separates a payment from a mix, and we estimate $\Lambda=1$ for a bare verdict. If the theorem's other terms are small, a secure wallet of this kind that never aborts on an honest server must be prepared to read about $\sqrt{N/8\Lambda}$ entries whole. For a window of 512 blocks at ten payments per second, $N$ is 384,000. With $\Lambda=1$ that is [220 entries](../../code/delivery/exact-linear-test/mix_bounds.out), or only 0.5 MB, counting 2,272 bytes for a payment and 32 for the hash that our sketch adds. So at this size, without evidence, the theorem rules out reading only 16 entries, the number in our sketch, but not reading a few hundred.

This is a barrier to meeting our definition. The link that a mix exposes is of a kind that the ideal world already allows, for the price of $K+1$ payments. The theorem leaves room for wallets that read enough, abort on an honest server, have one address per key, use ciphertexts that do not add, or take a view so fine that a mix cannot pass for a payment, and for a definition that aims an entry at a set of addresses. It also leaves room for any evidence, which is the way that we take: a clue with a witness names a single address.

### A sketch of a protocol

The ciphertext $c$ has three parts: a ciphertext of the diversified KEM, the encrypted message, and a 32-byte hash of $\lambda$, $h$, $\mathsf{ad}$, the other two parts, the clue and a salt. The salt and the clue's randomness come from the KEM key. The sender recomputes $\alpha$ from the KEM address, and the recipient recomputes the hash. The evidence, which servers keep off the board, is the clue with a zero-knowledge proof of Section 1's relation and of that hash. A sync has four steps.

1. The server names $U$. The wallet checks, against the root, one proof merged from those of all the entries outside $U$.
2. It uploads $\mathbf{s}$, encrypted under fresh session secrets.
3. The server returns each clue's $x$, encrypted and coarsely rounded, with a proof that it computed and rounded correctly. The wallet checks that proof, and only then decrypts these and runs the test.
4. The wallet reads $U$ whole, and fetches $K$ ciphertexts by private information retrieval with checked answers.

The intent is that Theorem 1 turns passes into aims. The secrecy of $\mathbf{s}$ and the delivery of every payment would rest on these proofs, on Module-LWE, and on the assumption of the fetch. Appendix D gives steps 2 and 3 in enough detail to bound their noise and count their bytes.

This is a sketch, and whether it meets the game is open. Theorem 1 does not cover rounded tests or derived clue randomness. A proof would have to extract witnesses beside simulated and merged proofs, for a relation that calls oracles, and [Barbara, Chiesa and Guan](https://eprint.iacr.org/2024/728) show that succinct proofs of oracle calls do not exist in general in the random-oracle model. It would also have to compose the fetch with the rest, and account for the game's chosen randomness, bare syncs and distinct $\mathsf{ad}$. Liveness, several keys and splitting $\mathsf{dk}$ are open as well.

## 4. Numbers

### An instance

We take $n=2048$, a ternary secret, $\sigma=3.19$ and $q=2^{27}$, after a row of category 256 in Table 5.2 of Bossuat et al. The row gives the dimension and the size of the modulus, and we assume that it holds for a power of two and for our split $n=\kappa\nu$. The core-SVP estimate [gives](../../code/delivery/exact-linear-test/block_size.py) block size 853, against 863 for ML-DSA-87. That estimate concerns the primal attack, which uses few samples. Theorem 1 assumes hardness with a great many, where the [Arora–Ge](https://doi.org/10.1007/978-3-642-22006-7_34) and BKW algorithms also apply (see [Albrecht, Player and Scott](https://eprint.iacr.org/2015/046)). With unlimited samples, [we estimate](../../code/delivery/lwe-diversified-addresses/many_samples.py) at least $2^{408}$ operations for coded BKW and $2^{300}$ for any Gröbner-basis form of Arora–Ge, against $2^{249}$ for block size 853. These estimates leave out hybrids with lattice reduction.

The test has $k=32$ and $p=101$, and $\mathbf{u}$, $\mathbf{b}$ and $v$ keep 18, 20 and 8 bits per coefficient. With $\delta_s=\delta_c=2^{-128}$ and $\delta_e=2^{-192}$, [we compute](../../code/delivery/exact-linear-test/instance.py) the following, for every split with $\nu\ge 2k$.

| Quantity | Value |
| --- | --- |
| Clue | 4,640 bytes |
| Address | 5,348 bytes, on top of the KEM's 1,584 |
| Rate at which $\mathsf{Addr}$ gives $\bot$ | about 1% |
| Radius $R_1$ | $0.00795q$ |
| $p_M$ for the smallest cube, form (a) | at most $2^{-165}$ |
| The same in form (b), where $M$ is 55,808 | at most $2^{-151}$ |

The volume term is not the whole bound. Take $n_W=2^{30}$, $D=n_C=2^{40}$, $Q=2^{64}$ and $q_H=2^{128}$. Then $n_W\delta_s$, $n_C\delta_c$ and $q_HD2^{-255}$ are $2^{-98}$, $2^{-88}$ and $2^{-87}$, while $2Qp_M$ is at most $2^{-100}$ in form (a) and $2^{-86}$ in form (b). Apart from the advantages against $F$, $H$ and Module-LWE, the terms sum to less than $2^{-85}$. The advantages against Module-LWE carry the factors $3n_W$ and $n_C$, which the estimates of hardness above do not count. At $\nu=2048$, form (a) takes the assumption at $3q_H$ ring samples, and the reduction of form (b) makes about $2^{28}$ more additions per oracle point.

The protocol sends a rounded $x$, with a fresh uniform dither for each coefficient, and the session's encryption adds noise to it. To size this test, we widen $\omega$ by about one rounding step and four times the bound of Lemma 7 on that noise (Appendix D). This is only a count of volume, since the rounded test is not an admitted set. At ten payments per second the cheapest sessions have noise within $\pm 0.008q$ to $\pm 0.016q$. [A false-pass term](../../code/delivery/exact-linear-test/price.out) of $2p_M\le 2^{-64}$ then takes 11 to 12 bytes per clue, $2^{-80}$ takes 13 to 14, and $2^{-128}$ takes 22 to 24 (with $k=64$, where a clue has 4,672 bytes and an address 5,544). At $2^{-64}$, ten million wallet-years at that load have $2Qp_M\approx 2^{-12}$.

With $\nu=2048$ and BLAKE3 for the hashes, [we estimate](../../code/delivery/exact-linear-test/relation_cost.py) that the relation takes the room of about 1,550 hash calls in a hash-based proof. A little over half are hash calls, and the rest is ring arithmetic, scaled from the check of ML-DSA-87 in Section H of [the page on the product lane](../signing/product-lane-signature-proof.md). Circuits of 1,461 and 2,349 calls there have proofs of 88 and 90 kB, and the first takes [284 ms](../signing/hidden-stock-signatures.md) to prove. So we take 89 kB and 0.3 s for the evidence, which the sender sends to each server.

### A wallet's daily traffic

[Our cost model](../../code/delivery/exact-linear-test/price.py) takes one key, $K=16$ and evidence for every entry. The wallet keeps the schedule of tag lookup: one sync for each window of 512 blocks, one send per day, and headers cached as in Lemma 8 of [that page](private-batch-lookup.md). The headers that it fetches show the server how far behind it is, or that its cache is lost or rolled back. As there, a wallet that is online credits a payment after six hours on average. The ranges cover both forms of Theorem 1, with $2p_M\le 2^{-64}$ or $2^{-80}$, and Appendix D lists the items and the assumptions. A scan serves any number of keys. A full block holds about twelve payments per second, so the last column shows only how costs grow.

| MB per day, by payments per second | 1 | 10 | 100 |
| --- | --- | --- | --- |
| Our sketch | 14 | 36–40 | 210–238 |
| A full scan | 198 | 1,965 | 19,632 |
| Tag lookup | 6.2 | 16.7 | 108 |
| The baseline wallet | 4.7 | 6.1 | 11 |

The last two rows are from Section 8 of [private batch lookup](private-batch-lookup.md). In *tag lookup*, a stateless wallet scans for 8 bytes that payers compute from its address. The *baseline wallet* keeps state, and is our costing of the delivery flow of [Tachyon](../../01-tachyon.md), Zcash's proposed next protocol.

Our 36 to 40 MB becomes 47 to 48 with a false-pass term of $2^{-128}$, or 131 to 156 with eight keys. The weak point is evidence. Proving earns a payer nothing, and if 1% of a day's entries lack a proof, every wallet reads 20 MB more. A flood that fills the free room in blocks with such entries adds about 0.4 GB per day, and with no proofs at all we are back to the scan.

The extra traffic over tag lookup would buy privacy from those who hold an address. Under tag lookup they see every payment to its key. The sketch aims to hide these, until a holder pays 16 fees and watches for overflow with a server's help. A wallet with more than $K$ payments in a window visibly retries, which is outside Proposition 5.

A stateless wallet must also find its own spends. The sketch would look them up as tag lookup does, and inherit two limits from that page's Section 6. A server working with one of the wallet's payers may recognize a spend. And for 12 hours after a payment, a second copy of the wallet may pay the same debt again, against one hour under a scan.

UnifOMR is built, and costs less for its job, which is to find receipts through a server trusted to compute correctly. For $2^{19}$ messages, its authors report a download of about 4 MB, with a 31 MB key kept by the server (their Table 2). [We scale](../../code/delivery/exact-linear-test/price.py) their two parameter sets to 8 and 11 MB per day at our load. For the same number of messages, [Lee and Yeo](https://eprint.iacr.org/2024/1814) report 0.26 MB and a 114 MB key for SophOMR (their Table 8).

## 5. Prior work

Liu and Tromer study malicious clues and clue keys as a means of denial of service, and point out that a proof of honest generation is not enough in general, because the randomness can be skewed (Sections 8.3 and 8.4). Theorem 1 allows any randomness within the norm bounds. [Liu, Sotiraki, Tromer and Wang](https://eprint.iacr.org/2024/510) obtain resistance to denial of service from standard LWE, with no proof from the sender. Their property, *snake-eye resistance*, says that a ciphertext rarely decrypts to the same message under two honest keys. They show that encryption with short secrets, as in our clue, can lack it. Given a witness, Theorem 1 implies it: in Ideal, two wallets both pass one witness only if they issued the same label, which takes equal seeds or a collision of $H$.

In fuzzy message detection, [Beck, Len, Miers and Green](https://eprint.iacr.org/2021/089) already give the adversary an oracle for verdicts, in the chosen-ciphertext form of their Definition 2. They meet that notion in groups, in the random-oracle model (Theorem 11). Liu and Tromer give many unlinkable clue keys under one secret, and discuss clues kept off the ledger (Sections 9.3 and 11). The usual privacy notion does not show the adversary what was retrieved, so the mixes of Section 3 lie outside their model.

Our clue, relation and test have the shape of the approximate projective hash of [Zhang and Yu](https://eprint.iacr.org/2017/838) (Sections 5.1 and 5.2), with the address as projection key. The notion and its first construction from lattices are due to Katz and Vaikuntanathan, whose hash [Benhamouda, Blazy, Ducas and Quach](https://eprint.iacr.org/2017/997) revisit. Theorem 3 adds three known ideas to this shape. It takes as label a hash of the projection key itself, after [Abdalla, Bellare and Neven](https://eprint.iacr.org/2008/440) (Section 4). It makes that key noisy, as [Bettaieb et al.](https://eprint.iacr.org/2021/026) do for codes (Section 3.2). And it reuses the key under verdicts, summing keys by the bits of a label, as [Dodis, Kiltz, Pietrzak and Wichs](https://eprint.iacr.org/2012/059) do (Theorem 4.3 and Section 4.3). [Libert, Paterson and Quaglia](https://eprint.iacr.org/2011/476) treat a nearby notion (Section 5.1).

Up to sign, the quotient is the MAC of [Catalano and Fiore](https://eprint.iacr.org/2015/194) (Section 3) on the message 0. [Chase, Meiklejohn and Zaverucha](https://eprint.iacr.org/2013/516) check a hidden tag with the secret key (Section 4.2). [Lyubashevsky and Masny](https://eprint.iacr.org/2013/092) use a secret field element against shifts, and argue from the adversary's first success (Theorem 4.1, Lemmas 4.3 and 4.4). Low-degree units appear in [Lyubashevsky and Neven](https://eprint.iacr.org/2017/122). [Genise, Micciancio, Peikert and Walter](https://eprint.iacr.org/2020/337) and [Chairattana-Apirom et al.](https://eprint.iacr.org/2026/953) make new samples from a pool by Gaussian sums.

Definitions of private signaling, related to ours, are given by [Madathil et al.](https://eprint.iacr.org/2021/853) in the UC framework, by [Jakkamsetti, Liu and Madathil](https://eprint.iacr.org/2023/572) and, with two servers, by [Chu, Wang and Jia](https://eprint.iacr.org/2025/1056). For work related to Theorem 6, see [Wang et al.](https://eprint.iacr.org/2021/862) (Section 1) and [Checri, Clet, Renard and Sirdey](https://eprint.iacr.org/2026/203).

## Appendix A. The retrieval game

Wallets keep no state, and $\mathsf{ad}$, the message $\mathsf{msg}$ and $c$ have fixed lengths.

1. *Algorithms.* $\mathsf{Addr}(\mathsf{dk},d)$ gives the address of index $d$, or $\bot$. $\mathsf{Send}(\mathsf{addr},\mathsf{ad},\mathsf{msg})$ gives $c$ and evidence $\mathsf{ev}$, which anyone can check with $\mathsf{Val}(\mathsf{ad},c,\mathsf{ev})$. $\mathsf{Dec}(\mathsf{dk},\mathsf{ad},c)$ gives $(d,\mathsf{msg})$ or $\bot$. A board $\mathcal{B}$ is a list of $N$ entries $(\mathsf{ad},c)$ of the right lengths, with distinct $\mathsf{ad}$. The root of any list is a collision-resistant hash of it. $\mathsf{Scan}$ lists the positions that $\mathsf{Dec}$ opens, each with its $(d,\mathsf{msg})$.
2. *The protocol.* The wallet has $\mathsf{dk}$, $N$, a root, a bound $K\le N$ and randomness $\zeta$. The server names a set $U$ of positions (if it is honest, those where $\mathsf{Val}$ rejects), and $V$ is the rest. The wallet aborts or ends with $(U,\mathsf{out})$, where $\mathsf{out}$ is a set or overflow. Message sizes, the wallet's delays and the time at which it releases its result depend only on $(N,|U|,K)$.
3. *The environment* calls New, Issue($W,d$) on new pairs, Chal($i,\mathsf{ad},\mathsf{msg}$) for an honest send to address $i$, and Dec. It can also call Fill($\mathsf{ad}$), which sends a fixed message to index 1 of a throwaway key, redrawn on $\bot$, and Show, which declares that an entry was made by $\mathsf{Send}$ with stated randomness. The game ignores a repeated New, a reference to something unknown, a Chal to $\bot$ or of the wrong size, a false Show, and $K>N$. The environment's adversary runs servers, senders, links and disks, and sees the sizes and times of sync messages. Both get the addresses and each $(c,\mathsf{ev})$, and they talk freely, but Dec answers the environment alone.
4. *Syncs.* The call Sync($W,\mathcal{B},K,\zeta$) takes any list $\mathcal{B}$, and $\zeta$ may be fresh, repeated or chosen. Syncs may be interleaved. The environment gets the result and may pass it on. A *bare* Sync takes any $N$ and root in place of a list, and returns nothing.
5. *The simulator.* Ideal records the owners, and for each entry two aims $a_V,a_U$ and an *opening*, which is what the entry decrypts to. The simulator runs the adversary and the oracles, and makes the addresses and each $(c,\mathsf{ev})$. It is given only $d$ at an Issue, $\mathsf{ad}$ at a Chal or Fill (which look alike), the entry at a Dec, and every Show. At a Sync it is given $\mathcal{B}$ or the root, $N$, $K$, the time, and which sessions agree so far in $W$, $\zeta$, $N$, $K$, root and bytes.
6. *Aims.* A Chal or Show to address $i$ fixes both aims as $i$, and the opening as $(i,\mathsf{msg})$. A Fill, or a Show to an address that was not issued, fixes all three as none. A conflict stops Ideal. Otherwise the simulator sets each field once: the opening at the entry's first Dec or Sync, $a_V$ when the entry first lies in a $V$, and $a_U$ when it first lies in a $U$. An aim is an issued address, none, or the aim of a Chal or Fill with the same $\mathsf{ad}$. An opening to $i$ forces both aims to be $i$.
7. *Results.* The simulator either names $U$ or makes the Sync abort. It may abort when it likes, and must if $\mathcal{B}$ is not a board. Let $m$ count the positions whose aim ($a_V$ on $V$, $a_U$ on $U$) belongs to $W$. If $m>K$, then $\mathsf{out}$ is overflow. Otherwise it lists the positions of $\mathcal{B}$ whose opening belongs to $W$, with those openings. Dec answers from the same openings.

A scheme is *secure* with error $\epsilon$ if every adversary of bounded cost has a simulator under which no environment of bounded cost tells Real from Ideal with advantage above $\epsilon$.

The game does not require liveness or short messages, so a wallet that aborts immediately is secure under it. A scan is secure as well, and it delivers every payment. Let $c$ consist of a ciphertext of [the diversified KEM](diversified-kem.md) under the label $H(\mathsf{ad})$, followed by a one-time authenticated encryption of $\mathsf{msg}$ under that ciphertext's shared key, with $\mathsf{ad}$ as associated data. The scheme produces no evidence, and $\mathsf{Val}=0$. On receiving a list, the wallet aborts unless the list is a board of $N$ entries with the correct root; otherwise it outputs $\mathsf{Scan}$, or overflow if $\mathsf{Scan}$ has more than $K$ entries. Every trial is run to completion, and the result is released after a time that depends only on $N$.

**Proposition 4 (a scan is secure).** Let $\mathrm{ae}$ bound the advantage in telling a one-time authenticated ciphertext from uniform bytes, plus that of forging another under its key, in as many tries as there are trials. In the random-oracle model, the scan is secure with error $2\Lambda_K+n_C\mathrm{ae}+\mathrm{cr}$. Here $\mathrm{cr}$ is the advantage in finding a collision of the root's hash or of $H$, and $n_C$ counts Chals and Fills. The term $\Lambda_K$ is the bound of Theorem 3 of that page, with a wallet and an address for each Fill, one trial for each Dec, $N$ trials for each Sync, and the oracle queries of one $\mathsf{Send}$ for each Show.

*Proof.* Go to game 7 in the proof of that theorem, at a cost of at most $\Lambda_K$. Addresses, challenge ciphertexts and their shared keys are now uniform. A challenge pair is answered by its owner, and any other pair is accepted only if the queries to $G_c$ hold a point that encrypts to it at an address of the wallet. Next make the authenticated part of each Chal and Fill uniform. From here on, the owner of a Chal's entry opens it to the message sent, and its KEM ciphertext is refused beside any other such part or any other $\mathsf{ad}$.

The simulator draws addresses and each $c$ uniformly. For an entry that no call has fixed, it looks for such a point at any issued address $i$, and decrypts with the key that the oracle gives. It sets the opening to $(i,\mathsf{msg})$ if both succeed and to none otherwise, and aims the entry at its opening. In a Sync it runs the wallet's checks on the server's bytes, and a list that passes is $\mathcal{B}$ unless the hash collides. Then $m$ is the size of $\mathsf{Scan}$, and the results agree, with each $i$ reported as its index. A bare Sync needs only the checks, since it returns nothing.

It remains that openings are set once. By Lemma 1 there, a ciphertext has at most one point, and the point fixes the address unless $H$ collides. So a later trial, Chal, Fill or true Show can disagree with an opening in only three ways.

- The point is first queried, or a Chal or Fill gives this ciphertext, after the opening was set by the simulator or by a call. A fresh value of $G_c$, or a uniform string, gives a fixed ciphertext with probability at most $2^{-3400}$. That page's counts of queries, challenges and trials are at most $2^{128}$, and each opening takes a trial or a call, so this is tiny in its sense.
- The point was queried before its address was issued. A point contains the name of its address, so this is the event that stops the game in step 3 of that page's proof.
- A Show states the seed of a Chal or Fill. Its queries then make the event Hit of its step 6 occur.

In that page's notation, the last two have probability at most $(Q_1+D)\nu 2^{-256}$ and $(Q+n_C)m2^{-247}$. All three are terms of $\Lambda_K$, so with the stop of step 3 dropped they cost at most $\Lambda_K$ again. ∎

The game also implies the published notion of privacy, once the syntax is adapted. Read a scheme in Definition 3.1 of Fisch, Liu, Tromer and Wang as follows. Both secret keys are $\mathsf{dk}$, and the public detection key is empty. The clue key is one address, with $\mathsf{dk}$ redrawn on $\bot$ and those calls counted in $\epsilon$. The clue for a payload $\mathsf{x}$, chosen by the adversary, is $\mathsf{Send}(\cdot,\mathsf{x},\mathsf{x})$, with $|\mathsf{ad}|=|\mathsf{msg}|$. The server's first message holds $N$ and the root. The wallet uses fresh randomness, and stays silent if $N$ is below their bound $\bar{k}=K$.

**Proposition 5 (privacy and integrity).** Let a scheme be secure with error $\epsilon$, and read it as above.

(a) The privacy game in that paper's Figure 2 is won with probability at most $1/2+\epsilon$. So is a game of key unlinkability (compare Section 9 of Liu and Tromer), in which the adversary sees two clue keys, plays the server to wallet $b$, sees that wallet's messages but not its results, and guesses $b$.

(b) If $N$ and the root do not come from the server, so that the Sync is not bare, then an output set differs from $\mathsf{Scan}$ of $\mathcal{B}$ with probability at most $\epsilon$, taken at $N$ more Dec calls per Sync.

*Proof.* (a) An environment plays either game with one Chal and bare Syncs. In Ideal, the simulator's inputs do not depend on the hidden bit. (b) An environment compares the output with the answers of Dec. In Ideal, both come from the same openings. ∎

The proposition does not give that definition's completeness or compactness, nor unlinkability once the randomness of the clue keys is revealed.

## Appendix B. The barrier

Suppose that ciphertexts form an abelian group and carry no evidence, so that $\mathsf{ev}$ is empty and $\mathsf{Val}=1$. A mix of $(a,a')$ is $c+c'-c''$, for honest sends of one $\mathsf{ad}$ and $\mathsf{msg}$, with $c$ sent to $a$ and the other two to $a'$.

We model a wallet that gets a glimpse of every entry and reads a few. The *view* of an entry is any randomized function of $(\mathsf{dk},\mathsf{ad},c)$, with fresh randomness for each entry. (Shared randomness counts as part of $\mathsf{dk}$.) A reader $W^{\circ}$ gets $\mathsf{dk}$, every $\mathsf{ad}$ and every view. It reads at most $K'\ge K\ge 1$ ciphertexts adaptively, never aborts, and lists only entries that it has read.

We assume that on the boards in the proof below, with an honest server and fresh randomness, the wallet's result is within distance $\delta$ of that of one such reader, jointly with the keys, oracles and board. This does not follow from the wallet's reading little. We also put two conditions on views.

- *Slack* says that a mix can pass for a payment. For two addresses $a,a'$ of $\mathsf{dk}$, let $P$ and $P'$ be the distributions of the view of a send to $a$ and of a mix, given the keys and oracles. For a factor $\Lambda\ge 0$, we need $\mathbb{E}\max_E(P(E)-\Lambda P'(E))\le\delta_1$, where $E$ ranges over events.
- *Spread* says that someone else's ciphertext hides whatever is added to it. Let $c$ be sent to an address $a'$ of an independent key. A distinguisher is given $\mathsf{dk}$ and $a'$, names $\mathsf{ad}$ and $`c^{*}`$, and may cost as much as a board, its views and $W^{\circ}$. It must tell the view of $`c+c^{*}`$ from that of a Fill with advantage at most $\delta_2$.

Both conditions must hold for every $\mathsf{ad}$ and $\mathsf{msg}$.

**Theorem 6 (reading without evidence).** Let such a scheme be secure with error $\epsilon$, against two Issues, $N$ Chals and Fills, the work of $T$ mixes, and one Sync. Let $\eta$ be the larger of the rates of $\bot$ at indices 1 and 2. If $T\ge 1$ and $T+K\le N\le 2^{|\mathsf{ad}|}$, then

```math
5\epsilon+5\delta+2\eta+\delta_1+2T\delta_2+\frac{\Lambda K'}{T+1}+\frac{2K'T}{N-K}\ge 1.
```

*Proof.* The environment issues addresses $a_1,a_2$ at indices 1 and 2, and quits on $\bot$. It builds a board in order of position, with one $\mathsf{msg}$ throughout and with the position as $\mathsf{ad}$. It puts mixes of $(a_1,a_2)$ on a uniform set $J$ of $T$ positions, Chals to $W$ at uniform other positions, and Fills everywhere else. Then it syncs $W$ once, with an honest server. There are three worlds. In world 0, $W$ owns both addresses and gets one Chal, to $a_1$, at position $`j^{*}`$. In world $i=1,2$, it owns only $a_i$ and gets $K$ Chals. Let $O_i$ be the probability of overflow in Ideal in world $i$.

The simulator's inputs have the same distribution in all three worlds. So do its choice to abort and the numbers $m_1,m_2$ of mixes that it aims at $a_1,a_2$. Overflow in world 0 needs $m_1+m_2\ge 1$. Unless the Sync aborts, $m_i\ge 1$ causes overflow in world $i$. Hence $O_0\le O_1+O_2$.

In world 0, a mix at $`j^{*}`$ would hide among $T+1$ mixes, and $W^{\circ}$ would read it with probability at most $K'/(T+1)$. By slack, it reads the payment there with probability at most $\delta_1+\Lambda K'/(T+1)$. Otherwise it outputs overflow or a set without $`j^{*}`$, and Ideal never outputs such a set. So

```math
O_0\ge 1-2\eta-\delta-\delta_1-\frac{\Lambda K'}{T+1}-\epsilon.
```

In world $i$, each mix is a ciphertext to a foreign address, plus one drawn independently of its randomness. Halt $W^{\circ}$ as soon as it reads a position in $J$. By spread, we can then put Fills on $J$ at a cost of $T\delta_2$. On that board, $W^{\circ}$ touches $J$ with probability at most $K'T/(N-K)$, and Ideal has $m=K$ and does not overflow. Passing between Ideal and $W^{\circ}$ costs $\epsilon+\delta$ on each of the two boards, so

```math
O_i\le 2\epsilon+2\delta+T\delta_2+\frac{K'T}{N-K}.
```

The three inequalities together give the claim. ∎

For $N$ much larger than $K$ and $\Lambda\ge 1$, the last two terms are least near $T=\sqrt{\Lambda N/2}$, where they sum to about $K'\sqrt{8\Lambda/N}$. This is the source of Section 3's figure.

Our clue seems to fit the model when it is put in $c$ without a proof, since $x$ is affine in the clue. [We estimate](../../code/delivery/exact-linear-test/mix_bounds.py) three views at Section 4's instance.

- The bare verdict has $\Lambda=1$ and $`\delta_1<2^{-29}`$, which is an average over $\rho$, and $\delta_2$ is below $2^{-62}$ plus the other terms of Theorem 1.
- Rounding $x$ to seven dithered levels gives $\Lambda=1$ and $\delta_1\lesssim 0.25$ in simulation, with $\delta_2$ from Theorem 1. Counting this $\delta_1$ and $\eta=0.01$ lowers the 220 reads to 161.
- The whole of $x$ shows the extra noise of a mix, and needs $\Lambda\approx 2^{20}$. It escapes the barrier while $N\lesssim 2^{23}K^{\prime 2}$.

## Appendix C. Tails, experiments and Lean

**Tail bounds.** The square $\mathrm{op}(\mathbf{y})^2$ is the largest of $k/2$ quadratic forms in $\mathbf{y}$, one for each conjugate pair of roots of $Z^k+1$. Each has $2L$ nonzero eigenvalues, all equal to $k/2$, where $L=n/k$. Taking $L=2$ bounds $\mathrm{op}'$. If the coefficients $y$ are independent, with $\mathbb{E}e^{ay}\le e^{\sigma_y^2a^2/2}$ for all $a$, then for $l>L$ a Chernoff bound gives

```math
\Pr[\mathrm{op}(\mathbf{y})^2>k\sigma_y^2l]\le\frac{k}{2}e^{L+L\ln(l/L)-l}.
```

Our figures take the errors to be discrete Gaussians, which meet this condition ([Micciancio and Peikert](https://eprint.iacr.org/2011/501), Lemma 2.8). We use $\sigma_y^2=2/3$ for $\mathbf{s}$, and $\Delta_b^2/12$ for $`\mathbf{f}_b-\frac{1}{2}`$, where the half adds $\mathrm{op}(\frac{1}{2},\ldots,\frac{1}{2})=\sqrt{L}/(2\sin(\pi/2k))\approx 82$ to $\rho_b$. We bound $I_M$ by the volume of its set with the cube's side increased by 1.

**Experiments.** [A toy implementation](../../code/delivery/exact-linear-test/toy.py) runs Section 4's instance at full size. Every clue that named an issued pair passed, including clues pushed to the limits of the relation with knowledge of the key. None passed among ten fixed kinds of unissued pair, and when we enlarged $S$ until false passes could be counted, their rate stayed below the volume term $p_0$.

Verdicts went wrong when we deleted $`\mathbf{a}_0`$, any norm bound or the range of $h'$, or left $\mathbf{b}$ or $\beta$ out of the label. At small sizes, deleting the bound on the degree of $h'$ did the same. [Also at small sizes](../../code/delivery/exact-linear-test/toy_mutants.py), allowing values that are not inner pushed false passes above $p_0$, and deleting the dither $\tau$ let the holder of an address recognize clues to it.

**Lean.** [The Lean files](../../lean/delivery/exact-linear-test) prove separate steps of Theorem 1. They cover Lemma 2, the facts about rounding, both cases of the volume term for uniform samples, the leftover hash step for pools sampled in advance, and the Markov step. They also show that a witness for an issued pair passes every admitted set, given the norm bounds, and those hypotheses hold together at rank 1, with the secret and the errors equal to 1. At Section 4's instance the least cube is admitted, and its volume term is below $2^{-144}$ in form (a) and $2^{-123}$ in form (b). These bounds count points in the enclosing box, so they are weaker than the $2^{-165}$ and $2^{-151}$ of Section 4's table, which we compute from the volume of the set itself. The games, the oracles, the Module-LWE steps, the tail bounds and the later results are argued on this page.

## Appendix D. Packed tests and the cost model

This appendix details steps 2 and 3 of the sketch, at Section 4's instance with $\nu=n=2048$. The letters $y$, $z$, $c$, $d$, $D$, $E$, $G$, $S$, $T$, $\beta$ and $\tau$ are local to it.

**Sessions.** The session works in the same ring, modulo the prime $q'=63\cdot 2^{21}+1$, just below $q$. Its secrets are ternary and its errors are those of Section 4, for a [block size](../../code/delivery/exact-linear-test/block_size.py) of 854. A *key* is $y=-az+e+\text{message}$, under a session secret $z$. The *masks* $a$ come from a public seed and are the same for every wallet, so only $y$ is sent, and a session secret serves one $\mathbf{s}$ in one sync.

In blocks, $`[\mathbf{u}\mathbf{s}]=\sum_{j<t}u_j\hat{s}_j`$ with $`\hat{s}_0=s_0`$ and $`\hat{s}_j=Zs_{t-j}`$. Write $`\mathbf{u}-c=\sum_{i<m_0}B_0^i\mathbf{u}^{(i)}`$, for a fixed offset $c$, a base with $B_0^{m_0}=2^{18}$ and digits of size at most $B_0/2$. Then $x=\Delta_vv-\Delta_u[(\mathbf{u}-c)\mathbf{s}]+x_c$, where $x_c$ is the same for all clues and the wallet adds it itself. The wallet sends keys $`y_{ij}`$ for the messages $`\lfloor q'/2^{18}\rfloor B_0^i\hat{s}_j`$. The server packs $t$ clues, numbered $`l<t`$, into one ciphertext:

```math
D_{ij}=\sum_lX^lu_{l,j}^{(i)},\qquad b=\lfloor q'/2^8\rfloor\sum_lX^lv_l-\sum_{i,j}D_{ij}y_{ij},\qquad a=\sum_{i,j}D_{ij}a_{ij}.
```

Block $l$ of $b-az$ is $(q'/q)(x-x_c)$ for clue $l$, plus noise.

A mask is longer than a rounded $b$, so $2^d$ ciphertexts share one, along a tree of secrets of depth $d$. To join two masks $a_0,a_1$, write each as $`a_{\beta}=r_{\beta}+\sum_{i<m_1}GB_1^ia_{\beta i}`$, with digits of size at most $B_1/2$ and $`|r_{\beta}|\le G/2`$. Each level has $2m_1$ masks $`\mu_{\beta i}`$. A secret $z$ has two children $z_0,z_1$, and $`z_{\beta'}`$ has keys at those masks for the messages $GB_1^iz$ if $\beta=\beta'$, and 0 otherwise. The common mask is $`\sum a_{\beta i}\mu_{\beta i}`$. A ciphertext that had mask $`a_{\beta'}`$ and secret $z$ subtracts the same combination of the keys of $`z_{\beta'}`$, and is now under that secret.

No secret is encrypted under itself or an ancestor, so Ring-LWE replaces the keys by uniform ones from the leaves up. This step plants its challenge in the masks, so it treats their expansion from the seed as a random oracle. It is taken once for each of the $2^{d+1}-1$ secrets of every session, with $m_0t$ samples for the root and $2m_1$ for the others. At $m_0=3$ and $d=4$, [that makes](../../code/delivery/exact-linear-test/price.out) 31 secrets with at most 192 samples each, and a factor of $2^{38}$ on the advantage over ten million wallet-years with one key.

The last mask is rounded to multiples of $\Delta_m$. Each coefficient of $b$ is sent as $\bar{b}=\lfloor\ell(b+\tau\bmod q')/q'\rfloor$, one of $\ell$ levels, with dithers $\tau$ uniform modulo $q'$, expanded from a fresh seed that the wallet sends.

**Lemma 7 (session noise).** Let the $N$ clues and the masks be fixed independently of the session's secrets and errors. Let the coefficients of these be independent and meet the condition of Appendix C, with $\sigma_z^2$ and $\sigma^2$. Put

```math
\sigma_{\mathrm{ses}}^2=\frac{n}{4}\Big(m_0t\sigma^2B_0^2+d\,(2m_1\sigma^2B_1^2+\sigma_z^2G^2)+\sigma_z^2\Delta_m^2\Big).
```

For ternary $\mathbf{s}$ and $m_0\le 6$, all $Nk$ coefficients of the noise are at most $`E=T\sigma_{\mathrm{ses}}+n`$ in size, except with probability $2Nke^{-T^2/2}$.

*Proof.* Digits, remainders and rounding errors are functions of the clues and masks alone. So a coefficient of the noise is a fixed linear form in the variables on one path of the tree: the errors of the $m_0t$ first keys, with weights at most $B_0/2$; at each level the errors of $2m_1$ keys, with weights at most $B_1/2$, and the parent secret, with weights at most $G/2$; and the leaf's secret, with weights at most $\Delta_m/2$. Each variable occurs once, so the squares of the parameters add up, and a Chernoff bound gives $2e^{-T^2/2}$. What remains is the scaling. Since $q'\equiv 1\bmod 2^{18}$, the two floors drop $2^{-18}$ and $2^{-8}$. With $m_0\le 6$ the base is at least 8, so the digits give $|\mathbf{u}-c|\le\frac{4}{7}2^{18}$. Since $\mathbf{s}$ is ternary, the first floor costs at most $4n/7$. The second costs less than 1, and rounding to an integer $1/2$, so the total is below $n$. ∎

The bound holds for any clues, so senders may choose them knowing the masks. The server must name $U$ before the upload. We take $T$ for a probability of $2^{-128}$, which is about 14.5. [A run of the packing](../../code/delivery/exact-linear-test/packing.py) at full size decrypts to the right values, with a deviation of 0.6 to 0.9 times $`\sigma_{\mathrm{ses}}`$.

**Proof for step 3.** The digits $`D_{ij}`$, $v$ and $`a_{\beta i}`$ make up a table that depends only on the clues. The server commits to it once per window, using at most 512 rows of a Reed–Solomon code over $`\mathbb{F}_{q'}`$ with rate 1/4. A row holds the digits of consecutive ciphertexts, their number a power of two no smaller than $2^d$, so no tree is split across rows. An additional public proof, a *tie* like those of tag lookup, attests that the table and the rounded masks follow from the clues under the merged proof. Every $b$ is then linear in the table, with the wallet's keys as coefficients.

What is still to be shown is that each $\bar{b}$ is its $b$ rounded, that is, the remainder $b+\tau-\lceil q'\bar{b}/\ell\rceil$ lies in $[0,S)$, with $S$ the smallest multiple of $2^{12}$ that is at least $q'/\ell$. The server commits to the high limb $\lfloor\text{remainder}/2^{12}\rfloor$ of every remainder. That makes the low limb linear in the two commitments. To prove both ranges, the server uses the lookup of [Haböck](https://eprint.iacr.org/2022/1530), with the counts of the small tables in the clear and fewer than $q'$ limbs in each lookup, and it computes the sum of the fractions with GKR, as [Papini and Haböck](https://eprint.iacr.org/2023/1284) do. Challenges live in the extension of degree 6.

This ends in claims about the limbs at a random point. The wallet evaluates $\bar{b}$ and $\tau$ there, and is left with one linear claim about each commitment. On the table, each weight is the product of a factor for the row, which depends only on the random point, and a factor for the place in the row, which the wallet computes from the point and its keys. So one pass over the table gives the combination of rows to be opened. Both claims are opened by committing to the combined rows and recursing, as in the Ligerito of [Novakovic and Angeris](https://eprint.iacr.org/2025/1187). With 192 columns, each tree has error $(5/8)^{192}\approx 2^{-130}$ at the radius of unique decoding. The proximity gap of [Diamond and Gruen](https://eprint.iacr.org/2024/1351) holds up to that radius, and at ten payments per second its terms in the size of the field are below $2^{-134}$. All these checks read only the upload and the reply, so an abort shows nothing about the secrets.

The server may choose between two levels when a remainder falls in the slack $S-q'/\ell$. We therefore widen $\omega$ by $S+2(S-q'/\ell)+4E$, scaled by $q/q'$. This is an average over the dither, under which the rounding error is uniform and independent of the value rounded. A bound for every dither would need $2S+4E$.

**Bytes.** [The model](../../code/delivery/exact-linear-test/wallet_model.py) chooses $m_0$, $m_1$, $B_1$, $d$, $\Delta_m$ and $\ell$ for each load. At ten payments per second it takes $m_0=3$, $m_1=2$ or 3, $d=4$ and 7 to 11 levels.

| Item, at ten payments per second | MB per day | Basis |
| --- | --- | --- |
| Rounded tests | 9.7–12.0 | $k\log_2\ell$ bits per clue |
| Masks | 3.2–3.7 | One ring element for $2^dt$ clues |
| Session keys, uploaded | 4.9–5.8 | $m_0t+2m_1(2^{d+1}-2)$ ring elements |
| Proof of step 3 | 1.9–2.0 | Columns, Merkle paths and sumcheck messages, counted |
| Merged proof and tie | 0.3 | A1, A2 |
| Fetch of 16 entries | 2.7 | A3 |
| Own spends, one send and headers | 13.8 | A4 |

The last three rows, and the server's work, rest on these assumptions.

- **A1.** The clues' proofs merge as wallet proofs do, into a final proof of 52 kB (Section 6.1 of [the hiding IOP](../zero-knowledge/hiding-binary-iop.md)), at 119 ms of one core each (Section G of [the page on hidden standard signatures](../signing/hidden-stock-signatures.md)).
- **A2.** The tie matches the 64 kB of the tie that tag lookup uses for a range.
- **A3.** The fetch is the read of 16 rows with a witness in Section 5 of [abort-safe linear PIR](abort-safe-linear-pir.md), on entries of 2,304 bytes and with its root vouched for by the tie. That witness is a second node, which holds the table and must be honest. It costs the server 16 times that page's fastest read of one row. Its parameters are sized for errors near $2^{-40}$ and block size 386.
- **A4.** To track its own spends, the wallet uses all of tag lookup's daily traffic, minus the 27 bits per payment that go to the tag.
- **A5.** The server's arithmetic runs at [the rates](../../code/delivery/exact-linear-test/kernels_time.out) that [four kernels](../../code/delivery/exact-linear-test/kernels.c) reach on one core of a Xeon 8488C, with eight wallets served in one pass over the table, and the lookup takes 30 products in the extension for each coefficient.

Like the private reads of tag lookup, the fetch and the tracking of the wallet's own spends rest on key-dependent Ring-LWE, as used by [Sabhnani and Wu](https://eprint.iacr.org/2026/1816).

On these inputs a server, which nobody pays, spends about 14 core-seconds per wallet per day at ten payments per second. It takes in 81 GB of evidence per day, stores 1.5 TB of clues per year, and holds 48 GB of table and code for each open window. Merging proofs takes 1.2 cores, and hashing the clues inside the tie a seventh of one. Encoding and hashing the table add about a minute of one core per window.

The model leaves out two costs. One is the rest of the tie, which covers the digits, the link to the table's commitment, and about 1.2 million ring products per window for the masks. The other is the wallet's computation. In each window it includes 6,000 ring products to decrypt, and the evaluation of 12 million coefficients and their dithers at a point of the extension.
