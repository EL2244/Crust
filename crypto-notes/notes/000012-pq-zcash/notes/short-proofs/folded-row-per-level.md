# Shorter recursive proofs, by committing one word per symbol

Our [recursive design](../systems/recursive-design.md) replaces the curve-based proofs of [Tachyon](../../01-tachyon.md) with hash-based proofs that anyone can merge. In its 81 kB variant, a wallet uploads a mergeable proof of 81 kB, and a block carries a final proof of 60 kB. How much of that can we save by committing to less?

The proofs follow Ligerito, by [Novakovic and Angeris](https://eprint.iacr.org/2025/1187). The prover commits to a table whose rows are Reed–Solomon codewords over 64-bit words. The verifier's challenges *fold* the rows into one random combination. That row is too long to send, so the prover cuts it into a new table and commits to it as the next *level*. But the challenges have 192 bits, so each symbol of the folded row takes three words.

We hand down a slightly longer row whose symbols are single words (step H). In the uploaded proof, the second table shrinks from 47,616 words to 17,920. We also shorten the test of the last level (step L). With the same compact encoding before and after, the two steps take the upload from 79.5 to 70.0 kB and the block proof from 57.4 to 48.8 kB, and the result takes about 2% longer to prove than the original variant. The soundness theorems cover one proof against classical attackers. Extracting witnesses through the recursion remains [an assumption](../../07-recursion.md).

## The idea

Let $K$ be the field of 64-bit words, and $F=K[\mathsf{y}]$ its cubic extension. Read the folded row as a polynomial $f$ over $F$, with $k$ coefficients. It is really three polynomials over $K$, since $f=f_0+\mathsf{y}f_1+\mathsf{y}^2f_2$. The verifier can learn the values of all three at any point $x\in K$ of the code, by opening a column of the table and folding it.

Suppose that all the verifier wants from $f$ is its value at the point $\mathsf{y}$. Replace the constant $\mathsf{y}$ by the variable:

```math
G=f_0+Xf_1+X^2f_2.
```

Then $G(\mathsf{y})=f(\mathsf{y})$. Yet $G$ has only $k+2$ coefficients, each a single word, and an opened column still gives $G(x)$. So the prover can commit to $G$ in place of $f$. The same works at any point $\zeta\in F$ outside $K$, because each of $1,\mathsf{y},\mathsf{y}^2$ is the value at $\zeta$ of some polynomial over $K$ of degree at most 2. Those three polynomials become the multipliers.

A cheater's $f_a$ need not be polynomials, however, and their errors might cancel in this combination. So we add to each multiplier a random multiple of the minimal polynomial of $\zeta$, which leaves $G(\zeta)$ alone. The factor is a random cubic, whose values at any four points of the code are independent. Errors at four given points then all cancel with probability only $2^{-256}$, and $G$ has just $k+6$ coefficients.

This is the idea of our [polynomial-multiplier test](reed-solomon-polynomial-multipliers.md), and it has the same catch. It shows only that the $f_a$ are *fractions*, with a denominator of low degree. Five values of each $f_a$, sent beforehand at random points, single out at most one triple of such fractions.

Finally, the verifier holds a general linear claim on $f$, rather than a claimed value. A few rounds of sumcheck bridge the gap. They fold $f$ to a row $h$ that is short enough to send, and the verifier checks $h$ against $G$ at a random $\zeta$. Since $h$ is a polynomial, this check also exposes a fraction that is not one.

## 1. Step H: handing down one row

Step H adapts Theorem 4 of [our general construction](multilevel-reed-solomon-rows.md) to [the recursive design's proof format](../recursion/self-verifying-proof-format.md), which we call *the format*. We keep the format's notation, except that $G$ and L1 to L3 have meanings of their own here.

### Setting

The fields have $Q=2^{64}$ and $q=2^{192}$ elements. An element of $F$ is three words in the basis $\theta=(1,\mathsf{y},\mathsf{y}^2)$, and $\tau$ takes word 0. Points outside $K$ come from $F^{\circ}$, the $2^{191}$ elements whose word 2 has trace 1. We draw that word as $`x^2+x+\beta_{63}`$, for a uniform word $x$ and a constant $`\beta_{63}`$ of trace 1, so no draw is rejected. For $\zeta\notin K$, let $`m_{\zeta}`$ be its minimal polynomial over $K$, and let $`[v]\in K[Y]_{<3}`$ be the polynomial with $`[v]\,(\zeta)=v`$.

A vector $f$ is read as the polynomial $\hat{f}=\sum_pf[p]X_p$, in a basis with $\deg X_p=p$. Fix a power of two $\mu$ that divides $k$, and put $`\sigma=X_{\mu}`$, the format's $`\sigma_{\log_2\mu}`$. The basis has $`X_{u+\mu j}=X_u\cdot X_j(\sigma)`$ for $`u<\mu`$. So a polynomial splits as $`P=\sum_{u<\mu}X_u\,P^{(u)}(\sigma)`$, where each *component* $P^{(u)}$ takes every $\mu$-th coefficient. A fraction splits likewise, into fractions.

A *sum round* is a round of sumcheck of degree 2. It folds one bit of the index, and rounds on the low bits with challenges $\theta'$ combine the components with weights $\mathrm{eq}(\theta',u)$. The value of this fold at $\zeta$ is the linear form

```math
\Phi(P)=\sum_{u<\mu}\mathrm{eq}(\theta',u)\,P^{(u)}(\zeta),\qquad\text{which obeys}\quad\Phi(\Delta(\sigma)P)=\Delta(\zeta)\,\Phi(P)\qquad(1)
```

for every polynomial $\Delta$. So $\sigma$ now plays the part that $X$ had in the example.

### The step

Take a level with $n$ points whose rows have just been folded. The verifier holds a claim $c=\langle\mathsf{W},f\rangle$ on the row $f=\sum_a\theta_af_a\in F^k$, and can query the folded oracle $V=\sum_a\theta_aV_a$. Below, a dot is a sum over the three words $a$. Fix a length $N\ge k+3\mu+3$ for the new row.

**H1.** With the last challenge of the row fold, which at level 0 of a masked proof is $\lambda_3$, draw $\chi_1,\ldots,\chi_5\in F^{\circ}$. Run $\log_2\mu$ sum rounds on the low bits of the position, drawing $\theta'$ and rejecting the challenges 0 and 1. With the first round's message, the prover sends the values $`\pi_{a,j}=\hat{f}_a(\chi_j)`$.

**H2.** The prover sends the resulting fold $h\in F^{k/\mu}$. Draw $\zeta\in F^{\circ}$ and $Z_0,\ldots,Z_3\in F$. With $`m=m_{\zeta}(\sigma)`$, these define

```math
z_a=\sum_{l<4}\tau(Z_l\theta_a)X_l,\qquad\psi_a=[\theta_a]\,(\sigma)+mz_a,\qquad G=\psi\cdot\hat{f}\in K[X]_{<N}.
```

The $z_a$ are uniform in $`K[X]_{<4}`$. By (1), $\Phi(G)=\Phi(\hat{f})=\hat{h}(\zeta)$.

**H3.** The prover sends $G$ in the clear, or commits to it as the $2^{\kappa}$ rows $`(G[i+2^{\kappa}p])_p`$, each of length $N/2^{\kappa}$. A committed oracle may lie near several tables, so a further message *names* $G$, that is, singles out at most one candidate. This message is the value of $G$ at a uniform point of $F$, or the response $g$ of the polynomial-multiplier test, or that of L1 below.

The verifier then draws $t$ query points $\omega_j$ of the old level, and $\gamma\in F$. It adds to $c$, with factors $\gamma,\gamma^2,\ldots$, the value at the random point if there is one, the five $\psi(\chi_j)\cdot\pi_j$, the $t$ values $(\psi\cdot V)(\omega_j)$, and $\hat{h}(\zeta)$. Each is the claimed value of a linear form in $G$, and the new $\mathsf{W}$ is the same combination of those forms.

The sum still contains the claim $c=\langle\mathsf{W}',h\rangle$ that H1 left, with $\mathsf{W}'$ the folded weights. The verifier cannot check it on the spot, because the weights of the first level, level 0, depend on the circuit, which it never reads. The prover supplies two evaluations that depend on the circuit, called *hints*, and these are accumulated and checked later. One hint is the circuit's share of the weights, at a single point $\mathsf{o}$.

So the claim on $h$ *rides* along. The next sum rounds treat it as a product of two public tables until its bits are used up, and as a constant term $\Lambda$ after that. The point $\mathsf{o}$ is $\theta'$ followed by the challenges that fold those bits.

### Soundness

We argue round by round. Some of each round's challenges are *bad*, and their share is the *density* of the bad set. A polynomial *fits* an oracle at the points where they agree.

Fix a threshold $A\le n$. Say that $`G\in K[X]_{<N}`$ *survives* if $G(\chi_j)=\psi(\chi_j)\cdot\pi_j$ for all $j$, and $G$ fits $\psi\cdot V$ on at least $A$ points. It is *valid* if also $\Phi(G)=\hat{h}(\zeta)$, and $c$ equals $\langle\mathsf{W}',h\rangle$ plus any riders from earlier levels. Johnson's bound on the number of sets of $a$ points, of which any two share fewer than $d$, is

```math
\mathcal{J}(a,d)=\Big\lfloor\frac{n(a-d+1)}{a^2-n(d-1)}\Big\rfloor.
```

**Theorem H (one word per symbol).** Fix any oracle $V$ and any claim. Let $\varepsilon>0$ and $\eta=(N+9\mu+12)/|F^{\circ}|$, and let an integer $j_1$ satisfy

```math
\binom{n}{4}q\le\binom{j_1+1}{4}Q^4,\qquad A\ge\max(N,k+2j_1),\qquad(A-j_1)^2>nN.
```

There are bad sets of density at most

```math
\eta^5\Big(\big(q\,\mathcal{J}(A-j_1,N+1)\big)^2+\mathcal{J}(A,N)^4/\varepsilon^5\Big)
```

at $\chi$, at most $2/q$ in each sum round, and at most $2\varepsilon+(N/\mu+23)/|F^{\circ}|$ at $(\zeta,Z)$. Outside them, a valid $G$ yields a row $f\in F^k$ that meets the claim, and fits $V$ on at least $A-j_1$ of the points where $G$ fits $\psi\cdot V$.

The price is a slightly higher threshold, since the Johnson bound is taken at length $N$ rather than $k$. Our upload has $n=458{,}752$, $k=15{,}872$, $\mu=512$ and $N=17{,}920$, with $A=91{,}459$ and $j_1=8$. A query is then worth $\log_2(n/A)=2.33$ bits, against 2.43 at $\sqrt{nk}$.

*Proof.* We show that the values $\pi$ leave one candidate, that every survivor comes from it, and that it is a row that meets the claim. Put $k_1=N-3$.

*One candidate.* Let $\mathrm{Fr}$ be the set of triples $P/(Dm')$ with $P=Dm'V$ on $A-j_1$ points. Here $P/D\in K(X)^3$ is in lowest terms, $\deg D\le 2$, $`\deg P<k_1+2`$, and $`m'=m_{\zeta'}(\sigma)`$ for any $\zeta'\in F^{\circ}$. By cross-multiplying, two members with the same $\zeta'$ share at most $N$ points, so there are at most $`q\,\mathcal{J}(A-j_1,N+1)`$ members. The cross difference of any two has degree below $\eta|F^{\circ}|$. So, outside the first term at $\chi$, at most one member $`\varphi^{*}`$ takes the values $\pi_j$ at all the $\chi_j$. If none does, read every inequality with $`\varphi^{*}`$ below as true. At most 15 values of $\zeta$ have some $m(\chi_j)=0$, and we call them bad.

*Other fractions are light.* For a fixed $`\varphi\ne\varphi^{*}`$ in $K(X)^3$, we claim that $\psi\cdot\varphi$ survives with probability at most $1/q$ over $z$. Write $m\varphi=P/D$ in lowest terms, and put $d=\max(\deg D,\deg P-k_1+1)$. That $\psi\cdot\varphi$ lies in $`K[X]_{<N}`$ is an affine condition on $z$. Its linear part says that $D$ divides $z\cdot P$, if we read both as binary forms, with $D$ of degree $d$. If $d\ge 3$, then over the algebraic closure $z\mapsto z\cdot P$ is onto modulo a cubic factor of $D$. So the condition has rank at least 3, also over $K$, and holds with probability at most $Q^{-3}=1/q$.

Let $d\le 2$. Take a point $x$ of the code where $P\ne DmV$. If $D(x)\ne 0$, a fit at $x$ fixes the value of a nonzero linear form in $z(x)$. If $D(x)=0$, so does the condition that $\psi\cdot P$ vanish at $x$, which survival forces. These events, at most one for each of the $n$ points, are 4-wise independent, so by the choice of $j_1$, more than $j_1$ of them occur with probability at most $1/q$. That settles the claim unless $\varphi\in\mathrm{Fr}$. Such a $\varphi$ has no pole at any $\chi_j$ and misses some $\pi_j$. As $z(\chi_j)$ is uniform in $F^3$, the equation there holds with probability $1/q$.

*Counting the survivors.* A cheater picks $G$ after seeing $z$, and need not follow any fixed $\varphi$. Take pairs $(z,G)$ where $`G\in K[X]_{<N}`$ fits $\psi\cdot V$ on $A$ points. Let $`\mathcal{X}_{\zeta}`$ count the 4-tuples of pairs whose determinant, with rows $(\psi,G)$, is nonzero and vanishes at all $\chi_j$. Its mean over $\chi$ is at most $(Q^{12}\mathcal{J}(A,N))^4\eta^5$. Call $\zeta$ bad if $`\mathcal{X}_{\zeta}\ge(Q^{12}\varepsilon)^4`$. By Markov's inequality twice, such $\zeta$ have density at most $\varepsilon$, outside the second term at $\chi$.

Suppose that a share above $\varepsilon+1/q$ of the $z$ have a survivor other than $`\psi\cdot\varphi^{*}`$, and fix one for each. Choose three of these in turn, with $\psi$ independent over $K(X)$. Each choice excludes a proper subspace, which holds a share of at most $Q^{-4}$. The three survivors are $\psi\cdot\varphi$ for one $`\varphi\ne\varphi^{*}`$. As the fourth, take any $z$ whose survivor is not $\psi\cdot\varphi$, which by the claim above excludes a share of at most $1/q$. The determinant is then nonzero, and it vanishes at each $\chi_j$, where $(\pi_j,-1)$ is in the kernel. Each of the four choices leaves a share above $\varepsilon$ of the $Q^{12}$ values of $z$, so $\zeta$ is bad. Hence, for a good $\zeta$ and outside a share $\varepsilon+1/q$ of the $z$, only $`G=\psi\cdot\varphi^{*}`$ can survive.

*The candidate meets the claim.* Let $`f^{*}=\theta\cdot\varphi^{*}`$, and let $`h^{*}\in F(Y)`$ be the fold of its components by $\theta'$. Some nonzero $\Delta\in K[Y]$ of degree at most 5 makes $`\Delta(\sigma)\varphi^{*}`$ polynomial: take $`m_{\zeta'}`$ times the characteristic polynomial of $\sigma$ modulo $D$. By (1), $`\Delta(\zeta)\Phi(G)=(\Delta h^{*})(\zeta)`$. So if $G$ is valid, $\zeta$ is a root of $`\Delta(\hat{h}-h^{*})`$, a polynomial of degree below $N/\mu+6$. If it is nonzero we call its roots bad, which leaves $`\hat{h}=h^{*}`$.

If $`f^{*}\notin F[X]_{<k}`$, its components are not all zero modulo $`F[Y]_{<k/\mu}`$, and each sum round folds them to zero for at most one challenge. Outside these challenges, then, $`f^{*}`$ is a row. If it is one, a false claim about it stays false outside two challenges per round. The values $\pi$ decide which case holds before the first sum challenge, so no round has more than two bad challenges. Finally, outside a further share $1/q$ of the $z$, the 4-wise independence above shows that $`f^{*}`$ fits $V$ on all but $j_1$ of the points where $G$ fits. Since $A\ge k+2j_1$, unique decoding on those points finds it. ∎

## 2. Step L: a last level with one response

The format's last level sends two long polynomials. The response $g$ tests that the rows are near the code, and names their table. Then step P1 folds the table to a short row $h$, and sends $g_2$ to tie $h$ to the oracle, much as $G$ does above. Step L drops $g$. A few dozen values name the table, and the test of proximity moves into $g_2$, as a multiple of $`m=m_{\zeta}(\sigma)`$, which the check of $h$ cannot see.

In this section $n$, $k$, $\mu$ and $A$ belong to the last level. Its oracle has $w$ rows $U_i$ over $K$, honestly the values of polynomials $`\hat{f}_i`$, and a dot now sums over $i$. Put $\delta=3\mu$, and let $d=k+\delta-1$ be the length of $g_2$.

We need two facts about P1. The honest $`\hat{g}_2`$ takes the values $E=R'\cdot U$, for public $`R'_i\in K[X]_{<\delta}`$; the format writes $E$ as $e_0+e_1Y+e_2Y^2$. And the check of P1 compares $\hat{h}(\zeta)$ with a linear form in $`\hat{g}_2`$. That form obeys the same rule (1) as $\Phi$, and maps $R'\cdot\hat{f}$ to the value at $\zeta$ of the fold of the table $f$.

**L1** replaces $g$ and its challenges. Draw $(\xi_j,\alpha_j)\in F^2$ for $`j<\ell`$. The prover sends $`v_j=\sum_i\alpha_j^i\hat{f}_i(\xi_j)`$.

**L2** is P1, with $\gamma_j\in F$ for $`j<\ell`$ drawn beside $\zeta$. They define the quotient

```math
R(x)=\sum_j\gamma_j\,\frac{\sum_i\alpha_j^iU_i(x)-v_j}{x-\xi_j}.
```

The prover's $`\hat{g}_2`$ now takes the values $`E+m\,\tau(R)`$, and we say that it *agrees* at the points where it does. For honest rows $R$ is a polynomial of degree below $k-1$, so $g_2$ has the same length and passes the same check as before.

**L3** replaces the queries of P2. Draw points $\omega_s$, and reject if one equals some $\xi_j$. Sumcheck needs claims that are linear over $F$, which $\tau$ is not, so the prover supplies the missing words. It sends $\varrho_s\in K^2$, honestly words 1 and 2 of $(mR)(\omega_s)$. Then draw $\gamma$, whose powers merge the claims

```math
\hat{g}_2+E+\varrho_{s,1}\mathsf{y}+\varrho_{s,2}\mathsf{y}^2=mR\quad\text{at }\omega_s.
```

The final sumcheck P3 follows, with its sums on $i$ and $p''$ sharing their rounds.

The test is a relative of our [projected-quotient test](projected-quotient-testing.md), and its threshold can lie far below the Johnson bound. Our upload has $A=488$ at $k=280$ and $n=131{,}072$, where $\sqrt{nk}$ is about 6,060. Its $\ell=37$ values take 888 bytes. On the same table the polynomial-multiplier test needs $r=66$, and $g$ takes $k+r=346$ words, or 2,768 bytes.

**Theorem L (one response).** Fix any rows $U$, an integer $r\ge 0$ with $A>d+r$, and $\varepsilon>0$. Let $\zeta$ be uniform among the elements whose word 2 is nonzero, and put $\mathsf{b}(\nu)=\binom{n}{d+\nu}/\binom{A-\nu}{d}$. Outside a bad set at L1 of density at most

```math
\Big(\frac{d+\delta+2r+w}{q}\Big)^{\ell}\Big(\frac{Q}{(Q-1)\varepsilon}\sum_{\nu=1}^{r+1}\mathsf{b}(\nu)\Big)^2,
```

each $v$ names at most one table $f$, with the following property. Outside a bad set at L2's draw of $\zeta$ and the $\gamma_j$, of density at most

```math
\mathsf{b}(r+1)Q^{-r-1}+\varepsilon+\frac{k/\mu+2r+2\delta}{q-Q^2},
```

if $g_2$ passes the check of P1 and agrees on $A$ points, then $f$ exists and $h$ is its fold.

*Proof.* We use steps (a) to (c) in section 3 of [naming rows by a random modulus](random-modulus-rows.md), with our $K$, $R'$ and $v$ as their $B$, $a$ and $y$. For their ring take $\mathcal{R}=F^{\ell}$, where $X$ acts as $`(\xi_j)_j`$, and put $`\psi_i=(\alpha_j^i)_j`$. Those steps need only three facts. First, $x-X$ is a unit at every point, once we delete the $\xi_j$ from the domain. Second, $u\mapsto\tau(\sum\gamma_ju_j)$ is a uniform $K$-linear form on $\mathcal{R}$. Third, for a nonzero $P\in K[X]^w$ of degree at most $d+\delta+2r$, the coordinates of $\psi\cdot P$ vanish independently, each with probability at most $(d+\delta+2r+w)/q$.

Here is what they give. For a set $S$ of $d+j$ points and $`D\in K[X]_{<j}`$, let $P_D$ interpolate $DmU$ on $S$. The *cost* of $S$ is the rank of $D\mapsto\psi\cdot P_D-Dmv$. Outside the bad set at L1, $v$ names at most one tuple of fractions $`\varphi^{*}`$. Outside the first two terms at L2, any $A$ points on which a response agrees have cost at most $r$, and every nonzero $D$ in their kernel has $`P_D/(Dm)=\varphi^{*}`$. Such a $D$ exists, as $A-d>r$.

Write $`\varphi^{*}=P_0/D_0`$ in lowest terms. Let $\Gamma$ generate the annihilator of $\psi\cdot P_0-D_0v$ in $K[X]$; it has no root in the domain. Put $`(D^{*},P^{*})=\Gamma(D_0,P_0)`$ and $`p=\max(\deg D^{*},\deg P^{*}-k+1)`$. A kernel vector with fraction $`\varphi^{*}`$ has $`(Dm,P_D)=\beta(D^{*},P^{*})`$, where $`\deg\beta<j+\delta-p`$. Step (c) takes $`\varphi^{*}`$ from a set with $j\le r+1$, so $p\le r+\delta$.

The $m$ of nonconjugate $\zeta$ are coprime, and their factors have degree at least 3. So outside $p$ values of $\zeta$, $m$ is prime to $`D^{*}`$, and divides $\beta$. Also $\beta$ vanishes on the set $T$ of points of $S$ where $`D^{*}U\ne P^{*}`$. For $A$ agreeing points, counting the possible $\beta$ gives $r\ge\text{cost}\ge p+|T|$. So $`D^{*}U=P^{*}`$ on more than $d+p$ of them.

At those points $`D^{*}(x)(x-X)^{-1}(\psi\cdot U(x)-v)`$ is a polynomial $\Xi(x)$ over $\mathcal{R}$, of degree at most $k+p-2$. Hence

```math
D^{*}\hat{g}_2=R'\cdot P^{*}+m\,\tau\Big(\sum_j\gamma_j\Xi_j\Big),
```

and this is an identity, since every term has degree below $d+p$. Let $\Delta$ be the characteristic polynomial of $\sigma$ modulo $`D^{*}`$, and $`h^{*}`$ the fold of $`\varphi^{*}`$. Multiply by $`\Delta(\sigma)/D^{*}`$ and apply the form of P1. By (1), $\zeta$ is a root of $`\Delta(\hat{h}-h^{*})`$, which has degree below $k/\mu+p$. Outside that many further values of $\zeta$, then, $`\hat{h}=h^{*}`$.

Let $f$ hold the polynomial parts of the components of $`\varphi^{*}`$, cut to degree below $k/\mu$. This map is linear and fixes $\hat{h}$, so $h$ is the fold of $f$. An extractor that has seen $g_2$ finds $f$ from any kernel vector on $A$ agreeing points. ∎

## 3. The whole proof

The format's *front* commits to the witness as level 0, and reduces the circuit to one linear claim on it. We keep it, and replace what follows by one of three *tails*.

- **HA** is step H and then the format's own last level (steps O and P1 to P3), with the polynomial-multiplier test on $w=2^{\kappa}$ rows.
- **HL** is step H and then step L.
- **HH** is step H, with $G$ named by a value, then the row fold of the new table, and step H again. The second $G$ is sent in the clear, and sum rounds on all its index bits end the proof.

A row fold before step H still needs *correlated agreement*: outside a few challenges, a row that fits the folded oracle on enough points is the fold of a table that fits there. [Our page on the coding step](self-verifying-proof-coding.md) states this as Fact M, and compares the bounds for it.

**Theorem 1′ (one proof).** Fix a circuit, a statement and a tail whose levels meet the hypotheses of Theorem H, Theorem L or the polynomial-multiplier test, whichever they use. For HA, let the last level also have $A\ge k+3\mu-1+r$, where $r$ is the degree of the test's multipliers. At a level $l$ that ends in step H, let Fact M hold at the threshold $`\mathsf{a}_l=A-j_1`$, and take the list of nearby tables at that threshold too. Then the conclusion of the format's Theorem 1 holds: an extractor maps each accepted transcript with true hints and no bad challenge to a table that satisfies the circuit. The densities are those of that theorem's proof, of Fact M and of Theorems H and L, with $((A-1)/n)^t$ for the query points. In H3, $\gamma$ has density $(t+7)/q$ for each candidate table, and naming one of $\mathcal{J}$ tables by a value has density $\binom{\mathcal{J}}{2}N/q$. In L3, $\gamma$ has density $t/q$. Densities add where challenges are drawn together.

*Proof.* The row $f$ of Theorem H is valid in the format's sense: it meets the claim and fits the folded oracle on $`\mathsf{a}_l`$ points. So the format's arguments stand for level 0, and for the second row fold of HH, whose rows lie over $K$. It remains to show that acceptance makes $G$ valid.

Before the queries of H3, at most one $G$ is named: by its value, outside $\binom{\mathcal{J}}{2}N$ challenges for a list of $\mathcal{J}$ tables; by $g$; by Theorem L; or by being sent. Suppose that it is invalid. If it fits fewer than $A$ points, call the queries bad when all land among them. Outside that event, some equation of H3 is false, or else the rider is, whose factor is 1. So the *defect*, the difference between the two sides of the new claim, is a nonzero polynomial in $\gamma$ of degree at most $t+7$. The same holds for the other tables of a list, which have the wrong value.

With true hints the riders are fixed tables. So the later rounds are ordinary sumcheck of degree 2, in which a constant $\Lambda$ passes a challenge $y$ as $y\Lambda$, and the last check tests the end value. For HA, apply the polynomial-multiplier test as the format does, with the row weights $`y'_i=\mathrm{eq}(\vartheta,i)`$ for the challenges $\vartheta$ of the row fold.

For HL, if the named $G$ is invalid or none is named, then by Theorem L either the claim on $h$ is false, or $g_2$ fails its check or agrees on fewer than $A$ points. The queries of L3 are bad if they all land in so small a set. Now $h$, $g_2$, the columns and $\varrho$ fix the defect as a polynomial in the $\gamma$ of L3, and word 0 of its term $s$ is the test at $\omega_s$. Whenever that polynomial is nonzero we call its roots bad, at density $t/q$. So acceptance with no bad challenge makes $\varrho$ true and $G$ valid.

The extractor reads $g$, $g_2$ or the clear $G$, and works back to level 0, decoding $j_1$ errors at each step H. ∎

The format's Proposition 1, on the extractor's time, carries over with columns of $2^{\kappa}$ words below level 0. Its terms for the last level remain only in HA, and two terms are new. Each step H adds at most $n(3N+40)+8(k+2j_1)^2$ products and quotients in $K$, to find the points where $G$ fits and to decode on $k+2j_1$ of them. Step L takes fewer than $2^{31}$ at our sizes, to find the agreeing points and a kernel vector on $A$ of them. [We compute](../../code/short-proofs/folded-row-per-level/checks/extractor_time.out) a total below $2^{44}$ for the wide shape Big of section 4, and below $2^{38}$ for the other shapes.

### Hashing and circuits

Each challenge is read from the hash step that absorbs the message before it, as in section 6 of the format. So every try costs the prover a hash query, including each $\varrho$ that it tries. Only the draws of query points have *grinding*, a proof of work that lowers their density further.

The format's Theorems 2 to 4, on accumulating hints, on hashing and on graphs of proofs, carry over, since they allow any point $\mathsf{o}$. The longest draw is that of L1, with $6\ell\le 240$ words, so counters stay below 32 as Theorem 3 asks. The hash key also binds the first level's length $k_0$, the values of $\mu$ and $\ell$, the tail, and the constants 5 and 4 of step H.

The format's Theorem 4 assumes correct circuits, as Hypothesis (F), and here that is a hypothesis about the changed circuits. They take more advice, each piece forced by one constraint: the coordinates of $\mathsf{y}$, $\mathsf{y}^2$ and $\zeta^3$ in the basis $1,\zeta,\zeta^2$, the inverses that enforce the rejections of H1 and L3, and the words of a product. The $\varrho_s$ are a message of the proof. The compact encoding of section 4 leaves them out, and its decoder recomputes them before the verifier runs.

### Hiding

Theorem 6 of [our analysis of hiding](../zero-knowledge/proof-cycle-node-hiding.md) treats the whole masked fold of level 0 as if it were sent. Everything new here ($\pi$, $h$, $G$, $v$, $g_2$, $\varrho$ and the lower trees) is a function of that row, its weights and the challenges. So Proposition 7, Corollary 10 and Theorems 9 and 11 to 13 there hold for HA and HL, under their own assumptions on the circuits and the prover's randomness, provided that level 0 folds 64 rows, as in that analysis, and has $t_0\le 63$ queries. Their bounds are taken at our number $n_0$ of columns. The same argument serves HH on Johnson folds, whose level 0 also folds 64 rows and has 49 queries. On cube-root folds the front is that of the 128 kB variant, to which Proposition B of [the coding step](self-verifying-proof-coding.md) carries these results. Our masked shapes have 50 or 51 rows in place of 52, which changes nothing in these proofs (section 2 of [the page on encodings](proof-codecs-split-merge.md)).

The prover has new reasons to stop an attempt, and all depend only on challenges. For uniform challenges, a 0 or 1 in H1 has probability at most $20/q$ per level, since $\mu\le 2^{10}$. Our prover stops at these values in the tail's other sumcheck rounds too, at $2/q$ each. The prover finds the quotient of L2 from its values at up to $2^{10}$ points of $K$, and stops if some $\xi_j$ is one of them or a query point. With $\ell\le 40$, that has probability below $40\cdot(2^{10}+t)/q<2^{-176}$. The compact encoding solves for one word of each column at the last level, and fails if that word's weight is zero, with probability about $t2^{-64}$, or $t2^{-63}$ for the two words of HA. The prover also stops if a proof to be sent out overruns its padded length, which for one proof happens in all of eight attempts with probability below $2^{-51}$.

Corollary 10 pays for the probability $P_b$ that an intermediate proof fails. Such proofs are passed on unencoded, so padding adds nothing to it. Theorem 11(d), for seeded provers with salted retries such as ours and a secret string that may repeat, also counts in $P_b$ an overrun of a block proof's first attempt. Its bound then says nothing after [about 85 block proofs](../../code/short-proofs/proof-codecs-split-merge/limits.out) with HL, 220 with HA, and 94 or 60 with HH on Johnson or cube-root folds. Section 1 of [the page on encodings](proof-codecs-split-merge.md) gives retries that avoid this term.

The block proofs are unmasked, and for HA, HL and HH they fold $\kappa_0=5$ row bits at level 0, in place of 6, so that a row holds eight words of each block. The front's soundness, Lemma 2 of the format, holds for any $\kappa_0$.

## 4. Parameters and costs

For [our parameter sets](../../code/short-proofs/folded-row-per-level/shapes.txt), [we compute](../../code/short-proofs/folded-row-per-level/tail_rounds.out) a density of at most $2^{-132}$ in every round, grinding included, and at most $2^{-152}$ in the row folds. The bound of the format's Theorem 3, for one proof, then [reaches](../../code/short-proofs/folded-row-per-level/checks/word_coins.out) $2^{-20}$ near $2^{112}$ classical queries and 1/2 just above $2^{127.1}$. It assumes that [keyed BLAKE3 calls act as a random oracle](../systems/hash-modes.md).

The 132 bits rest on Theorems H and L. General bounds on correlated agreement give the same rounds a weaker guarantee. Those that see the steps as combinations with 64-bit coefficients give [41 to 48 bits](../../code/short-proofs/folded-row-per-level/checks/word_coins.py), at the threshold that suits them best. Each $z_a$ of step H also contains a uniform $\alpha+\beta X$. For such multipliers, Theorem 1.1 of [Chiesa, Weissenberg, Yogev and Zheng](https://arxiv.org/abs/2611.15128) removes the factor $n$ from the error's term in $1/Q$, at a loss of one point of agreement. Counted in the same way, it gives step H 40 to 56 bits, and 49 in our upload.

For the row folds we take either Theorem 5.12 of [Dao, Kominers and Thaler](https://eprint.iacr.org/2026/2056), near the Johnson bound, or the cube-root bound, Lemma 4(i) of [the coding step](self-verifying-proof-coding.md). The second needs more queries but has a proof of a few lines. The *compact encoding* drops what a verifier can recompute, with small changes to the format (Lemmas L1 to L4 of [a companion page](proof-codecs-split-merge.md)). An encoded proof's length varies with its queries, so it is padded to about [the 99th percentile](../../code/short-proofs/folded-row-per-level/wire.out). [Our prover](../../code/short-proofs/proof-codecs-split-merge/proofs) makes the proofs of every row below but HA, whose sizes are computed.

| Upload / block proof, kB | Johnson folds | Cube-root folds |
|-|-:|-:|
| [Original](../../code/short-proofs/proof-codecs-split-merge/model.out) (the 81 kB and 128 kB variants) | 80.9 / 59.8 | 127.9 / 107.5 |
| Compact encoding | 79.5 / 57.4 | 122.95 / 100.75 |
| Compact, with HH | 77.95 / 57.1 | 94.05 / 74.9 |
| Compact, with HA | 72.05 / 51.45 | |
| Compact, with HL | **70.0 / 48.8** | |

Against the encoding alone, HL saves 12% of the upload and 15% of the block proof. Its baseline already has a short last level, with the polynomial-multiplier test in [a sharpened form](small-field-agreement-sets.md). The 128 kB variant sends its last row in the clear, and there step H saves 24% of the upload.

Verifiers work on the decoded proof, whose size for HL is 73.4 and 59.3 kB. [On one core](../../code/short-proofs/proof-codecs-split-merge/proofs/times.out), proving with HL is roughly 2% slower than with the original 81 kB variant and needs [4% more memory](../../code/short-proofs/proof-codecs-split-merge/proofs/memory.out). The encoding by itself adds no more than about 1% to the prover's cost. Counting the decoding step, verification is about 8% slower under HL and 6% slower with just the encoding. Proving with HH is 1% slower than with its original on Johnson folds, and 7 to 8% slower on cube-root folds. These times cover a wallet's two proofs, a merge of two and the block proof, and not the wide shapes below.

Verifying an HL proof inside a circuit costs about as much as before. [It takes](../../code/short-proofs/proof-codecs-split-merge/proofs/child_costs.out) 1,687 hash calls, 6,077 product constraints and 22,778 free witness words, against 1,779, 5,427 and 20,812 with the encoding alone. All sixteen circuits of the design [still fit](../../code/short-proofs/proof-codecs-split-merge/proofs/circuits.out). The format's two wide shapes, Big and Mid, which serve to merge many proofs at once, take HH. So the HL and HH systems never use the polynomial-multiplier test.

The companion page also has a *thin registry*, which masks only the last proof before it is sent out. With it we compute 60.45 / 47.45 kB for HL, at the price of one more proof after the user approves a payment. The earlier proofs are then unmasked and must not leave the machine, and Theorems 11 to 13 of the hiding analysis do not cover this registry.

## 5. Lean and related work

[The Lean proofs](../../lean/short-proofs/folded-row-per-level) concern the interactive protocol, with oracles and uniform challenges. Together with the folder for the random-modulus page, they formalize Theorem H (`folded_step_sound`), Theorem L (`ClaimLayer.fold_weights_extract`), the tests of H3 and L3, and completeness for H1 to H3, L1 and L2. A combined theorem, `HL`, connects the soundness of step H, the H3 test, Theorem L and the L3 test at the real field sizes. It takes the rider's tables to be the true ones, and extracts nothing from the last oracle. Lean shows that its hypotheses can be met at the sizes of all five HL parameter sets that we use. It takes the densities at the query points as hypotheses, and independent uniform points satisfy these at 132 bits with grinding. For HH the steps are proved separately; the data of both H3 tests, with riders whose bits outlast the test or end before it, exist at all eight parameter sets (`HH_witness`). For step L, the proofs take as given the two facts about P1 from section 2, and prove only that some form and multipliers of that kind satisfy them. They also verify the densities of H, L and the queries for the chosen parameters. The arguments in Lean are its own, and they establish that Theorem H's row exists without decoding it. Lean does not formalize hashing, hiding or Theorem 1′ as a whole.

Singling out a candidate by its values outside the code's domain comes from DEEP-FRI, by [Ben-Sasson, Goldberg, Kopparty and Saraf](https://eprint.iacr.org/2019/336), and STIR, by [Arnon, Chiesa, Fenzi and Yogev](https://eprint.iacr.org/2024/390). LiftWHIR, by [Zhang et al.](https://eprint.iacr.org/2026/1561), applies it to a table of rows. With pairings, [Eagen and Gabizon](https://eprint.iacr.org/2025/385) check a large fold by univariate division in Mercury, and [Ganesh, Patranabis and Singh](https://eprint.iacr.org/2025/419) reduce multilinear claims to univariate ones in Samaritan.
