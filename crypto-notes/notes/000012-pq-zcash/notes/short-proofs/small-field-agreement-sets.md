# Decoding short agreement sets in a small-field polynomial test

A hash-based proof consists largely of answers to spot checks, so its length depends on how much each check can be proved to be worth. That matters if such proofs are to [replace the curve-based ones](../../06-short-proofs.md) in Tachyon, Zcash's proposed next protocol. Our [polynomial-multiplier test](reed-solomon-polynomial-multipliers.md) comes close to the limit. Still, in our examples its round of spot checks leaves 8 to 10 bits between what we can prove and what a simple attack on it costs. How much of that gap can a better proof close?

The test's own proof gives up when the prover's response matches the committed data on only a small set of points, and concedes that whole set to the cheater. But a small set is where unique decoding does well: it needs only a number of matches halfway between the degree and the size of the set. The difficulty is that the protocol saves bytes by checking a claim over a large field with a polynomial over a small one, and the standard theorems then give an error that depends on the small field. We get around this by counting the error patterns that can occur.

When the large field is a cubic extension of the small one, and the claim comes from a sumcheck, Theorem 1 can bring the bound nearly to the limit of unique decoding. For two proofs that we implement, it gains 3.7 and 3.9 bits in the last round of spot checks, about half a check, with the protocol unchanged. In return it brings the rounds over the large field down to 141 to 149 bits, which their 192-bit field can afford. Another of our examples has a 128-bit field of degree four, and gains nothing. Section 6 adds a better way to draw the multipliers. The proofs cover soundness against classical attackers, and the main cases are proved in Lean.

## 1. Introduction

### What the first proof concedes

We work with the protocol of [the page on polynomial multipliers](reed-solomon-polynomial-multipliers.md), which we call *the multiplier page*.

The prover commits to *rows* $U_1,\ldots,U_w$, each a list of values at $n$ points of a small field $B$. An honest row is a polynomial of degree below $k$. The verifier sends random polynomials $z_i$ of degree at most $r$, the *multipliers*. The prover sends the coefficients of a *response* $g$, which should be $\sum z_iU_i$. The points where $g$ really equals that sum form its *agreement set* $S(g)$.

Next the parties reduce the statement to a linear claim about the rows, with weights in an extension $F$ of degree $c$. The prover could back this claim by sending the weighted sum of the rows, but that would take $ck$ symbols of $B$. Instead it sends a short polynomial $h$ over $F$, receives a challenge $\zeta\in F$, and sends a *second polynomial* $g_2$ over $B$. This is another combination of the rows, from which the verifier can read off $h(\zeta)$. It has $k_2$ coefficients, only a few more than $k$.

Finally the verifier *queries* $t$ random points, and checks $g$ and $g_2$ against the rows there. If a cheater can pass on at most $\Theta$ of the $n$ points, each query is worth $\log_2(n/\Theta)$ bits. We call $\Theta$ the *threshold*.

The multiplier page keeps that word for a size $A$, at which its proof splits into two cases. If $S(g)$ has at least $A$ points, it shows that the rows are fractions there, with a common denominator of degree at most $r$. A cheater's $g_2$ then passes on fewer than $k_2+r$ of those points. If $S(g)$ is *short*, with fewer than $A$ points, it assumes that all of them pass. So

```math
\Theta=\max(A,\ k_2+r)-1.
```

One of our proofs has $n=34{,}816$, $k=200$, $k_2=223$, $r=37$ and $A=325$, with $|B|=2^{64}$ and $c=3$. Long sets would allow $\Theta=259$, but short ones force $\Theta=324$. Meanwhile the simple attack, which solves a linear system for $g_2$, passes only $k_2-c=220$ points.

### The idea

On the whole domain, unique decoding is a weak tool, since it needs agreement on more than half of the 34,816 points. But the set $S(g)$ is fixed before all the later challenges, so we can treat it as the domain. Two polynomials with 223 coefficients that each match the same values on 274 of 324 points agree with each other on 224, and so are equal. We can therefore hope for a threshold near $(A+k_2)/2$.

If the prover sent the weighted sum over $F$, this would follow from *correlated agreement*: a random combination of rows is rarely close to a polynomial unless all the rows are, on the same points ([Ben-Sasson et al.](https://eprint.iacr.org/2020/654)). Theorem 4 of the multiplier page does just that, with an error of about $A/|F|$ per round.

For $g_2$ it fails. The combination that $g_2$ must match depends on $\zeta$ through all $c$ of its conjugates, such as $\zeta^{|B|}$, so its degree in $\zeta$ is enormous. We could view it as a combination with several random coefficients in $B$, and treat them one at a time. That leaves an error of about $A/|B|$, which is $2^{-56}$ in the example.

Instead we treat the conjugates as $c$ separate parameters, in which the degree is low, and argue in three steps.

1. As the parameters vary, few different sets of errors can occur within the unique-decoding radius: on the order of $A^{2c}$ at most (Lemma 1). In the example that is negligible beside $|F|=2^{192}$.
2. If a set of errors occurs for only a few $\zeta$, we give those $\zeta$ to the cheater. If it occurs for many, then outside it the weighted sum of the rows is a fraction, fixed before $\zeta$ (Lemma 3).
3. The check on $h(\zeta)$ ties this fraction to the polynomial $h$. Random weights are unlikely to cancel a pole, so the fraction is a polynomial, and so is each row.

In the example, Theorem 1 with $A=326$ lowers $\Theta$ from 324 to 279. The proof makes 17 queries after 18 bits of *grinding*, a proof of work that the prover does before it learns the points. The bound for that round rises from 132.7 to 136.4 bits, against 142.2 for the attack.

## 2. Setting and tools

Let $B$ have $q$ elements, let $F$ have degree $c\ge 2$ over it, and let $\Omega$ be an algebraic closure. The *conjugates* of $y$ are $y^{(j)}=y^{q^j}$, and we conjugate a polynomial or fraction by conjugating its coefficients. We write $`B[X]_{<k}`$ for the polynomials of degree below $k$, and $`Z_T=\prod_{x\in T}(X-x)`$.

A *word* is a function on a set of points. It *fits* $k'$ on a set $T$ if it agrees there with a polynomial of degree below $k'$, which we call its *fit*.

We will split polynomials into $\mu$ shorter ones. Let $k=\mu H$, and fix monic polynomials $\sigma,b_u\in B[X]$ of degrees $\mu$ and $`u<\mu`$. Every fraction $\varphi$ in $X$ is uniquely

```math
\varphi=\sum_{u<\mu}b_u\,\varphi_u(\sigma)
```

for fractions $\varphi_u(Y)$, its *components*. With $\sigma=X^2$ and $b_u=X^u$, this is the split into even and odd parts. A fraction is a polynomial of degree below $k$ exactly when its components are polynomials of degree below $H$.

### The protocol

The domain is a set $\mathcal{D}\subseteq B$ of $n$ points. The multipliers have coefficients in a field $K\supseteq B$ of $Q$ elements, and degree below $e$. From here on, $r$ is the degree that we allow the rows' common denominator, which is a choice in the analysis. We put $\rho=r+1$. Section 1 described the basic case $e=\rho$, in which the multipliers also have degree at most $r$.

1. The prover commits to an oracle that holds the rows $U_1,\ldots,U_w:\mathcal{D}\to B$ and an *offset* $U_0:\mathcal{D}\to K$. The offset is a mask for $g$, and may be zero.
2. The verifier sends $`z\in K[X]_{<e}^w`$. The prover sends $g$, of degree below $N=k+e-1$. The set $S(g)$ is where $g=U_0+z\cdot U$.
3. They run an *inner protocol* $\Pi_0$, such as a sumcheck. It ends in *weights* $`y_{i,u}\in F`$ and a set $`\mathcal{C}\subseteq F[Y]_{<H}`$. The claim is that $`\sum y_{i,u}f_{i,u}\in\mathcal{C}`$, where the $`f_{i,u}`$ are the components of the polynomial $f_i$ in row $i$.
4. The prover sends $h$, which should be that sum. The verifier draws $\zeta$ uniformly from a fixed set $F^{\circ}$ of elements with $B(\zeta)=F$. The prover sends $`g_2\in B[X]_{<k_2}`$.
5. The verifier checks that $h\in\mathcal{C}$ and $\Phi(g_2)=h(\zeta)$. It also checks that each of $t$ random points lies in $S(g)$ and *passes* a test on $g_2$. The map $\Phi$ and the test are given below.

An *array* is a tuple $`(f_i)\in B[X]_{<k}^w`$. We assume that $\Pi_0$ is *sound for fixed arrays*. That is, for each array that is not a witness, the rounds have *bad sets* of challenges, of densities at most $\epsilon_2,\epsilon_3,\ldots$, and the claim is false for that array if no challenge is bad.

### The weights

The multiplier page allows any weights. We need them to be random, and to combine the rows first and the components afterward.

**Hypothesis (P).** The weights factor as $`y_{i,u}=y'_iy''_u`$. Among the challenges of $\Pi_0$ are uniform $`\theta_1,\ldots,\theta_{I'}\in F`$, drawn one per round and in this order, such that:

- the $`y'_i`$ are polynomials in $\theta_1,\ldots,\theta_I$, linearly independent over $B$;
- the $`y''_u`$ are polynomials in $`\theta_{I+1},\ldots,\theta_{I'}`$, linearly independent over $F$;
- these polynomials have coefficients in $F$, are fixed before $\theta_1$, and have degree at most $`\bar{d}_l`$ in $\theta_l$.

We call the first $I$ of these rounds *row rounds* and the rest *column rounds*. The weighted sum of the rows is the word $`V=\sum y'_iU_i`$.

A sumcheck that takes its variables in this order meets the hypothesis with $`\bar{d}_l=1`$. Each of its rounds *folds* the data in half, with weights $1-\theta_l$ and $\theta_l$, and the products of these are independent. Weights that are all powers of one challenge, as in the multiplier page's polynomial commitment, do not meet it.

### Two forms of the second polynomial

Since $\zeta$ generates $F$, each $y\in F$ is the value at $\zeta$ of one polynomial $`[y]\in B[Y]_{<c}`$. The protocol moves to the small field by replacing a weight $y$ with the polynomial $`[y](\sigma)`$, and $\Phi$ moves back by reading $\sigma$ as $\zeta$. There are two ways to do this.

| Form | $k_2$ | $\Phi(f)$ | A point $x$ passes if |
|-|-|-|-|
| *Product* | $k+(c-1)\mu$ | $`\sum y''_uf_u(\zeta)`$ | $g_2(x)=[V(x)]\big(\sigma(x)\big)$ |
| *Dual* | $k+c\mu-1$ | $`f_{\mu-1}(\zeta)`$ | $g_2(x)=[\hat{y}(x)V(x)]\big(\sigma(x)\big)$ |

The product form applies the weights $`y''_u`$ inside $\Phi$. The dual form packs them into a polynomial $`\hat{y}=\sum y''_ub_u^{*}`$, where $`(b_u^{*})`$ is the basis dual to $(b_u)$ under the pairing $`(ff')_{\mu-1}`$. Multiplying by $\hat{y}$ collects the weighted sum in the top component:

```math
(\hat{y}\varphi)_{\mu-1}=\sum y''_u\varphi_u.
```

These are the two forms of Section 5.2 of the multiplier page, because $[\cdot]$ is $B$-linear and each $U_i(x)$ lies in $B$. Nothing below changes if $\hat{y}$ and $h$ are scaled by a nonzero element fixed before $\zeta$.

### What we take from the multiplier page

The first result handles long sets. It measures the multipliers by how unlikely they are to solve a fixed linear system. Multipliers are usually expanded from a few random *seeds*, and one unlucky seed may satisfy many equations at once. So the space $`K[X]_{<e}`$ is split into *groups*, and the *spread* of a system counts its independent equations, up to $\kappa$ for each dimension of each group. Let $\mathsf{p}(\nu)\ge 0$ bound the probability that $z$ solves a system of spread $\nu$. Section 9 of [the multiplier page](reed-solomon-polynomial-multipliers.md) has the exact definitions, including that of a *coprime* splitting, such as the one given by a Lagrange basis.

Most of our proof systems that run the test use *power seeds*, $z_i=\sum_j\xi_j\alpha_j^{i-1}X_j$ for a basis $(X_j)$ and uniform $\xi_j,\alpha_j\in K$. These have $\kappa=1$ and $\mathsf{p}(\nu)=(w/Q)^{\nu}$.

We assume throughout that $r\le 2e-2$ and $A\ge k+e+r$, and that either the splitting is coprime or $A\ge k+3r$. If $r\ge e$, we also assume that $U_0=0$, that $\kappa\ge 2$ and that the splitting is coprime. Put

```math
\epsilon_1=\mathsf{b}(N,\rho)\,\mathsf{p}(\rho)+\sum_{\omega=0}^{r-e}\mathsf{b}(k+\omega,2\omega+1)\,\mathsf{p}(e+\omega),\qquad\mathsf{b}(d,\nu)=\binom{n}{d+\nu}\Big/\binom{A-\nu}{d}.
```

Theorems 1G and 3 there, with the proof of Theorem 2, give bad sets of densities $\epsilon_1$ for $z$, then $\epsilon_2,\epsilon_3,\ldots$ in $\Pi_0$, and $(H+r-1)/|F^{\circ}|$ for $\zeta$. Suppose that no challenge is bad and that the two checks on $h$ hold. If $|S(g)|\ge A$ and $k_2+r$ of its points pass, then the extractor finds a witness.

The second result is Lemma 3 there, a form of correlated agreement. Let $|S|=n'\ge k'+2r'$, and let $`W_{\theta}`$ be a word on $S$ whose values are polynomials of degree at most $\bar{d}$ in $\theta$. For all but $n'\bar{d}$ values of $\theta$, if $`W_{\theta}`$ fits $k'$ on a set $T\subseteq S$ with $|T|\ge n'-r'$, then it also fits on $T$ with $\theta$ left as an indeterminate. This holds over any field, by passing to its algebraic closure.

## 3. Counting error patterns

Suppose that a word depends on a few parameters, and that for some of their values it is within $r'$ errors of a polynomial. How many different sets of errors can occur?

Our example will need $n'=325$ points and $r'=45$ errors, so there are about $2^{185}$ conceivable sets. But if the word is a cubic in three parameters, at most about $2^{43}$ of them occur. The reason is that a decoder locates errors by evaluating determinants, which are polynomials of low degree in the parameters. From these we can build one polynomial for each set that occurs, in such a way that the polynomials are linearly independent. There is room for only so many.

Let $S$ be a set of $n'\ge k'+2r'$ points of a field $\Omega'$, with $k'\ge 1$, and put $m=(n'-r')r'$. For each $x\in S$, let $W_a(x)$ be a polynomial in the parameters $`a=(a_0,\ldots,a_{v-1})`$. Call $a\in\Omega^{\prime v}$ *close* if $W_a$ fits $k'$ on some $n'-r'$ points. Any two such sets share $k'$ points, so the fit is unique. Let $T(a)$ be the set of all points where it agrees with $W_a$.

**Lemma 1 (patterns).** Let $\mathcal{A}$ be a finite set of close points. Suppose that at most $s$ of them have the same $T(a)$, and that those with the same $T(a)$ differ in $a_0$. Consider the products of at most $m$ factors $W_a(x)$, with repeats allowed, and one power $a_0^i$ with $`i<s`$. Then $|\mathcal{A}|$ is at most the dimension of their span. In particular, if the $W_a(x)$ have total degree at most $\bar{d}$, then

```math
|\mathcal{A}|\le\binom{m\bar{d}+s-1+v}{v}.
```

*Proof.* The *syndromes*

```math
\varsigma_i(a)=\sum_{x\in S}x^iW_a(x)/Z'_S(x),\qquad i<n'-k',
```

are linear in $W_a$, and vanish on words that fit on all of $S$. So at a close point with error set $R=S\setminus T(a)$, we have $`\varsigma_i=\sum_{x\in R}\beta_xx^i`$ with every $\beta_x\ne 0$. A single error, for instance, is the root of $\varsigma_0X-\varsigma_1$.

For $d\le r'$ errors, the locator $\Lambda_a^d(X)$ is the determinant whose rows are $`(\varsigma_i,\ldots,\varsigma_{i+d})`$ for $`i<d`$, and then $(1,X,\ldots,X^d)$. Its first $d$ rows are combinations of the vectors $(1,x,\ldots,x^d)$ for $x\in R$, with the matrix of coefficients $(\beta_xx^i)$. So $\Lambda_a^d$ is zero if $`|R|<d`$, and is a nonzero scalar times $Z_R$ if $|R|=d$.

For a point $a'\in\mathcal{A}$ with $d$ errors, put

```math
G_{a'}(a)=\prod_{x\in T(a')}\Lambda_a^d(x)\cdot\prod_{a''}(a_0-a''_0),
```

where $a''$ runs over the other points of $\mathcal{A}$ with $T(a'')=T(a')$. This lies in the span, since $(n'-d)d\le m$, and it is nonzero at $a'$.

It vanishes at every other point of $\mathcal{A}$ with at most $d$ errors. If that point has fewer errors, the locator is zero. If it has an error in $T(a')$, the locator vanishes there. Otherwise it has the same errors as $a'$, and the second product is zero. So when we order the points by their number of errors, the matrix $`(G_{a'}(a))`$ is triangular with a nonzero diagonal, and the $`G_{a'}`$ are independent. ∎

## 4. The challenge $\zeta$

Now fix one set $T$ and a word $W:T\to F$. For each $\zeta$, the verifier compares $g_2$ with the word $[W(x)]\big(\sigma(x)\big)$, which has values in $B$. What do we learn about $W$ if this word fits on $T$ for many different $\zeta$?

Take $c=2$, with $F=B+B\mathsf{v}$ and $W=W_0+\mathsf{v}W_1$. The tested word is $W_0+[\mathsf{v}]\big(\sigma\big)W_1$, where $[\mathsf{v}]$ is a polynomial of degree one that is different for each $\zeta$. Suppose that it fits for two challenges, and subtract one word from the other. Then $\Delta(\sigma)W_1$ fits on $T$, where $\Delta$ is the difference of the two polynomials $[\mathsf{v}]$. So $W_1$ is a fraction with denominator $\Delta(\sigma)$, and then so are $W_0$ and $W$.

For larger $c$, Cramer's rule replaces the subtraction, and gives a denominator $\Delta$ of degree at most $d_1=(c-1)^2$. Each degree of $\Delta$ will add $\mu$ points or more to the lowest threshold that we can prove, and in the dual form it will also multiply the number of bad challenges. So it is worth some effort to lower this degree. For $c=3$ we can bring it from 4 down to 2, at the price of needing more challenges. From here on, fix one of the two pairs

```math
(d_0,s_0)=(d_1,d_1)\qquad\text{or, if } c=3,\qquad(d_0,s_0)=(2,27).
```

Lemma 3 will say that more than $s_0$ challenges force a denominator of degree at most $d_0$.

To make the conjugates into parameters, take any $a\in\Omega^c$ with distinct entries, and let $`L=(L_0,\ldots,L_{c-1})`$ be its Lagrange basis:

```math
L_j(Y;a)=\prod_{l\ne j}\frac{Y-a_l}{a_j-a_l}.
```

These add up to 1. The *point of* $\zeta$ is the $a$ with $a_j=\zeta^{(j)}$. The polynomial $[y]$ takes the value $y^{(j)}$ at $\zeta^{(j)}$, so at that point $[y]=\sum y^{(j)}L_j$. The Vandermonde product $`\mathrm{vd}(a)=\prod_{j<l}(a_j-a_l)`$ clears the denominators, and $\mathrm{vd}(a)L_j$ has degree $\binom{c}{2}$ in $a$.

### Cubic extensions

To get the pair $(2,27)$, we let the parameters $a$ move along a *curve*, an irreducible closed set of dimension 1. This needs three textbook facts from algebraic geometry.

- (G1) The common zeros of any polynomials of degree at most 3 in $\Omega^3$ have at most 27 irreducible components. This is Bézout's inequality ([Heintz](https://doi.org/10.1016/0304-3975%2883%2990002-6), 1983): each cut that lowers the dimension at most triples the degree.
- (G2) Any two points of an irreducible closed set lie on a curve inside it (Mumford, 1970, §6).
- (G3) At each *place* of a curve, every rational function has an order and a value in $`\Omega\cup\{\infty\}`$, as a Laurent series does. A nonconstant function takes every value at some place.

For a single $a$, a sum $\sum\psi^{(j)}L_j$ can cancel any number of poles. At the point of $\zeta$, for instance, it is zero for $\psi=(Y-\zeta)/D$ with any nonzero $D\in B[Y]$. The next lemma says that along a curve it can cancel only two, counting excess degree as a pole at infinity. The *degree* of a fraction is that of its numerator minus that of its denominator.

**Lemma 2 (cubic extensions).** Let $c=3$, let $a_0,a_1,a_2$ be distinct nonconstant functions on a curve, and let $\psi\in F(Y)$. Suppose that $\sum\psi^{(j)}L_j(Y;a)$ is a polynomial in $Y$ of degree at most $d$. Let $`\Delta_{\psi}`$ be the least common denominator of the $\psi^{(j)}$. Then

```math
\deg\Delta_{\psi}+\max(0,\deg\psi-d)\le 2.
```

The proof is in the appendix. The bound is attained by $\psi=y^2/Y^2$ with $y\in F\setminus B$, on the line $a_j=\lambda y^{(j)}$. There the sum is $1/\lambda^2$, a polynomial of degree zero in $Y$.

### Many challenges force a fraction

**Lemma 3 (fractions).** Let $T\subseteq B$ with $|T|\ge k'+d_1\mu$, and let $W:T\to F$. Suppose that for more than $s_0$ elements $\zeta\in F^{\circ}$, the word $[W(x)]\big(\sigma(x)\big)$ has a fit $`g_2\in B[X]_{<k'}`$ on $T$. Then there are a nonzero $`\Delta\in\Omega[Y]_{\le d_0}`$ and a $`P\in\Omega[X]_{<k'+d_0\mu}`$, depending only on $T$ and $W$, such that $\Delta(\sigma)W=P$ on $T$. Moreover, for each of these $\zeta$ with its fit $g_2$, and for every $u$,

```math
\Delta(\zeta)\,g_{2,u}(\zeta)=P_u(\zeta).
```

*Proof.* Let $\mathcal{V}^{\circ}$ be the set of all $a$ with $\mathrm{vd}(a)\ne 0$ for which $\sum W^{(j)}L_j(\sigma;a)$ has a fit $g_a$ on $T$. It contains the points of the given $\zeta$. Each $a\in\mathcal{V}^{\circ}$ gives one linear equation in the $c$ conjugates of $W$, and we solve these equations.

**The pair $(d_1,d_1)$.** The vectors $L(Y;a)$ at the points of the given $\zeta$ span $\Omega(Y)^c$. Otherwise they would all satisfy a relation $\sum p_j(Y)L_j(Y;a)=0$, in which the $p_j$ are minors of degree at most $d_1$, not all zero. Setting $Y=a_j$ would then give each $p_j$ more than $d_1$ roots.

So some $c$ of these vectors have a determinant $\Delta\ne 0$. Its columns add up to the all-ones vector, which can replace one of them, and so $\deg\Delta\le d_1$. Let $`P_{[j]}`$ be the same determinant at $Y=\sigma$, with column $j$ replaced by the fits $g_a$. It has degree below $k'+d_1\mu$, and by Cramer's rule $`\Delta(\sigma)W^{(j)}=P_{[j]}`$ on $T$. We take $`P=P_{[0]}`$.

Now form the determinant with rows $(L(\sigma;a),g_a)$, for these $c$ points and any further $a\in\mathcal{V}^{\circ}$. It too has degree below $k'+d_1\mu$. It vanishes at each $x\in T$, where the vector $(W^{(0)}(x),\ldots,W^{(c-1)}(x),-1)$ is in the kernel. So it is zero, and expanding along its last row gives

```math
\Delta(\sigma)\,g_a=\sum L_j(\sigma;a)P_{[j]}.
```

At the point of $\zeta$ we have $g_a=g_2$. Take components and set $Y=\zeta=a_0$. Then $L_0=1$ and the other $L_j$ vanish, which gives the second claim.

**The pair $(2,27)$.** Let $c=3$ and $`\varphi_{[j]}=P_{[j]}/\Delta(\sigma)`$. This is the only triple with $`g_a=\sum L_j(\sigma;a)\varphi_{[j]}`$ throughout $\mathcal{V}^{\circ}$. The map $a\mapsto(a_2^q,a_0^q,a_1^q)$ permutes $\mathcal{V}^{\circ}$ and takes $g_a$ to $g_a^{(1)}$. So by uniqueness the $`\varphi_{[j]}`$ are the conjugates of one $\varphi\in F(X)$.

We look for the smallest denominator that all the equations together can give. Let $\mathcal{R}\subseteq\Omega[Y]^3$ be the module generated by the $L(Y;a)$ for $a\in\mathcal{V}^{\circ}$, and let $\Delta'$ be the least monic polynomial with $`\Delta'\,\Omega[Y]^3\subseteq\mathcal{R}`$. By the same symmetry, $\Delta'\in B[Y]$. Writing $(\Delta',0,0)=\sum p_aL(Y;a)$, we find that on $T$,

```math
\Delta'(\sigma)W=\sum p_a(\sigma)g_a=\Delta'(\sigma)\varphi.
```

The second equality is an identity of fractions, so $\Delta'(\sigma)\varphi$ and its conjugates are polynomials. Hence $\Delta'$ and $\Delta'(\sigma)\varphi$ serve as $\Delta$ and $P$ in both claims, and it remains to bound their degrees.

To apply Lemma 2 we need a suitable $\psi$. Consider the triples $\Psi$ of fractions with $\Psi\cdot\mathcal{R}\subseteq\Omega[Y]$. By the Smith normal form, their least common denominator is $\Delta'$. Written in a $B$-basis of $F$, they solve a system that conjugation preserves, so they are spanned by triples of conjugates $(\psi^{(j)})$. Modulo polynomials these form a finite torsion module over $B[Y]$, and such a module has an element whose annihilator is that of the whole. So one of them has $`\Delta_{\psi}=\Delta'`$.

We also need a curve. The parity checks on $T$, multiplied by $\mathrm{vd}(a)$, are cubics in $a$, and at least 28 points of challenges satisfy them. By (G1) two of these points lie in one component, and by (G2) they lie on a curve inside it. All but finitely many points of this curve are in $\mathcal{V}^{\circ}$. The two points differ in every coordinate, so the $a_j$ are nonconstant on it.

On this curve $\sum\psi^{(j)}L_j$ is a polynomial. So is $\sum\varphi_u^{(j)}L_j$, which is a component of $g_a$ and has degree at most $H_u=\lfloor(k'-1-u)/\mu\rfloor$. For a large $i$, apply Lemma 2 to $\psi+\Delta'Y^i\varphi_u$, whose denominator is still $\Delta'$, with $d=\deg\Delta'+i+H_u$. It gives $\deg\Delta'\le 2$ and $\deg(\Delta'\varphi_u)\le H_u+2$. So $\Delta'(\sigma)\varphi$ has degree below $k'+2\mu$. ∎

## 5. The threshold

Fractions need a little more room than polynomials. In effect the proof decodes at a degree $k_3$ in place of $k_2$, and it needs $k_4$ points to identify a fraction.

| Form | $k_3$ | $k_4$ |
|-|-|-|
| Product | $k+2d_0\mu$ | $k_2+d_1\mu$ |
| Dual | $`\max(k+2d_0\mu,\ k_2+d_0\mu-\iota)`$ | $k_2+(2d_0+1)\mu-1$ |

The integer $\iota\ge 0$ is a choice in the analysis, which can lower $k_3$ in exchange for more bad challenges. In the product form we put $\iota=0$. Choose $\Theta$ with

```math
\Theta+1\ge\max\Big(k_2+r,\ \ k_4,\ \ \frac{A-1+k_3}{2}\Big).
```

A short set has at most $n'=A-1$ points, and a prover who passes more than $\Theta$ of them fails at most $r'=n'-\Theta-1$. We require $r'\ge\iota$. (If $`r'<0`$, the multiplier page already gives this threshold.) The counts from Lemma 1 involve

```math
m_{\iota}=(\Theta+1)(r'-\iota),\qquad\mathcal{L}(s)=\binom{m_0\,c(c-1)/2+s+c}{c}.
```

Soundness is *round by round*. Whatever the prover has sent, each round has a bad set of challenges, whose density is that round's *error*. If no challenge is bad and the verifier accepts, the extractor finds a witness.

**Theorem 1 (short agreement sets).** Under Hypothesis (P), the protocol of Section 2 has round-by-round knowledge soundness with the following errors.

- The round of $z$ has error $\epsilon_1$.
- Each round of $\Pi_0$ keeps its error for a fixed array. A row round has $`n'\bar{d}_l`$ more bad values in $F$. A column round has $`\mathcal{L}(0)\bar{d}_l`$ more in the product form, and in the dual form

  ```math
  n'\bar{d}_l+(m_{\iota}+d_0+2)\,\bar{d}_l\binom{m_{\iota}+d_0}{d_0}\binom{n'}{\iota}\Big/\binom{r'}{\iota}.
  ```

- The round of $\zeta$ has at most $`\max\big(H+r,\ \mathcal{L}(H+c^2+s_0)\big)`$ bad values in all.
- The last round's error is the largest probability that all $t$ points fall in a fixed set of $\Theta$ points, which is $(\Theta/n)^t$ if they are independent and uniform.

If $`|S(g)|<A`$, the extractor decodes each row uniquely on $S(g)$.

The errors of $\Pi_0$ are not multiplied by the size of any list, because $g$ fixes one array before $\Pi_0$ begins.

For $c=3$ and $d_0=2$, the threshold is about $(A+k+4\mu)/2$ in the product form, and between that and $(A+k+5\mu)/2$ in the dual form. That is within about $\mu$ points of the target $(A+k_2)/2$. But it cannot go below $k_2+r$, or below $k_4$, which is about $k+6\mu$ and $k+8\mu$ in the two forms. So the theorem helps only when $\mu$ is small beside $A-k$.

*Proof.* Let $S=S(g)$. If $|S|\ge A$, Section 2 applies, and if $|S|\le\Theta$, at most $\Theta$ points pass. So let $`\Theta<|S|<A`$. Lower $n'$ to $|S|$, and lower $r'$ and $\iota$ by as much, stopping $\iota$ at zero. None of the counts grows, and we have

```math
n'\ge k_3+2r'\ge k_2+2r'.
```

At most one array agrees with $U$ on $n'-r'-d_0\mu$ points of $S$, since two would share $k$ points, and decoding returns it. If it exists and is not a witness, we use its bad sets in $\Pi_0$. We now add further bad sets, and show that a prover who avoids them all and passes more than $\Theta$ points has a witness in this array.

To follow the rounds one at a time, write $V_l$ and $`\hat{y}_l`$ for $V$ and $\hat{y}$ with $\theta_1,\ldots,\theta_l$ substituted and the later challenges left as indeterminates. These indeterminates generate a field $\Omega_l$ over $\Omega$.

**The row step.** We arrange that a fit of $V$ must come from the array. In each row round, apply correlated agreement with $r'+d_0\mu$ errors allowed. Outside $`n'\bar{d}_l`$ values of $\theta_l$, if $V_l$ fits $k$ on a set $T$ of at least $n'-r'-d_0\mu$ points, then so does $`V_{l-1}`$.

So if $V$ fits on $T$, then $V_0$ does. A parity check on $T$ sends the rows to some $\lambda\in B^w$, and sends $V_0$ to $`\sum\lambda_iy'_i=0`$. The $`y'_i`$ are independent over $B$, so $\lambda=0$, and all the rows fit on $T$. The array therefore exists, and the fit of $V$ is $`\sum y'_if_i`$.

**The column step.** We arrange that the weights $`y''_u`$ do not hide a pole or an excess of degree. Let $`\varphi\notin F[X]_{<k}`$ be a fraction fixed before the first column round. Some $F$-linear map $\pi$ into $F$ vanishes on $`F[Y]_{<H}`$ but not on all the $\varphi_u$. The $`y''_u`$ are independent over $F$, so $`\sum y''_u\pi(\varphi_u)`$ is a nonzero polynomial in the challenges. It stays nonzero outside $`\bar{d}_l`$ values in each round. Since $\pi(h)=0$, we then have $`h\ne\sum y''_u\varphi_u`$.

**The round of $\zeta$.** Let $W=V$ in the product form and $W=\hat{y}V$ in the dual form. We use Lemma 1 with $k'=k_2$ and the word

```math
\mathrm{vd}(a)\sum W^{(j)}L_j(\sigma;a),
```

which has degree $\binom{c}{2}$ in $c$ parameters. Consider a $\zeta$ whose point $a$ is close, and put $T=T(a)$. Call $\zeta$ bad if at most $s_0$ challenges give a fit on $T$.

Otherwise Lemma 3 applies, since $|T|\ge k_4\ge k_2+d_1\mu$, and gives $\Delta$ and $P$ for this $T$. Form the polynomial

```math
\Delta h-\sum y''_uP_u\quad\text{(product form)},\qquad\Delta h-P_{\mu-1}\quad\text{(dual form)},
```

which has degree below $H+c^2$. Call $\zeta$ bad also if this polynomial is nonzero and $\zeta$ is a root of it. By Lemma 1, at most $\mathcal{L}(0)$ sets $T$ occur. Each has fewer than $H+c^2+s_0$ bad challenges, so the lemma also gives the stated number of bad $\zeta$.

Suppose now that $\zeta$ is not bad, that more than $\Theta$ points pass, and that $\Phi(g_2)=h(\zeta)$. Then the point of $\zeta$ is close, with fit $g_2$. By the second claim of Lemma 3, $\zeta$ is a root of the polynomial, so the polynomial is zero.

**The product form.** The fractions $\varphi=P/\Delta(\sigma)$, one for each set $T$, depend only on $V$. So they are fixed before the column rounds, and we apply the column step to each. For the passing set we have just shown that $`h=\sum y''_u\varphi_u`$, and hence $`\varphi\in F[X]_{<k}`$.

This polynomial agrees with $V$ on $T$, except perhaps at the roots of $\Delta(\sigma)$, of which there are at most $d_0\mu$. By the row step, the array exists and $`\varphi=\sum y'_if_i`$. So $`\sum y_{i,u}f_{i,u}=h\in\mathcal{C}`$, and the array is a witness.

**The dual form.** Here $W=\hat{y}V$ depends on the column challenges, so its fraction appears too late for the column step. We follow it back through those rounds.

An *$`l`$-fit* is a triple $(T,\Delta,P)$, with $T\subseteq S$ and polynomials over $\Omega_l$, such that

```math
\Delta(\sigma)\,\hat{y}_lV=P\ \text{ on } T,\qquad|T|\ge n'-r',\quad\Delta\ne 0,\quad\deg\Delta\le d_0,\quad\deg P<k_2+d_0\mu.
```

Its *fraction* is $`P/(\Delta(\sigma)\hat{y}_l)`$. Two fits with nested sets $T$ have the same fraction, even if they belong to different rounds, because cross-multiplying gives a difference of degree below $k_4$.

Call a column challenge $\theta_l$ bad if $`\hat{y}_l`$ acquires a root in $S$. Since $`\hat{y}_I`$ has none, this costs $`n'\bar{d}_l`$ values. Call it bad also if some $l$-fit has a fraction that no $(l-1)$-fit has. We must count these values, and the fractions of the $I$-fits, to which we apply the column step over $\Omega_I$.

First let $\iota=0$, so that $n'\ge k_2+d_0\mu+2r'$. Both counts come from Lemma 1 for the word $\Delta(\sigma)\hat{y}V$, with the coefficients of $\Delta$ as parameters. Any finitely many $\Delta$ can be scaled to take the value 1 at a common non-root, which leaves $d_0$ parameters. Different fractions have different sets $T$, so with $s=1$ the lemma allows the $I$-fits at most $\binom{m_0+d_0}{d_0}$ fractions.

In round $l$, take one offending fit for each value that is bad only in the second sense, and make $\theta_l$ a further parameter, $a_0$. On the largest set $T$ of such a fit, consider the linear system for $\Delta$. It has no nonzero solution with $\theta_l$ indeterminate, since that would give an $(l-1)$-fit with the same fraction. So $\theta_l$ is a root of a nonzero minor that depends only on $T$, and we may take $`s=(d_0+1)\bar{d}_l`$. The span in Lemma 1 then has dimension at most $`(m_0\bar{d}_l+s)\binom{m_0+d_0}{d_0}`$. The three contributions add up to the stated count.

If $\iota>0$, shrink each $T$ to $n'-r'$ points, and delete from $S$ some $\iota$ points outside it. This lowers $n'$ and $r'$ by $\iota$, which restores the inequality that Lemma 1 needs. We add its bounds over all $\binom{n'}{\iota}$ deletions, and each fraction or bad value is then counted at least $\binom{r'}{\iota}$ times.

Finally, the round of $\zeta$ gives an $I'$-fit whose fraction $\varphi$ satisfies $`h=(\hat{y}\varphi)_{\mu-1}=\sum y''_u\varphi_u`$. If no challenge was bad, $\varphi$ is the fraction of an $I$-fit, and $\hat{y}$ has no root in $S$. We finish as in the product form. ∎

The oracle may also hold rows, such as masks, that $g_2$ does not test. We leave them out of the array.

Theorem 5 of [the multiplier page](reed-solomon-polynomial-multipliers.md) makes the protocol non-interactive with a random oracle. Its proof also serves for several Merkle roots, which the proofs of Section 8 have. For the model of Section 9, Lean checks that case for any hash format that meets the theorem's grinding bound, and any final check that reads only opened columns (`sharp_noninteractive`). The program of Section 8 hashes in another format.

Theorem 2 there can also extract from a part $\mathcal{D}'$ of the domain. That clause carries over if $\Theta+1\ge k+2r$ and $d_0\mu\le r$, as in option 2 of Section 8, but not options 3, 6 and 7. The extractor now reads $g_2$, and solves $DU=P$ for the tested rows on the passing points of $\mathcal{D}'\cap S(g)$. There are at least $k+2r$ of these, so the fractions $P/D$ are unique. On a long set they are those of the multiplier page. On a short set the array gives a solution, with a $D$ that vanishes at the roots of $\Delta(\sigma)$ in $S(g)$.

### Without an offset

The rows may have wrong values at the roots of $\Delta(\sigma)$ and still pass. These roots fill up to $d_0$ *fibers*, the sets on which $\sigma$ is constant. The term $2d_0\mu$ in $k_3$ keeps the array unique in spite of them. When there is no offset, $g$ can do that job, because two different arrays rarely have the same response.

**Lemma 4 (one array).** Let $U_0=0$ and $e=\rho$, and let arrays cover all the rows. Let $n_1\ge N$ and $`n_0=\max(0,2n_1-n')<k`$. Except with probability

```math
\mathsf{p}(\rho)\binom{n}{n_0}\binom{n}{k-n_0}^2\Big/\binom{n_1-n_0}{k-n_0}^2
```

over $z$, for each $S(g)$ with at most $n'$ points, at most one array agrees with $U$ on $n_1$ of them.

*Proof.* Let $f\ne f'$ agree with $U$ on sets $T,T'\subseteq S(g)$ of size $n_1\ge N$. Then $g=z\cdot f=z\cdot f'$. The system $z\cdot(f-f')=0$ has spread $\rho$, so for a fixed pair this has probability at most $\mathsf{p}(\rho)$. To count the pairs, fix $n_0$ points of $T\cap T'$. These determine the pair, together with any $k-n_0$ further points of $T$ and any $k-n_0$ further points of $T'$. ∎

**Corollary 1 (product form without an offset).** In the setting of Lemma 4, let $n_1=\Theta+1-d_0\mu\ge N$. Then Theorem 1 holds for the product form with $k_3=k+d_0\mu$. The error of Lemma 4, or nothing if $n_0\ge k$, is added to $\epsilon_1$, and a row round has $`(n')^{d_0+1}\bar{d}_l`$ more bad values. On a short set, the extractor decodes on $S(g)$, and on what is left of $S(g)$ without each union of at most $d_0$ fibers.

*Proof.* We guess the fibers instead of treating them as errors. There are at most $(n')^{d_0}$ unions of 1 to $d_0$ fibers that meet $S$, and removing any one of these unions leaves at least $k+2r'$ points. Run the row step and the decoder with $r'$ errors allowed, on $S$ and on each of these smaller sets. Keep an array whose rows jointly have at most $r'$ errors on one of them. It agrees with $U$ on $n_1$ points, so it is unique. ∎

## 6. Short multipliers in practice

The threshold now lies about halfway between $k_2$ and $A$, so the next gain is to lower $A$. Multipliers are *short* if $e\le r$. They lower $A$ and shorten $g$, but Section 2 asks three things of them: a coprime splitting, seeds that can be trusted for $\kappa=2$ equations per dimension, and no offset. A Lagrange basis supplies the first, and here are ways to meet the other two.

### Trace seeds

Let $(X_j)$ be the Lagrange basis of $e$ nodes in $K$, and take as groups the *lines* spanned by each $X_j$. The multiplier page gets $\kappa=2$ by giving each line two pairs of power seeds. Then $\mathsf{p}(\nu)=(w/Q)^{\nu}$, which loses a factor $w$ on each equation compared with uniform multipliers.

We can spend the same randomness on one pair of seeds in a quadratic extension, and map the result back to $K$ by the trace. Each line's first equation then loses almost nothing, and only its second loses $w$. The work is to show that every line takes its share of the equations.

**Theorem 2 (trace seeds).** Let $U_0=0$, $`e\le\rho<2e`$ and $A\ge k+e+r$. Let $(X_j)$ be the Lagrange basis of $e$ nodes in $K$. Let $[K':K]=2$, and for independent uniform $\xi_j,\alpha_j\in K'$ let

```math
z_i=\sum_j\mathrm{Tr}(\xi_j\alpha_j^{i-1})\,X_j.
```

Then Theorem 1G of [the multiplier page](reed-solomon-polynomial-multipliers.md), for $m=s=1$, holds with $`(1+w/Q)^e\,w^{\nu-e}Q^{-\nu}`$ in place of $\mathsf{p}(\nu)$ in $\epsilon_1$. If $[K':K]=3$, it holds without the factor $w^{\nu-e}$.

*Proof.* We adapt Steps 1 to 3 of the proof of Theorem 1G, in Section 9 of the multiplier page. By Lemma 4 there, a line that receives $\nu$ of the equations contributes a factor

```math
\eta(\nu)\le Q^{-\nu}+(w-1)/|K'|
```

to their probability. No line receives more than two, so this settles the cubic case. In the quadratic case $\eta(1)\le(1+w/Q)/Q$ and $\eta(2)\le w/Q^2$. If each of the $e$ lines receives an equation, only $\nu-e$ of them receive two, and the bound follows.

Fix a set $S$ of at least $A$ points on which the rows fail conclusion (b) of Theorem 1G, that they are unique fractions with a common denominator. For a set $J$ of lines, let $\nu_J$ be the rank of the equations that $S$ imposes on multipliers in the span of those lines. Call $`\mathsf{d}\in\{1,2\}^e`$ *free* if $`\sum_{j\in J}\mathsf{d}_j\le\nu_J`$ for all $J$. By Rado's theorem on independent transversals, a free $\mathsf{d}$ lets us choose independent equations with $`\mathsf{d}_j`$ of them for line $j$.

If $`\nu_J<|J|`$ for some $J$, then Step 2 gives (b). So the all-ones vector is free, and we can raise it to a maximal free $\mathsf{d}$. If $`\sum\mathsf{d}_j\ge\rho`$, we lower some entries from 2 to 1 until the sum is $\rho$, and use Step 1.

Otherwise consider the sets $J$ for which the inequality is tight. They are closed under union, because rank is submodular, and by maximality each $j$ with $`\mathsf{d}_j=1`$ lies in one. So their union $J$ has

```math
\sum\mathsf{d}_j=\nu_J+2(e-|J|),
```

and it is nonempty because $2e>\rho$. This is the formula for the spread of $S$ from which Steps 2 and 3 start, and they go through with $`\sum\mathsf{d}_j`$ in place of the spread. ∎

A smaller $K$ makes $g$ smaller too. If $\mathcal{D}$ lies in a subfield $B'$ of $B$, we may split each row into $[B:B']$ rows over $B'$, and run the first test on these with $K=B'$. The extractor solves for the fractions of the split rows and recombines them. Their common denominator still has degree at most $r$, so the later rounds are unchanged.

### Masks in place of an offset

With an offset, the bound $\epsilon_1$ can fail for short multipliers (Section 9 of the multiplier page). But two random rows can mask $g$ instead.

**Lemma 5 (masks).** Let $z,z'\in K[X]$ be coprime, and let the larger of their degrees be $e-1\le k-t$. Let $f,f'$ be uniform in $`K[X]_{<k}`$. Then $`g=zf+z'f'\in K[X]_{<N}`$ and the values of $f$ and $f'$ at any $t$ given points $x$ are jointly uniform, subject to the $t$ relations $g(x)=z(x)f(x)+z'(x)f'(x)$.

*Proof.* The kernel of Sylvester's map $(f,f')\mapsto zf+z'f'$ is $`\{(z'p,-zp):\deg p\le k-e\}`$. So the map is onto, by counting dimensions, and $p$ can still take any values at $t$ points. ∎

The prover tests the condition on its two multipliers, and starts again if it fails. With trace seeds, two adjacent rows have uniform multipliers unless some $\alpha_j$ lies in $K$. With two pairs of power seeds per line, the first two rows have uniform multipliers unless the two $\alpha$ of some line are equal. The resultant has degree $2e-2$ in the coefficients, so either way the prover restarts with probability below $3e/Q$.

The mask rows have values in $K$. For soundness we therefore treat all the rows as rows over $K$. If $K\ne B$, the extractor then solves $DU_i=P_i$ over $B$ for the tested rows on $S(g)$, by a fixed rule. A solution exists, as a component of the one over $K$, and the round-by-round bound stays. But the fractions for the tested rows alone need not be unique, so we lose extraction from a part of the domain.

For hiding we have only a sketch: a simulator would choose the two rows last, as it would an offset. How to mask $h$ and $g_2$ as well is open.

## 7. Attacks on our test

How much more could any proof gain? Here are three ways to cheat in our protocol, and the number of points that each passes.

**Linear algebra.** A prover with honest rows and a false claim can choose the $k_2$ coefficients of $g_2$ freely. The check $\Phi(g_2)=h(\zeta)$ uses up $c$ of them, and the rest let it pass $k_2-c$ points (Section 6 of [the multiplier page](reed-solomon-polynomial-multipliers.md)). With honest rows it can do little better. Unless $\zeta$ is bad, Theorem 3 there shows that $g_2$ differs from the honest polynomial, and so passes at most $k_2-1$ points.

**Buying poles.** The prover commits to fractions $U_i=P_i/D$, where $D$ has degree $d$ and no root in the domain and $`\deg P_i<k+d`$. It retries the seeds until $D$ divides $z\cdot P$. Its response is then a polynomial that agrees everywhere. It then searches sets of points for a $g_2$ that passes more of them.

[We ran this](../../code/short-proofs/small-field-agreement-sets/bought_poles.py) on toy fields, with $q=Q=64$ and $c=3$, and with $q=Q=256$ and $c=2$, for $0\le d\le r\le 3$. With random $P_i$ it needed about $Q^d$ tries. It passed $k_2+d-1$ points in 69 of 70 runs, and never more. So where the search is cheap, each pole buys a point, as the term $k_2+r$ in the threshold allows.

The search solves for $g_2$ on $k_2-c$ points, and hopes that the factor left over has its roots among the other points. Gaining $i\le c+d-1$ points in this way takes about $q^i/\binom{n-k_2+c}{i}$ tries, which roughly matches the toy runs, where $n$ is 56 or 60. In the example of Section 1 we estimate $2^{49}$ tries for the first point and $2^{99}$ for the second. A third takes $2^{149}$, and also needs a pole, at $2^{64}$ tries of the seeds. Each point is worth only 0.11 bits.

**Luck.** Random rows should have agreement sets of size $n'$ as long as $\binom{n}{n'}\ge Q^{n'-N}$. Suppose that the tested word is uniform on the largest such set. Count the pairs of a $g_2$ that meets the check and $k_2-c+i$ points that it passes. Their expected number is

```math
\binom{n'}{k_2-c+i}\,q^{-i}.
```

Our [first-moment estimate](../../code/short-proofs/small-field-agreement-sets/first_moment.py) takes the largest $i$ for which this exceeds the error that we allow in a round. It is a heuristic, and gives the prover unlimited computation to find such a $g_2$. For the example of Section 1 it gives 224 points, against 220 by linear algebra.

## 8. Numbers and limits

We take three parameter sets, or *shapes*, from [the multiplier page](reed-solomon-polynomial-multipliers.md). All use power seeds and the dual form. Shape 1 is a model with the sizes of that page's running example, and has an offset. Shapes 2 and 3 are sets 1 and 2 of its Section 8, which [a program](../../code/systems/sealed-cell-design/proof-system) proves and verifies. Each is the last *level* of a proof that repeatedly folds its data and commits to the result. Shape 2 is our example from Section 1.

| | Shape 1 | Shape 2 | Shape 3 |
|-|-|-|-|
| Points $n$ | 230,685 | 34,816 | 131,072 |
| $k$, $\mu$, $r$ | 414, 18, 105 | 200, 8, 37 | 448, 16, 92 |
| Rows $w$ | 211 | 24 | 48 |
| Bits in an element of $B$, $K$, $F$ | 32, 64, 128 | 64, 64, 192 | 64, 64, 192 |
| Queries $t$; bits of grinding | 13; 20 | 17; 18 | 16; 14 |
| Target, in bits per round | 128 | 132 | 132 |

A figure in bits is $-\log_2$ of one round's error, with ideal challenges, and with grinding included in the last round. Theorem 5 of the multiplier page turns such figures into the work of a classical attacker against a random oracle, and adds a term for collisions that limits 256-bit digests to about 128 bits. The program has a hash format of its own, which that theorem does not cover.

### Hypothesis (P) in the implemented level

[The verifier](../../code/shared/cell-prototype/prover/src/verify.rs) of shapes 2 and 3 follows Section 2, in its function `opening`. The row folds come first, and $\log_2\mu$ column folds follow, which is the order that Theorem 1 needs. Each $\theta_l$ and $\zeta$ has 192 bits, $g$ is hashed before $\theta_1$, and $h$ before $\zeta$. Every row is tested at every point, with no mask or offset.

Write $\mathrm{eq}(\theta;u)$ for the product of the fold weights that the bits of $u$ select. Then $`y''_u=\mathrm{eq}(\theta_{I+1},\ldots,\theta_{I'};u)`$. A row over $F$ is committed as three rows over $B$, so the row weights are $`\mathrm{eq}(\theta_1,\ldots,\theta_I;i)\,\mathsf{v}^j`$ for a basis $1,\mathsf{v},\mathsf{v}^2$ of $F$. These are independent over $B$, as (P) asks, though not over $F$. All $`\bar{d}_l`$ are 1.

The verifier divides $\hat{y}$ by $\prod(1+\theta_l)$, which does not depend on $\zeta$. It checks by inverses that this is nonzero, and that $\zeta\notin B+B\mathsf{v}$. One more challenge merges the tests at the points with the claim $h\in\mathcal{C}$, and sumchecks prove the result, as Section 4 of the multiplier page allows.

### With the protocol unchanged

Each entry below gives the threshold $\Theta$, and in parentheses the last round's bits. [We choose](../../code/short-proofs/small-field-agreement-sets/thresholds.py) $A$ and $\iota$ so that $\epsilon_1$ and the bad values that Theorem 1 adds each leave at least as many bits. The last two lines give the points passed by the attacks of Section 7.

| Option | Shape 1 | Shape 2 | Shape 3 |
|-|-|-|-|
| 1. Conceding short sets | 728 (128.0) | 324 (132.7) | 764 (132.8) |
| 2. Theorem 1 | no gain | 279 (136.4) | 645 (136.7) |
| First-moment estimate | 498 | 224 | 501 |
| Linear algebra | 481 (135.8) | 220 (142.2) | 492 (142.9) |

In option 1, $A=\Theta+1$. The multiplier page takes $A=781$ for shape 3 and gets 132.3 bits, but $A$ appears only in the analysis, so we compare with its best value. The first-moment estimate allows an error of $2^{-132}$, or in shape 1 the $2^{-121}$ of its round of $\zeta$.

Option 2 takes $A=326$ and $\iota=4$ in shape 2, and $A=767$ and $\iota=1$ in shape 3. The gain is paid for in the rounds over $F$. The round of $\zeta$ falls from 186.1 and 185.1 bits to 149.0 and 141.1, and the column rounds keep 141.0 and 141.6.

The gain is too small to drop a query, which is worth 7.0 and 7.7 bits, but at the target of 132 bits it lets the last round grind 4 bits less. It is also for one level only, and the first levels [still hold](../../code/systems/sealed-cell-design/round_errors.py) both proofs at 132.5 bits.

Most of the gain depends on Lemma 2. Without it we have $d_0=4$, and the thresholds are 305 and 756, a gain of only 1.5 and 0.2 bits. At any lower threshold, the column rounds would then have fewer bits than the last round. Deleting points matters much less: $\iota=0$ gives 281 and 646.

The two shapes are typical. The multiplier page lists 396 parameter sets for such a last level (its family 2). Given (P) for each, [we compute](../../code/short-proofs/small-field-agreement-sets/family.py) a median gain of 3.4 bits and a largest of 5.3, while 26 sets gain nothing.

Shape 1 shows where the method stops. It has $c=4$, so $d_0=9$, and the room that fractions need is more than a short set has. Even at the larger $A$ of option 7 below, where $r'=14$, the count of patterns would leave the round of $\zeta$ only 69 of its 128 bits.

### With changes to the protocol

The following options change the protocol, and their figures are computed. Each entry also gives the change in bytes of $g$, $g_2$ and the opened masks. [A second script](../../code/short-proofs/small-field-agreement-sets/options.py) has the values of $e$, $r$ and $A$ for options 4 to 7, and computes their entries.

| Option | Shape 1 | Shape 2 | Shape 3 |
|-|-|-|-|
| 3. Product form, with Corollary 1 | no gain | 270 (137.2), −56 | 622 (137.5), −120 |
| 4. Short multipliers, with two pairs of power seeds per line | 591 (131.9), −176 | 268 (137.4), −72 | 613 (137.8), −200 |
| 5. Short multipliers, with trace seeds | 579 (132.3), −240 | 263 (137.8), −88 | 600 (138.3), −240 |
| 6. As 5, in the product form | 572 (132.5), −308 | 251 (139.0), −144 | 567 (139.6), −368 |
| 7. As 6, with a 32-bit $K$ and a cubic $K'$ | 767 (127.0), −2,096 | 298 (134.8), −960 | 682 (135.4), −2,200 |

Options 4 and 5 concede short sets. Options 6 and 7 use Theorem 1 in shapes 2 and 3, and concede short sets in shape 1. From option 4 on, shape 1 replaces its offset by the two mask rows of Lemma 5.

In shapes 2 and 3, option 6 adds 2.6 and 3.0 bits to option 2, before rounding. It ends 1.6 and 1.8 bits above option 4, which needs only the multiplier page, and within about 4 bits of the linear-algebra attack on the product form, which costs 143.0 and 143.6 bits. It still cannot drop a query: with the same domain and grinding, one fewer would leave 131.9 and 131.8 bits. Theorem 1 is worth less once the multipliers are short. It gives the 1.1 and 1.3 bits between options 5 and 6, since in option 5 $A$ sets the threshold and the product form alone gains nothing.

Option 7 uses the fact that the domains lie in a 32-bit field, and trades bits for bytes. It doubles the number of rows in shapes 2 and 3, and leaves shape 1 one bit short of its target.

The changes have other costs.

- **Seeds.** Option 1 draws $2\rho$ elements of 64 bits. Option 6 draws $2e$ elements of 128 bits, which is 19 to 42% more, and option 7 draws $2e$ of 96 bits, which is 67 to 93% more. The new parameters ($e$, the nodes, $K'$, the masks and the form) must enter the first hash.
- **The verifier's work.** The product form takes $k_2$ products to compute $\Phi$, against $k_2/\mu$ for the dual form. With trace seeds, checking $g$ directly takes $(t+[K':K])e$ products per row, by a linear recurrence in $i$. That is 0.7 to 0.8 times option 1's $t\rho$ in option 6, and 1.4 to 1.5 times in option 7.
- **Sumchecks.** Shapes 2 and 3 instead prove that check by sumchecks, which the table does not count. The part of the sum that expands the seeds doubles. It also splits into one factor per variable only if $e$ is a power of two. Raising option 6's $e$ from 27 and 62 to 32 and 64 would give back 40 and 16 bytes.
- **Rounds over $F$.** In option 6, the round of $\zeta$ and the column rounds keep 152.9 bits in shape 2 and 145.0 in shape 3. In options 3 and 7 they keep at least 139.3 in these two shapes. That is more than the last round in each case.
- **Shape 1.** Its round of $\zeta$ has 121 bits, so options 4 to 6 need 11 or 12 bits of grinding there to match the last round. Its masks force a restart with probability below $2^{-23}$, even in option 7.

### Two questions

With one parameter, correlated agreement allows only $n'\bar{d}$ bad values, where Lemma 1 counts about $n'r'\bar{d}$ patterns. Does Bézout's inequality give about $(n'\bar{d})^v$ patterns for $v$ parameters? That would return some of the bits spent in the rounds over $F$.

In option 6, shapes 2 and 3 have reached the term $k_2+r$, which comes from long sets. Johnson's bound limits how many polynomials can match a word on a short set, down to about $\sqrt{Ak_2}$ matches. Can the threshold go much lower without a stronger bound of that kind?

## 9. Lean and related work

### Lean

[The Lean proofs](../../lean/short-proofs/small-field-agreement-sets) build on those of the multiplier page, and use only Lean's standard axioms. They cover Lemmas 1 to 4, proving their own substitutes for (G1) to (G3). They cover Lemma 5 as a statement that the map is onto (`masks`), and Theorem 2 without the uniqueness of the fractions. Theorem 1, its clause on parts of the domain, and Corollary 1 are checked for $c=3$ and $d_0=2$, when $g_2$ tests every row and $\Pi_0$ does not read $z$. The extractors' running time is not modeled, and that of Corollary 1 is the unique array with enough matches, not the decoder of its proof.

For a hand-written model of the level in shapes 2 and 3, Lean also proves Hypothesis (P) and the errors of option 2, rounded down to whole bits. This assumes that the scheme would be knowledge sound if it sent the array in the clear, and that later rounds soundly prove the merged equation. For a linear claim, the second assumption is itself proved for the final sumchecks. A relation with one witness meets the first at the sizes of shape 2. Option 6 is checked for the same two shapes, assuming that $\Pi_0$ is sound for fixed arrays and draws its weights by row folds and then column folds. Lean also shows that the product form of Theorem 1 is false without the independence that (P) asks of the row weights or of the column weights.

### Related work

Lemma 1 applies the argument by which [Rónyai, Babai and Ganapathy](https://doi.org/10.1090/s0894-0347-01-00367-8) count the zero patterns of a sequence of polynomials (2001) to Peterson's error locator.

For one parameter, [Ben-Sasson et al.](https://eprint.iacr.org/2020/654) (Theorem 6.1) and [Arnon, Chiesa, Fenzi and Yogev](https://eprint.iacr.org/2024/1586) (Corollary 4.11) have sharper bounds. [Dao, Kominers and Thaler](https://eprint.iacr.org/2026/2056) go past unique decoding by studying the components of the joint space of one challenge and a message (Lemmas 5.1 to 5.3). [Bordage, Chiesa, Guan and Manzur](https://eprint.iacr.org/2025/2051) handle several parameters by reducing them to lines, as does Lemma 7.1 of Dao, Kominers and Thaler. For a polynomial over $B$, that is the route from Section 1 whose error has $|B|$ in its denominator.

With a sumcheck's weights, our row step is a form of the tensor-based proximity gap of [Diamond and Posen](https://eprint.iacr.org/2023/630) (Theorem 3.1). For Reed–Solomon codes within unique decoding, [Diamond and Gruen](https://eprint.iacr.org/2024/1351) use an argument of [Angeris, Evans and Roh](https://eprint.iacr.org/2024/1399) to charge the code's length for each challenge (Corollary 3.7), as we do.

Our deletion of error points is dual to the shortening of agreement sets by [Jo](https://eprint.iacr.org/2026/1432) (Theorem 3.2), on which [Chojecki](https://eprint.iacr.org/2026/1463) builds (Theorem 6.2).

The check at $\zeta$ reduces modulo a random irreducible polynomial, which [Bois, Cascudo, Fiore and Kim](https://eprint.iacr.org/2020/1526) use as a homomorphic hash (Theorem 3). Soukhanov's [Hashcaster](https://github.com/morgana-proofs/hashcaster) uses conjugates to move claims between a field and its extension, as [Diamond and Posen](https://eprint.iacr.org/2024/504) explain.

Trace seeds are the small-bias generator of [Alon, Goldreich, Håstad and Peralta](https://doi.org/10.1002/rsa.3240030308), in the form given by [Ben-Sasson et al.](https://eprint.iacr.org/2016/324) (Lemma 2.5). The multiplier page already allows them, as its challenge S4. What Theorem 2 adds is that the equations reach every line.

## Appendix. Proof of Lemma 2

We move along the curve toward a place where some node $a_j$ runs into a pole of $\psi^{(j)}$. The Lagrange basis must blow up there, and its leading part is a single quadratic, which can cancel only two poles. But the leading part sees only one combination of the three conjugates, so we need three more steps.

Letters in this appendix are local. Write $\psi_j=\psi^{(j)}$ and $g=\sum\psi_jL_j$, and let $\ell_j$ be the leading coefficient of $L_j$. The indices $j,l,m$ are $0,1,2$ in some order. Suppose, for a contradiction, that $`\deg\Delta_{\psi}+\max(0,\deg\psi-d)\ge 3`$.

**Counting poles.** Read $\psi$, $L$ and $g$ as forms of degrees $d-2$, $2$ and $d$ on the projective line. For $\alpha\in\Omega^3$ with $\sum\alpha_j=0$, let $`\mathfrak{d}_{\alpha}`$ be the divisor of poles of $\alpha\cdot\psi=\sum\alpha_j\psi_j$. Its order at $\infty$ is the amount by which the degree exceeds $d-2$. Let $\mathfrak{d}$ be the least common multiple of the $`\mathfrak{d}_{\alpha}`$. Since

```math
\psi_0=g-(\psi_1-\psi_0)L_1-(\psi_2-\psi_0)L_2,
```

the differences account for all the poles and excess degree of $\psi$, and so $\deg\mathfrak{d}\ge 3$.

Conjugation fixes $\mathfrak{d}$, and maps $`\mathfrak{d}_{\alpha}`$ to $`\mathfrak{d}_{\alpha'}`$ with $`\alpha'_{j+1}=\alpha_j^q`$. Put $\gamma=(\psi_2-\psi_0)/(\psi_1-\psi_0)$. At a point of $\mathfrak{d}$ that is defined over $B$, the three differences $\psi_j-\psi_l$ have the same order, so $\gamma\ne 0,1,\infty$ there.

**Leading parts.** Let $a_j\to p_j$ at a place. The coefficients of $g$ are $\Omega$-combinations of those of $L$, and $g(a_j)=\psi_j(a_j)$. So $L$ has a pole at this place if $p_j$ is a finite pole of $\psi_j$, or if $p_j=\infty$ and $\deg\psi>d$. Such places exist by (G3).

Each $L_j$ is a scalar times a quadratic form whose roots tend to $p_l$ and $p_m$, and it stays finite unless $p_j$ is one of them. So at a pole of $L$, at least two of the $p_j$ meet. The leading part of $L$ is then $\alpha\varpi$, where $\sum\alpha_j=0$ and $\varpi$ is one quadratic form whose roots are the $p_j$. The leading part of $g$ shows that $\varpi$ clears the poles of $\alpha\cdot\psi$:

```math
\mathfrak{d}_{\alpha}\le(\varpi).
```

**(1) At every pole of $L$, the vector $\alpha$ has no zero entry, so all three $p_j$ meet.** Otherwise one difference $\psi_j-\psi_l$ has at most two poles, and by conjugation all three do. Taken in cyclic order they add up to zero, so the highest order at any point is attained twice, and $2\deg\mathfrak{d}\le 6$. A point over $B$ would count three times, which is too many. So $\mathfrak{d}=y_0+y_1+y_2$ is an orbit of conjugates, and we number it so that $\psi_j-\psi_l$ is regular just at $y_m$.

The residues of the $\psi_j$ at $y_m$ satisfy $e_j=e_l\ne e_m$. Since $g$ has no pole there, $e_j+(e_m-e_j)L_m(y_m)=0$. So $L_m(y_m)$ is a constant $\chi^{(m)}$, which is nonzero because the nodes are nonconstant.

Go to a place where $a_0\to y_1$. There $L$ has a pole, since otherwise $L_1(y_1)\to 0$. Every $`\mathfrak{d}_{\alpha}`$ with $\alpha\ne 0$ has two distinct points, so exactly one pair $p_j,p_l$ meets, and $(\varpi)=y_j+y_l$. Hence $(p_j)$ is $(y_1,y_2,y_2)$ or $(y_1,y_1,y_0)$. The limit of $L_0(y_0)$ in the first case, or the conjugate of the limit of $L_2(y_2)$ in the second, gives

```math
\chi\,(y_1-y_2)^2=(y_0-y_2)^2.
```

A place where $a_0\to y_2$ gives the same equation with right side $(y_0-y_1)^2$. So $y_1+y_2=2y_0$, and the trace $3y_0$ lies in $B$. The characteristic must then be 3, and $\chi=1$. Now $L_m-1$ has the roots $a_m$ and $y_m$, so $a_j+a_l-a_m=y_m$. Adding two of these equations shows that $2a_2$ is constant, a contradiction.

**(2) The fraction $\psi$ has no finite pole.** Take a pole of $L$ at which the $p_j$ meet at $y\ne\infty$. Put $\upsilon=a_1-a_0$ and $\tau\upsilon=a_2-a_0$, and let $\tau\to\tau_0$. Then $\alpha=(\tau_0-1,-\tau_0,1)$, so $\tau_0\ne 0,1,\infty$ by (1).

Since $`\mathfrak{d}_{\alpha}\le 2y`$, the difference $\psi_1-\psi_0$ has full order on the part of $\mathfrak{d}$ away from $y$. Multiply the identity

```math
L_1+\gamma L_2=(g-\psi_0)/(\psi_1-\psi_0)
```

by $\tau(1-\tau)\upsilon^2/(Y-a_0)^2$. Modulo that part of $\mathfrak{d}$, the term in $g$ vanishes, and we get

```math
\tau-\gamma=\upsilon\,\frac{\tau^2-\gamma}{Y-a_0}+O(\upsilon^2).\qquad(*)
```

In the limit, $\gamma$ is the scalar $\tau_0$ there. Dividing by $\upsilon$ then shows that $1/(Y-y)$ is a scalar there too, so that part has degree at most 1.

This applies at each finite pole, so there is only one. It lies in $B$, and we shift it to $y=0$. Two cases are left: $\mathfrak{d}\ge 3y$, or $\mathfrak{d}=2y+\infty$ and $\deg\psi=d+1$.

*A triple pole.* Let $\lambda\to 0$ be the largest of the $a_j$ at our place. Divide $Y$ and $a$ by $\lambda$, and work modulo $Y^3$. This leaves $\tau$ unchanged, so the new limits of the $a_j$ are all equal or all distinct. If they were distinct, the limit of the identity above would make a nonzero quadratic vanish modulo $Y^3$. So they all equal 1, and $`(*)`$ holds with $y=1$ and $\gamma=\gamma_0+\gamma_1\lambda Y+\gamma_2\lambda^2Y^2$. Comparing coefficients, $\gamma_1\lambda/\upsilon$ and $\gamma_2\lambda^2/\upsilon$ have the same finite nonzero limit. That is impossible, since $\lambda\to 0$.

*A double pole and one at infinity.* At a place where $a_0\to\infty$ we have $\varpi=1$, so $\gamma$ is a constant $\gamma_0$ modulo $Y^2$. The identity above then gives

```math
e_0+e_1Y+L_1+\gamma_0L_2=sY^2,
```

with constants $e_0,e_1$ and $s=\ell_1+\gamma_0\ell_2$. Setting $Y=a_j$ shows that $s$ is not constant, and that the $a_j$ are finite wherever $s\ne 0$. The vanishing of the term $Y^{d+1}$ in $g$ says that $\ell_1+\gamma(\infty)\ell_2$ is a nonzero constant $s_0$. So at a place where $s\to s_0$ we have $\ell_2\to 0$. That is impossible while the $a_j$ are finite.

**(3) Nor can $\psi$ be a polynomial.** It would have degree at least $d+3$. Take a place where some $a_j$ has a pole, and let the largest order of these poles be $i$. Since $g(a_j)=\psi_j(a_j)$, the basis $L$ has a pole of order at least $3i$. So some $\ell_j\to\infty$, and some difference, say $a_1-a_2$, tends to 0.

By (1), all the $a_j$ tend to infinity, and $\alpha_0/\alpha_1$ is finite and nonzero. It is the limit of

```math
\frac{L_0(0)}{L_1(0)}=\frac{a_1(a_2-a_1)}{a_0(a_0-a_2)},
```

so $a_0(a_0-a_2)/a_1\to 0$. Hence $a_0/a_1\to 1$ and $a_0-a_2\to 0$. This holds at every pole of the $a_j$, so the nonzero function $a_1-a_0$ has a zero and no pole, which contradicts (G3). ∎
