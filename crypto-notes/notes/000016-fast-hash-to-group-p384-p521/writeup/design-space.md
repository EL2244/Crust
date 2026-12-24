# The design space

The cost of a map from uniform bytes to the group is made up of powers in $\mathbb F_p$ (several hundred products each), Legendre symbols or inversions by division steps (a fraction of a power), and the products around them. This chapter surveys what is possible with one power. It begins with the total branch, which underlies most of the maps, and shows why neither one field element nor one square root alone can give a uniform point by algebraic formulas of bounded degree. After that it sorts the maps that use one power and no symbol (partly by a heuristic count) and describes the alternatives to the two maps of the [specification](spec.md). The sources of the ideas and the published methods are in [related-work.md](related-work.md).

Notation is that of [proofs.md](proofs.md): $p\equiv3\pmod4$, $ab\ne0$, $N=p+1-\tau$ odd, $\Delta$ the statistical distance from uniform on uniform field elements, $\psi$ a character of $E(\mathbb F_p)$, $B=-b/(4a)$; other letters are local to their section. Lemmas, propositions and theorems with a two-part number are those of proofs.md, and so are the two covers of $E$ in each branch $\varepsilon=\pm1$ of the fourth-root map, $\varphi_\varepsilon:H_\varepsilon\to E$ from genus 2 and $F_\varepsilon:C_\varepsilon\to E$ from genus 6 ([section 2.2](proofs.md#22-two-curves-over-the-curve-in-each-branch)). Forms A to D and the lines of DERIVE are those of [section 3](spec.md#3-the-function) of the specification; ROOT, SQRT2 and the lines of the fourth-root map are those of [section 7](spec.md#7-the-fourth-root-map).

M, S and C are products, squarings and products by curve constants; sums and products by small integers are not counted. A complete addition ([Renes, Costello and Batina](references.md#rcb16)) is 12M + 2C, and all counts are for $a=-3$. Timings are in [bench/RESULTS.md](../bench/RESULTS.md).

Results are marked as proved (in Lean, for $a=-3$, by a name in [Challenge.lean](../lean/Challenge.lean)), argued (a proof, a sketch or a heuristic on paper), checked (symbolically) or tested (on small curves and samples) by a program in [code/explore](../code/explore), or quoted. Names under `Code` concern the text of the C, given the contracts of the field routines ([SOUNDNESS.md](../SOUNDNESS.md#code)). Where Lean has a weaker constant than the paper proof, both are given.

The table compares the maps from two field elements to one point.

| Map | Curves | Powers | Symbols | Products outside | Bound on $\Delta\sqrt p$ | $\Delta\sqrt p$ seen |
|---|---|---|---|---|---|---|
| DERIVE | both | 1 | 1 | 4M + 5S + 3C | $\lvert\tau\rvert/(4\sqrt p)$: 0.055, 0.063 | 0.08 to 0.48 (other $\tau$) |
| [Total branch twice](#the-order-3-map-and-the-total-branch) | both | 2 | 0 | 18M + 6S + 6C | 0.71 | 0.21 to 0.28 |
| Simplified SWU twice (RFC 9380) | both | 2 | 0 | 30M + 10S + 8C | 7.07 | 0.92 to 1.27 |
| Fourth-root map | both | 1 | 0 | 31M + 9S + 6C | 1.41 | 0.34 to 0.44 |
| [Sixth-root map](#the-sixth-root-map) | P-384 | 1 | 0 | 24M + 8S + 5C | 1.00 | 0.19 to 0.33 |
| [Two-symbol map](#two-symbols) | both | 1 | 2 | 14M + 13S + 3C | 11 | 0.61 to 0.72 |

Outputs are projective. The products are those of the C ([results/counts.txt](../results/counts.txt); proved of its portable text: `Code.counts`); they include the addition where there is one and exclude the two that reduce the wide inputs of simplified SWU on P-384.

The bounds are leading terms. For DERIVE the term is exact and curve-dependent (values for P-384 and P-521). Those of DERIVE, the total branch twice and the fourth-root map are proved (`bias_onPairs_sharp`, `Sums.bias_twice`, `FourthRoot.bias_onPairs`), while this chapter argues the others. Simplified SWU has, up to $O(1)$ inputs, the law of $`F_+`$ on $`C_+`$ ([below](#the-order-4-map)), which makes its bound Lemma 2.10 with the $3p$ collisions of Theorem 3.2. The last column is exhaustive over six curves of prime order with $p\equiv23\pmod{24}$ from 167 to 359 ([tested](../code/explore/comparison.py)); a random function on $p^2$ inputs gives 0.40.

## The order-3 map and the total branch

An encoding by one square root rests on two abscissae $x(u)$, $x'(u)$ such that $-g(x)g(x')$ is a square in $\mathbb F_p(u)$: then one of the two is on the curve, and the power $A^{(p+1)/4}$ returns a root that serves either. On a curve of odd order the pair comes from a symmetry of $g$ itself. The Möbius map of order 3 that cycles the roots of $g$ is defined over $\mathbb F_p$. In the coordinate $x=x_0+\eta W$, where $g(x)=\eta^3c(W)$ and $\eta$ is a square, it is $W\mapsto1-1/W$, with $c(1-1/W)=-c(W)/W^3$ ([Lemma 1.1](proofs.md#11-the-order-3-map)). Taking $W=t^2$ gives the total branch (proved: `tiles`, `Sums.total_branch`). The radicand is a polynomial, so no quotient goes under the root, there is no exceptional input, and on P-521 the power is 519 squarings.

**Covers.** For $\delta=\pm1$ the curve $y^2=c(\delta u^2)$ has two elliptic quotients. One is $y^2=c(W)$, which is $E$. The other is $Y^2=\delta Wc(W)$, which the order-3 map turns into $Y^2=-\delta c(W)$: the quadratic twist $E'$ for $\delta=1$ and $E$ for $\delta=-1$. So $`H_+:y^2=c(u^2)`$ and its twist $`H_-`$ have Jacobians isogenous to $E\times E'$, of trace 0, and both map to $E$ with degree 2; this is the total branch. The curve $y^2=c(-s^2)$ has Jacobian isogenous to $E\times E$, of trace $2\tau$; it maps to $E$ in two ways and its twist does not map to $E$ at all. This is the branch that needs a symbol, and Lemma 1.2 is the point count of these curves (argued: proof).

**Degree 2 is the least possible.** If $y^2=h(u)$ and $y^2=-h(u)$ both cover $E$, they do not have genus 1: their Jacobians would be quadratic twists of each other and both isogenous to $E$, which forces $\tau=-\tau$, while $\tau$ is odd. So the genus is at least 2 and both maps have degree at least 2 (argued: proof).

**The missing quarter.** The fibres of the total branch have sizes 0, 1 and 2 on about a quarter, a half and a quarter of the points ([Proposition 2.12](proofs.md#26-the-total-branch-added-to-another-map); proved: `Sums.total_alone`, `Sums.total_preimages`), so its image is $3/4$ of the group, against $3/8$ for simplified SWU and $5/8$ for Icart's map ([table below](#one-field-element)). The missing quarter belongs to the order-3 map. For $W\ne0,1$ let $(\alpha,\beta,\gamma)$ be the characters of $W$, $1-W$ and $c(W)$; the points that are missed have $(-,-,+)$. The map sends them to $(-\alpha\beta,\alpha,-\alpha\gamma)$, so there are two kinds of orbits:

```math
(+,+,\gamma)\mapsto(-,+,-\gamma)\mapsto(+,-,-\gamma)\mapsto(+,+,\gamma),\qquad(-,-,\gamma)\mapsto(-,-,\gamma).
```

On an orbit of the second kind all abscissae are on the curve or none is. A rule that chooses between two members of an orbit because exactly one is on the curve never reaches these points (argued: proof; [tested](../code/explore/total_branch.py)).

**Two copies and an addition.** The sum of two copies is the shape of the maps of [RFC 9496](references.md#rfc9496) and [RFC 9380](references.md#rfc9380). It costs two independent powers and a complete addition, and has $\Delta\le1/\sqrt{2p}+O(1/p)$ (Proposition 2.12; proved: `Sums.bias_twice`, and from bytes on the two curves `Sums.twice_numbers`). The proposition also bounds the total branch plus any other map, simplified SWU among them. Form A of DERIVE also runs two independent powers and needs no addition.

## One symbol

A finite point $(x,y)$ has two sources, $W_1=(x-x_0)/\eta$ and $W_2=1/(1-W_1)$, which the order-3 map sends to $W_1$. The total branch reaches it from the sources that are squares. The sources that are not squares have the form $-s^2$, and they lie on the curve with Jacobian $E\times E$, whose two maps to $E$ reach the point from $W_1$ and from $W_2$. A symbol on $s$, which is *good* if $c(-s^2)$ is a square, decides between the two kinds of source, and each carries about $p/2$ inputs ([Theorem 1.4](proofs.md#14-preimages-of-a-point)). This is DERIVE, and its error is the excess $\tau$ of the number of $s$ that are not good over $(p-1)/2$ ([Theorem 1.6](proofs.md#15-classes-of-points-and-the-distance)).

The following sections show why this shape is hard to shorten. For algebraic maps of bounded degree the second element is needed, and with one square root the symbol cannot be dropped. The maps here that put a root of higher order in place of the symbol add two points.

## One field element

A map from one field element, with $p$ inputs and about $p$ points, would be the cheapest of all. It cannot be close to uniform when it is given by algebraic formulas of bounded degree. [Tibouchi](references.md#tib14b) proved that maps of Icart's type, where the points of one curve are in bijection with the inputs, cannot be almost surjective unless $E$ is supersingular. The same idea applies to any number of branches.

**The class of maps.** A *one-element map* of complexity $d$ is given by smooth, projective, geometrically irreducible curves $X_1,\dots,X_k$ over $\mathbb F_p$, weights $m_i\ge1$, non-constant morphisms $\pi_i:X_i\to\mathbb P^1$ and morphisms $h_i:X_i\to E$, with $k$, the weights, the genera and the degrees at most $d$, such that

```math
\sum_i m_i\,\#\{Q\in X_i(\mathbb F_p):\pi_i(Q)=t\}=m\qquad\text{for all but } d \text{ values } t\in\mathbb F_p .
```

On input $t$ the map picks one of these points $Q$, with probability $m_i/m$, and returns $h_i(Q)$. This covers formulas with radicals, branches selected by power residue symbols of rational functions of $t$ (adjoin the root, one curve for each class), the root that a power returns (for the square root that is itself a square, adjoin a fourth root), and any bounded number of further random bits. It covers a parity of $t$ that only chooses between $t$ and $-t$: the total branch has the law of $`X=H_+\sqcup H_-`$ with $m=2$. It does not cover formulas whose degree grows with $p$, or other uses of the bits of $t$.

**Theorem 1** (argued: [proof](#proof-of-theorem-1)). There are $`c,C>0`$ depending only on $d$ such that, for $`p>d`$ and $\tau\ne0$, every one-element map of complexity $d$ has $\Delta\ge c-C/\sqrt p$.

Let $\theta'(P)$ be the weighted number of rational points of the $X_i$ above $P$. By the Chebotarev density theorem it takes finitely many values, each on a fixed fraction of the points, so a small distance needs it to be constant. Counting the points of the $X_i$ over extension fields, once from the line and once from $E$, then forces $\tau=0$. The constant does not depend on the size of $\tau$; a curve of odd order has odd $\tau$, so it is ordinary. For $\tau=0$ the statement fails: the cube root on $y^2=x^3+b$, $p\equiv2\pmod3$, is a bijection. The proof gives the limit of the distance, the mean of $|\theta'-m|/2m$ (tested, [one_element.py](../code/explore/one_element.py)):

| map | preimages of a point, with frequencies | $\Delta$ |
|---|---|---|
| total branch | 0, 1, 2 with 1/4, 1/2, 1/4 | 1/4 (proved: `Sums.total_alone`) |
| Icart | 0, 1, 2, 4 with 3/8, 1/3, 1/4, 1/24 | 3/8 |
| simplified SWU, sign from the parity of $u$ | 0, 2, 4 with 5/8, 1/4, 1/8 | 5/8 |
| total branch or Icart, chosen by a bit | the convolution of the two laws | 11/48 |

DERIVE sits on the other side of the theorem. Its four covers of $E$ have $\theta'=(1+\chi(W_1))+(1+\chi(W_2))+(1-\chi(W_1))+(1-\chi(W_2))=4$, constant over $E$; over the input line the count is not constant, and the second field element makes up for the inputs on which the first gives no point.

## One square root and no symbol

More input elements do not help if the only irrational step is one square root. Let $u\in\mathbb F_p^k$, let $A(u)$ be a rational function and $y=A^{(p+1)/4}$, so that $y^2=\varepsilon A$, and let the output be $f_\varepsilon(u,y)$ for rational maps $f_\pm$ from $S_\pm:y^2=\pm A(u)$ to $E$. Independent random bits may choose $A$ and $f_\pm$ from a list, and the parity of an input $u_j$ may choose $f_\varepsilon$ if $A$ and the alternatives use $u_j$ only through $u_j^2$, since the law is then the same mixture. Let $d$ bound $k$, the number of bits and all degrees.

**Theorem 2** (argued: [proof](#proof-of-theorem-2)). For $N$ odd, such a map has $\Delta\ge c-C/\sqrt p$ with $`c,C>0`$ depending only on $d$.

Up to a translation, the abscissa in each branch is a rational function $\lambda_\varepsilon(u)$ with $g(\lambda_\varepsilon)$ equal to $\varepsilon A$ times a square. So $`(\lambda_+,\lambda_-)`$ maps $\mathbb P^k$ to the Kummer surface $-t^2=g(x)g(x')$ of $E$ and its quadratic twist. This is a K3 surface, which no separable map from $\mathbb P^k$ dominates, so the image is one of its rational curves. The map then depends on one parameter and Theorem 1 applies; simplified SWU and the total branch are two such curves. A uniform map of bounded degree that uses no other bits of $u$ therefore needs a second root, a residue symbol, or a root of higher order.

## Maps with one power

Let the one power be a root of order $n$: $r^n=\varepsilon c(u)$, where the radicand $c$ is any rational function, $\varepsilon$ runs over the classes of $`\mathbb F_p^*`$ modulo $n$-th powers and is read back by a comparison, and the output is $f_\varepsilon(u,r)$ for rational maps $f_\varepsilon:S_\varepsilon\to E$; take $n$ minimal, so that the covers are irreducible, and allow bits as before. Over $`\overline{\mathbb F}_p`$ the covers $S_\varepsilon$ are one cyclic cover $S$ of $\mathbb P^k$, with deck map $\sigma:r\mapsto\zeta_n r$. The maps $S\to E$ modulo constants form a lattice $`M=\mathrm{Hom}(\mathrm{Alb}\,S,E)`$ on which $\sigma$ acts without fixed vectors. So $`nf_\varepsilon=\sum_{e\mid n,\,e>1}f_{\varepsilon,e}`$, where the *part* of order $e$ is killed by the cyclotomic polynomial $\Phi_e(\sigma)$ and depends on $r$ through $r^{n/e}$.

**Theorem 3** (argued: [proof](#proof-of-theorem-3) for $N$ odd, $`e\in\{2,3,4,6\}`$, $p\equiv-1\pmod e$ and $p$ large against the degrees; sketch in characteristic 0 otherwise). For each order $e$ there is one function $\lambda_e(u)$, the *pencil* of order $e$, the same for all branches, such that the parts of order $e$ factor through cyclic covers $`T_{\varepsilon,e}:\rho^e=\varepsilon\,C_e(\lambda_e)`$ of the $\lambda_e$-line.

The reason is that of Theorem 2: two independent pencils of one order would give a regular 2-form on $\mathbb P^k$. If all the $\lambda_e$ that occur are algebraically dependent, the map has, up to $O(p^{-1/2})$, the law of a one-element map as in Theorem 2 (adjoin a further root to describe the root that the power returns); in particular one cube root alone, for $p\equiv2\pmod3$, is not uniform. Otherwise each branch either adds points from two or more pencils of different orders or uses one pencil, and the branches of the second kind must together cover $E$ evenly. The fourth-, sixth- and twelfth-root maps add in every branch: their point addition can be merged with the rest of the formulas, but it is part of the structure. Whether branches with one pencil each can cover $E$ evenly is open; [the curves used here cannot](#what-does-not-work).

**Which orders occur** (argued: heuristic, a dimension count in characteristic 0). A part of order $e$ is a rational curve on $(E\otimes\mathbb Z[\zeta_e])/\mu_e$. For $e=2$ this is the $x$-line, and for $e=3,4,6$ it is a K3 surface. In general, cyclic covers of degree $e$ with $m$ branch points move in $m-3$ dimensions. The new part of the Jacobian has signature $(r_j,s_j)$ with $r_j+s_j=m-2$ at each of the $\varphi(e)/2$ pairs $\pm j$, and containing $\varrho$ copies of $E\otimes\mathbb Z[\zeta_e]$ for a given $E$ has codimension $`\sum_j\bigl(r_js_j-(r_j-\varrho)(s_j-\varrho)\bigr)=\tfrac{\varphi(e)}2\,\varrho\,(m-2-\varrho)`$, with $m-2\ge2\varrho$.

For $\varrho=1$ the expected dimension is $(m-3)(1-\varphi(e)/2)$. It is zero for $e=3,4,6$ and negative for all larger $\varphi(e)$. The rigid covers with $m=3$ are a separate case: they reach only curves $E$ with complex multiplication in $\mathbb Q(\zeta_e)$. Letting $E$ vary adds one dimension, which leaves isolated $j$-invariants for $\varphi(e)=4$, $m=4$. For $\varrho\ge2$ the expected dimension is negative for every $e\geq3$. So formulas that work for all $(a,b)$ are expected for the orders 2, 3, 4 and 6 only, with $\varrho=1$ for $`e>2`$. Over $\mathbb F_p$ this reads: the parts of order $e$ have rank one over $\mathrm{End}(E)\otimes\mathbb Z[\zeta_e]$.

**Which branches reach the curve** (argued: proof, for $e=3,4,6$; the case $p\equiv1\pmod e$ assumes rank one). Frobenius acts on the parts of order $e$ by an isometry $\Phi$ of the degree form, and the maps defined over $\mathbb F_p$ on the twists $T_\varepsilon$ are the fixed vectors of the $\Phi\sigma^i$. Let $p\equiv-1\pmod e$. On the lattice $\mathbb Z[\sigma]f\cong\mathbb Z[\zeta_e]$ of a part $f$ defined over $\mathbb F_p$, each $\Phi\sigma^i$ is a reflection $v\mapsto\text{unit}\cdot\bar v$, so every twist maps to $E$. If $d$ is the least degree in the lattice, the two twists have maps of degrees $d$ and $2d$ for $e=4$ (fixed vectors $1$ or $i$, and $1\pm i$), and $d$ and $3d$ for $e=6$.

If $p\equiv1\pmod e$, then $\Phi$ commutes with $\sigma$ and $\mathrm{End}(E)$, so in rank one it is a scalar when $\tau^2-4p$ is not $-3$ or $-4$ times a square, as on both curves, and at most one of the $e$ twists maps to $E$. With the dimension count this gives, for maps that add in every branch:

| | P-384, $p\equiv23\pmod{24}$ | P-521, $p\equiv7\pmod{24}$ |
|---|---|---|
| orders that can reach $E$ in every branch | 2, 3, 4, 6 | 2, 4 |
| pairs, with the order of the root | (2,3), (2,6), (3,6): 6; (2,4): 4; (3,4), (4,6): 12 | (2,4): 4 |

The pair (2,4) is the fourth-root map and (2,3) is the [sixth-root map](#the-sixth-root-map); the [twelfth-root map](#the-twelfth-root-map) combines the orders 2, 3 and 4. In all three the total branch is the part of order 2. A map without any selection needs odd $n$, for which no order but 3 passes the count, and that order gives one pencil; hence one selection on $\varepsilon$ is expected to remain.

## The order-4 map

For coprime orders the radicands are independent: for any $A$ and $h$, the sixth root of $A^4h^3$ contains the cube root of $A$ and the square root of $\pm h$ ([Hamburg](references.md#ham12), section 2.3). For the pair (2,4) they are coupled, since $c\equiv A(\lambda_2)$ modulo squares and $c\equiv C(\lambda_4)$ modulo fourth powers, where $A$ and $C$ are the $C_2$ and $C_4$ of Theorem 3. The curve $z^2=\varepsilon C(\lambda_4)$ must have genus 0; otherwise its 1-form and the pull-back of $dx/y$ by $f_{\varepsilon,2}$ are both odd under $\sigma$, their product vanishes, and the two pencils coincide. So $C$ has exactly two zeros or poles of odd order, its *odd points*. When they are rational, put them at $0$ and $\infty$ of the coordinate $s=\lambda_4$: then $`C=s\,q(s)^2`$, $z^2=\varepsilon s$, and the *curve of order 4*, the cover $T_{\varepsilon,4}$, is

```math
w^2=z\,q(\varepsilon z^2),\qquad\sigma(z,w)=(-z,iw).
```

The radicand is odd in $z$, as in the encoding of [Fouque and Tibouchi](references.md#ft10b); the surface $s=A(u)v^2$ coupling the two pencils is rational. The missing piece is an odd curve that maps to $E$.

Simplified SWU ([Brier et al.](references.md#bci10), section 7), with $-1$ as its non-square, provides one. Its two abscissae are exchanged by $u\mapsto1/u$, which is $z\mapsto-z$ in the coordinate $u=(1+z)/(1-z)$, a substitution of the form in [Fouque, Joux and Tibouchi](references.md#fjt13), and its radicand becomes $zq(z^2)$ with $q$ as in line 3 of the fourth-root map. Its map to $E$ is $`F_+`$, of degree 4. On the other twist the fixed vector is $`F_++F_+\sigma`$, of degree 8: the point is computed over $\mathbb F_p(i)$ at $iz$, and $`F_-`$ is its trace ([Lemmas 2.3 and 2.4](proofs.md#22-two-curves-over-the-curve-in-each-branch)).

**Theorem 4** (argued: [proof](#proof-of-theorem-4); tested by a search over $\mathbb F_7$ and $\mathbb F_{11}$, [order_four.py](../code/explore/order_four.py)). Let $p\equiv3\pmod4$, $`p>3`$, $ab\ne0$, $N$ odd, and let $F$ be a non-constant map over $\mathbb F_p$ from a curve $`T:w^2=z\,\tilde q(z^2)`$ to $E$, of degree $d$. Then $d\ge4$, and if $d=4$, then $F$ is $`\pm F_+`$ up to a translation on $E$ and a scaling of $z$.

The proof sorts the possible $X=x\circ F$ by how $z\mapsto-z$ pairs the roots of the three conjugate polynomials whose product is the numerator of $g(X)$; a key step is that $\Lambda(P)=\sum_{F(Q)=P}F(\sigma Q)$ vanishes. If the two odd points of $C$ are conjugate, the degree is at least 5, and in rank one the degree 8 is the least on the other twist, for P-384 and P-521 (argued: [proof](#complements-to-theorem-4)).

The picture behind the theorem is the K3 surface $(E\times E)/\langle(P,P')\mapsto(P',-P)\rangle$, the double plane $Y^2=g(x)g(x')(x-x')^2$ in the coordinates $s_1=x+x'$, $s_2=xx'$, branched along the conic $x=x'$ and four of its tangent lines. The conics $s_2(s_1+4B)-4Bs_1^2+(\kappa-4B)(s_2-s_1^2-a)=0$ pass through the three points $(-e_k,e_k^2+a)$, for the roots $e_k$ of $g$, and lift to a pencil of curves of genus 1. They meet $x=x'$ in a cubic of discriminant $`-432\,(a\kappa+b)\,g(\kappa)`$ ([checked](../code/explore/order_four.py)). The roots of $g$ give pairs of lines, and $\kappa=-b/a=4B$ is the nodal member, which is the curve of simplified SWU.

**Order 3** (argued: proof). Let $p\equiv2\pmod3$ and $\tau\not\equiv0\pmod 3$, as for P-384, and let $F:T\to E$ have degree $d$ on a curve $T:\rho^3=C(\lambda)$ with $m$ branch points, so of genus $m-2$. Then $d\ge4$, so the map of [Icart](references.md#ica09) has the least degree; [Couveignes and Kammerer](references.md#ck12) describe such curves as rational curves on a K3 surface. As $3\nmid N$, translate so that $F+F\sigma+F\sigma^2=O$. The endomorphism $`h=F_*(F\sigma)^*`$ is defined over $\mathbb F_p$ ($E$ is ordinary), and Frobenius takes it to its dual, so $h\in\mathbb Z$; from $d=\deg(F+F\sigma)=2d+2h$, $d$ is even. Let $d=2$. The branch points map to $E[3]$, where Frobenius has the irreducible characteristic polynomial $X^2-\tau X-1$ and permutes the eight non-zero points in one cycle. So either all branch points lie over $O$ and $m\le2$, which is genus 0, or $m\ge8$ and the genus is at least 6. But $F$ and $F\sigma$ give two subfields of index 2 and genus 1, different because $h=-1$ is not twice an automorphism, and the Castelnuovo–Severi inequality bounds the genus by 5.

## The sixth-root map

For $p\equiv11\pmod{12}$ cubing is a bijection, and one power gives a cube root and a square root together. [Koshelev](references.md#kos24b) (section 2.1) uses this to add the map of [Icart](references.md#ica09) and simplified SWU with a single sixth root; P-384 has such a $p$. When the total branch is used as the square-root map, both radicands are polynomials and no inversion is needed around the power.

Let $a=-3$ and $3\nmid N$. Icart's map at $u=3t$ is $I(t)=(\varrho+6t^3:3t\varrho+9t^4-1:2t)$, where $\varrho^3=A=2t(1-4bt^2+18t^4-27t^8)$. The second factor of $A$ is $-\psi_3(3t^2)/9$ for the division polynomial $\psi_3$. It has no root: a root would give a point of order 3 on $E$ or on its twist, and $N(p+1+\tau)\equiv-\tau^2\pmod3$ with $N\equiv-\tau$. Put $h=g(x_0+\eta u^2)$, $y=h^{(p+1)/4}$, $c=A^4h^3$ and $z=c^{(p+1)/12}$. Then $z^6=\varepsilon c$ with $\varepsilon=\chi(h)$, $\varepsilon z^2=Ah\varrho$ and $z^3=\varepsilon A^2hy$. The factors $Ah$ and $A^2h$ go into the denominators.

~~~
SIXTH(t, u):                        # = I(t) + total branch at u, t as after line 1
  1  t = CMOV(t, 1, t == 0);   T = t^2;   A = 2*t*(1 - 4*b*T + 18*T^2 - 27*T^4)
  2  x = X0 + ETA*u^2;   k = A*g(x);   l = A*k;   c = k^2*l
  3  z = c^((p+1)/12);   sq = (z^6 == c);   r = CNEG(z^2, NOT sq)
  4  i = t*k;   w = 3*T*i;   P1 = (r + 2*w : 3*t*(r + w) - k : 2*i)
  5  f = l*CMOV(-u, 1, sq)
     P2 = (f*CMOV(X1*u^2 - ETA, x, sq) : CNEG(z^3, sq AND odd(u)) : f*CMOV(u^2, 1, sq))
  6  return P1 + P2                 # complete addition
~~~

The listing is total and returns the sum, and the C computes it with the counts below (proved: `Sums.icart`, `Sums.sixth_root`, `Code.sixth_root`, `Code.counts`; [tested](../code/explore/sixth_root.py)).

**Cost.** On P-384 the exponent costs 380S + 14M, so the map needs 431 products in all, against 440 for the fourth-root map (380S + 14M and 46 outside). The saving is 2%, for a map that P-521 cannot use.

**Distance.** The output is a sum of two independent one-element maps, so [Proposition 2.12](proofs.md#26-the-total-branch-added-to-another-map) applies with the number $c_I$ of collisions of $I$. The preimages $t\ne0$ of $(x,y)$ are roots of $9t^4-6xt^2+2yt+1$, so $c_I\le4p+5$ and $\Delta\le\sqrt{3/p}+O(1/p)$, which is $2^{-191.2}$ (proved, with $2\sqrt p+3$ for the proposition's $2\sqrt p+\sqrt2$: `Sums.bias_sixth_root` and, from bytes, `Sums.sixth_root_numbers`). In fact $c_I\le2p+62\sqrt p+21$ (argued: [proof](#collisions-of-icarts-map)), which gives $\Delta\le(1+o(1))/\sqrt p$, about $2^{-192.0}$. The monodromy group of the quartic is $S_4$, which gives the image size $5/8$ (quoted: [Farashahi, Shparlinski and Voloch](references.md#fsv09); [Fouque and Tibouchi](references.md#ft10a)).

**Inverse.** Draw $t$ and a bit $j$, and invert the total branch at $P-I(t)$, or $P-I(1)$ for $t=0$, through the source $W_{j+1}$; the parity of $u$ or its sign is then fixed by the ordinate. Accepted pairs $(t,j)$ correspond one to one to preimages, so a try succeeds with probability $p/(2N)$ on average over $P$, and Icart's quartic is never solved (proved for $p\equiv7\pmod8$ and the total branch plus any map: `Sums.inverse`, `Sums.inverse_mean`; tested).

## Several points from nested roots

A fourth root gives two points, whose sum is one output. With $k+1$ points, adding one of them to each of the others gives $k$ outputs that are jointly close to uniform.

**Lemma** (argued: proof). Let $X_0,\dots,X_k$ be independent random points. Let $\beta_i$ bound $`\lvert\mathbb E\,\psi(X_i)\rvert`$ for $\psi\ne1$, and let $\gamma_i=N\cdot\Pr[X_i=X_i']-1$ for an independent copy $X_i'$. Then the distance $\Delta$ of $(X_1+X_0,\dots,X_k+X_0)$ from uniform on $E(\mathbb F_p)^k$ satisfies

```math
4\Delta^2\le\sum_{J\subseteq\{0,\dots,k\},\ |J|\ge2}\ \min_{j\in J}\ \beta_j^2\prod_{i\in J\setminus\{j\}}\gamma_i .
```

*Proof.* By Cauchy–Schwarz and Parseval, $4\Delta^2$ is at most the sum over nontrivial $(\psi_1,\dots,\psi_k)$ of $`\prod_{i=0}^k\lvert\mathbb E\,\psi_i(X_i)\rvert^2`$ with $\psi_0=\psi_1\cdots\psi_k$. The set $J$ of $i$ with $\psi_i\ne1$ has at least two elements, and for each $j\in J$ the other characters determine $\psi_j$. Bound the factor $j$ by $\beta_j^2$ and sum the others freely; $`\sum_{\psi\ne1}\lvert\mathbb E\,\psi(X_i)\rvert^2=\gamma_i`$. ∎

For $uv\ne0$ and given the branch $\varepsilon$, the pair $(P_1,P_2)$ of the fourth-root map has the law of the images under $\varphi_\varepsilon$ and $F_\varepsilon$ of independent uniform points of $H_\varepsilon^\circ$ and $C_\varepsilon^\circ$, the affine points with $u\ne0$ and $z\ne0$ (the proof of Lemma 2.6 counts pairs). Likewise the total branch has the law of $\varphi_\varepsilon$. The distance is at most the largest over the branches, plus $O(1/p)$. At leading order $(\beta\sqrt p,\gamma)$ is $(2,1)$ for $\varphi_\varepsilon$, $(10,2)$ for $F_\varepsilon$ (genus 6, and $3p$ collisions by Theorem 3.2) and $(12,1)$ for $I$ (genus 7). Weil's bound applies because a character that became trivial along a map of degree 4 or 8 would have order dividing that degree, and $N$ is odd.

Two fourth roots give four points and three outputs with $\Delta\le8.7/\sqrt p$, and two sixth roots give three outputs with $\Delta\le6.8/\sqrt p$, both up to lower terms. For two fourth roots, $\Delta\sqrt p$ is 0.8 to 1.6 on curves with $`p<60`$ ([tested](../code/explore/several_points.py)). With $m$ powers there are $2m-1$ outputs, so the cost tends to half a power for each.

Here one message is hashed to $E^k$, for example to derive several generators together; unrelated messages are not batched. The constant grows exponentially with $k$. Because the inverse can choose only one point freely, for $m\ge2$ it must invert $F_\varepsilon$ or $I$ by finding roots of a polynomial. At $m=2$ a try succeeds with probability about $1/24$ for fourth roots, where it draws one of $4+8$ *slots* for the roots of $`F_+`$ and $`F_-`$ and fails on an empty one, or $1/16$ for sixth roots; the probability decreases geometrically with $m$ (argued).

## The twelfth-root map

For $p\equiv23\pmod{24}$, $a=-3$ and $3\nmid N$, one power serves three points: the two of the fourth-root map and Icart's. Let $R=sq^2$ and let $w=R^{(p+1)/8}=qr$ be as in ROOT. Then $(A^8R^3)^{(p+1)/24}=\varrho^2w$, and the exponent one less gives inverses.

~~~
TWELFTH(t, u, v):                   # = (P1 + P2, I(t) + P2), t as after line 1
  1  t, T, A as in SIXTH;   lines 1 to 3 of the fourth-root map;   R = s*q^2
  2  D = A^7*R^2;   G = (D*A*R)^((p-23)/24)*D
  3  i = G^3*A*R^2;   z = s*q*i^2;   sq = (z^2 == s)
  4  r = CNEG(z*i, odd(u));   z = CNEG(z, NOT sq);   d = CNEG(G*i*R, NOT sq)
  5  P1, P2 by lines 5 to 7 of the fourth-root map
  6  P3 = (1 + 6*T*t*d : 3*t + (9*T^2 - 1)*d : 2*t*d)
     return (P1 + P2, P3 + P2)
~~~

Here $G=\varepsilon/(\varrho w^3)$, $i=\varepsilon/w$, line 3 computes $\varepsilon z$, and $d=1/\varrho$. The first output is the fourth-root map. On P-384 the power needs 379S + 16M, and the rest, with the [shared products](#choices-inside-the-fourth-root-map), needs 58M + 16S + 9C; the total of 478 products for two points is 38 more than for one. The lemma gives $\Delta\le5.5/\sqrt p$ up to lower terms (argued). On three curves with $p$ from 71 to 191 every pair of points is reached and $\Delta\sqrt p$ lies between 0.56 and 0.71 ([tested](../code/explore/several_points.py)). The inverse runs the fourth-root map's inverse on the first output and picks one of four slots for a root of Icart's quartic, with success about $1/8$ (argued).

## Two symbols

The map of [Shallue and van de Woestijne](references.md#sw06) rests on a surface. If $X^2+(3t^2+4a)Y^2=-g(t)$, then the abscissae

```math
x_1=\frac{X}{2Y}-\frac t2,\qquad x_2=-\frac{X}{2Y}-\frac t2,\qquad x_3=t+4Y^2
```

have $`g(x_1)g(x_2)g(x_3)=\bigl(g(t)\,(X^2-(8Y^3+3tY)^2)/(8Y^3)\bigr)^2`$ ([checked](../code/explore/two_symbols.py)). So one or all three are on the curve, two symbols choose one, and a root gives the ordinate. SwiftEC ([Chávez-Saab, Rodríguez-Henríquez and Tibouchi](references.md#crt22)) parametrises the whole surface, which is possible when the conic has a point over $\mathbb F_p(t)$. It asks for $p\equiv1\pmod3$, a square discriminant $\mathrm{disc}=-16(4a^3+27b^2)$ and one of $`\nu_\pm=(-b\pm\sqrt{-3\,\mathrm{disc}}/36)/2`$ a square. P-384 has $p\equiv2\pmod3$. On P-521 neither $\nu_\pm$ is a square, and both are squares for the curve 5-isogenous to it ([tested](../code/explore/two_symbols.py)).

[Koshelev](references.md#kos25) removes the conditions by a base change of degree 2 that makes $-(3t^2+4a)$ a square $y_0^2$, so that the conic splits into $(X-y_0Y)(X+y_0Y)=-g(t)$. For $a=-3$ the curve $y_0^2+3t^2=12$ has the point $(t,y_0)=(2,0)$ over $\mathbb Q$. This gives $t=2(1-3m^2)/d$ and $y_0=-12m/d$ with $d=1+3m^2$, and with $X-y_0Y=s/d^2$ a map with no constant but $b$, no isogeny and one text for both curves.

~~~
CONIC(m, s):
  1  d = 1 + 3*m^2;   n = 1 - 3*m^2;   H = 2*d*n*(4*n^2 - 3*d^2) + b*d^4     # d^4*g(t)
  2  j = s^2 + H;   e = 144*m^2*s^2;   i = 6*m*(s^2 - H)
  3  x3 = (2*d*n*e + j^2 : d^2*e);   x2 = (-i - n*j : d*j);   x1 = (i - n*j : d*j)
  4  for x = (U : D) let R(x) = D*U*(U^2 - 3*D^2) + b*D^4                    # D^4*g(U/D)
  5  (U : D) = x3 if R(x3) is a square or 0, else x2 if R(x2) is, else x1
  6  y = CNEG(SQRT(R), odd(s));   return (D*U : CMOV(y, 1, D == 0) : D^2)
~~~

The output is always on the curve, and the C computes this listing on both curves and SwiftEC, for valid constants, on P-521 (proved: `Code.others`, `Code.swiftec`). The symbol's argument is 0 exactly when $D=0$. This needs $msdj=0$, so it happens on at most $6p$ inputs, and the output is then the identity (argued: if $j=0$ and $e d\ne0$, then $x_3=t$ and $g(t)=-(s/d^2)^2$ is not a square, so $x_2$ is taken).

The two symbols can be computed side by side. The cost is 14M + 13S + 3C (SwiftEC with its isogeny takes 28M + 13S + 17C on P-521), or 12M + 12S + 3C and no power when only the abscissa is wanted (tested); form D of DERIVE also takes two symbols for the abscissa, with 2M + 4S + 3C.

**Proposition** (argued: [proof](#preimages-of-the-two-symbol-map)). The number of preimages of any $P\ne O$ is within $22\sqrt p+O(1)$ of $p^2/N$. Hence $\Delta\le11/\sqrt p+O(1/p)$.

On six curves with $p$ from 103 to 271 the deviation of a count is at most $5.2\sqrt p$. For the inverse, draw $m$ and one of four slots (one each for $x_1$ and $x_2$, two for $x_3$) and solve the equations of the proof; accepted pairs of $m$ and a slot correspond one to one to preimages, and a try succeeds with probability about $1/4$ (tested). SwiftEC has the bound $(6+o(1))/\sqrt p$ (quoted). Compared with DERIVE, the two-symbol map has one more symbol, 30 products rather than 12, and a larger distance; it reads both inputs in every case.

## Choices inside the fourth-root map

The variants below are run in [fourth_root_choices.py](../code/explore/fourth_root_choices.py). Bounds are leading terms of $\Delta\sqrt p$ from Lemma 2.10 and Theorem 3.2 (argued); observed values are for six curves with $p$ from 127 to 239.

**The sign of the second root.** By Lemma 2.6 any choice of root that depends on $s$ alone, negated for odd $u$, has the bound $\sqrt2$. This is proved for the root that the power returns and $p\equiv15\pmod{16}$ (`FourthRoot.bias_onPairs`), and with the constant 2.19 for any root (`AnyPrime.bias_onPairs`). The root that the power returns costs nothing; matching the parity of $w=qr$ to that of $u$ is another such choice and costs a product and a reduction. Without the negation the second point runs over one point of each pair $\pm w$. If $b'(Q)$ counts these, then $b'(Q)+b'(-Q)=b_\varepsilon(Q)$, so $\sum b'^2\le\frac12\sum b_\varepsilon^2$ on half as many points, and the bound becomes $\sqrt5$. The parity of $v$ does not serve the proof: $v=z/y$ depends on both points, so the count is no longer a convolution.

**The first map.** Any pair of curves $y^2=\pm h(u)$ that cover $E$ can supply the first point through $s=h(u)v^2$. Simplified SWU with $-1$ as its non-square does this, as does the odd curve $`C_+`$ itself, with $h=uq(u^2)$; that variant uses line 3 twice, needs neither $\eta,x_0,x_1$ nor a parity, and sends $u=0$ and $v=0$ to the identity. Both have genus 6 and degree 4, whereas $H_\varepsilon$ has genus 2 and degree 2, and an inverse needs four tries on average in place of two (argued).

| First map, sign | Products, unshared | Bound | Seen |
|---|---|---|---|
| total branch, parity of $u$ | 33M + 10S + 8C | 1.41 | 0.30 to 0.45 |
| total branch, no negation | the same | 2.24 | 0.38 to 0.56 |
| total branch, parity of $v$ | the same | none argued | 0.34 to 0.55 |
| simplified SWU, parity of $u$ | 36M + 11S + 8C | 7.07 | 0.66 to 0.97 |
| odd curve, no negation | 38M + 10S + 9C | 11.2 | 0.72 to 0.97 |

**A symbol before the root.** With $s=\chi(h)hv^2$ the second point always comes from $`F_+`$ and the trace formula disappears (bound $\sqrt2$, 0.34 to 0.47 seen). But DERIVE also costs a symbol and a power, and it needs no addition.

**Other forms of the same function.** Five products can be saved: $sl=l-l^2$; $kl$ is used twice; $j^2$ is a selection; the third coordinate of line 7 is $(q/B)f^3$; and running ROOT on $q/B$ changes $z$ by the sign $\chi(B)$ and $r$ by a constant, which merges with SQRT2. That brings the count to 31M + 9S + 6C. The exponent $(p+1)/8$ in place of $(p-7)/8$ returns $w$ and keeps $z=w^2/q$ as a fraction, for 34M + 10S + 6C. Its chain is 518S on P-521 (against 517S + 11M) and 380S + 13M on P-384 (against 380S + 14M), which saves six products on P-521 and adds three on P-384. The three forms agree on all inputs of small curves (tested), and their C computes the map on both curves with these counts and chains (proved: `Code.fourth_root`, `Code.powers`, `Code.counts`, `Code.quoted_counts`).

**An inversion inside the power.** Let $`\nu\in\{2,4\}`$ be the order of the root and $\nu j\equiv1\pmod{(p-1)/2}$. Let $c\ne0$ be the radicand, $w=c^j$, and $D\ne0$ a square known before the power. Then $\omega=(cD^\nu)^{j-1}$ satisfies $\omega cD^\nu=wD$ and $\omega(wD)^{\nu-1}=\chi(c)$, so one power gives the root $w$ and $1/(wD)$. This extends the inverse square root of [Hamburg](references.md#ham12) and [Scott](references.md#sco20). Form C of DERIVE is the case $\nu=2$, $D=r^2$, and loses nothing, because its denominator is an input.

In the fourth-root map the denominator of the sum depends on $z$, but $z^2=\varepsilon s$ reduces every polynomial in $z$ to the form $h_0+h_1z$, for example $(1-z)m=(1+3s)+(3+s)z$ for $\varepsilon=-1$, and the norms $h_0^2-\varepsilon sh_1^2$ are known for both branches in advance; $D$ is the square of their product. Affine output then takes 47M + 14S + 7C, which puts 20 products, 11 products by small integers and 20 sums in place of the inversion.

Where a norm of either branch vanishes this form returns $(0,0)$, read as the identity, so it computes a different function: the identity if $u(s^2-1)(s^2+14s+1)=0$ or $P_1=P_2$, and the point of the map otherwise (proved of the C: `Code.fourth_root`). These are at most $8p$ inputs, so the distance from uniform moves by at most $8/p$, but the identity gains preimages and its count is not $p+O(\sqrt p)$. The bound counts $p$ inputs each for $u=0$ and $v=0$, and otherwise $2p$ for $s=\pm1$, $2p+2$ for the quadratic and $2p-2$ for $P_1=P_2$, where $s$ and the parity of $u$ fix the input (argued); small curves show about $4p$ to $6p$ (tested). The sixth-root map has an affine form of the same kind, with 43M + 15S + 3C, which differs from the map only where its two points are equal (proved: `Code.sixth_root`).

**Other primes.** For $p\equiv7\pmod{16}$ the listing runs as printed (proved: `AnyPrime.printed`); only the description of the root as the one with $qr$ a square is lost. For $p\equiv3\pmod8$ the exponent is $(3p-9)/8$, SQRT2 is a root of $-2$, and $z$ is replaced by $-z$ in the two non-square entries of line 6. With the constants of proofs.md for any $a$, this covers every prime $`p>3`$ with $p\equiv3\pmod4$ and every curve of odd order with $ab\ne0$ (Lemmas 2.2 and 2.4; tested for $p\equiv3,7,11,15\pmod{16}$). For $a=-3$ it is proved, with the constant 2.19 in the distance (`AnyPrime.power`, `AnyPrime.exponents`, `AnyPrime.total`, `AnyPrime.bias_onPairs`).

## What does not work

Facts on the two curves are computed in [dead_ends.py](../code/explore/dead_ends.py).

**Isogenies** (argued: proof). An isogenous curve has the same $p$ and $\tau$, and it has $ab\ne0$ because $\tau^2-4p$ is not $-3$ or $-4$ times a square. So Theorems 1 to 4 and the table of orders hold on it unchanged. An isogeny can only change conditions on $(a,b)$, such as those of SwiftEC. For an odd prime $\ell$, a rational $\ell$-isogeny exists when $\tau^2-4p$ is a square modulo $\ell$; below 60 these $\ell$ are 19, 31, 41, 43, 53 for P-384, and 5 (one isogeny), 7, 13, 17, 19, 29, 53, 59 for P-521.

**An order-4 curve of genus 2** (argued: proof). On $w^2=z(z^4+\alpha z^2+\beta)$ the maps $F$ and $F\sigma$ make the Jacobian isogenous to the product of $E$ and its quadratic twist, which has odd order $(p+1-\tau)(p+1+\tau)$. But the difference of the two fixed points of $\sigma$ is a rational class of order 2. This holds for every degree and every curve in the isogeny class.

**One power without an addition** (argued: proof for the curves named). Let there be two branches, and let one of them return $F(Q)$ for one map $F:T\to E$, where $T$ is a curve of order 4 with an odd radicand, or Icart's curve at an input independent of $\varepsilon$. For order 4, $F\sigma^2$ is $F$ followed by a reflection $P\mapsto c-P$, which keeps the uniform law; averaging with it, we may take the sign of $w$ to be random.

Up to $O(p^{-1/2})$ the branch has probability $1/2$ and the law of $F$ on $T$, which has $p^r+O(1)$ points for odd $r$. So the number $\theta'(P)$ of points of $T$ above $P$ has mean 1, and it must be at most 2 whatever the other branch does, since $P$ has probability at least $\theta'(P)/(2p)$. Its variance is then the probability that $\theta'\ne1$. The variance also tends to an integer, the number of geometrically irreducible components of $T\times_ET$ over $\mathbb F_p$ less one, and this is not 0 by the count in the [proof of Theorem 1](#proof-of-theorem-1). So there are two components, and the fibres have sizes 0 and 2 only. This excludes $`F_+`$ and $`F_-`$, whose $3p+O(\sqrt p)$ collisions lie on three components ([proofs.md, section 3.5](proofs.md#35-collisions)), and Icart's map, whose group $S_4$ (quoted above) gives fibres of size 4. Other curves, and mixtures of several maps by random bits, are open.

**DERIVE without its symbol** (argued: proof). Lines 1 and 3 read two quadratic characters, and one power shows only one. A fourth root could decide *good* and give the root in the square branch, where $s$ is good, with one map from a curve $T$ of order 4 in the other branch and the sign of $w$ chosen by a bit, as in the fourth-root map. With $\chi_i=\chi(W_i)$, the number of rational points of $T$ above $P$ must then be $1+\chi_1$, or $1+(\chi_1+\chi_2)/2$ if the square branch uses both abscissae.

In the first case $T$ has no points where $\chi_1=-1$, so by Chebotarev $W_1=t^2$ on $T$ and $T$ covers $`H_+`$. Since $\sigma^2$ is $-1$ on the Jacobian of $T$, it induces the hyperelliptic involution of $`H_+`$; so $t$ is a function of $z$ and $g(x_0+\eta t^2)$ is the radicand of $T$ up to squares. But it has even order at every point of degree at most 2, in particular at the fixed points of $\sigma$. In the second case one of $W_1,W_2,W_1W_2$ is a constant times a square on $T$, so its character is constant on the image, which must contain the three classes $(+,+),(+,-),(-,+)$.

**Cube roots on P-521** (argued: heuristic). Here $p\equiv4\pmod9$, so one power returns a cube root of $c$, $\omega c$ or $\omega^2c$, with $\omega$ a primitive cube root of unity. In rank one, a curve of order 3 reaches $E$ in one class out of three. Reaching it in all three classes needs rank $\varrho=3$, with expected dimension $12-2m$ for $m\ge8$.

**Seventh roots on P-521** (argued: heuristic). Seventh and thirteenth roots are unique, as $7,13\nmid p-1$, but $\varphi(e)\ge6$ and the count leaves only rigid covers, for instance the Klein quartic, which covers the curve with $j=-3375$, where [Koshelev](references.md#kos24b) (section 2.2) uses a seventh root. For both curves $\tau^2-4p$ is not $Df^2$ for any $|D|\le1000$.

**Tori** (argued: proof for Icart's curve, heuristic for the cost). On P-521 the norm-one torus of $\mathbb F_{p^2}$ has order $2^{521}$, so odd roots in it are unique. On traces, squaring costs one squaring, but a general exponent such as $1/3$ takes a Lucas chain with a product and a squaring for each bit, the cost of two square roots. Icart's curve has no form of this kind: for $p\equiv1\pmod3$, a Frobenius that inverts $\sigma$ pairs branch points of exponent 1 with branch points of exponent 2, and its nine branch points have the same exponent. On curves with a rational 3-isogeny, [Koshelev](references.md#kos23) hashes with one Lucas sequence.

**The Chebyshev chain** (argued: proof; tested for $n=7,13,17$). Let $p=2^n-1$ and $x=\xi+\xi^{-1}$. After $n-2$ steps $x\mapsto x^2-2$ the value is $y=\xi^{(p+1)/4}+\xi^{-(p+1)/4}$. If exactly one of $2\pm x$ is a square, then $\xi\in\mathbb F_p$ and $y$ is its root. Otherwise $\xi$ lies in the torus, and $y=\pm2$ if both are squares and $0$ if neither is. So 519 squarings give two symbols, but a root for only half of the inputs; and scaling two radicands $A,A'$ to the sum 4 divides by $A+A'$ and multiplies both symbols by $\chi(A+A')$.

**A short multiple of a base point** (argued: heuristic; tested). [Brier et al.](references.md#bci10) (Theorem 3) add $[k]G$ with $k$ uniform modulo $N$, which is exactly uniform. For $`0\le k<L`$, [Tibouchi and Kim](references.md#tk17) (Corollary 1) prove a distance of $O(1/\sqrt L)$. The weight of a point is an average of $L$ fibre sizes of a one-element map, which gives a distance of about $0.28/\sqrt L$ for the total branch. A distance of $2^{-128}$ needs a scalar of about 250 bits, which costs as much as a second power and brings in a base point and tables. Where a scalar multiplication follows anyway, a long scalar drawn from the hash merges with it at no cost ([Koshelev](references.md#kos25), Theorem 3, for $[n]f(t)$).

## Proofs

### Proof of Theorem 1

If some $h_i$ is constant, one point has probability at least $1/m-O(p^{-1/2})$. So let all $h_i$ be non-constant. Implied constants depend on $d$ only.

Let $G$ be the Galois group of the common Galois closure of the $\pi_i$, $G_0$ its geometric subgroup and $\gamma G_0$ the Frobenius coset. For $\sigma\in G$ let $`\theta(\sigma)=\sum_i m_i\,\mathrm{fix}_i(\sigma)`$, where $`\mathrm{fix}_i`$ counts the sheets of $\pi_i$ that $\sigma$ fixes; at an unramified rational point, $`\theta(\mathrm{Frob}_t)`$ is the weighted number of rational points above $t$. By the Chebotarev density theorem for function fields, a conjugacy class $\mathcal C\subset\gamma G_0$ is the Frobenius class of $`p\,|\mathcal C|/|G_0|+O(\sqrt p)`$ values of $t$. For large $p$ every class occurs outside the exceptions, so $\theta=m$ on $\gamma G_0$. If $r\equiv1 \pmod{|G|}$, the Frobenius coset over $\mathbb F_{p^r}$ is again $\gamma G_0$, so $`\sum_i m_i\#X_i(\mathbb F_{p^r})=mp^r+O(1)`$.

Define $`G',G'_0,\gamma',\theta'`$ in the same way for the $h_i$ over $E$. Suppose that $\theta'$ is a constant $m'$ on $`\gamma'G'_0`$. Then $`\sum_i m_i\#X_i(\mathbb F_{p^r})=m'(p^r+1-\tau_r)+O(1)`$ for $r\equiv1\pmod{|G'|}$, where $\tau_r=\alpha^r+\bar\alpha^r$ and $\alpha,\bar\alpha$ are the eigenvalues of Frobenius. Hence $m'=m$, and $\tau_r$ is bounded along $r=1+jM$ with $M=|G||G'|$. With $A=\alpha^M$, the sequence $\alpha A^j+\bar\alpha\bar A^j$ has $`|A|>1`$; it is unbounded if $A\ne\bar A$, and equals $\tau A^j$ if $A=\bar A$. So $\tau=0$, which is excluded.

Thus $\theta'$ is not constant, and it differs from $m$ by at least 1 on some class $`\mathcal C'\subset\gamma'G'_0`$. The points $P$ with Frobenius class $\mathcal C'$ are a fraction at least $`1/|G'_0|-O(p^{-1/2})`$ of $E(\mathbb F_p)$, and each has probability $\theta'(\mathcal C')/(mp)+O(p^{-2})$. So $`c=1/(m|G'_0|)`$ will do, and $`|G'_0|\le\prod_i(\deg h_i)!`$. ∎

### Proof of Theorem 2

A mixture of one-element maps is a one-element map, so fix the bits. Let $p$ be large against $d$. A rational map $\mathbb P^k\to E$ is constant, so we may assume that $A$ is not a constant times a square; each sign then has probability $1/2+O(p^{-1/2})$, and we may assume that both $f_\varepsilon$ are non-constant. Let $\sigma:y\mapsto-y$. The map $f_\varepsilon+f_\varepsilon\sigma$ descends to $\mathbb P^k$, so it is a rational point $2c_\varepsilon$ ($N$ is odd), and $f_\varepsilon-c_\varepsilon$ is odd in $y$. Its abscissa is a function $\lambda_\varepsilon(u)$, and $g(\lambda_\varepsilon)=\varepsilon A\rho_\varepsilon^2$ for a function $\rho_\varepsilon(u)$.

Over $`\overline{\mathbb F}_p`$ the two covers are isomorphic. With $\omega=dx/y$, the 2-form $`f_+^*\omega\wedge f_-^*\omega`$ is regular in codimension one on the normal model of the cover and invariant under $\sigma$. It descends to a 2-form on $\mathbb P^k$ that is regular in codimension one (where $\sigma$ fixes a divisor, $t=s^2$ locally and invariant forms involve $`s\,ds=dt/2`$), so it is zero: $`d\lambda_+\wedge d\lambda_-=0`$. If $`\lambda_+,\lambda_-`$ were algebraically independent, they and $k-2$ coordinates would generate a subfield of $\mathbb F_p(u)$ of index bounded in terms of $d$, so separable, and the form would not vanish. Hence they are dependent, and by Lüroth's theorem, in the form of Gordan and Igusa for several variables, the algebraic closure of $`\mathbb F_p(\lambda_+)`$ in $\mathbb F_p(u)$ is $\mathbb F_p(\lambda)$ for one function $\lambda$; it contains both, and $A$ is a function of $\lambda$ times a square.

Let $\tilde S_\varepsilon$ be the cover $w^4=\varepsilon A$; the root that the power returns is $y=\pm w^2$, with a sign fixed by $\varepsilon$. The output has the law of $f_\varepsilon$ on $`\tilde S_+(\mathbb F_p)\sqcup\tilde S_-(\mathbb F_p)`$, which has two points above each $u$. Let $X_\varepsilon$ be the curve whose function field is the algebraic closure of $\mathbb F_p(\lambda)$ in that of $\tilde S_\varepsilon$. Then $f_\varepsilon$ factors through $X_\varepsilon$. All but $O(1)$ fibres of $\lambda$ and of $\tilde S_\varepsilon\to X_\varepsilon$ are geometrically irreducible, so they have $p^{k-1}(1+O(p^{-1/2}))$ points by [Lang and Weil](references.md#lw54). It follows that $`X_+\sqcup X_-`$ has exactly two rational points above all but $O(1)$ values of $\lambda$, and that the law is within $O(p^{-1/2})$ of that of a one-element map. Theorem 1 applies. ∎

### Proof of Theorem 3

For a part $f$ of order $e$, split $`f^*\omega`$ into eigenforms $\omega_{f,j}$ of $\sigma$ with eigenvalues $\zeta_e^j$, $j$ prime to $e$; for $`e\in\{2,3,4,6\}`$ only $j=\pm1$ occur. As $E$ is ordinary, $\omega$ can be scaled so that the Cartier operator fixes it. The operator commutes with $`\sigma^*`$ and inverts $\zeta_e$, so for $`e>2`$ it exchanges $\omega_{f,1}$ and $\omega_{f,-1}$, and both are non-zero. For parts $f,f'$ of order $e$ in any two branches, $\omega_{f,1}\wedge\omega_{f',-1}$ is invariant and vanishes as in Theorem 2. With $f'=f$, the image of $(f,f\sigma)$ in $E^2$ is a curve; the symmetric functions of the $x(f\sigma^i)$ lie in $\mathbb F_p(u)$ and give $\lambda$ by Lüroth's theorem. With $f'\ne f$, $d\lambda\wedge d\lambda'=0$. The functions on $S$ that are algebraic over $\lambda$ and fixed by $\sigma^e$ form a cyclic extension of degree $e$, and an eigenfunction $\rho$ of $\sigma$ with the eigenvalue of $r^{n/e}$ can be taken over $\mathbb F_p$, since Frobenius preserves that eigenspace. In the other cases, read the formulas in characteristic 0 for a curve with $\mathrm{End}(E)=\mathbb Z$. Then $E\otimes\mathbb Z[\zeta_e]$ has no proper abelian subvariety stable under $\zeta_e$, so all eigenforms are non-zero, and $f$ factors through the pencil that the theorem of Castelnuovo and de Franchis gives for one pair $\pm j$. ∎

### Proof of Theorem 4

Translate so that $F\sigma^2=-F$. Then $x\circ F=X(z)=n(z)/D(z)$ has degree $d$ and $g(X)$ is $z\tilde q(z^2)$ times a square, so the set $\Sigma$ of points where $g(X)$ has odd order contains $0,\infty$ and is stable under $z\mapsto-z$. The roots $e_1,e_2,e_3$ of $g$ have degree 3 over $\mathbb F_p$, so a point of $\Sigma$ of degree 1, 2 or 4 is a pole of $X$. Hence $0$ and $\infty$ are poles of odd order, and for $d\le4$ the poles of odd order are stable under $z\mapsto-z$. This excludes $d=1$, and $d=3$, where the third pole is simple, and leaves two shapes: $D$ odd ($D=z$, $z^3$ or $z(z^2-\delta)$), or $d=4$ and $D=z(1+z)^2$ after scaling.

Let $f_k=n-e_kD$. Frobenius permutes the $f_k$ cyclically, and they have no common roots. Let $a_{kl}$ count the roots $z_0$ of $f_k$ of odd order with $f_l(-z_0)=0$. The matrix is symmetric and cyclic, so $a_{kk}=a_0$ is even and $a_{kl}=a_1$ otherwise. Also $a_1$ is even: the map $\Lambda(P)=\sum_{F(Q)=P}F(\sigma Q)$ is an odd morphism $E\to E$, and Frobenius takes it to $-\Lambda$ because it inverts $\sigma$. As $E$ is ordinary, its endomorphisms are defined over $\mathbb F_p$, so $\Lambda$ is a constant, a rational point of order dividing 2, so $O$. At $P=(e_k,0)$ the roots of even order contribute pairs of opposite points, and the rest sum to $(a_0+a_1)(e_k,0)$.

Let $\alpha$ be the leading coefficient of $n$. Now $a_0+2a_1\le d$, of the parity of $d$.

- $a_0=d$: every $f_k$ is even, so $D$ is even; but $D$ has odd order at 0.
- $a_0=a_1=0$: every $f_k/\alpha$ is a square (a fourth power would exceed the total ramification $2d-2$, as would squares for $d=2$). For $d=4$ the three fibres use all the ramification, so $D=z(z^2-\delta)$ and the $(z^2+a_kz+b_k)^2$ have the same even part. Then $b_k^2\in\mathbb F_p$ with $b_k\in\mathbb F_{p^3}$, so the $b_k$ agree, likewise the $a_k$, and the $f_k$ coincide.
- $d=4$, $a_0=2$, $a_1=0$: $f_k=\alpha(z^2-c_k)(z-w_k)^2$. If $D$ is odd, the three distinct $c_k$ are roots of the even part of $n$, a quadratic in $z^2$. If $D=z^3+2z^2+z$, then $c_kw_k^2$ and $2w_k(c_k+1)$ do not depend on $k$, so the three distinct $w_k$ are roots of one quadratic.
- $d=4$, $a_0=0$, $a_1=2$: $f_k=\alpha(z^2+a_kz+b_k)(z^2-a_{k-1}z+b_{k-1})$. The constant terms agree, so $b_k=b_0$ for all $k$. If $D$ is odd, the products $a_ka_{k-1}$ agree, so the conjugates $a_k$ agree and the $f_k$ coincide. If $D=z^3+2z^2+z$, the difference $(b_0-1)(a_k-a_{k-1})$ of the coefficients of $z$ and $z^3$ does not depend on $k$ while $a_k-a_{k-1}$ does, so $b_0=1$. Summing over $k$ shows that $n=\alpha(z^4+\nu z^2+1)$ and $a_k-a_{k-1}=-e_k/\alpha$. The coefficient of $z^2$ gives $(a_k-2)(a_{k-1}+2)=-(\nu+2)$, so $t\mapsto2-(\nu+2)/(t+2)$ has a 3-cycle and $\nu+2=16$. Finally the odd part of $\prod f_k$ is $z^3(z^2+1)(z^4+14z^2+1)(4a\alpha+b)$, so $\alpha=B$ and $X$ is the abscissa of $`F_+`$ (Lemma 2.3). ∎

### Complements to Theorem 4

If the two odd points of $C$ are conjugate over $\mathbb F_{p^2}$, then the step $\Lambda=O$ of the proof holds over $\mathbb F_p$ unchanged, and the rest runs over $\mathbb F_{p^2}$, where $g$ stays irreducible. It gives $d\ge4$, with the same curve for $d=4$. But conjugate points have the same exponent in $C$, so $\sigma$ acts by the same fourth root of unity at both, while on $w^2=zq(z^2)$ it acts by $i$ at $0$ and $-i$ at $\infty$; so $d\ge5$ there. In rank one, the degree 8 is the least among maps from the other twist of this curve: a map of degree $k$ there is $\alpha(F+F\sigma)$ with $8\alpha\in\mathrm{End}(E)$ of norm $8k$, and for $4\le k\le7$ this is not a square, while on P-384 and P-521 every endomorphism of norm below 250 is an integer. ∎

### Collisions of Icart's map

The curve $\varrho^3=A(t)$ is geometrically irreducible of genus 7, since $A$ has nine simple roots, and it has one rational point over each $t$. Over $O$ lie $t=0$ and the three points at infinity, where $x$ has double poles, so the map to $E$ has degree 4 and the quartic is irreducible. Its resolvent cubic is $6(Z+x)(Z^2-1)-g(x)$. A root in $`\overline{\mathbb F}_p(E)`$ would be regular away from $O$ with a pole of order at most 2 there, hence of the form $\alpha x+\beta$, with $6\alpha^2(\alpha+1)=1$, $\alpha\beta(3\alpha+2)=0$ and $6\beta(\beta^2-1)=b$; the first two force $\beta=0$, against $b\ne0$. So the monodromy group is doubly transitive, and the pairs of distinct preimages form an irreducible curve of degree 12 over $E$. A transposition in the inertia contributes 1 to the total ramification 12 of the quartic cover and 5 to that of the pairs, and the other cycle types contribute less in proportion, so the genus is at most 31. The diagonal has $p-1$ pairs, the curve at most $p+1+62\sqrt p$ points, at most 12 pairs have both points ramified, and $t=0$ adds at most 9. ∎

### Preimages of the two-symbol map

Fix $x$ with $g(x)$ a square. Up to $O(1)$ values, each $t$ comes from $1+\chi(f_1)$ values of $m$, where $f_1=12-3t^2$, and for fixed $m$ the values $s\ne0$ are the points $(X,Y)$ of the conic. The condition $x_3=x$ reads $4Y^2=f_2=x-t$ and $X^2=f_3=f_1f_2/4-g(t)$, so it holds for $\sum_t(1+\chi f_1)(1+\chi f_2)(1+\chi f_3)$ inputs. The products of degrees 3, 3, 5, 4 and 6 contribute at most $(2+2+4+2+4)\sqrt p+O(1)$ by Weil's bound. None is a constant times a square: three have odd degree, and the other two have a simple root at $t=x$ or, for $f_1f_2f_3$ with $x=\pm2$, at $t=-x$, because $f_3=-g\ne0$ there. The condition $x_1=x$ reads $X=(2x+t)Y$ and $4f_0Y^2=-g(t)$ with $f_0=t^2+xt+x^2-3$, and $x_1$ is chosen when $f_5=g(-t-x)$ is not a square. With $f_4=-f_0g$ this holds for $\frac12\sum_t(1+\chi f_1)(1+\chi f_4)(1-\chi f_5)$ inputs. Here $-\sum\chi f_5=\tau$, and the products of degrees 5, 7, 5, 8 and 10 contribute at most $(4+6+4+6+8)\sqrt p+O(1)$; each has a simple root, since $g(t)$ and $g(-t-x)$ are coprime irreducible cubics when $b\ne0$. The map $X\mapsto-X$ gives the same count for $x_2$. The total is within $42\sqrt p+O(1)$ of $2p+\tau$, and $2p^2/N=2p+2\tau+O(1)$. The map $s\mapsto-s$ fixes $x$ and $R$ and changes the parity, so the two ordinates share the total equally. ∎
