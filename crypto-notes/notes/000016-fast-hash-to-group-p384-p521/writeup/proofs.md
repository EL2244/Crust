# Proofs

Here are the proofs behind the two maps of the [specification](spec.md). Section 1 treats DERIVE; for the two curves it needs only counting, apart from one sharper estimate. Sections 2 and 3 cover the fourth-root map of [its section 7](spec.md#7-the-fourth-root-map), namely its distance from uniform and how many preimages each point has. Section 4 transfers indifferentiability to games, and section 5 concerns the Legendre symbol.

**Paper and Lean.** Each numbered statement is proved here on paper, and its constants are those of the paper proof, which uses the Hasse–Weil bound where it needs one. The lines beginning "Lean" name the corresponding theorems and give Lean's constants where these are larger, mostly because Lean uses Stepanov's method. Whatever has no name there is argued only on paper. The figures of the specification hold with Lean's constants.

The Lean theorems fix $a=-3$, except [`charSum_le`](../lean/Proof/Weil/Main.lean), which proves the bound of `FourthRoot.weil` for any $a$ and $p>3$. Unlinked names are claims in [Challenge.lean](../lean/Challenge.lean), stated on the text of the specification. They are for $p\equiv7\pmod8$, except that the map under `FourthRoot` has $p\equiv15\pmod{16}$ and the names under `Sums` and `AnyPrime` have $p\equiv3\pmod4$. Linked names are lemmas, for $p\equiv3\pmod4$ in section 1 and, unless the line says otherwise, $p\equiv15\pmod{16}$ in sections 2 and 3.

"Checked" links to a program that verifies the identities symbolically; "tested", to one that runs the statement exhaustively on small curves. The maps in these programs [agree](../code/explore/agreement.py) with the test vectors.

**Setting.** $p\equiv3\pmod 4$ is a prime above 3, and $E: y^2=g(x)=x^3+ax+b$ is an elliptic curve over $\mathbb F_p$ with $ab\ne0$ and an odd number of points $N=p+1-\tau$. So $g$ has no root in $\mathbb F_p$ and is irreducible, $\tau$ is odd, and $|\tau|\le2\sqrt p$. The specification takes $a=-3$. $\chi$ is the Legendre symbol, with $\chi(0)=0$ and $\chi(-1)=-1$. An element is odd or even by its representative in $[0,p)$, so negation changes the parity of a nonzero element, $(p+1)/2$ elements are even and $(p-1)/2$ are odd. Write $\rho(A)=A^{(p+1)/4}$ for the power in SQRT: $\rho(A)^2=\chi(A)A$, and $\rho(y^2)=\chi(y)y$. For a map $f$ from a finite set $D$ to $E(\mathbb F_p)$, $n(P)$ is the number of preimages of $P$ and

```math
\Delta(f)=\frac12\sum_{P}\left|\frac{n(P)}{|D|}-\frac1N\right|
```

is the statistical distance of $f$ on uniform input from the uniform law.

Lean: `no_root`, `trace_le`, `onCurve_iff`, `sqrt`; P-384 and P-521 meet the hypotheses by `admissible`, `order` and `Sums.oddOrder`.

## 1. DERIVE

### 1.1 The order-3 map

**Lemma 1.1.** $\delta=-4a^3-27b^2$ is a nonzero square. Let $\eta$ be the one of the two square roots of $\delta/(9a^2)$ that is a square, $x_0=-3b/(2a)-\eta/2$, $x_1=x_0+\eta$ and $\lambda=-3x_0/\eta$. Then

```math
g(x_0+\eta W)=\eta^3c(W),\qquad c(W)=W^3-\lambda W^2+(\lambda-3)W+1,\qquad c(1-1/W)=-c(W)/W^3 .
```

In particular $g(x_0)=\eta^3$, $g(x_1)=-\eta^3$ and $\chi(g(x_0+\eta W))=\chi(c(W))$.

*Proof.* Frobenius cycles the roots $e_1,e_2,e_3$ of $g$, so it fixes $(e_1-e_2)(e_2-e_3)(e_3-e_1)$, whose square is $\delta$. Exactly one of $\pm\eta$ is a square. With $\bar x=-3b/(2a)$ we have $x_0^2+x_0\eta+\eta^2=\bar x^2+3\eta^2/4=-a/3$, and $b=-2a\bar x/3=(x_0^2+x_0\eta+\eta^2)(2x_0+\eta)$. Put these values of $a$ and $b$ into $g(x_0+\eta W)=\eta^3W^3+3x_0\eta^2W^2+(3x_0^2+a)\eta W+g(x_0)$: the coefficient of $W$ becomes $-3x_0\eta^2-3\eta^3$ and the constant term $\eta^3$. The last identity is an expansion. ∎

For $a=-3$ these are ETA, X0 and X1. The cubic $c$ and the last identity are [classical](related-work.md#derive). The map $W\mapsto1-1/W$ cycles the roots of $c$; it has order 3 and inverse $W\mapsto 1/(1-W)$, and it cycles $0\mapsto\infty\mapsto1\mapsto0$. In terms of $x=x_0+\eta W$ it is $x\mapsto x'=x_1-\eta/W$.

Lean, in the coordinate $x$: `cubic`, `eta_unique`, `tiling`, `cycle`. Checked: [identities.py](../code/explore/identities.py).

### 1.2 Good values

By Lemma 1.1, for $r\ne0$ exactly one of $x,x'$ is an abscissa if $W=r^2$, and both or neither if $W=-r^2$. Call $s$ good if $c(-s^2)$ is a square (line 1), and bad otherwise.

**Lemma 1.2.** There are $\nu=(p-1)/2+\tau$ bad values of $s$. There are $(p-1)/2$ values of $t$ with $c(t^2)$ a square.

*Proof.* Counting points gives $\sum_W\chi(c(W))=-\tau$. As $W$ runs over the nonzero elements, $W'=1-1/W$ runs over the elements other than 1, and $\chi(c(W'))=-\chi(Wc(W))$. Since $\chi(c(1))=-1$,

```math
\sum_W\chi(Wc(W))=-\sum_{W'\ne1}\chi(c(W'))=\tau-1 .
```

An element $W$ equals $\pm s^2$ for $1\pm\chi(W)$ values of $s$, so $\sum_s\chi(c(\pm s^2))=-\tau\pm(\tau-1)$. This is $1-2\tau$ for the lower sign and $-1$ for the upper, and $c$ has no root. ∎

Lean: `tiles`, `not_good`, `first_abscissa`. Tested: [derive_count.py](../code/explore/derive_count.py).

### 1.3 Totality and the equivalent forms

**Proposition 1.3.** For all $s,t$, lines 1 to 5 return a finite point:

| row | case | $W$ | point |
|---|---|---|---|
| 1 | $s$ good and even | $-s^2$ | $(x,\pm\rho)$ |
| 2 | $s$ good and odd | $-s^2$ | $(x',\pm\rho/(Ws))$ |
| 3 | $s$ bad, $c(t^2)$ a square | $t^2$ | $(x,\pm\rho)$ |
| 4 | $s$ bad, $c(t^2)$ not a square | $t^2$ | $(x',\rho/t^3)$ |

Here $x=x_0+\eta W$, $x'=x_1-\eta/W$, $\rho=\rho(g(x))$, and the sign is $-$ exactly when $t$ is odd. Forms A, C, AC and C′ return the same point and form D its abscissa.

*Proof.* In row 2, $s\ne0$ because 0 is even, and $(\rho/(Ws))^2=g(x)/(-W^3)=g(x')$. In row 4, $t\ne0$ because $c(0)=1$, and $(\rho/t^3)^2=-g(x)/W^3=g(x')$. Form A reads the same flags from the roots, as $\rho(A)^2=A$ exactly when $A$ is a square. In form C, $D$ is a nonzero square, so $ADG=A^{(p+1)/4}D^{(p-1)/2}=\rho(A)$ and $yG=AD(AD^2)^{(p-3)/2}=\chi(A)/D$. Form AC runs this power on both candidates, reads each flag from $yGD=\chi(A)$ and combines the two as form A does. In form C′, $D=g(x_0-\eta s^2)(s_1t_1)^2$ has the character of line 1, and $g(x_0-\eta s^2)s_1t_1/D=1/(s_1t_1)$. In all three, the inverse is used only in rows 2 and 4, where $r\ne0$. Form D is the table without ordinates. ∎

Rows 3 and 4, as a function of $t$ alone, are the *total branch*.

Lean: `total_onPairs` and, on bytes, `total`; `abscissa` (the abscissae of the table), `forms`, `form_AC`, `Sums.total_branch`.

### 1.4 Preimages of a point

A finite point $P=(x,y)$ can arise as the $x$ of the table, with $W_1=(x-x_0)/\eta$, or as the $x'$, with $W_2=\eta/(x_1-x)=1/(1-W_1)$. We call these its two sources. $W_1\ne1$, because $c(1)=-1$ is not a square; so $W_2$ is finite and nonzero. Let $P_0=(x_0,\rho(\eta^3))$, the value at $s=t=0$.

**Theorem 1.4.** The identity has no preimage. For a finite point, $n(P)=n_1+n_2$, where

- $n_i=\nu$ if $W_i$ is a nonzero square;
- $n_i=(p+\chi(y_i))/2$ if $W_i$ is not a square, with $y_1=y$ and $y_2=yW_2s$ for the odd root $s$ of $-W_2$;
- for $W_1=0$, $n_1=(p+1)/2+\nu$ at $P_0$ and $n_1=(p-1)/2$ at $-P_0$.

Hence $n(P_0)=(3p-1)/2+2\tau$ and $n(-P_0)=p-1+\tau$. For finite $P\ne P_0$, $n(P)$ lies in $[p-1,p-1+2\tau]$ if $\tau$ is positive, as it is on P-384 and P-521, and in $[p-1+2\tau,p+1]$ otherwise.

*Proof.* Go through the rows. Row 1 gives $P$ exactly when $-s^2=W_1$, $s$ is even, and the sign turns $\rho(y^2)=\chi(y)y$ into $y$, that is, $t$ is even if $\chi(y)=1$ and odd otherwise; such an $s$ is good because $\eta^3c(W_1)=y^2$. There is one such $s$ if $W_1$ is zero or not a square, none otherwise, and there are $(p+\chi(y))/2$ values of $t$. Row 2 is the same with $-s^2=W_2$, $s$ odd and $y_2$ for $y$; $s$ is good because $g(x_0+\eta W_2)=-W_2^3y^2=y_2^2$. Row 3 needs $s$ bad, $t^2=W_1$ and the same condition on the parity of $t$: one $t$ if $W_1$ is a nonzero square, and for $W_1=0$ the even value $t=0$, which serves $\chi(y)=1$. Row 4 needs $s$ bad, $t^2=W_2$ (then $g(x_0+\eta t^2)=-(t^3y)^2$ is not a square) and $\rho/t^3=y$, which holds for exactly one of the two roots $t$. At $x=x_0$, $W_2=1$ is a square. ∎

Lean: `count`, `count_P0`, `count_neg_P0`, `count_identity`, `count_bounds`, `not_abscissa`; every finite point is reached, `onto`; both ends are attained on the two curves, `count_attained`. Tested: [derive_count.py](../code/explore/derive_count.py).

### 1.5 Classes of points and the distance

Sort the finite points with $x\ne x_0$ into four classes by $(\alpha,\beta)=(\chi(W_1),\chi(W_2))$, and let $\kappa=\sum_W\chi(W(1-W)c(W))$.

**Lemma 1.5.** The classes have sizes

```math
N_{++}=\frac{p-3+\tau+\kappa}4,\qquad N_{+-}=N_{-+}=\frac{p-3-\tau-\kappa}4,\qquad N_{--}=\frac{p+1-3\tau+\kappa}4,
```

and $|\kappa|\le4\sqrt p$.

*Proof.* $\chi(W_2)=\chi(1-W_1)$, so $4N_{\alpha\beta}=\sum_{W\ne0,1}(1+\chi(c))(1+\alpha\chi(W))(1+\beta\chi(1-W))$. Over $W\ne0,1$ the eight sums are

| | $1$ | $\chi(W)$ | $\chi(1-W)$ | $\chi(W(1-W))$ |
|---|---|---|---|---|
| times $1$ | $p-2$ | $-1$ | $-1$ | $1$ |
| times $\chi(c)$ | $-\tau$ | $\tau$ | $\tau$ | $\kappa$ |

The first row is classical. In the second, the first two entries are the sums in the proof of Lemma 1.2 without the terms at 0 and 1, and the substitution $W=1-1/V$, which permutes the elements other than 0 and 1, turns $\chi((1-W)c(W))$ into $-\chi(c(V))$. The curve $Y^2=W(1-W)c(W)$ has genus 2 and $p+1+\kappa$ points, so Weil's bound applies. ∎

The mean number of preimages is $\bar n=p^2/N=p-1+\tau+\theta$ with $\theta=(\tau-1)^2/N$, because $(p-\tau+1)(p+\tau-1)=p^2-(\tau-1)^2$. By Theorem 1.4 the deviations $n(P)-\bar n$ are given by

| points | $++$ | $+-$, $-+$ | $--$ | $P_0$ | $-P_0$ | $O$ |
|---|---|---|---|---|---|---|
| $n(P)-\bar n+\theta$ | $\tau$ | 0 or 1 | $-\tau$ plus 0, 1 or 2 | $(p+1)/2+\tau$ | 0 | $-(p-1+\tau)$ |

**Theorem 1.6.** Let $\Delta$ be the distance of DERIVE on pairs of field elements.

1. From the count alone, $`\Delta<(2\tau+3)/(4p)`$ if $\tau$ is positive; with Hasse's bound, $\Delta\le|\tau|/(2p)+8/p$ otherwise.
2. With the class sizes, for $p\ge31$, $\Delta$ differs from $|\tau|/(4p)$ by less than $4/p$ if $\tau$ is positive, and by less than $6/p$ otherwise.
3. If $\tau$ is positive, every finite point other than $P_0$ has probability within a factor $1\pm(\tau+\theta)/\bar n$ of $1/N$.

*Proof.* (3) and (1). For positive $\tau$ the deviation of a finite point other than $P_0$ lies in $[-\tau-\theta,\tau-\theta]$. Summing absolute values, $2p^2\Delta\le(p-1+\tau+\theta)+((p+1)/2+\tau+\theta)+(N-2)(\tau+\theta)$, which is below $3p/2+N\tau+N\theta=3p/2+p\tau-\tau(\tau-1)+(\tau-1)^2\le3p/2+p\tau$. For negative $\tau=-T$ the deviation is at most $T+\theta+2$ in size, and the same sum is at most $3p/2+N(T+2)+(T+1)^2=pT+7p/2+(T+1)(2T+3)$; use $T\le2\sqrt p$ and $p\ge7$.

(2) The deviations sum to zero, so $p^2\Delta$ is the sum of the positive ones, and also minus the sum of the negative ones. For $\tau=1$ the claim follows from (1). Let $\tau\ge3$. Then $`\theta<\tau`$, as $N\ge\tau-1$, and the positive deviations are those of class $++$, of $P_0$, and possibly of the $M\le(p-3-\tau-\kappa)/2$ points of the mixed classes $+-$, $-+$ with entry 1. From $N_{++}+1=(p+1+\tau+\kappa)/4$ and $\theta(p+1+\tau)=(\tau-1)^2+2\tau\theta$,

```math
p^2\Delta-\frac{p\tau}4=\frac{3\tau-1-2\tau\theta+\kappa(\tau-\theta)}4+\frac{p+1}2+M\max(1-\theta,0).
```

Here $|\kappa|(\tau-\theta)/4\le2p$, $\tau\theta/2\le2p$ and $M\le p/2+2\sqrt p$, so the right side lies between $-7p/2$ and $3p+7\sqrt p/2+1/2$. Now let $\tau=-T$ be negative. Then $\theta\le T$ and $`\theta<4`$, so class $--$ and, for $p\ge31$, $P_0$ have nonnegative deviations. The negative ones sum in size to $N_{++}(T+\theta)+\bar n+\theta+R$ with $0\le R\le\theta(p-3+T-\kappa)/2$. Using $\theta N=(T+1)^2$, this is at most $pT/4+\kappa(T-\theta)/4+(T+1)^2/2+p+7\le pT/4+5p+2\sqrt p+8$, and at least $pT/4-T(T+3)/4-\sqrt p(T+4)+p-1-T\ge pT/4-2p-8\sqrt p-1$. ∎

[Section 4 of the specification](spec.md#4-properties) has the values for P-384 and P-521.

Lean: the class sizes `classes`, with $|\kappa|\le36\sqrt p$ from Stepanov's bound `character_sum`; (1) `bias_onPairs_lt`, `bias_onPairs`; (2) `bias_onPairs_sharp`, with $25/p$; (3) `pointwise`, with $(|\tau|+13)/p$ for either sign of $\tau$, and for the two curves `pointwise_384`, `pointwise_521`, `pointwise_decimal_384`, `pointwise_decimal_521`; the exponents `exponents_384`, `exponents_521`. Tested: [derive_count.py](../code/explore/derive_count.py).

### 1.6 The mixing step

The step $(h_0,h_1)\mapsto(s,t)=(h_0+h_1,h_0+2h_1)$ is a bijection of $\mathbb F_p^2$, with inverse $h_1=t-s$, $h_0=s-h_1$, so it changes no count. It limits the damage when a caller breaks the contract and fixes or repeats a half. The counts below are on field elements.

**Proposition 1.7.** Let $s$ and $t$ be injective functions of a parameter $j$. Then every point has at most 2 preimages $j$, and $P_0$ at most 3. This covers every line $(h_0,h_1)+j(d_0,d_1)$ with $d_0+d_1\ne0$ and $d_0+2d_1\ne0$, among them $h_0$ fixed, $h_1$ fixed and $h_0=h_1$.

*Proof.* By the proof of Theorem 1.4 a source $W_i\ne0$ determines $t$ if it is a square and $s$ if it is not, and so determines $j$. The source $W_1=0$ forces $s=0$, or $t=0$ when $P=P_0$. ∎

The two excluded directions contain degenerate lines. On a line where $s$ is constant and good, the output takes two values $\pm P$; for $s=0$ these are $\pm P_0$. (For $s$ constant and bad it is the total branch.) On a line where $t$ is constant, the output is the same for all $\nu$ bad values of $s$; for $t=0$ it is $P_0$. A second half that is the bitwise complement of the first fixes $s$ on both curves: the halves, read as integers of $k=384$ or $521$ bits, add up to $2^k-1$. On P-521 this is $p$, so $s=0$; on P-384, $s=2^{384}-1-p$, which is good. Also, for $t\ne0$, replacing $t$ by $-t$ negates the output in every row of Proposition 1.3.

On byte strings a field element has up to two encodings, times $2^7$ on P-521 for the cleared bits. With one half fixed or equal halves, a point has at most 4 preimages among the $2^{384}$ strings on P-384 (6 for $P_0$), and at most 384 among the $2^{528}$ on P-521 (512 for $P_0$), where only 0 has a second encoding.

Lean: `mixing`, [`fibre_line`](../lean/Proof/Derive/Mixing.lean), `on_line`, `on_lines`; `fixed_s`, `fixed_t`, `t_zero`, `through_origin`, `zero_input`, `complement_384`, `complement_521`, `neg_t`; on bytes `on_lines_384`, `on_lines_521`. Tested: [derive_count.py](../code/explore/derive_count.py).

### 1.7 The inverse

**Proposition 1.8.** Let $p\equiv7\pmod8$ and let $P$ be finite. TRY maps the pairs (bit, $z$) that it accepts one to one onto the preimages of $P$, except that for $P=P_0$ it misses the $\nu$ preimages $(s,0)$ with $s$ bad. So for $P\ne P_0$ a try succeeds with probability $n(P)/(2p)$ and returns a uniform preimage. If $\tau$ is positive, a try at any finite point succeeds with probability at least $1/2-1/(2p)$.

*Proof.* The bit names the source, and $z$ fills the coordinate that the source leaves free. TRY computes the determined coordinate and accepts $z$ under the conditions in the proof of Theorem 1.4. One condition takes another form: in row 4 the root $t$ must satisfy $yt^3=\rho(A)$ for the non-square $A=-(yt^3)^2$. For $p\equiv7\pmod8$ the exponent $(p+1)/4$ is even, so $\rho(A)$ is the square one of $\pm yt^3$, and the condition is $\chi(yt)=1$. A preimage lies in one row, and so comes from one pair. For $W_1=0$ TRY takes $s=0$ and covers row 1 only; at $P_0$ it accepts $(p+1)/2+\nu=p+\tau$ pairs. ∎

Lean: `try_sound`, `try_exact`, `success_near_half`, `success_P0`, `success_384`, `success_521`; with a third value of the bit for the missed preimages, `try3_exact`. Tested: [derive_count.py](../code/explore/derive_count.py).

### 1.8 Bytes and indifferentiability

Let $\ell$ be the bit length of $p$ and $d=2^\ell-p$. A half is read as an $\ell$-bit integer, and all but $d$ of the $2^\ell$ integers are below $p$. So uniform bytes are within $2d/2^\ell$ of the encoding of a uniform pair of field elements with uniform padding bits, and reading bytes adds at most $2d/2^\ell$ to any distance: about $2^{-255}$ for P-384, and $2^{-520}$ for P-521.

**Lemma 1.9.** Let $f:D\to E(\mathbb F_p)$. Draw $(u,f(u))$ with $u$ uniform in $D$, or draw $(u',P)$ with $P$ uniform and $u'$ a uniform preimage of $P$ (a failure symbol if there is none). The two laws are at distance $\Delta(f)$.

*Proof.* The pair $(u,f(u))$ has weights $1/|D|$ and $1/(Nn(f(u)))$. Summing the differences over a fibre gives $|n(P)/|D|-1/N|$, and each empty fibre gives $1/N$. ∎

**Theorem 1.10.** Let $h$ be a random oracle to input strings of DERIVE and $F$ a random oracle to $E(\mathbb F_p)$. Let the simulator answer a fresh query $m$ by calling $F(m)$, running TRY at most $k$ times, undoing the mixing step, encoding the halves with uniform padding (zeros if $F(m)=O$ or all tries fail) and storing the answer. A distinguisher with $q$ adaptive queries tells $(h,\mathrm{DERIVE}\circ h)$ from $(\text{simulator},F)$ with advantage at most $q\epsilon$, where for positive $\tau$ and $p\equiv7\pmod8$

```math
\epsilon=\Delta+\frac{2d}{2^\ell}+\frac1N+\Bigl(\frac12+\frac1{2p}\Bigr)^k .
```

This is below $2^{-196}+2^{-255}$ for P-384 with $k=256$, and below $2^{-264}+2^{-319}$ for P-521 with $k=320$: by Theorem 1.6 (2) the first three terms together stay below $2^{-196}$ and $2^{-264}$. The count alone gives $2^{-195}$ and $2^{-263}$ in their place. A simulator that reads each $z$ from bytes, as a half is read, adds $kd/2^\ell$, about $2^{-248}$ and $2^{-512.7}$. The simulator's bytes alone, for a uniform point, are within the same $\epsilon$ of uniform, so the inverse encodes points as uniform strings.

*Proof.* In each world every message $m$ has a pair (bytes, point), independent of the pairs of other messages, and each query reveals part of one pair. The two laws of a pair are within $\epsilon$: the first term is Lemma 1.9, with zeros in place of the failure symbol, the second the passage to bytes, the third covers $P=P_0$, where TRY is not uniform, and the last is the chance that all tries fail at a finite point. Give the distinguisher the whole pair at the first query that touches a message. It touches at most $q$ messages, and replacing the law of the $i$-th pair touched, for $i=1,\dots,q$, changes its acceptance probability by at most $\epsilon$ each time. ∎

The simulator is that of [Brier et al.](references.md#bci10) (Definition 6 and Lemma 11).

Lean proves the theorem for the two curves, in the numbers above: `indifferentiable_384` and `indifferentiable_521` from the count alone, with uniform field elements as coins, and `indifferentiable_bits` from Theorem 1.6 (2), with $\epsilon=2^{-196.176}$ and $2^{-264.493}$ for a simulator whose coins are bits. The parts:

- bytes: `bias_halves` (the exact distance of the two halves, for $4^\ell\le2p^2$), `bias_onBytes`, `bias_onBytes_sharp`, `bias_numbers`, `bias_numbers_sharp`, `write_read`, `round_trip`;
- the law of the inverse: `invert_fibre` and `invert_fibre_numbers` for the halves on the fibre of a finite point other than $P_0$, `invert_numbers` for a uniform point;
- Lemma 1.9 and the hybrid argument: [`preimage_law`](../lean/Proof/Statistics.lean), [`indifferentiable_of_sampler`](../lean/Proof/Game/Sampler.lean).

## 2. The fourth-root map: distance from uniform

Let $B=-b/(4a)$ and $K=a/B^2$, so that $a=KB^2$, $b=-4KB^3$ and $4a^3+27b^2=4K^2B^6(K+108)$; thus $K\ne0,-108$. For $a=-3$ these are the constants $b/12$ and $-432/b^2$ of the specification. In sections 2 and 3, line numbers and the letters $s,l,n,k,q,z,r,m,e$ are those of [section 7 of the specification](spec.md#7-the-fourth-root-map): the inputs are $u,v$, with $v=0$ replaced by 1, $s=g(x_0+\eta u^2)v^2$, $l=1-s$, $n=l^2+16s$, $k=Ksl$ and $q(s)=B(n^3+kl^3)$. The sign $\varepsilon=\chi(s)$ names the branch of the map, the *square branch* being $\varepsilon=1$. The listing runs as printed for $p\equiv7\pmod8$, and $p\equiv15\pmod{16}$ makes $qr$ a square (Lemma 2.2); for $p\equiv3\pmod8$ everything holds with the exponent of Lemma 2.2 in line 4 and the $m$ and $e$ of Lemma 2.4 in line 6.

### 2.1 The radicand and the root

**Lemma 2.1.** $64B^2q(s)=l^6g(4Bn/l^2)$ for $s\ne1$, and $q(1)=16^3B$. So $q$ has no root in $\mathbb F_p$. Over the algebraic closure it has six distinct nonzero roots.

*Proof.* $l^6g(4Bn/l^2)=64B^3n^3+4KB^3l^4(n-l^2)$ and $n-l^2=16s$. The roots of $q$ are the preimages of the roots of $g$ under $s\mapsto4B(1+16s/(1-s)^2)$, a map of degree 2 that ramifies at $s=1$ and $s=-1$, over $\infty$ and $-12B$. Neither is a root, as $g(-12B)=-16B^3(K+108)$; and $s=0$ and $s=\infty$ lie over $4B$, where $g(4B)=64B^3$. ∎

**Lemma 2.2.** Let $s\ne0$ and $\varepsilon=\chi(s)$. There is exactly one $z$ with $z^2=\varepsilon s$ and $zq(s)$ a square, and there are exactly two elements $\pm r$ with $r^2q(s)=z$. If $4j\equiv1\pmod{(p-1)/2}$, then $r=(sq^2)^{j-1}sq$ is one of them. One may take $j=(p+1)/8$ for $p\equiv7\pmod8$ and $j=(3p-1)/8$ for $p\equiv3\pmod 8$. For $p\equiv15\pmod{16}$ and $j=(p+1)/8$ it is the one with $qr$ a square.

*Proof.* One of the two roots of $\varepsilon s$ makes $zq$ a square, since $\chi(-1)=-1$. Let $w=qr=(sq^2)^j$. Then $w^4=\pm sq^2$, and the sign is $\varepsilon$ because $w^4$ is a square. So $z=r^2q=w^2/q$ has $z^2=\varepsilon s$ and $zq=w^2$. If $j$ is even, $w$ is a square. ∎

Lean: `FourthRoot.root`, `FourthRoot.root_unique` (with $qr$ a square); for every $p\equiv3\pmod4$, [`q_ne_zero`](../lean/Proof/FourthRoot/AnyPrime.lean), `AnyPrime.power`, `AnyPrime.exponents`. Checked: [identities.py](../code/explore/identities.py).

### 2.2 Two curves over the curve in each branch

The first point comes from the curves of the total branch,

```math
H_\varepsilon:\ y^2=\varepsilon g(x_0+\eta u^2),\qquad \varphi_+(u,y)=(x_0+\eta u^2,\ y),\qquad \varphi_-(u,y)=(x_1-\eta/u^2,\ y/u^3).
```

They have genus 2 and the maps $\varphi_\varepsilon:H_\varepsilon\to E$ have degree 2 (Lemma 1.1; [Koshelev](references.md#kos24a), section 2.2, after [Howe, Leprévost and Poonen](references.md#hlp00)). Line 5 is $P_1=\varphi_\varepsilon(u,z/v)$, and $u\ne0$ when $\varepsilon=-1$ because $g(x_0)=\eta^3$ is a square. The second point comes from

```math
C_\varepsilon:\ w^2=z\,q(\varepsilon z^2),\qquad w=qr .
```

The right side is odd in $z$, has degree 13 and is squarefree by Lemma 2.1, so $C_\varepsilon$ has genus 6. Both names stand for the smooth projective models, to which the maps to $E$ extend. Let $H_\varepsilon^\circ$ be the set of affine rational points with $u\ne0$, and $C_\varepsilon^\circ$ the set of those with $z\ne0$. By Lemmas 1.2 and 2.2, $`H_+^\circ`$ has $p-3$ points, $`H_-^\circ`$ has $p+1$ and each $C_\varepsilon^\circ$ has $p-1$.

**Lemma 2.3 (square branch).** With $n=z^4+14z^2+1$,

```math
F_+(z,w)=\Bigl(\frac{Bn}{z(1+z)^2},\ \frac{Bw}{z^2(1+z)^3}\Bigr)
```

is a morphism $C_+\to E$ of degree 4. Its abscissa is the first abscissa of the simplified SWU map, with $-1$ as its non-square, at $u'=(1+z)/(1-z)$, and $z\mapsto-z$ gives the second.

*Proof.* Let $D=z(1+z)^2$. Then $n-4D=(1-z)^4$, so $D^3g(Bn/D)=B^3(n^3+KD^2(n-4D))=B^2q(z^2)$, and $g(Bn/D)=B^2zq/(z^4(1+z)^6)$. The abscissa has degree 4 in $z$, as $n$ is 1 at $z=0$ and 16 at $z=-1$, and both curves are double covers of their lines. Simplified SWU ([Brier et al.](references.md#bci10), section 7) has abscissae $X(u')=4B(1+1/(u'^4-u'^2))$ and $-u'^2X(u')=X(1/u')$; here $u'^4-u'^2=4D/(1-z)^4$, and $z\mapsto-z$ inverts $u'$. ∎

**Lemma 2.4 (other branch).** Let $i^2=-1$ and $\sigma=\rho(2)$. Let $p\equiv7\pmod8$, so that $\sigma^2=2$, and let $\zeta=(1+i)/\sigma$. For $(z,w)$ on $`C_-`$ the point $(iz,\zeta w)$ is on $`C_+`$. Put $`Q=F_+(iz,\zeta w)`$, $`\bar Q=F_+(-iz,\zeta^{-1}w)`$ and $`F_-=Q+\bar Q`$. With $s=-z^2$, $l=1+z^2$, $m=l+4z$ and $e=\sigma(1-z)m$,

```math
F_-(z,w)=\Bigl(\frac{B(nm^2+kl)}{ze^2},\ \frac{Bw(m^3-k)}{z^2e^3}\Bigr),
```

a morphism $C_-\to E$ over $\mathbb F_p$ of degree 8. For $p\equiv3\pmod8$, where $\sigma^2=-2$, the same formula with $m=l-4z$ and $e=\sigma(1+z)m$ is $Q+\bar Q$ for $\zeta=(i-1)/\sigma$ and $`\bar Q=F_+(-iz,\zeta^3w)`$. In both cases $\bar Q$ is the conjugate of $Q$ at rational points, so $`F_-`$ is the trace of $Q$ from $\mathbb F_p(i)$.

*Proof.* $\zeta^2=i$ gives $(\zeta w)^2=iz\cdot q((iz)^2)$. Let $\bar m=l-4z$; then $n=z^4-14z^2+1=m\bar m$. Clear $1+iz$ from the denominators and use $(1+i)(1-iz)^3=(1-z)m+i(1+z)\bar m$:

```math
x(Q)=-\frac{2Bn}{l^2}-i\,\frac{Bn(1-z^2)}{zl^2},\qquad y(Q)=-\frac{Bw}{\sigma z^2l^3}\bigl((1-z)m+i(1+z)\bar m\bigr),
```

and $\bar Q$ has $-i$ for $i$. The slope of the chord through $Q$ and $\bar Q$ is the quotient of the coefficients of $i$, $\Lambda=w/(zle)$, and the chord meets $y=0$ at $x=Bm((1-z)^2m-2z\bar m)/(zl^2)=Bm/z$. So the sum has abscissa $\Lambda^2+4Bn/l^2=B(n^3+kl^3+4nze^2)/(l^2ze^2)$, and $n^2+4ze^2=m^2(\bar m^2+8z(1-z)^2)=m^2l^2$ gives the formula. Its ordinate is $\Lambda(Bm/z-x)=\Lambda B(me^2-nm^2-kl)/(ze^2)$ with $me^2-nm^2=m^3(2(1-z)^2-\bar m)=m^3l$. The abscissa has a numerator of degree 8 and a denominator of degree 7, and they are coprime: the numerator is 1 at $z=0$, $-4(K+108)$ at $z=1$, and $kl\ne0$ at the roots of $m$. The computation assumes a general point; two morphisms from $`C_-`$ that agree there agree everywhere. For $p\equiv3\pmod8$, apply the formula, which holds over the algebraic closure, to the point $(-z,iw)$ of $`C_-`$ with $-i\sigma$ as the root of 2. ∎

**Proposition 2.5 (totality).** For all inputs, with $r$ as line 4 leaves it, lines 6 and 7 return $F_\varepsilon(z,qr)$ in homogeneous coordinates, never $(0:0:0)$, and the map is $\varphi_\varepsilon(u,z/v)+F_\varepsilon(z,qr)$.

*Proof.* $s\ne0$, so $z,r\ne0$. If $e\ne0$, divide by the third coordinate and use $1/r=q/w=w/z$; the square branch is the case $m=1$, $k=0$, $e=1+z$. If $e=0$, the first and third coordinates vanish, the abscissa of $F_\varepsilon$ has a pole, and the second coordinate $m^3-k$ is 1 (square branch), $2(K+108)$ (at $s=-1$, $m=6$) or $-Ksl\ne0$ (at $m=0$). ∎

Two relations follow. The inputs $(u,0)$ and $(u,1)$ have the same image. For $u,v\ne0$, replacing $u$ by $-u$ keeps $s$ and $z$ and negates $r$, hence $P_2$, and it negates $P_1$ exactly when $\varepsilon=-1$; replacing $v$ by $-v$ negates $P_1$ alone. So $(-u,-\varepsilon v)$ gives the opposite point.

Lean: `FourthRoot.complete_addition`; `FourthRoot.total`, `AnyPrime.total` (both triples are points of the curve and the output is their sum); `AnyPrime.printed` (the general text is the printed one for $p\equiv7\pmod8$); `FourthRoot.v_zero`, `FourthRoot.neg`. The descriptions by simplified SWU and by the trace are argued. Checked: [identities.py](../code/explore/identities.py). Tested: [fourth_root_law.py](../code/explore/fourth_root_law.py).

### 2.3 The sign lemma and the factorisation

Let $n^\circ(P)$ be the number of preimages of $P$ among the inputs with $u,v\ne0$. The next lemma does not depend on which root $r$ the power returns.

**Lemma 2.6 (sign).** Let $s\mapsto r(s)$ be any choice of one of the two roots in Lemma 2.2, and let the map use $r(s)$ for even $u$ and $-r(s)$ for odd $u$. Then

```math
n^\circ(P)=\frac12\sum_{\varepsilon=\pm1}\bigl|\{(A,A')\in H_\varepsilon^\circ\times C_\varepsilon^\circ:\ \varphi_\varepsilon(A)+F_\varepsilon(A')=P\}\bigr| .
```

*Proof.* Fix $\varepsilon$. An input with $\chi(s)=\varepsilon$ gives the pair $((u,z/v),(z,w))$ with $w=\pm qr(s)$, the sign being set by the parity of $u$. Conversely, a pair $((u,y),(z,w))$ whose $w$ has the sign that belongs to $u$ comes from exactly one input, $v=z/y$: here $y\ne0$, $s=g(x_0+\eta u^2)v^2=\varepsilon z^2$, and $z$ is the root of Lemma 2.2 because $zq=w^2$. The involution $((u,y),A')\mapsto((-u,\varepsilon y),A')$ fixes both points of $E$ and changes the parity of $u$, so it exchanges the pairs that come from inputs with those that do not. ∎

**Lemma 2.7 (factorisation).** For $Q\in E(\mathbb F_p)$ let $`a_+(Q)=1`$ if $Q$ is finite and $W_1(Q)$ is a nonzero square, $`a_-(Q)=1`$ if $Q$ is finite and $W_2(Q)$ is a square, and $a_\varepsilon(Q)=0$ otherwise. Let $b_\varepsilon(Q)$ be the number of points of $C_\varepsilon^\circ$ over $Q$. Then $`n^\circ=a_+\ast b_++a_-\ast b_-`$, with convolution on the group. The totals are $`\sum a_+=(p-3)/2`$, $`\sum a_-=(p+1)/2`$ and $\sum b_\varepsilon=p-1$, and $b_+\le4$, $b_-\le8$.

*Proof.* The fibre of $\varphi_\varepsilon$ in $H_\varepsilon^\circ$ over $Q$ consists of the nonzero roots $u$ of $u^2=W_1(Q)$ or $W_2(Q)$, each with one $y$, and has $2a_\varepsilon(Q)$ points. ∎

Lean: [`fibre_good`](../lean/Proof/FourthRoot/Inverse.lean), [`sum_aCount`](../lean/Proof/FourthRoot/Factors.lean) (the sum of the first two totals), [`sum_bCount`](../lean/Proof/FourthRoot/Factors.lean), [`bCount_le`](../lean/Proof/FourthRoot/Factors.lean); `AnyPrime.bias_onPairs` holds for any choice of roots. Tested, also with a random choice of roots: [fourth_root_law.py](../code/explore/fourth_root_law.py).

### 2.4 Character sums

For a function $f$ on $E(\mathbb F_p)$ and a character $\psi$ of the group, write $\hat f(\psi)=\sum_Qf(Q)\psi(Q)$.

**Lemma 2.8.** Let $\gamma\in\mathbb F_p$ and let $\psi$ be any character. Then $\vartheta_\gamma=1+\sum_{Q\ne O}\chi(x(Q)-\gamma)\psi(Q)$ has $|\vartheta_\gamma|\le2\sqrt p$.

*Proof.* The function $x-\gamma$ has divisor $(R)+(-R)-2(O)$ with $R\ne-R$, because $g(\gamma)\ne0$. So the quadratic character that it defines on the places of $E$ has conductor $(R)+(-R)$, and its value at $O$ is 1, since $(x-\gamma)x^2/y^2$ takes the value 1 there. Through Lang's isogeny, $\psi$ is an unramified character. The product is ramified at $R$, hence geometrically nontrivial, and its $L$-function is a polynomial of degree $2\cdot1-2+2=2$ whose inverse roots have absolute value $\sqrt p$ ([Weil](references.md#wei48a); in this form [Farashahi et al.](references.md#ffstv13), Lemma 6 with Example 5). The sum over the places of degree 1 is $\vartheta_\gamma$, and it is minus the sum of the inverse roots. ∎

**Corollary 2.9.** For $\psi\ne1$, $`|\hat a_+(\psi)|\le\sqrt p+2`$ and $`|\hat a_-(\psi)|\le\sqrt p`$.

*Proof.* $\sum_{Q\ne O}\psi(Q)=-1$, $\chi(W_1)=\chi(x-x_0)$ and $\chi(W_2)=-\chi(x-x_1)$. Hence $`2\hat a_+=\vartheta_{x_0}-2-\psi(P_0)-\psi(-P_0)`$ and $`2\hat a_-=-\vartheta_{x_1}`$. ∎

Lean: `FourthRoot.weil`, with $2\sqrt p+1$ for the sum over the finite points, by [Bombieri's](references.md#bom73) form of [Stepanov's](references.md#ste69) method; [`aCount_char_true`](../lean/Proof/FourthRoot/Factors.lean), [`aCount_char_false`](../lean/Proof/FourthRoot/Factors.lean) (the second with $\sqrt p+1$). Tested: [fourth_root_law.py](../code/explore/fourth_root_law.py).

### 2.5 The distance

**Lemma 2.10 (convolution).** Let $f,f'$ be real functions on the group with $|\hat f(\psi)|\le S$ for $\psi\ne1$. Then

```math
\sum_P\Bigl|(f\ast f')(P)-\frac{\hat f(1)\hat f'(1)}N\Bigr|\le S\sqrt{N\textstyle\sum f'^2-(\sum f')^2}.
```

*Proof.* By Cauchy–Schwarz and Parseval the square of the left side is at most $\sum_{\psi\ne1}|\hat f(\psi)\hat f'(\psi)|^2$, and $\sum_{\psi\ne1}|\hat f'(\psi)|^2=N\sum f'^2-(\sum f')^2$. ∎

Only one factor needs Weil's bound; the other needs few collisions. This is the method of [Farashahi et al.](references.md#ffstv13) (Theorem 3) and [Tibouchi and Kim](references.md#tk17) (Corollary 1).

**Theorem 2.11.** Let $c_\varepsilon=\sum_Qb_\varepsilon(Q)^2$. On pairs of field elements, whatever the map returns for $uv=0$,

```math
\Delta\le\frac{(\sqrt p+2)\sqrt{Nc_+-(p-1)^2}+\sqrt p\,\sqrt{Nc_--(p-1)^2}}{2p^2}+\frac{2p-1}{p^2}.
```

*Proof.* The law of the output is a mixture, with weights $(p-1)^2/p^2$ and $(2p-1)/p^2$, of the law on $uv\ne0$ and a law at distance at most 1 from uniform. Apply Lemma 2.10 to each branch; the means add up to $(p-1)^2/N$. ∎

The fibre bounds of Lemma 2.7 give $c_+\le4(p-1)$ and $c_-\le8(p-1)$, and Theorem 3.2 gives $c_\pm\le3p+O(\sqrt p)$:

| $`c_+`$, $`c_-`$ | $\Delta\sqrt p$, leading term | P-384, below | P-521, below |
|---|---|---|---|
| $4p$, $8p$ | $(\sqrt3+\sqrt7)/2=2.19$ | $2^{-190.86}$ | $2^{-259.36}$ |
| $3p$, $3p$ | $\sqrt2=1.41$ | $2^{-191.49}$ | $2^{-259.99}$ |

On small curves $\Delta\sqrt p$ is close to 0.40, the value for a random function on $p^2$ inputs. Reading bytes adds the term of section 1.8.

Lean, for the map as written: [`conv_l1_le`](../lean/Proof/Statistics.lean); first row `AnyPrime.bias_onPairs` (with $\sqrt p+1$ in the second term); second row `FourthRoot.bias_onPairs` ($\sqrt{2/p}+2200/p$) and, from bytes, `FourthRoot.bias_numbers`. Tested: [fourth_root_law.py](../code/explore/fourth_root_law.py), [preimages.py](../code/explore/preimages.py).

### 2.6 The total branch added to another map

**Proposition 2.12.** Let $a(Q)$ count the preimages of $Q$ under the total branch. It is 2 on class $++$ and at $P_0$, 1 on the mixed classes and at $-P_0$, and 0 on class $--$ and at $O$. The image has $(3p-1-\tau-\kappa)/4$ points, $\sum a^2=(3p+1+\tau+\kappa)/2$, and $|\hat a(\psi)|\le2\sqrt p+\sqrt2$ for $\psi\ne1$. If $f:\mathbb F_p\to E(\mathbb F_p)$ is any map and $c_f$ is the number of pairs $(j,j')$ with $f(j)=f(j')$, then the sum of the total branch at $t$ and $f(j)$ has

```math
\Delta\le\frac{(2\sqrt p+\sqrt2)\sqrt{Nc_f-p^2}}{2p^2}.
```

For two copies of the total branch this is $1/\sqrt{2p}+O(1/p)$, about $2^{-192.5}$ and $2^{-261.0}$. For fibres of size at most $M\ge2$ it is at most $\sqrt{(M-1)/p}+O(1/p)$, and the same bound holds if $c_f\le Mp+O(1)$.

*Proof.* By the proof of Theorem 1.4, each source that is a nonzero square gives one $t$, and $t=0$ gives $P_0$; so $`a=a_++a_-`$ but for one more at $P_0$. The sizes are in Lemma 1.5. From the proof of Corollary 2.9, $\hat a=(\vartheta_{x_0}-\vartheta_{x_1})/2-1+(\psi(P_0)-\psi(-P_0))/2$, and the last term is imaginary of size at most 1. Apply Lemma 2.10. ∎

That two copies add up to an admissible encoding is Theorem 2 of [Koshelev](references.md#kos24a). The simplified SWU map of RFC 9380 has fibres of size at most 4 apart from three exceptional inputs, and $c_f\le4p+21$. So its sum with the total branch, on the halves of DERIVE's input, is within $\sqrt{3/p}+O(1/p)$ of uniform: $2^{-191.2}$ and $2^{-259.7}$.

Lean, with $2\sqrt p+3$ for the character sums and $36\sqrt p$ for $\kappa$:

- the total branch: `Sums.total_preimages` ($a\le2$), [`fibre_signs`](../lean/Proof/TotalBranch.lean) (the values), [`card_missed`](../lean/Proof/TotalBranch.lean), [`collisions_mapTotal`](../lean/Proof/TotalBranch.lean) (all for $p\equiv3\pmod4$), their consequence `Sums.total_alone`, and `Sums.total_characters`;
- its sum with any map: `Sums.bias_add`, `Sums.bias_add_of_preimages`;
- two copies: `Sums.bias_twice`, `Sums.twice_eq` and, from bytes on the two curves, `Sums.twice_numbers`;
- with simplified SWU: `Sums.swu_collisions`, `Sums.swu_numbers`.

Tested: [total_branch.py](../code/explore/total_branch.py).

## 3. The fourth-root map: preimage counts

This section counts the preimages of each single point and the collisions of $F_\varepsilon$. The setting is that of section 2 with $p\ge11$. Besides the Riemann–Hurwitz formula and the theorem of the cube, the tool is the Hasse–Weil bound: a smooth, projective, geometrically irreducible curve of genus $G$ over $\mathbb F_p$ has $p+1+T$ points with $|T|\le2G\sqrt p$.

**Theorem 3.1.** For $P\in E(\mathbb F_p)$, the identity included, let $n^\times(P)$ be the number of preimages $(u,v)$ with $v\ne0$ and $n_0(P)$ the number with $v=0$. Then

```math
p-34\sqrt p-11\ \le\ n^\times(P)\ \le\ p+34\sqrt p+5,\qquad n_0(P)\le 66 .
```

So the map is onto for $p\ge1178$. For a uniform pair of field elements on P-384 and P-521, every point has probability within a factor $1\pm2^{-186.9}$ and $1\pm2^{-255.4}$ of $1/N$.

**Theorem 3.2.** The collision counts of Theorem 2.11 satisfy $c_+\le 3p+10\sqrt p-3$ and $c_-\le 3p+106\sqrt p+15$. With these values Theorem 2.11 gives $\Delta\le\sqrt{2/p}+O(1/p)$.

Lean, by Stepanov's method and with larger constants: `FourthRoot.count_bounds` (all preimages within $520\sqrt p+479$ of $p$), `FourthRoot.count_v_zero` (352), `FourthRoot.onto` ($p\ge2^{19}$), `FourthRoot.pointwise_384` and `FourthRoot.pointwise_521` ($1\pm2^{-182}$, $1\pm2^{-251}$), [`collide_true`](../lean/Proof/Sharp/Collide.lean) ($3p+102\sqrt p$), [`collide_false`](../lean/Proof/Sharp/Collide.lean) ($3p+8272\sqrt p+258$). Checked: [ramification.py](../code/explore/ramification.py). Tested: [preimages.py](../code/explore/preimages.py).

Both proofs rest on the ramification of the four maps to $E$. Function fields are taken over $`\bar{\mathbb F}_p`$. These maps have degree at most 8 and $p\ge11$, so their Galois closures have degree prime to $p$, ramification is tame and inertia groups are cyclic.

### 3.1 Ramification

Write $x=B\xi$, so that $g(x)=B^3(\xi^3+K\xi-4K)$. This cubic is irreducible, so it has no root in $\mathbb F_{p^2}$.

**The first maps.** $`H_+`$ is the cover $u^2=W_1$ of $E$ and $`H_-`$ is the cover $u^2=W_2$. The divisor of $W_1$ is $(P_0)+(-P_0)-2(O)$, and that of $W_2$ is $2(O)-(P_0')-(-P_0')$, where $P_0'$ has abscissa $x_1$. So $`\varphi_+`$ is branched exactly over $\pm P_0$, which are rational and lie under $u=0$, and $`\varphi_-`$ exactly over $\pm P_0'$, which are not rational because $g(x_1)=-\eta^3$. Over $O$ the map $`\varphi_+`$ has the two points at infinity, which are rational, and $`\varphi_-`$ has the two points with $u=0$, which are not.

**The second maps.** The abscissa of $F_\varepsilon$ is $B\xi_\varepsilon(z)$ and the ordinate is $w$ times a rational function of $z$. Hence the function field of $C_\varepsilon$ is generated by $z$ over that of $E$, and over a point of $E$ with $y\neq0,\infty$ the ramification indices of $F_\varepsilon$ are those of $\xi_\varepsilon$. Let $`d_+=4`$ and $`d_-=8`$ be the degrees. The rational points of $C_\varepsilon$ are those of $C_\varepsilon^\circ$ and one point over each of $z=0$ and $z=\infty$; these two map to $O$.

**Lemma 3.3.** $`F_+`$ is totally ramified over the two points $\pm R$ with $\xi=4$, has two points of index 2 over each of the two points with $\xi=-12$, and is unramified elsewhere.

*Proof.* We have

```math
\xi_+=4+\frac{(1-z)^4}{z(1+z)^2}=-12+\frac{(z^2+6z+1)^2}{z(1+z)^2}.
```

The cubic takes the nonzero values $64$ at $4$ and $-16(K+108)$ at $-12$. This gives ramification $2\cdot3+2\cdot2=10$, which is the total $2\cdot6-2$ for a map from genus 6 to genus 1. ∎

For the other branch let $p\equiv7\pmod 8$. For $p\equiv3\pmod8$ Lemma 3.4, its proof and the second half of section 3.5 hold with $-z$ in place of $z$ everywhere except in the equation of $`C_-`$ (Lemma 2.4). Put $\mu=-4z/(1+z^2)$, and let $\omega$ be a root of $\mu^2+\mu+1$.

**Lemma 3.4.** $`F_-`$ is ramified at ten points, each of index 2: the eight points with $\mu=\omega$ or $\omega^2$ and the two points with $z=-1$. Every fibre of $`F_-`$ contains an unramified point, except over the two points with $\xi=8$ when $K=-144$. As a function of $\mu$, $`\xi_-`$ has degree 4 and monodromy group $S_4$.

*Proof.* With $Y=16(1-\mu)^3+K\mu^2$ we have $16(m^3-k)=l^3Y$ and

```math
\xi_-=\frac{16(\mu+1)(\mu-1)^3+K\mu^2}{4\mu(\mu+2)(\mu-1)^2},\qquad
\frac{d\xi_-}{d\mu}=-\frac{(\mu^2+\mu+1)\,Y}{2\mu^2(\mu+2)^2(\mu-1)^3}.
```

At $\mu=0,1,-2$ the numerator of $`\xi_-`$ is $-16$, $K$, $4(K+108)$ and $Y$ is $16$, $K$, $4(K+108)$. So $`\xi_-`$ has degree 4 in $\mu$, with poles of orders 1, 2, 1. At a root of $Y$ the ordinate of $`F_-`$ vanishes, so $`\xi_-`$ is a root of the cubic. The root of $Y$ then generates a field containing $\mathbb F_{p^3}$, so $Y$ is irreducible, and its three roots go to the three roots of the cubic. In particular $Y$ vanishes neither at a rational $\mu$ nor at $\omega,\omega^2$. The critical points of $`\xi_-(\mu)`$ are thus $1$, the roots of $Y$, $\omega$ and $\omega^2$: six distinct points of index 2, which exhaust the total $2\cdot4-2$, so that $\mu=\infty$ is not critical.

The values $\xi(\omega)=-K(1-\omega)/36-4\omega^2$, $\xi(\omega^2)$ and $\xi(2)=(K+12)/8$ are finite and lie in $\mathbb F_{p^2}$, so they are not roots of the cubic. The first two are equal exactly when $K=-144$, and are then equal to 8. Over $\infty$ and over the roots of the cubic the inertia groups of $`\xi_-(\mu)`$ are generated by transpositions, and so they are over $\xi(\omega)$ and $\xi(\omega^2)$ if these differ. The subgroup generated by all transpositions in the monodromy group is normal, and its fixed field is a tame cover of the $\xi$-line branched over at most one point, hence trivial. A transitive group generated by transpositions is the symmetric group.

The map $z\mapsto\mu$ has degree 2 and is ramified at $z=1$, $\mu=-2$ and at $z=-1$, $\mu=2$. The value 2 is not a critical point of $`\xi_-(\mu)`$: it is not $1$ or a root of $Y$, and $2^2+2+1=7\neq0$. So away from the poles and the roots of the cubic, $`\xi_-(z)`$ has five critical points of index 2, four over $\omega,\omega^2$ and $z=-1$. Each has two points of $`C_-`$ above it, and these ten exhaust the total $2\cdot6-2$. A fibre without unramified points needs a fibre of $`\xi_-(\mu)`$ made of $\omega$, $\omega^2$ and $2$, which have multiplicities $2,2,1$; the sum must be 4, so the fibre consists of $\omega$ and $\omega^2$. ∎

The condition $K=-144$ is $a^3=-9b^2$.

### 3.2 The curve of preimages

Fix $P\in E(\mathbb F_p)$, and let $\Gamma_\varepsilon$ be the smooth model of the curve of pairs $(A,A')\in H_\varepsilon\times C_\varepsilon$ with $\varphi_\varepsilon(A)+F_\varepsilon(A')=P$. It is the double cover $u^2=h$ of $C_\varepsilon$, where $h(A')$ is $W_1$ or $W_2$ evaluated at $P-F_\varepsilon(A')$.

**Lemma 3.5.** $\Gamma_\varepsilon$ is geometrically irreducible for every $P$. Its genus is at most 15 for $\varepsilon=1$ and at most 19 for $\varepsilon=-1$.

*Proof.* We show that $h$ is not a square in the function field $`\bar{\mathbb F}_p(z)(\sqrt{zq})`$ of $C_\varepsilon$.

Let $P=O$. Then $h$ is a function of $z$ alone, so it is a square only if $h$ or $hzq$ is a square in $`\bar{\mathbb F}_p(z)`$. At $z=0$ the function $\xi_\varepsilon$ has a simple pole, so $h$ has odd order. At a root of $q(\varepsilon z^2)$ the abscissa is a root of $g$, hence not $x_0$, $x_1$ or $\infty$, so $hzq$ has order 1.

Let $P\neq O$ and suppose that $h$ is a square. Then $F_\varepsilon$ factors through the double cover $L$ of $E$ obtained from $H_\varepsilon$ by $Q\mapsto P-Q$, which is branched exactly over $P\pm P_0$ or $P\pm P_0'$. For $\varepsilon=1$, total ramification over $R$ and $-R$ forces $L$ to be branched over both. For $\varepsilon=-1$, every index over a branch point of $L$ is even, so by Lemma 3.4 the branch points are the two points with $\xi=8$. In both cases the two branch points are opposite, so their sum $2P$ is $O$, which is impossible since $N$ is odd.

The cover $\Gamma_\varepsilon\to C_\varepsilon$ can be branched only at points over the two branch points of $L$, of which there are at most $2d_\varepsilon$. So $2G-2\le 2\cdot10+2d_\varepsilon$. ∎

### 3.3 Preimages with nonzero v

Let $n_\varepsilon(P)$ be the number of preimages with $v\neq0$ in branch $\varepsilon$, and let $\gamma_\varepsilon$ be the number of rational points of $\Gamma_\varepsilon$. By Lemma 2.6, the preimages with $u\ne0$ are half as many as the pairs $(A,A')$ in $H_\varepsilon^\circ\times C_\varepsilon^\circ$. We compare these pairs with the points of $\Gamma_\varepsilon$, fibre by fibre over the rational points $A'$ of $C_\varepsilon$. Put $Q=P-F_\varepsilon(A')$. If $\varphi_\varepsilon$ is not branched over $Q$, the rational points of $\Gamma_\varepsilon$ over $A'$ correspond to those of $H_\varepsilon$ over $Q$. The two points $A'$ outside $C^\circ_\varepsilon$ have $Q=P$.

*The other branch.* For $\varepsilon=-1$, no rational $Q$ is a branch point, every rational point of $`H_-`$ is in $`H_-^\circ`$, and $u=0$ does not occur in this branch. The two points outside $`C_-^\circ`$ carry 0 or 4 rational points together. Hence $`n_-(P)`$ is $`\gamma_-/2`$ or $`\gamma_-/2-2`$, and

```math
-19\sqrt p-2\ \le\ n_-(P)-\frac{p+1}2\ \le\ 19\sqrt p .
```

*The square branch.* The difference $`n_+(P)-\gamma_+/2`$ comes from three kinds of points $A'$. The $`b_+(P)\le4`$ points of $`C_+^\circ`$ with $Q=O$ each carry two rational points with $A$ at infinity, which are not preimages. The two points outside $`C_+^\circ`$ carry at most four. These two kinds contribute between $-6$ and $0$. A point of $`C_+^\circ`$ with $Q=\pm P_0$ and ramification index $i$ carries one rational point if $i$ is odd, and none or two if $i$ is even; it gives one preimage with $u=0$ or none, according to the sign of $w$. Its contribution is at most $i/2$ in absolute value, and the indices over the two points $P\mp P_0$ add up to 8. Hence

```math
-15\sqrt p-10\ \le\ n_+(P)-\frac{p+1}2\ \le\ 15\sqrt p+4 .
```

The sum of the two displays is the first claim of Theorem 3.1.

### 3.4 The line v = 0

The inputs $(u,0)$ and $(u,1)$ have the same image. For $v=1$ the triple $(u,z,w)$ lies on the curve $D_\varepsilon$ given by $z^2=\varepsilon g(x_0+\eta u^2)$ and $w^2=zq(\varepsilon z^2)$, and the output is $\Psi=\varphi_\varepsilon(u,z)+F_\varepsilon(z,w)$. The curve $D_\varepsilon$ is a double cover of $H_\varepsilon$, geometrically irreducible because $zq$ has simple zeros at the six points with $z=0$, and it has degree 6 over $C_\varepsilon$. As maps from $D_\varepsilon$, the two summands have degrees $4$ and $6d_\varepsilon$. The degree of a map from a curve to $E$ obeys the parallelogram law $\deg(f+f')+\deg(f-f')=2\deg f+2\deg f'$ (theorem of the cube), and the automorphism $w\mapsto-w$ exchanges the sum and the difference. So $\deg\Psi=4+6d_\varepsilon$, which is 28 and 52. For $\varepsilon=1$ the map $\Psi$ is invariant under $u\mapsto-u$, so it has degree 14 on the quotient, and of two points $(\pm u,z,w)$ only one has the sign of $w$ that the map chooses. Thus $n_0(P)\le14+52$. Finally $n=n^\times+n_0$, so $n(P)N/p^2$ differs from 1 by at most $34/\sqrt p+|\tau|/p+O(1/p)$, and the values of $\tau$ are in [the specification](spec.md#4-properties). This completes the proof of Theorem 3.1. ∎

### 3.5 Collisions

The number $c_\varepsilon$ counts the pairs $(A,A')$ of points of $C_\varepsilon^\circ$ with the same image.

**The square branch.** If the image of $A$ is not $O$, the points $A'$ correspond to the values $z'\ne0$ in $\mathbb F_p$ with $`\xi_+(z')=\xi_+(z)`$, since the ordinate then determines $w'$. With $U=z+1/z$ we have $`\xi_+=(U^2+12)/(U+2)`$, so these are the $z'$ with $U'=U$ or $(U+2)(U'+2)=16$. As $q(1)=16^3B$, the points over $z=1$ are rational when $\chi(B)=1$, and those over $z=-1$, which map to $O$, when $\chi(B)=-1$. The two conditions on $U'$ hold at once only for $(U+2)^2=16$, that is $U=2$ ($z=1$, which pairs only with itself) or $U=-6$. So the pairs with $U=U'$ number $2(p-3)+2$ or $2(p-3)+4$. For the others let $t=(1+z)/(1-z)$, the $u'$ of Lemma 2.3. Then $U+2=4t^2/(t^2-1)$, the condition is $t^2+t'^2=1$ with $t,t'\ne0,\pm1$, and $zq(z^2)$ is $(t^2-1)J(t)$ times a square, where

```math
J(t)=(t+1)^{12}q(z^2)=256B\bigl(16(t^4-t^2+1)^3+K(t^4-t^2)^2\bigr).
```

The number of these pairs is the sum over $t\ne0,\pm1$ of $(1+\chi(1-t^2))(1+\chi((t^2-1)J))$. The terms $1+\chi(1-t^2)$ add up to $p-3$, as the conic has $p+1$ affine points. The terms $\chi((t^2-1)J)=\chi(zq(z^2))$ cancel under $z\mapsto-z$. The product term is $\chi(-J)$. The polynomial $J$ has degree 12, simple roots, leading coefficient $4096B$ and the value $4096B$ at $0$ and $\pm1$. So the curve $y^2=-J(t)$ has genus 5 and $p+1+T$ points with $|T|\le10\sqrt p$, and the terms $\chi(-J)$ add up to $T+4\chi(B)$. Since $z=1$ is not among these $t$, the two kinds of pairs overlap only at $U=U'=-6$, over $\xi=-12$. There $z$ is rational when $\chi(2)=1$, and then $w$ is rational when $\chi(B)=1$, because $-(K+108)$ is a square (the discriminant of the cubic is $-4K^2(K+108)$); this makes 8 pairs. Therefore $`c_+=3p+T-9`$ if $\chi(B)=-1$, and $`c_+=3p+T-11`$ or $3p+T-3$ if $\chi(B)=1$ and $p\equiv7$ or $3\pmod8$.

**The other branch.** As $s^6q(1/s)=q(s)$ and $\mu$ is invariant under $z\mapsto1/z$, there is an involution $\iota(z,w)=(1/z,\pm w/z^7)$ of $`C_-`$ with $`F_-\circ\iota=F_-`$. The fibre product of $`F_-`$ with itself contains the diagonal and the graph of $\iota$, which give at most $2(p-1)$ pairs. Let $\Gamma'$ be the smooth model of the rest, of degree $64-16=48$ over $E$.

*Irreducibility.* Over the function field of $E$, the monodromy group of $\mu$ is a subgroup of index at most 2 in the group $S_4$ of Lemma 3.4, so it is doubly transitive, and the pairs $(\mu,\mu')$ of distinct conjugates form one irreducible curve $X$ of degree 12 over $E$. As $\mu z^2+4z+\mu=0$, the curve $\Gamma'$ is obtained from $X$ by adjoining the square roots of $4-\mu^2$ and $4-\mu'^2$. The fibre of $`\xi_-(\mu)`$ through the simple point $2$ contains at most one of $\omega,\omega^2$, so it has another simple point $\mu_0$, and $\mu_0\ne\pm2$. At a point of $X$ with $(\mu,\mu')=(2,\mu_0)$ the function $4-\mu^2$ has order 1, because $X$ is unramified over the $\xi$-line there, and $4-\mu'^2$ has order 0, or $-2$ if $\mu_0=\infty$. By this and by symmetry, none of $4-\mu^2$, $4-\mu'^2$ and their product is a square on $X$.

*The genus is at most 53.* The map $\Gamma'\to E$ is branched only where $`F_-`$ is, and there inertia is generated by an involution of the eight sheets, which form four blocks of two under $\iota$. The sheets of $\Gamma'$ are the 48 ordered pairs of sheets from different blocks. Over each of the two points with $\xi=\xi(2)$ the involution fixes six sheets in three blocks, hence 24 pairs, and contributes $(48-24)/2=12$. Over each of the four points with $\xi=\xi(\omega)$ or $\xi(\omega^2)$ it fixes four sheets in two blocks, hence 8 pairs, and contributes 20. If two of the three values are equal (all three cannot be), a contribution of at most 24 replaces $20+20$ or $20+12$. So $2G-2\le104$.

*The count.* Let $A'$ be neither $A$ nor $\iota A$. If one of the two points is unramified, the pair is a smooth point of the fibre product, hence a rational point of $\Gamma'$. Pairs with both points ramified exist only when two of the three values are equal, since the two ramified points over one value are exchanged by $\iota$ or, at $z=-1$, lie over different points. They number $2\cdot4\cdot2=16$ at most, for $K=-144$, and 8 at most for $\xi(2)=\xi(\omega)$. So $c_-\le2(p-1)+(p+1+106\sqrt p)+16$. This proves Theorem 3.2. ∎

### 3.6 The inverse

Let $p\ge1178$. One try of the inverse draws $s$ and a bit, and fails if $s=0$; otherwise these name one of the $2(p-1)$ points of $`C_+^\circ`$ and $`C_-^\circ`$, and the try solves for the point of $H_\varepsilon$ whose $u$ has the parity of the bit. It also fails if $Q=P-F_\varepsilon$ is $O$, if $W_1(Q)$ or $W_2(Q)$ is not a square, or if $u=0$ and the bit is 1. By the correspondence in the proof of Lemma 2.6, which extends to the even value $u=0$, the accepted choices match the preimages with $v\ne0$ one to one. By Theorem 3.1 a try succeeds with probability $n^\times(P)/(2p)$. This differs from $1/2$ by at most $(17\sqrt p+6)/p$ for every $P$, which is below $2^{-187.9}$ on P-384 and $2^{-256.4}$ on P-521. The accepted pair is uniform on the preimages with $v\neq0$, and so within $n_0/(n^\times+n_0)$ of uniform on all preimages. After at most $k$ tries the output is therefore within

```math
\frac{66}{p-34\sqrt p+55}+\Bigl(\frac12+\frac{17\sqrt p+6}{p}\Bigr)^{k}
```

of the uniform law on the fibre of $P$, for every $P$; the first term is below $2^{-377.9}$ and $2^{-514.9}$. With Theorem 2.11, the map is an admissible encoding from $\mathbb F_p^2$ in the sense of [Brier et al.](references.md#bci10), Definition 4, and the proof of Theorem 1.10 gives indifferentiability with $\epsilon$ the sum of $\Delta$, $2d/2^\ell$ and the last display.

Lean:

- one try: `FourthRoot.try_exact`, `FourthRoot.round_trip`, `FourthRoot.count_bounds` (success within $260/\sqrt p+64/p$ of $1/2$), `FourthRoot.mean_success` ($(p-1)/(2N)$ on average over the points);
- the law of the output: `FourthRoot.invert_fibre` (the display, with 352 over the number of preimages as its first term and the chance of failure itself in the second), `FourthRoot.invert_fibre_numbers` ($2^{-255}$, $2^{-319}$), `FourthRoot.invert_numbers` (the bytes, for a uniform point);
- the game: `FourthRoot.indifferentiable` and, with bits as coins, `FourthRoot.indifferentiable_bits`, with $\epsilon=2^{-191.499}$ for 256 tries and $2^{-259.999}$ for 320.

The program [preimages.py](../code/explore/preimages.py) computes all these counts on 38 curves with $p$ from 103 to 100003, in the four classes of $p$ modulo 16, including curves with $K=-144$ and with $K^2=-432$, where $\xi(2)=\xi(\omega)$, and with $K=20$, where $\mu_0=\infty$. It tests the formula for $`c_+`$ exactly and the other statements as inequalities, which hold with much room. The largest values are $|n^\times(P)-p|=6.2\sqrt p$, $`|c_+-3p|=4.4\sqrt p`$, $`|c_--3p|=9.3\sqrt p`$ (rounded up) and $n_0(P)=8$; the bound of 16 ramified pairs is attained.

## 4. From indifferentiability to games

Let $f:D\to E(\mathbb F_p)$ be either map on byte strings, $h$ and $F$ random oracles to $D$ and to the group as in Theorem 1.10, $f\circ h$ the construction, $S$ a simulator and $\epsilon$ its error: for all $q$, every distinguisher with $q$ queries has advantage at most $q\epsilon$ ([Game.lean](../lean/Spec/Game.lean)). Distinguishers are classical, and only their queries are counted.

**What the bound asks.** By itself it puts no limit on the cost of $S$. With no limit, the least possible $\epsilon$ is $\Delta(f)$: one query to the construction tests for the set of points with more than their share of preimages, and by Lemma 1.9 a simulator that samples fibres exactly has error $\Delta(f)$. On the two curves the proved error of DERIVE with bits as coins therefore exceeds the best by at most a thousandth of a bit. What Theorem 1.10 and section 3.6 add is that the simulator is cheap. It queries $F$ once and makes at most $k$ tries, each using at most three powers and a few inversions, and a loop whose success rate is $\pi$ makes at most $1/\pi$ tries on average.

**Proposition 4.1 (composition).** Let a game call one adversary $\mathcal A$, which keeps a state, and ask the construction, and let $\mathcal A$ ask $h$. Let $q$ bound the queries of game and adversary together. For every function $o$ of the point, the chance that $\mathcal A$ wins on $o(f(h(m)))$ differs by at most $q\epsilon$ from the chance that $\mathcal A$, with $S$ in place of $h$, wins on $o(F(m))$. If $S$ asks once for an answer, the second pair also makes at most $q$ queries.

*Proof.* Game and adversary together are a distinguisher, and each query to $S$ becomes at most one query to $F$. ∎

The function $o$ may be the affine point or its abscissa. Projective output is covered for games that treat all triples of a point alike. The games of the proposition are single-stage in the sense of [Ristenpart, Shacham and Shrimpton](references.md#rss11): several adversaries without a common state would each need their own copy of $S$.

**Proposition 4.2 (memory).** A simulator without state that asks at most $c$ queries for an answer has $\epsilon\ge(1-N/|D|)/(c+3)$.

*Proof.* Two answers to one message always agree in the real world, so they agree with probability at least $1-2\epsilon$ in the ideal one. A distinguisher can also run the simulator on the construction and compare the result with $h(m)$, with $c+1$ queries. In the ideal world the two agree as often, and in the real world with probability at most $N/|D|$. ∎

Hence a simulator that handles all $q$ either remembers its answers or asks roughly $1/\epsilon$ queries for each. It does not follow that a given multi-stage game is insecure.

**Proposition 4.3 (separation).** Let one oracle serve the construction on inputs $e(m)$ and other uses on inputs $e'(m')$, where $e,e'$ are injective with disjoint images. The bound $q\epsilon$ holds with only the queries on inputs $e(m)$ counted, and the other uses see an independent oracle. Inputs that begin with two tags are disjoint exactly when neither tag is a prefix of the other.

*Proof.* The values of a random oracle on disjoint sets are independent, and a distinguisher can simulate an independent oracle. If $b=a\Vert x$, then $a\Vert(x\Vert m')=b\Vert m'$; conversely, if $a\Vert m=b\Vert m'$, the shorter tag begins the longer. ∎

**Two instances.** Let $S$ ask once for an answer. With $q$ queries, an adversary finds a message that lands in a given set $T$ with probability at most $(q+1)(|T|/N+\epsilon)$; for a single point the preimage counts give the better $(q+1)\cdot O(1/N)$. Let $G$ generate the group. An adversary that names a message and the logarithm of its hash to the base $G$ gives an algorithm for the logarithm of any point $Q$: it answers queries to $F$ by $Q+rG$ with uniform known $r$ and loses $(q+1)\epsilon$. Besides the adversary it runs the inverse at most $q$ times and computes at most $q$ multiples of $G$.

Lean:

- the simulator: `least_error`, `simulator_asks_once`, `retry_cost`, `retry_bytes`, and `mean_tries` (at most $2+2^{-191}$ and $2+2^{-259}$ tries for DERIVE at finite points other than $P_0$, with field elements as coins); the cost of a try has no theorem and is read from its text;
- Proposition 4.1: `composition`, `composition_cost`, `composition_forms`, `composition_triple` and, for DERIVE, `composition_384`, `composition_521`, `composition_affine` (form C);
- Proposition 4.2: `memory`;
- Proposition 4.3: `separation` (for answers of one length, and for game and adversary taken as one program), `independent` (an independent oracle of any kind), `prefixes`;
- the two instances: `target`, `logarithm`.

## 5. The Legendre symbol

The C obtains the symbol of forms B, C, C′ and D from [symbol.c](../code/c/symbol.c), which runs half-delta division steps from $(f,g)=(p,x)$ with $0\le x<p$. The method and its proofs are in [note 000002](../../000002-fast-p521-p384/writeup/07-inversion.md#legendre-symbol), following [Hamburg](references.md#ham21). The choices particular to this routine follow, in the notation of that chapter.

**Signs.** Each step multiplies $(g/|f|)$ by $-1$ to the sum of three terms: the sum of bits 1 and 2 of the new $f$, a rise of bit 1 from 0 to 1, and a rise of the sign bit. The first term is even for $f=p\equiv7\pmod8$ and for $f=\pm1$, so its total does not change if it is taken before each step. For $x\ne0$ the run reaches $f=\pm1$ within [883 and 1199 steps](../../000002-fast-p521-p384/writeup/07-inversion.md#step-bounds), and the bound holds at every larger count; the routine runs 15 and 20 passes of 60 steps, each pass two groups of 30. For $x=0$, $f$ stays $p$, all terms are even, and 0 counts as a square.

**Groups of 30 steps.** The low 31 bits of $f$ and $g$ decide 30 steps. They also give bits 1 and 2 of $f$ before each step and bit 1 after the last, which is why the first term is taken early. The low bits do not give the sign of $f$. A marker $2^{62}$ is added to the word of $g$, so the high bits carry the image $(v,r)$ of the vector $(0,1)$ under the steps so far. The steps have positive determinant and keep the cyclic order of vectors, so $v$ and $f$ turn negative equally often modulo 2, up to a correction that the signs at both ends determine. The same correction joins the two groups of a pass. The other column $(u,q)$ of the group's matrix, with entries of size at most $2^{30}$, follows from $2^{30}f'=uf+vg$ and $2^{30}g'=qf+rg$ by a division modulo $2^{32}$.

**Shorter numbers.** For an $n$-bit prime and $x\ne0$, $|f|$ and $|g|$ are below $2^b$ after $m$ steps if $129n+19\le56m+73b$ and $1\le b\le521$, by the [polygons of note 000002](../../000002-fast-p521-p384/proofs/NistP/Inversion/CountSize.lean). The routine drops a limb of 60 bits when this allows it, on a schedule that depends only on the pass. For $x=0$ this cuts off the high bits of $f=p$, which does no harm: no pass changes $f$, and its low bits remain those of $p$.

**The inverse.** For form C′ and the inversions the routine also returns $1/x$. The same matrices act on $(d,e)=(0,64)$ modulo $p$, which keeps $64f\equiv dx$ and $64g\equiv ex$. A pass adds a multiple of $p$ to make the division by $2^{60}$ exact, so $|d|$ and $|e|$ grow by at most $p$ a pass and stay below $32p$. At the end $fd+32p$ lies in $(0,64p)$, one more exact division gives $fd/64\equiv1/x$ in $[0,2p)$, and a conditional subtraction reduces it. For $x=0$, $d$ stays 0, the last division gives $p$ and the subtraction 0.

Lean:

- [the model on words](../lean/Spec/Symbol.lean): `symbol_384`, `symbol_521`;
- the C text as read for AArch64 with the step in C: `symbol_text_384`, `symbol_text_521` and, for branches and addresses, `symbol_text_quiet`; its step is the model's, `symbol_text_step`;
- the text around any such step: `symbol_frame_384`, `symbol_frame_521`, and `symbol_frame_quiet` if the step writes only through its argument;
- one step in assembly: `Symbol.Asm.x86_step`, `Symbol.Asm.lanes_step`, `Symbol.Asm.a64_step`.

[SOUNDNESS.md](../SOUNDNESS.md#limitations) says which builds these cover.
