# Hiding a proof over bits with columns of random padding

The hash-based proofs of [merging and cutting proofs](../recursion/merging-cutting-proofs.md) commit to a table of bits, whose rows are Keccak states, and check it by a sumcheck over a 128-bit field. Their verifier is simple enough for another such proof to check it, which is how they merge. But their messages reveal combinations of the rows. Can we hide the table and keep the verifier simple?

For a close relative of that protocol, which we call RN, we can. Beside the 1,600 columns that hold a state we put 45 or 50 columns of random bits, the *pads*, which hide the sumcheck. A few more random columns, rows and polynomials hide the rest. Outside a tiny and recognizable set of challenges, the verifier's view is then exactly uniform among those that pass its checks (Theorem RH-Z). The soundness errors keep their form (Theorem RH-S), and a proof with enough rows can still check the masked verifier (Section 4).

The theorems are for RN and do not cover the original. The main difference is that RN's verifier takes thousands of public weights at the sumcheck's final point, which the original compresses to one field element for each proof being merged. The theorems also concern only the interactive oracle proof, so they need no computational assumption. They do not cover timing, or hiding against classical or quantum queries once the proof is compiled with Merkle trees and Fiat–Shamir. [Chapter 8](../../08-zero-knowledge.md) gives the background.

## The idea

A sumcheck is usually hidden by committing to a random polynomial over the large field $K$, adding it to the sum, and opening it at the final point. Our commitment holds bits, and proves just one thing about them: the value of a random combination of whole rows. So we put the mask inside the table. If it is made of columns, its final value arrives as a few more entries of that combination.

The sumcheck itself turns the bits into field elements. Arrange the rows in a grid, with 64 values of $a$ and at least 128 values of $b$. The first message is a polynomial in $a$, summed over $b$. Give each row one more random bit $A(a,b)$, and weigh it by $\beta(b)$, where $\beta$ runs through a basis of $K$. For each $a$, the sum $\sum_b\beta(b)A(a,b)$ is then a uniform element of $K$. So one column of bits adds to the message a uniform polynomial with 64 coefficients. The message has 316, and five columns, each multiplied by a fixed polynomial, cover them all. The prover only has to keep their total at zero, so that the claimed sum does not change.

In the last round nothing is left to sum over, and the first challenge does the work instead. By then $a$ has been replaced by a random $r_1\in K$. Read eight columns as one byte, an element of $`\mathbb{F}_{2^8}`$. Sixteen or more random bytes, interpolated over that field and evaluated at $r_1$, give a uniform element of $K$, unless $r_1$ lies in a proper subfield. So the last round takes five times eight columns. That makes 45 for two rounds, and a third round adds five.

## 1. The unmasked protocol RN

We use fields $G\subset B\subset K$ with $2^8$, $2^{16}$ and $q=2^{128}$ elements. Over $`\mathbb{F}_2`$, let $(e_u)$ be a basis of $B$, let $`(e_u^*)`$ be its dual under the trace, and let $`\epsilon_0,\ldots,\epsilon_{127}`$ be a basis of $K$, made of eight multiples of $(e_u)$. A row $x$ is also read as the polynomial $\sum_Ix_IX_I$, where the $`X_I\in\mathbb{F}_2[X]`$ form the Cantor basis, with $\deg X_I=I$.

### Rows and gates

A *hash call* is one run of Keccak-p with 12 rounds, which [Bertoni et al.](https://eprint.iacr.org/2023/342) use in TurboSHAKE. Round $i$ maps the state $`\mathsf{a}_i`$ to $`\chi(\mathsf{L}\mathsf{a}_i)+RC_i`$, where $\mathsf{L}$ is linear and $\chi$ is quadratic. We commit to only one state in three: call $c$ has the four rows $`w_{c,s}=\chi(\mathsf{L}\mathsf{a}_{3s})`$, $`s<4`$, of $k=1{,}600$ bits each. With 24 rounds it has eight. The *gates* are four maps on a row $x\in K^{1600}$, together written $\mathrm{Ga}$:

- $\mathrm{Fw}(x)=\chi\mathsf{L}(\chi\mathsf{L}(x+\kappa_0)+\kappa_1)$ runs two rounds forward. Here $\kappa=(\kappa_0,\kappa_1)\in K^{14}$ holds the bits of $`RC_{3s}`$ and $`RC_{3s+1}`$ that can be nonzero. The degree in $(x,\kappa)$ is 4.
- $\mathrm{Bk}(x)=\mathsf{L}^{-1}\chi^{-1}(x)$ runs one round backward. It has degree 3, by the formula $`\chi^{-1}(x)_i=x_i+(x_{i+1}+1)\chi(x)_{i+2}`$, which inverts $\chi$ on bits.
- $\mathrm{Id}(x)=x$.
- $`\mathrm{Pr}(x)_i=x_{2i}x_{2i+1}`$ multiplies entries in pairs.

The input of a call is $`\mathrm{In}(c)=\mathrm{Bk}(w_{c,0})`$, and its output is $`\mathrm{Out}(c)=\mathrm{Fw}(w_{c,3})+RC_{11}`$, or $`\mathrm{Fw}(w_{c,7})+RC_{23}`$ with 24 rounds. Rows of bits are the true run from $\mathrm{In}(c)$ exactly when neighbors meet at every *junction*:

```math
\mathrm{Fw}(w_{c,s})+RC_{3s+2}=\mathrm{Bk}(w_{c,s+1}).
```

To verify another proof we must also apply the gates to a vector over $K$. Such a *wide row* is $\sum_j\epsilon_jw_j$ for 128 committed bit rows $w_j$, its *copy rows*.

### The relation

The rows $w(a,b)$ lie on a grid $D_1\times D_2$, where $D_1\subset G$ has 64 points and $D_2$ has $m_2$. The rows with one value of $b$ form a *group*. A group may hold rows of calls, all with the same $s$, so that $\kappa$ depends on $b$ alone. Or it may hold one wide row, repeated for every $a$, and we then call $b$ a *wide point*; there $\kappa$ is a public value in $K^{14}$. An empty cell holds the zero row, which is not committed.

The relation is a list of equations, indexed by $e$, with public weights and right sides:

```math
\sum_{a,b}\langle\alpha^e(a,b),\mathrm{Ga}(w(a,b))\rangle=Y^e.
```

Empty cells have weight 0, and a wide row is weighed only at $a=0$. In a *merge proof*, one that verifies others, the equations say that its children are valid. Section 4 lists them.

Merging needs two more things. A proof sends *ports*, values that it shares with its parent and that the $Y^e$ may read. It also reveals one random evaluation $y$ of its witness, from which an extractor can recover that witness by rewinding. For this, pack the first row of each call into 13 elements of $K$, 128 bits at a time, and let row $a$ of a matrix $\Omega$ list the packs of the cells $(a,\cdot)$. With $j$ groups of first rows, $\Omega$ is $64\times 13j$. It determines the input of every call.

### The protocol

Number the committed bit rows $w_0,w_1,\ldots$ and pack them sixteen at a time into polynomials $`f_i=\sum_ue_uw_{16i+u}`$ over $B$, of degree below $k$. Steps 1 and 2 fix the table. Steps 3 to 5 are the sumcheck, which reduces the equations to a claim about one combination $v$ of the rows. Step 6 shows that $v$ is that combination.

1. The prover sends the ports and commits to the $f_i$ at $n$ points of $B$. The *leaf* at a point $x$ is $`(f_i(x))_i`$. For each of $R$ repetitions $h$, the verifier sends uniform multipliers $`\zeta_{hi}\in B[X]`$ of degree at most $r$.
2. The prover sends $`g_h=\sum_i\zeta_{hi}f_i`$, of degree below $k+r$. The verifier sends uniform vectors $`\mathbf{a}_1,\mathbf{a}_2`$ that fit the two sides of $\Omega$, and coefficients $\lambda_e$, which are distinct nonconstant monomials of degree at most 3 in uniform elements of $K$. Put $\alpha=\sum\lambda_e\alpha^e$ and $Y=\sum\lambda_eY^e$, and extend $w$, $\alpha$ and $\kappa$ off the grid by interpolation.
3. The prover sends $P_1(Z)=\sum_b\langle\alpha(Z,b),\mathrm{Ga}(w(Z,b))\rangle$, of degree at most 315. It also sends $`y=\mathbf{a}_1\Omega\mathbf{a}_2`$, and the polynomial $P_1'$ of degree at most 63 that interpolates $`\Omega\mathbf{a}_2`$ on $D_1$. The verifier sends $r_1,\nu\in K$. Since packing is linear, $P_1'$ is a sum like $P_1$ with weights on $\mathrm{Id}$ alone, and we add $\nu$ times those weights to $\alpha(r_1,\cdot)$.
4. The prover sends $P_2(Z)=\langle\alpha(r_1,Z),\mathrm{Ga}(w(r_1,Z))\rangle$, of degree at most $5(m_2-1)$. The verifier sends $r_2\in K$.
5. The prover sends $v=w(r_1,r_2)$. The verifier sends $\theta\in K$ of degree 128 over $`\mathbb{F}_2`$.
6. The prover sends $z=\sum_iW_if_i$, of degree below $k+127$, with the $W_i$ below. The verifier opens $t$ leaves, one at random in each of $t$ disjoint sets of points, the *strata*, of sizes $n_1,\ldots,n_t$.

The last step has to bridge two fields. We have $v=\sum_i\gamma_iw_i$ with coefficients in $K$: in terms of the Lagrange polynomials, $\gamma$ is $L_a(r_1)L_b(r_2)$ for the row at $(a,b)$, and $\epsilon_jL_b(r_2)$ for copy row $j$ at a wide point $b$. But the leaves are over $B$. So let $[\gamma]$ be the binary polynomial of degree below 128 that takes the value $\gamma$ at $\theta$, and put $`W_i=\sum_ue_u^*[\gamma_{16i+u}]`$. Let $\mathrm{rd}$ apply the trace to each coefficient of a polynomial over $B$. By duality $\mathrm{rd}(z)=\sum_i[\gamma_i]w_i$, which agrees with $v$ at $\theta$.

Besides lengths and hashes, the verifier checks:

- **C1.** $`\sum_{D_1}P_1=Y`$, and the values of $P_1'$ on $D_1$ have inner product $y$ with $`\mathbf{a}_1`$.
- **C2.** $`\sum_{D_2}P_2=(P_1+\nu P_1')(r_1)`$.
- **C3.** $\langle\alpha(r_1,r_2),\mathrm{Ga}(v;\kappa(r_2))\rangle=P_2(r_2)$.
- **C4.** $\mathrm{rd}(z)(\theta)=v(\theta)$.
- **C5.** The $g_h$ and $z$ agree with the opened leaves.

**Theorem RN (soundness).** Let $`A^*>k+2r`$ and $`\Theta=\max(A^*,k+r+127)-1`$. The six challenges have bad sets, each fixed by the transcript before it, of probabilities at most

```math
|B|^{-R(r+1)}\frac{\binom{n}{k+2r+1}}{\binom{A^*-r-1}{k+r}},\quad\frac{3}{q},\quad\frac{315}{q},\quad\frac{5(m_2-1)}{q},\quad\frac{k+16r}{q-2^{64}},\quad\frac{(\Theta/t)^t}{n_1\cdots n_t}.
```

If the verifier accepts and no challenge is bad, then the transcript up to the $g_h$ fixes bit rows that satisfy every equation, and $y$ is their true evaluation.

*Proof.* If at most $\Theta$ leaves pass C5, the last bad set consists of the choices among them, and the inequality of means bounds it. So suppose that more pass. We apply the polynomial-multiplier test, which is Theorem 1(b) of [testing Reed–Solomon rows](../short-proofs/reed-solomon-polynomial-multipliers.md), with the remark after it on repetitions. Off the first bad set, the leaves that agree with the $g_h$ are described by unique fractions $\hat f_i/D$, with $\deg D\le r$ and $`\deg\hat f_i<k+r`$. Let $`\varphi_i\in\mathbb{F}_2(X)`$ be their components on the $e_u$, which stand for the rows $w_i$, and put $\psi=\sum\gamma_i\varphi_i$. We show that $v\ne\psi$ unless the conclusion holds, and then that C4 forces $v=\psi$.

Positions that hold no row of the grid, such as unused ones in the last $f_i$, have $\gamma_i=0$, and we ignore their components. Suppose first that some other $\varphi_i$ is not a polynomial of degree below $k$. Take an $`\mathbb{F}_2`$-linear functional that kills all such polynomials but not $\varphi_i$, and extend it $K$-linearly. It kills $v$. Its value on $\psi$ is a nonzero polynomial in $(r_1,r_2)$, because the Lagrange polynomials are independent and the $\epsilon_j$ are a basis. So $v\ne\psi$, except with probabilities $63/q$ and $(m_2-1)/q$.

Otherwise the $\varphi_i$ are bit rows. If an equation is false, the combination of the equations by the $\lambda_e$ is false, off the second bad set. That, or a false $y$, makes $(P_1,P_1')$ false by C1. Off the next two bad sets, $(P_1+\nu P_1')(r_1)$, $P_2$ and $P_2(r_2)$ are false in turn, and C3 gives $v\ne\psi$. The two cases exclude each other, so each round pays only the larger error.

The rest is Theorem 3 of the same page, in its dual form. The product $\Delta$ of the 16 conjugates of $D$ is binary and clears the denominators. As $Dz$ agrees with $\sum W_i\hat f_i$ on more than $\Theta$ points, the two are equal, and then C4 makes $\theta$ a root of $\Delta(v-\psi)$. This polynomial has degree below $k+16r$, so off the fifth bad set it is zero. ∎

### Longer polynomials and a third axis

Our masks use polynomials that hold more than sixteen rows. Fix a monic $`T\in\mathbb{F}_2[X]`$ of degree $\mu$. Let rows have length $k_0$, read them as polynomials in $T$, and put $k=\mu k_0$. The gate $\mathrm{Id}$ reads a whole row, and the other three read only its 1,600 state entries. A polynomial over $B$ of degree below $k$ is uniquely $`\sum e_uX^pw_{u,p}(T)`$, over $`u<16`$ and $`p<\mu`$. So each $f_i$ now holds $16\mu$ rows, and we call $p$ the *phase* of a row. The map $\mathrm{rd}$ becomes the trace of the coefficient of $X^{\mu-1}$, and has values in $`\mathbb{F}_2[T]`$. In $W_i$ we use $`[\gamma](T)`$ and the basis dual to the $e_uX^p$ under $\mathrm{rd}$. Its members have degree below $\mu$, so $z$ has degree below $k+128\mu-1$.

The grid may also have $l=2$ or $3$ axes $D_1,\ldots,D_l$, of sizes $m_j\ge 2$. A group is still a line along the first axis. Wide points lie in $D_l$, and a wide row fills every cell with that last coordinate. The other points of $D_l$ are *bit points*. Step 4 and check C2 run once for each $j=2,\ldots,l$, with a polynomial $P_j$ that sums over the later axes.

**Theorem RN (general form).** Theorem RN holds for this protocol, with error $5(m_j-1)/q$ at $r_j$, with $k_0$ for $k$ in the error at $\theta$, and with $`\Theta=\max(A^*,k+r+128\mu-1)-1`$.

*Proof.* The components $\varphi_i$ now lie in $`\mathbb{F}_2(T)`$, and should be polynomials of degree below $k_0$. The two cases go as before, with a third axis treated like the second. The cited Theorem 3 covers any $\mu$, with $\Delta$ a multiple of $D$ in $`\mathbb{F}_2[T]`$ of degree at most $16r$ in $T$. ∎

## 2. The masked protocol RH

Here we leave out the ports, $y$ and $P_1'$, which return in Section 3. The verifier then sees five things, and each gets its own mask.

| What the verifier sees | What hides it |
|-|-|
| The combined row $v$ | A random wide row $N$ |
| The sumcheck polynomials $P_j$ | The pad columns $A$ and $C$ |
| The opened leaves | Random columns $H$, and spare rows beside $N$ |
| The polynomial $z$ | Random polynomials $M$ and $M'$ |
| The polynomials $g_h$ | Random polynomials $U_h$ |

**Parameters.** Take $\mu\ge 2$, $t\le k_0-128$ and $\epsilon_0=1$. Let $T$ be additive as a map on $B$, and let each stratum be a union of cosets of its kernel, so that $T$ takes distinct values at the opened points. The axes lie in $G$, so each has at most 256 points, with $m_1\ge 16$ and $m_j$ even for $`j<l`$. There are at least 128 groups of bit rows and, if $l=3$, at least 8 bit points. Nothing is left empty: every cell, every wide point and every position in the last $f_i$ holds a committed row. Idle rows have weight 0 in the equations, and get the added columns like any other.

**Columns.** The *witness columns* of a row are the state and any further entries that the equations read. We add $t'+5(l-1)+40$ columns, where $t'=\lceil t/\mu\rceil$. Only the gate $\mathrm{Id}$ reads them, with the following weights. These are fixed polynomials, which join $\alpha$ as they stand, without interpolation.

- The columns $H$ take the $t'$ lowest positions of a row, and have weight 0.
- The pads $A^j_d$, for $`j<l`$ and $`d<5`$, hide $P_j$. Their weights are $`\sigma_d(Z_j)\,\beta_j(Z_{j+1},\ldots,Z_l)`$. The polynomial $\beta_1$ interpolates $`\epsilon_0,\ldots,\epsilon_{127}`$ on 128 groups of bit rows, $\beta_2$ interpolates a basis $\omega_0,\ldots,\omega_7$ of $G$ on 8 bit points, and both are 0 on the rest of the grid. With $m=m_j$, and $s_j$ the vanishing polynomial of $D_j$, the five factors $\sigma_d$ are $1$, $s_j$, $s_jZ^{m-1}$, $s_jZ^{2m-2}$ and $s_jZ^{3m-4}$.
- The pads $`C_{du}`$, for $`d<5`$ and $`u<8`$, hide $P_l$. Their weights are $\omega_uZ_l^{d(m_l-1)}$.

**Rows.** We add a wide row $N$, at a wide point $c_N$ where every equation has weight 0. Its entries in $H$ are used up in hiding $v$, so the polynomials that hold it need other randomness for their leaves. We therefore put its copy rows in phases $p\ge 1$ of polynomials whose rows of phase 0 are *spare*: they lie outside the grid, with $\gamma=0$.

**Polynomials.** The prover also commits to $M$ and $M'$, of degree below $k$, which enter the $g_h$ like any $f_i$, and to $U_h$ of degree below $k+r$. It adds $U_h$ to $g_h$. It adds $`m_\theta(T)M+M'`$ to $z$, where $`m_\theta`$ is the minimal polynomial of $\theta$ over $`\mathbb{F}_2`$, so that $z$ has degree below $k+128\mu$. This does not disturb C4, since $`m_\theta`$ vanishes at $\theta$ and $M'$ is taken in the kernel of $\mathrm{rd}$.

**Randomness.** The prover draws $N$, the spare rows, $M$, $M'\in\ker\mathrm{rd}$, the $U_h$ and the added columns of all rows uniformly, subject to one condition: the weighted pads sum to 0 over the grid. It can meet this by solving for 128 bits of $A^1_0$ at $a=0$, since their weights are a basis of $K$.

**Valid challenges.** Challenges are *valid* if $`r_1\notin\mathbb{F}_{2^{64}}`$, $r_l\notin G$ and $\theta$ has degree 128. Uniform $r_1$ and $r_l$ are invalid with probability at most $2^{-64}+2^{-120}$, so against a verifier who draws them from all of $K$ the interactive proof hides to within that statistical distance. A verifier who draws only valid ones gets perfect hiding, with $q-2^{64}$ and $q-2^8$ in place of $q$ in the errors at $r_1$ and $r_l$. In the compiled proof a prover who meets an invalid one takes the next nonce, and the verifier tests only $\theta$. There the leaves are also salted, and every proof uses the masked format.

In a merge proof, a wide row copies the $v$ of a child. We tie the two only on the witness columns, so that the wide row's added columns stay random. The child's added entries enter its checks linearly, and the parent reads them directly from the hashed message.

### The masks do not help a cheating prover

**Theorem RH-S (soundness with masks).** The general form of Theorem RN holds for RH, with $`\Theta=\max(A^*,k+r+128\mu)-1`$.

*Proof.* The polynomial-multiplier test allows the offsets $U_h$. In each $Z_j$, a pad's weight has degree at most $4(m_j-1)$ and its column has degree at most $m_j-1$, so the $P_j$ keep their degrees. The prover has three new freedoms.

It may choose pads that do not sum to 0. But they are fixed with the $g_h$, before the $\lambda_e$, so they only add a constant to the combined equation. The $\lambda_e$ are nonconstant monomials, so a constant cannot cancel a false equation.

It may choose any fraction for $M$. After multiplication by $\Delta$, that term of $z$ is a polynomial multiple of $`m_\theta(T)`$, and drops out of C4.

It may choose $M'$ outside the kernel, with $`\mathrm{rd}(M')=\delta\in\mathbb{F}_2(T)`$. Then C4 compares $v$ with $\psi+\delta$. But this is the same as committing to another table. Add $\delta$ to every bit row of the grid, and to copy row 0 of every wide row. Since $\epsilon_0=1$ and the Lagrange polynomials sum to 1, these shifted rows combine to $\psi+\delta$. So the extractor recovers $M'$ and outputs the shifted rows, and we run the proof of Theorem RN on them. Its first case ignores components with $\gamma=0$. ∎

### The masks hide everything

The pads add polynomials $p_1,\ldots,p_l$ to the sumcheck's messages, and show their own combination $\mathbf{u}$ as part of $v$. The map from pads to $(p_1,\ldots,p_l,\mathbf{u})$ is linear over $`\mathbb{F}_2`$ and does not involve the witness. We need it to reach everything that the checks allow. The difficulty is that a pad meant for one round also appears in the others.

**Lemma O (the pads are onto).** On valid challenges, the pads of sum 0 map onto the space $V_0$ of all $(p_1,\ldots,p_l,\mathbf{u})$ with $\deg p_j\le 5(m_j-1)$ and

```math
\sum_{D_1}p_1=0,\qquad\sum_{D_j}p_j=p_{j-1}(r_{j-1})\ \text{ for }j\ge 2,\qquad p_l(r_l)=\langle\alpha_{\mathrm{pad}},\mathbf{u}\rangle,
```

where $`\alpha_{\mathrm{pad}}`$ lists the pads' weights at $(r_1,\ldots,r_l)$.

*Proof.* The image lies in $V_0$, as in any honest sumcheck. We take an element of $V_0$ and clear it piece by piece, by adding images of pads. Since $r_1$ has degree 16 over $G$ and $m_1\ge 16$, the map $(\pi_a)\mapsto\sum_aL_a(r_1)\pi_a$ from $G^{m_1}$ to $K$ is onto. Let $\iota$ be a $G$-linear section of it.

(i) *The first round.* The pads $A^1$ contribute $\sum_d\sigma_dx_d$ to $p_1$, where $x_d(a)$ is the sum of $\beta_1A^1_d(a,\cdot)$ over the groups. These values are free in $K$, except that those of $x_0$ sum to 0. Divide $p_1$ by $s_1$. Then $x_0$ covers the remainder, and the other four cover the quotient, which has degree at most $4m_1-5$. So we can clear $p_1$.

(ii) *The middle round, if $l=3$.* Take $A^2_0$ of even parity along the second axis. Then $A^2$ leaves $p_1$ alone, since the other $\sigma_d$ vanish on $D_2$. It contributes $\sum_d\sigma_dx_d$ to $p_2$, where now $x_d(b)=\sum_aL_a(r_1)\sum_u\omega_uA^2_d(a,b,c_u)$, over the 8 bit points $c_u$. By means of $\iota$ these values are free as in (i), so we can clear $p_2$.

For either $l$, only $p=p_l$ and $\mathbf{u}$ are left, and $p$ sums to 0 on $D_l$. Let $\tau$ be its sum over the wide points, which is also its sum over the bit points.

(iii) *The wide points, if $l=2$.* Choose $A^1_0$ so that $x_0$ is the constant $\tau$, and put $\tau/\omega_0$ in the entry $`C_{00}`$ of $N$. Each adds $\tau$ to $p_1$, so they cancel there, and the total stays 0. On the wide points only the second affects $p$, and it clears $\tau$.

(iv) *The last round.* Any entry of $\mathbf{u}$ can be set through $N$, because $`L_{c_N}(r_l)\ne 0`$. We clear the entries at $A$ in this way. Their weights vanish at $c_N$, so the earlier rounds and $\tau$ stay as they are. Changes to $N$ at $C$ with $`\sum_u\omega_uN_{du}=0`$ move $\mathbf{u}$ and no polynomial, so it remains to match $p$ and the five values $`y_d=\sum_u\omega_u\mathbf{u}_{du}`$.

With $m=m_l$, split $p=\sum_dZ^{d(m-1)}x_d$ into five pieces of degree below $m$. Neighboring pieces overlap in one coefficient: adding $c_dZ^{m-1}$ to $x_d$ and $c_d$ to $`x_{d+1}`$ leaves $p$ unchanged. These four overlaps move the values $x_d(r_l)$ independently, and the last equation of $V_0$ leaves exactly four dimensions to the $y_d$. So we can have $x_d(r_l)=y_d$ for all $d$.

Now write the $x_d$ into the pads $C$. At a wide point $c$, set $`\sum_u\omega_uC_{du}=x_d(c)`$ directly. At a bit point, set that sum to the byte $`\iota(x_d(c))_a`$ in every row with first coordinate $a$. This matches $p$ and the $y_d$. As $\iota$ is $G$-linear and $D_l\subseteq G$, these pads sum over the last axis to $E(Z_1)+\tau$, where $`E=\sum_aL_a\,\iota(\tau)_a`$, and that is all that the earlier rounds see. If $l=2$, it is zero because $\tau=0$. If $l=3$, then $p_2$ gains $E(r_1)+\tau=0$, and $p_1$ gains $m_2$ copies of $E+\tau$, which cancel because $m_2$ is even. ∎

**Theorem RH-Z (perfect special honest-verifier zero knowledge).** For any valid challenges and any witness, the verifier's view of RH is uniform subject to C1 to C5.

*Proof.* We go through the view in order. At each step a fresh block of the prover's randomness maps affinely onto the allowed values of the next part, and leaves the earlier parts unchanged.

1. The witness columns of $N$ make $v$ uniform on those columns, as $`L_{c_N}(r_l)\ne 0`$.
2. By Lemma O, the pads make the $P_j$ and the pad entries of $v$ uniform subject to C1 to C3.
3. In the $f_i$ that hold no part of $N$, the columns $H$ make the $t$ opened values uniform. They span the polynomials of degree below $\mu t'\ge t$, and the sumcheck does not read them.
4. The columns $H$ of $N$ make the rest of $v$ uniform.
5. In the $f_i$ that hold $N$, the spare rows make the opened values uniform. They form a uniform polynomial in $T$ of degree below $k_0$, and $T$ takes $t$ distinct values.
6. Divide $M'$ by $`m_\theta(T)`$. The kernel of $\mathrm{rd}$ is a free $`\mathbb{F}_2[T]`$-module with a basis of degree below $\mu$, so remainder and quotient are independent and uniform in it, within their degrees. The remainder makes $`z\bmod m_\theta(T)`$ uniform except for its image under $\mathrm{rd}$, which C4 fixes.
7. Phase 0 of the quotient makes the opened values of $M'$ uniform. It is unconstrained because $\mu\ge 2$, and has $k_0-128\ge t$ coefficients.
8. Finally, $M$ makes the quotient of $z$ by $`m_\theta(T)`$ uniform, and $U_h$ makes $g_h$ uniform. The opened values of $M$ and the $U_h$ then follow from C5. ∎

## 3. Ports, the evaluation and smaller grids

**Ports** are not hidden. They are inputs of the simulator, as are any data that the merger sends in the clear, and the right side of C1 reads them. The simulator also takes the weights. In a merge proof these come from the children's records (Section 4), so the masks hide the children's bodies but not their digests and challenges.

**The evaluation $y$** takes one more random column $S$, which a merge proof must have. The matrix $\Omega$ packs all the witness columns, not just the state. Its row $a$ gains one entry, the sum of $\beta_1S(a,\cdot)$ over the groups, and nothing else reads $S$. Challenges are now valid only if the matching entry $`\mathbf{a}_{2,*}`$ of $`\mathbf{a}_2`$ is nonzero, which fails with probability $1/q$.

Both theorems then hold with $y$ and $P_1'$ included. For soundness, $S$ is just another column of the table. For hiding, $S$ adds to $P_1'$ an arbitrary polynomial $p_1'$ of degree below $m_1$, and leaves $P_1$ alone. From the second round on it is a pad of weight $`\nu\,\mathbf{a}_{2,*}\beta_1`$, which vanishes at the wide points. So in Lemma O we read $(p_1+\nu p_1')(r_1)$ for $p_1(r_1)$, clear $p_1'$ first, and treat $S$ like $A$ in step (iv). The value $y$ follows from $P_1'$, and is uniform if $`\mathbf{a}_1\ne 0`$.

**Fewer groups.** With $`g<128`$ groups, each $A^1_d$ and $S$ takes $\lceil 128/g\rceil$ columns, whose weights together run through $`\epsilon_0,\ldots,\epsilon_{127}`$ once.

**Several or larger evaluations.** A proof may reveal several evaluations, such as one for each child. Each then has its own $S$, its own $P_1'$ and its own independent $\nu$, so that errors in two of them cannot cancel. For $y$ in a larger field $K'$, the column $S$ becomes $\lceil\log_2|K'|/g\rceil$ columns on $g$ groups, whose weights run through a basis of $K'$. We then split $P_1'$ into its coordinates over $K$ and give each its own $\nu$, so that the later rounds stay over $K$, where the pads can hide them.

## 4. Another proof can check the masked verifier

Apart from hashing, every check above is linear except C3, and C3 is one claim about the gates on one vector. Given enough rows, a parent proof can lay out the hashes as calls and hold that vector in a wide row. The masks preserve this, because they add only linear terms to the checks.

We use the terms of [merging and cutting proofs](../recursion/merging-cutting-proofs.md), except that we keep *leaf* for what that page calls a column. A merge proof holds its children in *slots*. A child has a *record* $\mathrm{rec}$, with its digests, its challenges and its *native values*, which the verifier computes outside the circuit. It also has a *body*, with its messages and opened leaves. The test $\mathrm{Check}(\mathrm{rec},\mathrm{body})$ verifies one against the other, and calls no random oracle. A child's *type* fixes its lengths, its slot's layout, $\kappa$ on the rows of calls, and how $\mathrm{rec}$ determines the weights and $\kappa$ on wide rows. All types are padded to the shape of the largest.

Theorems RN and RH-S say that the equations hold. To conclude that the children are valid, we need the equations to say the right thing.

**Assumption EQ.** On bits, the equations of a type hold if and only if $\mathrm{Check}(\mathrm{rec},\mathrm{body})$ does.

We prove this for one class of types and one list of equations. For any other type or list it is a hypothesis.

Let all hashes be sponges over our permutation, started from zero, with digests no longer than the rate. An *affine form* is a $K$-linear combination of bits plus a constant, so every $`\mathbb{F}_2`$-affine map from bit strings to $K$ is one. A type is *gate-affine* if it fixes the length of a body, a list of calls cut into sponges of consecutive calls, and the numbers of vectors and conditions, and if $\mathrm{Check}$ has the following form, with all choices, constants and coefficients computed from $\mathrm{rec}$.

1. Run all calls. Each bit that a call absorbs is a constant, a bit of the body or a bit of an earlier call's output. Every bit of the body is absorbed somewhere.
2. Form vectors $v\in K^{1600}$, whose entries $\ell_I$ are affine forms in the bits of the body and the outputs.
3. Accept if and only if a list of conditions $\ell+\sum_v\langle\alpha_v,\mathrm{Ga}(v;\kappa_v)\rangle=0$ holds, where $\ell$ is such an affine form and $\kappa_v\in K^{14}$.

A test of $\mathrm{rec}$ alone is such a condition, with $\ell$ the constant 0 or 1. The type *fits* if the slot has rows for all the calls and a wide row for each vector, at which $\kappa=\kappa_v$.

On the rate, the block that call $c$ absorbs is $\mathrm{Bl}(c)=\mathrm{In}(c)+\mathrm{Out}(c-1)$, or $\mathrm{In}(c)$ at the start of a sponge. The *home* of a body bit is its first position in a block. Let $`\ell^*`$ be $\ell$ with each body bit read at its home in $\mathrm{Bl}$, and each output bit read in $\mathrm{Out}$. The equations are:

- **Q1 (junctions).** Neighboring rows of each call meet.
- **Q2 (capacity).** The capacity of $\mathrm{In}(c)$ is that of $\mathrm{Out}(c-1)$, or 0 at the start of a sponge.
- **Q3 (constants).** Each constant bit of $\mathrm{Bl}(c)$, such as a tag or padding, has its value.
- **Q4 (links and copies).** Each bit of $\mathrm{Bl}(c)$ that comes from an output equals that bit of $\mathrm{Out}$, and each later position of a body bit equals its home.
- **Q5 (ties).** Entry $I$ of the wide row of $v$, read by $\mathrm{Id}$, equals $`\ell_I^*`$, for all $`I<1600`$.
- **Q6 (conditions).** Each condition holds, with $`\ell^*`$ for $\ell$ and the wide rows for the vectors.

Q1 to Q4 are equations between bits, and up to 128 of them share one equation over $K$, with weights $\epsilon_j$. Rows that the type does not use have weight 0.

**Lemma (slot equations).** (a) Let a gate-affine type fit. Then Q1 to Q6 are equations of the relation, with weights computed outside the circuit. In every solution in bits, the home bits are a function of $\mathrm{rec}$ and the first rows of the calls, and form a body that passes $\mathrm{Check}$. Every body that passes extends to a solution, in one way on the 1,600 state entries of the rows used. So EQ holds for this list.

(b) Compile RN, or RH with the additions of Section 3 over $K$, as in Definition 2 of [merging and cutting proofs](../recursion/merging-cutting-proofs.md), with sponge digests, fixed lengths and one full Merkle path for each opened leaf. Let each hashed string consist of constants, earlier outputs and the bits of its parts (coefficients, entries, ports, roots, salts and nonces). Let $Y$ be an affine form in the bits of the ports, and let the evaluation $y$ and all other clear data lie in $\mathrm{rec}$. Take as native values the coefficients of $Y$, and the values of $\alpha$ and $\kappa$ at the final point. Then the type is gate-affine, with one vector.

*Proof.* (a) A bit of $\mathrm{In}$, $\mathrm{Out}$ or $\mathrm{Bl}$ is a constant plus one or two entries of the gates, so each equation has the required form. On the rows of calls the gates send bits to bits, so a packed equation holds exactly when its members do. Define the body by its home bits. By induction on $c$, Q1 to Q4 hold exactly when the rows are those of step 1 on this body: Q2 fixes the capacity, each bit of $\mathrm{Bl}(c)$ is a home or is fixed by Q3 or Q4, and Q1 fixes the later rows from the first. Then $`\ell^*=\ell`$ for every form. A vector is the wide row of exactly one choice of copy rows, so Q5 is step 2, and Q6 is step 3.

(b) The body consists of ports, roots, messages, hashed nonces, opened leaves with their salts, and siblings. Each is absorbed by the hash of a message, a leaf or a step of a path, where the position in $\mathrm{rec}$ says which half is the sibling. Digests and the ends of paths are affine conditions. An element of $B$ or $K$ in the body is an affine form, and so is its image under any $`\mathbb{F}_2`$-linear map that $\mathrm{rec}$ fixes. Given the challenges, C1 and C2 are affine over $K$, C5 is linear over $B$ and C4 is linear over $`\mathbb{F}_2`$, with or without masks. In C3, the vector is the part of $v$ that $\mathrm{Fw}$, $\mathrm{Bk}$ and $\mathrm{Pr}$ read. The terms in $\mathrm{Id}$, including those on added columns, and the right side are affine forms. Degree bounds and lengths are part of the encoding, and tests of challenges read $\mathrm{rec}$ alone. ∎

Tying further witness columns of a wide row, as in Section 2, adds equations like Q5 and leaves the lemma true. Whether a type fits has to be counted for each parameter set. [Here is one](../../code/zero-knowledge/pad-column-masks/fits.py) in which a masked merge proof has room to check two proofs of its own type, which is that of part (b). Take $l=2$, $\mu=2$ and $T=X^2+X$, a grid of $64\times135$ with three wide points, two evaluations, $k_0=1{,}663$, $R=2$, $r=676$, $`A^*=5{,}354`$ and 32 strata of $2^{11}$ points. With 64-byte digests and salts, we compute a proof of 113 kB whose Check takes 1,029 calls. The grid holds 2,112 calls, or 1,056 for each child, of which we keep 16 free for the application. Every round error is below $2^{-114}$ before grinding. The prover draws 151 kB of true randomness for the masks, and 4.2 MB for the salts.

The challenges are long. The multipliers of step 1, for 280 polynomials $f_i$, $M$ and $M'$, are $2\cdot282\cdot677$ elements of $B$, or 764 kB, and the verifier derives them outside the circuit for every proof, merged or not. At 136 bytes a call that is 5,616 calls, against the 1,029 that a merge takes over, so here merging shortens what the verifier reads but adds to its hashing. [The original](../recursion/merging-cutting-proofs.md) draws its multipliers as products of far fewer challenges.

The native values are long too: $\alpha$ has 5,600 entries on the state, against one field element per slot in the original. There, weights from $\mathrm{rec}$ fall only on whole elements of $B$ and whole packs, a case treated in its Theorem 3 and in Part 2 of [its complete instance](../recursion/merging-cutting-proofs-instance.md).

Finally, RN and RH run one sumcheck for all their slots, where the original runs one for each. So they are not sound slot by slot, and do not meet the original's hypothesis (N). Whoever cuts a slot writes down its native values, so that slot's share of $\alpha$ is free after the last challenge, and one linear equation in it meets C3 for any $P_l$. The verifier must therefore refuse a merge in which some children are cut and others are not.

## Related work

[Ben-Sasson et al.](https://eprint.iacr.org/2016/988) hide a sumcheck by adding a random polynomial, [Chiesa, Forbes and Spooner](https://eprint.iacr.org/2017/305) strengthen the guarantee, and [Xie et al.](https://eprint.iacr.org/2019/317) show in Libra that one small polynomial for each round is enough. The pads build such masks out of bits. [Frigo and shelat](https://eprint.iacr.org/2024/2010) also commit to the randomness beside the witness, as one-time pads on the messages, and finish the verifier's checks in a second proof. [Feneuil and Rivain](https://eprint.iacr.org/2025/1085), in SmallWood, split a long polynomial into pieces and randomize their overlaps, as the pads $C$ do.

Random coefficients that hide the opened leaves, and random rows that hide a combination, are used in Ligero by [Ames, Hazay, Ishai and Venkitasubramaniam](https://eprint.iacr.org/2022/1608) and in Aurora by [Ben-Sasson et al.](https://eprint.iacr.org/2018/828), and [Diamond](https://eprint.iacr.org/2025/1015) carries them to a commitment over binary fields. In HyperNova, [Kothapalli and Setty](https://eprint.iacr.org/2023/573) hide a witness by folding it with a random one, much as $N$ hides $v$.
