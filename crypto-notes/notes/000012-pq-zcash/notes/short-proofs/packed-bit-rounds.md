# Skew rounds: from bits to packed words in six field elements

A proof about a hash function has constraints on single bits, but it is far cheaper to commit to those bits packed 64 to a word. Each word is a field element, and the commitment can prove weighted sums of these elements. A weighted sum of their *bits* is not of that form, so something has to bridge the gap. How short can the bridge be?

In [our BLAKE3 wallet proof](blake3-leaf-proof.md), which we call the *base system*, the prover sends 92 field elements to cross it. Here we cross it in six *skew rounds* of one element each. That takes 2 kB off a proof of nearly 90 kB, and saves 40% of the arithmetic gates in the circuit that verifies it. It saves only 2% of that circuit's hashing, which is the main cost, so much of the interest lies in the algebra.

## The idea

Start with words of two bits. A word is an element $w=b_0+b_1X$ of the field with four elements, in which $X^2=X+1$. Its square is $w^2=b_0+b_1+b_1X$, and so

```math
b_1=w+w^2,\qquad b_0=(1+X)\,w+X\,w^2.
```

Each bit is a combination of the word and its square. Now take a weighted sum of the bits of many words, with weights in a large field that contains the small one. It becomes a weighted sum of words plus a weighted sum of their squares. In these fields every weight has a square root, and a sum of squares is the square of the sum. So the whole is $U_0+U_1^2$, where $U_0$ and $U_1$ are both weighted sums of words.

Suppose that the prover claims $U_0+U_1^2=c$. It sends one element $Y$, which should be $U_1$, and so it has also claimed that $U_0=c+Y^2$. The verifier picks a random $\lambda$ and asks for a proof that

```math
U_0+\lambda U_1=c+Y^2+\lambda Y.
```

The left side is linear in the words, so the commitment can prove this. If $c$ was wrong, then so is one of the two claimed values, and at most one $\lambda$ hides the error.

For 64-bit words, write $\sigma(x)=x^2$, and $\sigma^j$ for squaring $j$ times. Each bit is a combination of the word's 64 *conjugates* $w,\sigma(w),\ldots,\sigma^{63}(w)$, so a weighted sum of bits becomes

```math
T=\sum_{j<64}\sigma^j(U_j),
```

with each $U_j$ linear in the words. Passing through the conjugates is the idea of Soukhanov's [Hashcaster](https://github.com/morgana-proofs/hashcaster), which [Diamond and Posen](https://eprint.iacr.org/2024/504) describe.

The prover could now send all 64 values $U_j$. Instead we halve the sum. Collect the even terms into $T^0$ and the odd terms into $\sigma(T^1)$, so that $T=T^0+\sigma(T^1)$, just as with two bits. The prover sends $T^1$, and we continue with $T^0+\lambda T^1$. The factor $\lambda$ can be moved inside each term, because $`\lambda\,\sigma^j(x)=\sigma^j(\sigma^{-j}(\lambda)\,x)`$. So the new claim is a sum of the same kind, with 32 terms and with $\sigma^2$ in place of $\sigma$. After six rounds one term is left, and it is linear in the words.

[Li et al.](https://eprint.iacr.org/2026/2081) use this halving step to evaluate a committed linearized polynomial at a point. We call the rounds *skew* because, as in a skew polynomial, $\sigma$ does not commute with its coefficients.

### Two steps become one

Nothing above asked where the weights on the bits came from, and that saves a step. The base system first runs a *zerocheck*, a sumcheck that reduces all its bit constraints to a few weighted sums of bits. It passes from bits to words by a form of Diamond and Posen's *ring switch*, which needs the weights to be those of a multilinear evaluation. So in between it runs another sumcheck, the *lincheck*, to bring them to that form. The lincheck sends 28 elements and the ring switch 64. Skew rounds take the zerocheck's output as it is, and replace both.

The price is that the weights of the final linear claim contain the constraint matrices, so evaluating them takes a pass over the matrices. The base system makes such a pass too, at the end of its lincheck, but ours is mixed with conjugates and with the six challenges.

### Running the rounds backwards

An ordinary verifier can afford that pass, but ours must also run inside other proofs. In [Tachyon](../../01-tachyon.md), the proposed next protocol for Zcash, proofs are merged on their way into a block. A *wallet proof* covers one payment. A *merge proof* runs the verifiers of other proofs in its circuit, and the last proof, which goes on chain, is the *block proof*. To stay small, a merge circuit *accumulates* expensive evaluations, as [Bowe, Grigg and Hopwood](https://eprint.iacr.org/2019/1021) do in Halo. It accepts a claimed value for each, and reduces all these claims to one, which is checked once at the end.

The base system merges claims about a matrix by a sumcheck over its rows and columns, which needs each claim to be linear in its weights on the rows. Ours are not. Their row weights sit inside powers of $\sigma$, under six challenges that differ from proof to proof.

Fortunately this mixture has a familiar form. The sum that we started from applies the terms of the first operator below, and the final weights apply those of the second:

```math
(1+\sigma)(1+\sigma^2)\cdots(1+\sigma^{32}),\qquad(1+\lambda_5\sigma^{-32})\cdots(1+\lambda_1\sigma^{-2})(1+\lambda_0\sigma^{-1}).
```

Each round strips the leftmost factor from such a product. So the same rounds, run in the opposite order, strip the second operator as they did the first. The claims become linear in their row weights again, under one set of challenges for all, and the sumcheck can go ahead.

## What we prove

Challenges come from a field of $q=2^{192}$ elements. A skew round turns a false claim into a true one with probability at most $1/q$. A batched round, which treats many sums at once and sends two elements, does so with probability at most $2/q$ (Theorem 1). Lean proves both bounds, and Theorems 2 to 4 are argued on paper (Section H).

The proof system stays sound with skew rounds in it (Theorem 2). For every parameter set tabulated in Section G, the rounds that we change have knowledge error below $2^{-157}$. No round has error above $2^{-128}$, the target that we call [profile P1](../../conventions.md#security-bounds). With the proof system's own BLAKE3 compressions modeled as a random oracle, this gives extraction from a wallet proof, against both classical and quantum attackers. There is no trusted setup.

Wallet proofs also stay witness indistinguishable (Theorem 3). At our parameters, an unbounded adversary who sees $N$ attempts at a proof has advantage at most $2^{-118.7}\sqrt{N}$. That needs *true randomness*, drawn uniformly. With *seeded randomness*, expanded from a short secret, privacy is computational.

Accumulating $N_c$ claims about final weights has error at most $\max(N_c-1,2)/q$ per round (Theorem 4). As in the base system, [extraction through recursion is assumed](../../07-recursion.md), because a circuit that computes its own challenge hash leaves the random-oracle model.

## What it saves

Along with the skew rounds we give the base system a faster zerocheck, which does not depend on them (Section C). To tell the two changes apart we compare three systems: the base system, a *control* that has only the new zerocheck, and the *skew system*, which has both.

The wallet proof in the table proves 1,983 *hash calls*, each of them one BLAKE3 compression. A *gate* is one field product, or one dot product of up to eight terms. The figures come from [our implementation](../../code/short-proofs/packed-bit-rounds) of the three systems.

| | Base | Control | Skew |
| --- | ---: | ---: | ---: |
| Wallet proof, mean bytes | 88,944 | 87,720 | 85,656 |
| Hash calls to verify it in a circuit | 1,466 | 1,448 | 1,414 |
| Gates to verify it in a circuit | 7,305 | 7,135 | 4,253 |
| Products in those gates | 11,316 | 11,161 | 8,144 |
| Block proof, bytes | 51,328 | 50,008 | 48,280 |

The verifier's counts leave out accumulation. With it included, a merge circuit has 21 to 38% fewer gates than in the control.

The skew rounds leave proving time about where it is. The new zerocheck takes a wide tree of merges from 70 ms per wallet proof to 63 ms on one core, and with the skew rounds it also takes 63 ms. We compute these figures from the times of single merges, without proofs of work, the wraps or the checks on incoming proofs (Section G).

## A. Twisted sums and skew rounds

Nothing in the halving step is special to squaring. It works for any list of field automorphisms, with any coefficients in front of them, and we need that freedom to run the rounds backwards.

Throughout, $F$ is a finite field of characteristic 2 with $q$ elements, so we drop signs. Put $\mathrm{eq}(r,z)=\prod_b(1+r_b+z_b)$, where an integer argument stands for its binary digits, lowest first, and let $\mathrm{eq}(r)$ be the table $z\mapsto\mathrm{eq}(r,z)$. A tilde marks a multilinear extension, $\tilde{f}(r)=\langle f,\mathrm{eq}(r)\rangle$. Challenges are uniform in $F$, and $\to\lambda$ is short for "the verifier sends the challenge $\lambda$".

### Twisted sums

Let $`s=(s_0,\ldots,s_{k-1})`$ be a list of automorphisms of $F$, and let $\tau\in F^k$ be a list of coefficients, which we call *twists*. Multiply out the operator $`(1+\tau_0s_0)\cdots(1+\tau_{k-1}s_{k-1})`$, and apply each of its $2^k$ terms to its own entry of a table $U\in F^{2^k}$. The result is a *twisted sum*. For $k=2$ it is

```math
U_0+\tau_0\,s_0(U_1)+\tau_1\,s_1(U_2)+\tau_0\,s_0(\tau_1)\,s_0(s_1(U_3)).
```

In the last term, $s_0$ has acted on the twist to its right. To write this in general, put $`s^j=s_0^{j_0}\circ\cdots\circ s_{k-1}^{j_{k-1}}`$ for $`j<2^k`$. Write $`j_{<b}`$ and $`j_{>b}`$ for $j$ with all digits cleared except those below, or above, position $b$. Then the twisted sum is

```math
T(s,\tau;U)=\sum_j\psi_j\,s^j(U_j),\qquad\psi_j=\prod_{b:\,j_b=1}s^{j_{<b}}(\tau_b).
```

A round removes the first factor. Let $s'$ and $\tau'$ be the lists without their first entries. Split the table into its even and odd halves, $`U_j^e=U_{2j+e}`$ for $e=0,1$, and put $T^e=T(s',\tau';U^e)$. The *fold* of $U$ at $\lambda\in F$ is the table of half the length

```math
j\mapsto U_j^0+((s')^j)^{-1}(\lambda)\,U_j^1.
```

This is the familiar fold $U^0+\lambda U^1$, except that each entry takes the conjugate of $\lambda$ that its automorphism will turn back into $\lambda$.

What remains after all $k$ folds is described by the *dual* list $`s^{*}=(s_{k-1}^{-1},\ldots,s_0^{-1})`$. A star on a vector reverses its entries, and a star on an index reverses its digits. The dual table is $`U_{j^{*}}^{*}=s^j(U_j)`$.

**Lemma 1 (splitting, folding and duality).**

(a) $T(s,\tau;U)=T^0+\tau_0s_0(T^1)$.

(b) $T(s',\tau';\text{fold at }\lambda)=T^0+\lambda T^1$.

(c) Folding $k$ times, at $`\lambda_0,\ldots,\lambda_{k-1}`$, leaves the single entry

```math
\sum_j\phi_jU_j=T(s^{*},\lambda^{*};U^{*}),\qquad\phi_j=\prod_{b:\,j_b=1}(s^{j_{>b}})^{-1}(\lambda_b).
```

(d) $`s^{**}=s`$ and $`U^{**}=U`$.

*Proof.* (a) Let $\psi'$ be the coefficients of $(s',\tau')$. The even terms have $s^{2j}=(s')^j$ and $`\psi_{2j}=\psi'_j`$. The odd terms have $s^{2j+1}=s_0(s')^j$ and $`\psi_{2j+1}=\tau_0s_0(\psi'_j)`$.

(b) Applying $(s')^j$ to entry $j$ of the fold gives $(s')^j(U_j^0)+\lambda(s')^j(U_j^1)$.

(c) Let $\phi'$ be the coefficients of the shorter lists. By induction on $k$, the entry left is $`\sum_j\phi'_j(U_j^0+((s')^j)^{-1}(\lambda_0)U_j^1)`$, in which $U_j^0$ and $U_j^1$ have the coefficients $`\phi_{2j}`$ and $`\phi_{2j+1}`$. To see that this is a twisted sum, recall that the inverse of a composition is the reversed composition of the inverses. So $`(s^{*})^{j^{*}}=(s^j)^{-1}`$ for every $j$, and term $`j^{*}`$ of $`T(s^{*},\lambda^{*};U^{*})`$ is a coefficient times $U_j$. In the reversed order, the digits that precede digit $b$ are those of $`j_{>b}`$, so that coefficient is $\phi_j$.

(d) The first equation is immediate, and $`U_j^{**}=(s^{*})^{j^{*}}(U_{j^{*}}^{*})=U_j`$. $\square$

Part (c) gives two readings of one value. It is linear in $U$, which is what the commitment needs. It is also a twisted sum, with the challenges as its twists, which is what accumulation needs.

### Skew rounds

A *claim* is an equation

```math
c=R+\sum_og_o\,T(s,\tau_o;U_o).
```

The sum runs over finitely many *objects* $o$, which share the list $s$ but have their own twists and tables. The *bystander* $R\in F$ stands for any other terms, which pass through the rounds untouched. The verifier knows $c$, $s$, the coefficients $g_o$ and the twists $\tau_o$. The tables $U_o$ and $R$ are fixed, and the verifier need not know them.

A *single round* applies when there is one object and $g=1$. The prover sends $Y=T^1$ and receives $\lambda$. The verifier takes the term $\tau_0s_0(T^1)$ out of the claim and puts $\lambda T^1$ in:

```math
c:=c+\tau_0s_0(Y)+\lambda Y.
```

A *batched round* applies to any claim. We first move each coefficient of an odd half inside $s_0$, where it becomes $`\bar{g}_o=s_0^{-1}(g_o\tau_{o,0})`$. Now the even halves carry the coefficients $g_o$ and the odd halves carry $`\bar{g}_o`$, so we fold the coefficients along with the tables. That makes the new claim quadratic in $\lambda$, and costs a second element for the cross terms. The prover sends

```math
Y=\sum_o\bar{g}_oT_o^1,\qquad Z=\sum_o(g_oT_o^1+\bar{g}_oT_o^0),
```

and receives $\lambda$. The verifier sets

```math
c:=c+s_0(Y)+\lambda Z+\lambda^2Y,\qquad g_o:=g_o+\lambda\bar{g}_o.
```

After either round, the new claim has the lists $s'$ and $`\tau'_o`$, the tables folded at $\lambda$, and the same $R$.

**Theorem 1 (skew rounds).** If the claim is true and the message is honest, the new claim is true for every $\lambda$. If the claim is false, then whatever the message, the new claim is true for at most one $\lambda$ in a single round, and for at most two in a batched round. After $k$ rounds the claim is $`c=R+\sum_og_oT(s^{*},\lambda^{*};U_o^{*})`$, with one twist vector for all objects. Another $k$ rounds, on the dual list, return a claim on $s$ and the tables $U_o$.

*Proof.* Let $c^{\circ},Y^{\circ},Z^{\circ}$ be the true values, and let $\delta_c,\delta_Y,\delta_Z$ be the errors in the claimed ones.

In a single round, by Lemma 1(a) and (b), the new right side is $R+T^0+\lambda T^1=c^{\circ}+\tau_0s_0(Y^{\circ})+\lambda Y^{\circ}$. So the new error is

```math
\delta_c+\tau_0s_0(\delta_Y)+\lambda\delta_Y.
```

In a batched round, let $Y_0=\sum_og_oT_o^0$. Since $`g_o\tau_{o,0}s_0(T_o^1)=s_0(\bar{g}_oT_o^1)`$, Lemma 1(a) gives $c^{\circ}=R+Y_0+s_0(Y^{\circ})$. By Lemma 1(b) the new right side is $`R+\sum_o(g_o+\lambda\bar{g}_o)(T_o^0+\lambda T_o^1)=R+Y_0+\lambda Z^{\circ}+\lambda^2Y^{\circ}`$. So the new error is

```math
\delta_c+s_0(\delta_Y)+\lambda\delta_Z+\lambda^2\delta_Y.
```

In both cases the new error is a polynomial in $\lambda$, which is zero when all the old errors are. If $\delta_c\ne 0$, then either its top coefficient $\delta_Y$ is nonzero or its constant term is $\delta_c$. So the polynomial is nonzero, and has no more roots than its degree. The statements about $k$ rounds are Lemma 1(c) and (d). $\square$

### Sumcheck rounds

We also use two forms of the ordinary sumcheck round, for a quadratic $g=g_0+g_1Y+g_2Y^2$. In each, the prover sends two coefficients and the claim determines the third.

- A *plain round* has the claim $\Gamma=g(0)+g(1)$. The prover sends $(g_0,g_2)$ and receives $r$. The verifier sets $\Gamma:=g_0+r(\Gamma+g_2)+r^2g_2$.
- A *weighted round* has the claim $\Gamma=(1+a)g(0)+ag(1)$, for a public $a$. The prover sends $(g_1,g_2)$ and receives $r$. The verifier adds $(a+r)g_1+(a+r^2)g_2$ to $\Gamma$.

After either, the new claim is $\Gamma=g(r)$. The weighted round is that of [Gruen](https://eprint.iacr.org/2024/108), Section 3.2, which keeps a zerocheck's factor of $\mathrm{eq}$ out of the round's polynomial.

**Lemma 2 (sumcheck rounds).** Both rounds are complete, and a false claim becomes true for at most two challenges.

*Proof.* For a quadratic $c_0+c_1Y+c_2Y^2$, the right sides of the two claims are $c_1+c_2$ and $c_0+a(c_1+c_2)$. The verifier's new value is $\bar{g}(r)$, where $\bar{g}$ is formed from the sent values and has the coefficients $(g_0,\Gamma+g_2,g_2)$ or $(\Gamma+a(g_1+g_2),g_1,g_2)$. So $\bar{g}$ always satisfies the claim. It equals $g$ if the claim and the message are true. It differs from $g$ if the claim is false, and then the two agree at no more than two points. $\square$

## B. Skew matrices

A matrix that acts on the bits of words can be written as a matrix that acts on the words themselves, if its entries may be polynomials in $\sigma$. This lets us treat a whole constraint system as one twisted sum.

Let $\sigma(x)=x^2$ on $F$. Words lie in a subfield $K\subseteq F$ with $2^{\kappa}$ elements, where $\kappa=2^k$. Let $\mathsf{d}=(\sigma,\sigma^2,\sigma^4,\ldots,\sigma^{\kappa/2})$, so that $\mathsf{d}^j=\sigma^j$. Rounds on $\mathsf{d}$ are *down* rounds, and rounds on the dual list $`\mathsf{d}^{*}=(\sigma^{-\kappa/2},\ldots,\sigma^{-1})`$ are *up* rounds.

A *skew matrix* is a table $`m_{\xi,c,j}\in F`$, indexed by a row $\xi$, a column $c$ and a power $`j<\kappa`$. It maps a vector $v$ to

```math
M(v)_{\xi}=\sum_{c,j}m_{\xi,c,j}\,\sigma^j(v_c).
```

A column is *plain* if its entries with $j>0$ vanish, so that it is a column of an ordinary matrix.

Take a row vector $u$ and a column vector $v$ over $F$. To write $\langle u,M(v)\rangle$ as a twisted sum, we gather the terms with the same $j$ and move their weights inside $\sigma^j$. This gives the table

```math
B_j(u,v)=\sum_{\xi,c}\sigma^{-j}(u_{\xi}m_{\xi,c,j})\,v_c.
```

We name its twisted sum, and the value that is left once it has been folded $k$ times:

```math
\mathcal{Q}[u;\tau;v]=T(\mathsf{d},\tau;B)=\sum_j\psi_j\sigma^j(B_j),\qquad\mathcal{P}[u;\lambda;v]=T(\mathsf{d}^{*},\lambda^{*};B^{*})=\sum_j\phi_jB_j.
```

For an ordinary matrix, $\langle u,M(v)\rangle$ is linear in both vectors. A skew matrix offers one side at a time: $\mathcal{Q}$ is linear in $u$, and $\mathcal{P}$ is linear in $v$. A sumcheck can work on whichever side is linear, and skew rounds pass from one to the other.

**Lemma 3 (the two forms).**

(a) $\mathcal{Q}[u;1;v]=\langle u,M(v)\rangle$, where 1 is the twist with every entry 1.

(b) $`\mathcal{Q}[u;\tau;v]=\langle u,\mathcal{D}_{\tau,v}\rangle`$ and $`\mathcal{P}[u;\lambda;v]=\langle\mathcal{A}_{u,\lambda},v\rangle`$, with

```math
\mathcal{D}_{\tau,v}[\xi]=\sum_{c,j}\psi_j\,m_{\xi,c,j}\,\sigma^j(v_c),\qquad\mathcal{A}_{u,\lambda}[c]=\sum_{\xi,j}\phi_j\,\sigma^{-j}(u_{\xi}m_{\xi,c,j}).
```

(c) If $v$ vanishes outside plain columns, then $\mathcal{P}$ and $\mathcal{Q}$ both equal $\langle u,M(v)\rangle$, for all twists.

(d) Down rounds turn $\sum_og_o\mathcal{Q}[u_o;\tau_o;v_o]$ into $`\sum_og'_o\mathcal{P}[u_o;\lambda;v_o]`$. Up rounds turn $\sum_og_o\mathcal{P}[u_o;\lambda_o;v_o]$ into $`\sum_og'_o\mathcal{Q}[u_o;\tau;v_o]`$, where $\tau_b$ is the challenge of the round on $\sigma^{-2^b}$.

(e) Let $(e_i)$ be a basis of $K$ over $`\mathbb{F}_2`$, let $(d_i)$ be its dual for the trace form, and let $`\omega_{(i)}`$ be coordinate $i$ of $\omega\in K$. Then $`\omega_{(i)}=\sum_{j<\kappa}\sigma^j(d_i)\sigma^j(\omega)`$. So every $F$-weighted sum of bits of $w\in K^n$ has the form $\mathcal{Q}[u;1;w]$.

*Proof.* We have $`\sigma^j(B_j)=\sum_{\xi,c}u_{\xi}m_{\xi,c,j}\sigma^j(v_c)`$, which with the definitions gives (a) and (b). In (c), $B_j=0$ for $j>0$, and $\psi_0=\phi_0=1$. Part (d) is Theorem 1. For (e), the trace form of $K$ is nondegenerate, so the dual basis exists, and $`\omega_{(i)}=\mathrm{Tr}(d_i\omega)=\sum_{j<\kappa}\sigma^j(d_i\omega)`$. $\square$

So for $\kappa=64$, six single down rounds turn any claim $\langle u,M(w)\rangle=c$ into the $F$-linear claim $`\langle\mathcal{A}_{u,\lambda},w\rangle=c'`$. The weights $u^{\top}M$ need no tensor structure, which is why the lincheck disappears. The credit for that belongs to the conjugates, in parts (a) and (e): sending all $\kappa$ values $B_j$ and batching them would remove the lincheck too. What the rounds add is to cut those $\kappa$ elements to $k$.

At the end of the proof the verifier needs the extension of the new weight at one point, $`\tilde{\mathcal{A}}_{u,\lambda}(x')=\mathcal{P}[u;\lambda;\mathrm{eq}(x')]`$. Outside a circuit it computes this with a pass over the matrix. A circuit accumulates it (Section E).

In Section C we build the table $B$ from families of $\kappa$ sums, of $\kappa$ terms each, that differ only in which conjugate of the coefficients they take. Computed directly, a family costs $\kappa^2$ products. In the right basis it takes only the butterflies of an FFT. [Li et al.](https://eprint.iacr.org/2026/2081) give a fast transform of the same kind.

**Lemma 4 (conjugate transform).** There is an $`\mathbb{F}_2`$-basis $`(\epsilon_p)_{p<\kappa}`$ of $K$ such that, given $a_p\in F$, computing all $\kappa$ sums $\sum_p\sigma^{-j}(\epsilon_p)a_p$ takes $(\kappa/2)\log_2\kappa$ products of an element of $K$ by one of $F$.

*Proof.* Let $K_b$ be the subfield with $2^{2^b}$ elements. The trace $x+\sigma^{2^b}(x)$ from $`K_{b+1}`$ to $K_b$ is onto, so some $`c_b\in K_{b+1}`$ has $\sigma^{2^b}(c_b)=c_b+1$. This $c_b$ is not in $K_b$, so the products $\epsilon_p=\prod_bc_b^{p_b}$ form a basis.

Since $\sigma^{2^{b+1}}$ fixes $c_b$, we have $\sigma^{-j}(c_b)=t+j_b$ with $`t=\sigma^{-j_{<b}}(c_b)`$. For $b=0,1,\ldots$ in turn, sum out the digit $p_b$ and replace it by $j_b$. A pair $(a,a')$ of entries that differ in digit $b$ becomes $(a+ta',a+ta'+a')$, at the cost of one product. The factor $t$ reads only digits that have already been replaced. $\square$

## C. The proof system with a skew front end

The proof system is an interactive oracle proof (IOP) in two halves. The *front end*, steps 0 to 4 below, commits to the witness and reduces all the constraints to one linear claim about it. The *back end*, steps 5 to 7, proves that claim from the commitment.

The back end works by shrinking the witness. It combines the rows of the committed table into one, cuts that row into a smaller table, and sends its encoding as a new oracle. This is a *code switch*. It repeats until a row is short enough to send, and each table is a *level* of the commitment. Each new oracle is evaluated at a random *out-of-domain point*, and a *query round* then opens the level before it at a few positions.

Only the front end is new. In the numbering of [the base system](blake3-leaf-proof.md), we change the weights of step 0, and replace the zerocheck (steps 1 and 2), the batching of its results (step 4), the lincheck (step 5) and the ring switch (steps 6 and 7). The commitment, code switching, Merkle trees and transcript are unchanged. From here on, step numbers are our own.

### The relation

Words lie in $`K=\mathbb{F}_2[X]/(X^{64}+X^4+X^3+X+1)`$, and their bits are their coordinates in the basis $e_i=X^i$. Challenges lie in $F=K[y]/(y^3+y+1)$, which has $q=2^{192}$ elements.

The witness has $2^{\nu}$ *blocks* of 256 words. Every block obeys the same bit constraints, which in our circuits describe one hash call and a few small operations. For the commitment, the same words are laid out as a table $W[\eta,p]$ with $2^{k_0}$ rows. Word $w$ of block $\beta$ goes in the row $\eta$ named by the top $k_0$ bits of $w$, at the position $p=2^{8-k_0}\beta+(\text{low bits of }w)$. Only the first $n_r$ rows and the first $N_0$ positions are used, and the other entries are zero.

A *shape* is a choice of these sizes, with $\nu\ge 6$, $3\le k_0\le 6$, $n_r\le 2^{k_0}$ and $N_0\le 2^{m_0}$, where $m_0=\nu+8-k_0$. It also fixes the levels $l=0,\ldots,J$ of the commitment, and says whether the proof is *hiding* or *plain*. A hiding shape gives up the positions $`p<256`$, which are the first $2^{k_0}$ blocks, to hold random masks. We call them the *zone*. In a plain shape the zone is empty.

Let $`z_{\beta}\in\mathbb{F}_2^{2^{14}}`$ be the bits of block $\beta$, indexed by a bit $`i<64`$ and a word $`w<256`$, and set to zero for blocks in the zone. Beside its bit constraints, a circuit has $n_a$ *lanes*, which are tables of arithmetic gates over $F$, and $n_b$ tables of linear constraints. Put $r_b^{\circ}=X^{2^b}/(1+X^{2^b})$ for $`b<6`$. The witness $W$ is *valid* for the statement $`\mathsf{x}=(\mathsf{x}_0=1,\mathsf{x}_1,\ldots,\mathsf{x}_7)\in K^8`$ if four conditions hold, in which $\circ$ is the entrywise product.

- (bits) $`\mathsf{A}z_{\beta}\circ\mathsf{B}z_{\beta}=\mathsf{C}z_{\beta}`$ for all $\beta$. Here $\mathsf{A},\mathsf{B},\mathsf{C}$ are fixed square matrices over $`\mathbb{F}_2`$ whose rows $(i,w)$ with $w\ge 192$ are zero. The constraints of our BLAKE3 block all have $`w<187`$.
- (lanes) $`\mathrm{err}_l=0`$ in $F^{2^{\nu+2}}$ for $l=1,\ldots,n_a$. In a *plain lane*, $`\mathrm{err}_l=a_l\circ b_l+c_l`$. In a *dot lane*, each gate sums eight products, and $`\mathrm{err}_l(\xi')=\sum_{i<8}\mathrm{eq}(r_{3..5}^{\circ},i)(a_lb_l+c_l)(i,\xi')`$.
- (linear) $`\mathsf{L}_j=0`$ in $F^{2^{\nu+2}}$ for $j=1,\ldots,n_b$.
- (public) Eight fixed words $W_j^{\mathrm{pub}}$ off the zone equal $`\mathsf{x}_j`$.

Each of the tables $`a_l,b_l,c_l,\mathsf{L}_j`$, or each slice $i$ of it in a dot lane, is linear in the witness. We number them by a *slot* $`h<32`$ and write them as $`\mathsf{N}_hW`$. The matrix $`\mathsf{N}_h`$ is over $F$, is fixed by the circuit, and reads only words off the zone.

The three bit matrices, on all blocks together, make one skew matrix $M$, the *block matrix*. Its rows are $(\beta,\varsigma,i,w)$, where the selector $`\varsigma<4`$ picks one of $`(\mathsf{M}_0,\ldots,\mathsf{M}_3)=(\mathsf{A},\mathsf{B},\mathsf{C},0)`$. Its columns are the words $(\beta',w')$. The entry at $j$ is $`\sum_{i'}\mathsf{M}_{\varsigma}[(i,w),(i',w')]\,\sigma^j(d_{i'})`$ if $\beta=\beta'$, and zero otherwise. By Lemma 3(e), $`M(W)_{(\beta,\varsigma,i,w)}=(\mathsf{M}_{\varsigma}z_{\beta})_{(i,w)}`$ off the zone.

### Masks

A hiding proof covers its messages with one-time pads, and commits to the pads along with the witness. They lie in an extra random row $G\in F^{2^{m_0}}$, which vanishes at $p\ge N_0$. A *pad* is an entry $G[p]$ with $p\in I_p=[97,256)$, used once. A *padded* value is sent as value plus pad.

The verifier treats the sent value plus the pad as the message, although it does not know the pad. It can do so as long as it uses the message linearly. Its running claim is then a formal expression in which pads and words of $W$ appear with known coefficients, and the back end proves that expression.

Two uses are not linear. One is the product at the end of the zerocheck, which steps 2 and 3 mask as the base system does. The other is the skew round, in which the verifier applies $\sigma^{2^t}$ to message $t$. A pad $\pi_t$ would leave $\sigma^{2^t}(\pi_t)$ in the claim.

But that is just the kind of term that skew rounds remove. So we make the pads part of the twisted sum, by adding $\pi_t$ to entry $2^t$ of its table. Each pad then masks the message of its own round, and comes out linear at the end. This changes the sum by $\sum_t\sigma^{2^t}(\pi_t)$, which the prover declares beforehand inside one masked value $`m^{*}`$.

The same value gives a weight to one random word $`W[\eta^{*},p^{*}]`$. Once step 5 has combined the rows, that brings the word's whole column into the claim, and the column hides the messages of step 6. Here $`p^{*}=96`$, and $`\eta^{*}<n_r`$ is a fixed row. These stars, like the one on the pad $`\pi^{*}`$ below, are only labels.

Hiding shapes need $\nu>k_0$, $N_0\ge 256$, $n_r\ge 16$, at most 64 opened positions at level 0, and room for the pads: $2(\nu+14)+(4+2n_a)+7+2k_0\le 159$. At $\nu=11$, $k_0=6$ and $n_a=2$ we use 77 pads, where the base system uses 150.

### The protocol

Items marked (Z) serve only to hide. In plain shapes they are absent, as are $G$ and the pads, and all of these and $\lambda'$ are read as zero. The encoding $\mathrm{Enc}(f)[x]=\sum_pf[p]\chi_p(\omega_x)$ is a Reed–Solomon code on distinct points $\omega_x\in K$, in a basis where $`\chi_p\in\mathbb{F}_2[Y]`$ has degree $p$.

**Step 0 (commit).** (Z) The prover draws $G$, and the zone of $W$ in the rows below $n_r$, uniformly. In every shape it then sends the oracle

```math
u_0[x]=\big((\mathrm{Enc}(W[\eta,\cdot])[x])_{\eta<n_r},\ \mathrm{Enc}(G)[x]\big)\in K^{n_r+3}
```

and receives $\varrho$, which fixes the zerocheck's point $r$. The variables of the zerocheck are $\nu$ for $\beta$, six for $i$ and eight for $w$, in this order. Eight coordinates of $r$ are constants:

```math
r_{\nu+b}=r_b^{\circ}\ \ (b<6),\qquad r_{\nu+12}=\frac{y}{1+y},\qquad r_{\nu+13}=\frac{y^2}{1+y^2}.
```

They weight each group of 192 bit constraints by a basis of $F$ over $`\mathbb{F}_2`$, so that errors within a group cannot cancel. This is constraint packing, as in [Dao and Thaler](https://eprint.iacr.org/2024/1038). The other $\nu+6$ coordinates are *free*, and take the values $\varrho^{2^0},\ldots,\varrho^{2^{\nu+5}}$ in order. Set $\mu=\varrho^{2^{\nu+6}}$ and $\Gamma=0$.

**Step 1 (zerocheck).** One sumcheck covers the bits and the lanes. Let $a_0,b_0,c_0$ be the tables of $\mathsf{A}z,\mathsf{B}z,\mathsf{C}z$, and put

```math
\Psi=\sum_{l=0}^{n_a}\mu^l(\tilde{a}_l\tilde{b}_l+\tilde{c}_l).
```

The lanes have fewer variables than the bits. The index $\xi'$ of a lane reads variables $\nu+6,\nu+7$ and $0,\ldots,\nu-1$, and the index $i$ of a dot lane reads $\nu+3,\nu+4,\nu+5$. For $b=0,\ldots,\nu+13$, run a padded weighted round with $a=r_b$ on $`g(Y)=\sum_{\xi''}\mathrm{eq}(r_{>b},\xi'')\Psi(\xi_{<b},Y,\xi'')`$, and call its challenge $\xi_b$. From here on, $a_l,b_l,c_l$ are the values of the extensions at $\xi$, and $\xi^g$ is the part of $\xi$ that $\xi'$ reads.

**Step 2 (mask the products).** (Z) The values $a_l$ and $b_l$ will be masked by pads $`\dot{a}_l`$ and $`\dot{b}_l`$, which add cross terms to their products. The prover sends these first, as the padded values $`\varphi_1=\sum_l\mu^l(a_l\dot{b}_l+b_l\dot{a}_l)`$ and $`\varphi_2=\sum_l\mu^l\dot{a}_l\dot{b}_l`$, and receives $\lambda'$.

**Step 3 (combine the claims).** The prover sends $`a_l^{+}=a_l+\lambda'\dot{a}_l`$ and $`b_l^{+}=b_l+\lambda'\dot{b}_l`$ for $l=0,\ldots,n_a$. (Z) With pads $`\pi^{*},\pi_0,\ldots,\pi_5`$, it also sends

```math
m^{*}=\pi^{*}+W[\eta^{*},p^{*}]+\sum_{t<6}\sigma^{2^t}(\pi_t).
```

It receives $\alpha$. Let $\alpha_0=\alpha$ in hiding shapes and $\alpha_0=1$ in plain ones. The verifier adds up the following equations, with the coefficients $\alpha_0,\alpha_0\alpha,\ldots,\alpha_0\alpha^{2n_a+n_b+3}$:

- first, $\Gamma+\sum_l\mu^lc_l+\lambda'\varphi_1+(\lambda')^2\varphi_2=\sum_l\mu^la_l^{+}b_l^{+}$;
- then the definitions of $a_0^{+}$ and $b_0^{+}$;
- then, in a fixed order, the definitions of the other $a_l^{+}$ and $b_l^{+}$, the equations $`\tilde{\mathsf{L}}_j(\xi^g)=0`$, and $`\sum_j\mathrm{eq}(\xi_{<3},j)(W_j^{\mathrm{pub}}+\mathsf{x}_j)=0`$.

(Z) It also adds the definition of $`m^{*}`$, with coefficient 1.

Bits enter this sum only through $a_0$, $b_0$ and $c_0$, whose combination is $\langle u,M(W)\rangle$. The row vector is $`u(\beta,\varsigma,i,w)=\mathrm{eq}(\xi,(\beta,i,w))\,\mathrm{sel}_{\varsigma}`$ off the zone and 0 on it, with $\mathrm{sel}=\alpha_0(\alpha,\alpha^2,1,0)$. Let $U_j=B_j(u,W)+\pi_t$ if $j=2^t$, and $U_j=B_j(u,W)$ otherwise. By Lemma 3(a), the sum reads

```math
\theta=\langle W,\Omega_0\rangle+\langle G,\Xi\rangle+T(\mathsf{d},1;U).
```

The verifier knows $\theta\in F$. The vector $\Omega_0$ holds the lane, linear and public weights, and (Z) a 1 at $`(\eta^{*},p^{*})`$. The vector $\Xi$ holds the weights of the pads, and is so far zero at the $\pi_t$.

**Step 4 (skew rounds).** Run six single down rounds. In round $t=0,\ldots,5$ the prover sends $Y_t$ and receives $\lambda_t$, and the verifier adds $\sigma^{2^t}(Y_t)+\lambda_tY_t$ to $\theta$. Since $`\phi_{2^t}=\lambda_t`$, the pad $\pi_t$ ends with the weight $\lambda_t$, which goes into $\Xi$. With $`\Omega=\mathcal{A}_{u,\lambda}+\Omega_0`$, the claim is now linear:

```math
\langle W,\Omega\rangle=\theta+\langle G,\Xi\rangle.
```

**Step 5 (combine the rows).** With $\Gamma=\theta+\langle G,\Xi\rangle$, run $k_0$ padded plain rounds on $`\sum_p\tilde{W}[\cdot,p]\,\tilde{\Omega}[\cdot,p]`$ over the row variables, with challenges $r''$. Put $`f_W=\sum_{\eta}\mathrm{eq}(r'',\eta)W[\eta,\cdot]`$, and form $\Omega'$ from $\Omega$ likewise. With $\theta$ and $\Xi$ as updated, the claim is $\langle f_W,\Omega'\rangle=\theta+\langle G,\Xi\rangle$.

**Step 6 (add the random row).** (Z) The prover sends $e_0=\langle f_W,\Xi\rangle$ and $e_2=\langle G,\Omega'\rangle$, and receives $\lambda''$. Put $f_1=f_W+\lambda''G$, $\Omega_1=\lambda''\Omega'+\Xi$ and $\Gamma=e_0+\lambda''\theta+(\lambda'')^2e_2$. In plain shapes, put $f_1=f_W$, $\Omega_1=\Omega'$ and $\Gamma=\theta$.

**Step 7 (open).** Steps 10 and 11 of the base system prove that $\langle f_1,\Omega_1\rangle=\Gamma$, and that the encoding of $f_1$ is close to the same combination of the oracle's rows. We need three facts about them. They open $u_0$ once, at $t_0$ distinct points. Their honest messages are otherwise functions of $f_1$ and the transcript. And the verifier reads $\Omega_1$ only in its *final equation*, through $`\tilde{\Omega}_1(\rho)`$, where $\rho\in F^{m_0}$ collects the challenges of their plain rounds.

**Abort rule.** The prover refuses an invalid witness, and in hiding shapes it outputs nothing if its proof fails verification. This is mandatory, because a failed final equation reveals which constraints were violated.

The prover also aborts if $`\varrho\in\{0,1\}`$, if a coordinate of $\rho$ is zero, if it finds no nonce for one of the back end's proofs of work, or (Z) if the challenges are not good. They are *good* if $\lambda'$, $\lambda''$ and $`\mathrm{eq}(r'',\eta^{*})`$ are nonzero, and the weights $\mathrm{eq}(r'',\eta)$ for $`\eta<16`$ span $F$ over $K$.

### Soundness

We bound the error of each round separately, which is what Fiat–Shamir needs. A public-coin IOP has *round-by-round knowledge errors* $(\varepsilon_i)$ if two things hold. Every prefix that ends with the $i$-th prover message, statement and full oracles included, has a set of *bad* challenges of density at most $\varepsilon_i$. And a deterministic extractor maps every accepted transcript without a bad challenge to a valid witness.

The back end has the base system's parameters. Level $l$ of the commitment is a code of length $n_l$ and degree bound $D_l$, opened at $t_l$ positions after a proof of work of $g_l$ bits. A string counts as close to a codeword if they agree in at least $A_l$ positions, where $A_l^2>n_lD_l$. Then at most $L_l=\lfloor n_l(A_l-D_l)/(A_l^2-n_lD_l)\rfloor$ codewords are close to any string, and we put $`L_{J+1}=1`$. Finally, $`B'_l`$ is the bound on *correlated agreement* from Lemma 2b of [the base system](blake3-leaf-proof.md). It says that when two fixed strings are combined by a challenge, then for all but $`B'_l`$ challenges the result is close to a codeword only if both strings agree with codewords on those same positions.

We take four facts from the proofs of Theorem 1 and Lemma 6 of [the base system](blake3-leaf-proof.md), whose arguments work for arbitrary $\theta$, $\Xi$ and $\Omega$.

- The oracle $u_0$ fixes a set $\Lambda_0$ of at most $L_0$ *candidates* $(W,G)$, each with $W$ over $K$ and with the stated supports.
- Steps 5 to 7 have bad sets with the densities in the last four rows of the table below.
- From an accepted transcript with no bad challenge in those steps, an extractor returns, in quasi-linear time, a candidate that satisfies the claim at the end of step 4.
- If the honest pair satisfies that claim, the honest final equation holds.

**Theorem 2 (soundness and completeness).** The IOP has the round-by-round knowledge errors in the table. For a valid $W$, the honest final equation holds for all randomness and all challenges. If also the challenges are uniform, an attempt aborts with probability below $(13+m_0)/q$, which is below $2^{-185}$ in every hiding shape.

| Challenge | Error |
| --- | --- |
| $\varrho$ | $(n_a+1)2^{\nu+6}L_0/q$ |
| $\xi_b$, $\lambda'$ | $2L_0/q$ |
| $\alpha$ | $(2n_a+n_b+4)L_0/q$ |
| $\lambda_t$ | $L_0/q$ |
| each round that combines rows of level $l$, and $\lambda''$ with $l=0$ | $`(B'_l+2L_l)/q`$ |
| out-of-domain point after oracle $l\ge 1$ | $`\binom{L_l}{2}D_{l-1}/q`$ |
| query round on level $l$ | $`2^{-g_l}[((A_l-1)/n_l)^{t_l}+(t_l+1)L_{l+1}/q]`$ |
| last plain rounds | $2/q$ |

*Proof.* A candidate fixes all the pads, and hence the value of every message and claim. Its *true* values are those that an honest prover would compute from it. Before $\varrho$, call a candidate *live* if it is valid. Below we say what live means after each challenge of steps 0 to 4. A challenge is bad if it makes some candidate live that was not. So we count such challenges for one candidate, and multiply by $L_0$.

*After $\varrho$*, live means that $`\Theta:=\sum_{\xi}\mathrm{eq}(r,\xi)\Psi(\xi)=0`$, and that (linear) and (public) hold. If one of the last two fails, no $\varrho$ helps. Otherwise (bits) or (lanes) fails.

For $r=a/(1+a)$ we have $r/(1+r)=a$. So for $`w_0<64`$ and $`h<4`$, the constant coordinates give constraint $(i,w_0+64h)$ the weight $\varkappa X^iy^h$, with a constant $\varkappa\ne 0$. The constraints with $h=3$ are zero. Let

```math
\mathrm{err}_0(\beta,w_0)=\varkappa\sum_{i<64,\,h<3}X^iy^h\,(a_0b_0+c_0)(\beta,i,w_0+64h).
```

The 192 elements $X^iy^h$ are a basis of $F$ over $`\mathbb{F}_2`$, and the values that they multiply are bits. So $`\mathrm{err}_0=0`$ exactly when (bits) holds.

The weights $\mathrm{eq}(r_b,\cdot)$ sum to 1 over any variable that a lane ignores, so $`\Theta=\sum_{l\ge 0}\mu^l\,\widetilde{\mathrm{err}}_l`$, evaluated at the free coordinates. Some table $`\mathrm{err}_l`$ is nonzero, and so is its extension. Substituting the $\varrho^{2^b}$ sends distinct multilinear monomials to distinct powers of $\varrho$ below $2^{\nu+6}$, and $\mu^l$ shifts the tables into disjoint ranges of powers. So $\Theta$ is a nonzero polynomial in $\varrho$, of degree below $(n_a+1)2^{\nu+6}$.

*After $\xi_b$*, live means that $`\Gamma=\sum_{\xi''}\mathrm{eq}(r_{>b},\xi'')\Psi(\xi_{\le b},\xi'')`$, and that the tables $`\mathsf{L}_j`$ and $W^{\mathrm{pub}}+\mathsf{x}$ vanish when partially evaluated at the challenges so far. If the first condition failed before this round, Lemma 2 leaves two challenges. Otherwise some partial table was nonzero. That table either ignores variable $b$, or has an entry that becomes a nonzero polynomial of degree at most 1 in $\xi_b$.

*After $\lambda'$*, live means that the linear and public values vanish, and that $\delta_0+\lambda'\delta_1+(\lambda')^2\delta_2=0$. Here $\delta_0=\Gamma+\Psi(\xi)$, and $\delta_1,\delta_2$ are the errors in $\varphi_1,\varphi_2$. If $\delta_0\ne 0$, there are at most two roots.

*After $\alpha$*, live means that the equation for $\theta$ in step 3 holds. Its error is a polynomial in $\alpha$ whose coefficients, at distinct powers, are the errors of the single equations, all fixed before $\alpha$. If every $a_l^{+}$ and $b_l^{+}$ is true, then expanding the products shows that the error of the first equation is $\delta_0+\lambda'\delta_1+(\lambda')^2\delta_2$. So for a candidate that was not live, some coefficient is nonzero.

*After $\lambda_t$*, live means that the claim of Theorem 1 is true, with the bystander $\langle W,\Omega_0\rangle+\langle G,\Xi\rangle$ of step 3. At most one challenge makes a false claim true. After six rounds the twisted part is $`\sum_j\phi_jU_j=\langle\mathcal{A}_{u,\lambda},W\rangle+\sum_t\lambda_t\pi_t`$, which gives the claim of step 4.

The extracted candidate is live after step 4. With no bad challenge it was live from the start, so it is valid. For completeness, every error above is zero for a valid candidate with true messages.

*Aborts.* Let $V$ be a proper nonzero $K$-subspace of $F$. The set of $r$ with $rV\subseteq V$ is a field that contains $K$ and is strictly inside $F$, so it is $K$. If $V$ is the span of the weights $`\mathrm{eq}(r''_{<b},\cdot)`$, then the span of $`\mathrm{eq}(r''_{\le b},\cdot)`$ is $`V+r''_bV`$, which is larger unless $`r''_b\in K`$. So four variables fail to reach dimension 3 only if three of them lie in $K$, which has probability at most $4\cdot 2^{-384}$. The other variables give the 16 weights a common factor, which vanishes with probability at most $2/q$. The remaining tests on challenges cost $(2+2+k_0+m_0)/q$. A nonce below $2^{g_l+8}$ is missing with probability at most $e^{-256}$ per level. The sum is below $(13+m_0)/q$. A hiding shape has $m_0\le 60$, since its pads give $\nu+k_0\le 60$ and $n_r\ge 16$ gives $k_0\ge 4$. So its sum is below $`73/q<2^{-185}`$. $\square$

### From the IOP to a proof

Merkle trees and Fiat–Shamir compile the IOP exactly as in the base system. Both are made of hash calls. A call carries a label, its *tweak*, and returns a 256-bit digest. The transcript absorbs 64 bytes per call. We assume that, on the tweaks of trees and transcript, BLAKE3's compression function [acts as a random oracle](../systems/hash-modes.md), even on keys that the attacker chooses.

Theorem 2 of [the base system](blake3-leaf-proof.md) uses only the largest round error $\varepsilon$ and the layout of trees and transcript. So it applies here to wallet circuits, which make no calls on those tweaks. If the adversary makes $q_A$ queries and the verifier $k_V$, straight-line extraction fails with probability at most

```math
Q\varepsilon+Q^2/2^{257},\qquad Q=q_A+k_V,
```

against a classical adversary, and at most

```math
10Q^2(\varepsilon+Q/2^{256})+2k_V/2^{256},\qquad Q=q_A+2k_V,
```

against a quantum one.

Each transcript starts from a *circuit key*, a public constant of the circuit. The keys of skew circuits must differ from those of base-system circuits, and Section F shows what leaks if they do not.

### The final weight

The verifier's one expensive task is to evaluate $\tilde{\Omega}$. Let $x'\in F^{\nu+8}$ be $(r'',\rho)$, rearranged as a point over the columns (block, word). Then $\tilde{\Omega}(x')$ is a sum of three terms. Those for the public words and for the entry at $`(\eta^{*},p^{*})`$ are products of $\mathrm{eq}$ factors, and are cheap. The third holds all the matrices:

```math
v=\mathcal{P}[u;\lambda;\mathrm{eq}(x')]+\sum_h\mathrm{co}_h\,\langle\mathrm{eq}(\xi^g),\mathsf{N}_h\,\mathrm{eq}(x')\rangle.
```

Here $`\mathrm{co}_h`$ is the coefficient that step 3 gives to slot $h$. It is the product of $\alpha_0$, a power of $\alpha$ or $\mu$, and, for slice $i$ of a dot lane, $`\mathrm{eq}(\xi_{\nu+3..\nu+5},i)`$.

So the verifier $V$ splits into a succinct verifier $V'$, which takes $v$ as its one *hint*, and a check of that hint. A merge circuit runs $V'$ and accumulates the hint. The base system has two hints, and its $V'$ also evaluates the weight of the ring switch itself, as 64 conjugate products of $\nu+8$ factors each. Here the conjugates of the weight are all inside the hint.

### Computing the zerocheck

The lanes are tables over $F$, and the prover computes their part of each message in the usual way. For the bits, the order of the variables lets it work on packed words in the first seven rounds, which are all on blocks. If $\nu=6$, read six for seven and 64 for 128 below. Take a group of 128 consecutive blocks, and view each entry of $a_0$ and $b_0$ as a multilinear function of the seven low digits of $\beta$. A polynomial of degree at most 2 in a variable $Y$ is fixed by its values at 0, 1 and $\infty$, where the value at $\infty$ is the coefficient of $Y^2$:

```math
g(Y)=(1+Y)\,g(0)+Y\,g(1)+Y(1+Y)\,g(\infty).
```

For a product of two linear functions, the value at $\infty$ is the product of their slopes, and a linear function such as $\tilde{c}_0$ has the value zero there. The slope of a table of bits is the XOR of its two halves. So on the grid $`\{0,1,\infty\}^7`$ the tables $a_0$ and $b_0$ extend to tables of bits by XORs of words, and their products are ANDs. At the 128 Boolean points, $a_0b_0+c_0$ is zero for a valid witness.

By the choice of the constants in step 0, the weights on $i$ and on the top two digits of $w$ are $\varkappa X^iy^h$, for a constant $\varkappa$. They read the three words $w_0,w_0+64,w_0+128$ of an AND as one element of $F$. So each grid point costs 64 products per group of blocks, one for each $w_0$. Summed over the groups, this leaves $3^7=2187$ elements of $F$, from which the bits' part of the first seven messages follows by the formula above.

The prover then sums the bits of each group against $`\mathrm{eq}(\xi_{<7},\cdot)`$, by table lookups, and applies $\mathsf{A}$ and $\mathsf{B}$ to the result. The other rounds on $\beta$ run on these tables over $F$, which have one block for every 128. They need $c_0$ only through one weighted sum per block. For a valid witness, that is the weighted sum of $a_0b_0$ at the block's own point of its group's grid, so the prover keeps these $2^{\nu}$ sums and folds them with the challenges. The last 14 rounds run on a single block, whose tables are $\mathsf{A}$, $\mathsf{B}$ and $\mathsf{C}$ applied to the bits summed over all blocks.

### Computing with the block matrix

All blocks share the same matrices, so neither party ever expands $M$. First sum one block's rows against the zerocheck's weights, and take conjugates:

```math
\bar{m}(i',w')=\sum_{\varsigma,i,w}\mathrm{sel}_{\varsigma}\,\mathrm{eq}(\xi_{\ge\nu},(i,w))\,\mathsf{M}_{\varsigma}[(i,w),(i',w')],\qquad\hat{m}_j(w')=\sum_{i'}\sigma^{-j}(\bar{m}(i',w'))\,d_{i'}.
```

Let $`u^{\circ}(\beta)=\mathrm{eq}(\xi_{<\nu},\beta)`$ off the zone and 0 on it. Then for any column vector $v$,

```math
B_j(u,v)=\sum_{w'}\hat{m}_j(w')\sum_{\beta}\sigma^{-j}(u^{\circ}(\beta))\,v(\beta,w').
```

The verifier has $v=\mathrm{eq}(x')$, which factors into a block part and a word part. With an empty zone, the sum over blocks is $`\prod_{b<\nu}(1+\sigma^{-j}(\xi_b)+x'_b)`$. A hiding shape takes out the zone's share, which is the same product with its factors for $b\ge k_0$ replaced by $`(1+\sigma^{-j}(\xi_b))(1+x'_b)`$.

The prover has $v=W$. Its sum over blocks is $\sum_i\sigma^{-j}(\bar{z}(i,w'))X^i$, where $`\bar{z}=\sum_{\beta}u^{\circ}(\beta)z_{\beta}`$ is the table from which it runs the last 14 rounds of the zerocheck.

This sum and $`\hat{m}_j`$ both have the form $\sum_i\sigma^{-j}(a_i)k_i$, with $a_i\in F$ and $k_i\in K$. To apply Lemma 4, expand each $a_i$ in the basis $\epsilon_py^h$, group $y^h$ with $k_i$, and finish with the $K$-automorphism $y\mapsto\sigma^{-j}(y)$.

So the prover's work in step 4 does not depend on $\nu$. It makes one pass over $\mathsf{A},\mathsf{B},\mathsf{C}$. For each word of one block it runs two transforms of 192 products, whose changes of basis take only XORs. The $B_j$ then take $64\cdot 256$ products. Step 5 adds $k_0$ rounds on two tables of $2^{14}$ entries, and $2^{m_0}$ applications of an $`\mathbb{F}_2`$-linear map of $F$. The base system has these applications too.

## D. Witness indistinguishability

A wallet proof should not reveal which witness made it. In the game for this, an unbounded adversary adaptively submits $N$ triples $(\mathsf{x},W_0,W_1)$, each a statement with two valid witnesses. For each it sees one attempt of the compiled prover on $W_b$, and it tries to guess the hidden bit $b$.

Theorem C.1 of [our page on unlinkable re-proofs](../zero-knowledge/unlinkable-reproofs.md) reduces this game to two properties of the IOP. For the analysis, we let the IOP send $f_1$ in the clear and then the opened symbols, since the rest of step 7 can be computed from these.

- (PWI) For each fixed vector of good challenges, the messages have the same distribution for all valid witnesses.
- (U) Each symbol $u_0[x]$ is uniform on $K^{n_r+3}$.

That theorem also needs each symbol to be hashed as the base system hashes it, with a salt of $n_s$ random words that a fresh public Hankel matrix mixes into the symbol. Then, with true randomness, the advantage is at most $\sqrt{2Nn_02^{256-64n_s}}$ for every hash function with 256-bit digests.

**Theorem 3 (hiding).** Hiding shapes satisfy (U) and (PWI).

*Proof.* For (U), note that $\chi_0=1$. So $u_0[x]$ is the uniform vector $`((W[\eta,0])_{\eta},G[0])`$ plus terms that are independent of it.

For (PWI), we fix good challenges and show that the messages are a function of a uniform tuple, by a rule that does not involve the witness.

*Where the weights lie.* The vectors $\Omega$, $\Omega'$ and $\Xi$ depend only on the challenges, and $\theta$ only on $\mathsf{x}$, the challenges and the sent values. This is because the only nonlinear terms, $a_l^{+}b_l^{+}$ and $\sigma^{2^t}(Y_t)$, are functions of sent values. The vector $\Xi$ is supported on $I_p$. The block matrix is block-diagonal and $u$ vanishes on the zone's blocks, so $`\mathcal{A}_{u,\lambda}`$ vanishes on the zone, and $B_j(u,W)$ reads no randomness. Hence $\Omega$ on the zone is the single 1 at $`(\eta^{*},p^{*})`$, and $`\Omega'[p^{*}]=\mathrm{eq}(r'',\eta^{*})`$.

*Each skew message has exactly one pad.* After $t$ folds, each entry of the table stands for a multiple $j$ of $2^t$, and is $U_j$ plus a combination of the $`U_{j+i}`$ with $`0<i<2^t`$. The message $Y_t$ sums $\sigma^{j-2^t}$ of these entries, over the $j$ with digit $t$ set. Pads sit at powers of two, and an index $j+i$ with digit $t$ set is a power of two only if $j=2^t$ and $i=0$. So $Y_t$ is $\pi_t$ plus a function of the witness and the challenges.

*A uniform tuple.* Cut the randomness and the outputs into ordered groups. Suppose that output group $i$ depends only on the random groups up to $i$, and is uniform for each fixing of the earlier ones. Then by induction on $i$ the outputs are jointly uniform. We use the seven groups below. In each, once the earlier groups are fixed, the output is a constant plus a surjective additive function of the group's own randomness.

1. The column $`W[\cdot,p^{*}]`$ masks $\varphi=\langle f_W,\Omega'\rangle$. This output is $`\Omega'[p^{*}]f_W[p^{*}]`$ plus terms in the witness. Since the challenges are good, $`\Omega'[p^{*}]\ne 0`$, and the row weights span $F$ over $K$, so $`f_W[p^{*}]`$ takes every value in $F$.
2. The pads $`\dot{a}_l,\dot{b}_l`$ mask $a_l^{+},b_l^{+}$, as $\lambda'\ne 0$.
3. The pads $\pi_t$ mask the $Y_t$.
4. The rest of $G$ on $I_p$ masks all the padded values, and $`m^{*}`$, whose pad is $`\pi^{*}`$. Apart from their own pads and the witness, the messages of step 1 read nothing, those of step 2 read group 2, and $`m^{*}`$ reads groups 1 and 3. Those of step 5 read group 1, since the other positions of the zone have weight zero in every row.
5. The words of $W$ on $I_p$ mask $f_1$ on $I_p$, by the span over $K$ in each column.
6. The words of $W$ at $`p<96`$ mask the first $n_r$ entries of each opened symbol. The $\chi_p$ with $`p<64`$ span the polynomials of degree below 64, and the $t_0\le 64$ points are distinct, so each row maps onto $K^{t_0}$.
7. The entries of $G$ off $I_p$ mask $f_1$ off $I_p$, as $\lambda''\ne 0$.

*The other messages* are functions of these outputs, $\mathsf{x}$ and the challenges. First, $e_2=(\langle f_1,\Omega'\rangle+\varphi)/\lambda''$. Next, expand $\langle f_W+\lambda''G,\lambda''\Omega'+\Xi\rangle$ and use the claim of step 5, which is true by completeness. This gives $e_0=\langle f_1,\Omega_1\rangle+\lambda''\theta+(\lambda'')^2e_2$. Finally, the last entry of $u_0[x]$ is $`(\mathrm{Enc}(f_1)[x]+\sum_{\eta}\mathrm{eq}(r'',\eta)u_0[x]_{\eta})/\lambda''`$. None of these formulas involves the witness. $\square$

Our wallet proof has $n_0=48\cdot 2^{12}$ and $n_s=8$, so the bound is $2^{-118.7}$ at $N=1$. The base system has the same bound, and in both systems an attempt with true randomness draws [12.9 MB](../../code/short-proofs/blake3-leaf-proof/bounds.out), nearly all of it for salts.

Extraction also survives beside honest proofs. Theorem 5 of [the base system](blake3-leaf-proof.md) extracts witnesses for new statements from a classical adversary who has seen honest wallet proofs, made with true randomness. It uses only the round error, an abort probability below $2^{-184}$, which Theorem 2 gives, the bound above, and the layout of salts, trees and transcript. So it holds here unchanged, for salts of $n_s\ge 7$ words as there.

## E. Accumulating the weights

A merge circuit runs the succinct verifier $V'$ on each of its *children*, the proofs that it merges. That leaves one unchecked hint per child, and a child that is itself a merge proof brings a deferred claim of its own. We want to reduce all of these to one claim.

For an ordinary matrix, two sumchecks do it. Given claims about $\langle u_o,M(v_o)\rangle$, a sumcheck over the rows replaces every $u_o$ by the same vector $\mathrm{eq}(x)$. The terms then differ only in their column vectors, so these can be added up, and a sumcheck over the columns replaces their sum by $\mathrm{eq}(x')$.

Our claims have the form $\mathcal{P}$, which is linear in the column vector but not in the row vector. So we turn them into the form $\mathcal{Q}$ for the first sumcheck, and back again for the second:

```math
\mathcal{P}[u_o;\lambda_o;v_o]\xrightarrow{\text{up}}\mathcal{Q}[u_o;\tau;v_o]\xrightarrow{\text{rows}}\mathcal{Q}[\mathrm{eq}(x);\tau;v_o]\xrightarrow{\text{down}}\mathcal{P}[\mathrm{eq}(x);\lambda;v_o]\xrightarrow{\text{columns}}\mathcal{P}[\mathrm{eq}(x);\lambda;\mathrm{eq}(x')].
```

The last value no longer depends on $o$. It also has the form that we started from, so the next merge can take it as an input.

### The registry and its claims

First, all the claims must be about the same matrix. The *registry* is one skew matrix that holds the block matrix and, beside it, the matrices $`\mathsf{N}_h`$ of every circuit that can be a child. In this section $M$, $\mathcal{P}$ and $\mathcal{Q}$ refer to the registry.

Number those circuits by $`1\le\mathrm{id}<2^{\iota}`$, and let $\bar{\nu}$ be at least the $\nu$ of each. The rows of the registry are $(\beta,\varsigma,i,w)$, on $n_1=\bar{\nu}+16$ variables. Its columns are $(\beta',w',h,\mathrm{id})$, on $n_2=\bar{\nu}+13+\iota$ variables.

- The columns with $(h,\mathrm{id})=(0,0)$ hold the block matrix on $2^{\bar{\nu}}$ blocks. The other columns with $\mathrm{id}=0$ are zero.
- The columns with $\mathrm{id}\ge 1$ are plain, and hold the matrix $`\mathsf{N}_h`$ of that circuit. A row $\xi'$ of that matrix names a block and one of four constraints in it. We place it at $i=w=0$, with $\beta$ as the block and $\varsigma$ as the constraint, and put zeros elsewhere.

A hint has a skew part and an ordinary part, so we give a claim both. A *weight claim* $(u,\lambda,v,u',v';y)$, with $v'$ supported on plain columns, is true if

```math
y=\mathcal{P}[u;\lambda;v]+\langle u',M(v')\rangle.
```

The hint of a proof for circuit $\mathrm{id}$ is the value $y$ of such a claim. Its skew part takes $u$ and $\lambda$ from steps 3 and 4 of Section C, with $v=\mathrm{eq}(x')$ on the columns of the block matrix. Its ordinary part has $u'=\mathrm{eq}(\xi^g)$ on the rows with $i=w=0$, and $`v'=\mathrm{co}_h\,\mathrm{eq}(x')`$ on the columns of each $(h,\mathrm{id})$. If the circuit has $`\nu<\bar{\nu}`$, we set the missing block coordinates of each point to zero, which extends its table by zeros.

An *accumulator* $(x,\lambda,x';y)$ is the weight claim with $u=\mathrm{eq}(x)$, $v=\mathrm{eq}(x')$ and $u'=v'=0$. It has $2\bar{\nu}+36+\iota$ elements. For $\bar{\nu}\ge 12$ that is 20 elements, or 480 bytes, more than in the base system.

The verifier will need the multilinear extensions of a claim's four vectors. For hints and accumulators these take $O(n_1+n_2)$ products and no conjugates. For example, in a hiding shape, with $f_b=1+\xi_b+x_b$, the factor of $\tilde{u}(x)$ for the block variables is

```math
\prod_{b<k_0}f_b\cdot\Big(\prod_{k_0\le b<\nu}f_b+\prod_{k_0\le b<\nu}(1+\xi_b)(1+x_b)\Big)\cdot\prod_{\nu\le b<\bar{\nu}}(1+x_b).
```

### The protocol

The input is $N_c$ weight claims $`(u_o,\lambda_o,v_o,u'_o,v'_o;y_o)`$, for $`o<N_c`$. The verifier keeps one running value $\Gamma$, and a coefficient for each part of each claim. The ordinary parts are linear on both sides, so they join the sumchecks and sit out the skew rounds as the bystander.

**Step 1 (batch).** $\to\gamma$. Put $`g_o=g'_o=\gamma^o`$ and $\Gamma=\sum_o\gamma^oy_o$. The claim is

```math
\Gamma=\sum_og_o\mathcal{P}[u_o;\lambda_o;v_o]+\sum_og'_o\langle u'_o,M(v'_o)\rangle.
```

**Step 2 (up).** Run six batched up rounds, with the second sum as bystander. They give the twists $\tau$ and new coefficients $g_o$. Now every term is an inner product over the rows:

```math
\Gamma=\sum_og_o\langle u_o,\mathcal{D}_{\tau,v_o}\rangle+\sum_og'_o\langle u'_o,M(v'_o)\rangle.
```

**Step 3 (rows).** Run $n_1$ plain rounds over the rows, with challenges $x$. Multiply $g_o$ by $`\tilde{u}_o(x)`$, and $`g'_o`$ by $`\tilde{u}'_o(x)`$. The claim is

```math
\Gamma=\sum_og_o\mathcal{Q}[\mathrm{eq}(x);\tau;v_o]+\sum_og'_o\langle\mathrm{eq}(x),M(v'_o)\rangle.
```

**Step 4 (down).** Run six batched down rounds, with the second sum as bystander. They give $\lambda$ and new coefficients $g_o$. Now the whole claim is one inner product over the columns:

```math
\Gamma=\langle\mathcal{A}_{\mathrm{eq}(x),\lambda},\Upsilon\rangle,\qquad\Upsilon=\sum_o(g_ov_o+g'_ov'_o).
```

**Step 5 (columns).** Run $n_2$ plain rounds over the columns, with challenges $x'$. The prover sends $y$. The verifier checks that $`y\,\tilde{\Upsilon}(x')=\Gamma`$, and outputs the accumulator $(x,\lambda,x';y)$.

The objects of step 4 share their twists, so it is tempting to add them into one and use single rounds. But $\mathcal{Q}$ is not $F$-linear in $v$, since $g_o$ stands outside the powers of $\sigma$ and $v_o$ inside them. Batched rounds keep the coefficients outside until we are back in the form $\mathcal{P}$, where they can be moved onto the $v_o$.

**Theorem 4 (accumulation).**

(a) If all the input claims are true, the honest run passes the check and outputs a true accumulator, for all challenges.

(b) If some input claim is false and the check passes, the output is false, except with round errors $(N_c-1)/q$ for $\gamma$ and $2/q$ for every other challenge.

(c) There are $n_1+n_2+12$ rounds of two elements. For each claim the verifier evaluates four extensions, and spends 24 products and 12 applications of a power of $\sigma$ in the skew rounds, and at most six products elsewhere.

*Proof.* We first check that the right side of each claim is what the rounds make of the one before. Step 2 is Lemma 3(d), followed by Lemma 3(b). In step 3 each term is an inner product of two tables, so every round polynomial is quadratic, and at the end $`\tilde{\mathcal{D}}_{\tau,v}(x)=\mathcal{Q}[\mathrm{eq}(x);\tau;v]`$.

Step 4 turns the first sum into $\sum_og_o\mathcal{P}[\mathrm{eq}(x);\lambda;v_o]$. By Lemma 3(c) the bystander already equals $`\sum_og'_o\mathcal{P}[\mathrm{eq}(x);\lambda;v'_o]`$, and the terms combine because $\mathcal{P}$ is linear in $v$. Step 5 ends with the claim $\Gamma=y^{\circ}\tilde{\Upsilon}(x')$, where $y^{\circ}=\mathcal{P}[\mathrm{eq}(x);\lambda;\mathrm{eq}(x')]$.

Now (a) follows from completeness in Theorem 1 and Lemma 2. For (b), the error after step 1 is a nonzero polynomial in $\gamma$ of degree below $N_c$. In each later round, Theorem 1 or Lemma 2 keeps the claim false for all but two challenges. So $\Gamma\ne y^{\circ}\tilde{\Upsilon}(x')$, and the check forces $y\ne y^{\circ}$. For (c), each of the twelve skew rounds computes $`\bar{g}_o`$ and $`g_o+\lambda\bar{g}_o`$, and steps 1, 3 and 5 take two products each. $\square$

### What accumulation costs

In our circuits, applying $\sigma^h$ takes $h$ squarings. Applying its inverse would take $192-h$, so we arrange never to do that. In an up round the prover sends $\sigma^{-h}(Y)$ in place of $Y$. In a down round it supplies $`\bar{g}_o`$ as a witness, and the circuit checks that $`\sigma^h(\bar{g}_o)=g_o\tau_b`$. Since $\sigma^h$ is a bijection, neither change affects soundness.

Six rounds take $1+2+\cdots+32=63$ squarings. So a merge circuit spends 126 on the coefficient of each claim, 126 on its running value, and 63 on the skew rounds inside each child's proof.

The prover never expands the $2^{n_1}$ rows. As in the base system, the plain columns cost it, per claim, time linear in $2^{\bar{\nu}}$ and in the nonzero entries of the circuits that the claim names.

On the block matrix, it uses the fact that its vectors factor. Every hint and accumulator has $`v(\beta',w')=\mathrm{eq}(x'_{\mathrm{blk}},\beta')\,v_{\mathrm{wd}}(w')`$ there, where $`x'_{\mathrm{blk}}`$ is the block part of its point. Its $u$ is a table on one block's rows times a product $\prod_ba_b(\beta_b)$, or a sum of two such terms when the zone is taken out. For Boolean $\beta$ we have $`\sigma^j(\mathrm{eq}(x'_{\mathrm{blk}},\beta))=\mathrm{eq}(\sigma^j(x'_{\mathrm{blk}}),\beta)`$. So after summing over $(\varsigma,i,w)$, such a term contributes to step 3 the following polynomial in the block variables $Y_b$:

```math
g_o\sum_{j<64}k_j\prod_ba_b(Y_b)\,(1+\sigma^j(x'_b)+Y_b),\qquad k_j=\psi_j\,\sigma^j(\langle\hat{m}_j,v_{\mathrm{wd}}\rangle).
```

Here $`\hat{m}_j`$ is formed from the table on one block's rows, as in Section C. This is a sum of 64 products, so with the suffixes of each product stored, a round on a block variable takes a few multiplications for each $j$.

Let $`x_{\mathrm{blk}}`$ be the challenges of those rounds. Because the bit matrices have entries in $`\mathbb{F}_2`$, what remains of the table $`\mathcal{D}_{\tau,v}`$ is $`\mathsf{M}_{\varsigma}z^{\circ}`$, where

```math
z^{\circ}(i',w')=\Lambda(d_{i'}\,v_{\mathrm{wd}}(w')),\qquad\Lambda=\sum_j\psi_j\,\mathrm{eq}(\sigma^j(x'_{\mathrm{blk}}),x_{\mathrm{blk}})\,\sigma^j.
```

So the remaining rounds run on a single block. Step 5 is symmetric. In all, the block matrix costs $O(64\bar{\nu}+2^{14})$ products per claim, with at most $2^{14}$ applications of $\Lambda$ and two passes over $\mathsf{A},\mathsf{B},\mathsf{C}$.

### Merge proofs

A merge high in a tree may have to know more circuits than those below it. So the list of circuits is fixed for the whole tree, but each merge circuit has its own $\iota$ and $\bar{\nu}$, and its registry holds the circuits with $`\mathrm{id}<2^{\iota}`$. We require that $2^{\iota}$ exceed the id of every circuit that can be its child, that $\bar{\nu}$ be at least the $\nu$ of every circuit in its registry, and that both be at least those of the merge circuits that can be its children. The accumulators of its children carry over to this larger registry, with zeros for the added variables. The merge circuits that it allows as children must share both values, since the length of an accumulator does not fix its layout.

**Lemma 5 (growing the registry).** Let $\bar{\nu}'\ge\bar{\nu}$, and add circuits with $`2^{\iota}\le\mathrm{id}<2^{\iota'}`$. An accumulator is true in the smaller registry if and only if it is true in the larger one, with the block parts of $x$ and $x'$ and the id part of $x'$ extended by zeros.

*Proof.* At a point extended by zeros, the table $\mathrm{eq}$ equals the shorter table on the subcube where the added variables are zero, and vanishes elsewhere. On that subcube the larger matrix is the smaller one, because no entry's place depends on $\bar{\nu}$ or $\iota$. So every $B_j(\mathrm{eq}(x),\mathrm{eq}(x'))$ is unchanged, and hence so is $\mathcal{P}$. $\square$

The merge circuit is that of Section F of [the base system](blake3-leaf-proof.md), with one hint per child and the accumulation above. All merge circuits share one circuit key, the *registry key*, a digest of the matrices and shape of every circuit in the list. A merge proof records what it covers in a *statement chain*, a hash chain over the ids of its children and what each of them proves. Its public words $`\mathsf{x}_1,\ldots,\mathsf{x}_4`$ are a *header digest* of the registry key, its statement chain and its accumulator. Two more hold its $\mathrm{id}$ and its height in the tree. The id fixes the number of children, the ids that the circuit allows for them, their shape and the length of the accumulator. The circuit refuses any other id, and checks a wallet proof under the key of the wallet circuit that its id names.

The circuit runs $V'$ on each child, with the hint as a witness. If a child is a merge proof, it also opens that child's header digest to get its accumulator, and it requires the key in that header, under which $V'$ runs, to be the key in its own. As in the base system, it checks that its height $`\mathsf{x}_6`$ is 1 if its children are wallet proofs, and otherwise exceeds the height that each child shows in its own $`\mathsf{x}_6`$. It then accumulates all the hints and accumulators. The transcript for this starts from the registry key, has the id in its tweaks, and absorbs one 64-byte message per child, made of the child's final transcript state, its hint and a zero word.

Outside the circuit, the verifier of a whole tree tests that the top proof's id names a merge circuit, that its accumulator has the length that the id fixes, and that its height is within a bound. It computes the header digest from the registry key, the statement chain and the accumulator, and runs $V$ on the proof under the registry key. It then *decides* the accumulator by evaluating $\mathcal{P}$ in the registry of that id, in time linear in the registered matrices.

**Corollary 5 (merging).**

(a) Model the hash calls of transcripts, headers and accumulation as a random oracle. Let an adversary output a witness for a merge circuit, and run the circuit's checks on it directly, under the registry key. The probability that they pass with a false input claim and a true output obeys the classical and quantum bounds of Section C, where $\varepsilon=\max(N_c-1,2)/q$ and $k_V$ counts the calls of these checks.

(b) Take the concrete hash, and suppose that the circuits are correct, so that their constraints express these checks. Given an accepted top proof, try to extract its witness, then those of the children that the witness names, and so on down. This yields valid witnesses for all the wallet proofs, unless one of three events occurs at a proof that we visit: extraction fails, a header or statement chain gives us a collision, or the event of (a) happens.

*Proof.* (a) The point is that the input of each accumulation call must determine all the claims, although it holds only digests of them. Lemmas 7 and 8 of [the base system](blake3-leaf-proof.md) make this precise. A *reading* of a call follows digests in its input back through the database of oracle queries, always to a strictly smaller tweak, and with at most one pointer per tweak. The lemmas bound, by the two expressions of Section C, the probability that the database holds a collision or an entry whose output is bad for its reading.

Order the tweaks of headers below those of transcripts, and those below the tweaks of accumulation, each kind by its step. Within a chain, each call takes the previous call's output as its hash key, and that is a pointer to its predecessor. The call that absorbs a child also points, with its first four words, to the last transcript tweak of the child's shape, which the id in its own tweak names. It holds only one child, so there is only one pointer to that tweak. If a proof's transcript starts from the registry key, it belongs to a merge proof, and its first call points with the header digest $`\mathsf{x}_1,\ldots,\mathsf{x}_4`$ to the last header tweak for the accumulator length of the id $`\mathsf{x}_5`$. Any other key is that of a wallet circuit, and names it.

A complete reading of an accumulation call now gives every child's id, challenges, hint and accumulator. So it gives all the input claims and the run so far, and we take the bad sets of Theorem 4(b). In a database without a collision, the pointers resolve to the calls that the checks themselves made. If it has no bad entry either, no challenge of their run is bad.

(b) Descend with the invariant that $V$ accepts the visited proof and, if that is a merge proof, that it does so under the registry key and that the accumulator is true. The verifier has checked this at the top. At a merge proof the extracted witness is valid. Without a collision, its key is the registry key and its output is the true accumulator in the header. So all its input claims are true. Each hint is then right, and $V'$ with the right hint is $V$. Each child's accumulator is true as well, and by Lemma 5 it is true in that child's own registry. The descent ends because, by the circuit's check on $`\mathsf{x}_6`$, the height falls strictly from each merge proof to its merge children. $\square$

### Why recursion assumes extraction

One would like to bound the events of (b) by part (a) and by Section C. But those bounds treat the hash as an oracle, while a merge circuit computes the very same calls with gates. This gap is common to recursive proofs. [Barbara, Chiesa and Guan](https://eprint.iacr.org/2024/728) show that the random-oracle model has no succinct arguments for computations that themselves query the oracle. [Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118) show that the gap can matter: in a standard argument based on GKR, they prove false statements about a circuit that computes the challenge hash.

So we assume, exactly as in the base system, that these events remain unlikely for the concrete hash. What the corollary adds is that, with correct circuits, nothing else can go wrong.

## F. Three misuses

Each of these changes to our construction looks harmless. But the first two break its soundness, and the third can break its privacy.

**One running value for both directions.** It is tempting to let a batched down round on $\sigma^h$ and a batched up round on $\sigma^{-h'}$ update the same value, with the same challenge. But a prover can then put the same error $\delta$ into both messages $Y$, and none into $Z$. The two terms $\lambda^2\delta$ cancel, and whatever the challenge, the new error is

```math
\delta_c+\sigma^h(\delta)+\sigma^{-h'}(\delta).
```

The map $\sigma^h+\sigma^{-h'}$ is additive, and its kernel is the subfield fixed by $\sigma^{h+h'}$. With 64-bit words the first such round has $(h,h')=(1,32)$, and in the 192-bit field this kernel has only $2^{\gcd(33,192)}=8$ elements. So the image is an eighth of the field, and one error $\delta_c$ in eight can be wiped out by a suitable $\delta$. This is why Section E runs the two directions one after the other.

**Constraints that do not fit the packing.** Step 0 of Section C adds up constraints with fixed weights, which is safe only because 192 bits meet a basis of $F$. Suppose that a block also had constraints at $w\ge 192$. Their weights would have the factor $y^3=y+1$, so errors at $(i,w_0)$, $(i,w_0+64)$ and $(i,w_0+192)$ would cancel in $\Theta$ for every $\varrho$. The same happens if the errors need not be bits. The weight of $(1,w_0)$ is $X$ times that of $(0,w_0)$, so an error 1 in the first cancels an error $X$ in the second.

**One circuit key for both front ends.** Seeded randomness is derived from the seed together with the circuit key and the witness. Suppose that the base system and the skew system shared a key, and that one seed were used to prove the same witness in both. The two proofs would have the same zone, the same $G$ and the same first Merkle root, which links them. Worse, they would put the same pads on different messages. At $\nu=11$, each of the 50 values of our zerocheck would share its pad with a message of the base system, and their sum would be an unmasked function of the witness. So we include a word that names the front end in every circuit key and every derived seed.

## G. Parameters and measurements

We compare the base system, the control and the skew system, and a triple of figures is always in that order. The control runs steps 0 to 2 of Section C, and then continues with the base system's evaluations, lincheck, ring switch and accumulation. It is there to isolate the effect of the skew rounds, and our theorems do not cover it.

### Messages

The base system opens its zerocheck with the *univariate skip* of [Gruen](https://eprint.iacr.org/2024/108), which handles six variables in one long message. Our zerocheck takes six ordinary rounds in its place. For the parts of the front end that change, the table counts the field elements sent and the hash calls that their rounds take.

| | Base | Control | Skew |
| --- | ---: | ---: | ---: |
| Univariate skip | 63 | 0 | 0 |
| Zerocheck rounds | $2(\nu+8)$ | $2(\nu+14)$ | $2(\nu+14)$ |
| Lincheck | 28 | 28 | 0 |
| (Z) Mask value | 1 | 1 | 1 |
| Ring switch | 64 | 64 | 0 |
| Skew rounds | 0 | 0 | 6 |
| Hash calls, in a hiding shape | $\nu+72$ | $\nu+54$ | $\nu+20$ |

So the new zerocheck saves 51 elements, or 1,224 bytes, and 18 calls. The skew rounds turn 92 elements into 6, which saves another 2,064 bytes and 34 calls. One of those calls is saved only in hiding shapes, where $`m^{*}`$ fits into the calls that step 3 makes anyway. The mean size of a wallet proof [comes to](../../code/short-proofs/packed-bit-rounds/counts.out) 88,944 / 87,720 / 85,656 bytes.

A merge gives some of this back. Its accumulation has 26 more rounds than the base system's, 14 plain and 12 skew, and every header that it hashes is 480 bytes longer.

### Shapes

Besides the wallet proof we use five merge circuits. The *2-to-1* merge verifies two proofs of its own shape. A wide tree instead has *16-to-1* merges of wallet proofs at the bottom, and *8-to-1* merges of the same shape above them. Two *wraps*, which are merges with a single child, then shrink the proof at the root, and the second wrap is the block proof. It uses binary Merkle trees, where the others use the base system's ternary ones.

We write a level of the commitment as $(k,d,t,g)$. It has $2^k$ rows and a code of length $t2^d$, and is opened at $t$ positions after a proof of work of $g$ bits. The last row, which is sent in full, has $n_f$ elements. All shapes have $n_a=2$ and $n_b=1$. The three systems use the same levels, and for each merge circuit [a search](../../code/short-proofs/packed-bit-rounds/fit.out) finds the $n_r$ and $n_f$ of the shortest proof into which the circuit fits.

| Circuit | $\nu$ | Levels | $n_r$ | $n_f$ | $-\log_2\varepsilon$, skew |
| --- | --- | --- | --- | --- | --- |
| Wallet proof (hiding) | 11 | (6, 12, 48, 18), (4, 12, 28, 19) | 49 | 512 | 128.04 |
| 2-to-1 | 12 | (6, 14, 39, 19), (5, 13, 24, 21) | 51 / 50 / 49 | 380 / 382 / 371 | 129.64 |
| 16-to-1 and 8-to-1 | 15 | (6, 12, 106, 18), (4, 11, 54, 18), (4, 10, 35, 15) | 50 / 50 / 49 | 390 / 386 / 383 | 129.66 |
| First wrap | 12 | (6, 15, 33, 24), (5, 15, 20, 22) | 50 / 50 / 49 | 395 / 392 / 393 | 129.07 |
| Block proof | 11 | (6, 18, 21, 24), (4, 17, 17, 21) | 50 / 50 / 49 | 337 / 333 / 334 | 129.01 |

Here $\varepsilon$ is the largest round error in Theorem 2, which [a script](../../code/short-proofs/packed-bit-rounds/shapes.py) evaluates in exact rationals. It always comes from a query round, and the front end is far from being the limit. In the wallet proof, where $L_0$ is 15,619, the front end's largest error is $2^{-159.5}$, against $2^{-147.1}$ for the ring switch in Section H of [the base system](blake3-leaf-proof.md). Across the table it is $2^{-157.3}$.

The levels (6, 12, 55, 18) and (4, 12, 33, 16) take the wallet proof to $\varepsilon=2^{-148.41}$. To keep its heuristic sum of errors over a tree below $2^{-128}$, Section F of [the base system](blake3-leaf-proof.md) gives the 16-to-1 and 8-to-1 merges such a margin as well, and the wraps 130 bits. Over its largest tree, of $2^{19}$ wallet proofs and 37,451 merges, the errors in the table [sum](../../code/short-proofs/packed-bit-rounds/shapes.out) to $2^{-109.0}$, and those of the merges alone to $2^{-114.5}$.

With these shapes, the block proof and its accumulator [take](../../code/short-proofs/packed-bit-rounds/counts.out) 51,328 / 50,008 / 48,280 bytes. The skew rounds save 1,728 bytes, or 3.5%. That is the 2,064 above, less 480 for the accumulator, plus 144 from the change of shape. The base system's own page has roomier merge shapes, and gives 51,832 bytes at $n_r=52$ and $n_f=344$.

### Circuit sizes

The first row below [counts](../../code/short-proofs/packed-bit-rounds/counts.out) the work of $V'$ on one wallet proof, without accumulating its hint. The other rows count whole merge circuits. Like those of the base system, these only verify their children and chain their statements.

| Circuit | Hash calls | Gates | Products in those gates |
| --- | --- | --- | --- |
| Wallet proof's verifier | 1,466 / 1,448 / 1,414 | 7,305 / 7,135 / 4,253 | 11,316 / 11,161 / 8,144 |
| 2-to-1 | 2,929 / 2,895 / 2,870 | 13,099 / 12,855 / 8,155 | 19,291 / 18,873 / 13,866 |
| 16-to-1 | 23,551 / 23,263 / 22,749 | 119,601 / 115,809 / 71,783 | 185,033 / 180,585 / 134,469 |
| 8-to-1 | 24,769 / 24,609 / 24,433 | 101,887 / 100,919 / 78,608 | 155,921 / 154,521 / 130,518 |
| First wrap | 3,155 / 3,135 / 3,142 | 12,899 / 12,778 / 10,105 | 19,652 / 19,477 / 16,593 |
| Block proof | 1,347 / 1,328 / 1,335 | 6,542 / 6,420 / 4,132 | 9,222 / 9,047 / 6,624 |

Against the control, the skew rounds remove 21 to 38% of a merge circuit's gates. Its calls hardly change, and each wrap even gains seven. Calls are what matter, since each takes a whole block of the witness, while the gates saved free only one of the 50 rows of $W$.

### Times

We [timed](../../code/short-proofs/packed-bit-rounds/times.out) the three systems in turn on one core of an Intel Xeon Platinum 8488C, with seeded randomness and an allocator that keeps freed memory. There is one wallet circuit in the registry, and the children at the bottom are three distinct wallet proofs, repeated. The figures are medians of 20 runs, and the fastest runs are 1 to 12% below them.

Proving includes making the witness and, for a wallet proof, checking the result. It leaves out the proofs of work, whose expected cost, $\sum_l2^{g_l}$ calls, is the same in the three systems. At [7.1 ns per call](../../code/zero-knowledge/hiding-binary-iop/wallet.out), we compute it as 6 ms for a wallet proof, 19 ms for a 2-to-1 merge, 4 ms for a 16-to-1 or 8-to-1 merge, 149 ms for the first wrap and 134 ms for the block proof.

| Proof | Size, kB | Proving, ms | Zerocheck, ms | Witness and accumulation, ms |
| --- | --- | --- | --- | --- |
| Wallet proof | 89 / 88 / 86 | 171 / 163 / 161 | 31 / 24 / 24 | |
| 2-to-1 | 84 / 82 / 80 | 367 / 352 / 356 | 46 / 36 / 35 | 34 / 34 / 37 |
| 16-to-1 | 181 / 180 / 177 | 967 / 863 / 859 | 408 / 304 / 298 | 102 / 100 / 117 |
| 8-to-1 | 181 / 180 / 177 | 1,117 / 1,034 / 1,043 | 393 / 304 / 297 | 261 / 263 / 292 |
| First wrap | 77 / 76 / 74 | 674 / 654 / 652 | 50 / 38 / 38 | 45 / 43 / 44 |
| Block proof | 51 / 50 / 48 | 1,984 / 1,984 / 1,937 | 21 / 18 / 17 | 40 / 40 / 41 |

A large, full tree has one 16-to-1 merge for every 16 wallet proofs, and one 8-to-1 merge for every 112. So before the wraps, and before checking the incoming proofs, we compute that it costs 70 / 63 / 63 ms per wallet proof. The base system's page gives 73 ms, with proofs of work and roomier shapes.

The zerocheck accounts for that gain. In these merges it takes about three quarters of the time of the base system's zerocheck, and it leaves behind the table $\bar{z}$, for which the base system makes another pass over the witness. It also brings the saving in memory, which is 80 / 44 / 44 MB for a wallet proof and 1.06 / 0.59 / 0.56 GB for the 16-to-1 merge.

The skew rounds have little time to save. Given $\bar{z}$, the lincheck and the ring switch take 2 to 3 ms, and the skew rounds take 2. Accumulation costs more, by about 1 ms per child at 16-to-1 and 4 ms at 8-to-1, and the smaller circuit repays part of that. With a prover whose hash calls were much cheaper, the cost would stay and the return would shrink, so we would expect the skew rounds to lose time. The totals of the control and the skew system differ by less than 3%, in both directions. Verifying takes about 3 ms for a wallet proof and 8 to 17 ms for a merge proof, in all three systems.

## H. Lean and code

[The Lean development](../../lean/short-proofs/packed-bit-rounds) covers Section A. It proves Lemma 1 for any list of automorphisms of a field of any characteristic. Over a finite field, it proves the completeness and the soundness of one single or batched round, as in Theorem 1, and, in characteristic 2, of both rounds of Lemma 2. It also chains single rounds over a whole list: in the field with $2^{192}$ elements, a false claim about $`\sum_{j<64}\sigma^j(U_j)`$ survives six rounds with probability at most $6/q$. The results from Section B on are argued on paper. [The base system's Lean](../../lean/short-proofs/blake3-leaf-proof) proves theorems on soundness and accumulation for its own front end, and does not cover ours.

[The code](../../code/short-proofs/packed-bit-rounds) implements Sections C and E, and the control, on the base system's field, block, circuit builder and commitment. One verifier function runs both outside a circuit and as the circuit. The prover uses seeded randomness. Its tests compare the tables of Sections A to C with their definitions, and check that changed proofs, witnesses with a planted fault of each kind, and merges that break one of their circuit's checks are refused.

One test shows why the accumulator must be decided. It takes a false wallet proof, and solves for the hint that makes $V'$ accept it. A dishonest merger then sends the value $y$ that passes the check of step 5. Its merge proofs verify, at heights 1 and 2, and each time deciding the accumulator exposes the fraud.

## I. Related work

The closest work is that of [Li et al.](https://eprint.iacr.org/2026/2081), who build a polynomial commitment from Gabidulin codes in the style of FRI. To evaluate a committed linearized polynomial at a point, they split it into two halves, one of them under a power of the Frobenius map, and continue with a random combination of the two. That is our single down round with twist 1. We apply the round to weighted sums of bits, and add the twists, batching and duality that let it run backwards.

Reaching bits through their words' conjugates, as in Lemma 3(e), comes from Soukhanov's Hashcaster. [Diamond and Posen](https://eprint.iacr.org/2024/504) give an account of it in their Section 1.3, for evaluation claims and with $\kappa$ elements sent. Their own ring switch also sends $\kappa$ elements for an evaluation claim, and costs the verifier on the order of $\kappa$ products per variable. [Setty](https://eprint.iacr.org/2026/1656), in BinarySpartan, and [Bloemen et al.](https://eprint.iacr.org/2026/2141), in BitZ, run a sumcheck and then that ring switch, much as our base system does.

There are other bridges from bits to words. [Liu and Zhang](https://eprint.iacr.org/2025/594), in their Section 6, change basis for an evaluation claim in logarithmically many sumcheck rounds, at the fixed generators of a tower of fields. [Osadnik and Seiler](https://eprint.iacr.org/2026/2103) switch between two binary fields for a lattice commitment, and fold the weights within a word into that switch.

Accumulating a deferred public evaluation is the idea of Halo, by [Bowe, Grigg and Hopwood](https://eprint.iacr.org/2019/1021). [Paslis, Ràfols and Zacharakis](https://eprint.iacr.org/2026/538) accumulate claims about constraint matrices, as Section E does for skew matrices.

Our zerocheck takes its fixed $`\mathbb{F}_2`$-independent weights from [Dao and Thaler](https://eprint.iacr.org/2024/1038). [Bagad, Dao, Domb and Thaler](https://eprint.iacr.org/2025/1117) compute the first rounds of a sumcheck from small values on a grid, and take this further with DeStefano in [an extended version](https://eprint.iacr.org/2026/587). [Dao et al.](https://eprint.iacr.org/2026/762) run the whole sumcheck on $`\{0,\infty\}^n`$, and Hashcaster has a ternary sumcheck of its own.
