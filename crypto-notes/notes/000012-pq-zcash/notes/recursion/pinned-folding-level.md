# Shortening a hash-based proof by pinning its last level

When one hash-based proof is verified inside another, the circuit has to redo every hash call of the inner verifier. Most of those calls go to *queries*, each of which opens a leaf of a Merkle tree. So getting more soundness from a query pays twice, in bytes and in the size of that circuit. Here we do this for [our hiding proof for BLAKE3 circuits](../zero-knowledge/hiding-binary-iop.md), which we call the *baseline*.

The baseline works in *levels*. At each level the prover commits to a table whose rows should be polynomials of degree below $k$, evaluated at $n$ points. The rows are *folded* into one, with random coefficients, and the verifier spot-checks the result. That row is cut up to make the next, smaller table, until it is short enough to send. Two such polynomials agree on fewer than $k$ points, so one might hope that a cheater survives a query with probability about $k/n$. But a cheater's rows need not be polynomials, and the baseline's analysis, which stops at the Johnson bound, gives only about $\sqrt{k/n}$.

[The seeded pin](../short-proofs/seeded-polynomial-pin.md) recovers most of the difference, by taking random *polynomials* of small degree as the coefficients. If the combination agrees with a low-degree polynomial on somewhat more than $k$ points, then with overwhelming probability the rows are *pinned*: on those points they are one definite tuple of fractions, with a denominator of small degree.

There are two catches. The prover must send the combination whole, which is costly unless the rows are short. And fractions really do occur. The row $1/(x-x_0)$ is far from every polynomial of degree below $k$, yet a coefficient that happens to vanish at $x_0$ turns it into one. A second long message has to rule out the denominators.

Both catches are cheap at the last level. Its rows are short, and the prover was about to send one anyway, over a 192-bit field. The pin's two long messages are over a 64-bit field, and they can take that row's place. In the example that we follow, with $k=224$ and $n=34{,}816$, the pin's polynomials take 579 words of 64 bits where the row took 672. A query is worth 6.6 bits instead of 3.6, so 17 queries do the work of 31.

## 0. Results

*Variant F* pins the last level and makes four smaller changes (Section 1). In our measurements it saves 15 to 20% of the baseline's bytes and of its verifier's hash calls, and wallet proofs take 10 to 30% less time to make. *Variant L* also leaves about three quarters of each hash call's AND gates uncommitted (Section 2). Its wallet proofs are 28 to 32% smaller than the baseline's, but it asks more of the Fiat–Shamir heuristic.

The two interactive protocols have round-by-round soundness (Theorems A and B). From this, the baseline's Theorem 2 implies knowledge soundness in the random-oracle model against both classical and quantum adversaries, and by Lemma (new hashing) our changes to the hashing do not break it. Our assumption is that BLAKE3, keyed with public keys and with 64 bytes of output, [behaves as that oracle](../systems/hash-modes.md). At a round error of $2^{-132}$, the bounds of Theorem 2 [reach 1](../../code/recursion/pinned-folding-level/certify.out) at $2^{128.4}$ classical or $2^{64.3}$ quantum queries. A circuit that verifies a proof computes the oracle's own calls, so extraction through recursion is a further assumption, as in the baseline's Theorem 7.

Both variants inherit the baseline's statistical hiding, which holds for any hash function whenever the prover's randomness is truly uniform and fresh for each attempt. The hiding in question is witness indistinguishability in general, and zero knowledge for circuits that have a [simulation trapdoor](../../conventions.md#proofs), if its target has a preimage or the circuit asks for colliding inputs instead. The simulator holds the preimage or the inputs as advice.

The figures below come from [our prover](../../code/recursion/pinned-folding-level), with *shapes* (size parameters) whose [error is at most $2^{-132}$ per round](../../code/recursion/pinned-folding-level/certify.out). Sizes are expected lengths. Times are medians on one core of an Intel Xeon Platinum 8488C. The prover uses neither GFNI nor vector carry-less multiplication, except that the last column adds a faster polynomial transform built on the latter.

[The first table](../../code/recursion/pinned-folding-level/wallet.out) is for a wallet's proof of a payment with two inputs and two outputs. Its circuit has 2,183 hash calls if it checks two [ladder hypertree signatures](../signing/ladder-hypertree-signatures.md), and 1,334 if it checks one. These are that page's *uncoded* signatures, at 849 calls each.

| Calls proved | Variant | Proof, kB | Verifier's calls | Proving, s | With the faster transform, s |
|-|-|-|-|-|-|
| 2,183 | Baseline | 87.9 | 1,518 | 0.34 | 0.27 |
| 2,183 | F | 74.7 | 1,242 | 0.24 | 0.19 |
| 2,183 | L | 63.0 | 1,117 | 0.23 | 0.20 |
| 1,334 | Baseline | 82.5 | 1,413 | 0.20 | 0.17 |
| 1,334 | F | 67.0 | 1,128 | 0.18 | 0.14 |
| 1,334 | L, with a single level | 56.2 | 993 | 0.15 | 0.14 |

On the larger circuit, the pin accounts for about two thirds of the calls that variant F saves. A better shape, with 49 rows at the first level, already brings the baseline from 1,518 calls to 1,475. The four smaller changes bring it to 1,428, and the pin, with a shape that fits the circuit more closely, to 1,242. The pin also adds some field arithmetic, so a circuit that verifies this proof shrinks a little less than its calls do, from 307,000 committed words to 256,000. Most of the time saved comes from one of the four, [sealed leaves](#four-smaller-changes-d1-to-d4) (D2), which alone take the 49-row shape from 325 to 265 ms.

The baseline's shapes come from [a fixed list in its code](../../code/shared/blake3-proof/stamp/src/lib.rs), while we searched for the others. On the smaller circuit, variant F has room for 1,343 calls and the baseline for 1,471, although its list also has a shape for 1,343. In these two proofs, F's first level has rate 1/57 against 1/31. With true randomness, F's salts would then take 20 MB per attempt against 12 MB.

Outside a circuit, where the verifier also evaluates the matrices itself, variant L is the slowest to check: 5.9 ms on the larger circuit and 5.0 ms on the smaller, against 4.2 and 3.1 ms for the baseline and 4.1 and 3.0 ms for variant F.

[The second table](../../code/recursion/pinned-folding-level/steps.out) is for three recursive steps of [the registry design](../systems/registry-specification.md), which merges wallet proofs through a fixed table of circuits. The first step merges two proofs of its own shape. The other two make a final proof, which cannot be merged again, and the *deep* one follows one more shrinking step than the *fast* one. Each time is for that step alone. The deep steps grind more, so their times vary more.

| Step | Variant | Proof, kB | Proving, s | With the faster transform, s |
|-|-|-|-|-|
| Merge of two proofs | Baseline | 91.3 | 0.40 | 0.32 |
| | F | 74.0 | 0.32 | 0.29 |
| | L | 62.4 | 0.31 | 0.27 |
| Fast final proof | Baseline | 67.0 | 0.32 | 0.25 |
| | F | 55.0 | 0.30 | 0.23 |
| | L | 46.1 | 0.26 | 0.22 |
| Deep final proof | Baseline | 52.2 | 2.4 | 2.5 |
| | F | 42.5 | 2.1 | 1.5 |
| | L | 38.4 | 2.3 | 1.4 |

A circuit verifies that merge proof in 1,597 calls with the baseline, 1,298 with variant F and 1,150 with variant L. The smallest final proof is about twice the [17.7 kB](../../code/shared/tachyon-sizes) of the block proof in [Tachyon](../../01-tachyon.md), Zcash's proposed next protocol.

## 1. Variant F: the whole trace stays committed

We use the baseline's notation. Numbered steps, lemmas and theorems are the baseline's, unless we name another source.

A 64-bit word is an element of $`K=\mathbb F_{2^{64}}`$. Challenges come from $F=K[y]/(y^3+y+1)$, of size $q=2^{192}$. Polynomials are written in a basis $X_p=\prod_bs_b(Z)^{p_b}$, where $p_b$ are the bits of $p$, $s_0=Z$ and $`s_{b+1}=s_b^2+s_b`$. Then $X_p$ has degree $p$, and we identify a polynomial with its vector of coefficients. As usual, $\mathrm{eq}(\mathbf r,j)=\prod_b(1+r_b+j_b)$.

The levels are $0,\dots,J$. Level 0 holds the witness $W$, and in a hiding proof also a random row $G$. Steps 1 to 9 reduce the circuit to a claim about one inner product with a folded row $f_1$, which is safe to reveal. Each later level shortens that claim by *plain rounds*, which are sumcheck rounds on a product of two tables. Only hiding proofs have the steps marked (Z), and add a one-time pad to each *padded* message. Where a step excludes some values of a challenge, the verifier rejects them, and the honest attempt aborts.

Variant F makes five changes, D1 to D5. The last is the pin, and we take it first.

### The pinned last level (D5)

Read the table of level $J$ as $w$ rows $U_1,\dots,U_w$ over $K$, so that a row over $F$ counts as three. An honest $U_i$ lists the values of a polynomial $f_i$ of degree below $k$. There is one more row $U_0$, which is zero unless the proof is hiding and $J=0$. In that case the prover commits to a uniform polynomial of degree below $k+r$, where $r$ is the degree of the multipliers.

**Step P0 (the pin).** Right after the commitment, the verifier draws $\rho=r+1$ *seeds* $(y_j,a_j)\in K^2$, with no grinding. They define the multipliers $z_i$, and the prover sends the $k+r$ words of $g$:

```math
z_i=\sum_{j<\rho}y_ja_j^{i-1}X_j,\qquad g=U_0+\sum_iz_if_i.
```

For $J>0$, this exchange replaces the out-of-domain sample of step 10, and $g$ carries the nonce for the queries to level $J-1$. For $J=0$, the challenge that ends step 0, or opens step 1′, is drawn only after $g$ is sent. The rows are then folded as in the baseline. That leaves one row $V$, whose entries the verifier can compute from opened leaves. The claim is that $V$ lists the values of some $`f\in F[Z]_{<k}`$ with $\langle f,\mathbf A\rangle=c$, for public $\mathbf A$ and $c$.

The prover could now send $f$, in $3k$ words. We would rather fold $f$ further and send something much shorter. But those folds mix the coefficients within a row, and a query shows only one value of the row. How can the verifier follow?

It can multiply. Put $Y=Z^2+Z$ and write $`f=f_{(0)}(Y)+Zf_{(1)}(Y)`$. Our basis has $`X_{2a+j}=Z^jX_a(Y)`$ for $j=0,1$, so $`f_{(0)}`$ and $`f_{(1)}`$ hold the even and odd coefficients of $f$, which are the two halves that a plain round folds together. Since $Z^2=Z+Y$,

```math
\big(1+(1+r_0)Z\big)\,f=\big(\text{a polynomial in }Y\big)+Z\,\big((1+r_0)f_{(0)}(Y)+r_0f_{(1)}(Y)\big).
```

The coefficient of $Z$ is exactly the fold of $f$ under the challenge $r_0$. So the product contains the folded polynomial, and the product's value at a point follows from the value of $f$ there. The product is as long as $f$, but the verifier needs the fold at only one random point $Y=\zeta$. So the prover writes each coefficient in the basis $1,\zeta,\zeta^2$, and replaces $\zeta$ by $Y$. This changes nothing at $Y=\zeta$. It raises the degree slightly, and turns a polynomial over $F$ into one over $K$, at one word per coefficient instead of three.

In general we fold $\mathrm{mm}$ times, where $\mu=2^{\mathrm{mm}}$ divides $k$. With $`Y=s_{\mathrm{mm}}(Z)`$, the basis has $`X_{a\mu+j}=X_jX_a(Y)`$ for $`j<\mu`$. So every polynomial is uniquely $`p=\sum_{j<\mu}X_jp_{(j)}(Y)`$, where the *component* $`p_{(j)}`$ holds the coefficients whose index is $j$ modulo $\mu$. Let $`\Lambda(p)=p_{(\mu-1)}(\zeta)`$ be the top component at $\zeta$. For $p_0,p_1,p_2\in K[Z]$, let

```math
[p_0+p_1\zeta+p_2\zeta^2]=p_0+p_1Y+p_2Y^2.
```

This map is $K[Z]$-linear, and $\Lambda([p])=\Lambda(p)$. At a point $x\in K$ the polynomial $[p]$ has the value $\pi_x(p(x))$, where $\pi_x:F\to K$ is the $K$-linear map that takes $1,\zeta,\zeta^2$ to $1,Y(x),Y(x)^2$.

**Step P1 (the second polynomial).** Run $\mathrm{mm}$ plain rounds over $j$, the low bits of the index, with challenges $r_b\ne1$. They fold $f$ to $`h=\sum_j\mathrm{eq}(\mathbf r,j)f_{(j)}`$, and the claim to $\langle h,\mathbf A'\rangle=c$. The prover sends $h$, as $k/\mu$ elements of $F$. The verifier draws $\zeta\in F$ and rejects if its $y^2$ coordinate is zero, which ensures that $1,\zeta,\zeta^2$ is a basis. The prover sends a nonce and the $k+3\mu-1$ words of

```math
g_2=[\hat uf],\qquad\text{where }\hat u=\prod_{b<\mathrm{mm}}\Big(\frac1{1+r_b}+s_b(Z)\Big).
```

The verifier checks that $\prod_b(1+r_b)\cdot\Lambda(g_2)=h(\zeta)$. As in the baseline, it then draws $g_J$ grinding bits, which must be zero, a point $x_s$ in each of $t$ equal parts of the domain, and $\gamma\in F$.

**Step P2 (the queries).** The verifier opens the leaves at $x_1,\dots,x_t$. It needs two equations to hold at each:

```math
g(x)=U_0[x]+\sum_iz_i(x)U_i[x],\qquad g_2(x)=\pi_x\big(V[x]\,\hat u(x)\big).\tag{1}
```

Let $e_s$ be the right side of the second equation at $x_s$. A circuit gets the three coordinates of $`V[x_s]\,\hat u(x_s)`$ as hints and checks them with one gate. They are unique, since $1,\zeta,\zeta^2$ is a basis. To avoid evaluating two long polynomials at every query, the verifier batches these equations with the claim on $h$:

```math
c+\sum_s\gamma^s\big(U_0[x_s]+ye_s\big)=\langle h,\mathbf A'\rangle+\sum_s\gamma^s\Big((g+yg_2)(x_s)+\sum_iz_i(x_s)U_i[x_s]\Big).\tag{2}
```

This is proved by plain rounds, with nonzero challenges. The first $\lceil\log_2w\rceil$ run over $i$. With challenges $`r'_b`$, they turn the coefficients $y_ja_j^{i-1}$ into $`C_j=y_j\prod_b(1+r'_b+r'_ba_j^{2^b})`$, and scale the terms without $i$ by $`\prod_br'_b`$. The remaining rounds run over the coefficients of $h$, and of the components of $g$, $g_2$ and $\sum_jC_jX_j$. The verifier holds all of these, and evaluates the end point itself.

### Soundness of the pinned level

*Round-by-round knowledge soundness* means that each round has a small set of bad challenges, and an accepted transcript that avoids them all yields a witness. The proof of the baseline's Theorem 1 follows a list of at most $L_l$ candidates for the table of level $l$, and calls a candidate *live* if it satisfies the running claim. It also allows for $`B'_l`$ challenges at which a fold creates a new candidate. A pinned level has at most one candidate, and no such term.

**Theorem A (the pinned level).** Choose a threshold $A$ with $k+3r+1\le A\le n$, and put $`\Theta=\max(A,\,k+3\mu-1+r)-1`$. Let the levels below $J$ meet the hypotheses of Theorem 1. Then the protocol with level $J$ pinned is round-by-round knowledge sound. Its new rounds have the errors in the table. Every other round has the error given by Theorem 1, read with $L_J=1$ and $`B'_J=0`$.

| Challenge | Error |
|-|-|
| The seeds | $\varepsilon_1=(w/2^{64})^\rho\binom n{k+2r+1}\big/\binom{A-\rho}{k+r}$ |
| Each plain round of P1 and P2 | $2/q$ |
| $\zeta$ | $(r+k/\mu)\big/\big(q(1-2^{-64})\big)$ |
| The queries and $\gamma$ | $2^{-g_J}\big((\Theta/n)^t+t/q\big)$ |

Our example has $w=48$, $\rho=43$, $A=351$ and $\mu=16$, so $\Theta=350$. [We compute](../../code/recursion/pinned-folding-level) an error of $2^{-140.4}$ for the seeds, and $2^{-132.8}$ for 17 queries with 20 grinding bits.

*Proof.* Theorem 1 of [the seeded pin](../short-proofs/seeded-polynomial-pin.md), applied with our $A$ as its threshold $`A^*`$, asks for $A\ge\max(k+2r+1,k+3r)$ and gives the error $\varepsilon_1$. It allows any word $U_0$ with the multiplier 1, and pins $U_1,\dots,U_w$ whatever $U_0$ is. That is all we need: $U_0$ enters no fold and no claim, and the verifier reads it only to test $g$. The theorem builds its multipliers from monomials $Z^j$. Its proof uses only that they are a basis of the polynomials of degree below $\rho$. For any row $U$, the rows $X_jU$ differ from the rows $Z^jU$ by a fixed invertible matrix, so its Lemma 3 applies unchanged.

Once $g$ is sent, let $S$ be the set of points that satisfy the first equation of (1). If $`\lvert S\rvert<A`$, we need only wait for the queries. Otherwise, unless the seeds are bad, that theorem gives unique fractions $P_i/D$ over $K$, with $\deg D\le r$, $`\deg P_i<k+r`$ and $DU_i=P_i$ on $S$.

*The folds.* If all the fractions are polynomials of degree below $k$, run the proof of the baseline's Theorem 1 with them as the only candidate. For $J>0$, it takes the place of the candidate that the out-of-domain sample would have selected. If they are not, there is no candidate, and the rounds before the folds of this level need no bad challenges. Consider the fractions modulo $`F[Z]_{<k}`$. Since $1,y,y^2$ are independent over $K(Z)$, some row over $F$ is nonzero in this quotient. A fold, including the one by $\lambda_3$, makes all rows zero there for at most one challenge.

Either way, the folds end with a fraction $N/D$, where $`N\in F[Z]_{<k+r}`$ and $DV=N$ on $S$. A live candidate leads back to a witness: the extractor computes $S$, solves for $D$ and the $P_i$, and continues through the earlier levels as in the baseline. So suppose that $N/D$ is not a polynomial of degree below $k$ that satisfies the claim.

*Step P1.* We follow Theorem 2 of the seeded pin, with $Y$ in place of $Z^\mu$. The small case above gives

```math
\prod_b(1+r_b)\cdot\Lambda(\hat up)=\sum_j\mathrm{eq}(\mathbf r,j)\,p_{(j)}(\zeta).\tag{3}
```

Indeed, the top component is found by taking the coefficient of $s_0$ over $F[s_1]$, then its coefficient of $s_1$ over $F[s_2]$, and so on. At stage $b$, the factor $1+(1+r_b)s_b$ folds once, and the later factors are scalars.

Let $\bar D(Y)=DD'$ be the norm of $D$ from $K(Z)$ to $K(Y)$, which has degree at most $r$ in $Y$. The components of $N/D$ are $`(D'N)_{(j)}/\bar D`$, with numerators of degree below $r+k/\mu$. The fraction is a polynomial of degree below $k$ exactly when all its components are polynomials of degree below $k/\mu$. So, as with the folds, each plain round has at most two bad challenges. Outside them, the rounds end with a fraction $M/\bar D$ that is no such polynomial, or violates the claim.

Hence either the prover's $h$ violates the claim, or $\bar Dh+M\ne0$. In the second case, call its roots bad for $\zeta$; there are fewer than $r+k/\mu$. Now consider $\Delta=Dg_2+[\hat uN]$, which has degree below $k+3\mu-1+r$. If $\Delta$ were zero, multiplying by $D'$ would give $\bar D(Y)g_2=[\hat uD'N]$. Applying $\Lambda$, with (3) and the verifier's check, would give $\bar D(\zeta)h(\zeta)=M(\zeta)$, so $\zeta$ would be bad. Thus $\Delta\ne0$, and it vanishes at every point of $S$ that satisfies the second equation of (1).

*Step P2.* In all cases, either the claim on $h$ is false, or at most $\Theta$ points satisfy both equations. By the baseline's Lemma 3, the queries all land on those points with probability at most $(\Theta/n)^t$. At any other point the two errors lie in $K$, so they cannot cancel when the second is multiplied by $y$. The error of (2) is then a nonzero polynomial in $\gamma$, of degree at most $t$. Every term of (2) is a sum of products of two multilinear tables, fixed by the commitments and the transcript, so Lemma 5(b) covers the last rounds. ∎

In the baseline's Theorem 2, all the seeds count as one oracle answer.

**Hiding.** When $J>0$, all that the pin adds is determined by $f_1$ and the challenges, and hence reveals nothing new. When $J=0$, though, the polynomial $g$ is a combination of rows of the witness proper. The row $U_0$ is uniform and appears nowhere else, which makes $g$ uniform. Once $g$ is known, the opened entries of $U_0$ follow from the first equation of (1). The messages $h$ and $g_2$ depend only on $f=f_1$. Level 0 is now opened at the pinned queries, so the shape needs $t\le64$, as in the baseline, and each leaf's digest covers $U_0[x]$ along with the rest of the symbol. With coset-coded leaves this uses up one more word of $a$. The chain rule of Theorem 4 asks only that each single symbol be uniform over the prover's randomness, before anything is sent. That still holds, because $U_0$ is independent of the other rows and its constant coefficient is uniform. It does no harm that $g$ later ties $U_0$ to those rows: in the ideal attempt the digests are independent of all the rows, and $g$ is one more message in Lemma 8.

### Four smaller changes (D1 to D4)

**D1 (whole output blocks).** A BLAKE3 compression can give 64 bytes of output, and the baseline reads only the first 32. If $`v_{\mathrm{lo}},v_{\mathrm{hi}}`$ are the halves of the final state, the other 32 are $`v_{\mathrm{hi}}+\mathrm{key}`$. We put them in $\mathrm{cur}$, the four words that a call's trace already has for a child on a Merkle path. This takes 256 constraints, which force $`\mathrm{cur}=v_{\mathrm{hi}}+\mathrm{key}`$ when the call's control bit 63 is set. The circuit wires that bit like the other control bits (duty B1 of the baseline), and sets it in every call whose upper half it reads. A call that derives challenges selects no child, and then gives eight words instead of four. These calls are still output blocks $1,2,\dots$ on the round's last input, which is BLAKE3's ordinary extended output.

**D2 (sealed leaves).** A Merkle digest must not leak the leaf $u[x]$ behind it. The baseline's *coset-coded* leaf mixes a salt $s_x\in K^8$ into every word, and hashes $`(s_x,\,u[x]+T_as_x)`$, where $T_a$ is a random Hankel matrix. It is cheaper to hash first, and mix the salt into the four words of the digest. Let $d_x$ be the unsalted hash chain over $u[x]$. The prover sends a uniform key $(a,b)\in K^{11}\times K^4$ with the root, and one more keyed BLAKE3 call $\mathsf h$, the *seal*, gives the leaf's digest:

```math
d'_x=\mathsf h(d_x+b+T_as_x,\ s_x).
```

The baseline meets its Rule Z in the same way. At its main shape an opened leaf takes seven calls in either form, and the key shrinks from 59 words to 15, which saves the verifier five calls.

*Hiding.* For each single $x$ and any $u$, the pair $(a,\,d_x+b)$ is uniform on $K^{11}\times K^4$. So Lemma 9 applies, with data in $K^4$ and salts in $K^8$. Given $(a,b,u)$ the seals are independent, so the chain rule of Theorem 4 has one term per leaf, which we average over $(a,b)$. This gives the same bound on the divergence, $\kappa=n_02^{-256}$ for $n_0$ leaves, for every hash function. It no longer needs $u[x]$ to be uniform.

*Binding.* The extractor of Theorem 2 reads $(a,b)$ from the first message, and then reads $d_x$ off the seal's input. Lemma 6 counts the digests that would let a new call change a transcript that has already been read. Take a new call that ends a leaf's chain, so that its tweak fixes the position $x$. With no collision, a recorded call that ends the first message leads to one key $(a,b)$ and, through its root, to at most one seal at $x$. So it gives at most one such digest. Those calls have a different *tweak* (the label of a call's place in the proof) from the new one. So the count is still at most the number of recorded calls.

Simulation extractability (Theorem 6) needs a new argument, which Section 3 gives.

**D3 (no rounds over bits).** Step 5 runs eight sumcheck rounds over the words of a call's trace, and six over the bits of a word. But step 7 sends a value $`\mathbf s'_i`$ for each of the 64 bit positions anyway, so we can stop after eight. If $r'$ holds their challenges, put $\mathbf e_i=\widetilde{\mathbf M}(r',i)$. Step 6 sends $`\mathsf m_3=\langle\mathbf e,\pi\rangle+W[0,p^*]`$ with this $\mathbf e$. The matrix evaluation that a circuit takes as a hint becomes $v_1=\langle\mathbf e,\mathbf s'\rangle$. The abort rule no longer tests it, and so still reads only the challenges. The first equation of step 7 becomes

```math
v_1+\lambda_2(\mathsf m_3+W[0,p^*])=c.
```

In the proof of Theorem 1, a candidate is live after $\lambda_2$ if this holds with its own value $\mathbf s+\lambda_2\pi$ for $\mathbf s'$. After $(\sigma,\sigma')$, the error gains the constant $\langle\mathbf e,\mathbf s'+\mathbf s+\lambda_2\pi\rangle$. This is zero if $\mathbf s'$ is true, and otherwise the error is a nonconstant polynomial, as before. In Theorem 3, the folded weight at $`p^*`$ becomes $\lambda_2$ times the weight of row 0, which is still nonzero. Lemma (8-round hiding), in Section C.2 of [the sealed-cell design](../systems/sealed-cell-design.md), writes this out. In Lemma 10, which accumulates the hinted claims, the column vector is $\mathrm{eq}(r',\cdot)\otimes\mathbf s'$, and the inner proof's transcript has already absorbed $\mathbf s'$.

**D4 (top nodes in the chain).** Each of a level's $t$ queries has its own Merkle tree, and the roots are absorbed two to a call. If a tree's top node has only two children $L_j,R_j$, a third of that call's input is unused, and it can carry the chain instead. Put $`\mathrm{chain}_j=\mathsf h(\mathrm{chain}_{j-1},\,L_j\Vert R_j)`$, starting from the zero key, with a separate tweak for each $j$. The last value is the level's root, which the transcript absorbs, and we save $t/2$ calls. A level whose top nodes have three children keeps the baseline's chain.

### Fiat–Shamir with the new hashing

D1, D2 and D4 change only how the protocol is hashed. The baseline's Theorem 2 survives them with the same constants.

**Lemma (new hashing).** Let the oracle answer an input $(t,k,m)$ with one *bundle*, which has a 64-byte block for each squeeze counter, and let the *digest* be the first 32 bytes of block 0. Let each round read its challenges from distinct words of one bundle. Then the baseline's Lemma 6 and Theorem 2 hold for variants F and L, with D1, D2 and D4, where $\varepsilon$ is the largest round error.

*Proof.* First we fix how a prefix is read. Under D4, call $j$ of a level's chain has three slots. Its key names the tweak of call $j-1$, or nothing if $j=1$. The other two name the tweaks of the two subtrees below the top of stratum $j$, which differ because a node's tweak holds its height and index. No other slot names any of these tweaks, and the last call of the chain is named by the transcript call that absorbs the root. Rank a level's nodes by height, then its chain in order, and then that transcript call. So Rule T holds. We count calls $t,t-1,\dots,j$ of the chain as the start of the path to a leaf of stratum $j$, and read a leaf as zero if its path is incomplete. At level 0 of a hiding shape, the step from a seal to $d_x$ is read as in D2. No slot holds any part of a bundle but the digest.

The proof of Lemma 6 uses two facts about a new answer. Its digest equals a given value with probability $2^{-256}$, and its challenge lies in a given set with probability equal to that set's density. Both hold for a uniform bundle, and the proof only adds the two probabilities. It remains to count the digests that disturb an old entry. For a new call that does not end the chain of a sealed leaf, Rule T gives one for each old entry, as before, and D2 gives the same count for the other calls.

In the proof of Theorem 2, the verifier opens a leaf in every stratum. So it holds every $L_j$ and $R_j$, makes all $t$ calls of the chain, and compares the last digest with the root that the transcript absorbed. With no collision, the entries that we read from that root are the verifier's own calls, down to each opened leaf. The rest of the classical proof is unchanged. A quantum query for one block, or for half of one, costs one query to the bundle, with the other output registers in uniform superposition. The two results of Don, Fehr, Majenz and Schaffner use only the probabilities of Lemma 6 and that the range has at least $2^{256}$ elements. ∎

A 64-byte output shows more of BLAKE3's cipher $E$. As [Gunsing](https://eprint.iacr.org/2022/283) points out, whoever knows a call's key and message can recover the cipher's whole output, and so run that call backward. Against classical attackers this does not help, if the cipher is ideal. A call starts from the state $k\Vert\mathrm{IV}\Vert\text{counter}\Vert\text{length}\Vert\text{flags}$, and the 64-bit counter holds the tweak with its squeeze counter. The format fixes 198 of the 512 bits: 128 of IV, 64 of length and flags, and the top six of the counter. Call a state *well formed* if it has these bits, as the start state of every call of the proof does.

**Lemma (ideal cipher).** Let $E$ be an ideal cipher, let the circuits' matrices be fixed before it, and let a bundle have at most $c$ blocks. Let a classical attacker query $E$ in both directions, and let $Q\le2^{511}/c$ count its queries and the verifier's calls. Then extraction fails with probability at most

```math
Q\varepsilon+Q^2/2^{257}+Q/2^{197}+(cQ)^2/2^{513}.
```

*Proof.* We turn the attacker into one against the oracle, by simulating $E$. For a fixed key $k$, the map from the cipher's output $`(v_{\mathrm{lo}},v_{\mathrm{hi}})`$ to the block $`(v_{\mathrm{lo}}+v_{\mathrm{hi}},\,v_{\mathrm{hi}}+k)`$ is a bijection. On a new forward query at a well-formed state, the simulator asks the oracle for the bundle, inverts this map on each block, and so defines $E_m$ at the states of all the squeeze counters. It fails if a value repeats one that $E_m$ already has. It answers any other new query, forward or backward, uniformly among the unused values, and fails if a backward query returns a well-formed state. The verifier's calls are forward queries of the first kind.

An ideal cipher can be sampled in the same order, and the two runs can be coupled until the simulator fails. At most $cQ$ points are defined, so a repeat has probability at most $(cQ)^2/2^{513}$. Each backward query returns one of at most $2^{314}$ well-formed states, out of at least $2^{511}$ unused ones. Until a failure, each call of the proof has the oracle's answer, and the simulator has made at most $Q$ queries. So Lemma (new hashing) gives the first two terms. ∎

For quantum attackers, and for the real cipher, the 64-byte oracle is [the assumption on keyed modes](../systems/hash-modes.md).

## 2. Variant L: commit to every fourth carry

Most of the witness records additions. A BLAKE3 compression has 56 quarter-rounds on 32-bit words, each with six additions modulo $2^{32}$, some XORs, and right rotations by 16, 12, 8 and 7, in that order. Over $\mathbb F_2$, only the carries are not linear:

```math
c_{i+1}=(x_i+c_i)(y_i+c_i)+c_i.
```

Suppose that we commit only to $`c_4,c_8,\dots,c_{28}`$. From $c_4$, three layers of AND gates give $c_5$, $c_6$ and $c_7$, and a fourth checks $c_8$. One might expect this depth to build up from one addition to the next, but it does not. Bit $i$ of a sum is ready after $i\bmod4$ layers, which is just when the next addition needs it. Rotations by 16, 12 and 8 keep $i\bmod4$. A rotation by 7 moves three bits in four to places where they are a layer early. The fourth would be late, so we commit to it too.

So four layers check a whole compression, from 2,768 committed *advice* bits, where the compression has 10,416 AND gates. A call's trace, its *block*, also keeps the baseline's 27 input, output and adder words and has some auxiliary words. In [our prover's shapes](../../code/recursion/pinned-folding-level/shapes.txt) it takes 73 or 74 words in a wallet proof, against the baseline's 193, and 88 in the recursive steps, against 208.

### The layered block

Let $S_0$ be the committed bits of a block, or zero for a block in the zone of a hiding shape, as with the baseline's $`\mathbf z_{\mathrm{blk}}`$. Three layers of uncommitted wires are defined by matrices over $\mathbb F_2$, with $\circ$ the entrywise product:

```math
N_m=\mathsf A_mS_{m-1}\circ\mathsf B_mS_{m-1},\qquad S_m=(S_{m-1},N_m),\qquad m=1,2,3.
```

The constraints are $\mathsf A_4S_3\circ\mathsf B_4S_3=\mathsf C_0S_3$ and $\mathsf C_1S_3=0$, where each matrix has $2^{12}$ rows. They are homogeneous, so a block with $S_0=0$ has all its wires zero and satisfies them. A *form* is an $\mathbb F_2$-linear form. The bits of the start state and the message are forms in $S_0$. Each is zero or a bit of the block's input, tweak or control words, and BLAKE3's constants enter as multiples of the block's constant bit.

Write an addition $z=x+y$ as $c_0=0$, $a_i=x_i+c_i$, $b_i=y_i+c_i$ and $z_i=a_i+y_i$. For $`i<31`$ with $`l=i\bmod4<3`$, the product $a_ib_i$ is a wire of $`N_{l+1}`$, and $`c_{i+1}`$ is defined as $a_ib_i+c_i$. The block has exactly these constraints:

- *Closing constraints.* For $`i<31`$ with $i\bmod4=3$, the carry $`c_{i+1}`$ is an advice bit, and $`a_ib_i=c_i+c_{i+1}`$.
- *Rotation constraints.* After each rotation by 7 but the last four, bits $0,4,\dots,28$ of the result are replaced by advice bits, each equated with the bit that it replaces.
- *Output constraints.* The four output words are $`\mathrm{out}=v_{\mathrm{lo}}+v_{\mathrm{hi}}`$. As in D1, control bit 63 times each bit of $`\mathrm{cur}+v_{\mathrm{hi}}+\mathrm{key}`$ is zero.
- *Kept constraints.* Those of the baseline that read only its 27 words stay as they are. The lemma holds whatever they say.

The linear constraints go in $\mathsf C_1$. The *run* of a block is the evaluation of the 56 quarter-rounds on its start state and message. These are BLAKE3's rounds if the constant bit is 1, which the circuit must enforce (duty B1 of the baseline).

**Lemma (layered block).** (i) The operands of each wire of $N_m$ are forms in $`S_{m-1}`$, and all constraints read forms in $S_3$. (ii) The closing and rotation constraints hold if and only if every advice bit has its value in the run. Every wire then has its value in the run too. So the block is satisfied if and only if the advice is that of the run, the output constraints hold for the run's final state, and the kept constraints hold. (iii) There are 2,768 advice bits, 2,688 wires in each of $N_1,N_2,N_3$, 2,352 closing constraints and 416 rotation constraints.

*Proof.* (i) Call a word *graded* if each bit $i$ is a form in $`S_{i\bmod4}`$, and note that $S_0\subset S_1\subset S_2\subset S_3$. The start and message words are graded. XOR keeps the grading, and so do rotations by 16, 12 and 8. In an addition of graded words, $c_i$ is zero or advice if $4\mid i$. For $`l=i\bmod4<3`$, the operands $a_i,b_i$ are forms in $S_l$, so $`c_{i+1}`$ is a form in $`S_{l+1}`$. Hence the sum is graded. A rotation by 7 puts a form in $`S_{(i+3)\bmod4}`$ at place $i$. That index is below $i\bmod4$ unless $4\mid i$, where advice stands. The last four rotations by 7 end the last four quarter-rounds, which act on disjoint words, so only the output constraints read their results.

(ii) The expression $(x+c)(y+c)+c$ is the majority of $x,y,c$. Order the wires and advice bits by operation, and within an addition by $i$. Each wire is defined as a gate on earlier bits, and each advice bit has one constraint that equates it with such a gate. So the run satisfies all these constraints, and the first advice bit that differs from the run breaks its own.

(iii) There are $6\cdot56=336$ additions. Among $0\le i\le30$, the residues 0, 1 and 2 occur eight times each, and 3 occurs seven times. So a layer has $336\cdot8$ wires, and $336\cdot7$ carries are advice. Each of 52 rotations takes eight more advice bits. ∎

Any period $P$ that divides 32 can replace 4. Take as advice the carries $c_i$ with $P\mid i$ and $`0<i<32`$. After each rotation by $r$, other than the last four by 7, also take the bits $i$ with $(i+r)\bmod P>i\bmod P$. The same proof gives $P$ layers. For $P=8$ there are $336\cdot3+56\cdot16+52\cdot4=2{,}112$ advice bits. [A script](../../code/recursion/pinned-folding-level) follows the depth of every bit for both periods.

### Proving the layers

A claim about uncommitted wires is reduced, one layer at a time, to a claim about committed bits, as in the protocol of [Goldwasser, Kalai and Rothblum](https://doi.org/10.1145/1374376.1374396) (STOC 2008). There are $2^{\mathrm{nb}}$ blocks, and a word's index within its block now has 7 bits. The rows of level 0 are named by $k_0\le9$ consecutive bits of the index (word, block). The field constraints that connect blocks, in $\mathrm{Ln}$ *lanes* and one dot-product lane, have $2^{\mathrm{nb}+3}$ entries per lane. After the commitment of step 0, these three steps replace steps 1 to 9.

**Step 1′ (the constraints).** Put $\mathsf C=\mathsf C_0+y\mathsf C_1$, so that one equation over $F$ carries both kinds of constraint. In this step $\rho$ and $\mu$ are challenges, as in the baseline. The verifier draws $\rho$, and sets $r_b=\rho^{2^b}$ for $`b<\mathrm{nb}+6`$, followed by the six fixed values of step 0, and $\mu=\rho^{2^{\mathrm{nb}+6}}$. From $c=0$, run $\mathrm{nb}+12$ rounds as in step 2, over the blocks in a fixed order and then over the gates. The lanes use the first $\mathrm{nb}+3$ variables, and the index within a dot product uses the last three. Steps 3 and 4 follow unchanged. If the rounds end at $x$ for the blocks and $\xi_4$ for the gates, the claim is

```math
\sum_{\mathrm{blk}}\mathrm{eq}(x,\mathrm{blk})\,\langle\omega,S_3(\mathrm{blk})\rangle+\mathrm{rest}=c,\qquad\omega=(\alpha\mathsf A_4+\alpha^2\mathsf B_4+\mathsf C)^{\mathsf T}\mathrm{eq}(\xi_4,\cdot).
```

Here $\mathrm{rest}$ collects the terms that are already linear in committed words.

**Step 2′ (the layers).** For $m=3,2,1$, split $\omega$ into its weights $\omega'$ on $`S_{m-1}`$ and $\omega_m$ on $N_m$. With $`a=\mathsf A_mS_{m-1}`$ and $`b=\mathsf B_mS_{m-1}`$, every block has

```math
\langle\omega,S_m\rangle=\sum_j\omega_m[j]\,a[j]\,b[j]+\langle\omega',S_{m-1}\rangle.\tag{4}
```

Run $\mathrm{nb}$ rounds over the blocks as in step 2, with the previous $x$ as $r$, to get a new $x$. Then run 12 cubic rounds over $j$. In each, the prover sends the coefficients $(h_0,h_2,h_3)$, padded, and a challenge $\xi$ sets $c$ to $h_0+\xi c+(\xi+\xi^2)h_2+(\xi+\xi^3)h_3$. Let $\xi_m$ be the vector of these challenges, $\sigma_m$ their product, and $\nu_m=\widetilde\omega_m(\xi_m)$. From here $a$ and $b$ are the values of the extensions at $(x,\xi_m)$.

The layer ends like steps 3 and 4. (Z) With pads $\dot a,\dot b$, the prover sends $\mathsf m_1=\nu_m(a\dot b+b\dot a)$ and $\mathsf m_2=\nu_m\dot a\dot b$, padded, and gets a challenge $\lambda$; without hiding, $\lambda=0$. It sends $\hat a=a+\lambda\dot a$ and $\hat b=b+\lambda\dot b$, and gets a challenge $\alpha$. Then $\mathrm{rest}$ is scaled by $\sigma_m$ and gains the terms in $\dot a,\dot b$, while

```math
c\gets c+\lambda\mathsf m_1+\lambda^2\mathsf m_2+\nu_m\hat a\hat b+\alpha\hat a+\alpha^2\hat b,\qquad\omega\gets\sigma_m\omega'+(\alpha\mathsf A_m+\alpha^2\mathsf B_m)^{\mathsf T}\mathrm{eq}(\xi_m,\cdot).
```

**Step 3′ (the committed bits).** Run seven rounds of step 5 over the words, and then steps 6 to 9, in the form of D3 and without the term at $`p^*`$.

The verifier never needs $\nu_m$ alone. Later updates of $c$ only scale the three terms $\nu_m\hat a\hat b$, so they join $\langle\mathbf e,\mathbf s'\rangle$ in a single hint $v_1$. This is a sum of ten matrix evaluations, one for each layer $m\le4$ and each of the parts $`S_0,N_1,\dots,N_{m-1}`$ that it reads. The row point of a term is $\xi_m$. Its column vector is $`\mathrm{eq}(\xi_{m'},\cdot)`$ on $`N_{m'}`$, or $\mathrm{eq}(r',\cdot)\otimes\mathbf s'$ on $S_0$, and its factor is a product of values that the verifier holds.

Lemma 10 accumulates claims $\mathbf u_j^{\mathsf T}M\mathbf v_j=y_j$ by one sumcheck of the stacked matrix $M$ against $\sum_j\nu^j\mathbf u_j\otimes\mathbf v_j$. Its proof uses only that each claim is linear in $M$, and that the round polynomials have degree 2. Both hold if a claim has a sum of products $\mathbf u\otimes\mathbf v$ in place of one, all under the same $\nu^j$. So the errors are unchanged, and the output is again one evaluation of $\widetilde M$. For this claim the circuit evaluates four row vectors and four column vectors at the end point, and adds ten products.

**Theorem B (soundness of the layers).** The rounds of steps 1′ and 2′ have the following errors, in units of $L_0/q$: $(\mathrm{Ln}+2)2^{\mathrm{nb}+6}$ for $\rho$; 2 for each round as in step 2; 3 for each cubic round; 2 for each $\lambda$; and $`3\,\mathrm{Ln}+5`$ for $\alpha$ in step 1′, or 2 in step 2′. Other rounds are as in variant F.

*Proof.* A candidate for $W$ determines $S_0$ in every block, and hence every $N_m$. Call it live if the running claim holds, with the true $\nu_m$. The error of a bit constraint is $e_0+ye_1$ for bits $e_0,e_1$. The six fixed values weight 64 such errors by the basis elements $X^i$ of $K$, up to a common nonzero factor. The $X^i$ and $yX^i$ are independent over $\mathbb F_2$, so the errors cannot cancel, and $\rho$ is treated as in Theorem 1. Lemma 5(a) covers the rounds as in step 2, where a table that ignores a variable sums to itself. Equation (4) is an identity, so it costs nothing. In the cubic rounds we place $\langle\omega',S_{m-1}\rangle+\mathrm{rest}$ at the index $j$ whose bits are all 1. It then adds only to the unsent coefficient $h_1$, and ends with the factor $\sigma_m$. A cubic $h$ has $h(0)+h(1)=h_1+h_2+h_3$, so under a false claim the prover's cubic differs from the true one. Each layer ends as steps 3 and 4 do, with $\nu_m$ in place of the power of $\mu$. ∎

Lemma (new hashing) compiles this as it does variant F. Replacing the random oracle by a concrete hash needs more care. [Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118) prove false statements in a layered protocol, with a circuit that computes its own Fiat–Shamir challenge in uncommitted layers. In variant L, the inputs, tweak and outputs of every hash call are committed, and every uncommitted wire reads one block, whose constraints have depth 4 and degree at most 16. Section 5 of their paper suggests this countermeasure, reducing the depth by committing to some intermediate values, and leaves its security open. That it is enough is a heuristic, and a stronger one than the baseline and variant F need.

### Hiding the layers

The baseline hides its messages with a *zone* of random words in the witness, and with up to 159 pads from the row $G$. The layers need more, and we take most of them from the witness instead.

A hiding shape of variant L has $k_0\ge6$ and sealed leaves, and commits to at least words 0 to 71 of every block. Its rows are named by the top $k_0$ bits of the word index or, if $k_0>7$, by all seven and the low $k_0-7$ bits of the block number. Its zone is the first $64\cdot2^{\max(0,k_0-7)}$ blocks, whose committed words are uniform. As in the baseline, the bit constraints read these blocks as zero, and the field constraints and public words avoid them. The zone has five parts. No word is in two of them, and $\mathcal Q$ and $\mathcal P$ are whole columns, which limits the number $t_0$ of openings at level 0.

- $\mathcal Q$, the first $t_0$ columns of the table, hides the openings.
- $\mathcal P$ is a set of $2k_0$ columns. The entries of $G$ there are the pads of step 8.
- The *mask* is 8 aligned blocks, and hides $\mathbf s'$. A word's mask weight is $\mathrm{eq}$ of its index in the block and of the low three bits of its block number, at the matching coordinates of $\mathbf u$. So the mask contains a subcube with nine variables. No other word of the zone contributes to $\mathbf s'$.
- *Cells* supply the pads from step 1′ to step 6. Pad $p$ is $W[c_0]+yW[c_1]+y^2W[c_2]$, where $c_0,c_1,c_2$ are word $p\bmod64$ of three blocks, and no cell serves two pads. Their weights join the weights $\mathbf A$ on the witness.
- The *star words* are those of words 64 to 71 that lie in the first column with cells. They have weight zero, and do the job of $`p^*`$.

The prover aborts unless the challenges are *good*, which now means five things. No challenge takes an excluded value, and $\rho$, $\lambda_2$, $\lambda_3$ and each $\lambda$ of steps 1′ and 2′ are nonzero. The mask weights span $F$ over $\mathbb F_2$. The weights of the committed rows span $F$ over $K$, and so do the row weights of the star words alone. Last, the folded weight $\mathbf A'$ is nonzero at the star words' column. These tests read only the challenges. The rest of the baseline's abort rule stays, so the prover also refuses an invalid witness and verifies its own output before release.

Lemma 7 covers the tests that the baseline also makes. The four $\lambda$ add $4/q$. The star words' column holds the cell $c_0$ of pad 0, which pads the first coefficient sent in step 1′. Its weight is $r_b+x_b$ for that round, times the 36 challenges of the cubic rounds and the seven of step 3′, so it vanishes with probability at most $44/q$. Otherwise $\mathbf A'$ at that column is a nonzero multilinear polynomial in the $k_0\le9$ challenges of step 8, which adds $9/q$. The star words' span fails more often, with probability at most about $2^{-127}$. The worst case is $k_0=6$, with only four star words. Up to a common factor, their row weights depend on two challenges, and span $F$ unless one of the two lies in $K$, as in the proof of Lemma 7. For $k_0>6$ they depend on three or more, and two would have to lie in $K$.

**Theorem C (hiding for variant L).** The baseline's Theorem 3 holds for these shapes. For fixed good challenges and a valid witness, the joint distribution of the messages through step 9, $g$, $f_1$ and the openings of level 0 depends only on the circuit, the statement and the challenges. Namely, the messages other than $e_0$, the vector $f_1$, the opened entries of the rows of $W$ and, for $J=0$, $g$ are jointly uniform, and the verifier's equations give the rest. So an efficient simulator samples it.

*Proof.* As in Theorem 3, we list the outputs so that each is made uniform by its own randomness, and does not depend on randomness later in the list. By the *witness* we mean the words off the zone. The tables $S_m$, the lanes and the slices $\mathbf s$ are functions of the witness alone, because $S_0$ is zero on the zone.

1. The mask makes $\mathbf s'=\mathbf s+\lambda_2\pi$ uniform.
2. Each $\hat a$ and $\hat b$ has its own pad, $\dot a$ or $\dot b$, whose factor $\lambda$ is nonzero.
3. Every other padded value through step 6, $\mathsf m_3$ among them, has its own pad too. The true values read only the witness, the mask and the pads $\dot a,\dot b$. They do not read $\mathrm{rest}$, which holds the earlier pads: a round as in step 2 carries it along as a constant, and the other rounds put it in the unsent coefficient.
4. All words with a weight are now fixed. Fix the other words outside $\mathcal Q$ and $\mathcal P$ too, except for the star words. These make $\langle f_W,\mathbf A'\rangle$ uniform, where $f_W$ is the folded witness.
5. The messages of step 8 have their pads in $G$. Their true values do not read the columns $\mathcal Q$ and $\mathcal P$, where $\mathbf A$ vanishes.
6. Then come $f_1$ on $\mathcal P$, the opened entries of the rows of $W$, $f_1$ off $\mathcal P$, and the two messages of step 9, as in Theorem 3.
7. For $J>0$, $g$ is a function of $f_1$. For $J=0$, it is made uniform by $U_0$, which is used nowhere else.

These determine the opened entries of $U_0$ and $G$. The weights $\mathbf A$ depend only on challenges, since $v_1$ enters the claim's constant term. ∎

With D2, Theorems 4 and 5 follow. The first is statistical witness indistinguishability. It says nothing where a statement has one witness, and the second supplies another through the trapdoor, which gives zero knowledge. Their bounds do not depend on how often an attempt aborts.

## 3. Simulation extractability with sealed leaves

The baseline's Theorem 6 extracts a witness from an attacker who has seen simulated proofs. Its extractor reads a *public log* of hash calls, which omits the simulator's calls for unopened leaves. Theorem G of [the tower theorem](tower-theorem.md) uses the same argument, against an attacker who copies an honest output into its own transaction.

Both need the attacker never to repeat a hidden call. A coset-coded leaf ensures this by starting its chain with a secret salt. A sealed leaf's chain has no salt, so the same proof would need the entropy of $u[x]$ given the attacker's view. We get around this by passing to a game that never runs the chains of unopened leaves.

**Lemma (sealed extraction).** Take variant F with $J>0$ and sealed leaves, in the random-oracle model of Theorem 6. Against classical attackers, Theorem 6 and Theorem G both hold under their other hypotheses, where a statement counts as simulated, or as given to the honest prover, from its first attempt. The term $`p_{\mathrm{ab}}`$ counts only aborts up to the challenge $\lambda_3$, so Lemma 7 still bounds it by $2^{-184}$.

*Proof.* Call an abort *early* if it comes from a test on the challenges up to $\lambda_3$, and *late* otherwise. Late aborts are not rare enough to discard, since $\zeta$ is rejected with probability $2^{-64}$. Exclude early aborts, at the cost $`Np_{\mathrm{ab}}`$.

*The public log.* For each honest attempt, give the attacker the key $(a,b)$, all the digests $`d'_x`$, the messages through step 9 and $f_1$. If the attempt does not abort, give it the opened symbols and their salts too. After a late abort, no leaf counts as opened. Every later message, every later test and every call above the seals is a function of these values and the oracle, because $J>0$. The public log holds the calls of the attacker and the verifier, and the honest calls other than the chains and seals of unopened leaves. So it can be computed from the attacker's view and the oracle.

*The lazy game.* Run each honest attempt as follows. Draw all the $`d'_x`$ uniformly and run the transcript. Then, for the opened $x$ only, evaluate the chain $d_x$ and record $`d'_x`$ as the oracle's digest at the seal's input. Let Hit be the event that the salt of a seal equals the message of an earlier call, or that a later call has the salt of an unopened leaf as its message. In the real game a seal's input is new unless Hit occurs, whatever $d_x$ is, and so its digest is uniform. The chain of an unopened leaf feeds only that seal, and its calls may as well be sampled when somebody else first makes them. So the two games, with their public logs, are identical until Hit. In the lazy game a salt is independent of all earlier calls, and the salt of an unopened leaf is never used. Hence Hit has probability at most $2^{-512}$ per pair of calls.

*Extraction.* In the lazy game the public log is the whole database, so every call outside it is fresh. An attempt enters the log at once. It changes an earlier prefix, or collides with an earlier entry, only if one of its new digests lies in a set that the earlier entries determine. By the count in Lemma (new hashing), that set has at most one digest per entry. Each $`d'_x`$ is uniform given the earlier entries, and so is the digest of any other new call. A call of an opened chain that the attacker has already made adds nothing to the log. So these events cost $2^{-256}$ per pair of calls, and with Hit they fit in the term $Q_t^2/2^{256}$. The argument of Theorem 6 then extracts a witness, which is also step 3 of Theorem G.

*The trapdoor.* The last step of Theorem 6 and step 5 of Theorem G fix the oracle in the real game, and apply Theorem 4 to the attacker's view. D2 gives its bound with $(a,b)$ and the $`d'_x`$ public. The proof of Theorem 3 uses only the tests up to $\lambda_3$. So Lemma 8, with these tests as the meaning of good, makes the ideal view independent of the witness, late aborts included. ∎

The same proof covers the other shapes with sealed leaves. For $J=0$, give the attacker $g$ as well, and count a leaf as opened once the queries are drawn, since step P2 reads the opened symbols. For variant L, Theorem C takes the place of Theorem 3, and its proof also uses only the tests up to $\lambda_3$. With the tests of Section 2, $`p_{\mathrm{ab}}`$ is below $2^{-183}$ when $k_0>6$, but about $2^{-127}$ when $k_0=6$, as in the larger circuit of the first table. There $N=2^{40}$ makes $`Np_{\mathrm{ab}}`$ about $2^{-87}$, while the term $\sqrt{N\kappa/2}$ of Theorem 6 is about $2^{-99}$.

## 4. Lean and code

[The Lean proofs for the seeded pin](../../lean/short-proofs/seeded-polynomial-pin) check its Theorem 1 (`pin_sharp`) and one case of its Theorem 2 (`eval_gadget_sharp`), in the monomial basis. The change of basis and the other arguments here are on paper.

[Our prover and verifier](../../code/recursion/pinned-folding-level) for variants F and L extend the baseline's code, with each of D1 to D5 optional. There is also a circuit version of the verifier for the recursive steps of Section 0. [The tests](../../code/recursion/pinned-folding-level/tests.out) check the depths and counts of Lemma (layered block) on the matrices and its part (ii) on sample runs, flip a bit in every word of a proof, and send polynomials $g$ and $g_2$ that are correct at as many points as their degrees allow. One of them mirrors the proof of Theorem C on small shapes. Given a proof and a second witness, it works out the randomness under which that witness leads to the same messages and opened columns. The prover lays out the zone and aborts as Section 2 specifies. Its randomness, though, is expanded from a seed, while the hiding theorems are stated for true randomness. When $J=0$ the leaves are sealed, and when $J>0$ the verifier also refuses $r_b=0$ in step P1.

Our example is taken from the cell design, in which every transaction is assembled from identical parts. It is the last level of a wallet proof in [that design's prototype](../../code/shared/cell-prototype). The prototype implements D1, D3 and D5 for $J>0$, and also D2 and D4 in its keyed-data mode. The proof we use is in the standard mode. Its circuit is smaller, at roughly 830 calls, and uses different hash modes and coset-coded leaves. Its size therefore differs from the sizes in Section 0.
