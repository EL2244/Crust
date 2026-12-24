# How often the unmerged ledger's hiding tests pass

This page continues [the unmerged ledger](unmerged-ledger.md), a shielded pool in which each payment keeps its own hash-based *wallet proof*. Our argument that this proof hides its witness needs the challenges to pass some public tests, mostly that certain matrices have full rank. An honest prover refuses any other challenges, so it might get stuck and leave its owner unable to spend.

The field is small, so the tests do fail. At the largest size in the table below, our bound allows about one attempt in 46 to fail. But the prover need not start again. In the two rounds that make up this rate it already *grinds*, searching for a nonce that gives the Fiat–Shamir hash some zero bits. It can skip the nonces whose challenges fail.

The pass rates are bounded first, followed by the probability of running out of nonces. Setting aside hash collisions, a prover that follows three small rules, at the shapes that the ledger uses with static nullifiers, stalls with probability less than $T/2^{136}$. The hash is modeled as an ideal oracle, and $T$ denotes the total number of classical queries.

## The tests

We treat the proof with the [projected-quotient test](../short-proofs/projected-quotient-testing.md), which checks committed Reed–Solomon codewords through an early answer, the pin, and a short projection. We mostly use the notation of [the standalone proof](../short-proofs/standalone-leaf-proof.md) ("The oracle proof" and "Hiding of the oracle proof"). The prover commits to *rows*, which are polynomials of degree below $k=k_0+q+1$, with $k_0=k_1k_2$, over the field $F$ of size $Q=2^{16}$. It opens them at $q$ points of $F$. The last five rows are random masks: a fold mask, two consecutive pin masks $`\mathsf{P}_1,\mathsf{P}_2`$, and two response masks. Write $K=\mathrm{GF}(2^{128})$, which has degree $D=8$ over $F$.

**The samples** are $l$ pairs $(\xi_j,a_j)\in K^2$, the packed short samples in Section 5 of [the projected-quotient test](../short-proofs/projected-quotient-testing.md). For each, the prover sends a weighted sum of the rows' values at $\xi_j$. Row $8e+i$, for $`0\le i<8`$, has weight $\omega^ia_j^e$, where $\omega$ is a fixed element of degree 8 over $F$. These sums make up the *pin*, an early answer that singles out one candidate for the rows. The pin, the vector $\xi=(\xi_j)$ and each row's weight $\varphi$ lie in the ring $K_0=K^l$, of dimension $n=8l$ over $F$. The samples pass if the $\xi_j$ have degree 8, no two are conjugate, and no $a_j$ is zero.

**The fold challenge** $\zeta\in K$ passes if it has degree 8 and gives the fold mask a second weight, $`\psi_{\mathsf{R}}`$, that is a unit of $K[X]/(X^{k_2}-\zeta)$.

**The projection** $\gamma$ is an $F$-linear map that compresses quotients of the rows to two polynomials, the *response*, which is the prover's last message. It includes a map $\gamma^{\circ}:K_0\to F^2$ and a $2\times 2$ matrix $\mathsf{C}$ for the response masks.

We want the two pin masks to *cover* the pin, moving it to any value while everything else that the verifier sees stays fixed. With its opened values fixed, each has $k_0+1$ free coefficients, and each successive coefficient enters the pin with one more factor of $\xi$. But changing a pin mask also moves the response. The response masks can cancel that, and they in turn enter the pin, with weights $\varphi^{\mathsf{M}}$. This feedback replaces multiplication by $\xi$ with the map

```math
\mathsf{A}u=\xi u+\langle\varphi^{\mathsf{M}},\mathsf{C}^{-1}\gamma^{\circ}(u)\rangle.
```

The projection passes if $\det\mathsf{C}\ne 0$ and

**(G)** the vectors $`\mathsf{A}^i\varphi_{\mathsf{P}_1}`$ and $`\mathsf{A}^i\varphi_{\mathsf{P}_2}`$, for $0\le i\le k_0$, span $K_0$ over $F$.

**The points** must be distinct and nonzero. At each point $x$, the matrix defined by $\mathsf{T}(x)m=\mathsf{C}m+\gamma^{\circ}\big(\langle\varphi^{\mathsf{M}},m\rangle/(x+\xi)\big)$ must be invertible. And the points must have *full rank*: the monomials $X^{c+k_2i}$, with $`2<c<k_2`$ and $`0\le i<k_1-8`$, span all functions on them.

## Covering the pin

First ignore the feedback, and let (G0) be (G) with $\mathsf{A}=\xi$. If the samples pass and $k_0+1\ge n$, one mask covers the whole pin, by interpolation. Otherwise it falls short by $d=n-k_0-1$ dimensions, which the second mask has to supply.

Now put the feedback in. The vector $\mathsf{A}^i\varphi$ has degree up to $i$ in $\gamma^{\circ}$, so the obvious Schwartz–Zippel bound for $n$ such vectors is at best about $n^2/(4Q)$. That is vacuous at our larger sizes. But the feedback has rank at most 2, which lets us bring every vector's degree down to 2.

**Lemma 1 (condition (G)).** (a) The probability that uniform samples pass but (G0) fails is at most $2^{16(2d-1)+1}(d/2^{128})^l$ if $d>0$, and is zero otherwise. (b) Fix samples that pass and satisfy (G0), and an invertible $\mathsf{C}$. For uniform $\gamma^{\circ}$, (G) fails with probability at most $2n/Q$.

*Proof.* (a) If the samples pass, then $K_0=F[X]/M$, where $M$ is the product of the minimal polynomials of the $\xi_j$. By Euler's lemma, the polynomials of degree at most $k_0$ have annihilator $`\{g/M':\deg g<d\}`$ under the trace form, where $M'$ is the derivative. Put $`r=\varphi_{\mathsf{P}_2}/\varphi_{\mathsf{P}_1}`$. Then (G0) fails exactly when $g(\xi_j)r_j=h(\xi_j)$ for all $j$, for some $g\ne 0$ and $h$ in $F[X]$ of degree below $d$. The masks are consecutive rows, so $r_j$ is $\omega$, which is not in $F$, or $a_j\omega^{-7}$. Either way, a nonzero polynomial of degree at most $d$ must vanish at each of the $l$ independent samples. Take a union bound over the pairs $(g,h)$ up to scaling, of which there are fewer than $2Q^{2d-1}$.

(b) Write $\mathsf{A}=\xi+B\kappa$, where $Bm=\langle\varphi^{\mathsf{M}},m\rangle$ and $\kappa=\mathsf{C}^{-1}\gamma^{\circ}$ is a uniform linear map. With $`P=(\varphi_{\mathsf{P}_1},\varphi_{\mathsf{P}_2})`$, the vectors in (G) are the coefficients of the series $(1-t\mathsf{A})^{-1}P$ up to $t^{k_0}$. Put $R=(1-t\xi)^{-1}$ and $\Delta=\det(1-t\kappa RB)$, a $2\times 2$ determinant. Since $\Delta$ has constant term 1, multiplying the series by it keeps the span of those coefficients. By the Woodbury identity,

```math
\Delta\,(1-t\mathsf{A})^{-1}P=\Delta RP+tRB\,\mathrm{adj}(1-t\kappa RB)\,\kappa RP,
```

which has degree at most 2 in $\kappa$. By (G0), some $n\times n$ minor of its coefficients is nonzero at $\kappa=0$. That minor has degree at most $2n$, and Schwartz–Zippel applies. ∎

## The opened points

A point can make $\mathsf{T}(x)$ singular only by being an eigenvalue of $\mathsf{A}$. And for suitable $k_1,k_2$, full rank needs no luck at all.

**Lemma 2 (last round).** Let $\det\mathsf{C}\ne 0$, and let $x+\xi$ be a unit of $K_0$ for every $x\in F$.

- (a) $\mathsf{T}(x)$ is singular for at most $n$ values $x\in F$.
- (b) Draw $q$ independent uniform points of $F$ after $\gamma$. The probability that one is such a value, zero or a repeat is at most $q(n+q)/Q$. If $n+q\le Q$, all $q$ points avoid these with probability at least $(1-(n+q)/Q)^q$.
- (c) Let $k_2\ge 4$ be prime to $Q-1=65535$, and let $b\ge 1$ satisfy $(k_2-4)+(b-1)\ge q-1$. Then the monomials $X^{c+k_2i}$, with $`2<c<k_2`$ and $`0\le i<b`$, span all functions on any $q$ distinct nonzero points. Full rank is the case $b=k_1-8$, whose condition is $k_1+k_2-13\ge q-1$.
- (d) If $k_2\le q+1$, then Lemma 8 (fold mask) of [the standalone proof](../short-proofs/standalone-leaf-proof.md) also holds with full rank defined by $b=k_1-7$, whose condition is $k_1+k_2-12\ge q-1$.

*Proof.* (a) Let $\mathsf{T}(x)m=0$ with $m\ne 0$, and put $u=\langle\varphi^{\mathsf{M}},m\rangle/(x+\xi)$. In characteristic 2 this says $\mathsf{C}m=\gamma^{\circ}(u)$, so $u\ne 0$ and $\mathsf{A}u=\xi u+\langle\varphi^{\mathsf{M}},m\rangle=xu$. But $\mathsf{A}$ has at most $n$ eigenvalues. (b) The union bound gives $\big(qn+q+\binom{q}{2}\big)/Q$. For the second bound, draw the points in turn: each has at most $n+q$ values to avoid.

(c) Fix one point $x_0$. Split the others into $S_1$, of at most $k_2-4$ points, and $S_2$, of at most $b-1$. The polynomial $`X^3\prod_{x\in S_1}(X+x)\prod_{x\in S_2}(X^{k_2}+x^{k_2})`$ lies in the span and vanishes at the other points. It is nonzero at $x_0$, since $x_0\ne 0$ and $x\mapsto x^{k_2}$ is injective on $F$.

(d) The third step of that lemma's proof uses $i$ only to keep the degree of $`M_{\zeta}(X^{k_2})X^{c+k_2i}`$ below $k=k_0+q+1$, where $`M_{\zeta}`$ has degree 8. For $i\le k_1-8$, the degree is at most $k_0+k_2-1$. ∎

Part (d) serves [the lean payment proof](../short-proofs/lean-payment-proof.md), the wallet proof's basis. At its $q=13$, the choice $k_1=16$, $k_2=8$ meets the condition for $b=k_1-7$ but not for $b=k_1-8$.

These bounds are [computed](../../code/systems/unmerged-ledger-hiding/pass_rates.py) for the four *shapes* (sets of sizes) that [the ledger's proofs](../../code/systems/unmerged-ledger/params.out) have with 2 to 16 inputs. Each of the four satisfies the condition of Lemma 2(c). The final three columns are lower bounds on pass rates, rounded to three places, given samples that pass and (G0). The first is from Lemma 1(b), and the second from the first bound of Lemma 2(b). That one holds after every $\gamma$ with $\det\mathsf{C}\ne 0$, as a nonce search needs, since all its nonces share one $\gamma$. A single attempt on uniform challenges fares better, because $\mathsf{C}$ and each $\mathsf{T}(x)$ are then uniform matrices. The tests of $\gamma$ and of the points together fail with probability at most $\big(2n+2q+2+\binom{q}{2}\big)/Q$, which gives the last column.

| $k_1,k_2$ | $l$ | $d$ | $q$ | $\log_2$ of the bound in Lemma 1(a) | (G) | Points | One attempt |
|-|-|-|-|-|-|-|-|
| 24, 8 | 31 | 55 | 14 | −2,044 | 0.992 | 0.944 | 0.991 |
| 16, 13 | 33 | 55 | 14 | −2,288 | 0.992 | 0.941 | 0.990 |
| 40, 8 | 47 | 55 | 15 | −3,999 | 0.989 | 0.911 | 0.986 |
| 56, 11 | 78 | 7 | 17 | −9,556 | 0.981 | 0.834 | 0.978 |

## Skipping nonces

The prover takes the least nonce that passes both the grinding and the tests, so a later check that the nonce was least has to repeat the tests. They read only the challenges, so Lemma 9 (adaptive challenges) of [the standalone proof](../short-proofs/standalone-leaf-proof.md) and the lean payment proof's simulator apply unchanged. Feneuil and Rivain's [CAPSS](https://eprint.iacr.org/2025/061) uses its grinding counter in the same way, to skip challenges whose opened positions repeat.

**Lemma 3 (nonce search).** Let a round have a nonce of $\beta$ bytes and grind $g$ bits. Let the oracle's values at distinct nonces be independent and uniform, with the ground bits independent of the challenge, and let the challenge pass with probability at least $p$. Then the probability that no nonce serves is at most $(1-p2^{-g})^{2^{8\beta}}$.

Take four such rounds: the samples, $\zeta$, $\gamma$ and the points. Give them $\beta=2,2,3,4$ and $g\le 8,8,12,20$. Let the challenges be uniform, with $\gamma$ drawn among all linear maps and the points independently from $F$. Let $l\le 512$, $q\le 32$ and $k_0\le 2^{16}$. Assume the hypotheses of Lemma 2(c) at $b=k_1-8$, or of (c) and (d) at $b=k_1-7$, and test full rank for that $b$. Given (G0), and given in each round that the earlier tests passed, the four bounds sum to less than $2^{-369}$.

*Proof.* The nonces are independent trials. The samples fail with probability at most $l2^{-64}+(8l^2+l)2^{-128}$, and $\zeta$ with probability at most $2^{-64}+k_02^{-128}$ ("How often challenges are good" in the standalone proof). So $p\ge 1-2^{-50}$ in the first two rounds. As $\ln(1-x)\le-x-x^2/2$, each bound is below $`\exp(-256.49)<2^{-370}`$. At $\gamma$, a singular $\mathsf{C}$ adds at most $2/Q$ to Lemma 1(b), so $p\ge 1-2(n+1)/Q>0.87$. At the points, Lemma 2 gives $p\ge(1-(n+q)/Q)^q>0.12$. Both of these rounds have bounds below $`\exp(-0.12\cdot 2^{12})<2^{-700}`$. ∎

## Getting stuck

A note (coin) is *frozen* if its owner cannot get a payment of it accepted, as in the game Frz of [the flat design](flat-ledger-theorems.md). Theorem 1 of [the unmerged ledger](unmerged-ledger.md), for a chain with no upgrades and a next block that is granted its proof of work and timestamp, bounds freezing by its bound on theft plus a term for an honest prover that gives up in a run with no clash among oracle values. The bound on theft pays for clashes. A payment needs both the wallet proof $\pi$ and the signing device's signature, and the maker of either can give up. We bound the wallet proof's share, $`\mathrm{stop}_{\pi}`$, and the ledger adds the signer's.

There is one test that is not among the four searches. The proof's sumchecks end in values that are masked with random products, whose weights have to be nonzero. We record a zero weight as a stop, and that is the source of the main term. An $m$-round sumcheck brings in $m+1$ factors, and each is of degree 1 in one uniform challenge from $K$. Since the attacker in Frz knows the host's keys, it is free to look for a request on which the prover stops. That search is limited, though, because each *try* at a proof begins by committing to the rows in a Merkle tree with $2^{16}$ leaves.

A try is named by the input from which the prover derives its randomness: the statement, which includes the proof's type (a hash of the circuit and its parameters), the witness, the name of the host's build, the string that may supply it with fresh randomness and a count of tries, under the host's key. The prover follows three rules, none of which adds a byte to the proof.

- It refuses samples with $a_j=0$. Otherwise the masks drop out of sample $j$, and no $\gamma$ passes.
- It searches each nonce's full range, and has no other unbounded loop.
- It takes its randomness from the oracle's answer to the try's name, so that a new try meets fresh challenges.

**Proposition (stop bound).** Let the prover follow these three rules, and let the proof have the non-interactive format of the lean payment proof, with all of $F$ as positions and at least 64 data rows. Let its shape meet the hypotheses of Lemma 3 other than (G0), with a bound of at most $2^{-251}$ in Lemma 1(a), and let the masks' weights have at most 256 factors in all. For an ideal oracle and classical parties that make $`T<2^{128}`$ queries in all, the probability that some try stops in a run with no clash is

```math
\mathrm{stop}_{\pi}\le T/2^{137}+T/2^{250}.
```

One try on fresh challenges stops with probability below $2^{-119}$.

*Proof.* A *clash* is an answer that equals an earlier answer or a label inside an earlier query. Sample the oracle lazily, and consider a run without one. A try and the oracle determine the prover's queries. Call a try *reached* when the query of its chain that holds the root is first made. Each node of its tree is a label inside the query above it, so all $2^{17}-1$ queries of the tree came before. With the query that reaches it, a try owns $2^{17}$ queries.

Different tries have independent randomness. If the prover expands the answer to the name by further queries, as our program does with a 256-bit answer, count that answer as a label and sample those queries along with it. The tails make each column uniform on at least $64\cdot 16$ bits. So two tries share a leaf query, at one of $2^{16}$ positions, or a try's leaf query comes before the query on its name, with probability at most $T^2/2^{1008}$ in all. Otherwise their trees are disjoint and their roots differ, since equal nodes would have equal children, and at most $T/2^{17}$ tries are reached.

Each later query of a try's chain holds the label before it, so it is new when it is first made, and the messages before it are fixed. A factor of the masks' weights then vanishes with probability $2^{-128}$, which gives $(T/2^{17})\,2^8/2^{128}$. We count a failure of (G0) as a stop, since Lemma 3 assumes it, and each query gives samples that pass but fail (G0) with probability at most $2^{-251}$. The inputs of a nonce search hold a label that was new when it was drawn, so their answers are independent of the past, and each of at most $T$ searches runs out with probability below $2^{-369}$. These terms and $T^2/2^{1008}$ sum to the bound. For one try, they sum to $2^{-120}+2^{16}2^{-251}+2^{-369}$. ∎

These conditions hold for the shapes the ledger uses for static nullifiers, which [have](../../code/systems/unmerged-ledger/params.out) 66 data rows or more and 90 factors or fewer. They also hold for [the five shapes](../../code/systems/unmerged-ledger/epochs.out) that we compute for two-input payments whose nullifiers change with the epoch. These have $l\le 354$, $q\le 30$, 125 data rows or more and 200 factors or fewer. [The prover](../../code/short-proofs/lean-payment-proof/lib/) implements the three rules and makes four tries at most.
