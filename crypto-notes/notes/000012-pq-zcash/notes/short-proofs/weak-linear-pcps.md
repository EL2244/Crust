# Arguments from weak linear PCPs, with no linearity test

In a *linear PCP*, the proof is a long vector, and the verifier sees only its inner products with a few queries. Two inner products can check a whole circuit, which makes this a natural route to [very short proofs](../../06-short-proofs.md) from lattices. But the efficient linear PCPs are *weak*: they are sound only if the prover really does answer with inner products of one vector. Earlier work enforces that in one of two ways. It assumes that an encryption scheme allows nothing but linear operations, or it assumes ordinary IND-CPA security and pays for linearity tests.

In an interactive argument, can we keep the ordinary assumption and skip the tests? We show that we can. The usual protocol already has a secret consistency check, and seen through a Fourier transform, that check does the work of a linearity test. A false statement, fixed in advance, is accepted with probability at most about the square root of the sum of the PCP's error and the IND-CPA advantage, plus the chance of guessing the check. This holds for quantum provers too, if the encryption resists quantum attackers.

A quantum reduction then moves the advantage outside the square root, and we instantiate the scheme from LWE. On a circuit of $2^{16}$ squarings, [our program](../../code/short-proofs/weak-linear-pcps/) sends a proof of 1,426 bytes, falling to 171 bytes per prover when sixteen provers share one key. Its LWE instances match ML-DSA-65 in block size, and its statistical error is $2^{-128}$. The drawbacks are a verifier with secret state and a 14.5 MB key that is good for one use only. Our tight bounds cover a false statement fixed in advance, and a statement that an efficient test recognizes and whose witness is hard to find, as in a theft. A witness for every accepted proof, which a ledger's supply needs, we obtain only with a cube-root loss for classical provers, and it remains open once proofs are opened in public. The theorems on this page are argued on paper, and Theorem 8 only as a sketch.

## 1. The protocol and the idea

A linear PCP over a prime field $`\mathbb{F}_p`$ turns a random challenge $\tau$ into a matrix $Q(\tau)$ with $\ell$ rows, whose columns are the queries. For a proof vector $`\pi\in\mathbb{F}_p^{\ell}`$, the answers are $y=Q(\tau)^T\pi$, and a predicate $\mathrm{Dec}(\tau,y)$ decides whether they pass for the statement at hand. We say that $\pi$ *holds a witness* if one can be read from it efficiently. The PCP has error $\varepsilon_L$ if every vector that holds no witness passes for at most a fraction $\varepsilon_L$ of the $\tau$.

In a *square program*, for example, $\pi$ lists the wires of a circuit of squarings and the coefficients of a quotient polynomial. The two answers are the values at $\tau$ of two polynomials that depend linearly on $\pi$. The verifier adds the statement's own terms, and checks that the second value is the square of the first. Wrong wires give a false polynomial identity, which holds at few $\tau$. But a prover that may answer as it likes can simply arrange a number and its square.

To tie the prover down, we use the commitment protocol of [Ishai, Kushilevitz and Ostrovsky](https://doi.org/10.1109/ccc.2007.10), as generalized by [Setty, McPherson, Blumberg and Walfish](https://www.ndss-symposium.org/ndss2012/ndss-2012-programme/making-argument-systems-outsourced-computation-practical-sometimes/), with $K$ checks side by side:

1. The verifier draws uniform *masks* $`r_1,\ldots,r_K\in\mathbb{F}_p^{\ell}`$, and sends them under homomorphic encryption.
2. The prover sends a statement and ciphertexts $`\mathsf{ct}_1,\ldots,\mathsf{ct}_K`$. An honest $`\mathsf{ct}_k`$ encrypts $\langle r_k,\pi\rangle$.
3. The verifier draws uniform secret vectors $t_k$, and sends a uniform $\tau$ and $B_k=r_k+Q(\tau)t_k$.
4. In its *last move*, the prover sends $y$ and $`U\in\mathbb{F}_p^K`$. An honest $U_k$ is $\langle B_k,\pi\rangle$.

The verifier accepts if $\mathrm{Dec}(\tau,y)$ holds and, for every $k$,

```math
U_k=\mathrm{Decrypt}(\mathsf{ct}_k)+\langle t_k,y\rangle.
```

To see why this is enough, take $K=1$, a classical prover and a false statement. The check says that $U-\langle t,y\rangle$ equals a value that was fixed before $\tau$ and $t$ were drawn. So run the last move twice with the same mask, and with independent $(\tau,t)$. If both runs are accepted, they agree on $U-\langle t,y\rangle$, and we can see that they agree without decrypting anything. By IND-CPA security, they must agree about as often when the first message encrypts something unrelated to $r$.

Now the prover learns about $r$ only through $B$, and the rest is statistics. Turn the value $U-\langle t,y\rangle$ into a $p$-th root of unity, or into zero if $y$ fails the PCP. Average this over $t$, and expand it as a Fourier series in $r$. Each frequency is a vector in $`\mathbb{F}_p^{\ell}`$, and its coefficient measures how closely $U$ follows the inner product of $B$ with that vector. Because $t$ is hidden, a run contributes to the coefficient only if $y$ is the honest answer for the same vector.

So whatever the prover does, it splits into linear provers, one for each frequency. Each of them is present only at the few $\tau$ where its vector passes. Two runs correlate only through frequencies that they share, and with independent challenges they share almost none. Their correlation is at most $\varepsilon_L$.

If the statement may be true, the same argument says that a successful prover has weight on frequencies that hold a witness. A quantum computer can sample frequencies by their weight, which gives an extractor. Here is Theorem 1 for this protocol.

**Main theorem.** Let a prover, classical or quantum, be accepted with probability $\varepsilon\ge p^{-K}$. Run it on a first message that encrypts values unrelated to the masks. One quantum Fourier sampling of its last move then gives a witness, for the statement that it makes in this run, with probability at least

```math
(\varepsilon-p^{-K})^2-\varepsilon_L-2\,\mathrm{adv}.
```

Here $\mathrm{adv}$ is the advantage against IND-CPA on $\ell K$ messages of a distinguisher that runs the last move twice, and that is classical if the prover is. For a fixed false statement, it follows that $`\varepsilon\le p^{-K}+\sqrt{\varepsilon_L+2\,\mathrm{adv}}`$.

Curiously, the protocol does not bind the prover to any fixed vector. Suppose that the one query is $(1,\tau,\tau^2)$, that the one mask has entries $r_0,r_1,r_2$, and that the encryption allows one multiplication. The prover sends an encryption of $r_0r_2-r_1^2$. From the three entries of $B$ it computes $U=B_0B_2-B_1^2$ and $y=B_2-2B_1\tau+B_0\tau^2$, and these always pass the consistency check. Its answer is that of the vector $(r_2,-2r_1,r_0)$, which moves with the mask. This is why the proof looks at all frequencies together, and why our method gives no classical extractor for this protocol.

## 2. One game for three protocols

With LWE we can do without the ciphertexts, and let the mask itself be pseudorandom. Let $p$ divide $q$, put $\Delta=q/p$, and let $A$ be a public matrix modulo $q$. The prover picks a short integer vector $x\equiv\pi\bmod p$, and sends the *header* $d=A^Tx$. The verifier replies with $\tau$ and the *key* $B_k=As_k+e_k+\Delta Q(\tau)t_k$, for secrets $s_k$ and noise $e_k$. The prover sends $y$ and $U_k\approx\langle B_k,x\rangle$, and the verifier checks that $U_k\approx\langle s_k,d\rangle+\Delta\langle t_k,y\rangle$.

We call this order *header first*. In Section 1 the encrypted masks play the part of a key and come before the prover commits, so we call that order *key first*. Between them lies the *split key*: $B\bmod\Delta$ does not depend on $Q$, $\tau$ or $t$, so the verifier may publish it before the header. The following game covers all three.

**The game.** Let $G$ be a finite abelian group, and $`\iota:\mathbb{F}_p^{\ell K}\to G`$ a homomorphism with image $N$. The verifier's secret $v$ and the prover's state $\psi$, which holds the statement, have any joint distribution. The secret fixes a mask $u(v)\in G$. Together with the classical messages sent so far, including the statement, it also fixes a value $`P\in\mathbb{Z}_q^W`$, by any rule.

Then $\tau$ and $t=(t_k)$ are drawn, uniform and independent of all this. The prover gets $\tau$ and $B=u(v)+\iota(Q(\tau)t)$, and measures its reply $(y,U)$ by projectors $`\Pi_{y,U}^{\tau,B}`$. For a classical prover, with its randomness in its state, these are diagonal. For a fixed linear map $`\Lambda:\mathbb{F}_p^K\to\mathbb{F}_p^W`$, the verifier computes

```math
z=U-P-\Delta\Lambda\big(\langle t_k,y\rangle\big)_k,
```

and accepts if $\mathrm{Dec}(\tau,y)$ holds and $z$ passes a test. We write $`\mathrm{Acc}_v`$ for the acceptance operator at fixed $v$, so that the prover succeeds with probability $`\varepsilon=\mathbb{E}\langle\psi|\mathrm{Acc}_v|\psi\rangle`$. To count only some successes, we may add to $\mathrm{Dec}$ any efficient predicate $f$ on the statement and $y$ that does not use the verifier's secrets.

**The test.** Let $\omega$ be the root of unity at $1/q$ of a turn, and $\zeta=\omega^{\Delta}$. We need a smooth stand-in for the test: a symmetric distribution $D$ on $`h\in\mathbb{Z}_q^W`$ such that $`F(z)=\mathbb{E}_h\,\omega^{\langle h,z\rangle}`$ is never negative, and is at least $\kappa$ on every $z$ that passes. Put $g=\Lambda^Th\bmod p$. An $h$ with $g=0$ is blind to $y$, and we write $\nu=\Pr[g=0]$.

The exact test $z=0$ from Section 1 has $q=p$, $W=K$ and $\Lambda=I$, and for it a uniform $h$ achieves $\kappa=1$ with $\nu=p^{-K}$. The *norm test* $\Vert z\Vert_2\le\beta$ needs a different $h$: a discrete Gaussian on $\mathbb{Z}^W$ with parameter $\rho$. Poisson summation expresses $F(z)$ as a constant multiple of $`\sum_m\exp(-\pi\rho^2\Vert z/q-m\Vert^2)`$, and $F(0)=1$. Matching each $m$ with $-m$ then confirms that $`\kappa=\exp(-\pi\rho^2\beta^2/q^2)`$ suffices.

**Hiding.** We assume that $(\psi,u(v))$ is indistinguishable, by $S$ hops of advantage $\mathrm{adv}$ each, from an *ideal* pair $(\psi',u')$. The ideal pair can be sampled efficiently, and its distribution does not change when $u'$ is shifted by an element of $N$.

Key first, we have $u=r$ and $G=N$. Hiding is IND-CPA security, with $S=\ell K$ hops of one message each, and the scheme may even be fully homomorphic. Header first or with a split key, $`G=\mathbb{Z}_q^{\ell K}`$, the map $\iota$ multiplies by $\Delta$, $v=(s_k,e_k)$, $u_k=As_k+e_k$ and $P_k=\langle s_k,d\rangle$. Hiding is then LWE.

**The operators.** The root of unity of Section 1 becomes the operator

```math
\Phi_{h,\tau}(B,t)=1[g\ne 0]\sum_{y,U}\mathrm{Dec}(\tau,y)\,\omega^{\langle h,U\rangle}\zeta^{-\sum_kg_k\langle t_k,y\rangle}\,\Pi_{y,U}^{\tau,B}.
```

We average it over $t$, then over $\tau$, and collect the results for all $h$:

```math
\Psi_{h,\tau}(u)=\mathbb{E}_t\,\Phi_{h,\tau}(u+\iota(Qt),t),\qquad\bar{\Psi}_h=\mathbb{E}_{\tau}\Psi_{h,\tau},\qquad Y(u)=\sum_h\sqrt{D(h)}\,|h\rangle\otimes\bar{\Psi}_h(u).
```

Then $\Vert Y(u)\psi\Vert^2$ is the correlation of two runs on the mask $u$. On a coset of $N$, the Fourier coefficients are $`\hat{\Psi}(X)=\mathbb{E}_r\Psi(u+\iota(r))\zeta^{-\langle X,r\rangle}`$. The frequency $X=(X_k)$ names the proof vector $\pi_X=X_k/g_k$, for the first $k$ with $g_k\ne 0$.

**The sampler** acts on the ideal pair. It draws $h$ and $\tau$, applies $\Phi$ on uniform superpositions of $r$ and $t$, and keeps the branch in which $t$ and the ancillas return to their starting states. It then Fourier transforms $r$ and measures, getting $X$ with probability $`\Vert\hat{\Psi}_{h,\tau}(X)\psi'\Vert^2`$. Let $Z$ be its branch in which $\pi_X$ holds a witness, so that it succeeds with probability $\mathrm{wit}=\mathbb{E}\Vert Z\psi'\Vert^2$.

Finally, $T_0$ is the time to make the state, and $T_1$ is the time to compute one key and run one last move.

## 3. Soundness

### The square-root bound

**Theorem 1 (one Fourier sample).** If $\kappa\varepsilon\ge\nu$, then $`\mathrm{wit}\ge(\kappa\varepsilon-\nu)^2-\varepsilon_L-2S\,\mathrm{adv}`$, where $\mathrm{adv}$ is for time $T_0+2T_1$.

*Proof.* (1) *Acceptance gives correlation.* Put $`M_v=\mathbb{E}_h\,\omega^{-\langle h,P\rangle}\bar{\Psi}_h(u(v))`$. Since $P$ does not depend on $(\tau,t)$,

```math
M_v=\mathbb{E}_{\tau,t}\sum_{y,U}\mathrm{Dec}(\tau,y)\,\big(F(z)-F_0(z)\big)\,\Pi_{y,U}^{\tau,B},
```

where $F_0$ is the part of $F$ with $g=0$. That part is real, and $|F_0|\le\nu$. So $M_v$ is Hermitian, and $`M_v\ge\kappa\,\mathrm{Acc}_v-\nu`$. Also $M_v=\langle\mathbf{c}|Y$ for a unit vector $\mathbf{c}$ on the $h$ register, so $`M_v^2\le Y^{*}Y`$. By Cauchy–Schwarz, $(\kappa\varepsilon-\nu)^2\le\mathbb{E}\Vert Y(u(v))\psi\Vert^2$, and the secret value $P$ has gone.

(2) *Correlation can be measured.* The number $\Vert Y(u)\psi\Vert^2$ is the mean of $\langle\Phi\psi,\Phi'\psi\rangle$ over $h$ and two independent $(\tau,t)$ on the same $u$. A Hadamard test, which makes the two runs in superposition on one copy of $\psi$, outputs a bit of mean $(1+\Vert Y\psi\Vert^2)/2$ from $(\psi,u)$ alone. For a classical prover, two rewound runs do the same. By hiding, $\mathbb{E}\Vert Y\psi\Vert^2$ moves by at most $`2S\,\mathrm{adv}`$ when we pass to the ideal pair.

(3) *Ideal correlation needs a witness.* In $`\hat{\Psi}_{h,\tau}(X)`$, substitute $r'=r+Qt$. Then $B=u+\iota(r')$ does not depend on $t$, and the mean over $t$ leaves the factor $1[Q^TX_k=g_ky\text{ for all }k]$. So $`\hat{\Psi}_{h,\tau}(X)=0`$ unless $\pi_X$ passes at $\tau$. If $\pi_X$ holds no witness, Cauchy–Schwarz over those $\tau$ gives

```math
\Vert\mathbb{E}_{\tau}\hat{\Psi}_{h,\tau}(X)\psi'\Vert^2\le\varepsilon_L\,\mathbb{E}_{\tau}\Vert\hat{\Psi}_{h,\tau}(X)\psi'\Vert^2.
```

For the other $X$, Jensen's inequality gives the same without $\varepsilon_L$. Summing by Parseval's identity, with $\Vert\Psi\Vert\le 1$, we get $`\mathbb{E}_rY^{*}Y\le\varepsilon_L+Z^{*}Z`$ on every coset. ∎

The witness is for the statement in $\psi'$, and the theorem compares only averages. A prover that chooses its statement could choose a true one most of the time, and the witnesses for those would cover its successes on false ones. So Theorem 1 rules out a false statement that is fixed in advance, or that an efficient $f$ recognizes.

### An additive loss

A square root halves the bits of security. It arises because a prover with success $\varepsilon$ may show a correlation of only about $\varepsilon^2$. But $\Vert Y\psi\Vert^2$ is the probability of one branch of a quantum circuit, and amplitude amplification makes such a branch likely in about $1/\varepsilon$ runs. We use the fixed-point version of [Yoder, Low and Chuang](https://arxiv.org/abs/1409.3305), which does not overshoot, and which needs only one copy of the state. The letters in this lemma and its proof are local.

**Lemma A (amplified test).** Let a unitary block encode a contraction $Y$, meaning that $Y$ is one branch of it when its ancillas start in a fixed state. A *use* is one application of the unitary or its inverse. Let $`0<\delta<1`$ and $\alpha=\cosh^{-1}(1/\delta)$. For odd $L$, call $m=\tanh(\alpha/L)$ the *level* of $L$. There is a test of $L$ uses whose accepting operator is $`a(Y^{*}Y)`$, where

```math
a(\lambda)=1-\delta^2\,T_L\big(\cosh(\alpha/L)\sqrt{1-\lambda}\big)^2
```

and $T_L$ is the Chebyshev polynomial. With $\xi=\lambda/m^2$:

- (a) $(1-\delta^2)\min(1,\xi)\le a(\lambda)\le 1$ on $[0,1]$, and $`a(\lambda)\le\xi\,\alpha\tanh\alpha`$ for $\xi\le 1$.
- (b) For $m'>0$, the least odd $L\ge\alpha/m'$ has level at most $m'$, and $L\le\alpha/m'+2$.
- (c) For $\delta^2=2^{-128}$, $\mu>0$ and the least odd $L\ge 45/\sqrt{\mu}$, we have $\lambda(1-a(\lambda))\le\mu+2^{-128}$ on $[0,1]$.

*Proof.* Let $D$ project on the starting state of the ancillas, and let $E$ be the projector on the kept branch, conjugated by the unitary. Then $`DED=Y^{*}Y`$ on the image of $D$. Apply Lemma F.3 of [the page on unreduced lattice folds](../recursion/unreduced-lattice-folds.md), with $\iota=\delta^2$ and $\lambda_0=m^2$. It gives $(L-1)/2$ phase gates on $E$, of two uses each, and as many on $D$. Measuring $E$ afterward takes one more use, and accepts with the operator displayed. That lemma's proof shows that $1-\delta^2\le a\le 1$ on $[m^2,1]$, and that $a$ is concave on $[0,m^2]$, where it rises from 0 to $1-\delta^2$ with initial slope $\theta=L\tanh\alpha/m$.

So $a$ lies above its chord and below its tangent at 0, and $\theta m^2\le\alpha\tanh\alpha$, which is (a). Part (b) follows from $\tanh x\le x$. In (c), $`\alpha<45.06`$, so $`m^2<1.003\mu`$. By (a), the product is at most $`m^2/(4(1-\delta^2))<\mu`$ for $\xi\le 1$, and at most $\delta^2$ beyond. ∎

For us a use costs two runs of the last move, one forward and one backward. In the next theorem the levels are those for $\delta^2=0.05$.

**Theorem 2 (additive loss, one copy).** Let $`\mathrm{adv}_m`$ be the advantage of a hop for quantum time $T_0+(4.4/m+4)T_1$, and let $`\mathrm{wit}_m`$ be the success of $Z$ when amplified by $6.4/m+4$ runs. For $`0<m_0<1`$,

```math
\kappa\varepsilon\le\nu+m_0+\int_{m_0}^1\Big(\frac{4.5\,\varepsilon_L}{m^2}+2.22\,\mathrm{wit}_m+1.053\,S\,\mathrm{adv}_m\Big)dm,
```

where $m$ is rounded down to a level inside the parentheses.

*Proof.* The square root is operator monotone, so $`M_v\le|Y|=\sqrt{Y^{*}Y}`$. Treating $|Y|$ as an observable, we get $`\kappa\varepsilon-\nu\le\int_0^1\Pr[|Y|\ge m]\,dm`$. Rounding $m$ down can only raise this probability, so it is enough to bound it at a level $m$.

At $\delta^2=0.05$ we have $`\alpha<2.179`$ and $`1<\alpha\tanh\alpha<2.124`$. So the test of Lemma A takes at most $2\alpha/m\le 4.4/m$ runs, and its acceptance lies between $0.95\min(1,\xi)$ and $`\min(1,2.124\,\xi)`$. By the lower bound and hiding, $0.95\Pr[|Y|\ge m]$ is at most $`S\,\mathrm{adv}_m`$ plus the test's acceptance on the ideal pair.

The function $\gamma(\xi)=2\xi/(1+\xi)$ lies between $\min(1,\xi)$ and twice that. It is operator concave, operator monotone, and subadditive on commuting terms. So step (3) bounds the ideal acceptance by $`4.25\,\varepsilon_L/m^2+\langle\gamma(2.124\,Z^{*}Z/m^2)\rangle`$. Now amplify $Z$ by Lemma A(b) with $m'=m/\sqrt{2.124}$, which takes at most $6.4/m+4$ runs. By Lemma A(a), the last term is at most $`2\,\mathrm{wit}_m/0.95`$. ∎

To put this in bits, assume that quantum distinguishers for a hop have time over advantage at least $2^{\lambda}$. Assume also that quantum algorithms that find a witness satisfying $f$, on the ideal pair, have time over success at least $C$. Let $\varepsilon_L\le 2^{-20}$, $m_0=2.12\sqrt{\varepsilon_L}$ and $\mathcal{I}=\ln(1/m_0)+2$. Rounding raises $1/m$ by at most $`2/\alpha<0.92`$, and the integral comes to

```math
\kappa\varepsilon\le\nu+4.3\sqrt{\varepsilon_L}+2^{-\lambda}S\big(1.06\,T_0+4.7\,\mathcal{I}\,T_1\big)+\big(2.3\,T_0+14.3\,\mathcal{I}\,T_1\big)/C.
```

Only the PCP's error is still under a root. We call $`\log_2(4.7\,\mathcal{I}S/\kappa)`$ the *loss* in bits, and $(\nu+4.3\sqrt{\varepsilon_L})/\kappa$ the *statistical term*.

This bounds the probability that a proof is accepted and satisfies $f$. On a ledger this suits theft, where $f$ recognizes a spend of the victim's note and a witness is hard to find. It does not give supply integrity, the guarantee that no value is created, because that needs a witness for every accepted proof.

The bound is for one proof, and $n$ attempts multiply it by $n$ if each has fresh secrets $v$, or its own slot as in Section 4. Key first, fresh masks are enough until a verdict has been shown. After that the decryption key must be fresh too: the verdict depends on it, and IND-CPA security does not cover a prover that has seen one. Any other party that reacts to $\tau$ or $B$ must be simulated, or run in superposition as part of the prover, and the reduction may need $T_1$ qubits.

### A classical reduction for false statements

A classical prover can be rewound, so repetition can take the place of amplification. Accepted runs give values that cluster around $P$, and we can see a cluster without knowing its center.

**Theorem 3 (classical reduction).** Fix a false statement and a classical prover, and take the norm test with its Gaussian. Let $\varepsilon'\ge 2^{-56}$ and $m=\kappa^4\varepsilon'/8-\nu>0$. Then, over $v$ and the state,

```math
\Pr[\langle\mathrm{Acc}_v\rangle\ge\varepsilon']\le 1.12\,\big(\varepsilon_L/m^2+2^{-64}+S\,\mathrm{adv}\big),
```

where $\mathrm{adv}$ is the advantage of the following classical distinguisher. It runs the last move $\lceil 125/\varepsilon'\rceil$ times on one $u$. It outputs 1 if the state holds the false statement, and 94 runs pass $\mathrm{Dec}$ and have values $U-\Delta\Lambda\langle t,y\rangle$ within $2\beta$ of one of them.

*Proof.* If $`\langle\mathrm{Acc}_v\rangle\ge\varepsilon'`$, then with probability at least 0.9 there are 94 accepted runs, and their values are all within $\beta$ of $P$. Now take the ideal pair, and add to $\mathrm{Dec}$ the predicate that the statement is the false one, so that $Z=0$. If no ball of radius $2\beta$ catches a run that passes $\mathrm{Dec}$ with probability $\varepsilon'/8$, a Chernoff bound for each possible center shows that the output is 1 with probability at most $2^{-64}$. If some ball does, use its center for $P$ in step (1). Since $F\ge\kappa^4$ on the ball, $\Vert Y\psi'\Vert\ge m$. By step (3) and Markov's inequality, that has probability at most $\varepsilon_L/m^2$. ∎

If $m>0$ throughout, integrating over $\varepsilon'$ from $2^{-56}$ to 1 bounds $\varepsilon-2^{-56}$. If classical distinguishers have time over advantage at least $2^{\lambda}$, and $S=126$ as in the instance of Section 5, the reruns contribute about $2^{19}T_1/2^{\lambda}$, a loss of 19 bits. Comparing every pair of values, at one step each, adds about $2^{76}/2^{\lambda}$.

The floor $2^{-56}$ serves only to fix the term $2^{-64}$, which the proof gives as $2^{-120}/\varepsilon'$ for any $\varepsilon'$. Take a floor of $2^{-80}$ instead, at the sizes of Section 5 and with $\lambda=182$, the classical core-SVP cost. The comparisons then add $2^{100}/2^{\lambda}=2^{-82}$, and $\varepsilon$ is at most about $2^{-80}$ while $T_0+T_1$ is below $2^{78}$.

### A witness for every accepted proof

If the prover's state can be copied, an extractor can work on a copy while the real run goes ahead. Let $\mathrm{Fail}$ be the probability that the verifier accepts and the extractor finds no witness.

**Theorem 4 (quantum extractor).** Let the state before the last move be a computational basis state, both in the game and in the ideal pair, as a classical prover's is. Let $\mu>0$, and let the extractor amplify $Z$ on a copy of the state and on the coset of $u$, by Lemma A(c) with this $\mu$. If $`\kappa\,\mathrm{Fail}\ge\nu`$, then

```math
(\kappa\,\mathrm{Fail}-\nu)^2\le\mu+2^{-128}+\varepsilon_L+2S\,\mathrm{adv},
```

where $\mathrm{adv}$ is for quantum time $T_0+(90/\sqrt{\mu}+6)T_1$.

*Proof.* Count the known state among the ancillas of Lemma A. The extractor then takes at most $90/\sqrt{\mu}+4$ runs, and fails with probability $1-a(\Vert Z\psi\Vert^2)$, which depends only on the state and the coset. Repeat the proof of Theorem 1 with this probability as a weight. In step (2), the distinguisher runs the extractor first, and outputs a random bit if it succeeds. In step (3), Lemma A(c) bounds the weighted $\Vert Z\psi'\Vert^2$ by $\mu+2^{-128}$. ∎

This is lossy. With $T=T_0+T_1$, balancing $\mu$ against the running time bounds $\mathrm{Fail}$ only by a multiple of the cube root of $ST/2^{\lambda}$, besides the statistical terms. At the sizes of Section 5, with $\lambda=165$ and $T=2^{33.4}$ for computing one key, the bound is about $2^{-28}$ for one proof, and the extractor runs the last move $2^{46}$ times. The bound reaches 1 at $T=2^{117}$, or when summed over $2^{28}$ proofs. An additive bound is an open problem.

A promising route, header first, is to test each $U_k$ separately, as in the parallel repetition of [Canetti, Halevi and Steiner](https://eprint.iacr.org/2004/329). The reduction would make all but one of the $B_k$ itself, and keep the runs that pass their tests. With those well chosen, the remaining test should pass with probability about $\varepsilon^{1/K}$, which costs far less to square than $\varepsilon$.

Header first, the prover commits before it has seen anything of the mask. That also allows a classical extractor, which searches for a large Fourier coefficient. Its bound is asymptotic, and gives no useful level of security at the sizes of Section 5.

**Theorem 5 (classical extractor, header first).** Let the state be classical and independent of $v$. Let $v$ be the sum of two independent samples from a distribution $\chi$, let $u$ and $P$ be linear in $v$, and let $u(v)$ be pseudorandom in $G$ for $v\sim\chi$, by $S$ hops. Let $`\eta^2>\sqrt{2}\,\varepsilon_L`$ and $\mu>0$. For a classical prover there is a classical extractor with

```math
\kappa\,\mathrm{Fail}\le\eta+\mu+\nu+16S\,\mathrm{adv}/\eta^4+\mathrm{negl}.
```

It and the reduction take time polynomial in $1/\eta$, $1/\mu$ and $\log|G|$.

*Proof.* Fix the state. By step (1), $\kappa\langle\mathrm{Acc}\rangle-\nu$ is at most the mean over $h$ of $`|\mathbb{E}_v\,\omega^{-\langle h,P\rangle}\bar{\Psi}_h(u(v))|`$. Take an $h$ for which this is at least $\eta$, and consider the product

```math
\bar{\Psi}(u_0+u_1)\,\bar{\Psi}(u_0+u'_1)^{*}\,\bar{\Psi}(u'_0+u_1)^{*}\,\bar{\Psi}(u'_0+u'_1).
```

When the four points are masks from $\chi$, the phases from $P$ cancel, and Cauchy–Schwarz, used twice, shows that the mean is at least $\eta^4$. When they are uniform, the mean is $\sum|\widehat{\bar{\Psi}}|^4\le\max|\widehat{\bar{\Psi}}|^2$, with the transform now taken over all of $G$.

One run at each of the four points gives a bit whose mean is half of 1 plus the real part of this product. So a distinguisher can draw a state and an $h$, and estimate the gap between the two means by itself. If the estimate exceeds $\eta^4/4$, it outputs the bit for its four challenge points, and otherwise a random bit. It gains half the gap wherever it tries, and four points take $4S$ hops. So the gap exceeds $\eta^4/2$ only for a mass $`16S\,\mathrm{adv}/\eta^4+\mathrm{negl}`$ of states and $h$. Elsewhere, some coefficient has size at least $\theta=\eta^2/\sqrt{2}>\varepsilon_L$. It is an average of coefficients on cosets of $N$, at one frequency $X$. By step (3) these have size at most the fraction of $\tau$ at which $\pi_X$ passes, so $\pi_X$ holds a witness.

That coefficient has size at least $\theta/2$ for a fraction $\theta/2$ of the $\tau$. For fixed $h$ and $\tau$, it is also a coefficient of $\Phi$ as a function of $(B,t)$, and one run evaluates $\Phi$ at any point. So the extractor draws $h$ and $\tau$, lists the coefficients of $\Phi$ of size at least $\theta/2$ by the algorithm in Theorem 7 of [Galbraith, Laity and Shani's survey](https://eprint.iacr.org/2016/682), and tests their vectors.

Call $h$ *good* for a state if the mean above is at least $\eta$ and the gap is at most $\eta^4/2$. If the good $h$ have mass at least $\mu$, then $1/(\mu\theta)$ draws, times a security parameter, find a witness except with negligible probability. Otherwise $\kappa\langle\mathrm{Acc}\rangle-\nu$ is at most $\eta+\mu$, plus the mass of $h$ with a larger gap. Average over the states. ∎

## 4. An LWE instance

We take $p=2^{31}-2^{24}+1$ and a square program, with $\tau$ in an extension of $`\mathbb{F}_p`$ and outside its proper subfields. The vector $\pi$ holds as many random blinding terms as the degree of the extension. They are the coefficients of a polynomial, which we multiply by the one that vanishes at the gates' points and add to the polynomial that is squared. This hides the first answer, and only that answer is sent, since it determines the second.

The prover draws $x$ from the discrete Gaussian of parameter $\rho_0$ on $\pi+L_0$, where $L_0=p\mathbb{Z}^{\ell}\times\mathbb{Z}^{\mathrm{pad}}$ has some extra coordinates for padding. It sets $d=A_1^Tx\bmod q_1$, where $p$ divides $q_1$. As in Section 2, the key is $`B_{1,k}=A_1s_k+e_k+(q_1/p)Qt_k`$. The prover computes $`\upsilon_k=\langle B_{1,k},x\rangle+e_k^{*}`$, adding noise $`e_k^{*}`$ of its own for privacy.

### Shrinking the header

The entries of $x$ are about as large as $p$, so $q_1$ must be large, and $d$ is long. But the verifier never needs $d$ itself. It needs only the inner products $\langle s_k,d\rangle$, and opening inner products is just what the protocol does. So we apply it again. The prover writes the top bits of $d$ as digits $w$, so that $Jw\approx d$ for a fixed matrix $J$. The LWE secrets are short, so dropping low bits barely changes an inner product with one. The key gains a second level,

```math
B_{2,kj}=A_2s'_{kj}+e'_{kj}+\lfloor(q_2/q_1)\,8^jJ^Ts_k\rceil,\qquad 0\le j<10,
```

where each entry is rounded up or down at random, without bias. Its inner product with $w$ is close to $`\langle s'_{kj},A_2^Tw\rangle`$ plus a rescaled $8^j\langle s_k,d\rangle$. This trades $d$ for the digest $A_2^Tw$, which can be much shorter because the digits are small. A third level repeats the step on $A_2^Tw$, with bits $w'$ for digits and $`s'_{kj}`$ in place of $8^js_k$. Both $q_2$ and $q_3$ are powers of 2, and enough bits are dropped that this level needs no rounding. The header is the top bits of the last digest $A_3^Tw'$. The prover's $`U_{kj}`$ is $8^j\upsilon_k$, minus the inner product at the second level, plus that at the third, each as a fraction of its modulus. The terms in $d$ and $A_2^Tw$ cancel, so the verifier can check $`U_{kj}`$ from the header and $y$.

Of each $`U_{kj}`$ the prover sends no more than a few top bits. They reveal only the top bits of $\langle t_k,y\rangle$, and the multiples $8^j$ are there to deal with this. With each multiple, three more bits reach the top, and ten of them suffice for a 31-bit field. The game of Section 2 has $W=10K$, $`g_k=\sum_jh_{kj}8^j`$ and $q=2^{64}p$, a multiple of all the moduli. Hiding follows from a chain of hops, one for each LWE secret, working down from the third level, and it does not depend on the rounding. For a hop, LWE must hold under the distribution of the secrets being used. There are $S=K+10K+10K$ hops.

### The honest noise

The size of $z$ is controlled in two ways. Although digits and dropped bits are not centered, the verifier knows the secrets and noise that they multiply. It therefore moves their means into $P$, which leaves only the centered parts $`\bar{w},\bar{w}'`$ and $\epsilon_1,\epsilon_2,\epsilon_3$, with $\epsilon_i$ holding the bits dropped from the digest of level $i$. In addition, before truncating $`U_{kj}`$ to $b$ bits, the prover adds a uniform public offset, drawn with $\tau$ as part of the challenge, that the verifier later subtracts. The truncation error $`o_{kj}`$ is then uniform on an interval of length $2^{-b}$ and independent of everything else. Soundness is unaffected, because the offset merely relabels the prover's replies. Denoting by $r'$ the rounding errors in $B_2$, we have

```math
\frac{z_{kj}}{q}=8^j\,\frac{\langle e_k,x\rangle+e_k^{*}+\langle s_k,\epsilon_1\rangle}{q_1}-\frac{\langle e'_{kj}+r'_{kj},\bar{w}\rangle+\langle s'_{kj},\epsilon_2\rangle}{q_2}+\frac{\langle e''_{kj},\bar{w}'\rangle+\langle s''_{kj},\epsilon_3\rangle}{q_3}+o_{kj}.
```

Since an honest prover's vectors do not depend on the secrets, we treat them as fixed. A variable is $c$-subgaussian if its moment generating function at $a$ is at most $\exp(ca^2/2)$. For a centered binomial variable of variance $\sigma^2$ the constant is $c=\sigma^2$, and for $`e_k^{*}`$ it is $`c=\rho^{*2}/2\pi`$. Conditioned on $s_k$, an entry of $r'$ has $c=1/4$, while $`o_{kj}`$ has $c=4^{-b}/12$. Taking the expectation over the third level first and over the first level last yields $`\mathbb{E}\exp\langle a,z/q\rangle\le\exp(a^TMa/2)`$. The matrix $M$ is a multiple of the identity, contributed by the last three terms, plus one rank-one matrix for each $k$, in the direction $`(8^j)_j`$. Averaging over a Gaussian $a$ then yields $`\mathbb{E}\exp(\theta\Vert z/q\Vert^2)\le\det(I-2\theta M)^{-1/2}`$, from which Markov's inequality produces $\beta$.

Each entry of $M$ is a sum of the constants $c$ multiplied by squared norms of the prover's vectors. To control $\Vert x\Vert$ we use [Banaszczyk](https://doi.org/10.1007/BF01445125)'s tail bound. According to Theorem 6 below, the digest $d$ is close to uniform modulo $q_1$. The other two digests are uniform over the choice of $A_2$ and $A_3$ as soon as $w$ has an odd entry and $w'$ has a unit entry. The digits and the dropped bits are therefore controlled by Bernstein's inequality. Were $p$ equal to $2^{31}$, the digits of $d$ would be uniform; as it is, the probability of any event is larger by a factor of at most $2^{31}/p$ for each entry of $d$. Every entry of $`\bar{w}'`$ equals $\pm 1/2$. If several verifiers add their keys together, their constants $c$ add as well.

### Slots

Several provers can share one key, with each prover occupying a separate *slot*. The third level then works over polynomials modulo $\mathsf{X}^{n_s}+1$, where the number of slots $n_s$ is a power of 2, and its hops assume module LWE. The first two levels keep their form. Prover $i$ hands its bits $`w'_i`$ to a *packer*, and the packer forms $`w'=\sum_i\mathsf{X}^iw'_i`$. The digests sum to one header $A_3^Tw'$, and the header is only as long as the LWE dimension requires. The packer sends back the inner products of $w'$ with the third level of the key, and prover $i$ works with the coefficient of $\mathsf{X}^i$ in each. The noise $e''$ now meets $n_s$ times as many bits. Even a prover that corrupts the packer and the other slots is, for the checks of one slot, a prover in the game of Section 2, provided that no verdict on any slot is shown before all slots have answered.

### Opening a proof in public

Only the holder of the secrets can check a proof. But a key is used once, so its secrets can be published afterward. With a chain to timestamp the messages, anyone can then repeat the check. To spread the trust, a fixed set of verifiers add their keys together. One use of a key is a *period*, and $H$ is a random oracle:

1. Each verifier commits to a seed for its key and to a share of the challenge. A commitment hashes the verifier's number, so that nobody can open a copy of another's. The list of commitments is $R_0$.
2. Provers post their statements and headers, which enter the salted leaves of a hash tree with a timestamped root.
3. The verifiers open their shares, which fixes $\tau=H(R_0,\text{shares})$, and release the key, or the rest of a split key.
4. Each prover posts a salted hash of the period, its slot number and $(y,U)$, as a leaf under a second root.
5. The verifiers open their seeds. Each prover recomputes the key, and then opens its hash.

The order matters. A prover that saw $\tau$ before fixing its header could forge a proof, and a key released at two values of $\tau$ gives away $t$. Sent in the clear, $(y,U)$ could be mauled. Without the slot number, another prover could copy a statement, header and hash, and later repeat the opening, with no witness of its own. The salted hash also keeps $U$ private until the key is known to be well formed. For such a key, $\upsilon$ is determined by the secrets, $d$, the answer and the noise $`E^Tx+e^{*}`$, where $E=(e_k)$. These reveal almost nothing.

**Theorem 6 (privacy of one opened proof).** Let $A_1$ have independent uniform entries modulo $q_1$, and suppose that $x\mapsto A_1^Tx$ is onto from $L_0$. Let $L_1$ be its kernel, and $\eta_1$ the smoothing parameter of $L_1$ at error $\delta_1$. Let $\pi$ be valid, with uniform blinding terms, let $`\rho_0\ge\sqrt{2}\,\eta_1`$, and let $`e^{*}`$ be a discrete Gaussian of parameter $`\rho^{*}\ge\sqrt{2}\,\eta_1\beta_E`$. Take $\tau$ in no proper subfield, and any integral $(s,t,E)$, even chosen after $d$, with $E$ of operator norm at most $\beta_E$. Then the joint distribution of $d$, the answer and $`E^Tx+e^{*}`$ is pointwise within a factor $(1+\delta_1)/(1-\delta_1)$ of the following one, which does not depend on $\pi$. The digest $d$ and the answer are uniform, and the noise is the discrete Gaussian on $\mathbb{Z}^K$ with squared parameter $`\Sigma=\rho_0^2E^TE+\rho^{*2}I`$.

*Proof.* Fix $\pi$, with its blinding terms, and fix $E$. Given $d$, the vector $x$ ranges over a coset of $L_1$. Completing the square writes the probability of $d$ and a noise value $n$ as a constant times $\exp(-\pi n^T\Sigma^{-1}n)$, times the mass of a shift of $L_1$ at squared parameter $`(I/\rho_0^2+EE^T/\rho^{*2})^{-1}\ge\eta_1^2I`$. By smoothing, that mass is the same for all shifts, up to a factor $1\pm\delta_1$. Since the probabilities sum to 1, the constant is the stated distribution's, up to the same factor. The bound holds for each $E$ at each $d$, so $E$ may depend on $d$. The blinding terms are uniform, and for every such $\tau$ they map bijectively to the answer. ∎

Padding makes $L_1$ about as smooth as $L_0$. Let $A_1$ have $n_1$ columns, and let $q_1=2^ap$. The error at parameter $\eta$ is the Gaussian mass, at parameter $1/\eta$, of the nonzero points of the dual lattice $`L_0^{*}+A_1\mathbb{Z}^{n_1}/q_1`$. At $\eta=5.75p$ and $\ell\approx 2^{17}$, the points of $`L_0^{*}`$ have mass about $2\ell\exp(-\pi\,5.75^2)=2^{-131.9}$. A vector of order $r>1$ in $`\mathbb{Z}_{q_1}^{n_1}`$ shifts each coordinate independently, by a uniform multiple of $1/r$, and there are at most $r^{n_1}$ such vectors. For $r=p$, the shift leaves the first $\ell$ coordinates in $`L_0^{*}`$, and each padding coordinate has mean mass about $1/p$, so these vectors add $`p^{n_1-\mathrm{pad}}`$ on average. For $r=2^c$ or $2^cp$ with $c\ge 1$, each of the first $\ell$ coordinates has mean mass about $\max(2^{-c},1/5.75)$, which at our sizes outweighs the further $2^{cn_1}$ vectors. With nine more padding coordinates than columns, the mean excess is $2^{-278.9}$. By Markov's inequality, $\delta_1$ is still $2^{-131.9}$ for all but a fraction $2^{-128}$ of the $A_1$. The map is then onto as well, since otherwise some nonzero vector would have its shift in $`L_0^{*}`$, and add a mass of 1. Expanding $A_1$ from a seed puts the theorem in the random-oracle model.

The blinding covers only one point. Each opening of the same $x$ at a further point gives as many linear equations in the wires, over $`\mathbb{F}_p`$, as the degree of the extension. A prover that is restored from a backup must therefore never reuse $x$ under a new challenge. Following [Canetti, Goldreich, Goldwasser and Micali](https://eprint.iacr.org/1999/022), we tie its randomness to the verifiers' commitments by a PRF.

**Theorem 7 (privacy under resets).** Let $\mathsf{id}=(\text{parameters, circuit, tables, period},R_0,\text{statement, wires})$, and suppose that:

- Keys are derived from the seeds and the public part of $\mathsf{id}$, and never from a root.
- The prover holds a uniform secret key for a PRF, which its backups keep. It derives $x$, the blinding terms and $`e^{*}`$ by the PRF from $\mathsf{id}$. It salts every leaf, deriving the salt by the PRF from $\mathsf{id}$, the step and its whole view so far, shares included.
- The prover answers only if the shares open $R_0$. It opens its hash only if the seeds do too, the key that it read recomputes, $\Vert E\Vert\le\beta_E$ and the proof verifies.
- The hypotheses of Theorem 6 hold, with $\tau$ drawn outside the proper subfields.

Let an attacker play all the other parties, reset the prover at will, and make $Q_H$ classical queries to $H$. A simulator that programs $H$, and is told only the statements and when an $\mathsf{id}$ repeats, produces a view that the attacker tells from the real one with advantage at most

```math
\mathrm{PRF}+\mathrm{CR}+\frac{2\delta_1}{1-\delta_1}\,\#\mathsf{id}+Q_H2^{-|\mathrm{salt}|}\,\#\text{leaves},
```

where $\mathrm{PRF}$ and $\mathrm{CR}$ are the advantages against the PRF and against collision resistance.

*Proof.* (1) Replace the PRF by a random function. Each $\mathsf{id}$ now has its own independent $x$, blinding terms and $`e^{*}`$, and each view has its own salt. A view that repeats gets the same reply.

(2) Stop if two queries to $H$ collide. Until then, the shares and seeds that open $R_0$ are the same in all runs. So $\mathsf{id}$ fixes $\tau$ in every run that reaches step 4, and $(s,t,E)$ and the whole key in every run that passes the checks of step 5.

(3) Replace each leaf by a uniform string. When the prover opens it, draw the salt and program $H$ there. This changes nothing unless the attacker has queried $H$ on a leaf's salt before its opening, which gives the last term. A reply computed from a malformed key is never opened, so it is no longer used.

(4) What remains uses the witness in two places. At step 2 the prover shows functions of $d$. At step 5, with $\Vert E\Vert\le\beta_E$, it has $`\upsilon_k=\langle s_k,d\rangle+(q_1/p)\langle t_k,y\rangle+(E^Tx+e^{*})_k`$, and the first answer determines $y$ because $\pi$ is valid. So $(y,U)$ and the decision to open are functions of the triple of Theorem 6 and of the attacker's messages. For each $\mathsf{id}$ in turn, replace that triple by the distribution of Theorem 6, at a statistical distance of at most $2\delta_1/(1-\delta_1)$. The simulator draws $d$ at step 2. It draws the answer and the noise when valid seeds first appear, and reuses the triple in later runs. ∎

For soundness in public, we want a witness for every proof that a ledger ever accepts. The next theorem reduces this to extraction from one slot, and takes that extraction as a hypothesis. Whether our instance meets it is open. Theorem 4 would have to read the oracle in superposition. Theorem 5 needs the noise split in two and the key's levels brought to one modulus. For that, the upper levels' noise needs a part with uniform residues, which noise at our widths does not supply.

**Theorem 8 (a ledger, given an extractor for one slot).** Consider classical provers, a programmable oracle, and a ledger that accepts only these proofs, made header first. Assume that one slot has a classical extractor in the game of Section 2, working from the prover's saved state, whose $\mathrm{Fail}$ can be made any inverse polynomial in polynomial time. Suppose that:

- The verifiers are corrupted statically. An honest one uses fresh seeds, draws $t$ from its seed by an oracle query of its own, computes $Q(\tau)$ itself, and validates its own view of the chain.
- The root of headers and statements covers $R_0$. Each slot's answer has one leaf, which hashes the period and the slot number with the salt and $(y,U)$. It sits at a fixed position in a tree of capped depth, which closes at a fixed block height.
- The shares, and later all the seeds, are opened only once the root before them is $\mathcal{L}$ blocks deep. Write $\text{rollback}$ for the probability of a deeper fork.

Then for $n$ slots, an extractor with time polynomial in $n$, $Q_H$ and $1/\varepsilon_0$ finds witnesses for all accepted proofs of malicious provers, except with probability

```math
\varepsilon_0+\text{periods}\cdot\big(\Pr[\text{no verifier is honest}]+2\,\text{rollback}\big)+Q_H\big(2^{-|\mathrm{leaf}|}+2^{-|\mathrm{seed}|}+2^{-|\mathrm{share}|}\big)+\mathrm{CR}+\mathrm{negl}.
```

*Proof sketch.* Read the corrupt verifiers' seeds from the oracle queries behind $R_0$. Their terms in the header go into $P$, and their terms in $y$ come off $U$, which leaves the game of Section 2 against an honest verifier. Honest provers show only uniform headers and hashes until the seeds open. Their leaves open only in their own slots, so a malicious prover's $(y,U)$ can be read from an oracle query that the attacker made before the second root. A later query can match only the one leaf that it names. Program the honest share to set $\tau$ and the query for $t$ to set $t$, and extract from each slot's saved state separately, so that no extraction runs inside another. ∎

## 5. What it costs

The circuit for these figures has $2^{16}$ squarings. A cube needs three squarings, which puts the circuit at 147 calls of Poseidon2 over $`\mathbb{F}_p`$ at width 16, with 8 full and 20 partial rounds. The statement is a small one. It does not include a payment's signature check, nor the proof that its notes had not been spent earlier.

Our parameters are $K=6$, a degree-10 extension, a split key and 16 verifiers. Secrets and noise follow a centered binomial distribution with variance 1, the same choice ML-KEM-768 makes. The moduli and digits put a short proof ahead of a short key. We set each dimension to the smallest multiple of 16 that reaches [ML-DSA-65's BKZ block size of 624](../../conventions.md#lattices).

| Level | Modulus | Dimension | Rows | Block size | Bits kept of each digest entry |
|---|--:|--:|--:|--:|---|
| 1 | $2^{47}p$ | 4,736 | 135,847 | 625 | 42 of 78, in digits of 11 bits |
| 2 | $2^{27}$ | 1,696 | 18,944 | 631 | 14 |
| 3 | $2^{15}$ | 976 | 23,744 | 633 | 11 |
| 1, packed | $2^{47}p$ | 4,736 | 135,847 | 625 | 42 of 78, in digits of 6 bits |
| 2, packed | $2^{22}$ | 1,392 | 33,152 | 629 | 14 |
| 3, packed | $2^{17}$ | 1,088 | 19,488 polynomials | 627 | 12 |

Each $`U_{kj}`$ is 6 bits long, or 4 bits with 16 slots packed. The block sizes come from [a script](../../code/short-proofs/weak-linear-pcps/params.py), which also works out the bound $\beta$ of Section 4 for a completeness error of $2^{-40}$ and the quantities that depend on it. For one proof $\beta=0.309\,q$, and choosing $\rho=5$ sets $\kappa=2^{-10.85}$ and $\nu=2^{-139.3}$. The PCP's error is around $2^{17}/p^{10}\approx 2^{-293}$, and this makes $\mathcal{I}\approx 103$. The loss in Theorem 2 is $\log_2(4.7\cdot 103\cdot 126)+10.85=26.7$ bits for $S=126$. Theorem 1, with its square root, would instead cut the bits of security in half. The header is short thanks to the small $\kappa$, which allows a small last modulus.

[The program](../../code/short-proofs/weak-linear-pcps/README.md) carries out the five steps of a period at these sizes and encodes all proofs and keys. Its check refuses a statement or a coordinate of $y$ that is not reduced modulo $p$. We report the median of three runs for each time, on one core of a Xeon Platinum 8375C.

| | One proof | 16 slots packed |
|---|--:|--:|
| Loss in Theorem 2, for one slot | 26.7 bits | 27.0 bits |
| Statistical term | $2^{-128.4}$ | $2^{-128.1}$ |
| Header | 1,342 bytes | 1,632 bytes, shared |
| Answer and $U$ | 84 bytes | 69 bytes |
| Per proof | 1,426 bytes | 171 bytes |
| Key | 14.5 MB | 53.2 MB |
| Each verifier, before the challenge | 3.0 s | 4.6 s |
| Each verifier, after the challenge | 62 ms | 59 ms |
| Prover, up to its header | 1.4 s | 1.4 s |
| Prover, after the challenge | 46 ms | 46 ms |
| Prover, at the opening | 3.3 s | 6.4 s |
| Checking one proof | 0.07 ms | 0.03 ms |

The key in the table is the sum of the 16 verifiers' keys, each of the same size, so they publish 231 MB in all, or 851 MB with slots packed. The residues of $B_1$ modulo $p$, outside the padding, are the only part that has to wait for the challenge. They make up 3.0 MB of a key, packed or not. The tables of $Q(\tau)$ account for most of the time after the challenge. A packed prover also sends the packer 2,436 bytes, and the packer works for 0.2 s altogether.

A public opening adds 128 bytes to each proof: two leaves and two salts. The verifiers' commitments, shares and seeds add 2,048 bytes to each period, which one proof bears alone and 16 slots share at 128 bytes each. The time to check starts from the expanded secrets and the tables of $Q(\tau)$. An outsider first expands the 16 seeds, once a period. That takes under 1 s, or under 3 s with slots packed: the prover's time at the opening covers 16 expansions and one key, and a verifier's time before the challenge covers one of each.

Theorem 6 makes each proof private to within about $2^{-131}$. The program's Gaussian sampler stores 63 probabilities to 112 bits, which moves one sample by at most $4\cdot 63\cdot 2^{-112}\approx 2^{-104}$, with the factor 4 for rounding and rejection. Over the $2^{17}$ samples of a proof, it stays within about $2^{-87}$ of exact sampling.

We treat the quantum core-SVP cost at block size 624, which is $2^{165}$, as time over advantage. With that reading, $\lambda=165$, and 138 bits remain after the loss of about 27. That figure is for a false statement that is fixed in advance or that $f$ recognizes, where the term in $C$ vanishes. For theft that term loses $\log_2(14.3\cdot 103)+10.85=21.4$ bits, which leaves about 107 if $C=2^{128}$, as for a quantum search for a 256-bit key.

Five things qualify the figure of 138. It takes the verifier's secrets and $\tau$ as truly random, while the program expands them from 32-byte seeds and shares, hashed into $R_0$, and a quantum search for an honest verifier's seed takes about $2^{128}$ hash queries. A block size counts the primal attack alone, and on [the binomial and ternary instances that we price](../../conventions.md#lattices), which do not include these, dual and hybrid attacks take 4 to 13 classical bits off. Under the measure of [Micciancio and Walter](https://eprint.iacr.org/2018/077), which squares advantages, the hops lose about $2(\log_2S+1)$ bits instead of $\log_2S$. The loss then grows by $\log_2S+2=9$ bits to about 36, so 129 remain. Computing a key also needs about $2^{33.4}$ multiplications, which count toward $T_1$. This puts a floor of $2^{-105}$ under the LWE term of the bound. Finally, slots accumulate. The statistical term grows to about $2^{-100}$ over $2^{28.5}$ slots, or twelve years at one slot a second. The floor under the LWE term grows to about $2^{-77}$, or $2^{-75}$ with slots packed, and stays the larger of the two.

Lattice arguments for a designated verifier can also be non-interactive, under a knowledge assumption. For $2^{16}$ R1CS constraints, which are more general than squarings, [Ishai, Su and Wu](https://eprint.iacr.org/2021/977) report 15.2 kB with a reference string of 0.19 GB. LUNA, by [Steinfeld et al.](https://eprint.iacr.org/2022/1690), takes 5.6 kB with 2.06 GB, and LUNA+, by [Kume, Steinfeld, Sakzad and Yassi](https://eprint.iacr.org/2026/1639), takes 4.2 kB with 0.54 GB. Our key serves one period, while the reference string of Ishai, Su and Wu can be reused for many proofs if the provers do not learn the verdicts.

## 6. Limits and open questions

A verifier with secrets gives no *block proof*, the one proof by which anyone can check a block's payments. Public opening lets an outsider repeat the check, but the outsider must still trust the verifiers as it would a notary: at least one must be honest, and the chain must include messages and keep them final. If all the verifiers are corrupt, they can create value unseen. A fork deeper than $\mathcal{L}$ blocks also lets a prover create value.

The protocol is awkward to run, too. Provers must act three times, and one silent verifier wastes a period. Sixteen verifiers release 3 MB each after the challenge, far more than a block holds, and nobody can prove that one part was withheld. A slot carries no proof or fee when it is claimed, so junk slots raise both the packed sizes and the soundness bound.

The alternative that comes to mind first is a committee that checks ordinary proofs and signs them, and nothing more. It uses no one-time keys and runs in one round. Its costs fall on the provers' uploads and on the verifiers' time. A batch proof does away with trusted parties entirely.

Several questions remain:

- Our challenge $\tau$ is ideal. Does Theorem 1 extend to several public challenges before $B$, with $\varepsilon_L$ the error of the interactive proof? Does it extend to a $\tau$ computed by a hash, at the cost of a factor $Q_H$?
- The frequency $X$ that we extract is neither short nor unique, and extracting it disturbs a quantum prover. Can one copy of the state yield several witnesses?
- Do Theorems 7 and 8 hold against quantum provers and quantum oracle queries, and does Theorem 8 hold with a split key? The reprogramming of [Grilo, Hövelmanns, Hülsing and Majenz](https://eprint.iacr.org/2020/1361) and the online extraction of [Don, Fehr, Majenz and Schaffner](https://eprint.iacr.org/2021/280) are natural tools for the oracle.

## 7. Related work

Short interactive arguments go back to [Kilian](https://doi.org/10.1145/129712.129782). Ishai, Kushilevitz and Ostrovsky (CCC 2007) built arguments with a short prover message from homomorphic encryption and *strong* linear PCPs, which stay sound against nonlinear proofs. We use their commitment protocol as Setty, McPherson, Blumberg and Walfish generalized it for Pepper (NDSS 2012). [Ginger](https://eprint.iacr.org/2012/598) and [Zaatar](https://eprint.iacr.org/2012/622), by Setty et al., use it in that form, and add linearity tests to a weak PCP. [Bitansky et al.](https://eprint.iacr.org/2012/718) draw the distinction between weak and strong, and compile weak linear PCPs with linear-only encryption. [Boneh, Ishai, Sahai and Wu](https://eprint.iacr.org/2017/240) carry that route to lattices, and [Gennaro, Minelli, Nitulescu and Orrù](https://eprint.iacr.org/2018/275) implement it with the square span programs of [Danezis, Fournet, Groth and Kohlweiss](https://eprint.iacr.org/2014/718).

Our square programs are the square arithmetic programs of [Groth and Maller](https://eprint.iacr.org/2017/540). Ishai, Su and Wu also take a linear PCP over an extension field, to keep the characteristic small. Theorem 6 is a leftover hash lemma with leakage, of the kind that [Bourse, Del Pino, Minelli and Wee](https://eprint.iacr.org/2016/381) use for circuit privacy from LWE, and that Steinfeld et al. prove for module LWE to hide the witness in LUNA.

[Döttling, Garg, Goyal and Malavolta](https://eprint.iacr.org/2019/1353) extract classically from a party that sends a digest first, as in our Theorem 5. Levels of digests and late opening appear in LogVOLE, by [Ng, Rindal and Shah](https://eprint.iacr.org/2026/925).
