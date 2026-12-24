# A faster verifier for the unmerged ledger

In [the unmerged ledger](unmerged-ledger.md), every payment keeps its *wallet proof*, the hash-based proof that its wallet made, and every validator checks it. Most of that proof concerns calls of Keccak, the permutation inside SHAKE128. All the calls run the same circuit, so the verifier can work through that circuit once, rather than once per call.

The protocol described below is the ledger's *structured* variant. [Our prototype](../../code/systems/unmerged-ledger/) verifies a payment in 2.0 ms, compared with 20 ms for the ledger's *dense* variant, whose verifier computes separate weights per call. In exchange, a payment grows from 21.6 kB to 22.8 kB. These figures are for two inputs, two outputs, no memo and nullifiers that are never pruned, on one core with AVX-512 and GFNI.

For the interactive protocol, we prove knowledge soundness provided the circuits are correct, and we prove that the witness is perfectly hidden whenever the challenges pass a public test. From these two results we prove that the Fiat–Shamir form, whose prover picks challenges that pass the test and has fresh uniform randomness for each proof, is zero knowledge and simulation extractable for statements that were not simulated, against classical attackers and with a random oracle that is not called inside the circuit. The bounds are small only if the proof's shape has small round errors (bounds on the chance that one try in a round lets a false claim through) and many data rows and, for zero knowledge, the prover rarely gives up.

## The idea

The prover commits to each call's input and to a few of its inner states. The other states are computed from these in *layers*, each a quadratic function of the layer below. The proof starts with a claim about a weighted sum of the top layer's bits. Each *stage* turns it into such a claim about the layer below, until it reaches the committed bits. The verifier has to compute the weights, and if they have no structure, that is one field element for each bit of each layer of each call.

Suppose instead that the calls share one vector of weights $W$, up to a factor for each call. With just two calls, whose current layers are $S_0$ and $S_1$, and in a field of characteristic 2, the claim reads

```math
(1+r)\langle W,S_0\rangle+r\langle W,S_1\rangle=T.
```

Let $U_0$ and $U_1$ be the layers below, and draw the line $U(X)=(1+X)U_0+XU_1$ through them. Apply the layer's formulas to $U(X)$, and weight the results by $W$. This gives a quadratic polynomial $f(X)$, whose values at 0 and 1 are the two inner products. The prover sends $f$, and the verifier checks it against the claim and picks a random $x$.

What is left to prove is the value $f(x)$, and that concerns a single imaginary call, whose lower layer is $U(x)$. A sumcheck over that one call's products reduces it to a linear claim with new weights $W'$:

```math
\langle W',U(x)\rangle=(1+x)\langle W',U_0\rangle+x\langle W',U_1\rangle=T'.
```

This is the shape that we began with, one layer down, and the verifier has computed only one call's weights. With $2^v$ calls, it takes $v$ rounds to blend them into one.

This is [Thaler's](https://eprint.iacr.org/2013/351) proof for data-parallel circuits, with the calls taken first, as [Wahby et al.](https://eprint.iacr.org/2017/242) take them. As in [Gruen's](https://eprint.iacr.org/2024/108) zerocheck, the factors that weight the calls stay out of $f$, which keeps its degree at 2. Hyrax, by [Wahby, Tzialla, shelat, Thaler and Walfish](https://eprint.iacr.org/2017/1132), is a zero-knowledge proof for data-parallel statements from the discrete-logarithm assumption, whose prover sends commitments in place of its messages. [Our standalone proof](../short-proofs/standalone-leaf-proof.md) has the same rounds over calls.

## The protocol

We work in $L=\mathrm{GF}(2^{128})$, as in Section 3 of [the lean payment proof](../short-proofs/lean-payment-proof.md), whose front for Keccak has the dense stages that we replace. The prover commits to an *array* $\Omega$ over $L$. It holds the witness bits, 128 to an element, and uniform *pads*, each of which hides one message, as in the proof system of [Frigo and shelat](https://eprint.iacr.org/2024/2010).

There are $n$ calls, indexed by $`g\in\{0,1\}^v`$ with $v=\lceil\log_2n\rceil$, and all bits of an absent call read 0. A tilde marks the multilinear extension in $g$, so $`\tilde{a}(r)=\sum_g\mathrm{eq}(r,g)\,a(g)`$.

Every call is split into *segments*: runs of rounds that are computed in parallel. Since Keccak's rounds can be inverted, a segment can equally start at a committed state and go backward, which is what [Baum et al.](https://eprint.iacr.org/2026/109) do with their segments. A forward round occupies one layer, while a backward round, of degree 3, occupies two. Where a forward segment and a backward segment have to agree, the state is called a *meet*. The segments are unchanged from the dense front: three forward segments of six rounds and two backward segments of three rounds. The result is six layers, and each layer holds $`N=320\,(3\cdot3+2\cdot2)=4{,}160`$ products per call, since a state has 320 rows of five bits, and a row takes three products going forward and two going backward. The top layer needs only 3,968, since no output reads the last five lanes of the state, which make 64 rows.

The relation's remaining equations, for example those linking the output of one call to the input of another, are its *constraints*. Outputs appear in them only linearly, and any product they contain multiplies witness bits only. A challenge $\tau$ assigns a separate weight to each constraint on a 128-bit word, which folds the constraints, though not the meets, into a single claim

```math
K+R=T.
```

Here $K$ is the Keccak part, $R$ is the rest of what is hidden, including the pads, and $T$ is public. The claim's *error* at $\Omega$ is $\mathrm{err}=K+R+T$. Moving a term between $K$ and $R$, or a public constant to $T$, leaves it unchanged. Each message has a *true value*, the function of $\Omega$ that an honest prover sends, and a hat marks what was actually sent.

### Step 0: one vector of weights for all calls

After $\tau$ we have $`K=\sum_{g,i}d(g,i)\,\mathrm{out}(g,i)`$, where $\mathrm{out}(g,i)$ is output bit $i$ of call $g$. The public weights $d$ follow the wiring between calls, so they differ from call to call. We extend both factors multilinearly in $g$, and run $v$ rounds of the following kind.

**Product round.** This is a padded round of sumcheck. Leaving the next variable free gives a polynomial $m(X)=m_0+m_1X+m_2X^2$ with $K=m(0)+m(1)$. The true values are $m_0+p$ and $m_2+p'$, with new pads $p,p'$. On the challenge $\rho$, put

```math
K\gets m(\rho),\qquad R\gets\rho R+p+(\rho+\rho^2)p',\qquad T\gets\rho T+\hat{m}_0+(\rho+\rho^2)\hat{m}_2.
```

The $v$ challenges form a point $r$, and now $`K=\sum_g\mathrm{eq}(r,g)\,\langle W,\mathrm{out}(g,\cdot)\rangle`$, with the same $W=\tilde{d}(r,\cdot)$ for every call.

The meets join at this point $r$, with no messages of their own. For each meet, pack the 1,600-bit sum of its forward and backward states into 13 elements of $L$. Let $P_w$ be the multilinear extension in $g$ of the $w$-th such element, so that all meets hold exactly when every $P_w$ is zero. On fresh challenges $c_w$, drawn together with the last coordinate of $r$, add $\sum_wc_wP_w(r)$ to $K$. This too is a sum over calls with the factors $\mathrm{eq}(r,g)$, so $K$ keeps its shape.

### Step 1: a stage for each layer

Writing the current layer in terms of the one below gives

```math
K=\sum_g\mathrm{eq}(r,g)\,f(g),\qquad f=\sum_{i<N}\tilde{a}_i\tilde{b}_i+\text{an affine part}.
```

The $a_i$, the $b_i$ and the affine part are affine in the bits of the layer below. Each $b_i$ is a bit. Each $a_i$ is a weighted sum of bits, and its public weights do not vary from call to call.

**Random product.** The stage has three array entries of its own, which will hide its last two messages. Honestly $`a_{*}`$ and $`b_{*}`$ are uniform and $`\pi_{*}=a_{*}b_{*}`$. On a fresh challenge $w_r$, drawn together with the last challenges before the stage, add $`w_r(a_{*}b_{*}+\pi_{*})`$ to $R$.

**Rounds over calls.** For $j=1,\ldots,v$ let $`m(X)=\sum_{g'}\mathrm{eq}(r_{>j},g')\,f(x_{<j},X,g')`$, summed over $`g'\in\{0,1\}^{v-j}`$. Then $K=m_0+r_j(m_1+m_2)$. The true values are $m_1+p$ and $m_2+p'$, with new pads. On the challenge $x_j$, put $K\gets m(x_j)$ and

```math
R\gets R+(r_j+x_j)p+(r_j+x_j^2)p',\qquad T\gets T+(r_j+x_j)\hat{m}_1+(r_j+x_j^2)\hat{m}_2.
```

After the last of these rounds, the affine part moves to $R$.

**Sumcheck over slots.** Now $K$ is the inner product of the vectors $`(\tilde{a}_i(x))_i`$ and $`(\tilde{b}_i(x))_i`$, which have one *slot* for each product of a single call. The random product moves from $R$ to a slot of its own, as the pair $`(w_ra_{*},b_{*})`$. In the last stage the products in the constraints move from $R$ to slots too. Product rounds over the slot index then leave $K=a'b'$, where $a'$ and $b'$ are the multilinear extensions of the two vectors at the point drawn.

**Closing round.** The true values are $a'$ and $b'$. On a uniform $\theta\in L^3$ the claim becomes

```math
\theta_0R+\theta_1a'+\theta_2b'=\theta_0(T+\hat{a}'\hat{b}')+\theta_1\hat{a}'+\theta_2\hat{b}'.
```

On the left, the terms in the bits of the layer below form the next $K$, and the rest is $R$. Bit $i$ of call $g$ now has the weight $`\mathrm{eq}(x,g)W'_i`$, for one public vector $W'$. The circuit's constants come with the factor $`\sum_{g<n}\mathrm{eq}(x,g)`$, since absent calls read 0. We go on with $r=x$ and $W=W'$.

### Step 2: from bits to committed elements

The last stage leaves a claim that is linear over $\mathrm{GF}(2)$, and the commitment needs one that is linear over $L$. Let $\phi$ be squaring on $L$. In the last closing round we add to the left side, with coefficient 1, the term

```math
\delta=\sum_{t<7}\phi^{2^t}(\upsilon_t)+\langle B_{\mathsf{R}},\Omega_{\mathsf{R}}\rangle.
```

The $\upsilon_t$ are new pads. The entries $`\Omega_{\mathsf{R}}`$, with their fixed public weights $`B_{\mathsf{R}}`$, are the *fold mask*, which helps to hide the opening. An honest prover draws it at random subject to $\delta=0$. No other term reads $\upsilon_t$ or $`\Omega_{\mathsf{R}}`$. Once the constants move to $T$, the left side has the *additive form* $`\sum_{j<128}\langle\omega_j,\phi^j(\Omega)\rangle`$, with public $\omega_j$.

**Descent.** Seven rounds, as in Section 3 of the lean payment proof, each halve the number of powers of $\phi$. Round $t=0,\ldots,6$ writes the left side as $\Gamma+\phi^{2^t}(\Lambda)$, where $\Gamma$ and $\Lambda$ use only the $\phi^j$ with $2^{t+1}\mid j$. The true value is $\Lambda$. On the challenge $\eta_t$ the claim becomes $\Gamma+\eta_t\Lambda=T+\phi^{2^t}(\hat{\Lambda})+\eta_t\hat{\Lambda}$. What remains is an $L$-linear claim $\langle B,\Omega\rangle=T$, in which $B$ equals $`B_{\mathsf{R}}`$ on the fold mask.

The verifier must compute $B$, and the shared weights help once more. Let $\beta$ generate $L$ over $\mathrm{GF}(2)$, and let bit $u$ of an element $y$ be the trace $\sum_j\phi^j(\beta^uy)$. If that bit has weight $c$, round $t$ halves the number of terms in the sum and replaces $c$ by $c+\eta_t\phi^{-2^t}(c)$. So the weighted bit ends as $\Xi(c)\beta^uy$, where $\Xi$ is the composition of these seven $\mathrm{GF}(2)$-linear maps.

Now take a term of the last claim that gives bit $u$ of element $w$ of call $g$ the weight $`E_gW_{w,u}`$, with $E_g=\mathrm{eq}(r,g)$. Expand $`W_{w,u}=\sum_lW_{w,u,l}\,\beta^l`$ with bits $`W_{w,u,l}`$. After the descent, this term gives the element the weight

```math
\sum_u\beta^u\,\Xi(E_gW_{w,u})=\langle G_w,Y_g\rangle,\qquad G_w[l]=\sum_uW_{w,u,l}\,\beta^u,\qquad Y_g[l]=\Xi(E_g\beta^l).
```

The vector $G_w$, a bit transpose of the weights, is the same for all calls, and $Y_g$ is the same for all elements of a call. So for this term the verifier applies $\Xi$ 128 times per call rather than 128 times per element. Each element still takes an inner product of length 128, so the verifier's work stays linear in $n$. With 2, 4, 8 and 16 inputs (44, 87, 172 and 342 calls), the wallet proof [takes](../../code/systems/unmerged-ledger/ledger_times.out) 1.4, 1.9, 2.6 and 4.2 ms to check, against 20, 38, 76 and 151 ms in the dense variant.

### The opening

The commitment, its masks and the opening are those of [our standalone proof](../short-proofs/standalone-leaf-proof.md) ("The oracle proof", steps 5 to 7, with its $D=8$). The array is spread over *rows*, polynomials over $F=\mathrm{GF}(2^{16})$ whose Reed–Solomon codewords form the committed matrix. Each row carries $k_1k_2/8$ entries, for parameters with $8\mid k_1$ and $k_1\ge 16$.

Before $\tau$, the prover answers *short samples*, as in Section 5 of [the projected-quotient test](../short-proofs/projected-quotient-testing.md): it evaluates random combinations of the rows at a tuple $\xi$ of points of $L$. Except with small probability, this answer, the *pin*, leaves at most one array to which the matrix can be opened.

After the descent, three messages prove $\langle B,\Omega\rangle=T$. The *fold* $h$ is a polynomial that combines the rows with the weights $B$, and its values at fixed points must sum to $T$. The *residue* $y'$ is a weighted sum of the rows modulo a polynomial that a challenge $\zeta$ picks, and it is checked against $h(\zeta)$. The *response* $z$ answers a random projection $\gamma$, and lets the columns opened at $q$ random points test both $y'$ and the pin.

The verifier makes the standalone proof's checks. It refuses sample points and $\zeta$ of degree below 8 over $F$. It draws $\gamma$ uniformly and refuses $\det\mathsf{C}=0$, where $\mathsf{C}$ is the block of $\gamma$ that acts on the *response masks*, two random rows. It also refuses a repeated opened point. We call this whole interactive protocol the *oracle proof*.

## Soundness

A false claim stays false unless a challenge falls in a small *bad set*. The *inner rounds* are those after $\tau$, up to the end of the descent.

**Lemma (inner rounds).** Fix any array $\Omega$ on which some meet fails, or for which $\mathrm{err}\ne 0$ after $\tau$. The challenges of each inner round have a bad set of density at most $2/|L|=2^{-127}$, fixed by $\Omega$ and the earlier transcript, such that off these sets $\langle B,\Omega\rangle\ne T$. The public weights are arbitrary. Up to the last closing round $R$ may be any function of $\Omega$, and only the descent needs the additive form.

*Proof.* Write $\Delta$, with a subscript, for a sent value plus its true value at $\Omega$, and $\mathrm{err}'$ for the error after a round. In a product round $m_1=K+m_2$, so $`\mathrm{err}'=\rho\,\mathrm{err}+\Delta_0+(\rho+\rho^2)\Delta_2`$. If $\mathrm{err}\ne 0$, this has degree 2 in $\rho$, or else $\Delta_2=0$ and it has degree 1.

If a meet fails, then in step 0 we follow a nonzero $P_w$ in place of $\mathrm{err}$. While $`P_w(r_{<j},\cdot)\ne 0`$, some Boolean $g'$ makes $`P_w(r_{<j},X,g')`$ a nonzero polynomial of degree at most 1, with at most one root. The last round of step 0 draws $\rho=r_v$, $c$ and $w_r$ together, and adds $`\sum_wc_wP_w(r_{<v},\rho)+w_r(a_{*}b_{*}+\pi_{*})`$ to $\mathrm{err}'$. The sum has degree at most 2 in these challenges. It is not zero, by its part at $c=0$ and $w_r=0$ if we follow $\mathrm{err}$, and by the coefficient of $c_w$ if we follow $P_w$. So it vanishes with probability at most $2/|L|$.

A round over calls gives $\mathrm{err}'=\mathrm{err}+(r_j+x_j)\Delta_1+(r_j+x_j^2)\Delta_2$, as in Lemma 6(a) of the standalone proof. This is $\mathrm{err}$ if $\Delta_1=\Delta_2=0$, and otherwise is nonconstant in $x_j$, with at most two roots.

A closing round gives $\mathrm{err}'=\theta_0(R+T+\hat{a}'\hat{b}')+\theta_1\Delta_a+\theta_2\Delta_b$, plus $\delta$ or the next random product's term, neither of which reads $\theta$. If $\Delta_a=\Delta_b=0$, the first bracket is $\mathrm{err}$. So $\mathrm{err}'$ is affine in the challenges and nonconstant, and vanishes with probability at most $1/|L|$. Finally, round $t$ of the descent gives $\mathrm{err}'=\mathrm{err}+\phi^{2^t}(\Delta)+\eta_t\Delta$, with at most one root. ∎

To get knowledge soundness, we apply the lemma to the array that the pin singles out. The projected-quotient test extracts a *fraction*, a list of rows with a common denominator. Its *norm* bounds the denominator's degree and the rows' excess degree, and a fraction of norm below 8 still defines an array. In the Fiat–Shamir form, a round's error can be lowered by *grinding*, in which the prover searches for a nonce as a proof of work.

**Proposition (knowledge).** Suppose that an array on which all constraints and meets hold has a witness as its bits, and that a false constraint leaves $\mathrm{err}=0$ after $\tau$ with probability at most $`\epsilon_{\tau}`$. Take Theorem 1G of [the projected-quotient test](../short-proofs/projected-quotient-testing.md) over $F$, with two projections, gap $c'=8$, the response masks as its masks and the bound $`s_0<8`$ on the norm, and let $\epsilon_1$, $`\epsilon_{\gamma}`$ and $A$ be as there. Put $e_0=\lfloor q/k_2\rfloor+1$, and let $L^{\circ}$ be the elements of $L$ of degree 8 over $F$. Then the oracle proof is round-by-round knowledge sound, with these errors:

| Challenge | Error |
|---|---|
| Samples | $\epsilon_1$ |
| $\tau$ | $`\epsilon_{\tau}`$ |
| Each inner round | $2^{-127}$ |
| $\zeta$ | $(2k_1-2+e_0+s_0)/\vert L^{\circ}\vert$ |
| $\gamma$ | $`\epsilon_{\gamma}`$ |
| Opened points | The largest probability that they are distinct and all fall in a fixed set of $A-1$ points |

Now take the non-interactive form in Section 4 of the same page, with 256-bit labels (digests) and a relation that does not query the oracle. If the attacker and the verifier make $Q$ classical queries, and there are no simulated proofs, the knowledge error is at most $`Q\,\mathrm{eps}+1.5\,Q^2/2^{256}`$, where $\mathrm{eps}$ is the largest error after grinding.

*Proof.* Read a fraction $\pi$ of norm at most $s_0$ as the bits of its array $\Omega(\pi)$, as the standalone proof does. If they are not a witness, a meet or a constraint is false, and off the bad challenges the lemma gives $\langle B,\Omega(\pi)\rangle\ne T$. Lemma 5 of the standalone proof holds for every $B$. By its part (b), the check on $h$ fails or its polynomial $\Psi$ is nonzero. By (a) and (c), if $\zeta$ is not a root of $\Psi$, then the check on $y'$ fails or $y'$ is not the residue of $\pi$.

The claim about $y'$ is the test's final claim, and it has gap 8 because every factor of its modulus has degree at least 8. So the rounds from $\tau$ to the residue are *sound for fractions* in the test's sense, and its Theorems 1G and 2 apply. Refusing $\det\mathsf{C}=0$ or a repeated point only lowers the probability of acceptance. ∎

When the weights are independent and uniform in $L$ and a constraint is false, the error after $\tau$ is a nonconstant affine function of $\tau$; hence $`\epsilon_{\tau}=2^{-128}`$.

## Hiding

Pads and random products hide the inner rounds, and the standalone proof's masks hide the opening. This needs a few public conditions on the challenges, and [a companion page](unmerged-ledger-hiding.md) studies how often they hold.

**Lemma (hiding for any weights).** Fix a witness, on whose array all constraints and meets hold. Fix challenges that the verifier does not refuse, and that meet the following conditions.

1. In each stage, $`w_r\,\mathrm{eq}(\rho,\iota)\ne 0`$, where $\rho$ is the point drawn in that stage's sumcheck over slots and $\iota$ is the random product's slot.
2. The opened points are distinct and have *full rank*: the monomials $X^{c+k_2i}$ with $`2<c<k_2`$ and $`i<k_1-8`$ span all functions on them. If $k_2\le q+1$ one may take $`i<k_1-7`$, by Lemma 2(d) of the companion page.
3. In the notation of [the standalone proof](../short-proofs/standalone-leaf-proof.md) ("Hiding of the oracle proof"), $`\psi_{\mathsf{R}}`$ is a unit, the matrix $\mathsf{T}(x)$ is invertible at each opened point, and condition (G) holds.

Then the *view* of the oracle proof, its messages and opened columns, is uniform on the accepted views. The messages of the inner rounds are functions of the array outside the fold mask. For each unopened point, the column's entries in the data rows are uniform given the view and the array of those rows.

*Proof.* All weights depend only on the challenges and public data. The pair $(a',b')$ of a stage is a function of the witness and the challenges, plus $`\mathrm{eq}(\rho,\iota)\cdot(w_ra_{*},b_{*})`$, so these pairs are uniform. Given the random products, each message of a product round or a round over calls is a fixed value plus its own pad, since $K$ reads no pad.

These pads and the random products enter the additive form only at $j=0$, and such terms enter no message of the descent. The term $\phi^{2^t}(\upsilon_t)$ is untouched before round $t$, so that round's message is a fixed value plus $\upsilon_t$. Hence all messages of the inner rounds are uniform and independent.

Now fix every entry of the array outside the fold mask. Then $B$ is fixed, $T$ is a function of the challenges and the inner messages, and $\mathrm{err}=0$. Theorem 3 of the standalone proof treats the rest of the view in five blocks. Of $B$, they use only $`B_{\mathsf{R}}`$. Of the ring $K_0$ in which the pin lies, here a power of $L$, they use only that it is a commutative $F$-algebra of finite dimension in which $x+\xi$ is a unit, which holds because the sample points lie outside $F$. So the rest of the view is uniform on the coordinates that the verifier's checks leave free. The last claim is the second part of Lemma (view) in the lean payment proof, whose proof reads only the opening. ∎

[A test](../../code/systems/unmerged-ledger/hiding.out) holds the challenges fixed and observes that every inner-round message is masked separately, and that the randomness in the rows has full rank on the rest of the view.

## Refusing junk cheaply

The standalone proof ("Proof string and verifier") leaves out two things that the transcript hashes, since the verifier can solve them from its own checks: the part $h_1$ of the fold, and the remainder of $z$ modulo the opened points' vanishing polynomial. But then the verifier has to do the algebra before it can check the last nonces, and junk that wastes its time costs nothing to make.

With *hash first*, the prover sends both, and the verifier replays all hashes and nonces before any algebra. This adds eight elements of $F$ for $h_1$ and two for each opened point, or 72 bytes at 14 points.

Our prototype then [rejects](../../code/systems/unmerged-ledger/ledger_times.out) a proof with an altered message in 0.05 ms, after 0.2 ms to build the circuit for its statement. Junk gets to the algebra only after its maker has done the three grindings, 9 ms on average, and one Merkle tree is enough for all of a maker's junk. Junk that is ground once can be sent to every validator.

These times leave out what the prototype's validator does first, in about 0.6 ms: it looks the proof up in the cache described below and checks the signature. The signature does not cover the wallet proof, so one signature serves any number of altered proofs, and junk without grinding still [takes](../../code/systems/unmerged-ledger/figures.out) about 0.85 ms of the 2.0.

An attacker could also reuse its grinding at one validator. The wallet proof does not depend on the transaction's identifier, so one junk proof can be attached to many transactions that the attacker signs itself. The ledger's validators therefore cache their refusals of the wallet proof, and no others, under a hash of the statement and the proof.

## The non-interactive proof

The oracle proof is compiled into the non-interactive format of [the lean payment proof](../short-proofs/lean-payment-proof.md), using unsalted Merkle leaves, the nonce rule from there, and hash first. The nonce rule tests the three conditions of the hiding lemma. It aborts if the first fails or a search finds no nonce, and $\mathrm{stop}$ denotes the probability of that when every answer of the chain is fresh. Here $`n_{\mathsf{d}}`$ is the number of data rows, and $Q$ is the number of queries by all parties plus the number of points that a simulator writes.

**Proposition (compiled proof).** Take the hypotheses of Proposition (knowledge), a classical random oracle that the relation does not call, and the lean payment proof's simulator. For (a), let all constraints and meets hold on the array of every witness.

- (a) $`n_{\pi}`$ honest proofs of adaptively chosen statements with witnesses, each on fresh uniform randomness, are within statistical distance $`n_{\pi}(\mathrm{stop}+2Q/2^{256}+2Q/2^{16n_{\mathsf{d}}})`$ of simulated ones.
- (b) Let the attacker see $`n_{\pi}`$ simulated proofs of any statements, true or false. Except with probability $`Q\,\mathrm{eps}+1.5\,Q^2/2^{256}+n_{\pi}Q/2^{16n_{\mathsf{d}}}`$, the extractor finds a witness for every accepted proof of a statement that was not simulated before.

*Proof.* Proposition (hiding, SE) there uses the front only through parts (a) to (c) of its Lemma (front). Part (a) is our Lemma (inner rounds) with $`\epsilon_{\tau}`$. For part (b), an honest prover's error starts at 0, and each recurrence in the proof of that lemma keeps it 0. The weights $B$ depend only on the challenges and public data, $T$ on these and the messages, and only $\delta$ reads the fold mask. Part (c) is the first half of our hiding lemma.

Hash first changes the proof string and not the chain, which hashes all of $h$ and $z$ in both forms, and the verifier then makes the oracle proof's checks on them. The values that it adds to the string are functions of the view. Last, the bound in (b) is that of events at single queries, a lucky challenge or a clash. Outside them the extractor succeeds on every accepted proof at once. ∎

The [computed parameters](../../code/systems/unmerged-ledger/params.out) for the ledger's payments with static nullifiers and 2, 4, 8 or 16 inputs keep the error of every round at or below $2^{-127}$ after grinding, with $s_0=7$. Those for two inputs appear below.

| | $k_1$ | $k_2$ | $q$ | Samples | Rows | $A$ | Samples, bits | $\zeta$ | $\gamma$ | Points |
|-|-:|-:|-:|-:|-:|-:|-:|-:|-:|-:|
| Structured | 16 | 13 | 14 | 33 | 71 | 335 | 140.4 | 122.7 + 5 | 115 + 12 | 107.0 + 20 |
| Dense | 24 | 8 | 14 | 31 | 74 | 335 | 198.1 | 122.2 + 5 | 115 + 12 | 107.0 + 20 |

The last three columns list the round's error in bits, followed by the bits of grinding. Hence $\mathrm{eps}=2^{-127}$, the error of a sumcheck round.

The proposition reaches actual payments through two conditions: the circuits are correct, so the constraints and meets hold exactly on witnesses, and the program follows the format, with each hash read as one query to the oracle on its whole input. Both are assumed by the ledger, and [its tests](../../code/systems/unmerged-ledger/test.out) probe them using false witnesses and altered proofs. Part (a) also needs fresh randomness. The ledger's host derives it from a secret key and [the name of each try](unmerged-ledger-hiding.md), and the first hop in the ledger's sketch of privacy makes it uniform. Last, the ledger's Assumption (layout) asks of each shape that it reach this $\mathrm{eps}$, have at least 64 data rows and, for hiding, meet the conditions of [the stop bound](unmerged-ledger-hiding.md).
