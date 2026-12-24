# List rejection and a 2.9 kB rerandomizable signature

In [Tachyon](../../01-tachyon.md), every *action*, a spend or an output, carries a fresh public key $rk$ and a signature under it. For a spend, $rk$ is an unlinkable rerandomization of the owner's key, and that lets two machines share the work. The *host*, an untrusted computer, fixes $rk$ and makes the proof. [A small *device*](../../goals.md#r5), which holds only a seed, takes the owner's approval and signs. The two can [work in either order](../../goals.md#r6). With curves, key and signature take 96 bytes. How small can they be with lattices?

Much of a Fiat–Shamir lattice signature is noise, which has to be wide for rejection sampling to succeed. This page studies two general tools that make rejection sampling cheaper, *list rejection* and *exact-test proposals*, and uses them in a rerandomizable signature of 2,881 bytes per action. We argue on paper, with full proofs in the random-oracle model, that it is unforgeable and unlinkable against quantum attackers, and Lean proves the general lemmas on list rejection for finite groups, apart from the quantum steps.

Unlinkability covers only one or two signatures under each $rk$, and the host has to keep the count. The 2,881 bytes also come with challenges of 132 bits, which about $2^{65}$ quantum queries can guess, and with $2^{30}$ keys our bound on forgery is void beyond about $2^{48}$ such queries. With 260-bit challenges an action takes 3,441 bytes. In the 2,881-byte set, for $2^{30}$ keys and all but about $2^{-19}$ of the public parameters, if every build of the signer meets the error bounds of section H, and while requests to the device and the timing of its work stay secret, the bound on linking an action is $2^{-129}$ against up to $2^{112}$ quantum queries, and $2^{-120}$ against $2^{128}$, where the 512-bit state of the hash is the limit.

## The idea

### One nonce, many challenges

In [Lyubashevsky](https://eprint.iacr.org/2011/537)'s signatures, the secret key $s$ is short, and the public key is $t=f(s)$ for a public linear map $f$. The signer draws a nonce $y$ from a Gaussian $D$, hashes the commitment $f(y)$ and the message to a challenge $c$, and computes $z=y+cs$. This response is centered on $cs$, and would leak $s$. So the signer computes the likelihood ratio $\varrho_c=D(y+cs)/D(y)$, and releases $z$ only with probability $\varrho_c/M$. Now $z$ comes out with probability $D(z)/M$, in which $s$ plays no part, and a signature takes about $M$ *trials*.

This works as long as $\varrho_c\le M$. The ratio is 1 on average, but it is large when $y$ happens to point against $cs$, and $M$ has to cover all but a negligible tail. A narrower Gaussian gives a shorter signature but wilder ratios, and $M$ soon runs into the thousands.

Now give the nonce a list of $L$ challenges, by hashing its commitment with a counter. Say that $L=4$ and $M=2$, and that the ratios come out as 0.5, 5, 0.2 and 0.3. On its own, the second challenge would have to be accepted with probability 5/2. Instead, lay the four ratios end to end in a segment of length $ML=8$, and draw a uniform point of the segment. If it falls on a ratio, answer that challenge. If it falls on the two units left over, start again with a new nonce.

Each challenge is answered with probability exactly $\varrho_c/8$, so $z$ is again free of $s$. The large ratio has borrowed the room that the small ones did not use. This is list rejection, which is [Song, Cuff and Poor](https://arxiv.org/abs/1408.4522)'s likelihood encoder put in the form of a rejection sampler. A signature still takes about $M$ trials, but $M$ need only cover the *average* ratio in the list, which is far tamer than any one of them. Our main parameter set has lists of 16,384 challenges and accepts after 6.7 trials on average. With one challenge and the same Gaussians, we estimate that it would need $2^{13.3}$.

The counter is no help to a forger, who could always vary the hash's input and still pays one query for each attempt. To save hashing, we also turn each hashed challenge into four by symmetries of the ring, and that does cost two bits of security. One symmetry is $c\mapsto-c$. The bimodal sampling of [BLISS](https://eprint.iacr.org/2013/383) also answers with $y+cs$ or $y-cs$, but it picks the sign at random, and its keys are made so that both verify alike.

### A cheap sampler and an exact test

All of this needs $y$ to be Gaussian to high precision in some 2,000 coordinates, which is slow work for a small device. But a rough sampler will do if we know exactly how it errs. Draw each coordinate from a table of 32-bit integers. The table gives the exact probability $P(y)$ of the nonce that was drawn, so we can keep that nonce with probability $D(y)/(M_0P(y))$, for a constant $M_0$. Wherever this is at most 1, the survivors have exactly the Gaussian's proportions.

This correction is standard in trapdoor samplers, where [Shiduo Zhang et al.](https://eprint.iacr.org/2025/1940) also use it against rounding error. We apply it to the nonce, and call $P$ an exact-test proposal. High precision is then needed for only three decisions per trial. The test multiplies the number of trials by $M_0$. That is about 1.3 in our sets, and nearly all of it pays for the nonce's grid, described below, rather than for the tables.

### Shifting the key

To rerandomize, the host draws a short *randomizer* $r$ and publishes $rk=t+f(r)$, which is the public key of $s+r$. The device signs under $s$ and then adds $cr$. The result, $Z=y+c(s+r)$, verifies under $rk$. The spend's proof shows that $rk$ is a shift of the owner's key, and that $r$ is short. If long $r$ were allowed, every key would be a shift of every other.

For $f(r)$ to hide $t$ statistically, $r$ needs more entropy than $rk$ can reveal, so it is far larger than $s$. Rejection sampling hides only the small term $cs$. The large term $cr$ is merely blurred by $z$, so each signature gives away part of $r$. We give $r$ enough spare entropy for $\nu$ signatures, where the *cap* $\nu$ is 1 or 2.

Two public grids save more bytes. The host rounds $rk$ to one of them and counts the rounding error as part of $r$, which about halves the key. The device draws its nonce so that $f(y)$ lies on the other, which lets the verifier rebuild part of $Z$ from a small hint. Sending little of that part is an old saving. [Bai and Galbraith](https://eprint.iacr.org/2013/838) trace it to Güneysu, Lyubashevsky and Pöppelmann and to BLISS, and omit the part altogether.

## What it gives

Section A analyzes the two tools for any signature of this shape, and ends in a general reduction (Theorem 1). The rest of the page builds the lattice scheme and shows three things about it.

- **The host cannot forge** (Theorem 2). It cannot get an unapproved spend accepted, whatever randomizers it chooses and however it clones or rolls back the device. This rests on Module-LWE and SelfTargetMSIS, as ML-DSA does, and on a pseudorandom function, collision resistance and extraction from the spend's proof. At $2^{64}$ signatures per key, and if every build of the signer meets the error bounds of section H, the reduction loses about four bits and a factor of the number of keys. With $2^{30}$ keys and 132-bit challenges, that leaves the bound void beyond about $2^{48}$ quantum queries, and with 260-bit challenges beyond $2^{112}$.
- **Actions cannot be linked** (Theorem 3). Keys and signatures do not tell one owner from another, or [a spend from an output](../../goals.md#r14), even to [someone who holds every seed](../../goals.md#r19). This needs ideal hashes but no lattice assumption. The host must respect the cap, and its requests to the device must stay secret.
- **Third parties cannot sign under a published $rk$** (Theorem 4), on the same two conditions. This rests on SelfTargetMSIS, Module-SIS and collision resistance.

Here are four of the six parameter sets of section H. Set 3 is the main one, and set 6 is its counterpart with long challenges and 384-bit digests. The [bytes](../../code/keys/list-rejection-signature/bytes.py) count $rk$, the signature, and a digest that ties them to the note.

| Set | Bytes per action | Quantum queries to guess a challenge | Trials to accept; estimate with one challenge | Linking bound per action, after one signature; after two | The same at $2^{128}$ quantum queries | Device, million instructions with SHAKE256; with BLAKE3 |
| --- | --- | --- | --- | --- | --- | --- |
| 1 | 2,733 | $2^{65}$ | 3.4; $2^{9.5}$ | $2^{-67}$; not allowed | $2^{-67}$ | 17; 8 |
| 3 | 2,881 | $2^{65}$ | 6.7; $2^{13.3}$ | $2^{-134}$; $2^{-129}$ | $2^{-120}$ | 112; 29 |
| 4 | 2,877 | $2^{65}$ | 3.2; $2^{7.7}$ | $2^{-132}$; not allowed | $2^{-120}$ | 11; 6 |
| 6 | 3,441 | $2^{128}$ | 2.0; $2^{5.4}$ | $2^{-135}$; $2^{-126}$ | $2^{-120}$ | 12; 7 |

We [compute](../../code/keys/list-rejection-signature/rows.py) the linking bounds from measured retry rates, on condition that every build of the signer meets the error bounds that section H gives for ours, for $2^{30}$ keys and all but about $2^{-19}$ of the public parameters. The first of the two columns leaves out the terms for guessing a 512-bit seed or hash state (Lemma 19 and Proposition 20), which are smaller for attackers with fewer than $2^{112}$ queries. The device is [our signer](../../code/keys/list-rejection-signature/signer/README.md) on an emulated Cortex-M4, and needs 25 to 29 kB of RAM. BLAKE3 makes it faster, but has a state of only 256 bits, which the theorems do not cover. For the two-stage hash that a device computes, Theorems 2 and 4 also gain a term for guessing its state, and rest on SelfTargetMSIS stated for a hash of that form, which is an assumption of its own (Proposition 20).

ML-DSA-65 takes 5.3 kB for key and signature, and we sized our lattices against it. By the [core-SVP estimate](../../code/keys/list-rejection-signature/sizes.py), a vector as short as a forgery needs block size 638 in every set, against 638 for ML-DSA-65. Its figure is for the maximum norm, and ours for the Euclidean norm. The Module-SIS instances of Proposition 15 and Theorem 4 allow longer vectors, and get 580 to 625.

Set 3's thousandfold saving in trials is a modest saving in bytes. With one challenge and wider Gaussians, we [estimate](../../code/keys/list-rejection-signature/one_challenge.py) that the same scheme would take about 3,170 bytes at 16 trials, so lists save about 290. [The shift-after-sign signature](shift-after-sign-signature.md) is such a scheme, with a finer grid for the key and none for the nonce, and takes 3,280 bytes at the same cap. In exchange for the bytes, the device has long lists to work through, and the reductions here are looser. A side channel or a fault in our signer's choice from the list can also leak its key. Section H describes those attacks, with the other limits.

## A. List rejection in general

Nothing in this section needs lattices. Its objects are *weights*, non-negative summable functions, because a Gaussian confined to a grid will not sum to exactly 1. A weight $\alpha$ has total mass $|\alpha|$, and $\alpha(\psi)=\sum\alpha\psi$. We write TV for total variation distance, $\Vert\cdot\Vert_1$ for the $\ell_1$ norm, $[E]$ for an indicator, $`x_{+}`$ for $\max(x,0)$, avg for a uniform average and $U$ for a uniform distribution. Letters introduced inside a lemma or proof are local to it.

### One trial

Let $X$ be a countable abelian group and $\mathcal{C}$ a finite set of challenges. The secret key fixes a shift $v_c\in X$ for each $c\in\mathcal{C}$, which for lattices is $cs$. Three functions on $X$ share the Gaussian's role. The *proposal* $P$ is the distribution from which the nonce is drawn. The *reference* $T_0$ is the weight that we would like the nonce to have, and the *target* $T_c$ is the weight that we would like the response to $c$ to have. Where $T_0(y)>0$, the ratio is

```math
\varrho_c(y)=T_c(y+v_c)/T_0(y).
```

Fix reals $M_0,M>0$ and an integer $L\ge 1$. A *list trial* draws $y\gets P$ and, independently, a list $\mathbf{c}=(c_1,\ldots,c_L)$ from a distribution $\mathsf{L}$. Each entry must be uniform on $\mathcal{C}$, but the entries may depend on one another. The trial then takes three steps.

1. *Weight test.* Continue with probability $\min(1,T_0(y)/(M_0P(y)))$.
2. *Pick.* Compute numbers $u_a>0$ from $(y,\mathbf{c})$, and draw a uniform point of $[0,ML)$. Let $a$ be the first index at which $u_1+\ldots+u_a$ exceeds that point, and reject if there is none.
3. *Ratio test.* Accept with probability $`\min(1,\varrho_{c_a}(y)/u_a)`$, and output $(\mathbf{c},a,z)$ with $`z=y+v_{c_a}`$.

In the small example, $u_a$ was the ratio itself, and the third step never rejected. Keeping them apart lets the signer run through thousands of entries with rough upper bounds, and compute just one ratio precisely. The rule for $u_a$ must be defined wherever $T_0>0$, even where $P=0$. Ordinary rejection sampling is the case $L=1$, $T_0=P$, $M_0=1$ and $u=\varrho$.

Ideally the output would be a fresh list, a uniform index and a response from the target. That is the weight $`\mathsf{G}(\mathbf{c},a,z)=\mathsf{L}(\mathbf{c})T_{c_a}(z)/L`$, of mass $`|\mathsf{G}|=\mathrm{avg}_c|T_c|`$. A real trial never produces an output too often, and falls short in total by a *missing mass* $\delta$.

**Lemma 1 (list rejection).** (a) The trial outputs $(\mathbf{c},a,z)$ with probability at most $\mathsf{G}(\mathbf{c},a,z)/(M_0M)$. It accepts with probability $(|\mathsf{G}|-\delta)/(M_0M)$, where $0\le\delta\le\delta_0+\delta_1+\delta_2$ and

```math
\delta_0=\mathrm{avg}_c\sum_y(T_0-M_0P)_{+}\,\varrho_c,\qquad\delta_2=\mathrm{avg}_c\sum_{y:T_0(y)=0}T_c(y+v_c),
```

```math
\delta_1=\frac{1}{L}\sum_yT_0(y)\,\mathrm{E}_{\mathbf{c}}\Big[\Big(\sum_au_a-ML\Big)_{+}+\sum_a(\varrho_{c_a}-u_a)_{+}\Big].
```

If $`\delta<|\mathsf{G}|`$, the distribution of accepted outputs is within TV $\delta/|\mathsf{G}|$ of $\hat{\mathsf{G}}=\mathsf{G}/|\mathsf{G}|$, and is at most $\hat{\mathsf{G}}/(1-\delta/|\mathsf{G}|)$ pointwise.

(b) If $`u_a\ge\min(\varrho_{c_a},ML)`$ for all $a$, the bracket in $\delta_1$ equals $`(\sum_a\max(u_a,\varrho_{c_a})-ML)_{+}`$.

(c) Let an implementation accept index $a$, given $(y,\mathbf{c})$, with probability $q_a$. Suppose that $`P(y)q_a\le(1+\eta_s)T_{c_a}(y+v_{c_a})/(M_0ML)`$, and that $\sum_aq_a$ is at least its exact value minus $\eta_s$. Then (a) holds with $M_0/(1+\eta_s)$ for $M_0$ in the two probabilities, and with $\delta+\eta_s(|\mathsf{G}|+M_0M)$ as a bound for $\delta$.

Mass goes missing in three ways. The *proposal term* $\delta_0$ counts nonces that the sampler draws too seldom. The *overflow term* $\delta_1$ counts lists that overflow the segment, and bounds $u_a$ that are too small. And $\delta_2$ counts responses that no nonce of the reference leads to. Nothing asks $P$ to be close to $T_0$, or either to be independent of the key. The precision $\eta_s$ of part (c) concerns only the three decisions.

*Proof.* (a) Write $M'=ML$ and $`\varrho_a=\varrho_{c_a}(y)`$, and let $h_a$ be the probability that $a$ is picked. Then $h_a\le u_a/M'$ and $\sum_ah_a=\min(1,\sum_au_a/M')$. Index $a$ is picked and accepted with probability $k_a=h_a\min(1,\varrho_a/u_a)\le\varrho_a/M'$. The output $(\mathbf{c},a,z)$ arises only from $`y=z-v_{c_a}`$, so its probability is

```math
\mathsf{L}(\mathbf{c})\min(P,T_0/M_0)\,k_a\le\mathsf{L}(\mathbf{c})\,T_0\varrho_a/(M_0M').
```

This is the upper bound, and $\delta/(M_0M)$ is the total gap between the two sides. Points with $T_0(y)=0$ give $\delta_2/(M_0M)$, since each entry is uniform. At other points the gap is $\mathsf{L}(\mathbf{c})/M_0$ times $`(T_0-M_0P)_{+}k_a+T_0(\varrho_a/M'-k_a)`$. The first part sums to at most $\delta_0/(M_0M)$. For the second,

```math
\varrho_a/M'-k_a\le(\varrho_a-u_a)_{+}/M'+(u_a/M'-h_a),
```

because the left side is $(\varrho_a/u_a)(u_a/M'-h_a)$ if $\varrho_a\le u_a$, and otherwise equality holds. As $`\sum_a(u_a/M'-h_a)=(\sum_au_a-M')_{+}/M'`$, the second part sums to at most $\delta_1/(M_0M)$.

The accepted outputs have distribution $(\mathsf{G}-\ell)/(|\mathsf{G}|-\delta)$ for a weight $\ell\le\mathsf{G}$ of mass $\delta$. This lies between $(\mathsf{G}-\ell)/|\mathsf{G}|$ and $\mathsf{G}/(|\mathsf{G}|-\delta)$.

(b) If no $\varrho_a$ exceeds $u_a$, there is nothing to prove. Otherwise some $u_a\ge M'$, so both sums reach $M'$, and $`u_a+(\varrho_a-u_a)_{+}=\max(u_a,\varrho_a)`$.

(c) The upper bound is the hypothesis. The new missing mass is at most $|\mathsf{G}|-(|\mathsf{G}|-\delta-M_0M\eta_s)/(1+\eta_s)$. ∎

**Proposition 2 (what a list can gain).** Take $T_0=P$ of full support, $M_0=1$ and $`u_a=\varrho_{c_a}`$, skipping entries with ratio 0. Let $`\delta^{(1)}(M)=\mathrm{avg}_c\sum_yP\,(\varrho_c-M)_{+}`$ be the missing mass with a single challenge, and let $`\bar{\varrho}=\mathrm{avg}_c\varrho_c`$. Then $\delta=\delta_1$,

```math
\delta^{(1)}(ML)\le\delta\le\delta^{(1)}(M),\qquad\text{and}\qquad\delta\ge\sum_yP\,(\bar{\varrho}-M)_{+}.
```

*Proof.* With $u=\varrho$, the proof of Lemma 1(a) computes the gap exactly. For $x_a\ge 0$ we have $`\sum_a(x_a-ML)_{+}\le(\sum_ax_a-ML)_{+}\le\sum_a(x_a-M)_{+}`$. The last bound is Jensen's inequality over $\mathbf{c}$. ∎

For a finite group $X$, Lemma 1 and Proposition 2 are proved in Lean, in [WeightTest.lean](../../lean/keys/list-rejection-signature/WeightTest.lean).

So at a given $\delta$, a list never costs trials, and it saves at most a factor $L$. The last bound shows that the gain depends on the distribution. With uniform distributions on boxes, each ratio is either 0 or a constant $`M^{*}`$. On the set $Y$ of nonces that accept every challenge, the average is $`M^{*}`$ too, so $`\delta\ge P(Y)(M^{*}-M)`$; the proof needs only that $P$ covers the targets. Unless $Y$ is negligible, a list gains nothing there.

Two rules of the trial are essential. A nonce must be released only once, since two responses on one $y$ give $`v_c-v_{c'}`$, and hence $s$ in an integral domain. And the pick cannot be replaced by trying $c_1,c_2,\ldots$ in turn, each with probability $\min(1,\varrho_c/M)$, because every refusal says something about $y$. In a [simulation](../../code/keys/list-rejection-signature/pick_tests.py) of set 3, with ideal nonces and 256 independent challenges, that rule biases $z$ along the shift of a skipped challenge by 0.157 standard deviations on average. The list rule gives $0.0000\pm 0.0006$.

### From a trial to a signature

Let public parameters and a key pair $(s,t)$ be drawn independently of the oracle. Let $\mathrm{com}$ map nonces to commitments in a finite set $W$, and let a public map recover them: $\mathrm{rec}(t,c,y+v_c)=\mathrm{com}(y)$.

A list takes $N_L$ queries $H(w,\mu,j)\in\mathcal{C}$, for $`j<N_L`$, to a random oracle. Write $`\hat{H}(w,\mu)=(H(w,\mu,j))_j`$ for all of them together. A finite set $\Pi$ of permutations of $\mathcal{C}$ expands each answer to its *orbit*, so $L=N_L|\Pi|$ and the entries are $`c_{(j,\gamma)}=\gamma H(\mathrm{com}(y),\mu,j)`$ for $\gamma\in\Pi$.

A *loop* on message $\mu$ runs at most $n_T$ trials with independent randomness, and returns the first accepted $(j,c,z)$, or $\bot$. The verifier checks a public predicate $\mathrm{Vf}(t,c,z)$ and that $c\in\Pi H(\mathrm{rec}(t,c,z),\mu,j)$. It makes one query, however long the list.

Let $p_0$ be the pass rate of the weight test. Let $\chi=\sum_w\Pr_P[\mathrm{com}(y)=w]^2$ be the collision probability of commitments, and let $\bar{\chi}\ge\mathrm{E}\chi$. A simulator that knows only $t$ will need the following.

**Condition C.**

- The weights $P,T_0,T_c$ depend on the key through $t$ only, and an efficient algorithm on input $t$ samples $P$ and runs the weight test.
- Every target has mass within $\varepsilon$ of 1, and $\delta+4\varepsilon\le\bar{\delta}$.
- The weight test has $`(1+\varepsilon)(1-\bar{\delta}_0)\le M_0p_0\le 1+\varepsilon`$.
- An efficient algorithm on input $(t,c)$ fails with probability at most $`\varepsilon_{\mathrm{smp}}`$, and otherwise samples $T_c/|T_c|$.

Two known lemmas handle quantum queries. The first is *adaptive reprogramming*, Theorem 1 of [Grilo, Hövelmanns, Hülsing and Majenz](https://eprint.iacr.org/2020/1361). Suppose that an oracle is given fresh uniform values at $n$ points, drawn from adaptively chosen distributions in which no point has mass above $`p_{\mathrm{max}}`$. Then $Q'$ queries notice with advantage at most $`\frac{3}{2}n\sqrt{Q'p_{\mathrm{max}}}`$.

The second is *one-way to hiding*, Theorem 3 of [Ambainis, Hamburg and Unruh](https://eprint.iacr.org/2018/904). If oracles $\Phi$ and $\Phi'$ agree outside a set $S$, an algorithm with input $\mathsf{z}$ and $Q'$ queries tells them apart with advantage at most $2Q'\sqrt{p_g}$. Here $p_g$ is the probability that a random query of the run with $\Phi'$, when measured, lies in $S$.

Lemma 1 wants each list to be fresh. A simulator also wants rejected trials to leave no trace in the oracle, since their lists are correlated with the secret. Both hold when commitments are hard to guess.

**Lemma 3 (programming).** Consider a game with at most $Q$ queries to $H$ or $\hat{H}$, and a pool of marked trials with independent true randomness. At most $n\le Q$ of these are executed, each at most once, on adaptively chosen messages. Each trial has a type, either *shown* or one of at most three others, which is determined by its nonce, list and randomness and by data fixed at the start independently of $H$. The rest of the game uses a trial only once it has been executed, and then only its type and, if it is shown, its contents. Change the game so that each executed trial uses a fresh uniform value of $\hat{H}$, written into the oracle only if the trial is shown.

(a) Every probability changes by at most $`\varepsilon_{\mathrm{prog}}=10\,Q^{3/2}\bar{\chi}^{1/4}`$.

(b) Fix the starting data. If no commitment has mass above $\hat{p}$ in any trial, and the changed game executes at most $\bar{n}$ trials on average, every probability changes by at most $\frac{3}{2}n\sqrt{2Q\hat{p}}+4Q\sqrt{3\bar{n}\hat{p}}$.

*Proof.* (b) First reprogram $\hat{H}$ at $(\mathrm{com}(y),\mu)$ in every executed trial. A query to $H$ costs two queries to $\hat{H}$, and the distinguisher, being unbounded, can sample $y$ given the point. The cost is the first term.

The trials no longer depend on the history, so we may draw the whole pool first. For a set $E$ of positions in the pool, let $\Phi(w,E)$ return the positions and lists of the trials in $E$ that have commitment $w$ and are not shown, and let $\Phi'$ be always empty. Let $\mathsf{z}$ hold the starting data, the base oracle, all types and the shown trials. A query at $(w,\mu)$ is answered with two queries to $\Phi$, at the set $E$ of trials executed so far. The answer comes from the latest executed trial with this $w$ and $\mu$, or else from the base oracle. With $\Phi'$ this is the changed game, which depends on $\mathsf{z}$ only.

Given $\mathsf{z}$, a hidden trial is distributed as a trial conditioned on its type, and $\Pr[\text{type}]\Pr[w\mid\text{type}]\le\hat{p}$. So $p_g$ is at most the mean, in the changed game, of the sum of $\hat{p}/\Pr[\text{type}]$ over the hidden trials that are executed. The decision to execute a trial does not depend on its type, so each executed trial adds at most $3\hat{p}$ to this mean. Hence $p_g\le 3\bar{n}\hat{p}$, which gives the second term.

(a) No commitment has mass above $\sqrt{\chi}$. Take $\hat{p}=\sqrt{\chi}$ and $\bar{n}=n\le Q$, and average over the starting data: $`(\frac{3}{2}\sqrt{2}+4\sqrt{3})\,Q^{3/2}\,\mathrm{E}\chi^{1/4}\le 10\,Q^{3/2}\bar{\chi}^{1/4}`$. ∎

A host can watch its device work, so we let the adversary see each trial's *exit*: whether it failed the weight test, was rejected later, or was accepted.

**Lemma 4 (simulator).** Let a loop reveal the exit of every trial. Let Sim$`(t)`$ run at most $n_T$ rounds, as follows. Draw $y'\gets P$, and take the first exit if the signer's own weight test fails. Otherwise take the second exit with probability $1-p'$, where $p'=(1-\bar{\delta})/M$. Otherwise output a uniform value of $\hat{H}$, a uniform index $a$ and $`z\gets T_{c_a}/|T_{c_a}|`$. Under Condition C, every transcript of a loop with fresh lists has probability at most $`\Upsilon=(1-\bar{\delta})^{-1}(1-\bar{\delta}_0)^{-1}`$ times its probability under Sim.

*Proof.* The first exit has probability $1-p_0$ on both sides. The real acceptance rate is

```math
p\ge\frac{1-\varepsilon-\delta}{M_0M}\ge\frac{(1+\varepsilon)(1-\delta-4\varepsilon)}{M_0M}\ge p_0p',
```

so the second exit has probability $p_0-p\le p_0(1-p')$. By Lemma 1(a), an accepted output is at most $|T_c|/(M_0Mp_0p')\le\Upsilon$ times as likely as under Sim. A transcript has at most one acceptance. ∎

An implementation may merge the two tests and show only two exits. Then Sim skips the weight test and uses $p'=(1-\bar{\delta})/(M_0M)$, and $P$ and $T_0$ may depend on the key. The factor becomes $(1+\varepsilon)/(1-\bar{\delta})$, which is at most $\Upsilon$ when $`\varepsilon\le\bar{\delta}_0`$. But it may not show a fourth exit. A missed pick must look like a failed ratio test, because the pick's hit rate depends on the key. In the same [simulation](../../code/keys/list-rejection-signature/pick_tests.py), with ideal nonces and unrounded bounds, it ranges from $1.144/M$ to $1.160/M$ over eight keys of set 3.

**Lemma 5 (orbits).** Suppose that, with probability $\epsilon$, an algorithm with access to $H$ outputs an input $x$ of $H$, a challenge $c\in\Pi H(x)$ and data satisfying a predicate. Then an algorithm with access to a random oracle $H'$, making two queries per query, outputs the same with $c=H'(x)$ with probability at least $\epsilon/|\Pi|$.

*Proof.* Take an independent random function $\gamma(\cdot)$ with values in $\Pi$, and put $H(x)=\gamma(x)^{-1}H'(x)$. This is uniform for each value of $\gamma(x)$, so $H$ is a random oracle independent of $\gamma(\cdot)$. The output and $H$ determine some $`\gamma^{*}`$ with $`c=\gamma^{*}H(x)`$, and $`\gamma(x)=\gamma^{*}`$ with probability $1/|\Pi|$. ∎

**Theorem 1 (list signatures).** Let Condition C fail with probability at most $`\varepsilon_{\mathrm{bad}}`$ over parameters and key. Let $`\varepsilon_{\mathrm{NMA}}`$ be the probability that a reduction finds, from $t$ and a random oracle $H'$ alone, $(\mu,j,c,z)$ with $\mathrm{Vf}(t,c,z)=1$ and $c=H'(\mathrm{rec}(t,c,z),\mu,j)$. The reduction runs the forger once, uses the sampler of Condition C, and may use a random oracle of its own. A forger with $q_H$ quantum queries and $q_s$ classical requests for loops, who sees all exits, signs a new message with probability at most

```math
\varepsilon_{\mathrm{prog}}+\varepsilon_{\mathrm{bad}}+\Upsilon^{q_s}(|\Pi|\varepsilon_{\mathrm{NMA}}+q_s\varepsilon_{\mathrm{smp}}),\qquad\text{with }Q=q_H+q_sn_T+1.
```

*Proof.* Apply Lemma 3 with the accepted trials shown. A loop is then an independent draw of a transcript, followed by programming at $(\mathrm{rec}(t,c,z),\mu)$. The winning probability is the average of a non-negative function of $q_s$ such draws. So under Condition C, Lemma 4 bounds it by $\Upsilon^{q_s}$ times its value under Sim. Use the efficient sampler, and stop if it fails. A new message was never programmed, so Lemma 5 applies to the base oracle. ∎

Lean proves Lemma 4 for finite $X$, over any number of adaptive requests ([WeightTest.lean](../../lean/keys/list-rejection-signature/WeightTest.lean)), and the probability bound of Lemma 5 ([EmbeddingRotation.lean](../../lean/keys/list-rejection-signature/EmbeddingRotation.lean)). Lemma 3, the count of quantum queries in Lemma 5 and Theorem 1 itself are argued on paper.

The number $N_L$ does not appear in the bound, since $j$ is just one more field of the message. Only the orbit costs its size. The missing mass enters as a factor rather than a summand, so for unforgeability $\bar{\delta}$ and $`\bar{\delta}_0`$ need only be about $1/q_s$. This is a Rényi-divergence argument, as in [Bai et al.](https://eprint.iacr.org/2015/483), at infinite order. [Devevey, Fawzi, Passelègue and Stehlé](https://eprint.iacr.org/2022/1249) give such an analysis of Lyubashevsky's signatures, and [Devevey et al.](https://eprint.iacr.org/2023/245) carry it through the Fiat–Shamir transform with aborts.

## B. The lattice setting

We give the values of set 3 as we go, and section H has the others.

**The ring.** Let $d\ge 4$ be a power of two and $q\equiv 5\pmod 8$ a prime, and put $R=\mathbb{Z}[x]/(x^d+1)$ and $R_q=R/qR$. A vector $x=(x_1,x_2)\in R^{\ell_1}\times R^{\ell_2}$ has two *blocks*, and $\ell=\ell_1+\ell_2$ ring components $x^{(i)}$. The blocks have $m_1=\ell_1d$ and $m_2=n=\ell_2d$ coefficients, and $m=m_1+n$. Norms are Euclidean on coefficients. Set 3 has $d=128$, $q=105269$, $\ell_1=10$ and $\ell_2=7$.

The letter $\zeta$ runs over the complex roots of $x^d+1$. Multiplication by $a\in R\otimes\mathbb{R}$ is a normal matrix with eigenvalues $a(\zeta)$ and constant diagonal. Such matrices commute, and the transpose is multiplication by $`a^{*}(x)=a(x^{-1})`$. Parseval's identity reads $`\sum_{\zeta}|a(\zeta)|^2=d\Vert a\Vert^2`$.

**Challenges.** The set $\mathcal{C}$ holds the elements of $R$ with exactly $k$ coefficients $\pm 1$ and the others zero. The element $\iota=x^{d/2}$ is a square root of $-1$, and $`\Pi=\{1,\iota,-1,-\iota\}`$ acts freely on $\mathcal{C}$, so $L=4N_L$. Set 3 has $k=32$ and $N_L=4096$.

**Gaussians.** For a positive definite *precision* matrix $\Lambda$, put $`\rho_{\Lambda}(x)=\exp(-x^T\Lambda x/2)`$ and $`D_{\Lambda,\mu}(x)=\rho_{\Lambda}(x-\mu)/\rho_{\Lambda}(\mathbb{Z}^{\mathrm{dim}}-\mu)`$. Each block $e=1,2$ has its own width $\sigma_e$, given by an integer $`\mathsf{w}_e`$ through $`\sigma_e^{-2}=2\ln 2\cdot\mathsf{w}_e/2^{28}`$. The matrix $`\Lambda_{\sigma}`$ is diagonal with $\sigma_e^{-2}$ on block $e$, and $`D=D_{\Lambda_{\sigma},0}`$ has coordinate distributions $D_1$ and $D_2$. The widths of set 3 are 298 and 782.

**Public parameters.** The matrix $A\in R_q^{\ell_2\times\ell_1}$ and the offsets $b,b'\in R_q^{\ell_2}$ are uniform and independent, and all keys share them. The linear map is $f(x)=Ax_1+x_2\bmod q$.

In practice the parameters are expanded from a public string. That takes one more random oracle, because Theorems 2 and 4 embed their instances in $A$ and $b$. If the string is fixed independently of that oracle, programming it at one point before the game starts costs nothing, even against quantum queries. If someone chooses among $T$ such strings before any key is made, the bounds of Theorems 2 and 4 and the excluded fraction of Theorem 3 grow by at most a factor $T$. At $T=2^{19}$ the fraction $2^{-19}$ of section H then excludes everything, unless the $\phi$ of Theorem 3 is divided by $T$, which takes at most $\frac{1}{2}\log_2T$ from each exponent $`\mathsf{h}_{\nu'}`$.

**The grids.** Rerandomized keys lie on a grid of step $\Delta$ through $b$, with $J_r=\lfloor q/\Delta\rfloor$ points per coordinate. Commitments lie on a grid through $b'$, with $J$ points per coordinate. Set 3 has $\Delta=306$ and $J=85$.

For the second grid, put $\mathrm{rep}(j)=\lfloor jq/J\rceil$ for $j\in\mathbb{Z}$, which is injective from $`\mathbb{Z}_J`$ to $`\mathbb{Z}_q`$. A point $u$ of that grid has an index $`w(u)\in\mathbb{Z}_J^n`$. We define

```math
I(u)=(q/J)^n\,[u-b'\in\mathrm{rep}(\mathbb{Z}_J)^n],\qquad\mathcal{N}(a)=(q/J)\sum_{j\in\mathbb{Z}}D_2(\mathrm{rep}(j)-a).
```

The first is the grid's indicator. The second is the probability that a Gaussian step from $`a\in\mathbb{Z}_q`$ lands in $`\mathrm{rep}(\mathbb{Z}_J)`$. Both are scaled to have average 1.

**Secrets and randomizers.** The distribution $\mathcal{S}$ of secrets has centered binomial coordinates on $[-2,2]$, of variance 1, except that the last $\ell_1-\ell_k$ components of block 1 are zero. The distribution $p$ of randomizers has independent coordinates. In block 1, each is a sum of three uniform integers in $[-(a_0-1)/2,(a_0-1)/2]$, with $a_0$ odd. In block 2, which is the rounding error, each is uniform on $`\lfloor\Delta/2\rfloor-\{0,\ldots,\Delta-1\}`$. These coordinate distributions $p_1,p_2$ are symmetric about a center $\bar{r}$, and the support of $p$ is a box $\mathcal{B}$. Set 3 has $\ell_k=9$ and $a_0=81$.

**Hashes.** Digests have $\lambda$ bits: 256 in sets 1 to 4, and 384 in sets 5 and 6. There are three kinds of hash.

- The challenge hash $H$ is a random oracle on $(w,\mu,j)$, and is never evaluated in a proof. Proposition 20 treats the two-stage form that a device computes.
- The hashes $`H_k,H_p,H_{\rho},H_g,H_t,H_d,H_m`$ and the note commitment $\mathrm{Cm}$ are fixed functions, and $`\varepsilon_{\mathrm{cr}}`$ is the probability that the reduction finds a collision in one of them.
- The hash $F$ has long output, and its uses are domain-separated. In Theorem 2 it is a pseudorandom function under the seed and under derived 512-bit keys, with multi-user advantage $`\varepsilon_{\mathrm{prf}}`$. In Theorems 3 and 4 it is a random oracle.

A note's commitment is $\mathrm{Cm}(pk,\text{value},\psi)$, where $pk=H_p(ak,nk)$ combines an authorization key and a nullifier key, and $\psi$ is a further field of the note. A note *opens to* $ak$, or to $(ak,nk)$, through both layers, and a *payee* is a whole $pk$. Every hash is prefixed with a digest $pid$ of the parameter set, including $(A,b,b')$, the key filter and the signature's coder, and we suppress it. A *build* is one bit-exact implementation of the signer, and $ver$ names one of at most $2^{32}$ builds, all fixed independently of $(A,b,b')$.

**Assumptions.** We use three lattice problems.

- *Module-LWE.* The advantage in telling $(A,f(s))$, for $s\gets\mathcal{S}$, from uniform is $`\varepsilon_{\mathrm{LWE}}`$. The ranks are $\ell_k$ and $\ell_2$.
- *SelfTargetMSIS*, from [Kiltz, Lyubashevsky and Schaffner](https://eprint.iacr.org/2017/916), in Euclidean form. Given uniform $A,t^{\circ}$ and a random oracle $H'$ into $\mathcal{C}$, output $(x,c,\mu')$ with $\Vert x\Vert\le\beta$ and $H'(f(x)-ct^{\circ},\mu')=c$. This is forgery under a uniform public key, and its success probability is $`\varepsilon_{\mathrm{ST}}(\beta)`$. For classical attackers, Proposition 15 bounds it by Module-SIS.
- *Module-SIS.* The probability of finding $(x,c)\ne 0$ in $R^{\ell+1}$, of norm at most $\beta$, with $f(x)=ct^{\circ}$ is $`\varepsilon_{\mathrm{SIS}}(\beta)`$.

Except in Proposition 15, the $\varepsilon$ of an assumption refers to a reduction that runs the adversary once, may use a random oracle of its own, and samples discrete Gaussians exactly.

The reduction's own oracle has a price. Against $Q$ quantum queries a $2Q$-wise independent function can replace it, at time of order $Q$ for each query, as [Kiltz, Lyubashevsky and Schaffner](https://eprint.iacr.org/2017/916) recall. The assumption is then taken at time of order $Q^2$. This matters in sets 5 and 6. There the block sizes of Theorems 2 and 4 have quantum core-SVP [costs](../../code/keys/list-rejection-signature/reach.py) of $2^{164}$ to $2^{194}$, which $Q^2$ passes between $Q=2^{82}$ and $2^{97}$. Beyond that we need the assumptions to hold relative to the oracle, or a quantum-secure pseudorandom function in its place.

The solver of SelfTargetMSIS in Theorem 2 can do without an oracle of its own, at four queries per query in place of two. As $\Pi$ acts freely, the place of $H'$ in its orbit, at inputs with a reserved prefix, gives the $\gamma(\cdot)$ of Lemma 5. The reductions of Theorem 2 also look each query up among at most $8q_s$ programmed lists. Without memory that can be read in superposition, each look-up passes over all of them.

## C. The construction

### Two tests on spectra

How long $cx$ can be depends on the *spectrum* of $x$, the values $\sum_i|x^{(i)}(\zeta)|^2$ at the roots. A peak in the spectrum of $r$ can make $cr$ long, and an uneven spectrum of $s$ makes the ratios wilder. So we test both, using only integers.

Let $`g=\sum_i\omega_ix^{(i)}x^{(i)*}`$, with integers $\omega_i\ge 0$. Its constant coefficient $g_0$ is its mean over the roots. For $`0\le a<d/2`$, we enclose its deviation from that mean at the $`a`$th pair of roots between

```math
E_a^{\pm}(g)=2^{-16}\Big(2\sum_{u=1}^{d/2-1}g_uC_{au}\pm\frac{d}{2}g_0\Big),\qquad\text{where }C_{au}=\lfloor 2^{16}\cos(\pi u(2a+1)/d)\rceil.
```

The *randomizer test* takes $x=r$ and all $\omega_i=1$. It sets $\mathrm{ok}(r)=1$ if $g_0+E_a^{+}\le B_s^2$ for all $a$, and its pass rate is $`p_{\mathrm{ok}}=p(\mathrm{ok})`$.

The *key filter* takes $x=s$ and $`\omega_i=\mathsf{w}_e`$ on block $e$, with all quantities multiplied by $2\ln 2/2^{28}$. A key passes if

- its mean is small: $`g_0\le\mathsf{p}_{\mathrm{hi}}`$;
- no value is extreme: $`g_0+E_a^{-}\ge\mathsf{p}_{\mathrm{lo}}`$, $E_a^{-}\ge x_0$ and $E_a^{+}\le x_9$ for all $a$; and
- not too much lies above each of eight knots between $x_0$ and $x_9$: $`2\sum_a(E_a^{+}-x_i)_{+}\le Y_i`$ for $i=1,\ldots,8$.

These constants are integer multiples of $d(\ell_k\sigma_1^{-2}+\ell_2\sigma_2^{-2})/1024$, so the irrational factor cancels. The pass rate under $\mathcal{S}$ is $p_K$, about a third.

### Keys

**KeyGen** (seed, $id$). Take the least counter below $2^{16}$ for which $s\gets\mathcal{S}$, read from $F(\mathrm{seed};\text{key},id,\text{counter})$, passes the filter. Put $t=f(s)$, $ak=H_k(t)$ and $nk=F(\mathrm{seed};\text{nk},id)$. The device reruns this for every signature.

**Rand** (on the host, from $t$ and a string $\mathsf{rs}$ of 512 true random bits). For $`i=0,1,\ldots<2^{16}`$, make one *try*. Read $r_1\gets p_1^{m_1}$ from $F(\text{rand},\mathsf{rs},i)$, and round to the grid:

```math
x=t+Ar_1-b+\lfloor\Delta/2\rfloor\bmod q,\qquad\tau=\lfloor x/\Delta\rfloor,\qquad r_2=\lfloor\Delta/2\rfloor-(x\bmod\Delta).
```

Stop if $\tau\in[0,J_r)^n$ and $\mathrm{ok}(r)=1$, which takes about 110 tries in set 3. Then $rk=b+\Delta\tau=t+f(r)$. The string $\tau$ is published, and its digest is $`\rho=H_{\rho}(\tau)`$.

### Tags and the relation

A signature must fix which note it spends without showing it. So each action publishes a salted hash of what it is, which both the device and the proof open.

Every action has a 16-bit index, a type (spend, change or pay) and a $\lambda$-bit note commitment $cm$. It belongs to a *group*, the actions that a device displays together. The group's digest is $gd=H_d(\text{list of (index, type, }cm))$, with indices increasing, and the action's *label* is $\mathsf{x}=(\text{index},\text{type},cm,gd)$.

The action publishes $\mathsf{tag}=H_g(\mathsf{x},\theta)$, where $\theta$ has $\lambda+272$ true random bits. Validators bind this to the key as the *derived tag* $\mathsf{tag}'=H_t(\rho,\mathsf{tag})$. The transaction's *sighash* $\mathsf{m}$ is $H_m$ of all derived tags in index order, with the balance, fee, chain, expiry, any public payments and a digest of the ciphertexts that deliver the notes. The message to be signed is $\mu=(\mathsf{tag}',\mathsf{m})$.

The statement of an action's proof holds its index and $\mathsf{tag}'$. Every action opens $\mathsf{tag}'$ to $(\rho,\mathsf{x},\theta)$, with its true index, kind (spend or output) and $cm$. A spend also proves that

- $cm$ opens to $H_k(t)$, for some $t\in[0,q)^n$;
- $`\rho=H_{\rho}(\tau)`$, for some $\tau\in[0,J_r)^n$; and
- $t+f(r)=b+\Delta\tau$, for some $r$ with $`\Vert r\Vert_{\infty}\le\max(\Delta,2a_0)`$ and $\mathrm{ok}(r)=1$ over the integers.

### The trial

The trial is a list trial with $X=R^{\ell}$ and $v_c=cs$. Its reference and targets are the Gaussian confined to the grid:

```math
T_0(y)=D(y)\,I(f(y)),\qquad T_c(z)=D(z)\,I(f(z)-ct),\qquad\mathrm{com}(y)=w(f(y)).
```

The proposal draws $y_1$ freely, and then uses $y_2$ to step onto the grid. Each coordinate of $y_1$ comes from a table $P_1$ of 32-bit integer weights, positive on $`[-\mathsf{t}_1,\mathsf{t}_1]`$ and zero outside, with $`\mathsf{t}_1\le 16\sigma_1`$ and $P_1\le 1/(2.4\sigma_1)$. Put $u=Ay_1-b'$. For each coordinate, draw $j_i\in\mathbb{Z}$ from a table $P_2(\cdot\mid u_i)$ of 32-bit weights, and put $`y_{2,i}=\mathrm{rep}(j_i)-u_i`$ and $w_i=j_i\bmod J$. For uniform $u_i$, each value of $w_i$ must have probability at most $2/J$.

A long list is affordable because the nonce enters all the ratios through a single ring element,

```math
g=\sum_is^{(i)*}y^{(i)}/\sigma_{(i)}^2,
```

where $`\sigma_{(i)}`$ is the width of component $i$. The ratio is $\exp(-\langle g,c\rangle-V_c/2)$, with $`V_c=(cs)^T\Lambda_{\sigma}(cs)`$, and the key filter ensures that $`V_c\ge k\mathsf{p}_{\mathrm{lo}}`$ (Lemma 6). So the ratio is at most $`X_c=\exp(-\langle g,c\rangle-k\mathsf{p}_{\mathrm{lo}}/2)`$, whose exponent needs only a signed sum of $k$ coefficients of $g$. The pick uses fixed-point numbers with

```math
\min(X_{c_a},ML)\le u_a\le\kappa X_{c_a}+\varphi_0,\qquad\kappa\ge 1.
```

After a missed pick, the ratio test runs on a uniform entry and its result is dropped. No other exit may depend on $s$.

A build fixes $P_1,P_2,M_0,M,\kappa$ and $\varphi_0$, under these rules.

- It has $M_0M\le 8$, and its loops run at most $n_T=\lfloor 128M_0M\rfloor\le 2^{10}$ trials.
- It has precision $\eta_s\le 2^{-160}$ in the sense of Lemma 1(c), and so does its weight test if that is separate.
- It decides from $(s,y,w,\mathbf{c})$ and its randomness only. A separate weight test decides from $(y,w)$ and its randomness only, which Lemma 6(b) allows and Sim needs.
- It must certify bounds $`\bar{\delta}_0`$ and $`\bar{\delta}_1`$ for Lemmas 11 and 12, small enough that $\bar{\delta}\le 2^{-10}$ in Lemma 13.

### Signing and verifying

**Sign** (on the device). The host's request holds $id$, $\mathsf{rs}$ with the counter of the successful try, the openings of the whole group, all $\mathsf{tag}'$ and the other fields of $\mathsf{m}$, and a 512-bit salt.

1. Recompute $t,r,\tau,\rho,gd$ and $\mathsf{m}$, and the $\mathsf{tag}'$ of every index in the group, all with this $gd$.
2. Check the stopping rule of Rand, that the group's indices strictly increase, that each recomputed $\mathsf{tag}'$ equals the one supplied at its index, and that the action being signed is a spend with this $\rho$. Check that every $cm$ opens: a spend to $ak$, change to $(ak,nk)$, and a payment to its payee and value.
3. Show $ak$, each payment's payee and value, and the *residual* (spends minus change minus payments), and wait for approval.
4. Draw 256 fresh bits $\mathrm{rnd}$, and derive the 512-bit key $ck=F(\mathrm{seed};\text{nonce},ver,id,s,r,\mu,\mathrm{salt},\mathrm{rnd},\text{digest of tables})$. Read all further randomness from $F(ck;\mu,\text{counter})$.
5. Run a loop. For its accepted $(j,c,z)$, put $Z=z+cr$ and $\Sigma=(j,c,Z_1,h)$. The hint $`h\in\mathbb{Z}_J^n`$ is the offset of $w$ from the grid index nearest to $`AZ_1-c\,rk-b'`$.
6. Put $\mathrm{pass}=1$ if $\Vert Z\Vert\le B$ and the encoding of $\Sigma$ fits the fixed length. If not, return to step 5. The result is the first $\Sigma$ that passes, or $\bot$ after 8 failures or a loop that returns $\bot$.
7. Rerun the released trial, compare the results, and verify the signature. If either check fails, refuse instead of replying.
8. Reply with $\mathrm{rnd}$, and with $\Sigma$ (or zeros) encrypted by xor with the pad $F(\text{seal},ver,id,\mathsf{rs},\mathrm{salt},\mathrm{rnd},\mu)$.

The host signs outputs itself. This *output signer* runs Rand and the loops with $s=0$, $M=1$, $u_a=1$ and the same $n_T$, and derives $ck$ as above with an empty seed and a fresh salt. Every ratio is 1, so it needs only one entry of each list.

**Verify** $(\tau,\mathsf{tag},\mathsf{m},\Sigma)$. Check the lengths and decode. Check that $\tau\in[0,J_r)^n$, $`j<N_L`$ and $c\in\mathcal{C}$, and recover $w$ from the hint. Let $V$ be the centered lift of $`\mathrm{rep}(w)+b'-AZ_1+c\,rk`$, which stands in for $Z_2$. Accept if

- $\Vert(Z_1,V)\Vert\le B$ over the integers;
- the bytes received equal the encoding of $\tau$ and of $(j,c,Z_1,w)$; and
- $c\in\Pi H(w,\mu,j)$, with $\mu$ derived from $(\tau,\mathsf{tag},\mathsf{m})$.

**Rules for the host.** The strings $\mathsf{rs}$ and $\theta$ are fresh for every attempt, and the salt for every request. None of them derives from the seed. Transaction identifiers do not cover $\Sigma$.

At most $\nu$ signatures are published under one $rk$, where $\nu$ is 1 or 2 according to the set. A signature shown to a counterparty, relay or aggregator counts as published. After $\bot$, or when in doubt, the host draws new $\mathsf{rs}$ and $\theta$. A host that is cloned or rolled back can lose the count, and beyond the cap Theorems 3 and 4 say nothing.

The request holds $\mathsf{rs}$, so it is kept from anyone who might link. A device that holds only a seed has no key that a holder of the seed lacks. Privacy against such a person therefore needs the request to go unrecorded.

**Lemma 6 (algebra).** (a) At $\zeta=e^{\pm\pi i(2a+1)/d}$ we have $E_a^{-}\le g(\zeta)-g_0\le E_a^{+}$. So $\mathrm{ok}(r)=1$ gives $\Vert cr\Vert\le\sqrt{k}B_s$. For a filtered key, the spectrum $`\mathsf{p}_s(\zeta)=\sum_i|s^{(i)}(\zeta)|^2/\sigma_{(i)}^2`$, its mean $\bar{\mathsf{p}}$ and its deviation $`E=\mathsf{p}_s-\bar{\mathsf{p}}`$ satisfy

```math
\bar{\mathsf{p}}\le\mathsf{p}_{\mathrm{hi}},\qquad\mathsf{p}_s\ge\mathsf{p}_{\mathrm{lo}},\qquad E\in[x_0,x_9],\qquad\sum_{\zeta}(E-x_i)_{+}\le Y_i.
```

(b) With the $g$ of the trial, $\varrho_c(y)=\exp(-\langle g,c\rangle-V_c/2)\le X_c$. Also $\delta_2=0$, and $T_0/P$ is a function of $(y,w)$ that does not involve $(A,b,b')$.

(c) We have $`f(y)=f(z)-ct=f(Z)-c\,rk`$. Both pass and $\Sigma$ are functions of $(j,c,Z,w)$, and a released $\Sigma$ verifies.

(d) If Verify accepts and $rk=t+f(r)$ with $\mathrm{ok}(r)=1$, then $x=(Z_1,V)-cr$ has $f(x)-ct=\mathrm{rep}(w)+b'$ and $\Vert x\Vert\le\beta:=B+\sqrt{k}B_s$.

Part (d) is what makes it safe to let the host choose $r$: a signature under any allowed shift of $t$ turns into a somewhat longer one under $t$ itself.

*Proof.* (a) Since $`g=g^{*}`$, we have $`g_{d-u}=-g_u`$ and $`g_{d/2}=0`$, so $`g(\zeta)=g_0+2\sum_{0<u<d/2}g_u\cos(\pi u(2a+1)/d)`$. Each $g_u$ is a weighted inner product of $x$ with an isometric image of $x$, so $|g_u|\le g_0$. Rounding the cosines therefore moves $2^{16}g(\zeta)$ by at most $(d/2)g_0$. Parseval gives $`\Vert cr\Vert^2\le k\max_{\zeta}g(\zeta)`$.

(b) As $f(y+cs)-ct=f(y)$, the factors $I$ agree, so $\varrho_c=D(y+cs)/D(y)$. Here $`y^T\Lambda_{\sigma}cs=\langle g,c\rangle`$, and Parseval gives $`V_c=\frac{1}{d}\sum_{\zeta}|c(\zeta)|^2\mathsf{p}_s(\zeta)\ge k\mathsf{p}_{\mathrm{lo}}`$. The proposal involves the parameters only through $u$, and on the grid $u\equiv\mathrm{rep}(w)-y_2$.

(c) By linearity $`AZ_1-c\,rk-b'\equiv\mathrm{rep}(w)-Z_2`$, and $V$ is the shortest lift of $Z_2$, so that $\Vert V\Vert\le\Vert Z_2\Vert$.

(d) The definition of $V$ gives $`f(Z_1,V)-c\,rk=\mathrm{rep}(w)+b'`$. ∎

## D. The three games

**Unforgeability against the host.** There are $N$ keys, with distinct (seed, $id$). The adversary gets the parameters and all $t_i$ and $nk_i$, and makes $q_H$ quantum queries to $H$. It calls Sign classically, at most $q_s$ times per key and $q_t$ times in all, and chooses every input, even $ver$ and $\mathrm{rnd}$. Sign is a function of the seed and these inputs, so clones and rollbacks add nothing, provided that $q_s$ counts all copies.

A call that passes all checks counts as approved. It records $(i,\mathsf{x},\mathsf{m})$, and reveals the counter of KeyGen and all exits. On any other call no loop runs.

The adversary wins by spending a note without such a record. It must give a verifying $`(\tau^{*},\mathsf{tag}^{*},\mathsf{m}^{*},\Sigma^{*})`$, a spend witness for the derived $`\mathsf{tag}^{\prime*}`$ with label $`\mathsf{x}^{*}`$, and an opening of $`cm^{*}`$ to some $ak_i$, where $`(i,\mathsf{x}^{*},\mathsf{m}^{*})`$ is not recorded. A real host gives only a proof. To get the witness we assume a straight-line extractor, and under [recursion](../../07-recursion.md) that is a heuristic.

The game reveals no seed. Keys under seeds that the host holds from the start add nothing, since it can run them itself. If it may also open seeds as it goes, and must win against a key whose seed is unopened, Theorem 2 holds with $`\varepsilon_{\mathrm{prf}}`$ replaced by $N$ times the advantage against one seed and the keys $ck$ derived from it. To see this, set collisions aside first. Then for each $i$ replace $F$ only under the seed of key $i$ and those keys, give the reduction the other seeds, and stop if that seed is opened.

**Unlinkability.** Index 0 stands for the output signer, so there are $N'=N+1$ signers. The adversary gets the parameters and all seeds, and chooses $ver$ and $\mathrm{rnd}$. It is unbounded, except that it makes at most $q_H$ quantum queries to $H$ and $q_F$ to $F$.

Up to $q_c$ times, it submits two choices of signer and label, $`(i_0,\mathsf{x}_0)`$ and $`(i_1,\mathsf{x}_1)`$, and receives $(\tau,\mathsf{tag})$ for the one that the challenger's bit selects. Later it submits up to $\nu$ sighashes for that action. For each it receives $\Sigma$ or $\bot$, and the encrypted reply, which is a uniform string for index 0. Its advantage is the difference between its probabilities of answering 1 under the two bits.

The challenger skips the checks and the display of Sign. The adversary sees no timing, and the game omits nullifiers and the rest of the action. A zero-knowledge proof would add its simulation error once for each value of the bit.

**Third-party forgery.** This is the same game, with one choice per action and an efficient adversary. It wins with a $`(\mathsf{tag}^{*},\mathsf{m}^{*},\Sigma^{*})`$ that verifies under a returned $\tau$ and was not returned for that action. A zero-knowledge proof, whose witness holds $r$, would add its simulation error once.

## E. The lattice trial meets Condition C

To use section A, we need targets of mass nearly 1, commitments that are hard to guess, and a small missing mass. The grids complicate all three. So we first show that, over random parameters, the grids average out (Lemmas 7 to 10). We can then bound the proposal term and the overflow term as if the nonce were a plain Gaussian (Lemmas 11 and 12), and collect the results (Lemma 13). The numerical inequalities along the way hold for all six parameter sets, as we [compute](../../code/keys/list-rejection-signature/side_conditions.py) in double precision.

### The grids average out

Put $`\vartheta(a)=\sum_{j\in\mathbb{Z}}e^{-aj^2}`$. A wide Gaussian sums to its integral, wherever it is centered.

**Lemma 7 (Poisson).** In dimension $m'$, put $\mathcal{I}=(2\pi)^{m'/2}\det\Lambda^{-1/2}$. Then $`\rho_{\Lambda}(\mathbb{Z}^{m'})\ge\mathcal{I}`$, and if $\Lambda\preceq\lambda_0I$, then $`|\rho_{\Lambda}(\mathbb{Z}^{m'}-\mu)/\mathcal{I}-1|\le\vartheta(2\pi^2/\lambda_0)^{m'}-1`$.

*Proof.* Poisson summation gives $\mathcal{I}\sum_ae^{-2\pi^2a^T\Lambda^{-1}a}\cos 2\pi\langle a,\mu\rangle$, and $a^T\Lambda^{-1}a\ge\Vert a\Vert^2/\lambda_0$. ∎

We write $`\eta=\vartheta(80\pi^2)^{2m}-1<2^{-1120}`$, which bounds this error for $\lambda_0=1/40$ and $m'\le 2m$.

Our choice of $q$ makes $R_q$ a product of just two large fields. A random matrix over it is then nearly a universal hash, and the exceptions lie in two sparse lattices.

**Lemma 8 (ring).** Write $q=a_1^2+a_2^2$ and $`\pi_{\pm}=a_1\pm a_2\iota`$.

(a) $R_q$ is the product of the fields $`R/\pi_{\pm}R`$, of size $q^{d/2}$. Multiplication by $`\pi_{\pm}`$ is $\sqrt{q}$ times a rotation of each coordinate pair $(i,i+d/2)$.

(b) Let $\hat{A}$ be a uniform matrix over $R_q$, and let $g_1,g_2,\ldots$ be linearly independent modulo the span of $v_1,v_2,\ldots$ in both fields. Then the $\hat{A}g_a$ are uniform, independent, and independent of the $\hat{A}v_i$.

(c) $`q^n\Pr_A[f(e)=0]-1\le\mathsf{k}(e):=q^{n/2}([e\in\pi_{+}R^{\ell}]+[e\in\pi_{-}R^{\ell}])+q^n[e\in qR^{\ell}]`$.

(d) A coset of $`\pi_{\pm}R`$ has at most $(W/\sqrt{q}+1.5)^d$ points in a cube of side $W$.

*Proof.* (a) As $\iota^2=-1$, each $`\pi_{\pm}`$ acts on the pairs as stated and has index $q^{d/2}$, and $`\pi_{+}\pi_{-}=q`$. Since $q\equiv 5\pmod 8$ has order $d/2$ modulo $2d$, the polynomial $x^d+1$ has two irreducible factors modulo $q$. So $R_q$ is a product of two fields, and the kernels of the maps onto them are the only ideals of that index that contain $q$. The two ideals $`\pi_{\pm}R`$ differ, since otherwise they would contain the coprime integers $2a_1$ and $q$.

(b) The images of $\hat{A}$ in the two fields are independent uniform matrices. In each, extend a basis of the span by the $g_a$.

(c) In one field, $q^{n/2}\Pr[f(e)=0]$ is 1 if $e_1\ne 0$, is $q^{n/2}$ if $e=0$, and is 0 otherwise. Multiply the two, and use $`\pi_{+}R\cap\pi_{-}R=qR`$.

(d) In each pair of coordinates, the points have disjoint square cells of area $q$ inside a square of side $W+\sqrt{2q}$. ∎

The next lemma does most of the work. A Gaussian sum confined to the grid is, up to a tiny variance, the unconfined sum with a uniform commitment $w$. We allow one or two responses at once, because section G looks at two signatures under one key.

**Lemma 9 (grid sums).** Let $`\nu'\in\{1,2\}`$, and let $`\mathsf{d}=D_{\Lambda,\mu}`$ be a distribution on tuples $`Z=(Z_a)_{a\le\nu'}`$ of vectors in $R^{\ell}$. Suppose that $\Lambda$ consists of multiplication matrices, does not couple the two blocks, and is at most $\sigma_e^{-2}I$ on block $e$. Fix $c_a\in R$, let $(A,rk,b')$ be uniform, and put $`\bar{I}=\prod_aI(f(Z_a)-c_a\,rk)`$, with grid indices $w_a$.

(a) For every value of the parameters and the first blocks, the average of $\bar{I}$ over the second blocks is at most $2^{n\nu'}$.

(b) Given the rest of $Z$, the block $`Z_{a,1}`$ lies in a given coset of $`\pi_{\pm}R^{\ell_1}`$ with probability at most $2q^{-m_1/2}$.

(c) Let $\psi(Z,w)\in[0,1]$ not involve the parameters. Put $`Y=\sum_Z\mathsf{d}\,\psi\bar{I}`$, and $`\bar{y}=\mathrm{E}_{\mathsf{d}\times U}\psi`$ with uniform $w_a$. Then

```math
\mathrm{E}(Y-\bar{y})^2\le\varepsilon_c^2:=2^{4n+5}q^{d-m_1/2}<2^{-3100}.
```

The same holds for averages of such sums. For $\nu'=1$, $`\mathrm{E}_{b'}Y=\bar{y}`$ for every $\psi\ge 0$.

*Proof.* (a) Given all other coordinates, one coordinate is a discrete Gaussian of precision at most $\sigma_2^{-2}$. Its factor of $\bar{I}$ is $q/J$ times the indicator of a set with gaps of at least $g=\lfloor q/J\rfloor$. A unimodal function, summed over such a set, gives at most its maximum plus $1/g$ times its integral. By Lemma 7, the factor's conditional mean is at most $`(q/J)(1/(\sqrt{2\pi}\sigma_2)+1/g)/(1-\eta)<1.65`$. Remove the factors one at a time.

(b) The conditional distribution is $`D_{\Lambda',\mu'}`$, where $\Lambda'\preceq\sigma_1^{-2}I$ is a diagonal block of $\Lambda$. It commutes with $`\pi=\pi_{\pm}`$, and $\pi^T\pi=q$, so the coset has weight $`\rho_{q\Lambda'}(\mathbb{Z}^{m_1}-\mu'')`$. By Lemma 7, its probability is at most $`q^{-m_1/2}\vartheta(2\pi^2\sigma_1^2/q)^{m_1}/(1-\eta)\le 1.001\,q^{-m_1/2}`$.

(c) Put $\hat{A}=(A,rk,b')$ and $`g_a=(Z_{a,1},-c_a,-1)`$, so that $`f(Z_a)-c_a\,rk-b'=\hat{A}g_a+Z_{a,2}`$. If the $g_a$ are independent in both fields, Lemma 8(b) gives $`\mathrm{E}[\psi\bar{I}]=\mathrm{avg}_w\psi`$. For a single $g_a$, this needs only the randomness of $b'$.

Expand $Y^2$ over pairs $(Z,Z')$, each of which gives at most four such vectors. If one vector depends on the earlier ones in a field, the last coordinate forces the coefficients to sum to 1, so its first block lies in one of at most $q^d$ cosets. By (b), such pairs have probability $`p_{\mathrm{dep}}\le 12q^{d-m_1/2}`$, and by (a) they contribute at most $`2^{4n}p_{\mathrm{dep}}`$. So $`\mathrm{E}Y^2\le\bar{y}^2+2^{4n}p_{\mathrm{dep}}`$ and $`\mathrm{E}Y\ge\bar{y}-p_{\mathrm{dep}}`$. Averages follow by the triangle inequality in mean square. ∎

In particular, fix $s$. A sum $\sum_zT_c(z)\psi(z,w)$ over a target is the case $\nu'=1$, $Z=z-cs$, $\mu=-cs$ and $c_1=0$, so its mean is $`\mathrm{E}_{D\times U}\psi`$. The same reasoning handles the key's grid, and shows that commitments seldom collide.

**Lemma 10 (Rand and commitments).** Fix $s$, and put $`\alpha(r,\tau)=p(r)\,\mathrm{ok}(r)\,(q/J_r)^n\,[f(s+r)=b+\Delta\tau]`$. Let $`p_{\mathrm{wr}}=(\Delta J_r/q)^n\ge 0.8`$ be the fraction of points that round to a $\tau$ in range.

(a) One try of Rand stops with output $(r,\tau)$ with probability $`p_{\mathrm{wr}}\alpha(r,\tau)`$, and $`\mathrm{E}_b\sum_{\tau}\alpha(r,\tau)=p(r)\,\mathrm{ok}(r)`$.

(b) For $\psi(r)\in[0,1]$, $`\mathrm{E}(\alpha(\psi)-p(\mathrm{ok}\,\psi))^2\le 4((3a_0/\sqrt{q}+1.5)/a_0)^{m_1}<2^{-6150}`$.

(c) $`\mathrm{E}\chi\le\bar{\chi}:=(2/J)^n+2((32\sigma_1/\sqrt{q}+1.5)/(2.4\sigma_1))^{m_1}<2^{-4800}`$.

*Proof.* (a) Given $r_1$, at most one pair $(r_2,\tau)$ in range satisfies the equation, and it is the one that Rand computes. Also $p(r)=p_1^{m_1}(r_1)\Delta^{-n}$.

(b) Write $`\alpha(\psi)=\sum_{r_1}p_1^{m_1}(r_1)\Psi(r_1,Ar_1-b+t)`$ with $`0\le\Psi\le 1/p_{\mathrm{wr}}`$. By Lemma 8(b), two terms are independent unless $`r_1-r'_1`$ vanishes in a field. Bound the probability of that by $p_1\le 1/a_0$ and Lemma 8(d).

(c) Likewise, if $`y_1-y'_1`$ is non-zero in both fields, then $u$ and $u'$ are independent and uniform. The two commitments are then independent, with no value of probability above $(2/J)^n$, and collide with at most that probability. ∎

### The proposal term

The weight test loses mass where $T_0/P$ exceeds $M_0$. That quotient has two sources. One is the tables' error. The other is the grid: the proposal always steps onto it, whereas the Gaussian lands there a little more easily from some $u_i$ than from others, by the factor $\mathcal{N}(u_i)$. We bound the tail of the product by a high moment. Put $C_g=g^g/(g+1)^{g+1}$. This is the maximum of $(1-a)a^g$ on $[0,1]$, so $`(1-a)_{+}\le C_ga^{-g}`$ for all $a>0$.

**Lemma 11 (exact-test proposal).** Suppose that

- $D_1\le(1+e_1)P_1$ on $`[-\mathsf{t}_1,\mathsf{t}_1]`$;
- $P_2(j\mid u)>0$ whenever $`|\mathrm{rep}(j)-u|\le\mathsf{t}_2`$; and
- $(q/J)D_2(\mathrm{rep}(j)-u)\le(1+e_2)\mathcal{N}(u)P_2(j\mid u)$ wherever $P_2>0$.

Then for every $g>0$ and every key with coefficients in $[-2,2]$, both $\mathrm{E}\delta_0$ and $`\mathrm{E}|(T_0-M_0P)_{+}|`$ are at most

```math
C_gM_0^{-g}(1+e_1)^{gm_1}(1+e_2)^{gn}\big(\mathrm{avg}_u\,\mathcal{N}(u)^{g+1}\big)^n+\sum_{e=1,2}m_e\max_{|a|\le 2k}\Pr_{x\gets D_e}[|x-a|>\mathsf{t}_e].
```

*Proof.* Let $\Omega=T_0/P\in(0,\infty]$. Then $`\delta_0=\mathrm{avg}_c\sum_zT_c(z)(1-M_0/\Omega(z-cs,w))_{+}`$, and by Lemmas 6(b) and 9 its mean is an expectation over $(z,w)\gets D\times U$. The event $\Omega=\infty$ means that the nonce lies outside the tables, and as $`\Vert cs\Vert_{\infty}\le 2k`$, it gives the last sum. Elsewhere the summand is at most $C_gM_0^{-g}\Omega^g$, and

```math
\Omega\le(1+e_1)^{m_1}(1+e_2)^n\prod_i\mathcal{N}(u_i),\qquad u_i=u_i^{\circ}+(cs)_{2,i},\qquad u_i^{\circ}=\mathrm{rep}(w_i)-z_{2,i}.
```

Under $D\times U$ the $u_i^{\circ}$ are independent, with distribution $\mathcal{N}/q$. Hölder's inequality removes the shift, since $`\mathrm{avg}_u\mathcal{N}(u)\mathcal{N}(u+a)^g\le\mathrm{avg}_u\mathcal{N}^{g+1}`$. The second quantity is the case $s=0$. ∎

### The overflow term

It remains to show that the ratios in a list almost never sum to more than $ML$. In set 3 we want a bound near $2^{-135}$, far beyond the reach of simulation, and we want it for every key that passes the filter.

A list can overflow in two ways: one orbit is huge, or many are a little large. We separate them at a threshold $\Theta$. The excess of one orbit over $\Theta$ is bounded by an $`h`$th moment, which gives the term $\mathcal{A}$ below. What remains is, for a fixed nonce, a sum of bounded independent terms, and has a Chernoff bound that depends only on the length of $g$. So we sort nonces into shells by $\Vert g\Vert^2$. Up to level $Q_i$, the Chernoff bound is $b_i$, and the probability of lying beyond that level is at most $`\mathcal{P}_i`$.

Three pieces of notation help. First, the pick's constants enter as $`\kappa'=\kappa e^{-k\mathsf{p}_{\mathrm{lo}}/2}`$ and $M''=(M-\varphi_0)L/\kappa'$, and powers of an orbit's sum bring in $`W_{ij}^h=((h-2i)^2+(h-2j)^2)/2`$.

Second, the key enters only through convex functions of its spectrum, and the filter's knots are there to bound them. For a convex $\phi$ on $[x_0,x_9]$, whose chords between successive knots have slopes $`\mathsf{s}_0,\ldots,\mathsf{s}_8`$, put

```math
\langle\phi\rangle=d(\phi(x_0)-\mathsf{s}_0x_0)+\sum_{i=1}^8(\mathsf{s}_i-\mathsf{s}_{i-1})Y_i.
```

Third, a random challenge is described by two bounds. With $p'=k/d$, let $v$ satisfy $1-p'+p'\cosh x\le e^{vx^2/2}$ for all $x$. Let $`\mathcal{K}(y)\ge\mathrm{avg}_ce^{\langle x,c\rangle}`$ whenever $\Vert x\Vert^2\le y$.

**Lemma 12 (overflow, every filtered key).** Choose $\Theta>0$, an integer $h\ge 2$ with $`h^2vx_9<1`$, levels $`Q_1<\ldots<Q_l`$, and tilts $\omega_i>0$ and $`0<\omega'_i<1/(2(\mathsf{p}_{\mathrm{hi}}+x_9))`$. Put $`\mathcal{P}_0=1`$ and

```math
\mathcal{A}=2C_{h-1}\Theta^{1-h}\sum_{i,j}\binom{h}{i}\binom{h}{j}\exp\Big(\tfrac{1}{2}W_{ij}^hk\mathsf{p}_{\mathrm{hi}}+\big\langle-\tfrac{1}{2}\ln(1-W_{ij}^hvx)\big\rangle\Big),
```

```math
\mathcal{P}_i=\min\Big(1,(1+\eta)\exp\Big(-\omega'_iQ_i+\big\langle-\tfrac{1}{2}\ln(1-2\omega'_i(\mathsf{p}_{\mathrm{hi}}+x))\big\rangle\Big)\Big),
```

```math
\psi_i=1+\sum_{a\ge 1}\frac{\omega_i^a}{a!}\min_{0\le e\le a}\Theta^{a-e}\sum_{i',j'}\binom{e}{i'}\binom{e}{j'}\mathcal{K}(W_{i'j'}^eQ_i).
```

Choose numbers $`0=b_0\le\ldots\le b_{l+1}=N_L\Theta`$ such that each $b_i$ with $1\le i\le l$ is at least $N_L\Theta$ or at least $e^{-\omega_iM''-1}\psi_i^{N_L}/\omega_i$. Then for every filtered key,

```math
\mathrm{E}\delta_1\le\frac{\kappa'}{L}\Big(N_L\mathcal{A}+\sum_{i=1}^{l+1}\mathcal{P}_{i-1}(b_i-b_{i-1})\Big).
```

For $\mathcal{K}(y)$ one may take the least of three bounds: $e^{\sqrt{ky}}$; $`\xi^{-k}e^{dA_0+b_{*}y}/\binom{d}{k}`$; and, when $\xi=k/(d-k)$, $`(1-p')^de^{dA_0+b_{*}y}`$. In the second $\xi>0$ is arbitrary. The last two hold for any $A_0$ and $`b_{*}`$ with $`\ln(1+\xi\cosh x)\le A_0+b_{*}x^2`$ for all $x$.

A [program](../../code/keys/list-rejection-signature/overflow.py) searches for these choices, and then evaluates the bound in interval arithmetic, without the factor $1+\eta$. In set 3, with $M=5.2$, $\kappa=1.07$ and $\varphi_0=2^{-14}$, the bound is below $2^{-135.7}$.

*Proof.* By Lemma 6(b), $`\varrho_{c_a}\le X_{c_a}`$. So the rule for the pick in section C gives $`\min(\varrho_{c_a},ML)\le u_a`$ and $`\max(u_a,\varrho_{c_a})\le\kappa X_{c_a}+\varphi_0`$. Write $`X(c)=\sum_{\gamma\in\Pi}e^{\langle g,\gamma c\rangle}`$ for the sum over an orbit. Lemmas 1(b) and 9 give

```math
L\,\mathrm{E}\delta_1\le\kappa'\,\mathrm{E}\Big(\sum_jX(c_j)-M''\Big)_{+}\le\kappa'\,\mathrm{E}\Big[\sum_j(X(c_j)-\Theta)_{+}+\Big(\sum_j\min(X(c_j),\Theta)-M''\Big)_{+}\Big],
```

for $y\gets D$ and independent uniform $c_j$. We call the two parts the large entries and the bulk.

*Powers.* With $h_0=\langle g,c\rangle$ and $h_1=\langle g,\iota c\rangle$, the orbit's sum factors: $X=2\cosh h_0+2\cosh h_1=2\cosh\frac{h_0+h_1}{2}\cdot 2\cosh\frac{h_0-h_1}{2}$. So

```math
X^h=\sum_{i,j}\binom{h}{i}\binom{h}{j}e^{\langle g,(a+a'\iota)c\rangle},\qquad a=h-i-j,\qquad a'=j-i.
```

At every root, $`|a+a'\iota(\zeta)|^2=a^2+a^{\prime 2}=W_{ij}^h\le h^2`$. We write $W$ for this value.

*Chords.* A convex $\phi$ lies below its interpolant $`\phi(x_0)+\mathsf{s}_0(x-x_0)+\sum_i(\mathsf{s}_i-\mathsf{s}_{i-1})(x-x_i)_{+}`$. The slopes increase and $`\sum_{\zeta}E=0`$, so Lemma 6(a) gives $`\sum_{\zeta}\phi(E(\zeta))\le\langle\phi\rangle`$.

*Large entries.* We have $`(X-\Theta)_{+}\le C_{h-1}\Theta^{1-h}X^h`$. Average each term of $X^h$ over the nonce first. For $c'\in R$, completing the square over the shifted lattice $\mathbb{Z}^m-c's=\mathbb{Z}^m$ gives $`\mathrm{E}_ye^{\langle g,c'\rangle}=e^{V_{c'}/2}`$, and Parseval gives $`V_{(a+a'\iota)c}=WV_c`$. Let $\Gamma$ be the multiplication matrix with eigenvalues $`\mathsf{p}_s(\zeta)`$. Then $O=\Gamma-\bar{\mathsf{p}}I$ has zero diagonal, and $V_c=k\bar{\mathsf{p}}+c^TOc$.

To average $e^{Wc^TOc/2}$ over $c$, we pass first to independent coordinates and then to normal ones. Let $`\mathsf{a}_j`$ be its average over ternary $c$ with $j$ non-zero coefficients. A uniform $c$ with $j+1$ of them is one with $j$ plus a signed new coordinate, in which the exponent is affine. So $`\mathsf{a}_{j+1}\ge\mathsf{a}_j`$ by Jensen's inequality. Let $\tilde{c}$ have independent coordinates, each non-zero with probability $p'$. The average over $\tilde{c}$ is at least $`\mathsf{a}_k\Pr[\mathrm{Bin}(d,p')\ge k]\ge\mathsf{a}_k/2`$, since the probability is 0.53 or 0.52 in our sets.

The exponent is affine in each coordinate, and $`\mathrm{E}e^{x\tilde{c}_i}\le e^{vx^2/2}`$. So we may replace the coordinates, one at a time, by centered normals of variance $v$. The expectation is then $`\prod_{\zeta}(1-WvE(\zeta))^{-1/2}`$, and the chords give $`\mathrm{E}(X-\Theta)_{+}\le\mathcal{A}`$.

*The bulk.* Fix $g$ with $\Vert g\Vert^2\le Q_i$. Use $`x_{+}\le e^{\omega_ix-1}/\omega_i`$ and the independence of the $c_j$, and expand $e^{\omega_i\min(X,\Theta)}$ as a series. In it, $\min(X,\Theta)^a\le\Theta^{a-e}X^e$, and each exponent in $X^e$ is $\langle x,c\rangle$ for some $x$ with $\Vert x\Vert^2=W\Vert g\Vert^2$. So the series has mean at most $\psi_i$. The bulk never exceeds $N_L\Theta$, so in either case its conditional mean is at most $b_i$. For any $g$, that mean is therefore at most $`b_1+\sum_{i\ge 2}(b_i-b_{i-1})[\Vert g\Vert^2>Q_{i-1}]`$.

*Shells.* Let $S$ be the matrix of $c\mapsto cs$, so that $`g=S^T\Lambda_{\sigma}y`$ and $`\Gamma=S^T\Lambda_{\sigma}S`$. With $`\Lambda'=\Lambda_{\sigma}-2\omega'\Lambda_{\sigma}SS^T\Lambda_{\sigma}`$, Lemma 7 gives

```math
\mathrm{E}e^{\omega'\Vert g\Vert^2}=\rho_{\Lambda'}(\mathbb{Z}^m)/\rho_{\Lambda_{\sigma}}(\mathbb{Z}^m)\le(1+\eta)\det(I-2\omega'\Gamma)^{-1/2}.
```

Markov's inequality, $`\mathsf{p}_s\le\mathsf{p}_{\mathrm{hi}}+E`$ and the chords now give $`\Pr[\Vert g\Vert^2>Q_i]\le\mathcal{P}_i`$.

*The bounds for $\mathcal{K}$.* The first is Cauchy–Schwarz. For the others, average the signs, so that $`\mathrm{avg}_ce^{\langle x,c\rangle}=\mathrm{avg}_S\prod_{i\in S}\cosh x_i`$ over sets $S$ of size $k$. The sum over $S$, times $\xi^k$, is one part of $\prod_i(1+\xi\cosh x_i)$, which gives the second. For the third, write $\cosh x_i=1+y_i$. The product is $`\sum_{S'\subseteq S}\prod_{i\in S'}y_i`$, and $\Pr[S'\subseteq S]\le p^{\prime|S'|}$. So the average is at most $\prod_i(1+p'y_i)=(1-p')^d\prod_i(1+\xi\cosh x_i)$. ∎

### Putting it together

Lemmas 11 and 12 bound means over the parameters. The tiny variance of Lemma 9 turns them into bounds for almost all parameters.

**Lemma 13 (Condition C).** Let $`\bar{\delta}_0-2^{-156}`$ and $`\bar{\delta}_1`$ bound the expressions of Lemmas 11 and 12 in every build. Put $`\bar{\delta}=\bar{\delta}_0+\bar{\delta}_1+2^{-156}`$, and let $\bar{\delta}\le 2^{-10}$, as section C requires of a build. Put $\varepsilon=2^{-900}$ and $`\varepsilon_{\mathrm{smp}}=2^{-1400}`$. For each filtered key, and for the output signer, Condition C holds for all builds except with probability $`\varepsilon_{\mathrm{bad}}=2^{-1000}`$ over the parameters. A loop with fresh lists then returns $\bot$ with probability at most $2^{-184}$.

*Proof.* The proposal and the weight test do not use the key (section C). Use the constant $M_0/(1+\eta_s)$ of Lemma 1(c). Write $\delta=\mathsf{G}(\phi)$ and $M_0p_0=T_0(\phi')$, where the lost fraction $\phi\in[0,1]$ and the kept fraction $\phi'\in[0,1]$ depend on $(s,\mathbf{c},a,z,w)$ only, by Lemma 6(b). So $|T_c|$, $\delta$ and $M_0p_0$ are sums, or averages of sums, as in Lemma 9. The first has mean 1. The second has mean at most $\mathrm{E}\delta_0+\mathrm{E}\delta_1+9\eta_s$, where the output signer has $\varrho=u=1$ and so $\delta_1=0$. The third has mean in $`[1-\mathrm{E}|(T_0-M_0P)_{+}|-9\eta_s,1]`$. By Chebyshev's inequality, some such sum in some build strays by $\varepsilon$ with probability at most $`2^{32}(|\mathcal{C}|+2)\varepsilon_c^2/\varepsilon^2<2^{-1000}`$.

To sample $T_c/|T_c|$, draw a Gaussian $z_1$ and put $u=Az_1-ct-b'$. Keep it with probability $\prod_i\mathcal{N}(u_i)/\bar{\nu}$, where $`\bar{\nu}=(\max\mathcal{N})^n<4`$, and then draw each grid point with weight $D_2$. Whenever $|T_c|\ge 1/2$, all of $2^{13}$ attempts fail with probability below $e^{-1024}$.

Finally, a trial accepts with probability at least $p=(1-\bar{\delta})/(M_0M)$. As $\bar{\delta}\le 2^{-10}$ and $M_0M\le 8$, we have $n_Tp\ge 126$ and $p\ge 1/9$, so $(1-p)^{n_T}\le\exp(-n_T(p+p^2/2))\le e^{-128}$. ∎

## F. Unforgeability

The host chooses $r$, but gains little by it. The device's loops are ordinary list signatures under $t$, and the host could have added $cr$ itself. In the other direction, Lemma 6(d) turns a forgery under any allowed $rk$ into one under $t$, of norm at most $\beta$. So the proof follows Theorem 1, and the tags make sure that an unapproved spend is a new message.

**Theorem 2 (unforgeability).** Let $Q=q_H+2^{14}q_t+1\le 2^{256}$. In the first game of section D, the host wins with probability at most

```math
\varepsilon_{\mathrm{prf}}+\varepsilon_{\mathrm{cr}}+N\big(2^{-800}+\Upsilon^{8q_s}\big(p_K^{-1}(\varepsilon_{\mathrm{LWE}}+4\varepsilon_{\mathrm{ST}}(\beta))+2^{-1100}\big)\big).
```

The factor 4 pays for the orbit, and $1/p_K$ for the key filter. The simulator's factor $\Upsilon$, from Lemma 4, is paid once for each of a key's at most $8q_s$ loops. The host chooses $ver$, so $\bar{\delta}_0$ and $\bar{\delta}$, here and in Theorems 3 and 4, are those of Lemma 13, which cover every build. The theorem is argued on paper, for quantum queries to $H$.

*Proof.* Replace $F$ by random functions, first under the seeds and then under the keys $ck$, at a cost of $`\varepsilon_{\mathrm{prf}}`$. The signing keys are now independent. Calls that derive $ck$ from equal inputs are answered from a cache, and other calls have independent randomness.

Suppose that the host wins against key $i$, and that no collision appears. Then its witness has $`t^{*}=t_i`$, and key $i$ never signed $`\mu^{*}`$. For a call on $`\mu^{*}`$ would have opened $`\mathsf{tag}^{\prime*}`$ to a recorded label $`\mathsf{x}\ne\mathsf{x}^{*}`$, which is a collision in $H_t$ or $H_g$. So it is enough to bound, for each $i$, the probability that Verify accepts a message that is new for key $i$, with $`rk^{*}=t_i+f(r^{*})`$ and $`\mathrm{ok}(r^{*})=1`$.

Fix $i$, and run the other keys honestly. Drop step 7 of Sign, which never changes the reply (Lemma 6(c)). Show the adversary every loop of key $i$, since pass, the signature and the pad can be computed from the loops, $t_i$ and the request. As in Theorem 1, Lemmas 3, 4 and 13 replace the $8q_s$ loops by Sim. A call runs at most $8n_T\le 2^{13}$ trials. The pool holds trials for every build, and $\chi$ is the maximum over builds, whose mean is at most $2^{32}\bar{\chi}$. So Lemma 10(c) gives $`\varepsilon_{\mathrm{prog}}+\varepsilon_{\mathrm{bad}}<2^{-800}`$. The counter of KeyGen is independent of the key that it accepts, and we sample it with fresh candidates.

Now $s_i$ enters only through $t_i$. Dropping the filter multiplies the probability by at most $1/p_K$, and putting a uniform $t^{\circ}$ in place of $t_i$ adds $`\varepsilon_{\mathrm{LWE}}`$. The oracle $(w,\mu,j)\mapsto H'(\mathrm{rep}(w)+b',(\mu,j))$ is uniform, because rep is injective. Apply Lemma 5 with this oracle, and Lemma 6(d) gives a solution to SelfTargetMSIS. ∎

The proof allows any $\mathsf{rs}$, salt and $\mathrm{rnd}$, and any number of signatures under one $rk$. So this theorem, which protects the owner's funds, does not depend on the host's count. A host that searches for an unusual $r$ can make $\bot$ more likely, but the bound stays the same.

The solver of SelfTargetMSIS makes two quantum queries for each of the host's, and $N_L$ classical ones for each list of another key. At the measured rates that is [about](../../code/keys/list-rejection-signature/reach.py) $2^{14.5}$ per call in set 3, or $2^{78.5}$ at $q_t=2^{64}$, more than the quantum queries that guess a challenge. So $`\varepsilon_{\mathrm{ST}}`$ has to be read with the two counts apart, here and for the other actions in Theorem 4. In Theorem 2 the classical ones can be avoided by marking the other keys' trials in Lemma 3 as well, which $Q$ already allows. Barring collisions, another key signs the forged message only if it has the same $t$, and the term $2^{-800}$ covers that. Proposition 20(a) would then have $q_t$ in place of $q_s$.

Theorem 2 speaks of one spend at a time, and an owner cares about the whole transaction. Could a host show the same change output in two groups, and have it counted twice? The group's digest in each label prevents that, so the displays add up to what really leaves the account.

**Corollary 14 (displayed outflow).** Take an accepted transaction with sighash $\mathsf{m}$ and witnesses for all its actions, and suppose that there is no collision and no win for the host. Let $\mathcal{G}$ be the set of group digests in the labels of the spends that open to $ak_i$. Then:

- each of these groups was approved under key $i$ with this $\mathsf{m}$, and their lists are disjoint;
- the change in the lists opens to $(ak_i,nk_i)$, and every displayed payment is a distinct output of the transaction; and
- the value of these spends, minus that change, is the sum over $\mathcal{G}$ of the displayed payments and residuals.

Distinct outputs need not have distinct commitments, because the host chooses $\psi$. For the payee to be able to spend both of two equal payments, the ledger must refuse repeated commitments or give each output its own nullifier.

*Proof.* Each such spend is recorded with its label, and the device found it in the list of its $gd$. The sighash fixes every $\mathsf{tag}'$. For each index in an approved list, the device opened $\mathsf{tag}'$ to a label with that $gd$. The relation opens it to the same label, with the true kind and $cm$. So an index lies in only one approved list, and the listed spends are true spends under $ak_i$. Now sum the definition of the residual over the displays. ∎

For classical attackers, SelfTargetMSIS reduces to Module-SIS by forking: rewind the solver, and subtract its two solutions. The triangle inequality would double the norm. But two independent draws from one distribution in a ball do not point apart on average: their expected inner product is the squared length of the distribution's mean. By giving up a factor of 17 in probability, we can replace the 2 by 1.46.

**Proposition 15 (classical oracle).** For a solver with $Q$ distinct classical queries, including the point that it outputs,

```math
\varepsilon_{\mathrm{ST}}(\beta)\le 17Q/|\mathcal{C}|+\sqrt{17Q\,\varepsilon_{\mathrm{SIS}}(1.46\sqrt{\beta^2+k})},
```

by a reduction that runs the solver twice.

*Proof.* Run the solver. If it succeeds at query $i$, rerun it with the same randomness and earlier answers, and with fresh answers from $i$ on. Fix $i$ and everything before it, and let $\epsilon_i$ be the probability of success at $i$. Given two successes, the solutions $a=(x,c)$ and $a'$ are independent draws from one distribution in the ball of radius $b_0=\sqrt{\beta^2+k}$. So $\mathrm{E}\Vert a-a'\Vert^2\le 2b_0^2$, and by Markov's inequality $\Vert a-a'\Vert^2\le\frac{17}{8}b_0^2$ with probability at least $1/17$.

Two successes with $c=c'$ have probability at most $\epsilon_i/|\mathcal{C}|$, and otherwise a short $a-a'$ solves Module-SIS. Hence $`\varepsilon_{\mathrm{SIS}}\ge\sum_i\mathrm{E}(\epsilon_i^2/17-\epsilon_i/|\mathcal{C}|)\ge\varepsilon_{\mathrm{ST}}^2/(17Q)-\varepsilon_{\mathrm{ST}}/|\mathcal{C}|`$. ∎

The square root is costly. At the block size 581 of set 3, suppose that $`\varepsilon_{\mathrm{SIS}}`$ grows in proportion to the work, $2Q$ for the two runs, up to the classical cost $2^{170}$. Then the bound [reaches](../../code/keys/list-rejection-signature/reach.py) 1/2 at about $Q=2^{81}$, before the losses of Theorem 2, and far below the $2^{130}$ classical queries that guess a challenge.

Lean proves the forking bound of Proposition 15 with its constants, for a solver given as a function of its oracle's answers to distinct queries ([IidFork.lean](../../lean/keys/list-rejection-signature/IidFork.lean)).

## G. Unlinkability and third parties

### Why the key disappears

An observer of one action sees $rk$, and up to $\nu$ challenges $c$ with their responses $Z=z+cr$. Ideally, list rejection has made $z$ a Gaussian confined to the grid. The confinement can be stated without $t$, because $`f(z)-ct=f(Z)-c\,rk`$. So the key enters the observer's view in just one place, the equation $f(s+r)=rk$.

Think of all the randomizers that could explain the responses, each with its likelihood. The probability of the view is proportional to the total likelihood of those that also satisfy the equation. If there are many more than $q^n$ plausible randomizers, a random $f$ spreads them evenly over its $q^n$ values. Then about a fraction $q^{-n}$ of the likelihood satisfies the equation, whatever $s$ is. This is the leftover hash lemma. It needs $r$ to have well over $n\log_2q$ bits of entropy even after the responses are seen.

The usual lemma counts collision entropy, the Rényi entropy of order 2, which is dragged down by a small mass of unusually likely values. We can discard those, pay for their mass, and apply the lemma to the rest. That lets us use any order between 1 and 2. A lower order finds more entropy, but each spare bit buys less. In set 3, at order 1.5, the randomizer starts with 16,708 bits, of which $f(r)$ needs 14,949. That leaves 1,759 to spare, and our bound keeps 995 of them after one signature and 483 after two.

Lemma 16 counts this entropy, and Lemma 17 is the leftover hash lemma. As in section E, we [compute](../../code/keys/list-rejection-signature/side_conditions.py) that the numerical inequalities along the way hold in all six sets.

### Counting entropy

Fix an order $o=1+o'\in(1,2]$. A coordinate of the randomizer in block $e$ has Rényi entropy $H_o(p_e)=-\log_2(\sum p_e^o)/o'$. Let $v_e$ bound its spread, in the sense that $\mathrm{E}e^{x(r-\bar{r})}\le e^{v_ex^2/2}$ for all $x$, under the distribution proportional to $p_e^o$. The *spare entropy* after $`\nu'\in\{0,1,2\}`$ signatures is

```math
\mathcal{E}_{\nu'}(o)=\sum_{e=1,2}m_e\Big(H_o(p_e)-\frac{1}{2}\log_2(1+o\nu'kv_e/\sigma_e^2)\Big)-n\log_2q.
```

What the signatures take from each coordinate has the form of the capacity of a Gaussian channel, with $cr$ as the signal and $z$ as the noise.

Now fix challenges $`c_1,\ldots,c_{\nu'}`$, and let $C$ be the map $`r\mapsto(c_ar)_a`$. Before any grid or test, the randomizer and the responses have the joint distribution $\omega(r,Z)=p(r)\prod_aD(Z_a-c_ar)$. We compare it with a Gaussian in $Z$ alone, $`\mathsf{n}=D_{\mathcal{V}^{-1},C\bar{r}}`$, where $\mathcal{V}=\sigma_e^2I+ov_eCC^T$ on block $e$. For $\nu'=0$, put $\mathsf{n}=1$. The quotient $\omega/\mathsf{n}$ stands in for the probability of $r$ given $Z$, and the next lemma bounds its moment of order $o'$.

**Lemma 16 (moment).** We have

```math
\sum_{r,Z}\omega^o\mathsf{n}^{-o'}\le\Xi:=(1+\eta)^2q^{-no'}2^{-o'\mathcal{E}_{\nu'}(o)}.
```

One may take $v_2=(\Delta^2-1)/12$. For $v_1$ one may take any number with $\mathrm{E}r^{2j}\le v_1^j(2j-1)!!$ for all $j$, under the distribution proportional to $p_1^o$.

*Proof.* Work in one ring component, and put $\tilde{r}=r-\bar{r}$ and $x=Z-C\bar{r}$. We sum over $Z$ first. The exponent is $-\frac{o}{2\sigma^2}\Vert x-C\tilde{r}\Vert^2+\frac{o'}{2}x^T\mathcal{V}^{-1}x$, whose precision $`\Lambda^{*}=o\sigma^{-2}-o'\mathcal{V}^{-1}`$ lies between $\sigma^{-2}$ and $2\sigma^{-2}$. On an eigenvector of $CC^T$ with eigenvalue $`\kappa_{\zeta}=\sum_a|c_a(\zeta)|^2`$, put $a=\sigma^2$ and $`b=\sigma^2+ov\kappa_{\zeta}`$, so that $`\Lambda^{*}=(ob-o'a)/(ab)`$. By Lemma 7, the sum and the normalizing constants give $a^{-o/2}b^{o'/2}(ab/(ob-o'a))^{1/2}$ per eigenvector, up to a factor $(1+\eta)^2$ overall. On the kernel of $C^T$ this is 1.

Completing the square leaves $\exp(\tilde{r}^T\mathcal{Q}\tilde{r}/2)$, where $\mathcal{Q}$ has eigenvalues $`\kappa_{\zeta}oo'/(ob-o'a)`$, and $1-v\mathcal{Q}=b/(ob-o'a)>0$. For a standard normal vector $g$, this factor equals $\mathrm{E}e^{\langle\mathcal{Q}^{1/2}g,\tilde{r}\rangle}$. So its mean under the normalized $p^o$ is at most $\det(I-v\mathcal{Q})^{-1/2}$. The two contributions multiply to $(b/a)^{o'/2}$ per root. As $`\mathrm{avg}_{\zeta}\kappa_{\zeta}=\nu'k`$, the inequality of arithmetic and geometric means finishes the bound.

For $v_2$, the moment generating function is $\sinh(\Delta x/2)/(\Delta\sinh(x/2))$. The claim follows because $\ln(\sinh\sqrt{y}/\sqrt{y})-y/6$ decreases, its derivative being $`\sum_{j\ge 1}(j^2\pi^2+y)^{-1}-\frac{1}{6}`$. For $v_1$, compare the two power series, in which odd moments vanish. ∎

### The leftover hash lemma, with grids and retries

The real view has more in it than $\omega$. The randomizer has passed its test, and a response is released only if it passes too. The probability of that depends on $r$, so even a $\bot$ says something about the randomizer. We carry all of this as a weight on $r$.

**The ideal view.** Fix the parameters and a key $s$. An *ideal loop* outputs $(\mathbf{c},a,z)\gets\hat{\mathsf{G}}$. Draw $(r,\tau)\gets\alpha/|\alpha|$, with the $\alpha$ of Lemma 10. For each $a\le\nu$, let $\xi_a$ be the first passing (index, $c$, $Z$) among 8 ideal loops, or $\bot$. The other entries of a list are uniform given the index and $c$, so we omit them. Let $`\hat{\mathsf{P}}_s`$ be the distribution of the view $`(\tau,\xi_1,\ldots,\xi_{\nu})`$.

**Retries.** Let $\varpi(r)$ be the probability of pass, for uniform $(j,c,w)$ and $Z=z+cr$ with $z\gets D$. It involves neither the key nor the parameters. Put $`\varphi(x)=\sum_{0\le i<8}(1-x)^i\le 8`$, the mean number of loops when each passes with probability $x$. Its average over accepted randomizers is $`\bar{\varphi}=p(\mathrm{ok}\cdot\varphi(\varpi))/p_{\mathrm{ok}}`$. We assume throughout that $`p_{\mathrm{ok}}p_{\mathrm{wr}}\ge 0.0071`$, which we know by measurement rather than proof.

We sort views into *branches*, by the set $S$ of positions at which $\xi_a\ne\bot$, and write $\nu'=|S|$. In a branch, the tests and retries weight the randomizer by $8^{\nu'}\mathcal{W}(r)$, where

```math
\mathcal{W}(r)=8^{-\nu'}\mathrm{ok}(r)\,\varphi(\varpi(r))^{\nu'}(1-\varpi(r))^{8(\nu-\nu')}\in[0,1].
```

**Truncation.** In each branch, choose a level $\gamma\le q^{-n}$, and discard the pairs that are too likely: $\omega'=\omega\mathcal{W}[\omega\le\gamma\mathsf{n}]$. Write $`\mathsf{b}_r=[f(s+r)=rk]`$ for the key's equation. The two sums that should nearly agree are

```math
\mathcal{X}_s=q^n\sum_r\omega'\mathsf{b}_r\qquad\text{and}\qquad\mathcal{X}^{\circ}=\sum_r\omega'.
```

**Three weights on views.** Let $\bar{I}$ be the grid's factor from Lemma 9, or 1 if $\nu'=0$. Densities are taken with respect to uniform $\tau$, indices and challenges, and counting measure in $Z$.

- $`\Psi'_s`$ has density $`8^{\nu'}\mathcal{X}_s\bar{I}\prod\mathrm{pass}`$.
- $`\Psi_s\ge\Psi'_s`$ is the same without the truncation $[\omega\le\gamma\mathsf{n}]$.
- $\Psi^{\circ}$ has density $8^{\nu'}\mathcal{X}^{\circ}\bar{I}\prod\mathrm{pass}$, and does not involve the key.

We measure the gap between the two sums by $`\mathcal{Y}_s=\mathrm{avg}_{\tau,c}\sum_Z\bar{I}(\mathcal{X}_s-\mathcal{X}^{\circ})^2/\mathsf{n}`$. Means are over the parameters, under which $rk$ is uniform for each fixed $\tau$. Finally, a *small term* is a non-negative function of parameters and keys whose mean, summed over $N'\le 2^{64}$ keys, is below $2^{-800}$.

**Lemma 17 (masking).** (a) $`\Vert p_{\mathrm{ok}}\hat{\mathsf{P}}_s-\Psi_s\Vert_1`$ is a small term. The mean number of ideal loops per signature exceeds $\bar{\varphi}$ by at most a small term.

(b) $`|\Psi^{\circ}|\ge p_{\mathrm{ok}}-\sum_S8^{\nu'}\gamma^{-o'}\Xi`$, up to a small term.

(c) $`\mathrm{E}\mathcal{Y}_s\le(1+2^{-4000})q^n\gamma^{1-o'}\Xi+2^{-4600}`$.

(d) Let $\mathsf{N}$ have density $\mathsf{n}\bar{I}\prod\mathrm{pass}$. In each branch, $|\mathsf{N}|\le 1$ up to a small term, and every function $\mathsf{v}\in[0,1]$ of the view has $`|\Psi'_s-\Psi^{\circ}|(\mathsf{v})\le 8^{\nu'}(\mathcal{Y}_s\,\mathsf{N}(\mathsf{v}))^{1/2}`$.

(e) $`\mathrm{E}|\Psi_s-\Psi'_s|\le\sum_S8^{\nu'}\gamma^{-o'}\Xi+2^{-7000}`$.

The parts form a chain. By (a), the view is $\Psi_s$ up to scale. Parts (b) and (e) bound what truncation throws away. Parts (c) and (d) bound the distance from what remains to $\Psi^{\circ}$, which is the same for every key.

*Proof.* (a) Let $\hat{\varpi}(r)$ be the pass rate under $\hat{\mathsf{G}}$. Where $`\mathsf{b}_r=1`$, Lemma 6(c) gives $`T_c(Z-cr)=D(Z-cr)I(f(Z)-c\,rk)`$. So $`|\alpha|\hat{\mathsf{P}}_s`$ is $\Psi_s$ with $\hat{\varpi}$ in place of $\varpi$, and with a factor $|\mathsf{G}|^{-\nu'}$. Put $\mathrm{dev}(r)=|\mathsf{G}(\mathrm{pass})-\varpi(r)|$, which does not involve $b$ and has mean at most $\varepsilon_c$ by Lemma 9.

If $|\mathsf{G}|$ is within $\varepsilon$ of 1, then $|\hat{\varpi}-\varpi|\le\mathrm{dev}+2\varepsilon$. As functions of $\varpi$, the weights of the at most four branches have Lipschitz constants that sum to less than $2^{10}$, and values that sum to at most 81. So each $(r,\tau)$ contributes at most $\alpha(r,\tau)(2^{10}\mathrm{dev}(r)+2^{12}\varepsilon)$. Otherwise it contributes at most $\alpha(r,\tau)(1+81\bar{\nu}^2)$, with $`\bar{\nu}<4`$ from the proof of Lemma 13, on an event of probability at most $\varepsilon_c^2/\varepsilon^2$ that does not involve $b$. In both cases Lemma 10(a) bounds the mean.

Lemma 10(b) with $\psi=1$ replaces $|\alpha|$ by $`p_{\mathrm{ok}}>2^{-8}`$, and with $\psi=\varphi(\varpi)/8$ it gives the second claim.

(b) Apply Lemma 9(c) for each $(r,\tau,c)$, with $\mathsf{d}=\prod D(Z_a-c_ar)$. Without truncation, the values $\bar{y}$ sum over the branches to $`\sum_rp\,\mathrm{ok}\,(\varphi(\varpi)\varpi+(1-\varpi)^8)^{\nu}=p_{\mathrm{ok}}`$. In each branch, truncation removes at most $8^{\nu'}\sum\omega[\omega>\gamma\mathsf{n}]\le 8^{\nu'}\gamma^{-o'}\Xi$, by Lemma 16.

(c) Expand the square into terms

```math
\omega'(r,Z)\,\omega'(r',Z)\,\mathsf{n}^{-1}\,\mathrm{E}[\bar{I}(q^n\mathsf{b}_r-1)(q^n\mathsf{b}_{r'}-1)].
```

In the notation of the proof of Lemma 9, $\bar{I}$ is a condition on the $\hat{A}g_a$, and $`\mathsf{b}_r`$ is a condition on $\hat{A}v_r$, where $v_r=(s_1+r_1,-1,0)$. Call a term *good* if the $g_a$ are independent modulo $v_r$ and $`v_{r'}`$ in both fields. For $\nu'\le 1$, all terms are good.

In a good term the grid averages out, and Lemma 8(b) and (c) bound the mean by $\mathsf{k}(r-r')\ge 0$. The box $\mathcal{B}$ is narrower than $q$, and by Lemma 8(d) a coset of $`\pi_{\pm}R^{\ell}`$ has at most $`n_{\pi}<2^{-4700}q^{n/2}`$ points in it. Cauchy–Schwarz in each coset gives $`\sum_{r,r'}\omega'\omega'\mathsf{k}\le(q^n+2q^{n/2}n_{\pi})\sum_r\omega^{\prime 2}`$. Truncation gives $\omega^{\prime 2}\le\omega^o(\gamma\mathsf{n})^{1-o'}$, and Lemma 16 applies.

In a bad term, $g_2-g_1$ lies in the span of $v_r$ and $`v_{r'}`$, with a fixed sum of coefficients. So $`Z_{2,1}`$ lies in one of $q^{d/2}$ cosets per field. Use $`(q^n\mathsf{b}_r-1)(q^n\mathsf{b}_{r'}-1)\le q^{2n}\mathsf{b}_r\mathsf{b}_{r'}+1`$, whose mean is at most $\mathsf{k}+2$. With $\omega'(r',Z)\le q^{-n}\mathsf{n}$, $\omega'(r,Z)\le\omega$ and Lemma 9(a) and (b), the bad terms sum to at most $`(2|\mathcal{B}|q^{-n}+2)\,2^{2n+2}q^{(d-m_1)/2}<2^{-4600}`$.

(d) Use Cauchy–Schwarz and $\mathsf{v}^2\le\mathsf{v}$. For the mass, use Lemma 9(c) with $\mathsf{d}=\mathsf{n}$.

(e) Argue as in (c), with the single vector $v_r$. Good terms have $`\mathrm{E}[q^n\mathsf{b}_r\bar{I}]=1`$, and bad terms sum to at most $64\cdot 2^{2n+2}q^{-m_1/2}$. ∎

### Tags and seeded randomness

Two more things could give the owner away. The tag is a hash of the note's commitment, and the randomizer and nonces are expanded from short strings. The long random string $\theta$ takes care of the first.

**Lemma 18 (tag).** Put $`\varepsilon_{\mathrm{tag}}=\max_{\mathsf{x}}\mathrm{TV}(H_g(\mathsf{x},\theta),U)`$. If $H_g$ is a random function and there are at most $2^{2\lambda+18}$ labels, then $`\mathrm{E}\varepsilon_{\mathrm{tag}}\le 2^{-137}+2^{-260}`$.

*Proof.* There are $\Theta=2^{\lambda+272}$ values of $\theta$. For one label, the frequency of each output has variance below $2^{-\lambda}/\Theta$, so the mean distance is at most $\frac{1}{2}2^{\lambda}(2^{-\lambda}/\Theta)^{1/2}=2^{-137}$. One value of $H_g$ moves the distance by at most $1/\Theta$. By bounded differences, its deviation from the mean is sub-Gaussian with variance proxy $1/(4\Theta)$. So the expected maximum of the deviations is at most $((2\lambda+18)\ln 2/(2\Theta))^{1/2}$. ∎

With an iterated hash, $\theta$ must fill the last block. That this is enough for a given hash is an assumption.

**Lemma 19 (true randomness).** In the two games where $F$ is a random oracle, replace the streams of Rand and the loops, and the pads, by true randomness. Every probability changes by at most $\varepsilon_F/2$, where

```math
\varepsilon_F=13q_F\sqrt{q_c}\,2^{-256}+13q_c^22^{-512}.
```

*Proof.* We use one-way to hiding twice. First draw all the strings $\mathsf{rs}$ and salts. There are at most $3q_c$ of them, and they collide with probability at most $\frac{9}{2}q_c^22^{-512}$. Take independent random functions $F_0$ and $F_a$, one $F_a$ for each string. Let $S$ hold the inputs of Rand that carry a drawn $\mathsf{rs}$, and the inputs for $ck$ and the pads that carry a drawn salt. On $S$, let $\Phi$ answer from $F_a$ with the string removed; in a pad's input, the field $\mathsf{rs}$ is first xored with that of the action. Elsewhere $\Phi$ agrees with $\Phi'=F_0$.

The challenger needs only $\mathsf{z}=(F_0,(F_a))$, which is independent of the strings. With $\Phi$ this is the real game. With $\Phi'$, the values $r_1$ and $ck$ and the pads are truly random, and $p_g\le 3q_c2^{-512}$. Repeat the argument for the at most $2q_c$ keys $ck$. The total cost is $2q_F(\sqrt{3q_c}+\sqrt{2q_c})2^{-256}+\frac{13}{2}q_c^22^{-512}$. ∎

Encrypted replies are then uniform strings. So a further request, whose result is never made public, adds one salt and one $ck$ to these counts and costs nothing else.

### Unlinkability

**Theorem 3 (unlinkability).** Let $N'\le 2^{64}$, $\nu\le 2$, $`p_{\mathrm{ok}}p_{\mathrm{wr}}\ge 0.0071`$, $Q=q_H+2^{15}q_c\le 2^{256}$ and $\phi\in[2^{-64},1]$. For each $\nu'\le\nu$, fix any order $o$ with $`\mathcal{E}_{\nu'}(o)\ge 0`$, and put

```math
\mathsf{h}_{\nu'}=\frac{o'}{o}\big(\mathcal{E}_{\nu'}(o)-\log_2(2N'/\phi)\big),\qquad\varepsilon_U=\frac{2}{p_{\mathrm{ok}}}\sum_{\nu'\le\nu}\binom{\nu}{\nu'}8^{\nu'}2^{-\mathsf{h}_{\nu'}}.
```

For all but a fraction $2\phi+2^{-99}$ of the parameters $(A,b,b')$, the advantage in the unlinkability game is at most

```math
2q_c\big(\nu\bar{\varphi}\bar{\delta}+\varepsilon_U+\varepsilon_{\mathrm{tag}}+2^{-179}\big)+\varepsilon_F,\qquad\text{where }\bar{\varphi}\le 8.
```

The first term is the missing mass, paid once for each loop. Here it is a summand, so privacy asks far more of $\bar{\delta}$ than unforgeability did. The second, $\varepsilon_U$, is the error of the leftover hash lemma. The parameters are drawn once and used by everyone, so we spend $\log_2(2N'/\phi)$ bits of entropy to cover all the keys at once, for almost every draw.

*Proof.* *Fixing the parameters.* By Markov's inequality, three things hold outside the stated fraction. The small terms, averaged over keys, and the probability that Condition C fails for some key, sum to less than $2^{-690}$. Every build has $\chi\le 2^{133}\bar{\chi}$. And in each of the at most four branches, $`\sum_i\mathrm{E}_{\mathrm{keys}}\mathcal{Y}_{s_i}`$ is at most $N''=2N'/\phi$ times the bound of Lemma 17(c). Fix such parameters, drop step 7 of Sign (Lemma 6(c)), and apply Lemma 19 under both bits.

*Fresh lists.* For every action, draw at the start an output of Rand for every key, and $8\nu n_T$ trials for every key and build. Under both bits, apply Lemma 3 to the trials of all actions, showing those that are accepted and pass. A trial's type does not depend on the message, by Lemma 6(c), and the bound on $\chi$ gives $`\varepsilon_{\mathrm{prog}}<2^{-770}`$.

*One action at a time.* Switch the actions from bit 0 to bit 1 in turn. In one switch, replace $\mathsf{tag}$ by a uniform digest on both sides, since $\theta$ is used nowhere else. Of this action, the game now uses only the view and the lists of the chosen key, which determine $\mathsf{tag}'$, $\Sigma$ and the programmed point.

*From real loops to ideal ones.* Removing the limit on Rand's tries costs $`e^{-2^{16}\cdot 0.007}<2^{-660}`$ and a small term. By Lemmas 1(a) and 13, a real loop is within TV $\bar{\delta}+2^{-184}$ of an ideal one. Replace the loops in the order of execution, so that a loop matters only if the earlier, ideal loops reach it. By Lemma 17(a), this costs $\nu\bar{\varphi}\bar{\delta}+2^{-180}$ and a small term on each side.

*Comparing two keys.* Two distributions are close if both nearly dominate one weight of mass nearly 1. Indeed, for distributions $\mathsf{P},\mathsf{P}'$ and any weight $\mathsf{Q}$, we have $`\min(\mathsf{P},\mathsf{P}')\ge\mathsf{Q}-(\mathsf{Q}-\mathsf{P})_{+}-(\mathsf{Q}-\mathsf{P}')_{+}`$, and so

```math
\mathrm{TV}(\mathsf{P},\mathsf{P}')\le 1-|\mathsf{Q}|+|(\mathsf{Q}-\mathsf{P})_{+}|+|(\mathsf{Q}-\mathsf{P}')_{+}|.
```

Take $`\mathsf{Q}=\Psi^{\circ}/p_{\mathrm{ok}}`$. As $`\Psi_s\ge\Psi'_s`$, we have $`p_{\mathrm{ok}}|(\mathsf{Q}-\hat{\mathsf{P}}_s)_{+}|\le|(\Psi^{\circ}-\Psi'_s)_{+}|+\Vert\Psi_s-p_{\mathrm{ok}}\hat{\mathsf{P}}_s\Vert_1`$, and Lemma 17(d), with $\mathsf{v}$ the indicator of $`\Psi^{\circ}>\Psi'_s`$, bounds the first term. The adversary chooses its two signers adaptively, so we take the worst key, using $`\mathrm{E}\max_i\sqrt{\mathcal{Y}_{s_i}}\le(\sum_i\mathrm{E}\mathcal{Y}_{s_i})^{1/2}`$.

Now balance the truncated mass against the gap by choosing $\gamma^o=\Xi/(N''q^n)$. Then $\gamma\le q^{-n}$, and both $\gamma^{-o'}\Xi$ and $(N''q^n\gamma^{1-o'}\Xi)^{1/2}$ are at most $`(1+\eta)^22^{-\mathsf{h}_{\nu'}}`$. By parts (b) to (d) of Lemma 17, the distance is at most $`3.01\sum_S8^{\nu'}2^{-\mathsf{h}_{\nu'}}/p_{\mathrm{ok}}\le 2\varepsilon_U`$, plus terms below $2^{-600}$. ∎

The theorem is argued on paper. Lean proves the truncated leftover hash lemma at the core of Lemma 17, for a product of two fields and without the grid for commitments. It also proves an [analogue of the theorem](../../lean/keys/list-rejection-signature/OneActionUnlinkability.lean) in a finite model, on average over the parameters. That model has one action, one signature, true randomness, no separate weight test and unlimited retries, with a floor on every randomizer's pass rate. Its observer sees the whole table of $H$, but chooses the two signers before $b'$. The missing mass stays a term of the bound, and the moment bound of Lemma 16 is a hypothesis.

This argument is statistical, and it says nothing beyond $\nu$ published signatures under one $rk$. Each further response is one more noisy hint about $r$, much like those in the Hint-MLWE problem of [Kim, Lee, Seo and Song](https://eprint.iacr.org/2023/623). We leave open whether a computational argument can go past the cap.

### Third parties

Theorem 2 protects a spend from someone who lacks the seed. But an output has $s=0$, and seeds can leak. What then stops a relay from signing a different sighash under a published $rk$ is that it does not know $r$. By Lemma 17, the key might as well be uniform on its grid, with simulated signatures, so a reduction can plant its own instance there.

A forgery is a rare event, and we can afford to multiply its probability by a constant $\mathcal{L}$. In return, the additive error has a larger exponent than in Theorem 3.

**Theorem 4 (third parties).** Let $`N',\nu,p_{\mathrm{ok}}`$ and $Q$ be as in Theorem 3. For each $\nu'\le\nu$, fix any order $o\in[1.1,2]$ and put $`\mathsf{h}'_{\nu'}=o'\mathcal{E}_{\nu'}(o)`$. Put

```math
\varepsilon_3=\frac{2N'}{p_{\mathrm{ok}}}\sum_{\nu'\le\nu}\binom{\nu}{\nu'}64^{\nu'}2^{-\mathsf{h}'_{\nu'}},\qquad\mathcal{L}=\frac{2(9^{\nu}+2^{\nu})}{p_{\mathrm{ok}}}.
```

A third party who holds all seeds wins with probability at most

```math
\varepsilon_F/2+\varepsilon_{\mathrm{cr}}+q_c\Big(2^{-179}+\varepsilon_3+2\nu L/|\mathcal{C}|+\mathcal{L}\,\big(4\varepsilon_{\mathrm{ST}}(B)+\varepsilon_{\mathrm{SIS}}(2\sqrt{B^2+k})\big)\Big).
```

The terms $2\nu L/|\mathcal{C}|$ and $`\varepsilon_{\mathrm{SIS}}`$ are needed only to exclude a new signature on a pair $(\mathsf{tag},\mathsf{m})$ that was already signed.

*Proof.* All means include the parameters. In the real game, set aside the wins that show a collision of $H_t$. Apply Lemma 19 and a union bound over the attacked action. Then apply Lemma 3 as in Theorem 3, but to the trials of that action only, so that no other point is programmed. Apart from the limits on tries and trials, Lemma 1(a) bounds the real view pointwise by $`(1-\bar{\delta})^{-8\nu}\hat{\mathsf{P}}_{s_i}`$, where $\bar{\delta}\le 2^{-10}$ in every build. Under $\hat{\mathsf{P}}$, a released $c$ lies in the orbit of another query of its list with probability at most $\nu L/|\mathcal{C}|$. Call that a *repeat*.

*Removing the key.* Fix the history. Let $\mathsf{v}\in[0,1]$ be the probability, given the view, of a win with no repeat and no collision. Take $\gamma=q^{-n}$, so that $`\gamma^{-o'}\Xi=q^n\gamma^{1-o'}\Xi=(1+\eta)^22^{-\mathsf{h}'_{\nu'}}`$. Let $\mathsf{M}$ have density $`\sum_r\omega\,\bar{I}\prod\mathrm{pass}`$, so that $\Psi^{\circ}\le 8^{\nu'}\mathsf{M}$. By Lemma 17(a) and (d), and $8^{\nu'}\sqrt{ab}\le b+64^{\nu'}a/4$,

```math
p_{\mathrm{ok}}\hat{\mathsf{P}}_{s_i}(\mathsf{v})\le\sum_S\big(8^{\nu'}\mathsf{M}(\mathsf{v})+\mathsf{N}(\mathsf{v})\big)+\sum_{i'}\Big(|\Psi_{s_{i'}}-\Psi'_{s_{i'}}|+\sum_S64^{\nu'}\mathcal{Y}_{s_{i'}}/4\Big),
```

up to a small term. By Lemma 17(c) and (e), the second sum gives $\varepsilon_3$. The first does not involve the key, and its coefficients sum to $9^{\nu}+2^{\nu}$.

*Sampling without the key.* Let $\tilde{p}$ be the discrete Gaussian with center $\bar{r}$ and precision $(ov_e)^{-1}$. Complete the square in $r$, where the precision is at most $(ov_e)^{-1}+2k^2\sigma_e^{-2}\le 1/40$. Lemma 7 gives $\mathsf{n}\le(\frac{1+\eta}{1-\eta})^2\sum_r\tilde{p}(r)\prod D(Z_a-c_ar)$. So both $\mathsf{M}$ and $\mathsf{N}$ are bounded by mixtures, over $r$, of products of weights $`D(Z-cr)I(f(Z)-c\,rk)`$. Each such weight has mass at most $\bar{\nu}$. Except with probability $2^{20}\varepsilon_c^2$, its mass is within $2^{-10}$ of 1, and it is then at most $1+2^{-9}$ times the distribution of the sampler of Lemma 13. The factor 2 in $\mathcal{L}$ absorbs these constants.

*The reduction.* Under $\mathsf{M}$ and $\mathsf{N}$, the string $\tau$ is uniform and independent of the history. So the reduction draws $\tau$ first and sets $b=t^{\circ}-\Delta\tau$, which makes $rk=t^{\circ}$. It runs everything else honestly, samples the signatures of branch $S$, and stops if one of them fails pass. A forgery at an unprogrammed point $`(w^{*},\mu^{*})`$ solves SelfTargetMSIS with norm $B$, by Lemma 5 and by Lemma 6(d) with $r=0$.

At a programmed point, $`(\mathsf{tag}^{*},\mathsf{m}^{*})`$ is a signed pair, since $H_t$ does not collide. Let $\Sigma=(j,c,Z_1,h)$ be the last signature programmed there. If $`(c^{*},Z_1^{*})=(c,Z_1)`$, then $`h^{*}=h`$, and $`j^{*}=j`$ because there is no repeat. So $`\Sigma^{*}=\Sigma`$ byte for byte, which is not a win. Otherwise $`(Z_1-Z_1^{*},V-V^{*},c-c^{*})`$ solves Module-SIS. ∎

The theorem is argued on paper.

### A hash with a finite state

The theorems treat $H$ as one oracle on the whole of $w$, which has thousands of bits of entropy. A device cannot hash $w$ again for each of thousands of queries. It compresses $(w,\mu)$ once, and hashes the digest with each counter:

```math
H(w,\mu,j)=H_2(G(w,\mu),j),\qquad G(w,\mu)\in\{0,1\}^{512}.
```

An attacker then needs to guess only a digest in order to query a hidden list. The 512 bits match the capacity of SHAKE256. We model $G$ and $H_2$ as independent random oracles, and state SelfTargetMSIS for a hash of the same form: $H'(u,(\mu',j))=H'_2(G'(u,\mu'),j)$. Write $`\varepsilon_{\mathrm{ST}}^{\circ}`$ for its success probability, and let $`\varepsilon_{\mathrm{cr}}`$ also count collisions in $G$.

**Proposition 20 (finite state).** Let $H$ have this form. Let $q_H$ bound the quantum queries to $H_2$, and take $Q$ from the theorem in question. Put

```math
\varepsilon_G(n,\bar{n})=\tfrac{3}{2}n\sqrt{Q}\,2^{-255}+4Q\sqrt{6\bar{n}}\,2^{-256}.
```

(a) Theorem 2 holds with $`\varepsilon_{\mathrm{ST}}^{\circ}`$ for $`\varepsilon_{\mathrm{ST}}`$, and with $`N\varepsilon_G(2^{13}q_s,65q_s)`$ added.

(b) Theorem 3 holds with $`2\varepsilon_G(2^{14}q_c,129q_c)`$ added, for any number of queries to $G$.

(c) Theorem 4 holds with $`\varepsilon_{\mathrm{ST}}^{\circ}`$ for $`\varepsilon_{\mathrm{ST}}`$, and with $`q_c\,\varepsilon_G(2^{14},129)`$ added.

(d) Proposition 15 holds for $`\varepsilon_{\mathrm{ST}}^{\circ}`$, with $`\varepsilon_{\mathrm{SIS}}+2Q^22^{-512}`$ for $`\varepsilon_{\mathrm{SIS}}`$, where $Q$ bounds the queries to each oracle.

*Proof.* *No digest is likely.* Every build has $\chi\le 2^{-3000}$: in Theorem 3 by the choice of parameters, and otherwise by Markov's inequality and Lemma 10(c), except with probability $2^{-1768}$. The proposal does not involve the key. Fix a build, $\mu$ and a digest $\sigma$. The probability over $y$ that $G(\mathrm{com}(y),\mu)=\sigma$ is a sum, over $w$, of independent terms in $[0,2^{-1500}]$, and its mean over $G$ is $2^{-512}$. By the Chernoff bound it exceeds $\hat{p}=2^{-511}$ with probability at most $\exp(-2^{988}/3)$. So no digest has mass above $\hat{p}$, for any build and $\mu$, except with probability far below $2^{-1000}$ over $G$. The constant terms of the theorems have room for these two exceptions.

*Programming.* Add the table of $G$ to the starting data, and program $\hat{H}_2(\sigma)=(H_2(\sigma,j))_j$ at $\sigma=G(\mathrm{com}(y),\mu)$. The proof of Lemma 3(b) goes through with digests for commitments, where $E$ lists each executed trial with its message. The bound is $`\varepsilon_G(n,\bar{n})`$. A request executes at most $2^{13}$ trials. Under Condition C, a trial with a fresh list accepts with probability at least $(1-\bar{\delta})/(M_0M)\ge(1-2^{-10})/8$, so the at most 8 loops of a request execute fewer than 64.1 trials on average. Theorem 2 marks the trials of $q_s$ requests for each key, Theorem 3 those of $2q_c$ requests under each bit, and Theorem 4 those of two requests for each action. In Theorem 3 the programmed digest is a function of the view and $G$, and nothing else changes.

*The last step.* A forgery at $(w^{*},\mu^{*})$ whose digest was programmed for another pair $(w,\mu)$ shows a collision in $G$, and we set it aside with the other collisions. So a digest is programmed only if the pair $(w^{*},\mu^{*})$ is, and the cases of Theorems 2 and 4 are as before. At an unprogrammed digest, put $G(w,\mu)=G'(\mathrm{rep}(w)+b',\mu)$, and apply Lemma 5 to $H_2$.

(d) Count the table of $G'$ among the solver's randomness, and fork on the answers of $H'_2$. Two successes at the same query share a digest. Either they show a collision among the at most $2Q$ queries to $G'$, or they share $f(x)-ct^{\circ}$ as before. ∎

Both $\varepsilon_G$ and the $\varepsilon_F$ of Lemma 19 measure the guessing of a 512-bit string, and they are of similar size. Section H evaluates them. A generic search finds a collision in $G$ with probability of order $q^3/2^{512}$ for $q$ quantum queries, far less than in the hashes of $\lambda$ bits. We price $`\varepsilon_{\mathrm{ST}}^{\circ}`$ as we do $`\varepsilon_{\mathrm{ST}}`$, since the standard assumption is also used with a sponge of this capacity. It is an assumption of its own, however. The bound of [Zhandry](https://eprint.iacr.org/2018/276) for domain extension relates the two forms, but at this digest length it is vacuous by $Q=2^{128}$.

## H. Parameters, costs and limits

The measurements in this section come from [our signer](../../code/keys/list-rejection-signature/signer/README.md), which runs all six sets. It consists of a reference in exact arithmetic, and device code for an emulated Cortex-M4 that gives the same bytes. The end of the section describes it.

### The six sets

We chose each set for few bytes, subject to $\beta\le q/2$, a target for the lattice block size, and targets for the rates and bounds below. Set 1 is the smallest, and settles for a linking bound of $2^{-67}$. Set 2 reaches $2^{-133}$, and set 3 also allows a second signature under each $rk$. Set 4 spends about 100 bytes more than set 2 on wider Gaussians, which need only short lists. Sets 5 and 6 have longer challenges and digests, with a cap of one signature and of two.

| Set | 1 | 2 | 3 | 4 | 5 | 6 |
| --- | --- | --- | --- | --- | --- | --- |
| Cap $\nu$ | 1 | 1 | 2 | 1 | 1 | 2 |
| Degree $d$, challenge weight $k$ | 128, 32 | 128, 32 | 128, 32 | 128, 32 | 256, 61 | 256, 61 |
| Digest bits $\lambda$ | 256 | 256 | 256 | 256 | 384 | 384 |
| Ranks $\ell_1,\ell_k,\ell_2$ | 9, 9, 7 | 9, 9, 7 | 10, 9, 7 | 9, 9, 7 | 5, 5, 4 | 5, 5, 4 |
| Modulus $q$ | 106277 | 105269 | 105269 | 154501 | 459373 | 455053 |
| Widths $\sigma_1,\sigma_2$ | 308, 677 | 384, 623 | 298, 782 | 550, 994 | 700, 2967 | 1080, 3037 |
| Their integers $`\mathsf{w}_1,\mathsf{w}_2`$ | 2041, 422 | 1313, 499 | 2180, 317 | 640, 196 | 395, 22 | 166, 21 |
| Randomizer and grids $a_0,\Delta,J$ | 99, 328, 98 | 113, 306, 105 | 81, 306, 85 | 119, 300, 97 | 165, 963, 96 | 207, 887, 93 |
| Norms $B,B_s$ | 30190, 4022 | 30352, 3939 | 31754, 3691 | 40662, 3954 | 125308, 13274 | 130265, 12453 |
| Queries per list $N_L$ | 512 | 1024 | 4096 | 128 | 256 | 128 |
| Rejection constants $M,256M_0$ | 2.8, 314 | 3.6, 344 | 5.2, 332 | 2.4, 337 | 2.0, 350 | 1.5, 349 |
| Bytes of $\tau+\Sigma+\mathsf{tag}$ | 935 + 1766 + 32 | 944 + 1804 + 32 | 944 + 1905 + 32 | 1009 + 1836 + 32 | 1139 + 2169 + 48 | 1153 + 2240 + 48 |
| **Bytes per action** | **2,733** | **2,780** | **2,881** | **2,877** | **3,356** | **3,441** |

The lengths are fixed, and a [script](../../code/keys/list-rejection-signature/bytes.py) adds them up. The string $\tau$ is packed as one number in base $J_r$. The signature goes through a streaming entropy coder with Gaussian tables, which codes the hint given the residue that the verifier already knows. The coder's output is [8 to 12 bytes shorter](../../code/keys/list-rejection-signature/signer/rates.out) than the fixed length on average, with a standard deviation of 5 to 6.

The key filters' constants are in [filters.txt](../../code/keys/list-rejection-signature/filters.txt). Any constants give a valid filter, and they set only its pass rate and the overflow bound. Those of set 3 are a parameter choice, and the others are [quantiles of sampled keys](../../code/keys/list-rejection-signature/filters.py), at levels fitted to set 3.

We [estimate](../../code/keys/list-rejection-signature/sizes.py) each lattice problem by its BKZ block size, using the [primal and short-vector formulas](../../conventions.md#lattices) of the core-SVP method. SelfTargetMSIS is priced as the search for a vector of its norm. [Kiltz, Lyubashevsky and Schaffner](https://eprint.iacr.org/2017/916) relate the problem to Module-SIS at twice the norm, and leave open whether the doubling is an artifact of the reduction. For classical attackers, Proposition 15 replaces the 2 by 1.46. For comparison, ML-DSA-65 has 624 for LWE and 638 for SIS. Its figure for SIS is for the maximum norm and comes from another formula, whereas our norm is Euclidean. [With the dual and hybrid attacks](../../code/shared/lattice_prices.out) counted, Module-LWE costs 12 bits more than ML-DSA-65's in set 3, and 5 more in set 4.

| Block size in set | 1 | 2 | 3 | 4 | 5 | 6 |
| --- | --- | --- | --- | --- | --- | --- |
| Module-LWE (Theorem 2) | 693 | 693 | 693 | 668 | 687 | 687 |
| SelfTargetMSIS at $\beta$ (Theorem 2) | 638 | 638 | 638 | 638 | 638 | 638 |
| SelfTargetMSIS at $B$ (Theorem 4) | 737 | 735 | 726 | 712 | 731 | 724 |
| Module-SIS at about $2B$ (Theorem 4) | 617 | 616 | 609 | 599 | 625 | 619 |
| Module-SIS at about $1.46\beta$ (Proposition 15) | 580 | 581 | 581 | 581 | 587 | 587 |

The second row is the one that we sized for. We added nothing for the two Module-SIS instances, or for the reductions' factors $N$ and $q_c$.

A challenge [has](../../code/keys/list-rejection-signature/bytes.py) 132.2 bits in sets 1 to 4, and 259.7 in sets 5 and 6. The orbit takes two of them, so in the first four sets a challenge can be guessed in about $2^{65}$ quantum queries.

The factors $N$ and $q_c$ matter most against such short challenges. Guessing alone makes $`\varepsilon_{\mathrm{ST}}`$ about $(2q_H)^2/|\mathcal{C}|$ for the solver of Lemma 5, or $q_H/|\mathcal{C}|$ if the queries are classical. So with $2^{30}$ keys the bound of Theorem 2 [reaches](../../code/keys/list-rejection-signature/reach.py) 1 by about $2^{48}$ quantum or $2^{98}$ classical queries in sets 1 to 4, and by $2^{112}$ quantum queries in sets 5 and 6. Over a year's $2^{42.5}$ actions, as counted below, that of Theorem 4 does so by about $2^{36}$ quantum queries in set 3 and $2^{99}$ in set 6, and in set 3 its term for a repeated challenge is $2^{-73}$. The solver of Theorem 4 also hashes the lists of the other actions (section F). If all are spends signed once, that is about $2^{57}$ classical queries in set 3, and however few queries the attacker makes, the year's bound stays above $2^{-17}$ in set 3 and $2^{-151}$ in set 6. A guess itself gains nothing from many keys, since $\mu$ fixes $rk$, but our proofs do not use this.

The term $`\varepsilon_{\mathrm{prf}}`$ also grows with $N$, since guessing any one seed is enough. Our signer's seeds have 256 bits in every set, so the term is of order $Nq^2/2^{256}$ for $q$ quantum evaluations of $F$. With $2^{30}$ seeds it reaches 1 at $q=2^{113}$, short of the $2^{128}$ queries that guess a challenge in sets 5 and 6. Each further bit of seed adds half a bit.

### What the theorems give

The bounds depend on the missing mass, and on three rates: how often a key passes its filter, a randomizer its test, and a response its check of length and norm. In the next two tables, "bits" of a probability means $-\log_2$ of it.

| Set | 1 | 2 | 3 | 4 | 5 | 6 |
| --- | --- | --- | --- | --- | --- | --- |
| Bits of Lemma 11's first term, for exact tables | 88.0 | 149.4 | 188.1 | 150.8 | 147.3 | 149.2 |
| Bits of its whole bound, for our signer's tables | 87.0 | 148.0 | 156.2 | 148.7 | 144.8 | 145.4 |
| Bits of Lemma 12's bound | 72.5 | 137.0 | 135.7 | 141.9 | 142.8 | 185.0 |
| Bits of $`\bar{\delta}_0`$ and $\bar{\delta}$ | 87.0, 72.5 | 147.9, 137.0 | 155.0, 135.7 | 148.6, 141.9 | 144.7, 142.5 | 145.3, 145.3 |
| Value that we use for $`p_{\mathrm{ok}}`$ | 0.0099 | 0.0102 | 0.0087 | 0.0127 | 0.0109 | 0.0086 |
| Measured loops per signature $\bar{\varphi}$ | 1.12 | 1.08 | 1.11 | 1.10 | 1.13 | 1.11 |

We [evaluate](../../code/keys/list-rejection-signature/signer/tables.out) Lemma 11 on the signer's tables in double precision, and [Lemma 12](../../code/keys/list-rejection-signature/overflow.py) in interval arithmetic, with $\kappa=1.07$ and $\varphi_0=2^{-14}$. These constants cover the signer's pick. At small $M$, overflow is common enough to observe. For one key of set 3, with a continuous Gaussian nonce and $M$ from 1.25 to 1.40, a [simulation](../../code/keys/list-rejection-signature/overflow_sample.py) finds an overflow term 3 to 8 bits smaller than the bound, and the gap grows with $M$.

The three rates are [measured](../../code/keys/list-rejection-signature/signer/rates.out), and we leave room in each. The key filter [passes](../../code/keys/list-rejection-signature/filters.py) 0.33 to 0.34 of keys, and we use $p_K=0.31$. Rand takes 75 to 110 tries on average, according to the set. For $`p_{\mathrm{ok}}`$ we use its stopping rate $`p_{\mathrm{ok}}p_{\mathrm{wr}}`$ over more than 700,000 tries, less five standard errors. The number of loops was measured on 5,000 signatures of the output signer, to a standard error of 0.005, and we use $\bar{\varphi}=1.25$. From the pass rates of 1,000 randomizers, we estimate that a request ends in $\bot$ with probability $2^{-19}$ to $2^{-25}$.

From these inputs we [compute](../../code/keys/list-rejection-signature/rows.py) the bounds, in double precision. They hold if every build that $ver$ can name certifies the values of $`\bar{\delta}_0`$ and $\bar{\delta}$ above, from its own filter, tables and pick, and has the precision $\eta_s$ of section C.

| Set | 1 | 2 | 3 | 4 | 5 | 6 |
| --- | --- | --- | --- | --- | --- | --- |
| Theorem 2: loss $\log_2(4\Upsilon^{8q_s}/p_K)$ at $q_s=2^{64}$ | 3.8 | 3.7 | 3.7 | 3.7 | 3.7 | 3.7 |
| Theorem 3: exponents $`\mathsf{h}_0,\ldots,\mathsf{h}_{\nu}`$ | 553, 78.9 | 624, 145.3 | 808, 381.8, 144.4 | 406, 143.9 | 685, 142.6 | 840, 385.8, 141.5 |
| Bits of the linking bound per action, after one signature; after two | 67.1 | 133.1 | 134.0; 129.4 | 132.5 | 131.1 | 135.9; 126.6 |
| The same with $\bar{\varphi}=8$ in place of 1.25 | 66.7 | 132.2 | 131.6; 129.0 | 132.5 | 131.1 | 135.9; 126.6 |
| Theorem 4: loss $\log_2(4\mathcal{L})$ | 13.2 | 13.1 | 16.3 | 12.8 | 13.0 | 16.3 |
| Bits of $\varepsilon_3/N'$ | 129 | 278 | 256 | 305 | 263 | 242 |
| Bits of $2\nu L/\vert\mathcal{C}\vert$ | 120 | 119 | 116 | 122 | 248 | 248 |

Bits are rounded down and losses up. The rows for Theorem 3 take $N'=2^{30}$, $\phi=2^{-20}$ and $`\varepsilon_{\mathrm{tag}}`$ from Lemma 18, so they hold for all but $2^{-19}+2^{-99}$ of the parameters. We have no way to certify that a given choice lies outside that fraction.

The linking rows leave out $\varepsilon_F$ and the term $2\varepsilon_G$ of Proposition 20, which grow with the number of quantum queries. For one action, the two together are below every linking bound in the table up to $2^{112}$ queries to each hash. The next table gives them at larger counts, with the terms that Proposition 20 adds to the other theorems. They are the same in all sets. For $\varepsilon_G$ the count is the $Q$ of the theorem, which includes the signers' own queries.

| Quantum queries to each hash | $2^{80}$ | $2^{112}$ | $2^{128}$ |
| --- | --- | --- | --- |
| Theorem 3, one action: bits of $\varepsilon_F$; of $2\varepsilon_G$ | 172.2; 168.2 | 140.2; 136.2 | 124.2; 120.2 |
| The same for $2^{42.5}$ actions | 151.0; 146.9 | 119.0; 114.9 | 103.0; 98.9 |
| Theorem 2: bits of $\varepsilon_G$ per key, at $q_s=2^{64}$ | 136.5 | 105.6 | 89.6 |
| Theorem 4: bits of $\varepsilon_G$ per action | 169.2 | 137.2 | 121.2 |

So at $2^{128}$ queries the whole linking bound for one action is $2^{-120.1}$ in sets 2 to 6. A bound per action also has to last for a chain's life. A year of 50,000 four-action transactions per second has $2^{42.5}$ actions. Over all of them, the linking bound is $2^{-86}$ in set 3, but only $2^{-24}$ in set 1. The two further terms grow only as the square root of the number of actions, and up to $2^{128}$ queries they do not change these figures.

### The device, the verifier and the circuit

We [ran](../../code/keys/list-rejection-signature/signer/costs.out) 5,000 whole signatures of each build in the emulator, and counted instructions, cycles and memory.

| Set | 1 | 2 | 3 | 4 | 5 | 6 |
| --- | --- | --- | --- | --- | --- | --- |
| Trials per loop $M_0M$ | 3.4 | 4.8 | 6.7 | 3.2 | 2.7 | 2.0 |
| Estimated trials with one challenge | $2^{9.5}$ | $2^{11.1}$ | $2^{13.3}$ | $2^{7.7}$ | $2^{8.1}$ | $2^{5.4}$ |
| Million instructions to sign with SHAKE256: mean; 99th percentile | 17; 48 | 29; 95 | 112; 424 | 11; 28 | 17; 40 | 12; 24 |
| The same with BLAKE3 | 7.6; 20 | 10.7; 32 | 28.7; 106 | 6.3; 14 | 8.2; 18 | 7.0; 13 |

The estimate for one challenge is the $M$ that gives the same $\bar{\delta}$, for a continuous Gaussian with $V_c$ at its mean. BLAKE3 passes its input through a 256-bit chaining value, where Lemma 19 and Proposition 20 need 512 bits, so the theorems do not cover the last row.

With SHAKE256, drawing a nonce, multiplying it by $A$ and running the weight test take 1.0 to 1.2 million instructions. In sets 1 to 4, a list then takes 0.3 million, plus 3,400 for each query. That comes to 0.7 million in set 4 and 14 million in set 3, whose long lists make it the slowest. With BLAKE3 a nonce takes 0.6 million and a query 690. Deriving the key, checking Rand, hashing, verifying and encrypting take 3.3 to 4.3 million per signature with SHAKE256, and the rerun adds one more trial. Set 3's mean of 112 million instructions is 128 million cycles, with no wait states for memory.

The device needs 25 to 26 kB of RAM with its stack, or 29 kB in sets 5 and 6, beside the request of 1.0 to 1.3 kB, so the signer alone fits a 32 kB device. Code and tables take 108 to 125 kB of flash. A reply is 1.8 to 1.9 kB, or 2.2 to 2.3 kB in sets 5 and 6.

Verification, with decoding and re-encoding, takes 1.6 to 2.4 million instructions on the same processor, of which more than half unpack $\tau$. It happens outside the circuit. The spend's circuit has to hash $t$, $\tau$ and the tags, and to check $f(r)$ and ok. We [count](../../code/keys/list-rejection-signature/bytes.py) 50 hash calls (BLAKE3 compressions) for the hashing in set 3, and 65 in set 6. We price the ring arithmetic by the method of [the shift-after-sign page](shift-after-sign-signature.md). In set 3 we estimate 4 calls' worth over a large prime field, and over a binary field about 190 with [the product lane](../signing/product-lane-signature-proof.md) or 780 with adders. Recursion carries one digest per action.

BLAKE3's chaining value has 256 bits, and a collision in it is a collision in a digest of any length. So it suits these hashes only where $\lambda=256$, and the 65 calls are not the price of 384-bit digests. With SHAKE256 and the prefixes of our signer, we [count](../../code/keys/list-rejection-signature/reach.py) 26 permutations in set 3 and 33 in set 6, whose AND gates are 96 and 122 calls' worth over a binary field. All these counts take $\tau$ as packed in base $J_r$ and leave out the conversion. Defining $`H_{\rho}`$ on its coefficients at fixed width would avoid it, for one more BLAKE3 call in either set.

Every action is signed, so a payment with two inputs and two outputs carries 11.5 kB of keys, signatures and tags in set 3. Tachyon's four keys and signatures take about 0.4 kB. It would be attractive to *strip* the signatures, by checking them in a *merge proof*, one that verifies other proofs, and then dropping them from the block. But a circuit would then compute $H$, which our proofs program, so none of the theorems covers stripping. Nor do they cover one signature for a whole group.

### What the tools buy

To see what lists are worth in bytes, we [model](../../code/keys/list-rejection-signature/one_challenge.py) the size of an action as a function of ranks, modulus, widths and grids. The model comes within 4 bytes of each of the six sets. We then minimize it under the constraints that set 3 meets: the block sizes of ML-DSA-65, $\beta\le q/2$, a cap of two, and the same missing mass and masking exponent. With the list of set 3 the minimum is 2,878 bytes, next to the 2,881 of set 3 itself.

| Challenges per trial | Trials | Bytes per action, estimated |
| --- | --- | --- |
| 16,384 | 6.75 | 2,878 |
| 1 | 6.75 | 3,275 |
| 1 | 16 | 3,172 |
| 1 | 64 | 3,119 |

One challenge needs wider Gaussians, which cost both a longer response and a larger modulus. The estimates favor it slightly, since they take $V_c$ at its mean, whereas set 3 has a bound for every filtered key.

The closest complete scheme is set II of [the shift-after-sign signature](shift-after-sign-signature.md), which has one challenge, about 16 trials and the same cap as set 3. It takes 3,280 bytes. By the third row, about 110 bytes of its distance from set 3 come from rounding the key to a coarser grid, drawing the nonce on a grid and retrying on the norm, and the rest from lists. Like the model's optimum at 16 trials, it has $\ell_2=8$. Its block size at the forgery's norm is 674, against our 638.

That scheme has the tighter proofs. Against the host it loses 1.5 bits where set 3 loses 3.7, and against third parties a factor of at most $2^6q_c$ where set 3 loses $2^{16.3}q_c$. Its unlinkability holds against an adversary who knows the whole table of $H$, where Theorem 3 bounds the queries. And its set III, with 384-bit digests and 3,604 bytes, keeps a linking bound of $2^{-128}$ after a second signature, which our set 6 just misses.

A different route is to verify the signature inside the host's proof, which needs no count. With [a ladder hypertree](../signing/ladder-hypertree-signatures.md), a hash-based signature, that takes 640 hash calls and a 37.6 kB reply, and adds only 33 on-chain bytes per proof. What the shifted key gains is signing and proving in either order, and a check outside the circuit. Over a binary field and with BLAKE3, its own circuit takes an estimated 240 to 850 calls.

### Limits

**The cap can force a fresh start.** Any change to the payment, the fee or one $rk$ changes the sighash of every action, and all of them must be signed again. So a counterparty who has seen $\nu$ signatures can force new keys, proofs and approvals.

**Change cannot be recovered from the seed and the chain alone.** The host chooses the field $\psi$ of a change note and the ciphertext that delivers it. The sighash keeps a relay from replacing the ciphertext, but neither value derives from the seed and the device does not check the ciphertext, so the host can withhold $\psi$.

**One device holds each key.** The scheme has no [threshold custody](../../goals.md#r12).

### Leakage and faults

Theorem 2 lets the host see each trial's exit and the counter of KeyGen, and nothing else of the device's work, not even the time taken to parse a list. The games of Theorems 3 and 4 reveal neither the exits nor the counter, and unlinkability needs both to stay hidden. The exits can tell a spend from an output, since the output signer accepts every trial that passes the weight test. And someone who holds the seeds can compute each key's counter, which usually tells two owners apart.

Our signer's pick is a natural target for anyone who can see more than the exits. It reads each coefficient of the secret element $g$ about $2N_Lk/d$ times per list, which is 2,048 times in set 3. And the host, who knows $r$, learns $z$ and $c$. Substituting $y=z-cs$ gives, at each root,

```math
g(\zeta)=\sum_i\overline{s^{(i)}(\zeta)}\,z^{(i)}(\zeta)/\sigma_{(i)}^2-c(\zeta)\,\mathsf{p}_s(\zeta).
```

In set 3 this is linear in 17 unknowns: the key's 16 non-zero components and its spectrum. So leaks of $g$ can be fitted by least squares, as [Bootle et al.](https://eprint.iacr.org/2018/822) do with a linear leak from the rejection step of BLISS. In a [simulation](../../code/keys/list-rejection-signature/pick_tests.py) of our signer, 17 exact values of $g$ give the key. So do the Hamming weights of the 32-bit coefficients of $g$ in 2,000 signatures, under noise of standard deviation 1; these give the key's first block, and $t$ then gives the second. Both attacks succeed on all 20 keys tried. Our device code is not masked against such leaks.

Faults in our signer's pick can give away the key too. If the device's random source is dead, a replayed request repeats the nonce. One lasting bit flip can then change the pick, and two responses on one nonce give the key. This is the attack of [Groot Bruinderink and Pessl](https://eprint.iacr.org/2018/355) on deterministic lattice signatures. On the emulated device in set 4, eight [stuck-bit faults](../../code/keys/list-rejection-signature/signer/attacks.out) in the point of the pick gave the key for 39 of 40 requests.

Fresh randomness only slows the attacker down. Suppose that a lasting fault makes our signer always pick the first entry, so that $z$ stays centered on $cs$. Averaging $`c^{*}z/k`$ over $T$ signatures estimates each coefficient of the key's first block with standard deviation $\sigma_1/\sqrt{kT}$. In set 3 that is 1/6 at $T=10^5$. With [the device code run on a host](../../code/keys/list-rejection-signature/signer/attacks.out), 100,000 such signatures left 5 of the 1,152 coefficients wrong, and 150,000 left none.

The rerun in step 7 of Sign repeats a lasting fault. It can catch a transient fault in the released trial, and none of 6,000 single faults in the loops gave a second response on a nonce. But the rerun then shows whether a fault had any effect, which is itself a leak. By clearing one bit of the key before the rerun, and watching for a refusal, we read all 128 of the coefficients that we tried. Finally, a malicious build needs no fault, since it can leak through its choice of the index and $Z$.

### The signer

[The signer](../../code/keys/list-rejection-signature/signer/README.md) implements section C without nullifiers, a commitment tree, balance, a proof system or the rules for the host. The device code runs steps 1 to 8 of Sign, with a display that approves everything. It computes the challenge hash in the two stages of Proposition 20, and reads three consecutive queries from disjoint parts of one output. Its replies [equal those of the reference](../../code/keys/list-rejection-signature/signer/tests.out) byte for byte, and both verifiers reject the altered signatures, keys and messages that we tried. In [5,000 spends and 5,000 outputs](../../code/keys/list-rejection-signature/signer/rates.out) of each set, every signature verified at the tabled length. Over 400,000 accepted responses in each set, the part of $z$ along $cs$ has mean 0 and mean square 1, in standard deviations, to within 0.003.

A [program](../../code/keys/list-rejection-signature/signer/certify.py) checks what section C asks of a build. The pick has $\varphi_0=2^{-14}$ and $`\kappa<1.045`$, or $\kappa\le 1.065$ in sets 5 and 6. It adds in 16 bits, and we compute that sums that wrap add at most $2^{-276}$ to $\delta$. The tests compare 192 random bits with a quotient of 224-bit numbers, and counting the truncations gives $\eta_s\le 2^{-190}$. On about 600 weight tests in each set, the relative error of the quotient stayed below $2^{-199}$. This certificate is a computation on the tables and an argument about the code, not a proof of the code.

A missed pick and a failed ratio test [take the same number of cycles](../../code/keys/list-rejection-signature/signer/exits.out) in the emulator, apart from 10 or 11 cycles for each repeated position in the last query. The time of a trial still depends on its list, and the tables are read at secret addresses.

## Related work

Zcash has authorized spends under rerandomized keys in both Sapling and Orchard, and that is the workflow that we keep. For lattices, [Seck and Roux-Langlois](https://doi.org/10.62056/ak5wom2hd) rerandomize Dilithium keys at 5.4 to 8.3 kB for key and signature, according to the scheme and parameters, and [Zakharov, Kudinov, Balatska and Chopa](https://eprint.iacr.org/2026/1628) describe a variant of 5.3 kB that a standard ML-DSA-65 verifier accepts. [Connell et al.](https://eprint.iacr.org/2026/453) handle a randomizer chosen by the adversary, as Lemma 6(d) does. [Esgin, Ersoy and Erkin](https://eprint.iacr.org/2020/845) shift a finished response in their adaptor signature, and [Cheon et al.](https://eprint.iacr.org/2023/624) round a key against a public offset in HAETAE. [The shift-after-sign signature](shift-after-sign-signature.md) has more on this line of work.

Our pick is the likelihood encoder of Song, Cuff and Poor ("The likelihood encoder for lossy compression", IEEE Transactions on Information Theory, 2016), in the form of a rejection sampler. It is also kin to the ensemble rejection sampling of [Deligiannidis, Doucet and Rubenthaler](https://arxiv.org/abs/2001.09188). Note 000001 has the same pick as its [private choice](../../../000001-threshold-ml-dsa/ideas/test-split/stretching-local-rejection.md#private-choice-among-several-challenges), with the same identity in Lean. There the verifier is ML-DSA's, which hashes no counter, so the challenges come from small public offsets of the nonce, and our Lemma 12 does not cover their overflow. That page also shows where the pick stops in a group: with cheaters present and nothing to prove the choice, only one signer can choose, and for proofs that never rewind the others' rejection constant caps the list, unless a further round is spent. Its [pooled pick](../../../000001-threshold-ml-dsa/ideas/test-hidden/glaze-pooled-pick.md) lets the group choose in secret, by multiparty computation.

Several signatures cut their rejections by giving the signer some other choice. [Alkeilani Alkadri, El Bansarkhani and Buchmann](https://eprint.iacr.org/2020/007) prepare many commitments, each of which meets one challenge, as do [del Pino and Niot](https://eprint.iacr.org/2025/872) and [Celi et al.](https://eprint.iacr.org/2026/013) in their threshold schemes. In [Ducas](https://eprint.iacr.org/2014/874)'s BLISS-B the signer chooses a representation of the challenge, and [Decru, Panny and Vercauteren](https://eprint.iacr.org/2018/1109) let it leave some challenges unanswered.

In [Gärtner](https://eprint.iacr.org/2024/2052)'s iterative rejection sampling, which [Jipeng Zhang et al.](https://eprint.iacr.org/2026/1790) develop into Lithium, the signer chooses among shifts that the verifier cannot tell apart. [Devevey, Passelègue and Stehlé](https://eprint.iacr.org/2023/1477) hide such a choice by convolving Gaussians. These give very compact plain signatures, and we leave open how they would take a shifted key.

[Devevey, Fawzi, Passelègue and Stehlé](https://eprint.iacr.org/2022/1249) study rejection from a source that differs from the target. They also prove lower bounds for one fixed challenge, which are consistent with Proposition 2. [Pöppelmann, Ducas and Güneysu](https://eprint.iacr.org/2014/254) shrink a sampler's tables by a divergence argument. In trapdoor samplers, [Shiduo Zhang et al.](https://eprint.iacr.org/2025/1940) correct rounding error by an exact test, and [Yan and Zhao](https://eprint.iacr.org/2026/2226) cap such a test and bound the clipped mass, much like our $\delta_0$, for exact one-dimensional draws. Lemma 11 applies the test to the table error of a Fiat–Shamir nonce. Note 000001 uses the same Gaussian ratio, for one challenge, to run [the rejection step on shared secrets](../../../000001-threshold-ml-dsa/ideas/test-hidden/one-scalar-test.md).

[Devevey et al.](https://eprint.iacr.org/2023/245) and [Barbosa et al.](https://eprint.iacr.org/2023/246) showed that rejected trials need care in a security proof, and repaired earlier proofs on this point, including that of [Kiltz, Lyubashevsky and Schaffner](https://eprint.iacr.org/2017/916). Lemma 3 takes the same care for lists.

## Lean and code

The [Lean files](../../lean/keys/list-rejection-signature/README.md) work in finite models, with exact arithmetic. They prove Lemma 1, Proposition 2 and Lemma 4, the probability bound of Lemma 5, the law of one try of Rand in Lemma 10(a), and the forking bound of Proposition 15. They also prove the truncated leftover hash lemma at the core of Lemma 17, and the analogue of Theorem 3 for one action that section G describes. The Gaussian estimates, the quantum steps, Theorems 1 to 4 and Proposition 20 are argued on paper.

The [code folder](../../code/keys/list-rejection-signature/README.md) has the scripts linked above, with their outputs.
