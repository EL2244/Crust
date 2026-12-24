# Lower bounds for merging canonical set digests

A *set digest* is a short value that binds a set. It is *canonical* if it depends on the set alone, however the set was assembled. In Tachyon, Zcash's proposed next protocol, the digest is a 32-byte curve commitment, and a prover who holds two sets can show that a third digest names their union ([Chapter 5](../../05-sets.md)).

What must a replacement pay for its merges? That depends on how much help the merging party gets, and we consider three cases.

- **Held.** As in Tachyon, a prover holds both sets and may tell a *checker* anything about them. If a 32-byte digest is built from a random oracle alone, a deterministic checker must still do some hashing, however much it is told. Take a hash from 768 to 256 bits, 128-bit security and a union of about 8,000 elements, split at random into halves. Let the checker keep no state and nearly always accept an honest proof, and let the prover make at most twice as many further calls as a digest may take. The checker needs at least 60 calls if a digest takes at most $2^{13}$ calls to compute, and 49 if it takes at most $2^{24}$, or 51 if no other check keeps the two sets disjoint. This page gives the argument in its simplest form, which reaches 55 and 46, and [the bounds for openings, signatures and unions](../signing/opening-signature-floors.md) refine it.
- **Advised.** A *merger* computes the union's digest without seeing one of the sets, of which it holds only the digest, helped by a string of *advice*. With a random oracle alone and at those sizes, a natural class of mergers needs either hundreds of bits of advice or a digest of over 1 kB.
- **Blind.** The merger gets no advice. If it also works on multisets, then a short digest has collisions that a quantum attacker with unlimited computation can find from few evaluations, whatever oracle the digest uses.

In all three bounds the attacker pays for its queries and computes for free. So they do not rule out digests whose binding rests on a computational assumption, such as [lattice digests](blind-set-digests.md). For those we prove something different: at large capacity, an efficient blind digest can bind multisets against quantum attackers only if a lattice problem is hard for them.

Throughout, a digest has $\ell$ bits, holds up to $n$ elements (its *capacity*) from a large universe, and takes at most $N$ hash calls to compute. A checker's hash call is one compression, with an input of fixed width. Our figures are for $n=8191$, elements of 255 bits and $\lambda=128$ bits of security. Logarithms are to base 2 unless written $\ln$.

## Held sets: how to fool a checker

Start with a simpler task, which is to *link* one digest $d$ to its set. The checker may read the whole set, but it runs inside a proof, where every hash call has to be proved. So it wants to make far fewer than $N$ calls.

A 32-byte digest has 256 bits and a full set has about two million, so $d$ has many possible explanations. The attacker puts the true one aside and draws another: a different set, with imagined hash values under which its digest is $d$. Then it plays the honest prover in that imagined world. The checker can notice only by making a call on which the imagined hash and the real one disagree.

If the attacker invented all $N$ values, a single spot check would expose it. So it keeps the real value wherever the digest says little about that value. We call this *soft planting*. In a Merkle tree, $d$ fixes the hash at the root and says nothing about the others. The attacker hashes its new set honestly and lies only at the root.

Of course the checker will recompute the root. So the attacker may first *open* that call, which means treating its true input as public and keeping it in the imagined world. Now the root is honest, and the lies have moved down to its two children. The attacker can go on like this. But an opening may also tell something about the true set, so the attacker must stop before that set is the only explanation left. If a call has 768 input bits, an opening gives away at most about that many, so two million bits pay for about 2,600 openings. The attacker stops after a random number of them, so the checker does not know where to look.

Theorem 1 makes this work for any digest, tree or not. A checker that makes 27 calls of 768 bits is still fooled with probability above $2^{-128}$ per attempt, so its calls buy it less than 5 bits each. An attempt costs the attacker many queries. If we charge it for all of them, a deterministic checker needs 24 calls at $N=2^{13}$ and 22 at $N=2^{24}$ to withstand $2^{127}$, under the conditions of Section H. For comparison, [a 256-bit digest with a random, non-explicit encoding](coupled-short-tags.md) can be linked in 72 calls, and [an explicit tree](../recursion/foreign-object-absorption.md) in 243.

A union involves three digests, and the attacker can lie about whichever one is checked least. So three bounds add. Each is only 15 to 19 calls at the same sizes, because the attack must now succeed with probability $1/2$ and draws its sets from a small pool of elements.

Take a stateless deterministic checker, and suppose that it rejects an honest proof with probability at most $10^{-4}$ on the random, balanced splits of Section C. If it makes fewer calls than the table shows, then $2^{127}$ classical queries make it accept a false union with probability at least $1/2$ (Theorem 2).

| Calls to compute one digest, $N$ | $2^{13}$ | $2^{17}$ | $2^{18}$ | $2^{20}$ | $2^{24}$ |
| --- | --- | --- | --- | --- | --- |
| 32-byte digest, 768 input bits per call | 55 | 52 | 52 | 49 | 46 |
| 32-byte digest, 896 bits per call, as in BLAKE3 | 53 | 49 | 49 | 47 | 41 |
| 48-byte digest, 1,152 bits per call | 49 | 46 | 45 | 41 | 34 |

The table allows the honest prover $2N$ calls beyond those of the three digests. Section H has the parameters and further rows. Theorem 6 of [the refined bounds](../signing/opening-signature-floors.md) raises the first row to 60, 56, 55, 53 and 49, for 128-bit security and disjoint sets.

## Advice: naming a hash call takes many bits

A merger that cannot see a set can repeat one of that set's hash calls only if it can guess the input or the advice points to it. The attacker first learns every call that it can afford to guess, and keeps those honest. Each remaining one takes about 100 bits or more to name, so short advice names only a few, and the attacker can open them all.

This argument needs a *naming hypothesis*, which says roughly that the merger does not find the hidden set's calls by way of unrelated hash values. It holds, for example, for a merger that follows authentication paths upward. Let such a merger be deterministic, make 64 calls and fail on at most 8% of random splits. Let its prover make at most $N$ further calls, and let the state that it holds for the hidden set, such as its digest, have up to 1 kB. Then the merger needs more than 1,097 bits of advice at $N=2^{13}$, and more than 435 at $N=2^{24}$ (Theorem 3).

For an asymptotic bound, take $N\ge n\gg\lambda$ and a universe of $n2^{\lambda}$ elements, and let the honest parties make fewer than $2^{\lambda/20}$ calls and fail on at most 5% of random splits. Then, under the same hypothesis, the advice needs $\Omega(\lambda^2/\log N)$ bits or the state needs $\Omega(n\lambda/\log N)$ (Corollary 3). It matters that the oracle is only a hash. Given an ideal succinct proof as an oracle, a folklore construction with no known instance is classically sound with a digest of $2\lambda+4$ bits and advice of $3\lambda+6$ (Proposition 6).

## Blind merges: a collision is a hidden shift

Suppose that a blind merge is correct on *multisets*, in which elements may repeat. If two small multisets share a digest, then they still share one after anything is added to both, up to the capacity. So their difference acts as a hidden shift of the digest, and Fourier sampling a superposition of multisets gives information about it.

For $\ell=o(n)$, an attacker with unlimited computation needs only $2^{(0.89+o(1))\ell^3/n^2}O(\ell)$ quantum evaluations of the digest to find two colliding multisets with probability $1/4$ (Theorem 4). Turning the samples into a collision is an exponential search. To withstand $2^{128}$ evaluations by such an attacker, the digest must be longer than 335 bytes. A few bits of advice change little: the attacker then finds a false merge, and each bit multiplies its evaluations by about $2^{1.5}$ (Proposition 5).

The strength of Theorem 4 is that it allows any oracle, any public setup and any $N$. With a random oracle alone, no setup and a digest that is cheap to compute, [the classical bound for mergeable digests](mergeable-digest-barriers.md) is higher: more than 2,164 bytes at $N=2^{14}$, again against unlimited computation. That bound also covers merges that work only on disjoint sets, which Theorem 4 does not, since its collisions use repeats.

An efficient blind digest may still bind multisets against efficient quantum attackers. At large capacity, though, it needs a hard lattice problem to do so. Let $\gamma$ be polynomial in $\ell$, and let $n$ be a large enough multiple of $\gamma\ell^2$. Then such binding implies that approximating the shortest vector of a lattice within a factor $\gamma$ is quantumly hard in dimension $O(\ell)$ (Theorem 7). The theorem applies only at capacities above our 8,191.

Such a digest also comes close to public-key encryption. Suppose that it is *collapsing*, a quantum strengthening of binding, and that $n\ge 1.4(\ell+2\lambda)^{1.5}$. Following [Hhan, Morimae and Yamakawa](https://eprint.iacr.org/2022/1375), we turn it into a public-key encryption scheme with a quantum encryptor (Theorem 9). At that capacity collapsing can hold only against bounded computation.

## What remains possible

[Conjecture 4](../../13-open-problems.md) says that no canonical post-quantum digest of 8,192 elements fits in 1 kB, merges with 100 bytes of advice and opens in 50 calls. Our bounds, which need a capacity of only 8,191, reach those numbers only in narrow ranges. Theorem 3 excludes 100 bytes of advice, for the mergers above, when $N\le 2^{15}$. Theorem 2, which counts the calls for a union, gives more than 50 for 32-byte digests when $N\le 2^{18}$. That range shrinks to $N\le 2^{15}$ with 896-bit calls or with a prover that makes $2^{24}$ calls, and at 1 kB its highest figure is 47. The refined bounds extend the first two ranges to $N\le 2^{17}$ and $N\le 2^{22}$, for honest runs that fail on at most 0.3% of splits, and replace the naming hypothesis by a cost per call (Section I).

The bound on unions is for one large, balanced, random split. It leaves room for small, unbalanced or prefix splits, for single insertions, and for batches of unions. It does not cover checkers that carry state or send fresh challenges, nor digests that are keyed or hiding.

## A. The model and the games

In Sections A to D, the oracle $H$ is a uniformly random function from a finite set of *points* to $`\{0,1\}^{\sigma}`$, and $u=2^{-\sigma}$. Honest algorithms and attackers ask it classically. A scheme has $\lambda$-bit security if every attacker with $T$ queries, and unlimited computation, wins with probability below $T/2^{\lambda}$. Digests, states and advice have fixed lengths, and a string of at most $j$ bits counts as $j+1$.

There is no inverse oracle, so schemes that invert a cipher or permutation are outside the model. A permutation that honest algorithms call only forward, as in a sponge, can be replaced by $H$ with $\sigma$ its full width. That changes any probability by at most $T^2/2^{\sigma+1}$ for $T$ calls in all. Our tables have no rows for such widths.

A setup with public coins is covered, at the cost of repeating its calls. Given its coins and answers, $H$ is uniform on the other points, so we can fix them, and our bounds are affine in the completeness error, which averages. A setup with secret coins is not covered.

The digest $\mathsf{D}^H(S)$ is a deterministic algorithm that takes the set $S$ and outputs $\ell$ bits. It asks at most $N$ distinct points, of any length and in any adaptive pattern, and we write $Q(S)$ for the set of them. For sets above the capacity $n$, let it ask nothing and output $0^{\ell}$.

A checker's calls must have bounded width, or it could hash the whole set in one. So fix a set $\mathcal{B}$ of at most $2^b$ points, the points that a checker can ask. Tweaks and addresses count in $b$.

**The link game.** The input $S$ is uniform on $2^k$ objects, and $d=\mathsf{D}^H(S)$. A prover $\mathsf{P}^H(S)$ makes $q_P$ calls outside $Q(S)$. A checker $\mathsf{V}^H(d,S')$ reads the claimed object $S'$ and all messages for free, and makes $q_V$ calls. An honest run is *good* if $\mathsf{V}$ accepts and its calls meet $Q(S)$ in at most $q$ points, all in $\mathcal{B}$. It is good with probability $1-\gamma$. The attacker knows $S$, and wins if $\mathsf{V}^H(d,S')$ accepts with $S'\ne S$.

**The union game.** A randomized prover $\mathsf{P}^H(S_1,S_2)$ holds both sets, makes $q_P$ calls outside the three digest runs, and outputs a witness $\pi$ of any length. The checker $\mathsf{V}^H(d_1,d_2,d,\pi)$ is deterministic, keeps no state and makes $q_V$ calls. An honest run is *good* if $\mathsf{V}$ accepts $(\mathsf{D}(S_1),\mathsf{D}(S_2),\mathsf{D}(S_1\cup S_2),\pi)$ and its calls meet $Q(S_1)\cup Q(S_2)\cup Q(S_1\cup S_2)$ in at most $q$ points, all in $\mathcal{B}$.

The attacker outputs disjoint sets $S_1,S_2$ and a set $G\ne S_1\cup S_2$, all within the capacity, and a witness $\pi$. It wins if $\mathsf{V}^H(\mathsf{D}^H(S_1),\mathsf{D}^H(S_2),\mathsf{D}^H(G),\pi)$ accepts.

Our lower bounds are on $q$, the number of the digests' own calls that the checker repeats. Its other calls, such as transcript hashes, count in $q_V$ and not in $q$.

Others have studied neighboring limits of the random-oracle model. [Chiesa and Yogev](https://eprint.iacr.org/2020/1427) give barriers to succinct arguments whose verifiers make few calls. [Haitner, Nukrai and Yogev](https://eprint.iacr.org/2022/178) bound the length of such arguments even when the verifiers make many calls, provided that they are deterministic and non-adaptive and that the argument has *salted* soundness. [Chayet, Haitner, Marty and Yogev](https://eprint.iacr.org/2026/2237) bound the length of signatures. [Hall-Andersen and Nielsen](https://eprint.iacr.org/2022/542) give barriers to incrementally verifiable computation.

## B. Views and soft planting

The attacker knows the true set, but it draws the false one as if it knew much less. A *view* is the part of its knowledge that it chooses to respect: the digest, some oracle answers and the points that it has opened. This section shows how to draw a second explanation of a view, and bounds how much of that explanation must be invented.

### Views

Let $Z$ be public data and $S$ a hidden input with prior distribution $\mathrm{pr}(S\mid Z)$, both independent of $H$. (In Theorem 3 the hidden input includes uniform randomness.) A deterministic run on $S$ asks at most $N$ distinct points $p_1,p_2,\ldots$ and gets answers $y_1,y_2,\ldots$. Let $W$ be $S$ together with this transcript, and let $Q$ be its set of points.

A view $c$ starts as $Z$ and grows by three kinds of move, each chosen by a rule that reads only $c$.

- A *toss* appends fresh randomness, whose distribution may depend on $c$.
- An *ask* appends $H(p)$ for a new point $p$ determined by $c$. We write $L$ for the set of asked points.
- An *output* appends a symbol $o$, drawn with probability $\kappa(o\mid W,c)$. This is the only move that looks at the hidden run. The digest is an output, and so is the name of an opened point.

Let $P$ be the distribution of this process. A *stage* is a prefix-free family of views, such as all views just before the third output.

To measure what the outputs give away, we compare them with symbols drawn without looking at $W$. Fix reference values $\varpi(o\mid c)$, where each $\varpi(\cdot\mid c)$ has total mass at most 1. Let $\mathrm{Lik}(W,c)$ be the product of the values of $\kappa$ along $c$, and $\Pi(c)$ the product of the reference values. Then $\mathrm{Lik}\le 2^K\Pi$ says that the outputs have leaked at most $K$ bits. For example, an $\ell$-bit digest against the uniform reference has $K=\ell$.

The first lemma is Bayes' rule for views.

**Lemma 1 (posterior).** Given $(c,W)$, the oracle $H$ is uniform off $Q\cup L$. Let $`\mathrm{Ref}_c`$ be the distribution of the run on $S\sim\mathrm{pr}(\cdot\mid Z)$, with the answers of $c$ on $L$ and uniform answers elsewhere. Put $`\Xi(c)=\sum_W\mathrm{Ref}_c(W)\mathrm{Lik}(W,c)`$, and let $\chi(c)$ be the probability of $Z$ and of the tosses in $c$. Then

```math
P(W\mid c)=\mathrm{Ref}_c(W)\mathrm{Lik}(W,c)/\Xi(c),\qquad P(c)=\chi(c)u^{|L|}\Xi(c).
```

*Proof.* For an oracle table $h$ that agrees with $W$ and $c$, we have $`P(W,c,h)=\chi(c)\,\mathrm{pr}(S\mid Z)\,\Pr[h]\,\mathrm{Lik}(W,c)`$, because asks are deterministic given $h$. This does not depend on $h$ off $Q\cup L$. Summing over $h$ gives $`\chi(c)\,\mathrm{pr}(S\mid Z)u^{|Q\setminus L|}u^{|L|}\mathrm{Lik}`$, and $`\mathrm{pr}(S\mid Z)u^{|Q\setminus L|}=\mathrm{Ref}_c(W)`$. ∎

The second says that leaking $K$ bits about a $k$-bit secret lets it be guessed with probability at most $2^{K-k}$. It will ensure that the set which the attacker draws differs from the true one.

**Lemma 2 (budget).** Let $\tilde{P}$ be the process with outputs drawn from $\varpi$. It stops with the missing mass of $\varpi(\cdot\mid c)$, and at views that $P$ never reaches.

(a) At any stage, $\mathbb{E}[\Pi/\Xi;\text{ stage reached}]\le 1$.

(b) If $S'$ is a function of the view at a stage, then

```math
P(S'=S,\ \mathrm{pr}(S\mid Z)\le 2^{-k},\ \mathrm{Lik}\le 2^K\Pi)\le 2^{K-k}\tilde{P}(\text{stage reached}).
```

The same holds with $S$ replaced by a function of the hidden input.

*Proof.* (a) By Lemma 1, the left side is the sum of $\chi(c)u^{|L|}\Pi(c)=\tilde{P}(c)$ over the views $c$ of the stage with $P(c)>0$, which is at most 1. (b) On the event, $P(S,c,h)\le 2^K\tilde{P}(S,c,h)$, and under $\tilde{P}$ the view is independent of $S$ given $Z$. ∎

### Learning the likely points

The real oracle is correlated with the view at the points of the true run, so the imagined world should not stray onto them. The remedy is to learn every point that the true run is likely to have asked. [Barak and Mahmoody](https://eprint.iacr.org/2008/032) use such a learner for key agreement, and [Mahmoody and Pass](https://eprint.iacr.org/2012/523) for commitments.

Put $w_p(c)=P(p\in Q\mid c)$. A *$`t`$-closure* asks points $p\notin L$ with $w_p>t$ until there is none, and the view is then *closed*. Each of these asks finds a new point of $Q$ with probability above $t$, and there are only $N$ to find. So closing costs about $N/t$ queries in total, however often it is done.

**Lemma 3 (closures).** All $t$-closures of a process together ask more than $(j+1)\lceil N/t\rceil$ points with probability at most $e^{-j}$.

*Proof.* Let $A_i$ be the event that an $(i+1)$-th closure ask occurs, and $L_i$ the asked set just before it. Put $`f_i=\mathbb{E}[|Q\setminus L_i|;A_i]\le N\,P(A_i)`$. The asked point is new and lies in $Q$ with conditional probability above $t$, so $`f_{i+1}\le f_i-tP(A_i)\le(1-t/N)f_i`$. With $M=\lceil N/t\rceil$, summing the first inequality over $M$ steps gives $`MtP(A_{i+M})\le f_i\le Ne^{-it/N}`$. Take $i=jM$. ∎

### Keeping real answers

Suppose that answers are single bits, and that the view makes some answer 0 with probability $3/4$. The attacker reads the real answer. If it is 0, the attacker keeps it. If it is 1, the attacker keeps it half of the time and otherwise plants a 0. The result is 0 with probability $3/4$, as it should be, and it is a lie only a quarter of the time. The less the view says, the rarer the lie.

In general, take a view $c$, a run $W$ and its $i$-th point $p_i\notin L$. Let $P_i$ be the distribution of $y_i$ given $c$, $S$ and the earlier answers, and put

```math
x_i=P_i(y_i)/u,\qquad \iota_{p_i}=\log x_i\le\sigma.
```

This is the *information* that $c$ holds on the answer. Write $\iota^{+}=\max(\iota,0)$.

**Lemma 4 (soft planting).** Let $H_0$ be $H$ with fresh uniform values on $Q\setminus L$. Draw $S'\sim P(S\mid c)$ and run on $S'$. At a point in $L$, use its answer. At a point $`p'_i\notin L`$, read $`y=H_0(p'_i)`$ and keep it with probability $\min(1,P_i(y)/u)$. Otherwise draw the answer with probability proportional to $(P_i-u)^{+}$, and mark $`p'_i`$ as *planted*. Let $W'$ be this run, and $H'$ its transcript written over $H_0$. Then:

1. $(W',H',c)$ has the distribution of $(W,H,c)$.
2. $(W',H',\text{marks})$ is independent of $W$ given $c$.
3. $H'=H_0$ off the planted points.
4. Given $(W',H',c)$, the run's points outside $L$ are unmarked independently, each with probability $2^{-\iota^{+}}$.

The first three claims also hold for *hard planting*, which draws each answer from $P_i$ without reading $H_0$, and marks every point of the run outside $L$.

*Proof.* Given $(c,W)$, the oracle $H_0$ is uniform off $L$, by Lemma 1. Each $`p'_i`$ is new, so $y$ is uniform given the past. The answer is $y'$ and unmarked with probability $\min(u,P_i(y'))$. Marking has probability $1-\sum\min(u,P_i)=\sum(P_i-u)^{+}$, so the answer is $y'$ and marked with probability $(P_i(y')-u)^{+}$. The two add to $P_i(y')$, and later steps read only the answer.

Let $Q'$ be the points of the new run. Given $(c,W)$, the distribution of $(W',\text{marks},H_0\text{ off }Q'\cup L)$ is therefore $`P(S'\mid c)\prod_iP_i(y'_i)`$, times independent marks, times the uniform distribution. It does not depend on $W$, and Lemma 1 identifies it. Hard planting draws each answer from $P_i$ directly and reads its marks from $W'$, so the same distribution results. ∎

### How much a view can say

A view that has leaked $K$ bits should hold about $K$ bits on all the answers together. But the sum of the $\iota^{+}$ can be much larger, since it counts many small positive terms and drops the negative ones that cancel them. So we use a weight that discounts small values. Fix $`0<a<1`$ and put

```math
\omega(\iota)=\frac{1}{a}\log(a+(1-a)2^{\iota})-\frac{1-a}{a}\iota
```

for $\iota>0$, and $\omega(\iota)=0$ otherwise. For $x=2^{\iota}\ge 1$, the derivative $\omega'=\frac{1-a}{a}(\frac{x}{a+(1-a)x}-1)$ rises from 0 to 1. So $\omega$ is convex, and $0\le\omega\le\iota^{+}$. Let $\Sigma(W,c)$ be the sum of $\omega(\iota_p)$ over $p\in Q\cap\mathcal{B}\setminus L$.

**Lemma 5 (information budget).** If $\mathrm{Lik}\le 2^K\Pi$ whenever a stage is reached, then $`P(\text{stage reached},\ \Sigma>K+f/a)\le 2^{-f}`$.

*Proof.* Put $x_0=P(S\mid c)/\mathrm{pr}(S\mid Z)$. By Lemma 1, $\mathrm{Lik}/\Xi=x_0\prod_ix_i$. The weight is chosen so that $x^{1-a}2^{a\omega(\log x)}=1+(1-a)(x-1)$ for $x>1$, and $x^{1-a}\le 1+(1-a)(x-1)$ holds for all $x\ge 0$. So the mean of $2^{a\omega}x_i^{-a}$ under $P_i$ is at most the uniform mean of $1+(1-a)(x_i-1)$, which is 1. The same holds with weight 0, and for $x_0$.

Conditioning along the run gives $\mathbb{E}[2^{a\Sigma}(\Xi/\mathrm{Lik})^a\mid c]\le 1$. Multiply by $(\Pi/\Xi)^a$, whose mean over the stage is at most 1 by Lemma 2(a) and concavity. Hence $\mathbb{E}[2^{a(\Sigma-K)};\text{ stage reached}]\le 1$, and Markov's inequality applies. ∎

## C. Hash calls for links and unions

The checker now faces a dilemma. Suppose that the view holds $I$ bits on the points that it checks. If $I$ is small, then soft planting leaves them all honest with a fair probability, $2^{-I}$. If $I$ is large, then those points carry a fair share of the total weight $\Sigma$. An attacker that opens a point in proportion to its weight may well open one of them, and that call is then useless to the checker.

### Opening steps

The hidden run is $\mathsf{D}^H(S)$. The first view $c_0$ consists of $Z$, some asks with point set $L_0$, and the output $d=\mathsf{D}^H(S)$.

So that one argument serves both games, let $\Phi^H(Z,S)$ be a randomized algorithm that stands for the rest of the honest protocol. Its transcript $\rho$ is the *continuation*, and it names a set $C$ of *checked* points among its calls. The checked points that matter, and the information on them, are

```math
R=C\cap Q\setminus L_0,\qquad I(c)=\sum_{p\in R\setminus L}\iota_p^{+}.
```

Let $E$ be an event, decided by $(c_0,W,\rho)$, that implies $R\subseteq\mathcal{B}$, $|R|\le q$ and $\mathrm{pr}(S\mid Z)\le 2^{-k}$. For a link it will be the event of a good run.

Fix $f>0$ and a number of steps $m\ge 0$. Put

```math
K_0=\ell,\qquad A_i=K_i+f/a,\qquad K_{i+1}=K_i+b+1+\log\min(1,\sigma/A_i),
```

and assume that $A_i\le\sigma 2^b$. Before step $i$, the number $K_i$ will bound the leakage and $A_i$ the total weight.

For $`i<m`$, *opening step $i$* is the following output. If $\Sigma>A_i$, abort. Otherwise output $p\in Q\cap\mathcal{B}\setminus L$ with probability $\omega(\iota_p)/A_i$, and a dummy with the remaining probability. Then ask $p$ and close.

The reference distribution is uniform on $d$, and gives $1/2$ to the dummy and $2^{-b-1}$ to each name of a point. No view after an abort is used. So $\mathrm{Lik}\le 2^{K_i}\Pi$ before step $i$, and by Lemma 5 the step aborts with probability at most $2^{-f}$.

A step that outputs a point of $R$ is a *catch*. If $|R\setminus L|\le j$ and $\Sigma\le A_i$, then a catch has probability at least $`j\,\omega(I/j)/A_i`$, by convexity and $\omega(0)=0$. We call this the *catch bound*.

### The value of the dilemma

Fix weights $\zeta_0,\ldots,\zeta_m\ge 0$ with sum 1, and think of an attacker that plants after exactly $i$ opening steps with probability $\zeta_i$. The number $v(i,j)$ will bound from below what it gains from step $i$ onward, when at most $j$ checked points remain unopened. We let the checker choose the worst $I$ at every step. Put $v(m,j)=\zeta_m2^{-j\sigma}$ and $v(i,0)=\zeta_i+v(i+1,0)$, and for $j\ge 1$,

```math
v(i,j)=\min_{0\le I\le j\sigma}[\zeta_i2^{-I}+(1-r)\,v(i+1,j)+r\,v(i+1,j-1)],\qquad r=\min(1,j\,\omega(I/j)/A_i).
```

The three terms are planting now, going on without a catch, and going on with one. The digest's cost $N$ does not enter $v$.

We have $v\le 1$, and $v$ is monotone: $v(i,j)\le v(i,j-1)$. Indeed, by induction, $v(i,j)\le\zeta_i2^{-I}+v(i+1,j-1)$ for every $I\le(j-1)\sigma$, and this is at most the bracket of $v(i,j-1)$ at $I$.

### From one attempt to many

One attempt will succeed with probability about $v(0,q)$ or more. Against a deterministic checker the attacker can test its attempts in private, so we would like about $1/v(0,q)$ of them to bring constant success.

A *retry* at a closed view $c$ performs soft planting with $H$ in place of $H_0$, and runs $\Phi^{H'}(Z,S')$ with fresh randomness to get a continuation $\rho'$. It *passes* if $E$ holds for $(c_0,W',\rho')$ and no checked point is planted. So on a pass, $H'=H$ on every checked point. A retry asks at most $z$ points. Its randomness and answers join the view, and a closure follows.

Retries are not independent, because they share the opened points. The whole success probability may come from rare views in which the openings happened to catch the checked points. But the attacker knows the true run and what is checked in it, so it can *tilt* the openings toward catches. The next lemma shows that a tilt by a factor of at most $1/v(0,q)$ is enough.

The lemma lets the attacker be choosy about the honest run from which it starts. If it simply makes one run, then $\Gamma=1$ and $\mu=P(E)$. From here on, a plain $K$ counts retries.

**Lemma 6 (tilt and retry).** Let an attacker hold $(Z,c_0,W,\rho)$, drawn from a measure of mass $\mu$ that is carried by $E$ and has density at most $\Gamma$ against $P$ on $(Z,W,H,\rho)$. Let $K,x>0$, $`zt<1`$ and $v=v(0,q)>0$. Let $\tau$ be the probability that independent geometric variables on the nonnegative integers, with means $K\zeta_0,\ldots,K\zeta_m$, sum to more than $xK$. For any integer $j_0\ge 0$, with $xKz+(j_0+1)\lceil N/t\rceil+m$ further queries, the attacker obtains a pass with $S'\ne S$ on mass at least $\mu(1-\tau)-\Gamma\Psi$, where

```math
\Psi=\frac{1}{v}\Big(\frac{1}{(1-zt)K}+m2^{-f}+K2^{K_m-k}+e^{-j_0}\Big).
```

The four terms pay for finding no pass, for an abort, for drawing the true set again, and for closures that run too long.

*Proof.* We first describe a *nominal* process, to which Section B applies, and then tilt it.

*The nominal process.* Close $c_0$, and go through phases $i=0,\ldots,m$. At each time $s$, with probability $h_i=1/(1+K\zeta_i)$, perform opening step $i$ and enter phase $i+1$, or end if $i=m$. Otherwise retry. The continuation $\rho$ is never read.

Couple a retry at the view $c_s$ with the same procedure on $H_0$. By Lemma 4, the latter passes with probability $G_s=\mathbb{E}[1_E2^{-I(c_s)}\mid c_s]$. The at most $z$ points that it reads, its marks and its outcome are independent of $W$ given $c_s$. Since the view is closed, those points miss $Q\setminus L$ with conditional probability at least $1-zt$, and then the two procedures coincide. So a retry passes with probability at least $(1-zt)G_s$.

*The attack.* The attacker knows $W$ and $R$. It keeps $j=q-(\text{number of catches})\ge|R\setminus L|$. At time $s$ in phase $i$, it picks one of these options with probability proportional to its weight.

- *Stop* has weight $(1-h_i)2^{-I}/K$.
- *Retry* has weight $(1-h_i)v(i,j)$.
- Each outcome of the opening step has weight $h_i$, times its nominal probability, times a value. The value is $v(i+1,j-1)$ for a catch, 1 for an abort, 0 for the end, and $v(i+1,j)$ otherwise.

Retries, asks and closures run as in $P$. Since $(1-h_i)/K=h_i\zeta_i$, the weights sum to

```math
(1-h_i)v(i,j)+h_i[\zeta_i2^{-I}+\text{mean value}]\ge v(i,j),
```

by the recursion, monotonicity and the catch bound. Call the attack's distribution $`P^{*}`$. Each move other than a stop is at most (new value)/(old value) times as likely under $`P^{*}`$ as under $P$, and these ratios telescope. So, pointwise on $(Z,W,H,\rho)$ and paths,

```math
P^{*}(\text{path})\le\Gamma 1_EP(\text{path})/v,\qquad P^{*}(\text{path to }c_s,\text{ stop})\le\Gamma 1_EP(\text{path})(1-h_i)2^{-I(c_s)}/(Kv).
```

*Failures.* The factor $2^{-I}$ makes stopping likely only where a retry is likely to pass. Let $F_s$ be the event that no retry before $s$ passed, which can be read from $c_s$. Then

```math
P^{*}(F_s,\text{ stop at }s)\le\frac{\Gamma\,\mathbb{E}[1_{F_s}(1-h_i)G_s]}{Kv}\le\frac{\Gamma P(\text{first pass at }s)}{(1-zt)Kv},
```

and summing over $s$ gives the first term of $\Gamma\Psi$. An abort costs $\Gamma m2^{-f}/v$, and a closure overrun costs $\Gamma e^{-j_0}/v$ by Lemma 3. A retry with $S'=S$ costs $\Gamma K2^{K_m-k}/v$ by Lemma 2(b), because the expected number of retries under $\tilde{P}$ is at most $\sum_i(1-h_i)/h_i=K$. Finally, under $`P^{*}`$ a retry is chosen with probability at most $1-h_i$. So the process reaches a stop or an abort, and runs with more than $xK$ retries have mass at most $\mu\tau$. ∎

### Links

**Theorem 1 (link).** (a) Let $\mathsf{V}$ be any interactive checker, with public or secret randomness, and let $q_Vt\le 1$. One attempt with $2N+q_P+q_V+(j_0+1)\lceil N/t\rceil$ queries wins the link game with probability at least

```math
(1-q_Vt)((1-\gamma)v(0,q)-m2^{-f})-2^{K_m-k}-e^{-j_0}.
```

(b) Let the proof be one message and $\mathsf{V}$ deterministic. The attack of Lemma 6, with $z=N+q_P+q_V$ and using $z$ further queries, wins with probability at least $(1-\gamma)(1-\tau)-\Psi$.

*Proof.* Let $Z$ and $L_0$ be empty, $\Phi$ the honest interaction, $C$ the calls of $\mathsf{V}$, and $E$ the event of a good run.

(b) Take $\Gamma=1$ and $\mu=1-\gamma$. On a pass, $\mathsf{V}^H=\mathsf{V}^{H'}$ accepts $(d,S')$.

(a) Draw $i\sim\zeta$, close, and perform opening steps $0,\ldots,i-1$. Plant softly on $H_0$ at the resulting view $c_i$, and play $\mathsf{P}^{H'}(S')$. The real interaction equals the one under $H'$ if the calls of $\mathsf{V}^{H'}$ miss the planted points and $Q\setminus L$. By Lemma 4, it accepts with probability at least $(1-q_Vt)\mathbb{E}[1_E\sum_i\zeta_i2^{-I(c_i)}]$, where terms after an abort are 0.

Now fix $(W,H,\rho)$ in $E$. When $|R\setminus L|\le j$ at $c_i$, the sum $`\sum_{i'\ge i}\zeta_{i'}2^{-I(c_{i'})}+1_{\text{abort}}`$ has conditional mean at least $v(i,j)$. This follows by downward induction on $i$, from the catch bound and monotonicity. Lemmas 2(b) and 3 give the last two terms. ∎

For a 32-byte digest and 768-bit calls, part (a) shows that an error of $2^{-128}$ per attempt needs 28 calls. Part (b) charges the attacker for every query of every retry, and shows that withstanding $2^{127}$ queries needs 24 calls at $N=2^{13}$ and 22 at $N=2^{24}$. Section H gives the conditions.

### Unions

For a union we want to run this attack on one digest and leave the other two honest. The obstacle is that the digests may share hash calls. If the union's digest reused whole subtrees of its parts, then a lie about one part would spill into the union.

So the attacker interleaves the two parts at random, and draws them from a small pool of elements. A call that depends on few elements is then common, and can be learned in advance. A call that depends on many is unlikely to be made both for a part and for the union. A hypercontractive inequality makes this precise for any digest. [Garg, Gunn and Wang](https://eprint.iacr.org/2025/1021) also use hypercontractivity against a random oracle, in their barrier for pseudorandom codes.

**The pool distribution.** This draws a true union $G$ and one of its parts, $S$. Fix $O$ distinct elements and $`0<\alpha<\beta<1`$. Independently, each element lies in $S$ with probability $\alpha$, in $G\setminus S$ with probability $\beta-\alpha$, and outside $G$ otherwise.

**Condition (HC).** For one element, let $(\mathsf{s},\mathsf{g})$ be its bits of membership in $S$ and in $G$. For $\xi,\theta>0$ with $\xi+\theta\le 1$, the condition is that

```math
\Vert\mathbb{E}[\varphi(\mathsf{s})\mid\mathsf{g}]\Vert_{1/\xi}\le\Vert\varphi\Vert_{1/(\xi+\theta)}\qquad\text{for all }\varphi\ge 0\text{ on }\{0,1\}.
```

Theorems 2 and 3 take (HC) as a hypothesis. We have no closed form for the exponents, so their figures rest on a computer check. Scale $\varphi=(1,e^y)$, and let $\Delta(y)$ be the logarithm of the right side minus that of the left. Then $\Delta(0)=\Delta'(0)=0$. At each parameter point of Section H, [interval arithmetic](../../code/sets/canonical-set-digests/two_point.py) shows that $\Delta''>0$ near 0, that $\Delta>0$ on the rest of a compact interval by mean-value forms, and that $\Delta>0$ on both tails by monotonicity.

**Lemma 7 (dilution).** Assume (HC) and fix $H$. Let $Q_1(S)$, which may be randomized, and $Q_2(G)$ be sets of at most $N$ points. Let $L^{\circ}$ be the union of $Q_1$ over $r$ independent copies of $S$, and let $F(L^{\circ})=\Pr[Q_1\cap Q_2\nsubseteq L^{\circ}\mid L^{\circ}]$ be the probability that some shared point was not learned. Then

```math
\mathbb{E}F\le g=N(\theta/(er))^{\theta},
```

and $F\le g+0.003$ except with probability $\epsilon_r=2.5\cdot 10^9N^2/r+10^3Ne^{-200}$.

*Proof.* First, (HC) extends to products by induction. Split off the first element, and write $S=(\mathsf{s},S^{-})$, $G=(\mathsf{g},G^{-})$ and $\psi(\mathsf{s},G^{-})=\mathbb{E}[\varphi\mid\mathsf{s},G^{-}]$. Apply (HC) for each $G^{-}$, exchange the norms by Minkowski's inequality (valid as $1/\xi\ge 1/(\xi+\theta)$), and apply the induction hypothesis for each $\mathsf{s}$.

For a point $p$, let $\varphi_p(S)=\Pr[p\in Q_1\mid S]\in[0,1]$ have mean $w_p$. Let $\nu_p=\Pr[p\in Q_2]$ and $\pi_p=\Pr[p\in Q_1\cap Q_2]\le w_p$. Hölder's inequality and (HC) give $\pi_p\le w_p^{\xi+\theta}\nu_p^{1-\xi}$. Now $`F\le\sum_p\pi_p1_{p\notin L^{\circ}}`$, whose mean is $\sum_p\pi_p(1-w_p)^r$. The bound on $\mathbb{E}F$ follows from $w^{\theta}e^{-rw}\le(\theta/(er))^{\theta}$ and $\sum_pw_p^{\xi}\nu_p^{1-\xi}\le N$.

For the tail, points with $w_p>200/r$ contribute a mean of at most $Ne^{-200}$, and so at most 0.001 except with probability $10^3Ne^{-200}$. For the other points, one copy moves the sum within an interval of length $200N/r$. So each of the $r$ martingale differences has variance at most $(100N/r)^2$, and Chebyshev's inequality applies at 0.002. ∎

The theorem combines three instances of Lemma 6, one for each digest. In it, $k_i$ bounds the entropy of the $i$-th set from below, and $p_0$ does the same for the probability that an honest run suits the attacker.

**Theorem 2 (held union).** Take the pool distribution with $\beta=2\alpha\le 1/2$, $S_1=S$ and $S_2=G\setminus S$, and assume (HC). Call the sizes *typical* if $s_0\le|S_1|,|S_2|\le s_1$ and $g_0\le|G|\le n$, and let $\epsilon_s$ be the probability that they are not. Let $\gamma$ be the probability that the sizes are typical and the honest run is not good. Take $r$, $g$ and $\epsilon_r$ as in Lemma 7, and put $\alpha_1=\alpha/(1-\alpha)$ and

```math
k_1=k_2=-s_0\log\alpha_1-(O-s_0-s_1)\log(1-\alpha_1),\qquad z_1=z_2=2N+q_P+q_V,
```

```math
k_3=-g_0\log\beta-(O-g_0)\log(1-\beta),\qquad z_3=3N+q_P+q_V.
```

Let $p_0=1-2(g+0.003)-\epsilon_s-0.004$ be positive. For $i=1,2,3$, fix $q_i$ and parameters of Lemma 6 with $k=k_i$ and $z=z_i$, which give $\tau_i$, $\Psi_i$ and a query count $T_i$. If $q\le q_1+q_2+q_3+2$, then $rN+100z_3+\max_iT_i$ queries win the union game except with probability

```math
250\gamma+\epsilon_r+(1-p_0)^{100}+\max_i\tau_i+(\Psi_1+\Psi_2+\Psi_3)/p_0.
```

*Proof.* Write $Q_1,Q_2,Q_3$ for the point sets of $S_1,S_2,G$, and $C_V$ for the calls of $\mathsf{V}$.

*Finding a suitable run.* Run $\mathsf{D}$ on $r$ copies of $S$, which gives $L^{\circ}$. Let $E$ be the event that the sizes are typical, the honest run is good, and $(Q_1\cup Q_2)\cap Q_3\subseteq L^{\circ}$. The pairs $(S_1,G)$ and $(S_2,G)$ have the same distribution and are independent of the copies. So $F(L^{\circ})$ is the same number for both, and one tail event of Lemma 7 serves both. By that lemma, and Markov's inequality for the error at fixed $H$, we have $P(E\mid H,\text{copies})\ge p_0$ except with probability $250\gamma+\epsilon_r$. The attacker repeats honest runs, up to 100 times and outside the view, until $E$ holds. Outside that exception, the run that it keeps has density at most $1_E/p_0$.

*Choosing a digest.* On $E$, the sets

```math
R_1=C_V\cap Q_1\setminus(L^{\circ}\cup Q_2),\qquad R_2=C_V\cap Q_2\setminus(L^{\circ}\cup Q_1),\qquad R_3=C_V\cap Q_3\setminus L^{\circ}
```

are disjoint, so some $|R_i|\le q_i$. Let $E_i\subseteq E$ be the event that $i$ is the least such index. For each $i$ we apply Lemma 6 with the event that $E$ holds and $|R_i|\le q_i$, which is decided by $(c_0,W,\rho)$ in the setting below, and with the measure restricted to $E_i$.

*Lying about a part.* For $i=1$, let $Z$ hold the copies and $S_2$, let the hidden input be $S_1$, and put $L_0=L^{\circ}\cup Q_2$. The algorithm $\Phi$ runs $\mathsf{D}(G)$, $\mathsf{P}$ and $\mathsf{V}$, and $C=C_V\cup Q_3$. On $E$ we have $R=R_1$, and the prior $\alpha_1^{|S_1|}(1-\alpha_1)^{O-|S_2|-|S_1|}$ is at most $2^{-k_1}$. On a pass, $`G'=S'_1\cup S_2`$ has $\mathsf{D}^H(G')=\mathsf{D}^{H'}(G')$. So $\mathsf{V}^H$ accepts $(\mathsf{D}^H(S_1),\mathsf{D}^H(S_2),\mathsf{D}^H(G'))$, while $G'\ne S_1\cup S_2$. The case $i=2$ is symmetric.

*Lying about the union.* For $i=3$, let $Z$ hold the copies, let the hidden input be $G$, and put $L_0=L^{\circ}$. The algorithm $\Phi$ splits $G$ uniformly at random and runs both digests, $\mathsf{P}$ and $\mathsf{V}$, and $C=C_V\cup Q_1\cup Q_2$. On a pass, the digests of the new parts $`S'_1,S'_2`$ are real and $d=\mathsf{D}^H(G)$, while their union $G'$ differs from $G$.

The three settings share one distribution of $(H,\text{copies},S_1,S_2,\rho)$, so the density bound holds in each. Add the three masses. ∎

The lower bound in our tables is $q_1+q_2+q_3+3$, the least $q$ that these parameters do not exclude. At $N=2^{13}$ the three digests contribute 18, 18 and 19 calls, against 24 for a link: sets from a small pool have far less entropy, and so pay for fewer opening steps. Removing $S_2$ from $G$ is the same relation, so the bound covers that operation too.

Theorem 2 asks for constant success because a one-attempt form, as in Theorem 1(a), would be vacuous. With $2^{127}$ queries of preparation, the attacker computes $2^{127}/N$ digests of 256 bits. These already collide with probability about $2^{-3}/N^2$, far above $2^{-128}$ at our sizes, whatever the checker does.

## D. Short advice

Now one of the two sets is hidden from the merger, which has only a short state computed from it. A prover who knows both sets sends advice. We bound the length of that advice.

### The model

The letters $a,f,h,m,s,x,y,z,K,M,\Gamma,\mu,\nu$ take new meanings in this section. In particular, $\mu$ is the length of the advice.

Let $G$ be the true union and $S$ the hidden set, so that the other set is $V=G\setminus S$. A randomized algorithm $\mathsf{St}^H(S)$ asks a set $Q$ of at most $N$ points and outputs an $\ell$-bit *state* $s$, for example $\mathsf{D}(S)$. A prover that knows $S$, $V$ and the randomness of $\mathsf{St}$ sends advice $`X\in\{0,1\}^{\mu}`$. A deterministic merger $\mathsf{M}^{H,H_2}(s,V,\mathsf{D}(V),X)$ makes $q$ calls and outputs a digest. Here $H_2$ is a second random oracle, which $\mathsf{St}$ and $\mathsf{D}$ never ask, and which views treat as further points of $H$. The prover, the merger and $\mathsf{D}(G)$ together ask at most $z$ points outside $Q\cup Q(V)$.

The attacker outputs $S$ with the randomness of $\mathsf{St}$, and $V,X',G'$. It wins if on the resulting state and advice $X'$ the merger outputs $\mathsf{D}^H(G')$ although $G'\ne S\cup V$. A checker that is handed the output digest is covered too, with $\mu$ counting that digest.

**The naming hypothesis.** There are algorithms $\nu_1,\ldots,\nu_q$ such that, except with probability $\gamma$, an honest run is *good* in the following sense. The merger outputs $\mathsf{D}(G)$. Whenever its $i$-th call lies in $Q$, that point is $\nu_i^{H,H_2}(s,V,X)$, and the calls of $\nu_i$ to $H$ lie in $Q(V)$ or among the merger's earlier calls in $Q$.

This covers non-adaptive checkers whose Fiat–Shamir challenges come from $H_2$, authentication paths computed upward, and mergers that also hash new nodes. In each case the names of points in $Q$, and the inputs to $H_2$ that fix them, must read no answer of $H$ outside $Q\cup Q(V)$.

### The bound

After a closure at $t=2^{-a}$, no unlearned point lies in $Q$ with probability above $2^{-a}$. So each hidden point that the merger asks costs at least $a$ bits to name, and the advice can name only some number $J\approx\mu/a$ of them. The attacker tilts its opening steps so as to catch all of these, and then the merger checks nothing that is planted. Hard planting is enough.

The theorem's conditions follow this plan. Condition (i) says that the advice cannot name $J+1$ points, and (ii) that the attacker has time to catch $J$. Condition (iii) limits the tilt to a factor $2^{\Lambda}$, which $K$ retries pay for, and (iv) leaves the hidden set enough entropy for a second explanation.

**Theorem 3 (advice).** Assume the naming hypothesis under a pool distribution with (HC). Take an integer $r$ with $g\le 0.4$ in Lemma 7, and an event on the sizes, of probability 0.995, on which $|G|\le n$ and $\Pr[S\mid V]\le 2^{-k}$. Let $t=2^{-a}\le 0.004/z$, $1\le J\le q/2$ and $m,y,\Lambda>0$. Put

```math
\eta=y/m,\quad \eta'=\eta+1/N,\quad f=\log(40(J+1)),\quad \mathcal{E}=\mu+\log\binom{q}{J}+f,\quad K=\lceil 20.1\cdot 2^{\Lambda}\rceil,
```

and let $\Gamma_j$ be the $0.049/J$ quantile of a sum of $j$ unit exponentials. Suppose that

- (i) $(J+1)a\ge\mu+\log\binom{q}{J+1}+f$;
- (ii) $(\eta'/\eta)^J\le 2$ and $`\Pr[\mathrm{Poisson}(y)<J]<0.1`$;
- (iii) $j\log(1+\eta N(\mathcal{E}/(ja))^2)-1.44(\eta/\eta')\Gamma_j\le\Lambda$ for $1\le j\le J$;
- (iv) $\ell+\mathcal{E}+m(a+1.45)+3a\sqrt{m}\le k-\Lambda-\log K-6$.

Then $rN+\lceil\Lambda\ln 2+5\rceil\lceil N2^a\rceil+(K+1)z+3N$ queries win with probability at least $0.21-\gamma$.

*Proof.* As in Lemma 6, we tilt a nominal process.

*The nominal process.* Let $Z$ hold $V$ and $r$ copies of $S$ with their randomness. Ask the runs of $\mathsf{St}$ on the copies and the run of $\mathsf{D}(V)$, output $s$, and close. For $p\notin L$, let $s_p=\log(1/w_p)\ge a$ be the cost of naming $p$, and put $\phi_p=(a/s_p)^2\le 1$. Take $M$ large and $h=m/M$. In each of $M$ steps, output $p\in Q\setminus L$ with probability $h\phi_p/N$, and otherwise a dummy. Then ask $p$ and close.

After these steps, make $K$ retries. In each, plant hard over $H$, run the prover, the merger and $\mathsf{D}(G')$ on $G'=S'\cup V$ under $H'$, and close. An honest run $\rho$ on the true set is drawn too, but never read.

Let $\mathrm{Suc}(c)$ be the event that the size event holds, $\mathsf{M}$ outputs $\mathsf{D}(G)$, and the calls of both $\mathsf{M}$ and $\mathsf{D}(G)$ miss $Q\setminus L$. It persists as $L$ grows. A retry passes if this event holds for its own run. As in Lemma 6, it passes with probability at least $(1-zt)P(\mathrm{Suc}(c)\mid c)$, and a pass with $S'\ne S$ wins.

*The attack $`P^{*}`$.* The attacker makes $W$ and $\rho$ itself. The *target* is the first call of $\mathsf{M}$ in $Q\setminus L$. At a step with a target, output the target with probability $\eta h$, and otherwise step nominally. A step that outputs the target is a catch. The ratio $`P^{*}/P`$ gains a factor of at most $1+\eta N/\phi_p$ at a catch of $p$, a factor $1-\eta h$ at other steps with a target, and 1 elsewhere. The steps with a target form an initial segment, and the indices of the targets increase.

(a) *There are few targets, and they are cheap.* Fix $`x\in\{0,1\}^{\mu}`$, indices $`i_1<\ldots<i_j`$ and steps $`e_1<\ldots<e_j`$. Consider good runs with $X=x$ whose first $j$ catches are these calls at these steps. When call $i_l$ is the target, the earlier calls in $Q$ lie in $L$. So it equals $v_l$, the output of $`\nu_{i_l}`$ on $x$, $H_2$ and the view before step $e_l$ (undefined if $`\nu_{i_l}`$ asks $H$ outside $L$). Drop all other conditions on $\rho$.

Under $P$, the oracle $H_2$ is independent of $W$ and of these views. So step $e_l$ outputs $p=v_l$ with conditional probability $w_ph\phi_p/N$, and $`1_{\text{output}=p}(1+\eta N/\phi_p)2^{s_p}`$ has conditional mean at most $\eta'h$. Hence the $`P^{*}`$-mean of $`\prod_l2^{s_{v_l}}`$ on the event is at most $(\eta'h)^j(1-\eta h)^{e_j-j}$. The sum over steps is at most $(\eta'/\eta)^j\le 2$. Now sum over $x$ and the indices. By Markov's inequality, for each $j\le J$, the first $j$ catches have $\sum s_p>\mu+\log\binom{q}{j}+f$ with probability at most $2^{1-f}$.

If a target is left after the $J$-th catch and its closure, name it too. It lies in $Q\setminus L$ with conditional probability at most $2^{-a}$, and each $s_p\ge a$. So by (i) this has probability at most $2\cdot 2^{\mu}\binom{q}{J+1}2^{-(J+1)a}\le 2^{1-f}$. These $J+1$ events cost 0.05 together. Outside them there are $j\le J$ catches, with $\sum s_p\le\mathcal{E}$.

(b) *The catches come neither too late nor too early.* A target left after step $M$ now means fewer than $J$ successes in $M$ trials of probability $\eta h$, which by (ii) costs 0.1 for large $M$. A step catches with probability at most $\eta'h$, so $`e_j<\Gamma_j/(\eta'h)`$ costs $0.05/J$ for each $j$ and large $M$. Otherwise $(1-\eta h)^{e_j-j}\le 2^{-1.44(\eta/\eta')\Gamma_j}$. The function $\log(1+\eta N(s_p/a)^2)$ is increasing and concave in $s_p\ge a$, since (ii) gives $\eta N\ge 1$. So the ratio $`P^{*}/P`$ is at most $2^{\Lambda}$, by (iii).

(c) *The view leaks little.* Let $\varpi$ be uniform on the state, and $P(\cdot\mid c)$ on later outputs. A name $p$ multiplies $\mathrm{Lik}/\Pi$ by $2^{s_p}$, and all dummies together by at most $(1-h)^{-M}\le 2^{1.45m}$. In each step, the cost $s_p$ of a nominally drawn name has conditional mean at most $ha$ and second moment at most $ha^2$. By Cantelli's inequality for the centered sum, the total exceeds $ma+3a\sqrt{m}$ with probability at most 0.1.

(d) *Some retry passes.* The attack keeps the distribution of $(W,H,\rho)$. Apply Lemma 7 to $Q$ and $Q(G)$, and collect the costs. This leaves an event $\mathrm{Ev}$ with

```math
P^{*}(\mathrm{Ev})\ge 1-\gamma-0.005-0.4-0.05-0.15-0.1=0.295-\gamma.
```

On it, $\mathrm{Suc}$ holds after step $M$, the leakage is at most the left side of (iv), and the ratio is at most $2^{\Lambda}$. Let $c_i$ be the view before retry $i$, and let $F_i$ mean that no earlier retry passed. Then

```math
K\,P^{*}(\mathrm{Ev},\text{ no pass})\le 2^{\Lambda}\sum_iP(\mathrm{Suc}(c_i),F_i)\le 2^{\Lambda}/(1-zt),
```

so finding no pass costs 0.05. By Lemma 2(b) and (iv), $S'=S$ costs $2^{-6}$. Lemma 3 with $j=\lceil\Lambda\ln 2+4\rceil$ costs $e^{-4}$. ∎

At $N=2^{13}$, $\ell=8192$ and $q=64$, we can take $a\approx 104.13$ and $J=10$. Eleven names then cost about 1,145 bits. In condition (i), the choice of eleven calls among 64 accounts for 39 of them and $f$ for 9, which leaves the 1,097 bits of advice quoted at the top of the page.

### The asymptotic form

For an asymptotic statement we need dilution in closed form, which we get from the distribution in Lemma 2 of [the barriers for mergeable digests](mergeable-digest-barriers.md). We call it the *slot distribution*: $G$ picks one element uniformly from each of $n$ disjoint lists of candidates, and $S$ keeps each element of $G$ independently with a constant probability. We take the parameters from the proof of Corollary 4 on that page.

**Corollary 3 (long advice or long state).** There are constants $c,c'>0$ such that the following holds for large $\lambda$. Let $N\ge n\ge c'\lambda$, $\log(4Nz)\le\lambda/9$ and $q\le z$, and let the universe have $n2^{\lambda}$ elements. Assume the naming hypothesis with $\gamma\le 0.05$ under the slot distribution. Then $\lambda$-bit security needs

```math
\ell\ge cn\lambda/\log N\qquad\text{or}\qquad\mu\ge c\lambda^2/\log N.
```

*Proof.* The proof of Theorem 3 uses the pool distribution only through a preparation with dilution error $g$, the size event and $k$. For the slot distribution, Lemma 2, Theorem 4 and the proof of Corollary 4 on that page supply all three. Running $\mathsf{D}$ on public independent copies of $G$, with $2^{\lambda}/(32e)+N$ queries, gives $g\le 1/4$ even for a randomized $\mathsf{St}$. The size event has probability 0.95, and $k\ge 0.04n\lambda/\log(4N)$. With these values the tally in part (d) gives $`P^{*}(\mathrm{Ev})\ge 0.4-\gamma`$, so the attack succeeds with probability above $0.31-\gamma\ge 0.26$.

Take $a=\Lambda=\lambda/2$, $m=1$, $y=2J+6$ and $J=\lfloor\lambda/(10\log N)\rfloor$, or $J=1$ if this is 0. Pad $q$ to at least $2J$ with idle indices. Pad shorter advice, and take the largest $\mu$ that satisfies (i), so that $\mu\ge(J+1)(\lambda/2-\lambda/9)-f-1$ and $\mathcal{E}\le(J+1)a+1$. The left side of (iii) is at most $J\log(N\lambda^3)\le\Lambda$ for large $\lambda$, and (iv) holds if $\ell\le k/2$ and $c'$ is large. Since $Nz\le 2^{\lambda/9}$, we have $t\le 0.004/z$, and the closures and retries take $O(\lambda 2^{11\lambda/18})$ queries. So the total stays below $2^{\lambda}/80$. ∎

The bound on $\ell$ has the same order as that page's bound for merging with no advice, which needs no naming hypothesis. The condition $\log(4Nz)\le\lambda/9$ follows from fewer than $2^{\lambda/20}$ honest calls once $\lambda\ge 180$. It fails at $\lambda=128$ and $n=8191$, so all our figures use Theorem 3 itself.

The split must be random, with a constant share on each side. A single insertion is not covered, and a hash trie performs one with $O(\lambda\log n)$ bits of advice.

## E. Blind digests under quantum evaluation

We now let the digest be built in any way at all, and ask only that it can be merged blindly. Apart from $n$, $\ell$, $\lambda$ and $\mathsf{D}$, symbols start afresh here.

### The idea

Take just two elements, so that a multiset is a point $(x_1,x_2)$ of a grid, and suppose that $(3,0)$ and $(0,3)$ share a digest. A blind merger cannot tell them apart. So $(3,0)+w$ and $(0,3)+w$ share a digest for every $w$ that fits within the capacity. One collision has become a period: the digest repeats under the shift $(3,-3)$.

A quantum attacker can detect periods. It evaluates the digest on a broad, smooth superposition of multisets, which we call a *window*, and measures the multiset in the Fourier basis. The shift hardly changes this superposition, so the frequency $t$ that comes out tends to make $3t_1-3t_2$ nearly an integer. To test a candidate shift $v$, the attacker averages $\cos 2\pi\langle v,t\rangle$ over its samples. The average is near 1 for a period that is short beside the window, and near 0 for a shift that seldom keeps the digest.

Now take $m$ elements, with $`\ell<m\le n`$. Some two of the $2^m$ sets must share a digest, so there is a short period to find. The candidates are exponentially many, but the same samples serve to test them all. Going through them takes exponential time and no further use of the digest.

What limits the attack is the capacity. The window has to fit within $n$ elements, so each of the $m$ coordinates gets a width $L$ of order $n/m$. Shifting a coordinate by one step loses a fraction of order $1/L^2$ of the signal, and these losses compound. So the signal fades exponentially in $m/L^2$, which for $m\approx\ell$ is of order $\ell^3/n^2$.

### The model

Fix any oracle, any public setup and $m$ distinct elements. A multiset on them is a vector $x\in\mathbb{N}^m$ with size $|x|=\sum x_i\le n$. The digest $\mathsf{D}(x)$ is a public deterministic function, so digests that need a secret key, a ledger or a committee are outside the model. It is *binding* if no attacker finds $x\ne x'$ with $\mathsf{D}(x)=\mathsf{D}(x')$. One *evaluation* is the quantum map $|x,z\rangle\mapsto|x,z\oplus\mathsf{D}(x)\rangle$, which costs twice the oracle calls of $\mathsf{D}$.

The merger may keep something other than the digest. A *state* is a function $\mathsf{St}$ of the multiset with at most $2^{\ell}$ values. We call $\mathsf{D}$ *blind with state $\mathsf{St}$* if some function $\mathsf{U}$ satisfies

```math
\mathsf{D}(u+w)=\mathsf{U}(\mathsf{St}(u),w)\qquad\text{whenever }|u+w|\le n.
```

A merge of digests that takes no advice and is correct on multisets gives $\mathsf{St}=\mathsf{D}$. In general only the state has to be short, and the digest may have any length.

### Sampling with two windows

Our attacker picks one multiset $u$ from a set $Y$ of candidates, and looks for a partner. It interferes two branches, each with its own window. The first holds a multiset $x$ beside $\mathsf{D}(x)$, and the second holds $w$ beside $\mathsf{D}(u+w)$. If $v$ has the same state as $u$, then shifting the second branch by $v$ lines its digests up with those of the first.

Let $`Y\subseteq\{0,\ldots,B\}^m`$ be a set of vectors of one size $s>0$. The windows are unit vectors $\psi_0,\psi_1\ge 0$ on $\mathbb{N}^m$, with $\psi_0$ supported on sizes up to $n$ and $\psi_1$ on sizes up to $n-s$. We need their *overlap* $\Omega>0$ to be the same for every candidate:

```math
\sum_w\psi_1(w)\psi_0(w+u)=\Omega\qquad\text{for all }u\in Y.
```

It is the same whenever $Y$ is an orbit under permutations of the coordinates and the windows are symmetric. For $v\in Y$, let $\mu_v$ be the distribution $\psi_1(w)\psi_0(w+v)/\Omega$ on $w$.

The next lemma is the sampling and scoring method of [Ettinger and Høyer](https://arxiv.org/abs/quant-ph/9807029) for hidden shifts (see [Bonnetain and Naya-Plasencia](https://eprint.iacr.org/2018/432)), with windows in place of uniform superpositions. It lets the second branch hold several digests $d$, with amplitudes $\alpha(w,d)$, which we will need for advice. Without advice it holds only $\mathsf{D}(u+w)$. The quantity $\varphi(v)$ below is then $\Omega$ times the probability that $u+w$ and $v+w$ share a digest, for $w\sim\mu_v$.

**Lemma 8 (two-branch sampling).** Suppose that, after a classical random choice that is drawn afresh each time, one can prepare

```math
\sum_w\psi_1(w)|w\rangle\Big(\sum_d\alpha(w,d)|d\rangle|0\rangle+|\mathrm{rest}\rangle\Big),
```

where the last register of the rest is orthogonal to $|0\rangle$, and $\alpha$ is real with mean $\bar{\alpha}\ge 0$ over the choice. Put

```math
\varphi(v)=\sum_w\psi_1(w)\psi_0(w+v)\,\bar{\alpha}(w,\mathsf{D}(w+v)).
```

Fix $u\in Y$, and suppose that $\varphi(u')\ge\varphi_0>0$ for some $`u'\in Y\setminus\{u\}`$. Then $M=\lceil 32\ln(4|Y|)/\varphi_0^2\rceil$ samples yield $`v\in Y\setminus\{u\}`$ with $\varphi(v)\ge\varphi_0/8$, except with probability $1/4+(4|Y|)^{-9/16}$.

*Proof.* Let $|A_1\rangle$ be that superposition with the size $|w|+s$ appended, and let $|A_0\rangle=\sum_x\psi_0(x)|x\rangle|\mathsf{D}(x)\rangle|0\rangle$ with the size $|x|$ appended. Take $p>n+B$. For one sample, prepare $(|0\rangle|A_0\rangle+|1\rangle|A_1\rangle)/\sqrt{2}$. Measure the multiset in the Fourier basis of $`\mathbb{Z}_p^m`$ to get $y$, measure the first qubit in the Hadamard basis to get $\beta$, and discard the rest.

The *score* of $v$ is $(-1)^{\beta}\cos(2\pi\langle v,y\rangle/p)$. It is the observable $`X\otimes(T_v+T_{-v})/2`$, where $X$ flips the qubit and $T_v$ shifts the multiset. All amplitudes are real, so its mean is $`(\langle A_0|T_v|A_1\rangle+\langle A_0|T_{-v}|A_1\rangle)/2`$. No shift wraps around onto the support. The first term has mean $\varphi(v)$, and the second is 0 because the appended sizes differ. So the score has mean $\varphi(v)/2$.

Output any $`v\in Y\setminus\{u\}`$ with average score at least $5\varphi_0/16$. By Hoeffding's inequality, a deviation of $t$ in a given direction has probability at most $e^{-Mt^2/2}$. With $t=\varphi_0/4$ and a union bound, no $v$ of mean below $\varphi_0/16$ qualifies, except with probability $1/4$. With $t=3\varphi_0/16$, the vector $u'$ qualifies, except with probability $(4|Y|)^{-9/16}$. ∎

### Collisions

With eight times as many candidates as states, a random $u$ usually has a partner. The cost of finding one is governed by $1/\Omega^2$, and part (d) supplies windows with a large overlap.

**Theorem 4 (blind digests).** Let $|Y|\ge 2^{\ell+3}$ and $\ell\ge 2$, and allow the attacker unlimited computation.

(a) If $\mathsf{D}$ is blind, then $\lceil 32\ln(4|Y|)/\Omega^2\rceil$ evaluations and 32 classical ones find $u\ne v$ in $Y$ and $w$ with $\mathsf{D}(u+w)=\mathsf{D}(v+w)$, with probability at least $1/4$.

(b) Suppose instead that $\mathsf{U}$ errs with probability at most $\Omega^2/32$, for uniform $u\in Y$ and $w\sim\psi_1^2$. Then four times the quantum evaluations and 64 classical ones suffice.

(c) Call $\mathsf{D}$ *cancellative* if $\mathsf{D}(u+w)=\mathsf{D}(v+w)$ implies $\mathsf{D}(u)=\mathsf{D}(v)$. If $\mathsf{D}$ is also cancellative and $B=1$, then $u$ and $v$ are colliding sets.

(d) For $B=1$, even $m$, $s=m/2$ and an integer $1\le L\le 2n/m$, there are windows with

```math
\log(1/\Omega^2)\le 2+m\log\Big(1+\tan^2\frac{\pi}{2L+2}\Big).
```

So $2^{(0.89+o(1))\ell^3/n^2}O(\ell)$ evaluations suffice for $\ell=o(n)$. If $\log n=o(\lambda)$ and $\lambda=o(n)$, then binding against $2^{\lambda-2}$ evaluations needs $\ell$ of order at least $n^{2/3}\lambda^{1/3}$.

*Proof.* Draw $u$ uniformly and take $`\alpha(w,d)=1_{d=\mathsf{D}(u+w)}`$. One evaluation serves both branches. For the analysis, draw $u'$ uniformly among the vectors of $Y$ with the state of $u$. Then $u'$ is uniform, and $\Pr[u'=u]\le 2^{\ell}/|Y|\le 1/8$.

(a) Blindness gives $\varphi(u')=\Omega$. The output of Lemma 8 has $\varphi(v)\ge\Omega/8$, so $w\sim\mu_v$ gives a collision with probability at least $1/8$. Try 16 times.

(b) The $\psi_1^2$-mass of the $w$ on which $\mathsf{U}$ errs for $u$ or $u'$ has mean at most $\Omega^2/16$, so it is at most $\Omega^2/4$ with probability $3/4$. Then $\varphi(u')\ge\Omega/2$ by the Cauchy–Schwarz inequality. Try 32 times. The attack succeeds with probability at least $(3/8-2^{-63/16})(1-(15/16)^{32})>1/4$.

(c) Cancel $w$.

(d) We use products of sine windows. Let $\theta=\pi/(L+1)$. Take $g(j)\propto\sin((j+1)\theta)$ on $`0\le j<L`$ for each coordinate of $\psi_1$, and $g_0(j)\propto g(j)+g(j-1)$ for each coordinate of $\psi_0$, both of norm 1. From $`g(j-1)+g(j+1)=2\cos\theta\,g(j)`$ we get $\sum g(j)g(j-1)=\cos\theta$. So for $e=0$ and $e=1$ alike,

```math
\sum_jg(j)g_0(j+e)=\frac{1+\cos\theta}{\sqrt{2+2\cos\theta}}=\cos(\theta/2),
```

and the product windows have overlap $\cos^m(\theta/2)$ for every $`u\in\{0,1\}^m`$.

It remains to fit them within the capacity. The reflection $j\mapsto L-j$ swaps the weights $g(j)g_0(j)$ and $g(j-1)g_0(j)$, so under $\mu_u$ the size $|w+u|$ is symmetric about $mL/2\le n$. Cutting $\psi_0$ at that size and $\psi_1$ at $s$ less keeps half the overlap, and renormalizing only raises it. Finally, take $m=\ell+O(\log\ell)$ and $L=\lfloor 2n/m\rfloor$, and use $`(\pi^2/16)\log e<0.89`$. ∎

The multisets $u+w$ and $v+w$ have repeats, so parts (a), (b) and (d) concern binding on multisets only. Part (c) finds colliding sets, but it still needs blindness on multisets. The theorem says nothing about a merge that is correct only on disjoint sets.

### A few bits of advice

A *merger* is now a deterministic function $\mathsf{M}(d_1,d_2,a)$ of two digests and advice $`a\in\{0,1\}^{\eta}`$, which outputs a digest or $\bot$. It is *complete* for $u,w$ if some $a$ gives $\mathsf{M}(\mathsf{D}(u),\mathsf{D}(w),a)=\mathsf{D}(u+w)$, and simply complete if this holds throughout the capacity. A checker that is handed the output digest is a merger with $\eta+\ell$ bits of advice.

If each side computes its share of the advice alone, then that share is just a longer state. Advice that depends on both sides leaves up to $2^{\eta}$ possible outputs, and the attacker pays for that uncertainty. Its evaluations grow like $2^{2\eta}$ for a collision. They grow like $2^{1.5\eta}$ for a *false merge*, which outputs the digest of another known multiset, and like $2^{\eta/2}$ if any wrong output will do.

**Proposition 5 (advice).** Let $|Y|\ge 2^{\ell+3}$ and $\ell\ge 2$, and allow the attacker unlimited computation. In (a), (c) and (d), let $\mathsf{D}$ have $\ell$ bits.

(a) *Separable advice.* If the honest advice of a complete merger has the form $(a_1(u),a_2(w))$, with $\eta_1$ and $\eta_2$ bits, then $\mathsf{D}$ is blind with a state of $\ell+\min(\eta_1,\eta_2)$ bits.

(b) *Short lists.* Suppose that $\mathsf{D}(u+w)$ takes at most $2^{\eta}$ values for each $w$ and each value of $\mathsf{St}(u)$, as a complete merger forces with $\mathsf{St}=\mathsf{D}$. Put $\kappa=2^{-\eta-1}\Omega^2$. If $|Y|\ge 2^{\ell}/\kappa$, then $\lceil 8\ln(4|Y|^2)/\kappa^2\rceil+16/\kappa+2$ evaluations find a collision with probability at least $1/2$.

(c) *False merge.* Let $J=\lceil 2^{\eta/2}\rceil$, and let $\mathsf{M}$ be complete for all $u\in Y$ and $w$ with $\mu_u(w)>0$. Then

```math
\lceil 128J^2\ln(4|Y|)/\Omega^2\rceil(2J+1)+64(2^{\eta}+2)+1
```

evaluations of $\mathsf{D}$ or $\mathsf{M}$ find $u\ne v$, $w$ and $a$ with $\mathsf{M}(\mathsf{D}(u),\mathsf{D}(w),a)=\mathsf{D}(v+w)$, with probability at least $1/4$. Here $\mathsf{D}$ is needed only on $Y$ and the supports of the windows, which may consist of sets.

(d) *Wrong output.* Let $\mathsf{M}$ be complete. With probability at least $1/4$, the evaluations of Theorem 4(b) and $8\lceil 2^{(\eta+5)/2}/\Omega\rceil$ more find either a collision or $u,w,a$ with $`\mathsf{M}(\mathsf{D}(u),\mathsf{D}(w),a)\notin\{\bot,\mathsf{D}(u+w)\}`$.

*Proof.* (a) Take $\mathsf{St}=(\mathsf{D},a_1)$, and let $\mathsf{U}$ compute $\mathsf{D}(w)$ and $a_2(w)$ and run the merger. The other side is symmetric.

(b) Here we use a single branch, as at the start of this section. Measure $\sum\psi_0(x)|x,\mathsf{D}(x)\rangle$ in the Fourier basis. Then $\cos(2\pi\langle v,y\rangle/p)$ has mean

```math
\varphi_1(v)=\sum_x\psi_0(x)\psi_0(x+v)1_{\mathsf{D}(x)=\mathsf{D}(x+v)}.
```

Let $\sigma$ be the state of a uniform candidate, and draw $u,u'$ independently from the uniform distribution $`\rho_{\sigma}`$ on candidates with that state. Put $x=u+w$, where $w$ ranges over the support of $\psi_1$. Two uses of the Cauchy–Schwarz inequality give

```math
\mathbb{E}\varphi_1(u'-u)\ge\mathbb{E}_{\sigma}\sum_w\sum_d\Big(\sum_{u:\mathsf{D}(u+w)=d}\rho_{\sigma}(u)\psi_0(u+w)\Big)^2\ge 2^{-\eta}\,\mathbb{E}_{\sigma}\Big(\sum_w\psi_1(w)\sum_u\rho_{\sigma}(u)\psi_0(u+w)\Big)^2=2\kappa.
```

The event $u=u'$ contributes at most $\kappa$, so some difference $v\ne 0$ of candidates has $\varphi_1(v)\ge\kappa$. With the threshold $3\kappa/4$, Hoeffding's inequality yields $v\ne 0$ with $\varphi_1(v)\ge\kappa/4$, except with probability $1/4+(4|Y|^2)^{-1/4}\le 3/8$. Now draw $x$ in proportion to $\psi_0(x)\psi_0(x+v)$, whose total weight is at most 1, and compare the digests of $x$ and $x+v$. Try $\lceil 8/\kappa\rceil$ times.

(c) The second branch tries all advice in superposition. To interfere with the first branch it must then forget which advice it used, and running Grover's search backward does that well enough.

Draw $u,u'$ as in Theorem 4 with $\mathsf{St}=\mathsf{D}$. For each $w$, compute $\mathsf{D}(w)$, prepare the uniform superposition on $a$, and write $d=\mathsf{M}(\mathsf{D}(u),\mathsf{D}(w),a)$. This gives $\sum_d\sin\theta_d|G_d\rangle|d\rangle$ over the reachable outputs $d$, where $|G_d\rangle$ is uniform on the advice that yields $d$ and $\sin\theta_d\ge 1/J$. Apply $j$ inverse Grover steps for the test $\mathsf{M}=d$, map the uniform superposition to $|0\rangle$, and uncompute $\mathsf{D}(w)$. Then $\alpha(w,d)=\sin\theta_d\sin((2j+1)\theta_d)$.

The angle $\theta_d$ is unknown, so we randomize $j$. Choose $`J'\in\{1,\ldots,J\}`$ with probability proportional to $J'$, and $`0\le j<J'`$ uniformly. For $\sin\theta\ge 1/J$,

```math
\sum_{j<J'}\sin((2j+1)\theta)=\frac{\sin^2(J'\theta)}{\sin\theta},\qquad\sum_{J'\le J}\sin^2(J'\theta)=\frac{J}{2}+\frac{1}{4}-\frac{\sin((2J+1)\theta)}{4\sin\theta}\ge\frac{J+1}{4}.
```

So $1/(2J)\le\bar{\alpha}\le 2/J$ for reachable $d$, and $\bar{\alpha}=0$ otherwise. By completeness, $\varphi(u')\ge\Omega/(2J)$. Lemma 8 gives $\varphi(v)\ge\Omega/(16J)$, so for $w\sim\mu_v$ the digest $\mathsf{D}(v+w)$ is reachable with probability at least $1/32$. Try 64 values of $w$ and all $a$. A sample costs two evaluations of $\mathsf{D}$ and at most $2J-1$ of $\mathsf{M}$.

(d) Let $\mathsf{U}(d,w)$ be the least output of $\mathsf{M}(d,\mathsf{D}(w),\cdot)$ other than $\bot$. If it errs with probability at most $\Omega^2/32$, then Theorem 4(b) applies. Otherwise a random triple $(u,w,a)$ gives a wrong output with probability at least $\pi_0=2^{-\eta-5}\Omega^2$, and we use amplitude amplification. Requiring also that a fair bit be 1 makes the probability $\sin^2\theta\in[\pi_0/2,1/2]$, so that $\sin 2\theta\ge\sqrt{\pi_0}$. A number of steps that is uniform below $J_0\ge 1/\sqrt{\pi_0}$ then succeeds with probability $\frac{1}{2}-\frac{\sin 4J_0\theta}{4J_0\sin 2\theta}\ge\frac{1}{4}$. A step costs 8 evaluations. The attacker runs both attacks. ∎

### Digests that add up to a defect

One natural kind of advice is a correction, like the carry in a rounded sum. Let the digests, or *names*, lie in a finite abelian group $A$ of exponent $\varepsilon$, and fix a set $\mathcal{D}\subseteq A$ of allowed *defects*. A *record* $(d_1,d_2;d)$ is accepted exactly when $d_1+d_2-d\in\mathcal{D}$. It serves either as a union, which derives the name $d$ for the sum of two multisets, or as a *quotient*, which derives $d_1$ for a difference.

The trouble is that a union with one defect, undone by a quotient with another, moves the name and leaves the multiset as it was.

**Proposition 5(e) (explicit defects).** Suppose that $n\ge 2$, that honest unions are accepted, that derived names may be reused, and that no counter limits the number of merges. Let $e_0,\ldots,e_r\in\mathcal{D}$, and put $`y(S)=\sum_iS_i(\mathsf{D}(\{i\})-e_0)`$ for a multiset $S$. Let $S\ne S'$ have the same size, at most $n$, and let $y(S')-y(S)=\sum c_j(e_j-e_0)$ with known integers $`0\le c_j<\varepsilon`$. Then $n+2(r+1)\lceil\log\varepsilon\rceil$ accepted records give $S$ the name $\mathsf{D}(S')$.

*Proof.* Suppose that a singleton $`\{i\}\subseteq S`$ has been given the name $`\mathsf{D}(\{i\})+\delta`$. Unite it with itself and divide by the honestly named singleton, both with defect $e_0$, and the offset becomes $2\delta$. Or unite it with the honest singleton using $e_0$ and divide by the same using $e_j$, and the offset becomes $\delta+e_j-e_0$. So double-and-add reaches $\delta=y(S')-y(S)$, through multisets of size at most 2.

Let $`f_1,\ldots,f_{|S|-1}\in\mathcal{D}`$ be the honest defects of a chain of unions that builds $S'$, so that $\mathsf{D}(S')=y(S')+|S|e_0-\sum f_l$. A chain for $S$, with the same defects and one shifted singleton, gives the name $y(S)+|S|e_0-\sum f_l+\delta=\mathsf{D}(S')$. ∎

Let $A'$ be the subgroup generated by the $e_j-e_0$. Suppose that linear algebra in $A$ finds the $c_j$, as it does for vectors modulo an integer. Then the scheme is sound only if the exactly additive digest $(y\bmod A',|S|)$ is itself binding, and $y\bmod A'$ is $\log|A'|$ bits shorter than a name.

### Advice from an ideal proof

The attacks in Proposition 5(b) to (d) have a cost exponential in $\eta$, so they run out once the advice has a few times $\lambda$ bits. With a suitable oracle, that much advice really is enough against classical attackers. The following folklore construction idealizes a succinct argument of knowledge. Shown two multisets, the oracle $\mathsf{A}$ issues a short certificate for the digest of their sum, which anyone can check.

**Proposition 6 (joint advice, relative to an oracle).** Let $\mathsf{D}$ be a random function to $\ell$ bits, and let $r\ge 1$. For each key $\kappa=(d_1,d_2)$, let $`\pi_{\kappa}`$ be a random permutation of $\ell+r$ bits, which can be queried only forward. The advice comes from the oracle

```math
\mathsf{A}(S_1,S_2)=\pi_{\kappa}^{-1}(\mathsf{D}(S_1+S_2),0^r)\qquad\text{for }\kappa=(\mathsf{D}(S_1),\mathsf{D}(S_2)).
```

The merger $\mathsf{M}(d_1,d_2,a)$ outputs $d$ if $`\pi_{\kappa}(a)=(d,0^r)`$, and $\bot$ otherwise.

Let an attacker output any acyclic graph of accepted merges, starting from true digests of multisets. Let it make $T\le 2^{\ell}$ classical queries, counting one to $\mathsf{D}$ and one to $\pi$ for each vertex. The probability that some vertex differs from the digest of its true multiset, or that two multisets share a digest, is at most $9T^2/2^{\ell+1}+2T/2^r$. So $\ell=2\lambda+4$ and $\eta=3\lambda+6$ suffice at any capacity.

*Proof.* Sample the oracles lazily, and let each query to $\mathsf{A}$ also ask its three digests. Two of the at most $3T$ digests collide with probability at most $9T^2/2^{\ell+1}$. A forward query at an undefined point ends in $0^r$ with probability at most $2^{\ell}/(2^{\ell+r}-T)\le 2^{1-r}$. Outside these events, use induction on the graph. A merge has inputs $\mathsf{D}(S_1),\mathsf{D}(S_2)$ for the true multisets, and its accepted advice was defined by a query $`\mathsf{A}(S'_1,S'_2)`$ with the same key. So $`S'_i=S_i`$ and $d=\mathsf{D}(S_1+S_2)$. ∎

No instance of this oracle is known. Its use is to mark the limit of such lower bounds: against classical queries, no proof that holds for every oracle can force $\ell+\eta$ to grow with the capacity.

## F. Lattice hardness is necessary at large capacity

The exponential part of Theorem 4 is the search for a period. At larger capacity, that search becomes a lattice problem. The window is now so wide that a short period $`v^{*}`$ makes $`\langle v^{*},t\rangle`$ very nearly an integer for a typical sample $t$. Finding a short integer vector that does this for many samples at once is a shortest-vector problem. So an assumed solver for that problem would find collisions.

We draw the samples as in the quantum step of [Regev](https://doi.org/10.1145/1060590.1060603)'s reduction to LWE, and of the one by [Stehlé, Steinfeld, Tanaka and Xagawa](https://eprint.iacr.org/2009/285).

**Theorem 7 (collisions from a shortest-vector solver).** Let $\mathsf{D}$ be blind, $m=\ell+1\ge 64$ and $\gamma\ge 1$ rational. Let $M$ be an integer with $(M/2)\log(M/(\pi e))\ge m\log(9\gamma)+3$, and suppose that $`n\ge 2.23\,\gamma m\sqrt{mM}`$. Then $M$ evaluations, one call to a $\gamma$-approximate shortest-vector solver in dimension $m+M$, and $O(M^2\sqrt{\log M})$ classical evaluations find a collision with probability at least $1/5$. The rest of the attack takes time polynomial in $n$, $M$ and the bit length of $\gamma$.

For $\gamma=\ell^c$ with constant $c$, we can take $M=O(\ell)$ and $n=O(\gamma\ell^2)$.

*Proof.* Two vectors $u\ne u'$ in $`\{0,1\}^m`$ share a state. Put $`v^{*}=u'-u`$, $L=\lfloor n/m\rfloor$ and $\theta=\pi/(L+1)$. Let $\psi$ be the product of the sine windows $g$ of Theorem 4(d), moved to $`\{1,\ldots,L\}`$, and define $\varphi_1$ from it as in Proposition 5(b). If $x$ and $`x+v^{*}`$ are both in the support, then $x=u+w$ and $`x+v^{*}=u'+w`$ for a multiset $w$, and their digests agree. So

```math
\varphi_1(v^{*})\ge\cos^m\theta\ge 1-\frac{\pi^2m^3}{2n^2}\ge 1-\frac{1}{\gamma^2M}.
```

Put $r=\lceil\sqrt{m}\rceil$, $R=\sqrt{2}\gamma r$, $\sigma=\sqrt{\pi/M}$ and $e_0=\sigma/(4M)$. Let $K$ be least with $e^{-\pi\sigma^2K^2}\le e_0$, and let $p>n+KR$ be a power of 2. Draw Fourier samples $t_j=y_j/p$ for $j\le M$. A sample has $\mathbb{E}\cos(2\pi k\langle v,t\rangle)=\varphi_1(kv)$ whenever $\Vert v\Vert\le R$ and $k\le K$.

*The lattice has a short vector.* Give the solver the lattice of vectors

```math
\big(v/r,\ 2\gamma(\langle v,t_j\rangle+z_j)_{j\le M}\big),\qquad v\in\mathbb{Z}^m,\ z\in\mathbb{Z}^M.
```

Write $`\{t\}`$ for the distance from a real $t$ to the nearest integer. Since $`1-\cos 2\pi t\ge 8\{t\}^2`$, the sum of the $`\{\langle v^{*},t_j\rangle\}^2`$ has mean at most $1/(8\gamma^2)$. With probability $1/2$ it is at most $1/(4\gamma^2)$, and then the shortest vector has squared norm at most 2. The solver's output has squared norm at most $`2\gamma^2<4\gamma^2`$. So its $v$ is nonzero, with $\Vert v\Vert\le R$ and $`\sum_j\{\langle v,t_j\rangle\}^2\le 1/2`$.

*The solver's vector is useful.* It need not be $`v^{*}`$, so we show that some small multiple of it keeps the digest often enough. Call $v$ *dull* if $\varphi_1(kv)\le e_0$ for $1\le k\le K$. By Poisson summation,

```math
e^{-\pi\{t\}^2/\sigma^2}\le\sigma\sum_{k\in\mathbb{Z}}e^{-\pi\sigma^2k^2}\cos 2\pi kt.
```

Take $t=\langle v,t_j\rangle$ for a dull $v$. Since $`2\sum_{k\ge 1}e^{-\pi\sigma^2k^2}\le 1/\sigma`$ and $(K+i)^2\ge K^2+i^2$, the mean is at most $\sigma(1+2e_0/\sigma)=\sigma(1+1/(2M))$. By Markov's inequality, this $v$ has $`\sum_j\{\langle v,t_j\rangle\}^2\le 1/2`$ with probability at most $`e^{M/2}\sigma^Me^{1/2}<2(\pi e/M)^{M/2}`$.

The ball of radius $R$ holds at most $(2\pi e/m)^{m/2}(R+\sqrt{m}/2)^m\le(9\gamma)^m$ integer points, so the union bound is at most $1/4$. Hence, with probability at least $1/4$, the solver's $v$ is in the ball and not dull. For each $k\le K$ with $\psi(x)\psi(x+kv)$ not identically 0, draw $x$ from the product distribution proportional to it, and compare the digests of $x$ and $x+kv$. Try $\lceil 2/e_0\rceil$ times. The total weight is at most 1, so for some $k$ a draw collides with probability above $e_0$, and the attack succeeds with probability at least $(1-e^{-2})/4>1/5$. Since $K=O(\sqrt{M\log M})$ and $1/e_0=O(M^{1.5})$, the count of evaluations is as stated. ∎

A digest that is blind at one capacity is blind at any smaller one, so we may take the least $M$ and $n$. Let $\gamma$ be polynomial in $\ell$. If an efficient blind digest binds multisets against quantum attackers at such a capacity, then this approximation problem lies outside quantum polynomial time. For constant $\gamma$ that is no news: the problem is NP-hard under randomized reductions, and binding of a classically efficient digest without an oracle already puts NP outside quantum polynomial time. The theorem has content for $\gamma=\ell^c$ with $c>0$, where no NP-hardness is known, and relative to oracles.

It does not reach our capacity of 8,191. Even at $\gamma=1$, [it needs](../../code/sets/canonical-set-digests/toy_sampling.py) $n$ of about $2^{13.6}$ for $\ell=63$, and about $2^{17.3}$ for $\ell=256$.

### The lattice of periods

A lattice also appears in the digest itself, with no sampling at all. On multisets that have many copies of every element, any sum of short periods that keep the size is again a period. There, a blind digest is a function of an additive one, namely $x$ modulo a lattice.

**Theorem 8 (exact quotient).** Let $\mathsf{D}$ be blind and $n\ge m^2B$, and let $\Lambda$ be the lattice spanned by

```math
\mathcal{R}=\{u-u':u,u'\in\{0,\ldots,B\}^m,\ |u|=|u'|,\ \mathsf{St}(u)=\mathsf{St}(u')\}.
```

If all coordinates of $x$ and $x'$ are at least $mB$, $|x|\le n$ and $x'-x\in\Lambda$, then $\mathsf{D}(x)=\mathsf{D}(x')$. The vectors of one size in $`\{0,\ldots,B\}^m`$ meet at most $2^{\ell}$ cosets of $\Lambda$.

*Proof.* Since $\mathcal{R}=-\mathcal{R}$, we can write $x'-x=r_1+\ldots+r_k$ with $r_i\in\mathcal{R}$. We walk from $x$ to $x'$ by these steps, and must order them so that no element runs out. They lie in the sum-zero space, of dimension $m-1$, and $`\Vert r_i\Vert_{\infty}\le B`$. The Steinitz lemma, in the form of [Grinberg and Sevastyanov](https://doi.org/10.1007/bf01086559), gives an order in which the walk stays within $(m-1)B$ of the segment from $x$ to $x'$, in that norm.

So every point of the walk has coordinates at least $B$. If the next step is $u-u'$, then the point is $u'+w$ for a multiset $w$, and moving to $u+w$ keeps the size and the digest. The last claim holds because equal states give equal cosets. ∎

The theorem gives no bound on the digest's length. Counting forces $\Lambda\ne 0$ only if the vectors of some size outnumber the states. At $n=8191$ the condition $n\ge m^2B$ [allows](../../code/sets/canonical-set-digests/exact_truncation.py) at most $2^{100}$ of them, at $m=45$ and $B=4$, and a 256-bit state needs $n$ of about $2^{15.6}$.

The theorem is related to the lattice walks of [Diaconis, Eisenbud and Sturmfels](https://doi.org/10.1007/978-1-4612-4108-9_8), and to [Li, Nguyen and Woodruff](https://doi.org/10.1145/2591796.2591812)'s reduction of turnstile streaming algorithms to linear sketches.

## G. Public-key encryption from a collapsing digest

Someone who knows only the state of $u$ can run the two-branch sampler, because $\mathsf{U}$ supplies $\mathsf{D}(u+w)$. Someone who knows $u$ itself can score the samples. So take $\mathsf{St}(u)$ as a public key, and let a sender hide one bit in the relative sign of the two branches.

An eavesdropper that detects the sign could also turn one branch into the other, which comes close to finding a collision. Here we follow [Hhan, Morimae and Yamakawa](https://eprint.iacr.org/2022/1375), who build public-key encryption, with quantum ciphertexts, on the fact that detecting interference between two quantum states is as hard as swapping them. That fact is due to [Aaronson, Atia and Susskind](https://arxiv.org/abs/2009.07450). In the classical setting, [Alamati, Montgomery, Patranabis and Roy](https://eprint.iacr.org/2019/108) show how much follows from giving a symmetric primitive a homomorphism.

**Collapsing.** The proof needs more than binding. A digest is *collapsing*, in the sense of [Unruh](https://eprint.iacr.org/2015/361), if efficient attackers cannot tell a measurement of the digest from a measurement of its input. An attacker prepares a quantum state with a register that holds multisets of size at most $n$. The challenger measures $\mathsf{D}$ of that register, and then either measures the register itself or does not. Write $`\varepsilon_{col}`$ for the advantage in telling which, and $`\varepsilon_{cr}`$ for the probability of finding a collision. An advantage, here and for encryption, is the difference between the probabilities of outputting 1 in the two cases. Then $`\varepsilon_{cr}\le 2\varepsilon_{col}`$, since an attacker with a collision can prepare $(|x\rangle+|x'\rangle)/\sqrt{2}$ and test for it.

**The scheme.** Let $\mathsf{D}$ be blind, with $\mathsf{D}$, $\mathsf{St}$ and $\mathsf{U}$ efficient. Take $mL\le n$ and the product windows of Theorem 4(d), which then need no cutting. Their overlap is $\Omega=\cos^m(\pi/(2L+2))$. Put $c=\lceil 8\lambda\ln 2/\Omega^2\rceil$.

- The secret key is $`u\in\{0,1\}^m`$, and the public key is $h=\mathsf{St}(u)$.
- To encrypt a bit $\nu$, prepare $c$ copies of $(|0\rangle|A_0\rangle+(-1)^{\nu}|1\rangle|A_1\rangle)/\sqrt{2}$, where $|A_0\rangle=\sum\psi_0(x)|x,\mathsf{D}(x)\rangle$ and $|A_1\rangle=\sum\psi_1(w)|w,\mathsf{U}(h,w)\rangle$. Measure each as in Lemma 8, with $p$ the least power of 2 above $L$, and send the classical pairs $(y,\beta)$.
- To decrypt, take the sign of the total score of $u$.

An *indexed* variant encrypts to a position $i\le m$ and a bit $e$ as well as to $h$. Its windows and its score omit coordinate $i$, and its first branch holds the digest $`\mathsf{D}(x+e\mathbf{1}_i)`$. The aim is that $u$ decrypts only if $u_i=e$. This is *hash encryption* with a quantum encryptor. From the classical form, [Döttling, Garg, Hajiabadi and Masny](https://eprint.iacr.org/2017/978) build identity-based encryption.

Attackers here are unitary circuits that can be inverted, and are fixed before the oracle and the setup are drawn. In Theorem 9, $`\varepsilon_{col}`$ is the largest advantage of the collapsing attackers that the proof builds. Each runs the encryption attacker and its inverse at most once, and does the work of one key generation, $c$ encryptions and a few evaluations of $\mathsf{D}$.

**Theorem 9 (encryption).** (a) With $u$ uniform and $m=\ell+2\lambda$, the scheme is public-key encryption with error $2^{-\lambda}$, and an attacker's advantage is at most $`c\sqrt{3\varepsilon_{col}+2^{-2\lambda}}`$. Only encryption is quantum.

(b) The indexed variant decrypts with error $2^{-\lambda}$ if $u_i=e$. If $u_i\ne e$, then the advantage is at most $`2c\,\varepsilon_{col}`$, even for $u$ chosen and named by the attacker.

If $n\ge 1.4m^{1.5}$ and $m\ge 64$, then $L=\lfloor n/m\rfloor$ gives $\Omega\ge 1/2$, and so $c=O(\lambda)$.

The game is against chosen plaintexts, with one challenge bit. For $k$ bits or ciphertexts, replace $c$ by $kc$, in the bounds and in the work of the collapsing attackers. In (b) the attacker may choose $u$, $i$ and $e$ after seeing the setup, where the game of Döttling et al. fixes the input before the key.

*Proof.* As in Lemma 8, but without the appended sizes, the score has mean $(-1)^{\nu}(\Omega'+\varphi')/2$ for some $\Omega'\ge\Omega$ and $\varphi'\ge 0$. Here the shift by $u$ does not wrap around, and all amplitudes are nonnegative. Hoeffding's inequality gives the error $e^{-c\Omega^2/8}$. Encryption is public, so a hybrid argument over the copies leaves one copy to analyze, at a factor $c$.

(a) Draw the position of the copy and the other copies' classical pairs first, and let $r$ be these with $h$. It depends on $u$ only through $h$. Purify the copy's measurement and the attacker into a unitary $V_r$, which does not touch the copy's digest register. Let $O=V_r^{\dagger}ZV_r$, where $Z$ is the Pauli observable on the output qubit. The advantage is $`\Delta=|\mathbb{E}\,\mathrm{Re}\langle 1,A_1|O|0,A_0\rangle|`$, so $O$ carries part of the first branch onto the second.

Let $\Pi_u$ project on the basis vectors $(1,w,z)$ with $w$ in the support of $\psi_1$ and $\mathsf{D}(u+w)=z$. It fixes $|1,A_1\rangle$, so it accepts $O|0,A_0\rangle$ with probability at least $\Delta^2$. Measuring the digest before applying $O$ changes nothing, and measuring $x$ as well changes this probability by at most $`\varepsilon_{col}`$. Now measure $w$ at the end. On acceptance, $\mathsf{D}(x)=\mathsf{D}(u+w)$. By blindness $\mathsf{D}(u+w)=\mathsf{U}(h,w)$ in the definition of $\Pi_u$, so the pair $(x,w)$ depends on $u$ only through $h$. Then $x-w=u$ has probability at most $2^{\ell-m}$, and otherwise we have a collision. Hence $`\Delta^2\le\varepsilon_{col}+\varepsilon_{cr}+2^{-2\lambda}`$.

(b) Given $u$ with $u_i\ne e$, the map $`(0,x)\mapsto x+e\mathbf{1}_i`$, $(1,w)\mapsto u+w$ is injective, since coordinate $i$ tells the branch. Under it the copy has the form $\sum_X\pm\alpha(X)|X,\mathsf{D}(X)\rangle$. Once $X$ is measured, this does not depend on $\nu$, and measuring costs $`\varepsilon_{col}`$ for each value of $\nu$.

For the bound on $\Omega$, $L+1\ge n/m\ge 1.4\sqrt{m}$ gives $`\ln(1/\Omega)\le\frac{m}{2}\tan^2\frac{\pi}{2.8\sqrt{m}}<\ln 2`$. ∎

With $m=\ell+2\lambda$ and $\Omega\ge 1/2$, the same windows in Theorem 4(a) find a collision from $O(m)$ evaluations and unlimited computation. So collapsing must be a computational premise, and no oracle supplies it against attackers that pay only for queries.

An efficient, binding blind digest of that capacity either gives public-key encryption or is binding without being collapsing. Hhan, Morimae and Yamakawa prove an alternative of the same kind: a one-way group action gives either encryption that is secure against uniform attackers, or one-shot signatures for infinitely many security parameters (their Corollary 4.23).

A digest that binds without collapsing would be remarkable too. [Zhandry](https://eprint.iacr.org/2017/1080) turns such a hash into quantum lightning, a strong form of quantum money, for infinitely many security parameters, and [Dall'Agnol and Spooner](https://eprint.iacr.org/2022/786) prove a related result for commitments. For hashes in general binding does not imply collapsing: [Shmueli and Zhandry](https://eprint.iacr.org/2025/486) separate the two relative to a classical oracle, and in the standard model from subexponential obfuscation and LWE. We do not know whether it does for blind digests, so the theorem gives no encryption from binding or one-wayness alone.

## H. The figures

We take $n=8191$ elements of 255 bits, our [working capacity for one proof](../../conventions.md), so that a link has $k=\log\binom{2^{255}}{n}>1{,}994{,}031$. Each subsection uses the symbols of its theorem, and all the lower bounds are against attackers with unlimited computation.

Parameters come from grid searches, so the entries need not be the best that the theorems allow. [One script](../../code/sets/canonical-set-digests/call_floors.py) runs the searches for Theorems 1 to 3 in double precision, and checks (HC) with 120-bit interval arithmetic at every point used. It evaluates the recursion for $v(i,j)$ on a grid, rounded against the attacker. That bounds $v$ from below, because the bracket is monotone in $v(i+1,\cdot)$.

### Links (Theorem 1)

Theorem 1(a) bounds the calls that a checker needs for a given error per attempt, even if it sends fresh challenges. We take $t=1/(100q_V)$ and a negligible completeness error. An attempt then makes about $10^4q_VN$ queries at error $2^{-128}$, so these figures concern a claimed error that does not grow with the attacker's queries. The third row has the lengths of [our larger security profile](../../conventions.md#security-bounds), P2.

| Digest, input and answer bits $(\ell,b,\sigma)$ | Error | Calls, if that is the total error | Calls, if that is the round-by-round error |
| --- | --- | --- | --- |
| 256, 768, 256 | $2^{-128}$ | 28 | 27 |
| 256, 896, 512 | $2^{-128}$ | 27 | 26 |
| 384, 1,152, 384 | $2^{-256}$ | 49 | 48 |

The last column allows up to 48 rounds, and so 48 times the error in all. With one call fewer than that column shows, [we compute](../../code/sets/canonical-set-digests/failure_bounds.py) that an attempt succeeds with probability above $2^{-122.4}$, $2^{-122}$ and $2^{-249.2}$ respectively. A scheme's claimed error may also have a term for hash collisions, the squared number of queries over $2^{\sigma}$. That term is negligible here if $N,q_P\le 2^{40}$ and $q_V\le 64$.

Theorem 1(b) treats a deterministic checker against an attacker that retries. Take the first row's lengths, $q_P\le 2N$, $q_V\le 64$ and $\gamma\le 10^{-4}$. To keep the success of $2^{127}$ queries below $1/2$, the checker needs 24, 23 and 22 calls at $N=2^{13}$, $2^{18}$ and $2^{24}$. The parameters are $t=1/(1024z)$, $j_0=100$, $a=0.2$, $x=1.6$, $m=2631$ and $\zeta_m=0.1$, with the other $\zeta_i\propto 1/A_i$.

Narrower classes of schemes have higher bounds. Suppose that honest links always pass, and that an attacker can retry the challenge with many nonces and no proof of work. A checker that samples one uniform call from each of several fixed, disjoint groups then needs 37 calls (Theorem 5 of [the page on coupled short tags](coupled-short-tags.md)). In a hash graph with an independent oracle at each node, any checker needs 127 with two children per 512-bit call, or 51 with six per 768-bit call (Theorem 3 of [the bounds for hash graphs](../recursion/foreign-object-absorption.md)).

The same two pages give constructions. With a random, non-explicit encoding, the first links an honest 128-bit digest in 66 calls, or a 256-bit one that binds chosen sets in 72. The second links the honest root of an explicit ternary tree, with 256-bit nodes, in 243 (its Proposition 3).

### Unions (Theorem 2)

The table gives Theorem 2's lower bound on $q$, against $T=2^{127}$ queries that succeed with probability $1/2$. Unless a row says otherwise, $\ell=\sigma=256$, $b=768$, $q_P\le 2N$, $q_V\le 64$ and $\gamma\le 10^{-4}$. An entry also covers every smaller $N$.

| $\log_2N$ | 13 | 15 | 17 | 18 | 20 | 22 | 24 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 32-byte digest | 55 | 54 | 52 | 52 | 49 | 47 | 46 |
| Costlier prover: $q_P\le\max(2N,2^{24})$ | 52 | 51 | 49 | 49 | 49 | 47 | 46 |
| BLAKE3's widths, with counter and flags: $b=896$, $\sigma=512$ | 53 | 52 | 49 | 49 | 47 | 45 | 41 |
| P2's lengths: $\ell=\sigma=384$, $b=1152$ | 49 | 48 | 46 | 45 | 41 | 39 | 34 |
| 1 kB digest: $\ell=8192$ | 47 | 44 | 41 | 39 | 32 | 27 | 22 |
| 112-bit security: $T=2^{111}$ | 48 | 46 | 44 | 43 | 41 | 40 | none |

The row for P2 keeps the same $T$, since a classical attack below $2^{128}$ queries violates that profile too. "None" means that the search finds no parameters with $\beta\le 1/2$. Smaller sets get smaller bounds: at $N=2^{13}$, the 55 becomes 50 for $n=4096$ and 27 for $n=2048$.

Success $1/2$ at $2^{127}$ queries refutes a claimed error of $T/2^{128}$, and beats a birthday search on 256 bits, which succeeds with probability 0.12. But a scheme may claim $T/2^{128}+T^2/2^{256}$, which is $3/4$ at our $T$. The first row's entries at $N=2^{13}$, $2^{17}$ and $2^{20}$ refute that too, since their attacks [fail with probability](../../code/sets/canonical-set-digests/failure_bounds.py) at most 0.13, 0.17 and 0.11. So against such a claim, the table gives more than 50 calls only for $N\le 2^{17}$.

The game has one union per check, and takes all three digests as correctly computed outside the circuit. When the check runs inside a proof, $q_P$ must pay for that surrounding proof's commitments, transcript hashing and grinding, because each retry repeats them. The bound itself is on the digests' calls that the checker repeats, in the worst case. If the surrounding proof would make some of those calls anyway, they still count toward it.

*Sketch: a carried claim.* Suppose that the union's digest is only a claim that is carried forward, and is decided later by at most $N$ calls that depend on $G$ alone. The attacker can no longer lie about the union, but it can still lie about either part. The same argument then gives the bound $q_1+q_2+2$.

For the search we take $t=1/(1024z_i)$, $j_0=100$, $a\in[0.2,0.5]$ and $x\in[1.4,1.8]$, with $\zeta_m=0.2$ and the other $\zeta_i\propto A_i^{-1/2}$. A geometric variable of mean $\mu$ is the integer part of an exponential one of mean below $\mu+1/2$. So we bound $\tau$ by the exact tail of a sum of exponentials with means $\zeta_i+10^{-9}$, as $K>10^9$. [A recomputation](../../code/sets/canonical-set-digests/failure_bounds.py) of every entry with exact tails bounds the attack's failure by 0.44. The first row's other parameters, rounded, are these.

| $\log_2N$ | 13 | 15 | 17 | 18 | 20 | 22 | 24 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| $\log(1/\beta)$ | 3.516 | 2.828 | 2.250 | 2.109 | 1.625 | 1.313 | 1.188 |
| $\theta$; $\xi$ | .1319; .29 | .1504; .30 | .1718; .32 | .1782; .32 | .2055; .33 | .2296; .33 | .2414; .34 |
| $rN/T$; $g$ | 1/4; .197 | 1/8; .246 | 1/8; .239 | 1/4; .294 | 1/4; .197 | 1/4; .181 | 1/2; .363 |
| $k_1$; $k_3$, in kbit | 22.8; 38.5 | 19.9; 32.8 | 17.4; 27.9 | 16.7; 26.7 | 14.4; 22.3 | 12.7; 19.3 | 12.0; 18.1 |
| $q_1,q_2,q_3$ | 17, 17, 18 | 17, 16, 18 | 16, 16, 17 | 16, 16, 17 | 15, 15, 16 | 14, 14, 16 | 14, 14, 15 |

### Advice (Theorem 3)

We split $T=2^{125}$ queries equally among the copies, the closures and the retries, and take $z=2N+q$ and $\alpha/\beta=0.35$. For $\gamma\le 0.08$, the ratio of $T$ to the success probability is then below $2^{128}$. The first four rows give the longest advice $\mu$, in bits, that the theorem excludes, and the last two give parameters.

| $\log_2N$ | 13 | 15 | 17 | 18 | 20 | 22 | 24 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| $\ell\le 8192$, $q=64$ | 1,097 | 876 | 760 | 656 | 549 | 445 | 435 |
| $\ell\le 384$, $q=64$ | 1,199 | 975 | 760 | 753 | 643 | 537 | 435 |
| $\ell=256$, $q=2^{10}$ | 1,149 | 934 | 728 | 720 | 614 | 513 | 415 |
| $\ell=256$, $q=2^{16}$ | 1,077 | 874 | 680 | 672 | 572 | 477 | 385 |
| $k$, in kbit | 26.1 | 22.4 | 19.5 | 18.3 | 16.2 | 14.5 | 13.1 |
| $J$; $a$ for the first row | 10; 104.13 | 8; 102.15 | 7; 100.17 | 6; 99.19 | 5; 97.22 | 4; 95.24 | 4; 93.26 |

In the second to fourth rows, the entries at $N=2^{18}$ and $2^{20}$ meet condition (iii) with under half a bit to spare.

### Blind digests (Theorem 4 and Proposition 5)

Here [we compute](../../code/sets/canonical-set-digests/blind_digests.py) with windows that suit a limit on the total size better than sines do. They are products, cut at the capacity, and the factor of $\psi_1$ is the ground state of a discrete Laplacian with a linear potential. By Cantelli's inequality, the cut keeps half the overlap if the mean of $|w+u|$ plus one standard deviation is at most $n$. The candidates $Y$ are all the rearrangements of one vector.

The table gives the longest state that each result excludes. It counts evaluations only, and the search that follows them takes exponential time.

| Attack, with unlimited computation | Evaluations | Longest excluded state, in bytes |
| --- | --- | --- |
| Collision, Theorem 4(a) | $2^{128}$ | 335 |
| The same, with $2^{128}$ queries at $N=2^{13}$ | $2^{114}$ | 321 |
| The same, with fewer evaluations | $2^{64}$ | 251 |
| Collision for a merge with error up to about $2^{-113}$, Theorem 4(b) | $2^{128}$ | 333 |
| Colliding sets for a cancellative digest, Theorem 4(c) | $2^{128}$ | 295 |
| Collision with sine windows, Theorem 4(d) | $2^{128}$ | 254 |
| Collision with 0, 16, 32, 48 bits of advice, Proposition 5(b) | $2^{127}$ | 256, 227, 187, 117 |
| False merge with 16, 32, 48, 64, 72 bits of advice, Proposition 5(c) | $2^{126}$ | 302, 270, 226, 151, 39 |

The first row has $m=1483$ and $\Omega=2^{-55.96}$, and its candidates have 390, 591, 390 and 112 coordinates equal to 0, 1, 2 and 3. At these lengths the proof of Theorem 4(a) gives success above 0.57. [Computed exactly](../../code/sets/canonical-set-digests/exact_truncation.py), the cut keeps about 0.85 of the overlap, and the first two rows cost $2^{126.24}$ and $2^{110.94}$ evaluations. So cost over success stays below $2^{128}$, in evaluations and in queries respectively. The same holds in the other rows for Theorem 4, against their count of evaluations. For Proposition 5, where (b) succeeds with probability $1/2$ and (c) with $1/4$, cost over success is at most $2^{128}$.

The count depends steeply on the length. For 32 bytes, about $2^{14.61}$ evaluations are enough, after which our attack searches a set of at least $2^{259}$ candidates. Again with unlimited computation, 128 bytes take $2^{22.62}$ evaluations, while for 1,024 bytes the count is $2^{2374}$ and excludes nothing. A larger capacity allows wider windows, and against the same attacker the 335 bytes become 1,355 at $n=2^{16}$ and 8,721 at $n=2^{20}$.

Proposition 5(d) tolerates more advice. Take a merger of 32-byte digests that is complete on multisets, with up to 238 bits of advice. Then $2^{126}$ evaluations and unlimited computation give a wrong output or a collision with probability $1/4$, using $\Omega=2^{-1.05}$.

Proposition 5(c) also applies to a digest that is defined only on sets. With no advice $\bar{\alpha}=1$, so 32 replaces its constant 128. Take product windows on sets, in which each element is present independently. With $m=19250$, $s=54$ and densities 0.415 and 0.41219, [they exclude](../../code/sets/canonical-set-digests/blind_digests.py) 66 bytes, again at $2^{126}$ evaluations with unlimited computation. But the false merge that they find may be of two overlapping sets.

### Encryption (Theorem 9)

Theorem 9 is an implication rather than a usable scheme. At $\ell=256$ and $\lambda=128$ it has $m=512$, $L=15$, $p=16$ and $\Omega^{-2}=2^{7.13}$. [A ciphertext](../../code/sets/canonical-set-digests/exact_truncation.py) is $c\approx 10^5$ samples of 2,049 bits, or about 25 MB per plaintext bit, and the bound on the advantage is about $`2^{17.4}\sqrt{\varepsilon_{col}}`$. That bound is for one bit, says nothing unless $`\varepsilon_{col}<2^{-34.8}`$, and never falls below $c2^{-\lambda}=2^{-111.4}$. Encrypting a 256-bit key takes 6.5 GB and multiplies the bound by $2^8$.

One ciphertext takes $c=2^{16.6}$ evaluations. That is more than the $2^{14.61}$ above, with which unlimited computation finds a collision with probability at least $1/4$. So here too collapsing can hold only against bounded computation. At $\ell=8192$, [reaching $\Omega\ge 1/2$](../../code/sets/canonical-set-digests/blind_digests.py) needs $n$ of about $2^{20}$.

### Lean and small cases

[Two Lean files](../../lean/sets/canonical-set-digests) prove two algebraic results of this page. The first proves Theorem 8, with its Steinitz lemma (`sSteinitz_full`, `slice_cosets`). The second proves Proposition 5(e) (`rename`).

[The scripts](../../code/sets/canonical-set-digests) also check Lemmas 4 and 5 by exact enumeration of small cases, the mean score in Lemma 8 on small state vectors, and the bounds on $\bar{\alpha}$ in Proposition 5(c) for $\eta\le 10$.

## I. Related work and open problems

**Sharper bounds.** [The lower bounds for openings, signatures and unions](../signing/opening-signature-floors.md) refine the attacks of Sections C and D. Theorem 6 there raises the first row of Section H's table for unions to 60, 58, 56, 55, 53, 52 and 49. Those bounds hold even if the checker is given the sizes of the sets, and also against a claimed error of $T/2^{128}+T^2/2^{256}$. Theorem 7 and Corollary 8 there replace our naming hypothesis by a charge of 1.08 bits per call, which covers every adaptive merger with $O((\lambda/\log N)^2)$ calls. For 64 calls, a state of 1 kB, $z=2N+q$ and $\gamma\le 0.003$, Theorem 7 still excludes 833 bits of advice at $N=2^{17}$.

**Related work.** The closest relatives of Sections E and F are quantum barriers for exact group structure. [Armknecht, Gagliardoni, Katzenbeisser and Peter](https://eprint.iacr.org/2014/029) prove one for encryption that is homomorphic over an abelian group, and [Alamati, Montgomery and Patranabis](https://eprint.iacr.org/2019/608) for exactly homomorphic one-way functions and weak PRFs. A blind digest need have no group, and merges only up to a capacity, which is why we need windows.

Whether additive lattice hashes are collapsing is studied by [Poremba](https://eprint.iacr.org/2022/295), by [Liu, Montgomery and Zhandry](https://eprint.iacr.org/2022/1620) and by [Bartusek, Khurana and Poremba](https://eprint.iacr.org/2023/370). [Li, Li, Li and Liu](https://eprint.iacr.org/2024/830) give barriers to quantum public-key encryption from a random oracle. For set commitments that grow by insertion, [Bonneau, Chen, Christ and Karantaidou](https://eprint.iacr.org/2025/234) bound how often membership proofs must change.

**A better constant.** We conjecture that the windows and candidates of Section H lower the constant 0.89 in Theorem 4(d) to

```math
\frac{4a^3}{27}\cdot\frac{e^2}{2\pi}\cdot\frac{\log e}{(1.5\log e)^3}\approx 0.32,
```

where $-a\approx-2.338$ is the first zero of the Airy function. This is the value in the continuous limit. There, an Airy window minimizes the squared gradient at a given mean. Gaussian candidates of variance $e^2/(2\pi)$ minimize the variance over the cube of the entropy, which is then $1.5\log e$ bits per coordinate. At $n=8191$, the first row of the table for blind digests already corresponds to a constant of 0.39.

**Open problems.**

- Can the bound for links be raised when $N$ is within a small factor of $k/b$? An attacker that opens about $k/b$ of the $N$ points at random covers $q$ checked points with probability about $(k/(bN))^q$. That suggests a bound of about $128/\log(bN/k)$ calls per attempt.
- In the union game of Section A, where the attacker's two sets must be disjoint, does a 32-byte digest need more than 50 calls of 768 bits for every $N$ up to $2^{24}$? Do the bounds for unions extend to checkers that send fresh challenges, or keep secret randomness?
- Our bounds on advice appear to lie far below what known hash-based schemes send. Can the gap be closed, and must the bound on advice in Corollary 3 weaken as $N$ grows?
- Suppose that the advice of Section D is computed from $V$ and the run of $\mathsf{St}$, with no further call. Does it then act only as a longer state, so that Corollary 3's much larger bound on $\ell$ applies to state and advice together?
- Is the construction of Proposition 6 sound against quantum queries?
- How many evaluations does a collision take for blind digests above 335 bytes?
- How long must a blind digest be if its binding is computational? For sums in explicit groups, the list merging behind Theorem 2a of [the barriers for value commitments](../commitments/value-commitment-barriers.md) bounds the size of the group. We have no bound outside that case.
