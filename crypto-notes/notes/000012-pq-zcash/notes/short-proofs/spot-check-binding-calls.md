# How many hash calls must be checked to bind a long string

In [Tachyon](../../01-tachyon.md), an *aggregator* merges the proofs of many wallets. As part of that job it must prove that each wallet fixed a long public string $u$ before learning a challenge. Ragu, Tachyon's proof system, does this with a curve point. The plain way with hashes is to derive the challenge from a hash of $u$, and to prove every call of that hash in a circuit. For a string of $2^{21}$ bits, or 262 kB, that is 4,096 calls.

But a hash call is far cheaper to make than to prove. So let the wallet make many more calls than it needs to, and let the aggregator commit to all the answers and prove only a few, picked at random afterwards. How few can that be?

We bound this number from above and below, modeling each call as a classical random oracle with 768-bit inputs and treating everything except the checked calls as free. Our setting is the string above, a wallet making fewer than $2^{24}$ calls, and an aggregator doing no proof of work. We permit an error of $2^{-128}$ per query that the attacker makes and per attempt to pass the checks. If the attacker has unlimited computation, any scheme in our model must then check at least 18 calls. Schemes that split the calls into groups and check one independent uniform call per group need at least 39. We exhibit a scheme of this kind with 65 checks. It establishes existence only, because the public random maps it uses are much too large to store or evaluate. The theorems are proved on paper. Lean proves their cores, and it proves that, for almost all choices of those maps, the scheme with 65 checks binds to lists of strings a deterministic attacker that commits at fixed times and never sees a wallet's challenge. The count of 39 comes from evaluating a theorem in floating point.

## The construction

Spot checks do little for an ordinary hash chain. A cheater swaps the first block of $u$ and leaves every recorded answer as it was. One call in 4,096 is now wrong, and a few random checks will rarely find it.

So make the input of *every* call depend on all of $u$, through a public random map. Changing $u$ then changes all the inputs, and nearly all the old answers become wrong. Of course the cheater can recompute the answers, so these must be bound in their turn. We make progress by cutting them short. A call reads 768 bits, of which an attacker with $2^{128}$ queries can leave about 128 open by asking many inputs in advance. Having made the call therefore ties down about 640 bits of the string, while a 10-bit answer adds only 10 bits to what remains to be bound.

A group of such calls, which we name a *stratum*, could thus trade a long string for a much shorter one. The next stratum reads $u$ and all the earlier answers, and so on, until what remains fits in the input of one last call. That call's answer is the wallet's challenge. The aggregator checks the last call and one random call in each stratum.

By that count, two strata would do for $2^{21}$ bits. But a stratum gets only one check, and a cheater who makes a tenth of its calls right passes that check one time in ten. So we let the strata shrink slowly, with many of them at each scale, and the cheater's probabilities multiply. If a string was still not tied down at the last call, then some run of strata, a *window*, has too few right calls, and the string is very unlikely to pass there. This is the *window cascade* of Section D.

## The attack

All our lower bounds come from one attack, which uses unlimited computation and pays only for its queries and attempts. The attacker runs the wallet's algorithm, really making only a few of the calls and inventing the other answers. It *keeps* those few. The last call is among them, so it learns the challenge. The kept inputs hold too few bits to determine $u$, so the attacker can now draw a new string, and new answers for all the other calls, that lead to the same kept inputs.

One might expect all those other calls to be wrong. But the constraint on all of them together is at most 768 bits per kept call, and an answer that is barely constrained can almost always be taken from the real oracle. A small group of calls can be kept whole, and a very large one dilutes the constraint until most of it comes out right. Whatever sizes the scheme picks, its checks are worth only a few bits each on average.

## What we find

Each count in the table is of checked calls, including the last one. In parentheses are the figures for an aggregator that does 44 bits of proof of work, known as *grinding*, on every batch of wallets as well. That work totals some 60 core-hours at [12 ns per hash](../../code/short-proofs/multiplicity-code-binding/times.out), so it pays only in very large batches (Section F).

| Length of $u$ in bits | $2^{16}$ | $2^{17}$ | $2^{19}$ | $2^{21}$ | $2^{23}$ |
|-|-|-|-|-|-|
| Rehashing $u$, at 512 bits per call | 128 | 256 | 1,024 | 4,096 | 16,384 |
| The cascade | 45 (34) | 49 (37) | 58 (42) | 65 (47) | 73 (52) |
| Lower bound, independent checks | 26 (19) | 28 (21) | 33 (25) | 39 (29) | 45 (33) |
| Lower bound, checks correlated in any way | 17 (14) | 17 (14) | 18 (15) | 18 (15) | 18 (15) |

The lower bounds cover wallets that make fewer than $2^{24}$ calls, or $2^{43}$ with grinding. We compute [the lower bounds](../../code/short-proofs/spot-check-binding-calls/floors.py) in floating point. The cascade's counts belong to [shapes found by search](../../code/short-proofs/spot-check-binding-calls/shapes.txt), and Lean proves that each shape meets the condition that our theorem needs (Section F). The two middle rows grow with the logarithm of the length, and Section E proves that asymptotically, in a range of parameters, this is the true order of growth for independent checks. For very long strings, the correlated checks along the paths of a tree should do better, as Section G sketches.

The cascade binds the wallet to a list of strings, at most 32 per query in all, and the lower bounds hold even if $2^{40}$ per query are allowed. It hides nothing, and our proof gives no efficient extractor. [The page on coupled short tags](../sets/coupled-short-tags.md) ends the same construction differently, so that with more calls it binds to a single string, even against quantum queries.

Explicit schemes are still well above the cascade. Near $2^{19}$ bits and with 44 bits of grinding, [schemes built on Reed–Solomon and multiplicity codes](multiplicity-code-binding.md) check 108 to 175 calls, against 42. And even with free maps the cascade would pay for its unchecked calls, which the wallet and the aggregator both compute outside the circuit. Without grinding there are about 152,000 of these at $2^{21}$ bits and 702,000 at $2^{23}$. We estimate that at these lengths they take time of the same order as proving the checked calls.

The lower bounds are about binding, and do not bound whole proofs. They assume that each call has its own oracle, and that the positions to check are not read from the wallet's earlier answers.

## A. Model and games

Calls have $B$-bit inputs, and the string has $M$ bits. The attacker makes at most $2^q$ queries, where $`q<B`$, and we write $C=B-q$. The tables use $B=768$, $q=128$ and $C=640$. Logarithms are to base 2 unless written $\ln$, $x^{+}=\max(x,0)$, and $\mathrm{e}$ is Euler's number.

### Schemes

A scheme has a *producer*, which is the wallet, and a *checker*, which is the aggregator's proof. The producer makes $p$ calls in a fixed order. The call with *label* $i$ goes to its own uniformly random function $G_i$, from $B$-bit strings to $w_i$-bit strings.

A *transcript* is any tuple $\tau=(u,r,y_1,\ldots,y_p)$, made of a string $`u\in\{0,1\}^M`$, the producer's randomness $r$ from a finite set, and claimed answers $`y_i\in\{0,1\}^{w_i}`$. Fixed functions give the calls' inputs, or *points*,

```math
x_i=x_i(u,r,y_1,\ldots,y_{i-1})\in\{0,1\}^B,
```

so every input bit that depends on data counts in $B$. Call $i$ is *right* if $y_i=G_i(x_i)$, and the honest producer makes every call right. The last point $\beta=x_p$ is the short string that should fix $u$. Its answer $y_p$ is the *wallet challenge*, which the surrounding proof system uses.

The aggregator commits to a batch of transcripts and then draws one *batch challenge* $c$, independent of the oracles and of all earlier events. This selects a set $`\mathcal{J}(c)\subseteq\{1,\ldots,p-1\}`$ of at most $v-1$ labels. For each transcript the checker tests the calls in $`\mathcal{J}(c)\cup\{p\}`$, and it accepts whenever they are all right. Perfect completeness forces that on a checker that asks only these points, because such a transcript is honest for some oracle with the same answers there. The cost is $v$, the number of *checked calls*. The commitment, the batch challenge, reading $\tau$ and every relation that involves no oracle are free.

Our checkers are all *oblivious*, meaning that $\mathcal{J}$ depends on $c$ alone. A checker has *independent checks* if there are $v-1$ disjoint sets of labels, the *strata*, of sizes $n_s$, and $\mathcal{J}(c)$ takes one uniform label from each, independently. A transcript's *pass probability* $\mathrm{pp}(\tau)$ is the probability over $c$ that all its calls in $\mathcal{J}(c)$ are right.

### The binding game

We want to say that by the time the attacker sees a wallet challenge, its string is already one of a few. The attacker is randomized, has unlimited time and queries the oracles. Its *log* is the sequence of points and answers. It makes up to $N$ *attempts*: in each it commits to a *batch*, a finite set of transcripts, and is then shown a fresh batch challenge. The first time a transcript is committed, the game asks its $\beta$, logs it and charges one query. The attacker is not told the verdicts, though it may ask the checked points itself.

A *list rule* assigns a set $`\mathrm{List}(\beta)\subseteq\{0,1\}^M`$ to each $\beta$ when it is first asked of $G_p$. The set is a function of $\beta$ and the log before the answer. The rule may depend on the attacker's code, but not on its private randomness. The attacker *wins* if, for some batch, the checker accepts every member and some member has $u\notin\mathrm{List}(\beta)$.

Let $\lambda'$ be an integer with $1\le\lambda'\le q$. The scheme is *binding at level $\lambda'$ with list rate $\Lambda$* if the following holds for all $2\le Q\le 2^q$ and $N\ge 1$. Every attacker with at most $Q$ queries and $N$ attempts has a list rule with $`\sum_{\beta}|\mathrm{List}(\beta)|\le\Lambda Q`$ in every run, under which it wins with probability at most

```math
Q2^{-q}+N2^{-\lambda'}.
```

At $q=128$ this is an error of $2^{-128}$ per unit of work, provided that an attempt costs $2^{128-\lambda'}$ work. So the levels $\lambda'=84$, 104 and 128 stand for 44, 24 and 0 bits of grinding per batch. The error is that of [profile P1](../../conventions.md#security-bounds), although it is not a round-by-round bound.

### The salted game

A producer is often free to put a salt in a call, and so to try again for an answer that it likes. In the *salted game* the attacker may spend one query to replace an oracle's value at a point by a fresh uniform value, which is logged like an answer. The checker and $\mathrm{pp}$ use the latest values. This follows the salted soundness of [Chiesa and Yogev](https://eprint.iacr.org/2020/1427), as used by [Haitner, Nukrai and Yogev](https://eprint.iacr.org/2022/178).

Binding in the salted game is a stronger requirement, and we use it only twice. Proposition 1(c) shows that the cascade fails it when the answers are short enough to hit by trying, and Theorem 4 bounds from below the cost of meeting it with independent checks.

### The main theorem

The following collects the results in closed form. The lower bounds in the opening table come from the sharper forms of Section C.

**Theorem (main).** In (1) and (2), let a scheme with $B\ge 8$ and $`p<2^{q-\lambda'}`$ be binding at level $\lambda'\ge 2$ with list rate $\Lambda$. Put $\kappa=(M-q-\log\Lambda)/B$, roughly the number of inputs that $u$ would fill, and $L=\log(Bv)$.

1. *Any oblivious checks.* If $\kappa\ge 4v$, then $(v-1)\log B\ge\lambda'-3$.
2. *Independent checks.* If the checks are independent and $\kappa>0$, then $(v-1)(L(L+1)/2+6.5)\ge(\lambda'-2)\log(\kappa/v)$.
3. *The cascade.* Let $B=768$ and $q=128$. Take one of the cascades of Section F, with its own oracles, and let $M$ exceed the largest power of two that it reaches by at most 6,300. For all but a $2^{-1000}$ fraction of the maps, fixed independently of the oracles, it is binding with $\Lambda=32$ at the level $\lambda'$ of its row, and an attacker wins with probability at most $(17Q+16)2^{-133}+N2^{-\lambda'}$.
4. *The order of growth.* Let $q\to\infty$, with $\lambda'=\Omega(q)$, $6q\le B\le 2^{\sqrt{q}}$, $qB\le M\le 2^{q-\lambda'}$ and $32\le\Lambda\le 2^q$. Among binding schemes with independent checks and $`p<2^{q-\lambda'}`$, the least $v$ is $\Theta(q\log M/\log^2B)$.

Clauses (1) and (2) specialize Theorems 1 and 2 to $q_0=0$, $Q=2^{q-\lambda'}$ and $\delta=2^{-\lambda'}$. Clause (3) combines Lemma 5 and Theorem 5 with the window condition of Section D, which Lean proves for these shapes and lengths. Clause (4) is Corollary 1. Each result is followed by a note on how much of it [Lean](../../lean/short-proofs/spot-check-binding-calls/README.md) proves. Everything else is proved on paper.

## B. The coupling lemma

Suppose that a kept point reveals the parity of 100 earlier one-bit answers, and nothing else about them. The attacker picks a new string, takes the first 99 answers from the real oracles, and sets the last to fit the parity. That one is right half the time, and the other 99 always are. One bit of constraint has cost half a wrong call.

In general the attacker draws each new answer from its *posterior* distribution $\nu$, given the kept calls and everything drawn so far. [Barak and Mahmoody](https://eprint.iacr.org/2008/033) sample transcripts from a posterior in their lower bound for signatures built on a random oracle, and again [for key agreement](https://eprint.iacr.org/2008/032). We also *couple* each draw with the oracle's real answer, so that the two agree as often as possible. If $\nu$ asks for a bit that is 0 with probability 0.6, the attacker copies the oracle's bit, except that it turns a 1 into a 0 one time in five. The call is then right with probability 0.9.

We need to turn "$`\nu`$ is $d$ bits from uniform" into a probability of agreement, which will be at least $f(d)$, a little less than $2^{-d}$. For $t>0$ put

```math
\gamma(t)=\log\mathrm{e}\cdot\left(\frac{(1+t)^{1+t}}{\mathrm{e}\,t^t}-t(1+t)\ln(1+1/t)\right),
```

```math
\psi(d)=d+\min\left(0.531,\ 0.85\sqrt{d},\ \inf_t\,(td+\gamma(t))\right),\qquad f=2^{-\psi}.
```

The closed forms use only the first two terms of the minimum, and the third sharpens the tables. The function $\psi$ is concave and increasing with $\psi(0)=0$, so $f$ is convex and decreasing with $f(0)=1$.

**Lemma 1 (from entropy to agreement).** If $U$ is uniform on a finite set and $\nu$ is any distribution on it, with relative entropy $d=\mathrm{KL}(\nu\Vert U)$, then $`\mathbb{E}_{\nu}(\log\nu/U)^{+}\le\psi(d)`$.

*Proof.* Let $`S=\{\nu<U\}`$, $a=\nu(S)$ and $b=U(S)$. The left side is $d+\sum_S\nu\log(U/\nu)$, which is at most $d+a\log(b/a)$ by Jensen's inequality. We bound $a\log(b/a)$ in three ways. It is at most $`b\log\mathrm{e}/\mathrm{e}<0.531`$. It is also at most $(b-a)\log\mathrm{e}\le\sqrt{d/(2\ln 2)}\le 0.85\sqrt{d}$, by Pinsker's inequality.

Finally, the two-point distributions satisfy $\mathrm{KL}(a\Vert b)\le d$, so $`a\log(b/a)\le td+\max_{a,b}[a\log(b/a)-t\,\mathrm{KL}(a\Vert b)]`$. The bracket is concave in $b$, with its maximum at $b=a(1+t)/(a+t)$, where it equals $a(1+t)\log(1+t)+t(1-a)\log t-(a+t)\log(a+t)$. This is concave in $a$, with maximum $\gamma(t)$ at $`a+t=(1+t)^{1+t}/(\mathrm{e}\,t^t)`$. ∎

Lean proves the lemma for $\psi(d)=d+0.531$, which is the form that the table for Theorem 1 uses.

Spare queries make a kept call cheaper. If the attacker asks a whole block of points around the kept one, the new transcript need only land somewhere in that block. Fix an integer $`0\le q_0<B`$, put $B'=B-q_0$, and let $h(x)$ be the first $B'$ bits of $x$. The *fiber* of $x$ is the set of $2^{q_0}$ points with the same $h$.

Let $\tau$ be the honest transcript for uniform $(u,r)$ and uniform oracles, and let $K\ni p$ be a set of *kept* labels. The attacker's *view* $I_K$ lists, for each $i\in K$, the value $h(x_i)$ and the values of $G_i$ on the fiber of $x_i$. The *deficiency* of a call $i\notin K$ is the number of bits by which the view constrains its answer:

```math
d_i(K)=w_i-\mathrm{H}(y_i\mid u,r,y_{<i},I_K)\ge 0,
```

where $\mathrm{H}$ is Shannon entropy. In the parity example, the deficiencies are 0 for the first 99 calls and 1 for the last.

**Lemma 2 (coupling).** For every set $K\ni p$:

- (a) The deficiencies add up to $`\sum_{i\notin K}d_i(K)\le B'|K|`$.
- (b) $d_i(K)$ depends only on the members of $K$ above $i$.
- (c) An attacker with $|K|(2^{q_0}-1)+p+1$ queries commits to one transcript $\tau'$ whose calls in $K$ are right. Given $(\tau',I_K)$, the calls $i\notin K$ are right independently, with probabilities $2^{-a_i}$, where $a_i\ge 0$ and $\mathbb{E}a_i\le\psi(d_i(K))$.
- (d) For every list rule of total size at most $\Lambda Q$, the string $u'$ and last point $\beta'$ of $\tau'$ satisfy $\Pr[u'\in\mathrm{List}(\beta')]\le\Lambda Q2^{B'|K|-M}$.
- (e) In one attempt, the attacker wins with probability at least $`\mathbb{E}_c\prod_{i\in\mathcal{J}(c)\setminus K}f(d_i(K))-\Lambda Q2^{B'|K|-M}`$.

*Proof.* Let $`Z=(u,r,(y_i)_{i\notin K})`$, let $T$ be the tables $`(G_i)_{i\in K}`$, and let $`\mathbf{h}=(h(x_i))_{i\in K}`$. Each oracle is asked once, so $Z$ is uniform and independent of $T$. The view $I_K$ is a function of $(T,\mathbf{h})$, and $\mathbf{h}$ takes at most $2^{B'|K|}$ values.

(a) We have $\mathrm{H}(Z\mid I_K)\ge\mathrm{H}(Z\mid T,\mathbf{h})\ge\mathrm{H}(Z)-B'|K|$. Expand the left side by the chain rule, in time order. The first term is at most $\mathrm{H}(u,r)$. The term for $y_i$ is $w_i-d_i(K)$, because the earlier kept answers are functions of $I_K$ and the earlier parts of $Z$.

(b) Given $`(u,r,y_{<i})`$, the part of $I_K$ below $i$ is a function of $`(G_j)_{j<i}`$, while $y_i$ and the part above $i$ are functions of $`(G_j)_{j\ge i}`$. The latter tables are independent of $(u,r)$ and the former. So the part below $i$ can be dropped from the conditioning.

(c) The attacker makes two passes. In the first it runs the producer on uniform $(u,r)$. At $i\notin K$ it draws $y_i$ privately. At $i\in K$ it asks the whole fiber of $x_i$, in an order that depends only on $h(x_i)$. This yields $I_K$ with its true distribution.

In the second pass it draws $\tau'$, in time order, from the distribution of $\tau$ given $I_K$. At $i\in K$, the point $`x'_i`$ lies in the known fiber and $`y'_i=G_i(x'_i)`$ is forced. At $i\notin K$, let $\nu_i$ be the distribution of $y_i$ given $I_K$ and the part of $\tau'$ drawn so far, and let $U$ be uniform. The attacker asks $`g=G_i(x'_i)`$, which is uniform and independent of the past because $G_i$ has not been touched. With probability $\min(1,\nu_i(g)/U(g))$ it puts $`y'_i=g`$. Otherwise it draws $`y'_i`$ with weights $(\nu_i-U)^{+}$, and then $`y'_i\ne g`$.

Altogether $`y'_i`$ has distribution $\nu_i$. Given the past and $`y'_i=y`$, the call is right with probability $\min(\nu_i,U)(y)/\nu_i(y)=2^{-a_i}$, where $a_i=(\log\nu_i(y)/U(y))^{+}$. Later draws depend on $`y'_i`$ and not on $g$, which gives independence. The pair $(\tau',I_K)$ is distributed as $(\tau,I_K)$, so $`\mathbb{E}\,\mathrm{KL}(\nu_i\Vert U)=d_i`$. Lemma 1 and concavity give $\mathbb{E}a_i\le\psi(d_i)$.

(d) The point $\beta'$ lies in the fiber of $\beta$, and the log up to any point of that fiber is a function of $I_K$. So the union $S(I_K)$ of the fiber's lists is a function of $I_K$, with at most $\Lambda Q$ members. Taking $S(T,\mathbf{h})$ to be empty when $\mathbf{h}$ cannot occur with $T$,

```math
\Pr[u'\in S(I_K)]=\Pr[u\in S(I_K)]\le\sum_{\mathbf{h}}\Pr[u\in S(T,\mathbf{h})]\le 2^{B'|K|}\Lambda Q2^{-M}.
```

(e) For fixed $c$, with sums over $\mathcal{J}(c)\setminus K$, Jensen's inequality gives $\mathbb{E}2^{-\sum a_i}\ge 2^{-\sum\psi(d_i)}$. Subtract the probability in (d). ∎

Lean proves parts (a), (b), (d) and (e), in a model where all answers share one alphabet, for any nonnegative concave $\psi$ that satisfies Lemma 1. There the attacker is the second pass of (c): a rule that draws each answer from the view, the part of $\tau'$ drawn so far and a fresh uniform $g$. The lists are the set $S(I_K)$ of (d), any function of the view with bounded density. The model omits the rest of the game and keeps no count of queries.

Two things limit how many calls the attacker can keep. It must be able to afford the queries, and the view must leave enough of $u$ open to escape the lists. We call a real number $\kappa$ a *budget* for $(Q,\delta)$ if

```math
\kappa(2^{q_0}-1)+p+1\le Q\le 2^q\qquad\text{and}\qquad\Lambda Q2^{B'\kappa-M}\le\delta.
```

Put $\varepsilon=Q2^{-q}+2^{-\lambda'}+\delta$. By (e), a binding scheme must have

```math
\mathbb{E}_c\prod_{i\in\mathcal{J}(c)\setminus K}f(d_i(K))\le\varepsilon\qquad\text{whenever }|K|\le\kappa.
```

It remains to choose $K$ well.

## C. Lower bounds

Throughout this section the scheme is binding at level $\lambda'$ with list rate $\Lambda$. In Theorems 1 and 2, $\kappa>0$ is a budget for $(Q,\delta)$, and $`\varepsilon<1`$.

### Any oblivious checks

With no structure to go on, the attacker treats every call alike: it arranges that each is right with probability at least $\omega$. A call of small deficiency is already that likely to be right. A call of large deficiency it keeps, with probability about $\omega$ at most. The danger is a chain reaction, since the deficiencies may total $B'$ bits for every kept call, and more deficiency means keeping more. The quantity $m$ below bounds the mean number of further calls that are kept per kept call. If $`m<1`$, the reaction dies out.

**Theorem 1 (oblivious checks).** Let $`0<\omega<1`$, and suppose that

```math
m=B'\sup_{d>0}\frac{(\omega-f(d))^{+}}{(1-\omega)d}<1\qquad\text{and}\qquad\kappa\ge\frac{2v}{1-m}.
```

Then $\omega^{v-1}\le 2\varepsilon$. In particular, if $B'\ge 8$ and $\kappa\ge 4v$, then $(v-1)\log B'\ge\log(1/2\varepsilon)$.

So apart from one bit overall, the checks are worth at most $\log(1/\omega)$ bits each on average, however they are correlated. At the parameters of the opening table this is 6.2 to 6.9 bits, where the simpler form gives about 9.6.

*Proof.* Put $\eta(d)=(\omega-f(d))^{+}/(1-f(d))$, with $\eta(0)=0$. Then $\eta/(1-\eta)=(\omega-f)^{+}/(1-\omega)$, so $\eta(d)\le(m/B')(1-\eta(d))d$. Build a random $K\ni p$ backwards, from $i=p-1$ down to 1, adding $i$ with probability $\eta(d_i)$. By Lemma 2(b), the labels already added determine $d_i$. Let $X_i=1$ if $i\in K$ and $X_i=f(d_i)$ otherwise. Given the earlier decisions, its mean is $\mu_i=\eta+(1-\eta)f=\max(\omega,f(d_i))\ge\omega$.

The product of the $X_i$ over the checked calls thus has mean at least $\omega^{v-1}$. We show that at least half of this bound comes from sets $K$ within the budget. Fix $c$ and $\mathcal{J}=\mathcal{J}(c)$, and let $P_c$ have density $`\prod_{i\in\mathcal{J}}X_i/\mu_i`$ with respect to the distribution of $K$. It is a probability distribution under which the decisions outside $\mathcal{J}$ keep their conditional probabilities, and

```math
\mathbb{E}\Big[1_{|K|\le\kappa}\prod_{i\in\mathcal{J}}X_i\Big]\ge\omega^{v-1}P_c[|K|\le\kappa].
```

Lemma 2(a) holds for every $K$, so under $P_c$,

```math
\mathbb{E}|K|\le v+\sum_{i\notin\mathcal{J}}\mathbb{E}\eta(d_i)\le v+\frac{m}{B'}\,\mathbb{E}\sum_{i\notin K}d_i\le v+m\,\mathbb{E}|K|.
```

Hence $\mathbb{E}|K|\le\kappa/2$, and $P_c[|K|\le\kappa]\ge 1/2$ by Markov's inequality. Averaging over $c$ and exchanging the two averages gives $\omega^{v-1}/2\le\varepsilon$.

For the last claim take $\omega=1/B'$. Then $`f(d)<\omega`$ forces $d>\log B'-0.531$, so $`m\le 1/((1-1/B')(\log B'-0.531))<1/2`$. ∎

In the same model, Lean proves that some kept set of at most $\kappa$ calls passes with probability at least $\omega^{v-1}/2$ minus the term for the lists. It also proves the instance behind the entry 18 at $\lambda'=128$. With $M\ge 2^{19}$, $v\le 17$, $\omega=1/82$, $m=0.95$ and lists of density $2^{64-M}$, a kept set of at most 680 calls passes outside the lists with probability at least $2^{-103}$, where binding allows $2^{-104}+2^{-128}$ for $2^{24}$ queries. The step to the binding game is proved on paper, and the other entries come from a numerical computation described in Section F.

### Independent checks

Against strata the attacker can plan. If it keeps $k_s$ of the $n_s$ calls in stratum $s$, it passes that stratum's check when a kept call is drawn, or when the coupling succeeds. The *cost* of the stratum is minus the logarithm of our bound on that probability. The scheme decides where the deficiency falls, subject to the total in Lemma 2(a), and a Lagrange multiplier $\mu$ prices that total so that we can treat the strata one at a time.

**Theorem 2 (independent checks, one attempt).** Let the checks be independent. Take $\mu\ge 0$ and integers $0\le k_s\le n_s$ with $1+\sum_sk_s\le\kappa$. Put $g_s=k_s/n_s$, $R=\log(1/\varepsilon)$ and $`\mathrm{cost}_s(d)=-\log(g_s+(1-g_s)f(d))`$. Then

```math
R\le\mu B'+\sum_s\Big[\mu B'k_s+\sup_{d\ge 0}\big(\min(R,\mathrm{cost}_s(d))-\mu(n_s-k_s)d\big)\Big].
```

Also, with $L=\log(B'v)$, we have $(v-1)(L(L+1)/2+6.5)\ge R\log(\kappa/v)$.

The second inequality is where the string's length enters. The attacker may keep 1 call per stratum, or 2, or 4, and so on up to about $\kappa/v$, and the scheme must resist at every one of these scales. A stratum helps at only about $L$ of them, since at larger scales it is kept whole, and at smaller ones its deficiencies are too thin to matter. A longer string has more scales to defend.

*Proof.* Keep $p$ and $k_s$ labels of stratum $s$. Let $`\bar{d}_s`$ be the mean deficiency of the stratum's other labels, or 0 if there are none. The mean over $c$ factors over the strata, and by convexity the factor of $s$ is at least $`g_s+(1-g_s)f(\bar{d}_s)`$. So $`R\le\sum_s\mathrm{cost}_s(\bar{d}_s)`$. No term is negative, so each may be capped at $R$. Now add $`\mu(B'|K|-\sum_s(n_s-k_s)\bar{d}_s)`$, which is not negative by Lemma 2(a).

For the second inequality, take any integer $j\ge 0$ with $2^jv\le\kappa$. Keep $\min(n_s,2^j)$ labels in each stratum with $n_s\le 2^{j+L}$, and none in the others, so that $|K|\le 2^jv$. A stratum of the first kind costs at most $(\log n_s-j)^{+}\le L$. A stratum of size $2^{j+L+x}$ with $x>0$ has $`\bar{d}_s\le B'|K|/n_s\le 2^{-x}`$, and costs at most $1.85\cdot 2^{-x/2}$.

Sum one stratum's costs over $j$. The scales where it is of the first kind add at most $`\sum_{i\ge 0}(L-i)^{+}=L(L+1)/2+\varphi(1-\varphi)/2`$, where $\varphi$ is the fractional part of $L$. The others add at most $`1.85/(1-2^{-1/2})<6.32`$. There are at least $\log(\kappa/v)$ values of $j$, and at each the costs total at least $R$. ∎

Lean proves the first inequality with the cap at $R$ dropped, and takes the bounds of Lemma 2(a, e) as hypotheses.

The same proof covers $t$ checks drawn with replacement from one set of $n$ labels, if $t$ divides $n$. Keeping $tk$ of the labels gives the display for $t$ strata of size $n/t$ with $k$ kept in each, since a repeated label only helps the attacker. Without replacement the product form is false: a uniform $t$-subset of $2t$ labels lies within $t$ kept ones with probability $1/\binom{2t}{t}$, where the product would give $2^{-t}$.

### Many attempts

The attack makes more than $p$ queries, and for those the definition already allows it a success probability of $p2^{-q}$. So with one attempt our bounds see at most $\min(\lambda',q-\log p)$ bits, which is 104 when $\lambda'=q=128$ and $p$ is near $2^{24}$. To see the rest, the attacker builds one transcript and submits it many times.

A good mean pass probability is then not enough, since it could come from a rare transcript that always passes and gains nothing from repetition. We need the mean of the logarithm.

**Lemma 3 (many attempts).** Put $\varrho(y)=1-\exp(-N2^{-y})$. A transcript with $\mathrm{pp}=2^{-y}$ passes at least one of $N$ attempts with probability at least $\varrho(y)$. Let $Y\ge 0$ be random with $\mathbb{E}Y\le A$, and suppose that $x=N2^{-A}\le(1-\mathrm{e}^{-N})/(1+A\ln 2)$. Then $\mathbb{E}\varrho(Y)\ge 1-\mathrm{e}^{-x}$.

*Proof.* Write $s=N2^{-y}$. The first claim is $(1-2^{-y})^N\le\mathrm{e}^{-s}$. For the second, we show that the tangent $l$ to $\varrho$ at $A$ lies below $\varrho$ on all of $y\ge 0$, so that $\mathbb{E}\varrho(Y)\ge l(\mathbb{E}Y)\ge l(A)$.

We have $\varrho''=\ln^22\cdot s(1-s)\mathrm{e}^{-s}$, so $\varrho$ is concave on $[0,\log N]$ and convex beyond. Since $`x<1`$, the point $A$ is in the convex part, and $l$ lies below $\varrho$ there. Also $l(0)=\varrho(A)+A\ln 2\cdot x\mathrm{e}^{-x}\le x(1+A\ln 2)\le\varrho(0)$. So on $[0,\log N]$ the difference $\varrho-l$ is concave and is not negative at either end. ∎

Lean proves the two claims composed, $\mathbb{E}[1-(1-2^{-Y})^N]\ge 1-\mathrm{e}^{-x}$, on a finite probability space. We apply the lemma with $12\le\lambda'\le 170$, $N=2^{\lambda'-8}$ and $A=\lambda'-1.049$. These values satisfy the lemma's hypothesis on $x$, as Lean also proves, and for them $1-\mathrm{e}^{-x}>0.00804>2^{-7}+2^{-18}$. A binding scheme, though, holds the attacker to $2^{-7}$ if $Q=2^{q-8}$.

**Theorem 3 (independent checks, many attempts).** Let the checks be independent, let $12\le\lambda'\le 170$, and let $\kappa$ be a budget for $(2^{q-8},2^{-20})$. Take $\mu$ and $k_s$ as in Theorem 2, with every $k_s\ge 1$. Then the display of Theorem 2 holds with $R=\lambda'-1.05$ and

```math
\mathrm{cost}_s(d)=\min\Big(\log n_s-\phi\big(k_s-1+(n_s-k_s)f(d)\big),\ (1-f(d))\log\frac{n_s}{k_s}\Big),
```

where $\phi(z)=\log(z/(1-\mathrm{e}^{-z}))\ge\log z$ and $\phi(0)=0$.

*Proof.* Commit to the transcript $\tau'$ of Lemma 2 in all $N$ attempts. Write $Y=-\log\mathrm{pp}(\tau')=\sum_sY_s$, with one term for each stratum. By Lemmas 2(d) and 3, binding forces $\mathbb{E}Y>R$. We show that $`\mathbb{E}Y_s\le\mathrm{cost}_s(\bar{d}_s)`$. The costs are then not negative, and the proof ends as in Theorem 2.

Drop the index $s$ from $n$, $k$ and $\bar{d}$. Given $(\tau',I_K)$, we have $Y_s=\log n-\log(k+X)$, where $X$ is a sum of independent bits with means $2^{-a_i}$. Put $z=k-1+\sum 2^{-a_i}$. Then

```math
\mathbb{E}\,\frac{1}{k+X}=\int_0^1t^{k-1}\,\mathbb{E}t^X\,dt\le\int_0^1\mathrm{e}^{-z(1-t)}dt=2^{-\phi(z)},
```

so the conditional mean of $-\log(k+X)$ is at most $-\phi(z)$. The derivative of $\phi$ with respect to $\log z$ is $1-z/(\mathrm{e}^z-1)$, which is positive and increasing, and $\log z$ is convex and decreasing in the vector $(a_i)$. So $-\phi(z)$ is concave and increasing in $(a_i)$. Jensen's inequality, the bound $\mathbb{E}a_i\le\psi(d_i)$ and the convexity of $f$ give the first term of the minimum.

For the second term, both sides are 0 if $k=n$. Otherwise $Y_s$ is convex in $X\in[0,n-k]$, so $Y_s\le(1-X/(n-k))\log(n/k)$, and $\mathbb{E}X\ge\sum f(d_i)\ge(n-k)f(\bar{d})$. ∎

### With salts

In the salted game the attacker need not settle for the oracle's first answer. It can resample until it gets one that fits, so a call goes wrong essentially only when the posterior asks for a value too rare to hit by trying. That takes about $q'$ bits of deficiency for each wrong call, where $q'$ is a little under the logarithm of the number of tries. [Haitner, Nukrai and Yogev](https://eprint.iacr.org/2022/178) use this split, into a few answers that are out of reach and many that can be hit, in their Theorem 1.4 on high-entropy distributions. Here it gives a count of calls.

**Theorem 4 (salted game, independent checks).** Let the scheme have independent checks and be binding in the salted game. Let $q=128$, $60\le\lambda'\le 128$, and $p\le 2^{\pi}$ for an integer $\pi\le 60$. Let $\kappa$ satisfy $\kappa 2^{q_0}\le 2^{119}$ and $\Lambda 2^{120+B'\kappa-M}\le 2^{-20}$, and put $q'=(113-\pi-1.443)/1.006$. Take $\mu$ and $k_s$ as in Theorem 2, and read $\log(n/0)$ as $\lambda'+11$. Then

```math
\lambda'-1.05\le\mu B'+\sum_s\Big[\mu B'k_s+\big(\log(n_s/k_s)-\mu(n_s-k_s)q'\big)^{+}\Big].
```

For $2^{19}$ bits, $\lambda'=84$ and $p\le 2^{20}$, this requires 46 checked calls, against a lower bound of 25 without salts and the cascade's 42.

*Proof.* Take $Q=2^{120}$ and $N=2^{\lambda'-8}$, and change the second pass of Lemma 2 at each $i\notin K$. Let $W=2^{113-\pi}$. Call a value $y$ *heavy* if $\nu_i(y)>WU(y)$ and *light* otherwise, and let $P$ be the $\nu_i$-mass of the heavy values. Then

```math
\mathrm{KL}(\nu_i\Vert U)\ge P\log W+(1-P)\log(1-P)\ge P(\log W-\log\mathrm{e}).
```

With probability $P$, draw $`y'_i`$ from $\nu_i$ conditioned on being heavy. Otherwise resample $`G_i(x'_i)`$ up to $64W$ times, stopping at a light value $y$ with probability $\nu_i(y)/(WU(y))$, and put $`y'_i=y`$. If no try stops, draw from $\nu_i$ conditioned on being light. Then $`y'_i`$ has distribution $\nu_i$, so Lemma 2(a, d) still hold. The queries number at most $2^{119}+64W(p-1)+1\le 2^{120}$.

A try stops with probability $x/W$, where $x=1-P$, so the call is wrong with probability at most $P+x\mathrm{e}^{-64x}\le 1.006P+\mathrm{e}^{-60}$. (For $x\le 15/16$, the ratio $x\mathrm{e}^{-64x}/(1-x)$ peaks where $x(1-x)=1/64$, and is below 0.006 there.) Hence call $i$ is wrong with probability at most $d_i/q'+\mathrm{e}^{-60}$.

Consider a stratum with $`k<n`$, and let $b\le n-k$ be its number of wrong calls. A stratum with nothing kept might be wholly wrong, so we cap its cost: $`Y'_s=\min(\lambda'+11,-\log(1-b/n))`$. Then $`Y'_s\le(b/(n-k))\log(n/k)`$. For $k\ge 1$ this is convexity. For $k=0$ and $`b<n`$, convexity gives $b\log n/(n-1)\le(b/n)(\log n+1)$, and at $b=n$ it is the cap. So

```math
\mathbb{E}Y'_s\le\log(n/k)\,\big(\min(1,\bar{d}_s/q')+\mathrm{e}^{-60}\big),
```

and the terms in $\mathrm{e}^{-60}$ add up to less than $2^{-18}$ over all the strata. Where a cap acts, $`\varrho(\sum Y'_s)\le N2^{-\lambda'-11}=2^{-19}`$, so capping overstates the probability of success by at most $2^{-19}$. Lemma 3 therefore forces $`\mathbb{E}\sum Y'_s>\lambda'-1.049`$. Add the multiplier term as in Theorem 2. The supremum over $d$ is reached at $d=0$ or at $d=q'$. ∎

### From theorems to integers

Theorems 2 to 4 constrain the sizes $n_s$, and we want the fewest strata that any sizes allow. Each inequality is a sum with one term per stratum, so it is linear in the numbers of strata of each size. That makes the question a linear program.

First we make sure that the attacker stays within its budget. Fix a ladder of counts $`0=k^{(0)}<1=k^{(1)}<\cdots`$, a bound $p_0\ge p$, and an integer $\kappa$ that is a budget for every theorem used. Let $j$ be the last index with $\sum_s\min(n_s,k^{(j)})\le\kappa-1$. If $j=0$, then $v>\kappa$. Otherwise each stratum may take $k_s=\min(n_s,k^{(i)})$ for whichever $i\le j$ makes its term smallest, with $i\ge 1$ in Theorem 3. If the ladder has a next rung, we also know that $\sum_s\min(n_s,k^{(j+1)})\ge\kappa$.

Next, split the sizes into intervals $[n^{-},n^{+}]$ and the deficiencies into intervals $[d^{-},d^{+}]$, and round in the scheme's favor. For $`k<n^{+}`$, take the cost at $(n^{+},d^{+})$, add $\mu B'k$ and subtract $\mu(n^{-}-k)^{+}d^{-}$. For $k\ge n^{+}$ the term is at most $\mu B'n^{+}$. The first cost of Theorem 3 needs its own rounding. It is at most $\log n^{+}-\phi(k-1+(n^{-}-k)^{+}f(d^{+}))$. With $z$ the argument of $\phi$, it is also at most the larger value of $-\log(z/n)$ at the two ends, since $z/n$ is monotone in $n$.

Let $`x_{\iota}`$ count the strata whose size is in interval $\iota$. Each theorem and each $\mu$ now gives an inequality $`\sum_{\iota}c_{\iota}x_{\iota}\ge R-\mu B'`$, and because the $`x_{\iota}`$ are integers, each $`c_{\iota}\ge 0`$ may be capped at the right side. We add the constraints $`\sum_{\iota}x_{\iota}n_{\iota}^{-}\le p_0`$ and, if there is a next rung, $`\sum_{\iota}x_{\iota}\min(n_{\iota}^{+},k^{(j+1)})\ge\kappa`$. Then $v-1$ is at least the minimum of $`\sum_{\iota}x_{\iota}`$, for the $j$ that makes it least. Section F gives the results.

## D. The window cascade

The proof that the cascade binds has two halves. The first is counting. Whatever points the attacker asks, they tie down only a few transcripts, and the strings of those transcripts make up the lists. The second is probability. A transcript that was not tied down in time has too few right calls in some window, and is very unlikely to pass the checks there.

### The scheme

A *shape* consists of the length $M$, a number $J$ of strata, and pairs $(n_s,\sigma_s)$ for $s=1,\ldots,J$. Stratum $s$ has $n_s$ calls, with labels $(s,i)$ and answers of $\sigma_s$ bits, and the last call has the label $\ast$. Public *maps* $`E_{s,i}`$ and $`E_{\ast}`$ have $B$-bit outputs. The producer uses no randomness. Starting from $z_0=u$, it computes

```math
D_s[i]=G_{s,i}(E_{s,i}(z_{s-1})),\qquad z_s=(z_{s-1},D_s)
```

for each stratum in turn, and then $`\beta=E_{\ast}(z_J)`$ and the wallet challenge $`G_{\ast}(\beta)`$. The $D_s[i]$ are the *digests*. They may be cut from 256-bit answers, since the dropped bits are independent of everything that we use.

The batch challenge names an independent uniform call in each stratum, and the checker accepts exactly when these $J$ calls and the last are right. So $v=J+1$ and $p=1+\sum n_s$. A wallet need send only $u$. An honest aggregator recomputes all $p$ calls before it commits, so it never has to drop a member of the batch after the batch challenge.

The last answer is always checked, and in this section we leave it out. A *transcript* is then any $z=z_J$, whether or not its digests are right, and the $z_s$ are its *prefixes*.

### The potential

Think of describing a transcript to someone who knows the maps and holds the attacker's log. Without the log, $u$ takes $M$ bits and each digest takes $\sigma_s$ more. The log helps in two ways. A random map sends a given prefix to a logged point with probability at most $2^{q-B}=2^{-C}$, so each point of the transcript that is in the log saves about $C$ bits. And a digest that equals the logged answer need not be spelled out, once we have said which digests do. The *potential* $\Phi_s$ is the running length of this description.

Formally, a *database* is a set of at most $2^q$ labeled points, some with an answer. For a transcript $z$, let $`\mathrm{cov}_s`$ count the *covered* calls of stratum $s$, whose point $`E_{s,i}(z_{s-1})`$ is in the database under $(s,i)$. Let $`\mathrm{cor}_s\le\mathrm{cov}_s`$ count those that the database also shows to be right, by answering with $D_s[i]$. If there are $c$ of the latter, the stratum's digests take $\Sigma_s(c)$ bits, and an overhead $o_s$ pays for naming $c$:

```math
\Sigma_s(c)=\left\lceil\min\left(\sigma_sn_s,\ \log\binom{n_s}{c}+\sigma_s(n_s-c)\right)\right\rceil,\qquad o_s=3+\lceil\log(n_s+1)\rceil.
```

Each stratum first takes off its savings and then adds its digests:

```math
\Phi_0=M,\qquad\chi_s=(\Phi_{s-1}-C\,\mathrm{cov}_s)^{+},\qquad\Phi_s=\chi_s+\Sigma_s(\mathrm{cor}_s)+o_s.
```

For example, let $M=2^{19}$, which is about 524,000, and let the first stratum have 1,000 calls with 10-bit digests. If the database shows all of them to be right, they save 640,000 bits, and only the overhead remains: $\Phi_1=13$. If it covers just 100, and shows those to be right, they save 64,000 bits while the digests add 9,465. The potential is then still about 470,000.

The last point saves $C$ bits like any other, so it completes a description that is somewhat shorter than that. We call a transcript *pinned* if $`E_{\ast}(z)`$ is in the database under $\ast$ and $\Phi_J\le C-X$.

The margin $X$ pays for a union bound over all databases. Let $2^b$ bound the number of possible entries, each a label, a point, and an answer or none. Fix integers $\alpha$ and $X$ with

```math
\alpha\ge\frac{b+12}{6.56},\qquad\frac{b+16}{16}+\log\frac{\mathrm{e}\alpha}{16}\le X\le C.
```

For $B=768$, labels of 65 bits and answers of 256 bits, we take $b=1090$, $\alpha=168$ and $X=74$.

Since the potential stops at zero, savings cannot be carried forward. Its final value depends only on what has happened since it last touched zero, and this is where windows come from. The *window from $T$* is the run of strata $s\ge\max(T,1)$. Its *base* is what it starts with, $`\mathrm{base}_0=M`$ or $`\mathrm{base}_T=\Sigma_T(\mathrm{cor}_T)+o_T`$ for $T\ge 1$.

**Lemma 4 (the potential).**

- (a) $\Sigma_s(c)$ does not increase with $c$.
- (b) A pinned transcript stays pinned when points or answers are added to the database.
- (c) The final potential is that of the worst window:

```math
\Phi_J=\max_{0\le T\le J}\Big[\mathrm{base}_T+\sum_{s>T}\big(\Sigma_s(\mathrm{cor}_s)+o_s-C\,\mathrm{cov}_s\big)\Big].
```

*Proof.* (a) The second argument of the minimum equals the first at $c=0$, and its increments $\log((n_s-c)/(c+1))-\sigma_s$ decrease. So it rises only while it is at least the first. (b) The counts $`\mathrm{cov}_s`$ and $`\mathrm{cor}_s`$ only grow. Use (a) and induction on $s$. (c) Use induction on $J$. The two branches of $(\cdot)^{+}$ give the terms with $`T<J`$ and the term $T=J$. ∎

All three parts are proved in Lean.

If the potential really is the length of a description, then few transcripts can be pinned. Call the maps *good* if every database of size $Q'\le 2^q$ pins at most $16(Q'+1)$ transcripts. This speaks of all databases at once, so it does not matter how cleverly the attacker chooses its points.

**Lemma 5 (good maps).** All but a fraction $(2J+1)2^{-b-11}$ of the maps are good. For $b=1090$ and $J\le 2^{65}$, this fraction is below $2^{-1000}$.

*Proof.* We use the Chernoff bound $\Pr[S\ge t]\le\mathrm{e}^{-\mu}(\mathrm{e}\mu/t)^t$, for a sum $S$ of independent bits with $\mathbb{E}S\le\mu\le t$. Fix a database of size $Q'$, put $m_0=\alpha(Q'+1)$, and draw the maps one stratum at a time. Claim $s$ says that, for every integer $F\ge 0$, at most $m_02^F$ prefixes $z_s$ have $\Phi_s\le F$. Claim 0 is clear. Suppose that the maps below $s$ satisfy claim $s-1$.

First we take off the savings. Fix an integer $g\ge 0$ and put $m=m_02^g$. A prefix $`z=z_{s-1}`$ has $\chi_s\le g$ exactly when $`\mathrm{cov}_s\ge c(z)`$, where $`c(z)=\lceil(\Phi_{s-1}-g)^{+}/C\rceil`$. By claim $s-1$, at most $m2^{Cc}$ prefixes have $c(z)=c$. Let the database have $Q_i$ points under $(s,i)$. The values $`E_{s,i}(z)`$ are independent and uniform, so, independently for each prefix,

```math
\Pr[\mathrm{cov}_s\ge c]\le\sum_{|I|=c}\prod_{i\in I}Q_i2^{-B}\le\frac{(\sum_iQ_i2^{-B})^c}{c!}\le\frac{2^{-Cc}}{c!}.
```

The number of prefixes with $c(z)\ge 1$ and $\chi_s\le g$ therefore has mean at most $(\mathrm{e}-1)m$. It reaches $7m$ with probability at most $`(\mathrm{e}(\mathrm{e}-1)/7)^{7m}\mathrm{e}^{-(\mathrm{e}-1)m}<2^{-6.56m}`$, and the sum of this over $g$ is at most $2\cdot 2^{-(b+12)(Q'+1)}$. Otherwise, counting also those with $c(z)=0$, at most $8m_02^g$ prefixes have $\chi_s\le g$, for every $g$.

Next we add the digests. A prefix has at most $2^{\Sigma_s(c)}$ extensions $D_s$ with $`\mathrm{cor}_s=c`$. So the number of $z_s$ with $\Phi_s\le F$ is at most $`\sum_{c=0}^{n_s}8m_02^{F-o_s-\Sigma_s(c)}2^{\Sigma_s(c)}\le m_02^F`$, which is claim $s$.

Given claim $J$, at most $m_02^{C-X}$ transcripts have $\Phi_J\le C-X$, and $`E_{\ast}`$ sends each into the database independently with probability at most $2^{-C}$. The number pinned reaches $16(Q'+1)$ with probability at most $(\mathrm{e}\alpha 2^{-X}/16)^{16(Q'+1)}\le 2^{-(b+16)(Q'+1)}$. Finally, there are at most $2^{bQ'}$ databases of size $Q'$, and $`\sum_{Q'\ge 0}2^{bQ'}(2J+1)2^{-(b+12)(Q'+1)}\le(2J+1)2^{-b-11}`$. ∎

Lean proves the lemma for $b=1090$ and $J\le 2^{65}$, with $\alpha=168$ and $X=74$: all but a fraction $2^{-1000}$ of the maps are good. The argument requires every map to take the entire prefix as input. If a stratum took only the preceding digests as input, distinct prefixes would have points in common, and that independence would no longer hold.

### The window condition

By Lemma 4(c), a potential that ends above $C-X$ has a window whose savings fail to pay for its bits. With $T=0$, think of a cheater who leaves $u$ itself open. With a larger $T$, think of one who computes honestly for a while and starts to invent digests at stratum $T$.

As an example, set $T=0$ in the 42-call shape of Section F, for $2^{19}$ bits and $\lambda'=84$. The string, the digests and the overheads [add up to](../../code/short-proofs/spot-check-binding-calls/examples.py) about 856,000 bits. At 640 bits per call, this permits no more than 1,336 calls, out of 33,592, that the database shows to be right. Distributed over the strata as evenly as they allow, these calls pass every check with probability roughly $2^{-89}$. Querying the transcript's remaining points at this stage is pointless, because its digests are already determined and each one is right only by luck, with probability $2^{-\sigma_s}$. It must be very unlikely that luck raises $2^{-89}$ above $2^{-84}$, and the same has to hold in every window.

Given integers $0\le c_s\le n_s$, call the window from $T$ *loose* at these counts if

```math
\mathrm{base}_T+\sum_{s>T}\big(\Sigma_s(c_s)+o_s-Cc_s\big)>C-X,
```

with $`\mathrm{base}_T`$ taken at $c_T$. We also call it loose if this holds after one term $\Sigma_s(c_s)$, with $s\ge\max(T,1)$ and $c_s\ge 1$, is replaced by $\Sigma_s(c_s-1)$. The replacement allows for a transcript that has only just been pinned, by a single answer.

Put $\ell=q+5$. A shape meets the **window condition** if each $T$ with $0\le T\le J$ has a real $\theta_T>0$ such that, whenever the window from $T$ is loose at $(c_s)$,

```math
\sum_{s\ge\max(T,1)}\log\mathbb{E}\left[\left(\frac{c_s+\mathrm{Bin}(n_s-c_s,2^{-\sigma_s})}{n_s}\right)^{\theta_T}\right]\le-(\ell+\theta_T\lambda').
```

The binomial variable counts the lucky digests, and the fraction is the probability of passing the check in stratum $s$. The condition involves neither maps nor oracles, so it can be checked by computation (Section F).

**Theorem 5 (binding).** Let the maps be good and fixed independently of the oracles, let the oracles serve this shape only, and let the window condition hold. Let $\mathrm{List}(\beta)$ be the set of strings $u$ of the transcripts $z$ with $`E_{\ast}(z)=\beta`$ that are pinned just after $\beta$ is first asked. For $Q\le 2^q$ queries and $N$ attempts, $`\sum_{\beta}|\mathrm{List}(\beta)|\le 16(Q+1)`$, and the attacker wins with probability at most

```math
(17Q+16)2^{-q-5}+N2^{-\lambda'}.
```

So the cascade is binding at level $\lambda'$ with $\Lambda=32$.

The attacker here may be the aggregator and all the wallets together. With unlimited time it can consider far more transcripts than any union bound would allow, so the proof has to name the few that matter.

*Proof.* Split each query into two half-steps: first the point enters the database, and then its answer. By Lemma 4(b) and the goodness of the maps, at most $16(Q+1)$ transcripts are ever pinned, which bounds the lists.

*Claim.* Let a transcript $z$ be named at a stopping time, so that the history so far determines both the moment and $z$. Suppose that some window is then loose at the current counts $`c_s=\mathrm{cor}_s`$. Given the history, $\Pr[\mathrm{pp}(z)>2^{-\lambda'}]\le 2^{-\ell}$.

Indeed, the history fixes such a window, say from $T$. The unanswered points of $z$ have distinct labels and independent uniform answers. So the right calls of stratum $s$ number $c_s$ plus a binomial variable with at most $n_s-c_s$ trials, independently over $s$. The pass probability is at most the product of the fractions of right calls in the window, and Markov's inequality for $\mathrm{pp}^{\theta_T}$ gives the claim.

Call a committed $z$ *bad* if $`u\notin\mathrm{List}(E_{\ast}(z))`$. Look at its first commitment, when its $\beta$ is in the database. There are two cases.

- *It is not pinned then.* So $\Phi_J>C-X$, and by Lemma 4(c) with $`\mathrm{cov}_s\ge\mathrm{cor}_s`$, some window is loose. We name $z$ at that moment. There are at most $Q$ first commitments.
- *It is pinned, but late.* Since $z$ is bad, it became pinned at a half-step after $\beta$ entered, and $\Phi_J>C-X$ just before that step. If the step adds a point, the $`\mathrm{cor}_s`$ are unchanged and a window is loose as before. If it adds an answer, one $`\mathrm{cor}_s`$ rises from $c_s-1$ to $c_s$, and $`\mathrm{cov}_s\ge c_s`$ held before the step because the point was already in. So a window is loose, with the replacement if $s\ge T$. Order all the transcripts that are pinned late by their time of pinning, and then lexicographically. The $j$-th is named at a stopping time, and $j\le 16(Q+1)$.

By a union bound, all bad transcripts have $\mathrm{pp}\le 2^{-\lambda'}$, except with probability $(17Q+16)2^{-\ell}$. In each attempt, the first bad member of the batch is a function of the history, and the batch challenge is independent of the history and the oracles. So the probability that this member has $\mathrm{pp}\le 2^{-\lambda'}$ and passes is at most $2^{-\lambda'}$. Finally, $17Q+16\le 32Q$ for $Q\ge 2$. ∎

Lean proves the theorem for $q=128$ and $C=640$, with these lists and this bound, and joins it to Lemma 5 and to the window condition of each shape of Section F. Its attacker is deterministic and commits at fixed times, and it never sees the answers of $`G_{\ast}`$ or the bits dropped from a digest. The step to the game of Section A is on paper. Those values are independent of the other oracles, so they can be fixed along with the attacker's randomness, and an attacker can wait for its next commitment time by asking a logged point again.

### Using the cascade

A list is useful because it is fixed before the wallet challenge. If each string has only a few wallet challenges that would let a false proof through, the attacker must hope that some listed string draws one. Part (a) below makes this precise, and the other parts test how far the scheme can be varied.

**Proposition 1 (uses and variants).** In (a) and (b), the lists are those of Theorem 5, under its hypotheses.

- (a) *Using the wallet challenge.* For each pair $(u,\beta)$, fix a set of wallet challenges of density at most $\eta$, independently of $`G_{\ast}`$. The probability that $`G_{\ast}(\beta)`$ lies in the set of $(u,\beta)$, for some asked $\beta$ and some $u\in\mathrm{List}(\beta)$, is at most $16(Q+1)\eta$.
- (b) *A common field.* Let all the calls of a transcript carry one further field $t$ of any length, such as a statement or a shape. Let each $t$ have independent oracles, good maps, the window condition and uniform checks. Then the lists, indexed by $(t,\beta)$, total at most $32Q$. The first term of the error becomes $33Q2^{-q-5}$, which is 3% more than the definition of binding allows.
- (c) *No salts.* Play the salted game, or give each call a free field that has at least $Q$ values and that no map reads. If $Q=2\sum n_s2^{\sigma_s}+2\le 2^q$, an attacker with $Q$ queries wins against the cascade with probability at least $1/2-\Lambda Q2^{B-M}$, under every list rule of total size at most $\Lambda Q$.
- (d) *Bounded independence.* Let $b=1090$, $\alpha=168$, $X=74$ and $q=128$, with $J$ and all $\Phi_s$ below $2^{40}$. Let the tuples $`(E_{s,i}(z))_i`$ and the values $`E_{\ast}(z)`$ be uniform and only $2^{138}$-wise independent over $z$, and let these $J+1$ families be independent. Then the maps are still good, except with probability $2^{-1000}$.

*Proof.* (a) The $j$-th listed pair is named before the answer to its $\beta$.

(b) Apply the goodness of the maps to the $Q_t\ge 1$ points under each $t$ that occurs. This pins at most $\sum_t16(Q_t+1)\le 32Q$ transcripts.

(c) Fix any digests, and a $\beta$ that is reached with them from at least $2^{M-B}$ strings $u$. Ask $\beta$, draw such a $u$ uniformly, and resample each call until it is right. The resampling takes $\sum n_s2^{\sigma_s}$ queries on average, and Markov's inequality gives the bound.

(d) Write $`(t)_k=t(t-1)\cdots(t-k+1)`$. For $k$-wise independent bits, we replace the Chernoff bound by $`\Pr[S\ge t]\le\mathbb{E}\binom{S}{k}/\binom{t}{k}\le\mu^k/(t)_k`$. Take $`k=5m_0<2^{138}`$ and $t=7m$. At $g=0$, the bound $`\ln(t)_k\ge\int_{2m}^{7m}\ln x\,dx`$ gives $2^{-6.53m_0}$. For $g\ge 1$, the bound $`(t)_k\ge(4.5m)^k`$ gives $2^{-6.9m_0}$. At the last call, $k=t$ gives $\mu^t/t!\le(\mathrm{e}\mu/t)^t$ as before. Only $`g<2^{40}`$ matters, and $6.53\cdot 168>1097$, so the union bound is at most $2^{81}\cdot 2\cdot 2^{-1097}$. ∎

Part (b) treats the field $t$ as free, and our lower bounds do not cover a scheme that moves data into it. In a call of fixed width, its bits would count in $B$ and lower $C$. Both of its uses can be had without that. The index of a shape fits in the label, where $`p<2^{20}`$ leaves 45 of the 65 bits unused, and the error is that of (b). A statement can go inside $u$, where Theorem 5 applies with a larger $M$. There is room for one, since [the length that each shape of Section F reaches](../../code/short-proofs/spot-check-binding-calls/window.out) is at least 6,300 bits beyond its power of two. The least room is in the 58-call shape, which reaches 530,621 bits. A grinding nonce in the last call alone is not a common field, and multiplies the bound in (a) by the number of nonces tried.

Part (c) shows what short digests rely on: the attacker gets only one try at each, because it cannot change a call's input without changing the transcript. The sum $\sum n_s2^{\sigma_s}$ is about $2^{54}$ for our 42-call shape and $2^{37}$ for the 65-call shape. It is below $2^{95}$ for every shape of Section F but the one with 50 calls, so none of those twelve is binding in the salted game.

### Why the maps cannot be built

Fully random maps are tables with at least $2^M$ rows. By (d), random polynomials of degree below $2^{138}$ will do instead. That is an enormous saving, and still of no practical use. The coefficients cannot be stored, one evaluation takes more operations than the attacker has queries, and we know no way to test that given maps are good.

## E. The order of growth

How fast may the strata shrink? Here is a rough count. Let each stratum be $2^a$ times smaller than the one before, for a small $a$. A cheater who starts to invent digests at a stratum of $n$ calls gains a few bits from each digest, and pays $C$ bits for each right call. So it can afford about $n/2^L$ right calls in each of the strata that follow, where $L$ is somewhat less than $\log C$.

The first of those strata then costs it $L$ bits of pass probability, the next $L-a$, and so on, until after $L/a$ strata they are small enough to make wholly right. The total is about $L^2/(2a)$ bits. For this to reach $\lambda'$ we need $a\approx L^2/(2\lambda')$, and shrinking from $M$ at that rate takes about $2\lambda'\log M/L^2$ strata. The same triangle of costs gave the term $L(L+1)/2$ in Theorem 2, with the larger $L=\log(Bv)$. In the range of Corollary 1 below, the two values of $L$ have the same order, and so do the two bounds.

**Theorem 6 (a geometric shape).** For any integer $X$, let $C\ge\max(2^{11},3\ell+15,X+\ell+5)$, put $L=\log C-7$, and let $\theta\ge 1$ be an integer. Suppose that

```math
a=\frac{L^2}{2(\lambda'+\ell/\theta+L)}\le 1\qquad\text{and}\qquad aM\ge 1.
```

Then some shape, with digests of at most $\max(\ell+1,\lceil\log C\rceil)$ bits, meets the window condition with

```math
v\le\frac{\log(aM)}{a}+3\theta\Big(\frac{L}{a}+1\Big)+2\qquad\text{and}\qquad p\le v+\frac{M}{4\log C}.
```

*Proof.* Put $\sigma=\lceil\log C\rceil\le L+8$, $w=\lceil L/a\rceil$ and $J_0=3\theta w$. The last $J_0$ strata, the *top*, are single calls of $\ell+1$ bits, so they have $o=4$, $\Sigma(0)=\ell+1$ and $\Sigma(1)=0$. Before them come strata of $n_j=\lceil 2^{aj}\rceil$ calls of $\sigma$ bits, numbered backwards in time by $j=0,\ldots,J_1-1$. Put $S_j=8\sigma 2^{aj}/a$, and let $J_1\ge 0$ be least with $`S_{J_1}\ge M`$.

Since $1-2^{-a}\ge a/2$, we have $`\sum_{i\le j}2^{ai}\le S_j/(4\sigma)`$ and $`\sum_{i\le j}n_i\le S_j/(2\sigma)`$. The bounds on $v=1+J_0+J_1$ and on $p$ follow from $`S_{J_1-1}<M`$. Treat the window from $T=0$ as based at $j=J_1$. Below the top, $\Sigma+o\le 2\sigma n$. So in a window based at $j$, the base and the terms $\Sigma+o$ below the top add up to at most $2S_j$.

*Case 1: the window starts in the top, or $2S_j\le(C-4)J_0-\ell-1$.* Here the top alone pays for the window. Suppose that every top call of the window has $c=1$. Then the sum that defines looseness is at most $\ell+5\le C-X$, or at most $2S_j-(C-4)J_0+\ell+1\le 0$, respectively. So a loose window has a top call with $c=0$. That call contributes $-(\ell+1)$ to the window condition, and no term is positive, so the condition holds with $\theta_T=1/\lambda'$.

*Case 2: any other window.* Take $\theta_T=\theta$. From $C/3-4\ge\ell+1$ we get $S_j\ge CJ_0/3=C\theta w\ge J_0(\ell+5)$, so a loose window has $`\sum_{i<j}c_i<3S_j/C`$. Also $2^{aj}=aS_j/(8\sigma)\ge CL/(8\sigma)\ge 5\cdot 2^L$, because $L\ge 4$, and so $j>L/a+1>w$. We use only the $w$ strata $i=j-w,\ldots,j-1$.

A binomial variable $Y$ of mean $\mu$ has $\mathbb{E}[Y(Y-1)\cdots(Y-k+1)]\le\mu^k$. There are at most $\binom{\theta}{k}\theta^{\theta-k}$ partitions of $\theta$ objects into $k$ blocks, so $\mathbb{E}Y^{\theta}\le(\mu+\theta)^{\theta}$. For the lucky digests of stratum $i$, Minkowski's inequality then gives $\mathbb{E}[(c_i+Y)^{\theta}]^{1/\theta}\le c_i+n_i/C+\theta$. Over our $w$ strata these bounds add up to at most $5S_j/C$, so their product is at most $(5S_j/(Cw))^w$. The left side of the window condition, divided by $-\theta$, is therefore at least

```math
\sum_{i=j-w}^{j-1}ai-w\log\frac{5S_j}{Cw}=w\log\frac{aCw}{40\sigma}-\frac{aw(w+1)}{2}\ge w\Big(\frac{L}{2}-a\Big)\ge\frac{L^2}{2a}-L=\lambda'+\frac{\ell}{\theta}.
```

The inequalities use $aCw/(40\sigma)\ge 2^L\cdot 3.2L/(L+8)\ge 2^L$ and $`L/a\le w<L/a+1`$. ∎

**Corollary 1 (the order of growth).** Fix $`0<\xi<1`$. Let $q\to\infty$, with $\lambda'\ge\xi q$, $B\ge 6q$, $\log^2B\le q$, $qB\le M\le 2^{q-\lambda'}$ and $32\le\Lambda\le 2^q$. Among schemes with independent checks and $`p<2^{q-\lambda'}`$ that are binding at level $\lambda'$, the least number of checked calls is $\Theta(q\log M/\log^2B)$. If $M\le B^{O(1)}$, this is $\Theta(q/\log B)$, and the same order holds among all oblivious binding schemes with $`p<2^{q-\lambda'}`$.

So for strings of polynomial length in this range, correlating the checks gains at most a constant factor.

*Proof.* For the upper bound, take $\theta=1$ and a wallet challenge of at most $2q$ bits. Then $b\le B+3q+1$, $X=b/16+O(\log B)$ and $C\ge 5B/6$, and the hypotheses of Theorem 6 hold for large $q$, with $a=\Theta(\log^2B/q)$. So $v=O(q\log M/\log^2B+q/\log B)$, in which the first term dominates, and $`p<M`$. Good maps exist by Lemma 5, and Theorem 5 applies.

For the lower bound, take $q_0=0$, $Q=2^{q-\lambda'}$ and $\delta=2^{-\lambda'}$, so that $\varepsilon=3\cdot 2^{-\lambda'}$, with the budget $\kappa=(M-2q)/B\ge\max(q-1,M/(2B))$. By Theorem 1, either $v>\kappa/4$ or $(v-1)\log B\ge\lambda'-3$. So $v=\Omega(q/\log B)$ for any oblivious checks. This gives the corollary's last claim, and settles the case $M\le B^4$. Now let $M>B^4$. If $v>B^2$ we are done, since $q\log M\le q^2$. Otherwise $\log(Bv)\le 3\log B$ and $\log(\kappa/v)\ge\log M-3\log B-1\ge(\log M)/4-1$, and Theorem 2 gives the bound. ∎

The constants do not match. With $\theta\to\infty$, $\log^2B\le\lambda'$ and $\log M\gg\theta\log B$, Theorem 6 gives $(2+o(1))\lambda'\log M/\log^2B$ calls, as in the rough count, while Theorem 2 has $\log^2(Bv)$ in the denominator. The corollary also needs some grinding, since its range is empty at $\lambda'=q$. And Theorem 6 needs wider calls than ours, so at $C=640$ we find shapes by search.

## F. Parameters

All the figures here are for $B=768$ and $q=128$. They are computed in floating point, except where a proof in Lean is named.

### Lower bounds

Each entry is a number of checked calls that a scheme needs, even at the list rate $\Lambda=2^{40}$. The last five columns are the lengths $M$ of the opening table.

| Checks | Theorem | Total calls | $\lambda'$ | $2^{16}$ | $2^{17}$ | $2^{19}$ | $2^{21}$ | $2^{23}$ |
|-|-|-|-|-|-|-|-|-|
| Any oblivious | 1 | $`p<2^{43}`$ | 84 | 14 | 14 | 15 | 15 | 15 |
| | 1 | $`p<2^{24}`$ | 104 | 16 | 17 | 18 | 18 | 18 |
| | 1 | $`p<2^{24}`$ | 128 | 17 | 17 | 18 | 18 | 18 |
| Independent | 2 | $`p<2^{43}`$ | 84 | 19 | 21 | 25 | 29 | 33 |
| | 2 and 3 | $`p<2^{24}`$ | 104 | 23 | 24 | 29 | 35 | 40 |
| | 2 and 3 | $`p<2^{24}`$ | 128 | 26 | 28 | 33 | 39 | 45 |
| | 3 | $p\le 2^{40}$ | 104 | 21 | 22 | 26 | 31 | 35 |
| | 3 | $p\le 2^{40}$ | 128 | 25 | 26 | 31 | 36 | 42 |
| Independent, salted game | 4 | $p\le 2^{20}$ | 84 | 34 | 37 | 46 | 57 | 69 |
| | 4 | $p\le 2^{28}$ | 84 | 33 | 36 | 44 | 55 | 66 |
| | 4 | $p\le 2^{40}$ | 84 | 31 | 34 | 42 | 52 | 62 |

The salted rows show that salts have a price. With 44 bits of grinding, the cascade checks 42, 47 and 52 calls at the three longest lengths. No scheme with independent checks and $p\le 2^{28}$ can match those counts and be binding in the salted game.

[The script](../../code/short-proofs/spot-check-binding-calls/floors.py) uses these budgets.

- *One attempt (Theorems 1 and 2).* Take $\kappa=\lfloor(M-174)/B'\rfloor$. At $\lambda'=84$, take $Q=2^{44}$ and the largest $q_0$ with $\kappa 2^{q_0}\le 2^{43}$, which gives $B'$ from 732 to 739 and $R=82.98$. At $\lambda'=104$ and 128, take $Q=2^{24}$ and $q_0=0$, which gives $R=102.98$ and 103.97. In Theorem 1, take $m=1-2v/\kappa$.
- *Many attempts (Theorems 3 and 4).* Take $\kappa=\lfloor(M-180)/B'\rfloor$ and the largest $q_0$ with $\kappa 2^{q_0}\le 2^{119}$, which gives $B'$ from 656 to 663.

For Theorems 2 to 4, the bound on $v$ is one more than the value of a dual solution of Section C's linear program, rescaled to be feasible. We round it up, except that a value less than 0.1 above an integer is rounded down, to allow for numerical error. We also [compute Theorem 1's margins](../../code/short-proofs/spot-check-binding-calls/checks/margins.py) at 30 digits. The thinnest is for the entry 17 at $\lambda'=128$ and $2^{16}$ bits, which has 0.01 bit to spare.

### Shapes

Each row below is one shape that meets the window condition, for any length $M$ up to the one shown, whose logarithm is rounded down. With its maps and oracles, a shape serves one such $M$. Shorter strings can be padded injectively to $M$ bits, for example with a 1 and then zeros, or given their own shape as in Proposition 1(b). The shapes come from local search, so better ones may exist.

| $\lambda'$ | Checked calls $v$ | $\log M$ reached | Total calls $p$ | Digest bits | Batch challenge bits |
|-|-|-|-|-|-|
| 84 | 34 | 16.28 | 3,939 | 50,042 | 174 |
| 84 | 37 | 17.21 | 8,955 | 100,158 | 207 |
| 84 | 42 | 19.03 | 33,593 | 331,133 | 276 |
| 84 | 43 | 19.06 | 22,485 | 204,100 | 275 |
| 84 | 47 | 21.22 | 163,583 | 1,450,832 | 358 |
| 84 | 52 | 23.27 | 684,578 | 6,134,351 | 447 |
| 104 | 39 | 16.16 | 3,547 | 48,384 | 197 |
| 104 | 50 | 19.02 | 38,220 | 378,097 | 326 |
| 128 | 45 | 16.18 | 3,200 | 40,221 | 226 |
| 128 | 49 | 17.10 | 8,067 | 93,722 | 273 |
| 128 | 58 | 19.01 | 31,311 | 314,458 | 380 |
| 128 | 65 | 21.04 | 152,149 | 1,452,339 | 496 |
| 128 | 73 | 23.26 | 702,096 | 6,227,302 | 632 |

The last column is $\log\prod n_s$, rounded to the nearest bit. No product is a power of two, so a string of fixed length cannot name the calls with the exact uniformity that Theorem 5 assumes. Suppose that no tuple of calls is named with more than $1+\zeta$ times its uniform probability. Then a transcript passes with at most $1+\zeta$ times its probability under uniform checks, and the term $N2^{-\lambda'}$ grows by that factor. Reducing a string of the listed length modulo $\prod n_s$ gives $\log(1+\zeta)$ [from 0.1 to 1.0 bit](../../code/short-proofs/spot-check-binding-calls/examples.out). With 16 more bits, $\zeta$ is below $2^{-15}$. Rejecting the strings beyond the last whole multiple of $\prod n_s$ then removes the factor, and the aggregator must draw again with probability below $2^{-15}$.

The cascade checks 1.6 to 1.8 times as many calls as our best lower bound for independent checks without salts. At $\lambda'=84$, each doubling of $M$ adds 2.6 calls to the cascade on average, and 2.0 to the lower bound.

The 42-call shape is typical. It opens with six strata of 2,886 calls with 10-bit digests. Twelve more fall from 2,679 calls to 148, with digests of 7 to 10 bits. Then come twenty small strata, of 8 to 70 calls with 9 to 27 bits, and at the end three single calls of 52 or 53 bits. [All 13 shapes](../../code/short-proofs/spot-check-binding-calls/shapes.txt) are listed with the code.

Consider the free maps without spot checks. If each stratum is a single 134-bit call, every call is checked, and $o_s=4$, $\Sigma_s(1)=0$ and $\Sigma_s(0)=134$. When all calls in a window have $c_s=1$, the sum defining looseness is at most $M-636J+134$ for $T=0$ and 138 otherwise, with the replacement. Whenever $M\le 636J+432$, neither exceeds $C-X=566$, and hence any loose window contains a call with $c_s=0$. Such a call contributes $-134=-(\ell+1)$, and with it the window condition holds for $\theta_T=1/\lambda'$. This case is also proved in Lean. For $2^{19}$ bits this means 825 calls, compared with 1,024 for an ordinary chain. At 636 bits per call, the construction comes close to the rate $B-q=640$ that [Stam](https://doi.org/10.1007/978-3-540-85174-5_22)'s bound permits a collision-resistant hash, a bound that [Steinberger, Sun and Yang](https://eprint.iacr.org/2012/451) proved.

### Checking the window condition

There are too many vectors $(c_s)$ to try, but looseness and the moment bound are both sums over strata, so the question is a knapsack problem. Fix $\theta$, and divide $\ell+\theta\lambda'$ into 3,000 steps. Give each pair $(s,c)$ a *loss*, which is minus its term in the window condition, rounded down to whole steps. A cheater wants a loose window whose total loss is below 3,000.

Going backwards from $s=J$, [a dynamic program](../../code/short-proofs/spot-check-binding-calls/window.py) finds the largest value of $`\sum_{s>T}(\Sigma_s(c_s)+o_s-Cc_s)`$ for each total loss, with and without the replacement. The condition holds at $T$ if, for one of 30 values of $\theta$, no base then gives the cheater such a window. Large counts $c$ are grouped in intervals and rounded in the cheater's favor. The $\Sigma_s$ are exact integers, and the moments are summed term by term, with a Chernoff bound for the tail.

All 13 shapes also pass [on a finer grid](../../code/short-proofs/spot-check-binding-calls/checks/window_fine.cpp). Their tightest windows with $T\ge 1$ have only 0 to 19 bits of potential to spare, so a change to $C$, $X$, $\ell$ or $o_s$ calls for a new search.

Those two programs give the lengths in the table. [A checker in Lean](../../lean/short-proofs/spot-check-binding-calls/WindowCheck.lean) proves the condition for all 13 shapes, at every length up to 6,300 bits above the shape's power of two. It works in integers, its soundness is a theorem, and the kernel runs it. For an integer $\theta$, the moments $`F_{\theta}(c)=\mathbb{E}[(c+\mathrm{Bin}(n-c,\rho))^{\theta}]`$ obey $`F_{\theta+1}(c)=cF_{\theta}(c)+(n-c)\rho F_{\theta}(c+1)`$. The checker computes them exactly at small counts, and bounds them by $(c+\theta+n\rho)^{\theta}$ at large ones. The windows among the small strata are tight, and there the checker solves the knapsack problem at $\theta=1/128$, with Jensen's inequality for the moments. For the other windows a Lagrange multiplier on looseness is enough, which leaves one maximum per stratum. [A script](../../code/short-proofs/spot-check-binding-calls/certificates.py) chooses the exponents and multipliers.

### Costs outside the count

**Calls outside the circuit.** Both the wallet and the aggregator make all $p$ calls. Proving one call with [our binary-field prototype](../zero-knowledge/hiding-binary-iop.md) averages [42 to 143 µs](../recursion/foreign-object-absorption.md). Batched calls cost 12 ns apiece in [one prototype](multiplicity-code-binding.md) and 15 ns in [another](../sets/coupled-short-tags.md). From these figures we estimate that a checked call is as costly as 2,800 to 12,000 calls outside the circuit. If the aggregator does not grind, its $p$ calls then amount to some 13 to 54 checked calls at $2^{21}$ bits, a length at which it checks 65, and to 59 to 251 at $2^{23}$, where it checks 73. Checking more can thus be worthwhile. The 43-call shape costs the aggregator 51 in total at a ratio of 2,800, and the 42-call shape costs it 54.

**Grinding.** These totals are per string and leave out the grinding, which the batch shares. At the same ratios, 44 bits of grinding [cost as much as](../../code/short-proofs/spot-check-binding-calls/examples.out) 1.5 to 6.3 billion checked calls. At $2^{19}$ bits they save 16 to 18 per string against the 58-call shape, so by this count they pay only once a batch has about 93 to 350 million strings. With 24 bits, the 50-call shape saves 5.5 to 7.4 per string, and the batch needs about 190 to 1,100 strings.

**The maps.** Their output runs to $pB$ bits, or 26 million for the 42-call shape. Were they dense and linear, they would have $B$ rows to a call and a column to each bit of its prefix, giving [$1.8\cdot 10^{13}$ entries](../../code/short-proofs/spot-check-binding-calls/examples.out) altogether, and for such maps we do not know Lemma 5.

**The aggregator's proof.** For each string the aggregator commits to the digests, which in most of our shapes total 0.6 to 0.8 times the string's length. It then proves $J$ lookups among them and $J+1$ evaluations of maps. For each batch it draws a batch challenge of 174 to 632 bits, or 16 more to make the positions nearly uniform, and grinds through $2^{128-\lambda'}$ hashes. At 12 ns per hash, 24 bits of grinding take 0.2 s, against about 60 core-hours for 44.

**The wallet challenge.** The lists may hold $16(Q+1)$ strings after $Q$ queries, so the bound of Proposition 1(a) loses 4 bits, or 5 with a common field. The surrounding proof must make these up to stay at $2^{-128}$ per query.

**Explicit schemes.** [Those built on codes](multiplicity-code-binding.md) need no free maps, and bind to a single string. At $\lambda'=84$ they bind 573,440 bits, with answers of up to 512 bits. As the encoding grows from 16 to 1,024 times the length of the string, a scheme on Reed–Solomon trees falls from 175 checked calls to 130, and one with short digests over a prime field from 160 to 108. At a similar cost outside the circuit, the latter checks 135 calls and makes 26,600, where the cascade checks 42 and makes 33,593.

## G. Limits and open problems

**Efficient maps.** The main question is whether there are good maps that can be evaluated. We know no concrete function that is provably good.

**The gaps.** At $2^{19}$ bits and $\lambda'=84$, the best scheme with independent checks and $`p<2^{43}`$ has between 25 and 42 checked calls. Is Theorem 5 tight to within a few bits on some shapes that meet the window condition? For correlated checks, we lack a form of Theorem 1 with many attempts, so its entries at $\lambda'=128$ see only 104 bits.

**Correlated checks (a sketch).** For very long strings, a tree should beat every scheme with independent checks. The string fills $M/B$ inputs. Encode it with a Reed–Solomon code into $(M/B)^2$ of them, and hash these in a ternary tree with $2q$-bit nodes. The strings that agree with a little more than a $\sqrt{B/M}$ fraction of the leaves form a short list, by [the Johnson bound](../../06-short-proofs.md), so about $2\lambda'/\log(M/B)$ random paths should bind $u$ to that list. Each path has length $2\log_3(M/B)$. The logarithms cancel, leaving $O(\lambda')$ calls as long as $\log M=O(\lambda')$. This is below the order of Corollary 1 only when $\log M\gg\log^2B$. Between $M=B^{O(1)}$ and that range, the best order for oblivious checks is open.

**What the lower bounds exclude.** They give each call its own oracle, and they need perfect completeness. They also need the batch challenge alone to pick the checked calls. That leaves out a scheme that reads labels or positions from an answer $y_i$, as when the wallet opens Merkle paths before $\beta$, or ends with rounds of folding. Checks that are drawn without replacement, or not uniformly, get only Theorem 1. [Our bounds for canonical set digests](../sets/canonical-set-digests.md) cover all these cases in a related game, and it is open whether they transfer to this one.

**From binding to proofs.** Our attack outputs a random string outside the list, and it would take further hypotheses to turn that into a false proof in a surrounding system. On the other side, Theorem 5 has an ideal commitment and an ideal batch challenge. Composing it with a real commitment, with a batch challenge derived by hashing, and with recursion is open. Nor does the cascade make $\beta$ a function of $u$. A transcript with one wrong digest in a large stratum gives another $\beta$, and almost always passes.

**Quantum queries.** We have no quantum form of Theorem 5. The attacks are classical, so the lower bounds also apply to a scheme that claims the same error against quantum attackers. We have not computed them for the weaker claim $Q^22^{-q}$.

## H. Lean and code

[The Lean files](../../lean/short-proofs/spot-check-binding-calls/) contain the cores of both sides: Lemmas 1 to 5 and Theorems 1, 2 and 5, in the forms given after each, and the window condition for the shapes of Section F. Theorems 3, 4 and 6, Proposition 1 and Corollary 1 have paper proofs only. The tables come from [the code](../../code/short-proofs/spot-check-binding-calls/), and the same code tests Lemma 2(a), 2(b) and the first term of 2(e) exhaustively on small random schemes.

## I. Related work

The closest lower bounds that we know are for succinct arguments in the random-oracle model. [Chiesa and Yogev](https://eprint.iacr.org/2020/1427) give asymptotic evidence that a verifier must make many oracle queries. [Haitner, Nukrai and Yogev](https://eprint.iacr.org/2022/178) build on this to bound the length of arguments with salted soundness, and [Chayet, Haitner, Marty and Yogev](https://eprint.iacr.org/2026/2237) bound that of signatures. Both rest on the theorem on high-entropy distributions that we met at Theorem 4, which starts from a bound on lost entropy like that of Lemma 2(a). The cascade lies outside these bounds. It relies on answers that cannot be resampled, and it is not an argument system, since the surrounding proof commits to the transcript.

A single stratum hashes the symbols of an encoding, and relies on *list recovery*: few codewords have many of their symbols in any small set. [Maurer and Tessaro](https://eprint.iacr.org/2007/229) use this property, under another name, to extend the domain of a public random function. [Haitner, Ishai, Omri and Shaltiel](https://doi.org/10.1007/978-3-662-48000-7_9) build a collision-resistant hash from one round of parallel calls on the symbols of such a code, and show that constructions of their type need list recovery. [Komargodski, Naor and Yogev](https://eprint.iacr.org/2017/486) and [Bitansky, Kalai and Paneth](https://eprint.iacr.org/2017/488) use it with multi-collision-resistant hashes, and also bind to lists. [Holmgren, Lombardi and Rothblum](https://eprint.iacr.org/2021/286) use it to instantiate Fiat–Shamir, and [Yamakawa and Zhandry](https://eprint.iacr.org/2022/434) for a quantum advantage from a random oracle.

The cascade's other ingredients have precedents too. [Cohen and Pietrzak](https://eprint.iacr.org/2018/183) spot-check hash values that depend on earlier ones, in their proofs of sequential work. [Chiesa and Yogev](https://eprint.iacr.org/2021/281) shorten the digests in a Merkle tree, and [Yu et al.](https://eprint.iacr.org/2019/1139) encode each layer of a tree with full digests. For hashing with no spot checks, [Chakraborty and Nandi](https://eprint.iacr.org/2024/1095) bound the calls of linear modes that preserve collision resistance.

Three other pages of these notes count calls in neighboring games.

- [Coupled short tags](../sets/coupled-short-tags.md) builds a 256-bit set digest from the strata, with the positions to check derived by hashing. It ends by hashing a *pin*, the string's value as a polynomial at a random point, which singles out one member of the list. At $2^{21}$ bits and without grinding, that takes 72 calls, against 65 here for a list. The lower bound there for independent checks is 37 calls, in a wider model where calls may share an oracle, and for an attacker with spare nonces to redraw the positions. Here it is 39.
- [The page on canonical set digests](../sets/canonical-set-digests.md) extends the coupling of Lemma 2(c), there called *soft planting*, to shared oracles and adaptive checks, and mixes attacks at several scales. To tie a uniform set of about $2^{21}$ bits to a 256-bit digest, a checker there needs 28 calls for error $2^{-128}$ per attempt, and a deterministic one needs 22 to 24 against $2^{127}$ queries. The first figure is under 5 bits per call. Theorem 1 allows 6.3 for all calls but one, and it gives 18 calls because with $Q=2^{24}$ it sees only 104 of the 128 bits (Section F). The games differ in the length of the digest, in lists and in the price of a retry, and we do not know whether Theorem 1 is tight in its own.
- [The bounds for checking an object against its digest](../recursion/foreign-object-absorption.md) assume a small *fan-in*, the number of earlier answers that one input may depend on. At fan-in 3 and without grinding, a set of about $2^{21}$ bits needs 81 calls. The cascade lies outside that class, because every input depends on all the earlier strata, although its calls are no wider. Asymptotically, Theorem 6 with $q=\lambda'=\lambda$ and $B=6\lambda$ gives $O(\lambda/\log\lambda)$ checked calls for $M=\lambda^{O(1)}$, with non-uniform maps and binding to a list.
