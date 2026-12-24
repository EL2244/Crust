# Lower bounds for hash-based openings, one-time signatures and unions

[Tachyon](../../01-tachyon.md) commits to a set of thousands of values in 32 bytes, and [opens and merges such commitments](../../05-sets.md) by curve arithmetic. Hash-based replacements need long proofs or many hash calls, and hash-based signatures are long too. How much of that cost is forced?

We prove lower bounds for schemes built from a random oracle alone, against attackers with classical queries and unlimited computation. Suppose that committing, or generating a key, takes $N$ hash calls, that verifying takes no more, and that no honest party makes more than $2^{o(\lambda)}$. For a broad class of schemes, $\lambda$-bit security then asymptotically needs $\Omega(\lambda^2/\log N)$ bits to open $\lambda$ positions of a long vector from a short commitment, or to sign a $\lambda$-bit message. The same argument bounds the cost of merging two set commitments.

[Haitner, Nukrai and Yogev](https://eprint.iacr.org/2022/178) prove a bound of this order for openings, under a complexity assumption, and [Chayet, Haitner, Marty and Yogev](https://eprint.iacr.org/2026/2237) prove one for signatures. Both take *non-adaptive* verifiers, whose calls are fixed by their input, and let the attacker redraw oracle answers. Here the attacker has only ordinary queries, and the verifier may be partly adaptive.

## The idea

Take a simple one-time signature. The public key lists the hashes of $N$ secrets, of $a$ bits each. A hash of the message selects $J$ of the secrets, and the signature reveals them.

A forger has two obvious strategies. It can find all the secrets by brute force, with $N2^a$ queries. Or, having seen one signature, it can try messages until another selects the same secrets, which takes at most about $N^J$ tries. So to withstand $T$ queries, with $T$ far above $N$, the scheme must reveal about $\log T/\log N$ secrets of about $\log T$ bits each. That is $\log^2T/\log N$ bits in all.

The two strategies have counterparts in schemes with no such visible structure. Think of the key generator or committer as a *hidden run* that asks the oracle at $N$ points. Roughly, the attacker takes three steps.

1. **Learn the likely points.** Ask every point that the hidden run has asked with probability above $2^{-a}$, given what is known so far. This takes about $N2^a$ queries.
2. **Add the unlikely points that one honest proof needs.** The verifier may share further points with the hidden run. Each is so hard to guess that the proof must spend about $a$ bits to lead the verifier to it. So a proof of $Ja$ bits involves only about $J$ of them.
3. **Resample.** Draw a fresh hidden run that agrees with everything learned, inventing its other oracle answers, and use it to prove a fresh claim. If the verifier meets no invented answer, it accepts. About $N^J$ tries are enough.

The first step is the learner from [Barak and Mahmoody's](https://eprint.iacr.org/2008/032) bound on key agreement, and the third comes from [their bound on signatures](https://eprint.iacr.org/2008/033). Most of our work is in the second.

The obstacle there is that a verifier can be led to a point by oracle answers, as well as by the proof. Answers that the hidden run also received, as along its Merkle paths and hash chains, do no harm. Nor do answers in a domain that the hidden run never uses. That leaves *steering calls*: calls at points that the hidden run could have asked but did not, whose answers guide later calls. For openings, we show that each is worth at most 1.6 bits of proof. For openings and signatures alike, we can allow any number of them if they come in $D$ rounds, at the price of a factor $O(D+1)$ in the bound and in the least $\log T$ for which it holds.

## What it gives

The figures here are for 128-bit security and deterministic verifiers, with perfectly complete openings and signatures. The prover may make about $2N$ further calls, or $N$ when it gives advice. Section F computes the figures and gives their full conditions. A length is *ruled out* if no scheme that meets the conditions is secure at that length.

**Openings (Theorem 1, Corollary 4).** Take a 32-byte commitment to a polynomial with $2^{13}$ coefficients in a 256-bit field, and a verifier with $2^{10}$ calls, none of them steering. If the prover can choose the evaluation point, proofs of 1,211 bits are ruled out at $N=2^{13}$, and proofs of 352 bits at $N=2^{24}$. If any number of the calls may steer, in one round, the first figure falls to 95. If instead the verifier draws the point once, it falls to 153. In both cases the second bound is vacuous. Known openings are far longer: for $2^{18}$ to $2^{20}$ coefficients, [Arnon, Chiesa, Fenzi and Yogev](https://eprint.iacr.org/2024/1586) report 104 to 252 KiB for WHIR in the Johnson regime.

**One-time signatures (Theorem 5).** The bound holds however long the public key is. A known scheme that reveals subsets of secrets meets it up to a constant when $T\ge(Nz)^8$ and $d^2\le N\le\min(|\mathcal{M}|,T)$. Here $z$ is the number of the signer's further calls plus twice the verifier's, $d$ is the size of its subsets and $\mathcal{M}$ the set of messages. With $N=2^{10}$, 88-bit messages and 32 verifier calls, none of them steering, signatures of 760 bits are ruled out. The subset scheme takes 1,560, with the smallest subsets that index the messages (12 secrets of 130 bits), and its key takes 16.8 kB.

**Checking a union (Theorem 6).** Let a set's digest be *canonical*, meaning that it depends on the set alone. A checker gets three digests and the true sizes of the sets, and decides whether the third set is the union of the other two. Its witness may have any length, so we count its calls. Take sets of up to 8,191 elements, 32-byte digests and a hash from 768 to 256 bits. A stateless checker that nearly always accepts a random split into halves needs at least 60 calls at $N=2^{13}$, and 51 at $N=2^{24}$. The 51 falls to 49 if another check keeps the two input sets disjoint. The bounds of 60 and 51 come to 20 and 17 calls per digest, while [a non-explicit construction](../sets/coupled-short-tags.md) takes 72, without grinding, to tie a set that the attacker chooses to its 32-byte digest.

**Merging with short advice (Theorem 7).** A merger holds a short state in place of one set, and the other set in full. With some advice from a prover, it must output the digest of their union, again for a random split. At the same capacity, with a state of 1 kB and 64 calls, advice of 1,295 bits is ruled out at $N=2^{13}$, and advice of 398 bits at $N=2^{24}$.

The last two results are partial evidence for [Conjecture 4](../../13-open-problems.md), that no post-quantum canonical commitment to a set of 8,192 elements fits in 1 kB, merges with 100 bytes of advice and opens in 50 calls. They reach its figures only in narrow ranges. In particular, we count the calls for a union rather than an opening, and for 1 kB digests the bounds of 60 and 51 calls fall to 49 and 29.

All these bounds concern one claim, decided on the spot. They say nothing about the marginal cost of a claim that is batched with others, or carried forward in an accumulator.

## A. The model

The oracle $H$ is a uniformly random function from a finite set of *points* to $`\{0,1\}^{\sigma}`$, and $u=2^{-\sigma}$ is the probability of any one answer. There is no inverse oracle, so the model covers neither an ideal cipher nor a random permutation, such as the one inside a sponge. We say that honest algorithms make *calls* and attackers make *queries*. Both are classical, and no algorithm asks a point twice.

An attacker is charged for its queries and computes for free. So the theorems do not apply to commitments or hashes that rest on a computational assumption. We write $\mathrm{adv}(T)$ for the best success probability with $T$ queries, and a scheme has *$`\lambda`$-bit security* if $`\mathrm{adv}(T)<T/2^{\lambda}`$ for all $T\ge 1$.

Every string whose length we count has a fixed length. A string of at most $\beta$ bits pads injectively to $\beta+1$ bits, so every statement holds for variable lengths with each length raised by one. Throughout, $\log$ means $\log_2$. The symbols of sections A and B serve the whole page, while sections C, D and E each add their own and may reuse a letter.

### Views

To resample the hidden run, the attacker needs an exact record of what the new run must agree with. We call that record a view. An attacker on a commitment has made the hidden run itself, and knows all of it. It keeps the view small on purpose, so that resampling will produce something different.

Let $Z$ be public data, and let $S$ be a hidden input, including any randomness, with prior distribution $\mathrm{pr}(S\mid Z)$. Both are independent of $H$. The *hidden run* is a deterministic computation on $S$. It asks at most $N$ distinct points $p_1,p_2,\ldots$ and receives the answers $y_1,y_2,\ldots$. We write $W$ for $S$ together with this transcript, and $Q$ for the set of its points. The points of $Q$ are the *members*.

A *view* $c$ starts as $Z$ and grows by three kinds of move. Each move is chosen by a rule that reads only $c$.

- A *coin toss* appends fresh randomness, whose distribution may depend on $c$.
- An *ask* appends $H(p)$, for a new point $p$ determined by $c$. The points asked so far form the set $L$.
- An *output* appends a symbol drawn from a distribution $\kappa(\cdot\mid W,c)$. This is the only move that looks at the hidden run. Publishing the commitment is an example.

A process made of these moves is *nominal*, and we write $P$ for its distribution. Given the view, a point $p$ is a member with probability $w_p(c)=P(p\in Q\mid c)$, and its *surprise* is $s_p=\log(1/w_p)$. A *stage* is a prefix-free family of views, such as the views at which a given step begins.

The honest prover and verifier act after the hidden run. We model them by a *continuation* $\rho$, the transcript of an algorithm $\Phi^H(Z,W)$ with its own randomness. It designates a set $C$ of *checked* points among its calls, typically those of the verifier. No move of a nominal process reads $\rho$.

Every attack below is either a nominal process or a *tilted* process $`P^{*}`$, in which the attacker uses $W$ and $\rho$ to bias its own moves. We analyze a tilted process by bounding its ratio to $P$. Posteriors such as $w_p$ and $P(\cdot\mid c)$ are always those of $P$, even when the attacker is running $`P^{*}`$.

## B. Lemmas on views

### What a view knows

Let $\mathrm{Lik}(W,c)$ be the likelihood of the outputs in $c$, that is, the product of the values of $\kappa$ along $c$. Let $`\mathrm{Ref}_c`$ be the distribution of the run on $S\sim\mathrm{pr}(\cdot\mid Z)$, when it gets the answers of $c$ on $L$ and uniform answers elsewhere. The posterior is just $`\mathrm{Ref}_c`$ reweighted by the likelihood, with the normalizer $`\Xi(c)=\sum_W\mathrm{Ref}_c(W)\mathrm{Lik}(W,c)`$.

**Lemma 1 (posterior).** Given $(c,W)$, the oracle $H$ is uniform outside $Q\cup L$. Moreover,

```math
P(W\mid c)=\mathrm{Ref}_c(W)\,\frac{\mathrm{Lik}(W,c)}{\Xi(c)},\qquad P(c)=\chi(c)\,u^{|L|}\,\Xi(c),
```

where $\chi(c)$ is the probability of $Z$ and of the coin tosses in $c$. If $\mathrm{Lik}(W,c)/\Xi(c)\le 2^{h(c)}$ for all $W$, then $P(S\in\mathcal{A}\mid c)\le 2^{h(c)}\mathrm{pr}(\mathcal{A}\mid Z)$ for every set $\mathcal{A}$ determined by $c$.

*Proof.* Let $g$ be a table of oracle values that agrees with $W$ and $c$. Asks are deterministic given $g$, so $`P(W,c,g)=\chi(c)\,\mathrm{pr}(S\mid Z)\,\Pr[g]\,\mathrm{Lik}(W,c)`$. This does not depend on $g$ outside $Q\cup L$. Summing over $g$ gives $`\chi(c)\,\mathrm{pr}(S\mid Z)u^{|Q\setminus L|}u^{|L|}\mathrm{Lik}(W,c)`$, in which $`\mathrm{pr}(S\mid Z)u^{|Q\setminus L|}=\mathrm{Ref}_c(W)`$. The last claim holds because $S$ has its prior distribution under $`\mathrm{Ref}_c`$. ∎

We call $\log(\mathrm{Lik}/\Xi)$ the *leak*. As long as it stays well below the min-entropy of $S$, a resampled input is unlikely to be the original one.

### Learning the likely points

A *$`t`$-closure* keeps asking points $p\notin L$ with $w_p>t$ until none is left. The view is then *$`t`$-closed*. Each ask finds a member with probability above $t$, and there are at most $N$ members to find. So we expect at most $N/t$ such asks in total, however often the process closes its view.

**Lemma 2 (closures).** For real $y\ge 0$, the probability that all the $t$-closures of a process together ask more than $(y+1)N/t+2$ points is at most $e^{-y}$. We call this event an *overrun*.

*Proof.* Let $A_i$ be the event that the closures make an $(i+1)$-th ask, and let $L_i$ be the asked set just before it. Put $`f_i=\mathbb{E}[|Q\setminus L_i|;A_i]\le N\,P(A_i)`$, where $\mathbb{E}[X;A]$ means $\mathbb{E}[X1_A]$. The asked point is new, and is a member with conditional probability above $t$. Hence $`f_{i+1}\le f_i-tP(A_i)\le(1-t/N)f_i`$. Summing the first of these inequalities over $M=\lceil N/t\rceil$ steps gives $`MtP(A_{i+M})\le f_i\le Ne^{-it/N}`$. Take $i=\lceil yN/t\rceil$. ∎

### Resampling

A resampled run has to agree with the view, and the real oracle's answers will rarely make it do so. For example, it must arrive at the published commitment. So the attacker *plants* answers of its own in a private copy of the oracle. *Hard planting* invents every answer outside $L$. *Soft planting*, which only section D needs, keeps the real answer as often as the posterior allows.

Fix a view $c$ and a run $W$ whose $i$-th point $p_i$ is outside $L$. Let $P_i$ be the distribution of the answer $y_i$ given $c$, $S$ and the earlier answers. Then $`\iota_{p_i}=\log(P_i(y_i)/u)\le\sigma`$ measures how many bits of that answer are already determined. Write $\iota^{+}=\max(\iota,0)$.

We first plant in an idealized oracle $H_0$, which is $H$ with fresh uniform values on $Q\setminus L$. Draw $S'\sim P(S\mid c)$ and run on $S'$, using the known answer at each point of $L$. At a point $`p'_i\notin L`$, proceed in one of two ways.

- **Hard planting** draws the answer from $P_i$ without reading $H_0$. The point counts as *planted*.
- **Soft planting** reads $`y=H_0(p'_i)`$ and keeps it with probability $\min(1,P_i(y)/u)$. Otherwise it draws the answer with probability proportional to $(P_i-u)^{+}$, and the point counts as planted.

Let $W'$ be the resulting run, and let $H'$ be $H_0$ with the transcript of $W'$ written over it.

**Lemma 3 (planting).** Under either kind of planting, $(W',H',c)$ has the distribution of $(W,H,c)$, and $H'=H_0$ outside the planted points. Given $c$, the triple of $W'$, $H'$ and the set of planted points is independent of $W$. Under soft planting, given $(W',H',c)$, the run's points outside $L$ are left unplanted independently, each with probability $2^{-\iota^{+}}$.

*Proof.* Given $(c,W)$, the oracle $H_0$ is uniform outside $L$, by Lemma 1. Each $`p'_i`$ is new, so the value $y$ read there is uniform given the past. Soft planting therefore keeps an answer $y'$ with probability $\min(u,P_i(y'))$. It plants with probability $1-\sum\min(u,P_i)=\sum(P_i-u)^{+}$, and so plants the answer $y'$ with probability $(P_i(y')-u)^{+}$. The two cases add up to $P_i(y')$, and later steps read only the answer.

So, given $(c,W)$, the run $W'$ has probability $`P(S'\mid c)\prod_iP_i(y'_i)`$, its points are planted independently, and $H_0$ is uniform outside $Q'\cup L$, where $Q'$ is the point set of $W'$. None of this depends on $W$, and Lemma 1 identifies it as the posterior. Hard planting is the same computation with every point planted. ∎

The attacker needs its proof to be accepted under the real oracle, so it plants in $H$ itself. At a closed view this makes little difference, because it is unlikely to stumble on a member.

Fix an event $E$, such as acceptance by the verifier, that is decided by $W$, $\rho$ and an initial view $c_0$. A *retry* at a $t$-closed view $c$ plants with $H$ in place of $H_0$, and then runs $\Phi^{H'}(Z,W')$ with fresh randomness to get $\rho'$. Let $z$ bound the number of points that it asks of $H$. Its randomness and answers join the view, and a closure follows. The retry *passes* if $E$ holds for $(c_0,W',\rho')$ and no checked point is planted. On a pass, $H'=H$ on every checked point, so the real verifier behaves just as the simulated one did.

By Lemma 3, a retry looks like the original run. So we can estimate its prospects from the original run, through

```math
Y(c)=1_E\,1_{C\cap Q\subseteq L}\quad\text{(hard planting)},\qquad Y(c)=1_E\,2^{-I(c)}\quad\text{(soft planting)},
```

where $`I(c)=\sum_{p\in C\cap Q\setminus L}\iota_p^{+}`$.

**Lemma 4 (retry).** A retry at $c$ passes with probability at least $(1-zt)\mathbb{E}[Y(c)\mid c]$. Suppose that $`zt<1`$, and that at time $s$ the process retries with a probability $\pi_s$ determined by its view $c_s$. Let $F_s$ be the event that no retry before time $s$ passed, and let $B_s$ be any event determined by $c_s$. Then

```math
\sum_s\mathbb{E}[\pi_sY(c_s);F_s,B_s]\le\frac{P(\text{the first pass is at a time }s\text{ with }B_s)}{1-zt}.
```

*Proof.* Couple the retry with the same procedure on $H_0$. By Lemma 3, the latter passes with probability $\mathbb{E}[Y\mid c]$. Its outcome, and the at most $z$ points that it reads outside $L$, are independent of $W$ given $c$. So each of those points is a member with probability at most $t$, and if none is, the two procedures coincide. For the sum, $F_s$ is determined by $c_s$, so each term is at most $P(F_s,B_s,\text{pass at }s)/(1-zt)$. These events are disjoint. ∎

### Flags

We will charge a proof for the surprise of the members that it leads to, so the posterior must not be badly misled. A coincidence can mislead it. Suppose that the view predicts the answer $y$ at $p$ in case $p$ is a member, and that $p$ is a non-member whose answer happens to be $y$. Asking $p$ then convinces the view that $p$ is a member, and the true members may look far more surprising afterward. This is rare, but its effect is large enough to spoil the exponential moment that we need.

The remedy is to let the hidden run confirm most of the suggestive answers that are real. An answer left unconfirmed then proves little.

Fix a threshold $x_0>1$. When the view $c$ asks $p$ and gets $y$, put $w=w_p(c)$, and let $x=x_p=P(H(p)=y\mid c)/u$ measure how strongly that answer was expected. An ask *with flags* is followed by an output. If $x>x_0$ and $p$ is a member, the output is a *flag* with probability $(x-x_0)/(x-1+w)$, which is at most 1. In every other case it is *silence*. An ask without flags is the case $x_0=\infty$.

Flags say something about the hidden run, so we must account for their leak. Define the *ask step* as $-\log(x-1+w)$ after a flag, and $-\log\min(x,x_0)$ after silence. It is determined by the view. The ask steps do not build up, provided that $x_0$ and some $`0<\vartheta<1`$ satisfy *condition (F)*:

```math
(x-x_0)(x-1)^{-\vartheta}+x_0^{1-\vartheta}\le 1+(1-\vartheta)(x-1)\quad\text{for all }x\ge x_0.
```

**Lemma 5 (flags).**

- (a) $P(y,\text{silence}\mid c)=u\min(x,x_0)$.
- (b) For every $W$, an ask together with its output raises the leak $\log(\mathrm{Lik}/\Xi)$ by at most the ask step. Any other output $o$ raises it by $\log(\kappa(o\mid W,c)/P(o\mid c))$, and a coin toss leaves it unchanged.
- (c) Under (F), or without flags, $\mathbb{E}[2^{\vartheta\cdot\text{step}}\mid c]\le 1$. So the probability that the running sum of ask steps ever exceeds $f/\vartheta$ is at most $2^{-f}$.
- (d) Condition (F) holds for $(x_0,\vartheta)=(3,1/2)$, and for $(2.004,0.1)$, $(2.107,0.25)$ and $(2.385,0.5)$.

*Proof.* (a) By Lemma 1, $P(y,p\notin Q\mid c)=u(1-w)$. Hence $P(y,p\in Q\mid c)=u(x-1+w)$ and $P(y,\text{flag}\mid c)=u(x-x_0)^{+}$. Subtract the last from $P(y\mid c)=ux$.

(b) The ratio $\mathrm{Lik}/\Xi$ equals $`P(W\mid c)/\mathrm{Ref}_c(W)`$. If $p$ is a member, the ask divides the numerator by $ux$ and the denominator by $u$. If not, it divides the numerator by $x$. An output multiplies the numerator by $\kappa/P(o\mid c)$, which is $x/(x-1+w)$ for a flag and at most $x/\min(x,x_0)$ for silence.

(c) The expectation is the mean, over uniform $y$, of $(x-x_0)^{+}(x-1+w)^{-\vartheta}+\min(x,x_0)^{1-\vartheta}$. This expression is at most $1+(1-\vartheta)(x-1)$, by (F) for $x\ge x_0$ and by concavity for smaller $x$, and the mean of $x$ is 1. Ville's maximal inequality for nonnegative supermartingales gives the tail bound.

(d) For $(3,1/2)$, put $r=\sqrt{x-1}$, so that (F) reads $r^2/2-r+2/r\ge\sqrt{3}-1$. Since $2/r\ge 2-r/2$, the left side is at least $r^2/2-3r/2+2\ge 7/8$. We check the other three pairs [by interval arithmetic](../../code/signing/opening-signature-floors/inequalities.py). ∎

### Naming the unlikely points

An unlikely member enters the view when the hidden run discloses it. A *name step*, made at a closed view, outputs either one point of $Q\setminus L$, called a *name*, or a *blank*. It outputs each $p\in Q\setminus L$ with a probability $\phi(p,c)$ that depends only on $p$ and the view, where these probabilities sum to at most 1 for every run. It then asks the named point and closes. Since $P(p\mid c)=w_p\phi$, a name raises the leak by exactly its surprise $s_p$. A blank raises it by at most $-\log P(\text{blank}\mid c)$.

The next lemma is the heart of the argument. It says that surprising members are as hard to guess as they look. In the simplest case, a fixed guess $v$ is a member with probability $2^{-s_v}$, so $\mathbb{E}[2^{s_v};v\in Q]\le 1$. The lemma extends this to a sequence of guesses, each disclosed before the next is judged, and made by algorithms that may read the oracle at non-members.

Let the process close $c_0$ and then make numbered name steps. Fix steps $`e_1<\ldots<e_j`$, where $e_j$ may be one past the last. Fix deterministic algorithms $\nu_1^H,\ldots,\nu_j^H$ that read $c_0$ and output the guesses $v_1,\ldots,v_j$. Let $c^r$ be the view before step $e_r$, with asked set $L^r$, and put $`s_r=s_{v_r}(c^r)`$ and $\phi_r=\phi(v_r,c^r)$. Let $U_r$ be the set of points outside $L^r$ that $\nu_r^H$ reads, and let $U=\bigcup_rU_r$. Finally, let $`\mathrm{Dom}=\{p:w_p(c_0)>0\}`$ be the set of points that the hidden run could have asked.

**Lemma 6 (naming).** Let $A$ be the event that step $e_r$ outputs $v_r$ for each $`r<j`$, that $v_j\in Q\setminus L^j$, and that $U\cap Q=\emptyset$. Then

```math
\mathbb{E}\Big[1_A\,2^{s_j}\prod_{r<j}\frac{2^{s_r}}{\phi_r}\prod_{p\in U\cap L^j}\frac{1}{\min(x_p,x_0)}\Big]\le 1.
```

The same holds with a further factor $1/\phi_j$, on the event that step $e_j$ also outputs $v_j$. On $A$, the set $U\cap L^j$ lies in $`\bigcup_{r<j}U_r`$ and in $\mathrm{Dom}$.

The last product is the price of letting the guessers read the oracle. Flags hold it to a factor $x_0$ for each point that is read and later asked. With $x_0=3$, that is less than 1.6 bits.

*Proof.* We show that the terms of the expectation are bounded by the probabilities of another experiment. Put $c=c^j$, and let $\psi$ be the restriction of $H$ to $U$. The points $v_r$, the sets $U_r$ and the weight that multiplies $1_A$ are functions of $(c,\psi)$. By Lemma 1, $H$ is uniform outside $Q\cup L^j$, so

```math
P(c,\psi,A)\le P(c)\,w_{v_j}(c)\,u^{|U\setminus L^j|}.
```

Write $P(c)$ as the product of the conditional probabilities of its moves. Step $e_r$ contributes $`w_{v_r}\phi_r`$. On $A$, a point of $U$ is a non-member, so it is never named or flagged. If it is asked at all, a closure asks it after it has joined $U$, and that move contributes $u\min(x_p,x_0)$ by Lemma 5(a). Multiplying by the weight therefore leaves $u^{|U|}$ times the probabilities of the other moves.

That is the probability of $(c,\psi)$ in the following experiment. Before step $e_r$, run $\nu_r$, and answer it from $L$, from stored values, or with a fresh uniform value that is then stored. At step $e_r$, output $v_r$. When a stored point is asked, replay its value and output silence. Draw all other moves from $P(\cdot\mid c)$, and stop at any view that $P$ never reaches. These probabilities sum to at most 1.

The second claim follows because, given $(W,H,c^j)$ with $v_j\in Q\setminus L^j$, step $e_j$ outputs $v_j$ with probability $\phi_j$. The last holds because $U_j$ misses $L^j$, and closures ask only points with $w_p>0$. ∎

### Targets and steering calls

The guessers that matter are pieces of the verifier. Let $\rho$ contain the run of a deterministic checker that makes $q$ calls. The *target* at a view is the checker's first call in $Q\setminus L$, and a name step that outputs the target is a *catch*. Successive catches have increasing indices among the checker's calls. Once there is no target, there is none at any later view, and this is the state that the attacker wants to reach.

*Naming algorithms* $\nu_1,\ldots,\nu_q$ take the checker's input. We require that on an honest run, whenever call $k$ is a member, $\nu_k^H$ outputs that call and reads only earlier calls of the checker. When call $k$ is the target, the earlier calls that are members all lie in $L$. So whatever $\nu_k$ reads outside $L$ is a non-member, as Lemma 6 needs.

The *steering calls* of an honest run are the points of $\mathrm{Dom}\setminus Q$ that these $\nu_k$ read, and $q'$ is a bound on their number. Running the checker up to call $k$ is always a naming algorithm, so we can always take $q'\le q-1$.

A non-adaptive checker has $q'=0$. Merkle paths and hash chains inside the hidden run add nothing to $q'$, because their points are members. Fiat–Shamir calls in a domain that the hidden run never asks add nothing either. But paths and chains that the opener or signer builds later do count, unless their addresses put them outside $\mathrm{Dom}$. They arise in low-degree tests and in the lower layers of certification trees.

## C. Openings and one-time signatures

### The opening game

One game covers both vector and polynomial commitments. A message $m$ is drawn from a fixed prior. A *request* $I$, such as a set of positions or an evaluation point, also has a fixed distribution, and asks for the value $`v=f_I(m)\in\{0,1\}^{\omega}`$. Public parameters are independent of $H$, and the scheme has three algorithms.

- $\mathsf{Com}^H(m;r)$ is the hidden run. It asks a set $Q$ of at most $N$ points, and outputs a commitment $`cm\in\{0,1\}^{\alpha}`$.
- $\mathsf{Open}^H(W,I)$ may be randomized. It makes $q_O$ calls outside $Q$, and outputs a proof $`\pi\in\{0,1\}^{\beta}`$.
- $\mathsf{V}^H(cm,I,v,\pi)$ is deterministic and has no secret key. It makes $q$ calls, with $1\le q\le N$, and always accepts an honest run.

Put $z=q_O+2q$. The verifier can be led to a member by the value as well as by the proof, so the length that counts is $\mu=\beta+\omega$. The initial view is $c_0=(cm)$, so $\mathrm{Dom}$ is the set of points that $\mathsf{Com}$ can ask on its way to $cm$.

A resampled message is useful only if it gives a different value. So we suppose that each message $m'$ has a *ball* of nearby messages, with prior probability at most $2^{-k}$, and that $\Pr_I[f_I(m)=f_I(m')]\le\delta$ for every $m$ outside the ball.

The attacker commits honestly to $m$ and then chooses $I$. It wins if $\mathsf{V}^H(cm,I,v',\pi')$ accepts for a value $v'\ne f_I(m)$. Together with the honest opening at $I$, a win violates position binding or evaluation binding. The scheme is *$`(T,\varepsilon)`$-binding* if $\mathrm{adv}(T)\le\varepsilon$.

**Steering rounds.** A verifier with many steering calls may still make them in few rounds. Suppose that the calls of $\mathsf{V}$ come in rounds, and that some calls are *marked*. The calls of a round, and their marks, must be functions of the input and of the answers to marked calls in earlier rounds. In particular, later answers cannot change a mark. We let $D$ bound the number of rounds of an honest run that have a marked call in $\mathrm{Dom}\setminus Q$. In this setting, $\nu_k$ reads the marked calls of the rounds before that of call $k$.

### The bound for openings

The attack follows the three steps that we began with. It closes at $2^{-a}$, catches up to $J$ targets, and makes $K$ retries. It spreads its catches over $M$ name steps, and the other steps disclose random members. A nominal process, which discloses only random members, makes each of those catches by luck with probability about $M/(NJ)$, and all of them with the probability that we call $2^{-\Lambda}$. That is why about $2^{\Lambda}$ retries suffice. The simplest choice is $M=J$, where $2^{\Lambda}=N^J$. A larger $M$ saves retries, but leaks more about the message.

**Theorem 1 (openings).** Let $\mu'=\mu+q'\log 3$ and $0\le J\le q$. Let $M$ be a multiple of $J$, with $M=J$ or $`J<M\le N/16`$. Put $\Lambda=J\log(NJ/M)$, with $\Lambda=0$ for $J=0$. Let $K$ be an integer with $1\le K\le 2^{\Lambda+2}$, and let $z2^{-a}\le 1/2$. Suppose that three conditions hold.

- (1) The proof and value are too short to name $J+1$ unlikely points: $(J+1)a\ge\mu'+\log\binom{q}{J+1}+3$.
- (2) Distant messages rarely give the same value: $\delta\le 2^{-\Lambda-5}$.
- (3) The message has more entropy than the view will leak. Either $\alpha+M(\mu'+\log q+6)+3\Lambda+\log K+18\le k$ (the *first form*), or $M=J$ and $\alpha+\mu'+J\log(2q)+4\Lambda+25\le k$ (the *second form*).

Then an attacker with $N+M+(K+2)z+(0.7\Lambda+6)N2^a$ queries wins, and also produces the honest opening, with probability at least

```math
\min\Big(\frac{13}{64},\ \frac{7}{64}K2^{-\Lambda}\Big).
```

For $M=J$, the same conclusion holds in terms of steering rounds. Take (3) in its second form with $\mu'=(D+1)(\mu+2\Lambda+5)$, and replace (1) by

- (1′) $(J+1)a\ge(D+1)\big(\mu+\log\binom{q}{J+1}+4\big)+D\Lambda$.

For $J=q$, conditions (1) and (1′) hold trivially.

*Proof.* Here $W$ is the run of $\mathsf{Com}$. The continuation $\Phi$ draws $I$ and runs $\mathsf{Open}$ and $\mathsf{V}$, the checked points are the calls of $\mathsf{V}$, and $E$ is acceptance.

*The nominal process.* Close at $t=2^{-a}$. Make $M$ name steps, with $\phi=1/N$ for *eligible* points and $\phi=0$ for the rest. Eligibility limits the leak. Under the first form of (3), $p$ is eligible if $s_p\le\mathcal{E}=\mu'+\log q+5$. Under the second, it is eligible if $s_p$ and the surprises of the earlier names total at most $\mathcal{E}'=\mu'+J\log q+5$. The asks so far carry flags with $x_0=3$, except under (1′). Then make $K$ retries, with hard planting and no flags. A retry resamples a message $m'$ and a request $I'$, and on a pass $\mathsf{V}^H$ accepts $`(cm,I',f_{I'}(m'),\pi')`$.

*The tilted process.* The attacker first rehearses one honest opening $\rho$, which defines the targets. It divides the name steps into $J$ blocks of $M/J$, and privately picks one uniform step of each block to be *forced*. A forced step outputs the target if there is an eligible one, and is nominal otherwise. Let $\mathrm{Ev}$ be the event that this goes as intended: every target at a forced step is eligible, no unforced step is a catch, and no target is left after step $M$.

To compare the two processes, fix $(W,H,\rho)$ and a path of views, and average over the forced steps. If a block contains a catch, then $\mathrm{Ev}$ allows only one choice of its forced step. That choice has probability $J/M$, and makes the catch $N$ times as likely as under $P$. In any other block the forced step had no target, and the ratio is at most 1. So for every event $\mathcal{A}$ determined by $(W,H,\rho)$ and the views,

```math
P^{*}(\mathcal{A},\mathrm{Ev})\le 2^{\Lambda}P(\mathcal{A},\text{no target after step }M).
```

(a) *The targets run out: $`P^{*}(\mathrm{Ev})\ge 3/4`$ under* (1). Lemma 6 is about guessers that are fixed in advance, so we take a union bound over everything that the verifier could be told. Fix $I$ and the forced steps $`e_1<\ldots<e_J`$, and put $`e_{J+1}=M+1`$. Fix also a string $`X\in\{0,1\}^{\mu}`$ and indices $`k_1<\ldots<k_j`$. Consider the event that $(v,\pi)=X$, that step $e_r$ catches call $k_r$ for each $`r<j`$, and that call $k_j$ is the target before step $e_j$.

This event lies in the event $A$ of Lemma 6, for the algorithms $`\nu_{k_r}(cm,I,X)`$. On it, $|U\cap L^j|\le q'$, and the ratio of $`P^{*}`$ to $P$ is $`N^{j-1}=\prod_{r<j}1/\phi_r`$. So if $A_j$ is the union of these events over $X$ and the indices, then

```math
\mathbb{E}^{*}[2^{s_1+\ldots+s_j};A_j]\le 2^{\mu'}\binom{q}{j}.
```

The views are closed, so every $s_r\ge a$. By (1) and Markov's inequality, the probability $`P^{*}(A_{J+1})`$ that a target is left after $J$ forced catches is at most $1/8$.

The same moment bound controls ineligible targets. In the first form, since $q2^{-a}\le 1/4$, they have probability at most $`\sum_{j\ge 1}2^{\mu'-\mathcal{E}}\binom{q}{j}2^{-(j-1)a}\le 2^{-5}\sum_{j\ge 1}4^{1-j}=1/24`$. In the second form they have probability at most $`2^{-5}\sum_{j=1}^{J}\binom{q}{j}/q^J\le(e-1)/32<1/16`$. An unforced catch has probability at most $M/N\le 1/16$ if $M>J$, and cannot occur if $M=J$. We prove the same bound on $`P^{*}(\mathrm{Ev})`$ under (1′) at the end, in step (a′).

(b) *Some retry passes.* Once no target is left, $Y=1$ at every later view. So the comparison above and Lemma 4 give

```math
K\,P^{*}(\mathrm{Ev},\text{no pass})\le 2^{\Lambda}\sum_s\mathbb{E}[Y(c_s);F_s]\le 2^{\Lambda+1}P(\text{pass}).
```

Hence either $`P^{*}(\mathrm{Ev},\text{pass})\ge 3/8`$ or $P(\text{pass})\ge(3/16)K2^{-\Lambda}$. The attacker runs the tilted process in the first case, and the nominal one in the second.

(c) *Few passes are useless.* A pass wins unless its value is the true one, or the attacker runs out of queries. We first bound the leak. By Lemma 5(b), it is at most a sum $h$ of three kinds of term: $-\log P(cm)$, the terms of the name steps, and the ask steps. We bound the mean of $2^{\text{term}/2}$ for each kind.

For the commitment, this mean is $\sum\sqrt{P(cm)}\le 2^{\alpha/2}$. For an ask step it is at most 1, by Lemma 5(c) and (d). For a name step in the first form, with $b=P(\text{blank}\mid c)$, it is at most $(1-b)2^{\mathcal{E}/2}+\sqrt{b}\le 2^{(\mathcal{E}+1)/2}$, since $\mathcal{E}\ge 5$. So by Ville's inequality, the probability that $h$ ever exceeds $h_0=\alpha+M(\mathcal{E}+1)+2\Lambda+12$ is at most $2^{-\Lambda-6}$. In the second form the names total at most $\mathcal{E}'$, and the rest of a step has mean $1-b+\sqrt{b}\le 2^{1/2}$. The same bound then holds for $h_0=\alpha+\mathcal{E}'+J+2\Lambda+12$.

Three events can now spoil a pass.

- The message $m$ lies in the ball of some resampled $m'$. By Lemma 1 and (3), this has probability at most $2^{-\Lambda-6}+K2^{h_0-k}\le 2^{-\Lambda-5}$ under $P$.
- In some retry it lies outside the ball, but the values are equal. Each $I'$ is fresh under both processes, so this has probability at most $K\delta$ under either.
- The closures overrun. By Lemma 2 with $y=(\Lambda+6)\ln 2$, this has probability at most $2^{-\Lambda-6}$ under $P$. Otherwise they ask at most $(y+1)N2^a+2\le(0.7\Lambda+6)N2^a$ points, since $2^a\ge 4$.

In the first case of (b), $`P^{*}`$ therefore wins with probability at least $3/8-1/32-1/8-1/64=13/64$. In the second, $P$ wins with probability at least $K2^{-\Lambda}(3/16-1/32-1/32-1/64)=(7/64)K2^{-\Lambda}$.

(a′) *The targets run out under* (1′). Without flags, the price of steering is $`\Delta=\sum_{p\in U\cap L^j}\log x_p`$, and Lemma 6 gives $`\mathbb{E}^{*}[2^{s_1+\ldots+s_j-\Delta};A_j]\le 2^{\mu}\binom{q}{j}`$. If $D=0$, then $\Delta=0$. Otherwise we bound $\Delta$ one round at a time.

Fix $I$, $X$ and the indices, and run the verifier's rounds on $(cm,I,X)$ under $H$. Let $G_i$ be the set of marked calls in $\mathrm{Dom}\setminus Q$ of the $i$-th round that has any, and let $\Delta_i$ be the part of $\Delta$ that comes from $G_i$. Under $P$, realize each name step by a uniform index into the hidden run. Condition on $W$, on these indices, on $H$ outside $\mathrm{Dom}$, and on $H$ at $`G_1,\ldots,G_{i-1}`$. This fixes $G_i$, and the number $n_i$ of calls up to the end of its round. The oracle is uniform on all other non-members, and the view is a deterministic exploration of it.

A point $p\in G_i$ is in $U_r$ exactly if $k_r>n_i$ and $p\notin L^r$. That is decided before $p$ is asked. Its answer is then uniform, and $x_p$ has mean 1 over a uniform answer. So $\mathbb{E}[2^{\Delta_i}]\le 1$, and Hölder's inequality gives $P(\Delta_1+\ldots+\Delta_D\ge Dy)\le 2^{-y}$. On an honest run with $(v,\pi)=X$, this sum is $\Delta$. To carry the bound over to $`P^{*}`$ on $A_j$, multiply by the ratio $N^{j-1}$ and sum over $X$ and the indices.

For $j=J+1$, take $y=\mu+\log\binom{q}{J+1}+4+\Lambda$. On $`A_{J+1}`$, condition (1′) forces $\Delta>Dy$ or $\sum s_r-\Delta\ge y-\Lambda$. Each has probability at most $1/16$, so again $`P^{*}(A_{J+1})\le 1/8`$.

For $j\le J$, take $y=\mu+2\Lambda+5$, and use $`\sum_{j=1}^{J}\binom{q}{j}\le(e-1)q^J\le(e-1)2^{\Lambda}`$. An ineligible target needs $\Delta>Dy$ or $\sum s_r-\Delta>\mathcal{E}'-Dy\ge\mu+J\log q+10$. These have probabilities at most $(e-1)/32$ and $(e-1)/1024$, whose sum is below $1/16$. ∎

### Variants of the game

The attacker of Theorem 1 tries $K$ requests and presents one that works. In practice the request may be drawn by the verifier, or derived from a hash, and remarks (ii) and (iii) treat these cases.

**Remark (i): imperfect completeness.** Suppose that with probability $\gamma$ an honest run is rejected, or violates the bound on steering. Exclude such runs from $\mathrm{Ev}$. The two success bounds then fall by $\gamma/2$ and $(\gamma/4)K2^{-\Lambda}$. This is a win in the opening game, but it need not give two accepted openings, since the honest opening at the winning request may now be rejected.

**Remark (ii): a verifier with its own randomness.** Let $\mathsf{V}$ use private randomness, interact, or draw $I$ itself, and let $\mu$ count all the prover's bits. Then the theorem holds with $K=1$. To see this, put the verifier's randomness into $I$. Given $I$ and $X$ the verifier is deterministic, so steps (a) and (a′) stand. The attacker simulates $\mathsf{V}$ in $\rho$. In its single retry it plays $\mathsf{Open}^{H'}$ against the real $\mathsf{V}^H$, and it needs no view after that. On a pass, the interaction is the same as it would be under $H'$.

**Remark (iii): hashed requests.** Let the prover pick any string $s$ from a set $\mathcal{S}$, which is not counted in $\mu$, and let $I$ be a function of $H(cm,s)$. Suppose that no point $(cm,s)$ lies in $\mathrm{Dom}$, and that honest runs are accepted for every $s$. Count the calls at $(cm,s)$ in $q_O$ and $q$, and let $\delta$ refer to the distribution of $I$ under a uniform answer. Then the theorem holds with $\delta+(K+1)z/|\mathcal{S}|$ in place of $\delta$. So hashing the request does not avoid the bound, provided that $\mathcal{S}$ is large enough for (2).

To see this, let $\Phi$ draw $s$ uniformly. In (a) and (a′), fix $s$ in place of $I$, and let $\nu_k$ read $H(cm,s)$. That point is outside $\mathrm{Dom}$, so it changes neither $q'$ nor $D$, and it is never planted. Step (b) is unchanged. In (c), only $\rho$ and the earlier retries have asked points outside $\mathrm{Dom}$, at most $(K+1)z$ in all, so a fresh $s'$ meets one of them with probability at most $(K+1)z/|\mathcal{S}|$. Otherwise $H(cm,s')$ has not been read. Under both processes it is then uniform given $W$, $\rho$, the view and $W'$.

### Closed forms

The figures in section F come from optimizing Theorem 1 numerically. For a formula, we take $M=J$ and split the $T$ queries evenly between closures and retries. The result is again the product of about $\log T$ bits per point and about $\log T/\log N$ points.

**Corollary 2 (closed form).** Let the scheme be $(T,\varepsilon)$-binding, with $`\varepsilon<3/16`$ and $N\ge 2$. Put

```math
\Lambda^{*}=\min\Big(\log\frac{T}{32z\varepsilon},\ \log\frac{1}{\delta}-5\Big),\qquad J^{*}=\Big\lfloor\frac{\Lambda^{*}}{\log(N+1)}\Big\rfloor,
```

```math
A=\Big(\log\frac{T}{Nq}-\log(0.7\Lambda^{*}+7)-1\Big)(J^{*}+1)-3,
```

and suppose that $`\Lambda^{*}\ge 0`$ and $`T\ge 4Nz(0.7\Lambda^{*}+7)`$.

- If $`\alpha+\mu+q'\log 3+6\Lambda^{*}+25\le k`$, then $\mu+q'\log 3>A$.
- If $`\alpha+(D+1)(\mu+2\Lambda^{*}+5)+6\Lambda^{*}+25\le k`$, then $`\mu>A/(D+1)-2\Lambda^{*}-\log q-4`$.

In the setting of remark (ii), replace $T/(32z\varepsilon)$ by $1/(16\varepsilon)$.

*Proof.* Take $`M=J=\min(q,J^{*})`$, so that $`\Lambda=J\log N\le\Lambda^{*}`$. Take $K=\min(\lfloor T/(2z)\rfloor,4N^J)$ and $`2^a=T/(2N(0.7\Lambda^{*}+7))\ge 2z`$. Then $`A=(a-\log q)(J^{*}+1)-3`$. The attack fits in $T$ queries, since $Kz\le T/2$ and $N+q+2z\le 2Nz\le N2^a$. Condition (2) holds, and so does (3), because $J\log(2q)\le 2\Lambda$.

Suppose that a conclusion fails. If $J=q$, then (1) and (1′) are trivial. Otherwise $\mu+q'\log 3\le A$ gives (1). The failure of the second conclusion gives (1′), whose right side is then at most $`(J+1)a+(D+1)(J\log q-2\Lambda^{*})+D\Lambda^{*}`$, with $`J\log q\le\Lambda^{*}`$.

The attack then succeeds with probability above $\varepsilon$, which is a contradiction. Indeed $13/64>\varepsilon$. If $K=4N^J$, then $(7/64)K2^{-\Lambda}=7/16>\varepsilon$. If $K=\lfloor T/(2z)\rfloor$, then $T/(2z)\ge 28$ and $2^{-\Lambda}\ge 32z\varepsilon/T$ give $(7/64)K2^{-\Lambda}\ge(7/64)(27/28)16\varepsilon>\varepsilon$. Under remark (ii) we take $K=1$, and $(7/64)16\varepsilon>\varepsilon$. ∎

A *subvector commitment* opens several positions of a vector with one proof. The next corollary says that, up to a point, each position costs on the order of $\log T/\log N$ bits.

**Corollary 3 (subvector commitments).** Take a perfectly complete subvector commitment to $n$ symbols over any alphabet. Let it have $\alpha$-bit commitments, $\beta(\kappa)$-bit proofs for $\kappa$ positions, a deterministic verifier, $N\ge\max(2,q)$, and ordinary $(T,\varepsilon)$ position binding with $`\varepsilon<3/16`$. For $24\le\kappa\le n$, put

```math
\kappa_0=\min\Big(\kappa,\ \Big\lceil 2.41\log\frac{T}{z\varepsilon}\Big\rceil\Big),\qquad n'=n-\kappa+\kappa_0,\qquad\Theta=\frac{\log T\cdot\min(\kappa,\log(T/\varepsilon))}{\log(N+1)}.
```

- (a) If $T\ge\max(2^{64},(Nz\log(1/\varepsilon))^8)$, then $`\beta(\kappa)+1.6q'>\min(0.05\,\Theta,\ 0.188n'-\alpha-3.5\kappa_0)`$.
- (b) If $D\ge 1$ and $T\ge\max(2^{128},(Nz\log(1/\varepsilon))^8)^{D+1}$, then $`(D+1)\beta(\kappa)>\min(0.03\,\Theta,\ 0.188n'-\alpha-(1.84D+4.34)\kappa_0)`$.

The first term of each minimum is the main one, and it applies when the unopened part of the vector is long enough. Some second term is needed. With a deterministic commitment, an opening can simply send the other $n-\kappa$ symbols for the verifier to commit again, and then $\beta(n)=0$.

*Proof.* Use only two symbols. Freeze $\kappa-\kappa_0$ positions at 0, and put them into every request. Let $m$ be uniform on the other $n'$ bits, and add a uniform set of $\kappa_0$ of them to the request, so that $\omega=\kappa_0$. Hamming balls of radius $n'/4$ give $k=0.188n'$ and $\delta=(3/4)^{\kappa_0}$. Since $`0.41503<\log(4/3)<0.4151`$, we have $`\Lambda^{*}\le 0.4151\kappa_0-5`$ and $`\kappa_0\le 2.41\Lambda^{*}+13.05`$.

If the relevant condition on $k$ in Corollary 2 fails, then the left side exceeds the second term of the minimum, because $`6\Lambda^{*}+25\le 2.5\kappa_0`$ and $`\kappa_0+2\Lambda^{*}+5\le 1.84\kappa_0`$. So suppose that it holds. Put $\tau=\log T\ge 64$ and $\tau'=\log(1/\varepsilon)>2.41$. Then $`2(0.7\Lambda^{*}+7)\le 1.4(\tau+\tau')+5.6\le\tau\tau'`$, so $`4Nz(0.7\Lambda^{*}+7)\le 2\tau T^{1/8}\le T`$, and Corollary 2 applies.

Next, $`\Lambda^{*}\ge 0.2066\min(\kappa,\log(T/\varepsilon))`$. Indeed, the first term of $`\Lambda^{*}`$ is at least $\log(T/\varepsilon)-\tau/8-5$. The second is at least $0.41503\kappa-5\ge 0.2066\kappa$ if $\kappa_0=\kappa$, and exceeds the first otherwise. So $`y=\max(1,\Lambda^{*}/\log(N+1))\le J^{*}+1`$ satisfies $`y\tau\ge 0.2066\,\Theta`$.

(a) Since $q\le z/2$, the first factor in $A$ is at least $\tau-\tau/8+1-\log\tau\ge 0.7968\tau$. Also $\log(N+1)\le\tau/8$, so $`\Lambda^{*}\le y\tau/8`$. Hence

```math
\beta+1.6q'>A-\kappa_0\ge y\tau\,(0.7968-0.3013-16.05/64)\ge 0.2447y\tau\ge 0.05\,\Theta.
```

(b) Now $\tau\ge 128(D+1)\ge 256$, and the first factor in $A$ is at least $0.91\tau$. Also $`(D+1)\Lambda^{*}\le y\tau/8`$ and $(D+1)\log q\le\tau/16$. Hence

```math
(D+1)\beta>A-(D+1)(4.41\Lambda^{*}+17.05+\log q)\ge y\tau\,(0.91-0.0118-0.5513-0.1333-0.0625),
```

which is at least $`0.151y\tau\ge 0.03\,\Theta`$. ∎

The constants are conservative. [Evaluating Corollary 2 on a grid](../../code/signing/opening-signature-floors/opening_floors.out) of parameters gives about 0.09 and 0.10, in place of 0.05 and 0.03.

For the asymptotic form, keep the hypotheses of part (a), take $\kappa=\lfloor\log(T/\varepsilon)\rfloor$, and suppose that $\log^2(T/\varepsilon)/\log N=o(n)$ and $q'\le\Theta/64$. Part (a) then gives

```math
\alpha+\beta=\Omega\Big(\frac{\log T\cdot\log(T/\varepsilon)}{\log N}\Big),
```

and the same bound on $\beta$ alone if $\alpha\le 0.18n$.

For $N$ polynomial in $n$, this is the conclusion of Theorem 6.3 of [Haitner, Nukrai and Yogev](https://eprint.iacr.org/2022/178), who derive it from their lower bound for succinct arguments and ask for a direct proof. Their theorem assumes the randomized exponential time hypothesis, a non-adaptive verifier that runs in time $2^{o(n)}$, and *salted* binding, in which the attacker may also redraw oracle answers. Corollary 3 is a direct proof for verifiers with few steering calls or rounds, with ordinary binding and no complexity assumption. In return it needs $Nz\log(1/\varepsilon)\le T^{1/8}$, and $`\varepsilon<3/16`$ where they allow $1/4$. It stops short of fully adaptive verifiers, since part (a) is vacuous for $q'\ge\Theta/32$ and part (b) loses the factor $D+1$.

Tachyon encodes a set as the polynomial whose roots are its elements, and tests membership by evaluating it. The bound covers such evaluations too.

**Corollary 4 (polynomials and set evaluation).** Let the request be a uniform point of a field $F$, with $\omega=\lceil\log|F|\rceil$ and $\delta=n/|F|$. Theorem 1 and Corollary 2 then apply to

- uniform polynomials of degree below $n$, with $k=n\log|F|$;
- the polynomial $`\prod_{e\in S}(X-e)`$ of a uniform $n$-element set $S\subseteq F$, under any digest of the set, with $k=\log\binom{|F|}{n}$.

In particular, if the hypotheses of the first case of Corollary 2 hold and $\omega\le A/2$, then $\beta+q'\log 3>A/2$.

*Proof.* Let each ball be a single message. Two distinct polynomials of either kind agree on fewer than $n$ points. ∎

In general some condition on $\omega$ is needed, because a long value can lead the verifier to a member without any proof. For a vector of $4\sigma$-bit symbols, the commitment $`cm=(H(i,m_i))_i`$ is a quarter of the length of the message, and has $\beta=0$.

### One-time signatures

A signature is much like an opening. The public key plays the commitment, and the message plays the request. One thing becomes easier: a forger is happy to resample the true secret key, so the leak no longer matters, and neither does the length of the public key. Another becomes harder: the forger did not make the hidden run, so it cannot tell which of the verifier's calls are targets, and has to try every possibility. Nor can it produce flags, so here we allow steering calls only through the bound on rounds.

Key generation $\mathsf{Gen}^H$ asks a set $Q$ of at most $N$ points, where $N\ge 16$, and outputs a public key of any length. $\mathsf{Sign}^H$ makes $q_O$ calls outside $Q$, and outputs $\beta$ bits. The verifier $\mathsf{V}^H$ is deterministic and makes $q\ge 1$ calls, and again $z=q_O+2q$. For a uniform message from the message space $\mathcal{M}$, an honest run is accepted and obeys the bound on steering ($q'$ or $D$), except with probability $\gamma$. The forger gets the public key and one signature on a uniform message, and must sign another message.

**Theorem 5 (one-time signatures).** Let $J\ge 0$ be an integer, let $|\mathcal{M}|\ge 2^8N^J$ and $z2^{-a}\le 1/2$, and put $\mu=\beta$ and $\Lambda=J\log N$. Suppose either that $q'=0$ and (1) holds, or that (1′) holds. For $J\ge q$, both conditions hold trivially. Then a forger with

```math
q+\sum_{j=0}^{J}\binom{q}{j}\cdot\big((J\ln N+5)N2^a+2+32N^Jz\big)
```

queries succeeds with probability at least $0.66-\gamma$. Consequently, if $`\mathrm{adv}(T)<0.66-\gamma`$ and $|\mathcal{M}|\ge 2^{16}$, then the following bounds hold, with $\Theta=\log T\cdot\min(\log|\mathcal{M}|,\log T)/\log(2Nq)$.

- If $q'=0$ and $T\ge(Nz)^8$, then $\beta>(3/32)\Theta$.
- If $T\ge(Nz)^{8(D+1)}$, then $(D+1)\beta>\Theta/16$.

Suppose instead that $\mathsf{V}$ uses randomness only in its final decision, that it accepts honest runs with probability at least $1/2$, and that honest runs always obey the bound on steering. Then all of this holds with $0.011$ in place of $0.66-\gamma$.

*Proof.* Here $W$ is the run of $\mathsf{Gen}$, and $c_0$ is the public key. The continuation $\Phi$ draws a message $I$ and runs $\mathsf{Sign}$ and $\mathsf{V}$, and $E$ is acceptance. There are no flags. Let $P_j$ be the nominal process that closes at $2^{-a}$, makes $j$ name steps with $\phi=1/N$, and makes $K=32N^J$ retries with hard planting.

Given $(W,H,\rho)$, the procedure that repeatedly closes and catches the target is deterministic. Let $`\mathrm{Ev}_j`$ be the event that the honest run is accepted and obeys the bound on steering, and that the targets run out after exactly $j$ catches. Step (a) or (a′) of Theorem 1 applies with the signature as $X$, with every point eligible, and with $`A_{J+1}`$ restricted to runs that obey the bound. For $q'=0$, the set $U\cap L^j$ is empty on those runs, so step (a) needs no flags. Hence a target is left after $J$ catches on such a run with probability at most $1/8$, and the disjoint events $`\mathrm{Ev}_0,\ldots,\mathrm{Ev}_J`$ have total probability at least $7/8-\gamma$.

The forger runs $\mathsf{V}$ on the signature that it was given. For every $j\le J$ and all indices $`k_1<\ldots<k_j`$, it runs a branch with its own view, in which step $r$ outputs call $k_r$. A branch stops at a view that $P_j$ never reaches, or at an overrun for $y=J\ln N+4$. A pass in any branch gives a signature that $\mathsf{V}^H$ accepts.

On $`\mathrm{Ev}_j`$, one branch makes the true catches, and its distribution has ratio $N^j$ to $P_j$. So the probability that $`\mathrm{Ev}_j`$ holds and this branch has no pass is at most $2N^j/K=N^{j-J}/16$, by Lemma 4. For an overrun, it is at most $N^{j-J}e^{-4}$. Since $N\ge 16$, the factors $N^{j-J}$ sum to at most $16/15$. Finally, some retry of the true branch draws the signed message again with probability at most $K/|\mathcal{M}|\le 1/8$. What remains is at least

```math
\frac{7}{8}-\gamma-\frac{1}{8}-\frac{16}{15}\Big(\frac{1}{16}+e^{-4}\Big)>0.66-\gamma.
```

For the closed forms, put $\tau=\log T$, $a=\tau/2$ and $J=\lfloor\min(\log|\mathcal{M}|-8,\tau/4)/\log(2Nq)\rfloor$. There are at most $(2q)^J$ branches, and $(2Nq)^J\le T^{1/4}$. Also $J\ln N+6\le 6N^J$, $N\le T^{1/8}/2$, $z\le T^{1/8}/16$ and $T^{1/8}\ge 32$. So the forger makes at most $3T^{7/8}+2T^{3/8}+T^{1/8}\le T$ queries, and its condition on $\beta$ must fail. In particular, $`J<q`$.

In the first case, the failure of (1) gives $\beta>(J+1)(\tau/2-\log q)-3\ge(3/8)\tau(J+1)$, since $\log q\le\tau/8-5$. In the second, the failure of (1′) gives $(D+1)\beta>(J+1)\tau/4$, since $(D+1)\log(Nq)\le\tau/8$ and $4(D+1)\le\tau/10$. Both bounds now follow from $(J+1)\log(2Nq)\ge\min(\log|\mathcal{M}|,\tau)/4$.

For a randomized decision, let $E$ say that the acceptance probability, which can be computed from the answers, is at least $1/8$. If $E$ fails with probability $\gamma$, then $1/2\le 1-\gamma+\gamma/8$. So $\gamma\le 4/7$, and $(0.66-4/7)/8>0.011$. ∎

Take $\lambda$-bit messages, $N$ and $z$ polynomial in $\lambda$, $q'=0$, and a constant $\gamma$ below 0.66. Choosing $\log T$ of order $\sqrt{\beta\log\lambda}+\log\lambda$ shows that, asymptotically, a scheme needs $\beta=\Omega(\lambda^2/\log\lambda)$ to hold the advantage below $0.66-\gamma$ against $2^{\Omega(\lambda)}$ queries with unlimited computation. A many-time scheme is in particular a one-time scheme, so it is covered under the same conditions on its first signature.

[Chayet, Haitner, Marty and Yogev](https://eprint.iacr.org/2026/2237) prove a bound of this order for non-adaptive verifiers under salted soundness (their Theorem 1.1). For one-time schemes, they bound the key and the signature together. They ask whether the bound holds under standard soundness. For their non-adaptive verifiers, and any others with $q'=0$, Theorem 5 shows that it does, and for the signature alone.

They remove a short adaptive stage by appending its answers to the signature, at the cost of their length. They also ask about fully adaptive verifiers, and name Winternitz chains as an example. Theorem 5 covers those chains: they have $q'=0$ if the message hash lies outside $\mathrm{Dom}$, and otherwise $D$ is at most the number of rounds of calls in that hash. As they note, chains of length $\lambda$ give a key and signature of $O(\lambda^2/\log\lambda)$ bits together, so the bound is met without the long key of the subset scheme below. The general question stays open, and [a page on adaptive verifiers with few calls](plain-signature-floors-adaptive.md) treats part of it, for stateless many-time schemes.

**The subset scheme.** A scheme much like the one that we began with meets the bound up to a constant. It is the variant of Lamport's scheme that [Barak and Mahmoody](https://eprint.iacr.org/2008/033) describe beside their Theorem 6.11. Publish $H(i,x_i)$ for $N$ secrets $x_i$ of $\lambda'$ bits. Give each message its own subset of $d=\lceil 2\log|\mathcal{M}|/\log N\rceil$ secrets, and sign by revealing them. There are enough subsets if $d\le\sqrt{N}$, since then $\binom{N}{d}\ge N^{d/2}$.

A forgery reveals a string at some index outside the signed subset, and the verifier's call at the first such index must return the published image. Until some query asks for an unrevealed secret, the answers at these indices do not depend on the secrets. So we may draw the secrets last. Each of the $T$ queries, and that one call, then asks for an unrevealed secret with probability at most $2^{-\lambda'}$ and finds another preimage with probability $u$, and a forgery has probability at most $(T+1)(2^{-\lambda'}+u)$. Secrets and oracle answers of $\log T+O(1)$ bits suffice.

If $\log|\mathcal{M}|>2\log T+4$, first hash the message to $\lceil 2\log T\rceil+4$ bits, by a constant number of calls outside $\mathrm{Dom}$, and take $d$ for that length. The forger, the signer and the verifier hash at most $T+2$ messages, which collide with probability at most $1/16$ for $T\ge 4$, and $q'$ stays 0. In either case $\beta=d\lambda'$ and $q=d+O(1)$, so $\beta=O(\Theta)$ when $d^2\le N\le\min(|\mathcal{M}|,T)$.

## D. The calls needed to check a union

A prover holds two sets, and wants to convince a checker that a third digest is that of their union. Think of the checker as a circuit, in which every hash call has to be proved. How few calls can it make, if its witness may have any length?

A long witness can lead the checker to any member. With hard planting, the attacker would have to catch each of those by luck, at a factor of up to $N$ apiece. Soft planting does better, because it invents answers only as far as the view demands. In a Merkle tree, the digest fixes the answer at the root and says essentially nothing about the others. So the attacker hashes a new set honestly, and plants only the root. To get past a checker that recomputes the root, it first discloses the root's true input to the view, and the planted points move down to the two children. We call such a disclosure an *opening step*. Each one can leak about as many bits as a point is wide, so the attacker can afford only so many before the view gives away the set.

For any digest, the checker faces a dilemma at each member that it asks. If the view determines only a few bits $\iota$ of the answer, the point is left unplanted with the fair probability $2^{-\iota}$. If the view determines many, the point stands out, because a limited leak has room for only so many such points. An opening step that favors them then has a fair probability of picking it, however large $N$ is.

For example, take 32-byte digests, 768-bit points and $N=2^{24}$, under the conditions of section F. Then 16 checked members cost the attacker at most 99 bits of success probability, or about 6 bits each, and it can afford enough retries to make that up. A union has three digests, and the attacker lies about the one that is checked least. With 50 calls, that one gets at most 16, so the checker needs 51.

### The union game

The digest $\mathsf{D}^H(S)$ is deterministic, depends only on the set $S$, and has $\ell\ge 1$ bits. It asks a set $Q(S)$ of at most $N$ points, of any length and in any adaptive pattern. For sets above the capacity $n$, it asks nothing.

A randomized prover $\mathsf{P}^H(S_1,S_2)$ makes $q_P$ calls outside the three digest runs, and outputs a witness $\pi$ of any length. The checker $\mathsf{V}^H(d_1,d_2,d,|S_1|,|S_2|,\pi)$ is deterministic, keeps no state and makes $q_V$ calls.

The calls that we count have a bounded width. For each pair of sizes, fix a set $\mathcal{B}$ of points, identified with a subset of $`\{0,1\}^b`$. A node's address counts toward the width $b$. An honest run on disjoint sets $S_1,S_2$ with union $G$ is *good* if $\mathsf{V}$ accepts, and its calls meet $Q(S_1)\cup Q(S_2)\cup Q(G)$ in at most $q$ points, all of them in $\mathcal{B}$. Its other calls count only in $q_V$.

The attacker outputs a witness and three sets $S_1,S_2,G$ within the capacity, with $|G|=|S_1|+|S_2|$ and $G\ne S_1\cup S_2$. It wins if $\mathsf{V}^H$ accepts their three real digests and the true sizes. In the *disjoint game*, $S_1$ and $S_2$ must also be disjoint, as when another check enforces that. Removing $S_2$ from $G$ is the same relation as a union, so the bound covers that operation too.

### How much the view determines

The dilemma needs a limit on the total that the view determines. Here we measure what the outputs leak by their length, rather than by their surprise. Give every output a *reference distribution* $\varpi(\cdot\mid c)$, of total mass at most 1, and let $\Pi(c)$ be the product of its values along $c$. A bound $\mathrm{Lik}\le 2^B\Pi$ then says that the outputs fit in a *budget* of $B$ bits. For instance, publishing the digest spends $\ell$ bits against the uniform distribution. Let $\tilde{P}$ be the process that draws its outputs from $\varpi$. It stops with the remaining mass, and at any view that $P$ never reaches.

We would like the values $\iota^{+}$ to add up to about $B$ at most. That can fail when many answers are each slightly biased, since a slight bias carries very little information. So we discount small values. For $`0<a<1`$, put

```math
\omega_a(\iota)=\frac{1}{a}\log\big(a+(1-a)2^{\iota}\big)-\frac{1-a}{a}\,\iota
```

if $\iota>0$, and $\omega_a(\iota)=0$ otherwise. Its derivative rises from 0 to 1, so $\omega_a$ is convex and $0\le\omega_a\le\iota^{+}$. It is quadratic near 0, and stays within a constant of $\iota^{+}$. Let $\Sigma_a(W,c)$ be the sum of $\omega_a(\iota_p)$ over $p\in Q\cap\mathcal{B}\setminus L$.

**Lemma 7 (budgets).** Suppose that $\mathrm{Lik}\le 2^B\Pi$ at a stage.

- (a) $`P(\text{stage reached},\ \Sigma_a>B+f/a)\le 2^{-f}`$.
- (b) If a guess $S'$ is determined by the view, and an event $\mathcal{Z}$ by $Z$, then $`P(\text{stage reached},S'=S,\mathcal{Z})\le 2^B\,\tilde{\mathbb{E}}[\max_S\mathrm{pr}(S\mid Z);\mathcal{Z},\text{ stage reached}]`$.

*Proof.* (a) Put $`x_{*}=P(S\mid c)/\mathrm{pr}(S\mid Z)`$ and $`x_i=2^{\iota_{p_i}}`$. By Lemma 1, $`\mathrm{Lik}/\Xi=x_{*}\prod_ix_i`$. We chose $\omega_a$ so that

```math
x^{1-a}\,2^{a\omega_a(\log x)}\le 1+(1-a)(x-1),
```

which is an equality for $x\ge 1$ and holds by concavity for smaller $x$. So the mean of $2^{a\omega_a}x_i^{-a}$ under $P_i$ is at most the mean of $1+(1-a)(x_i-1)$ over a uniform answer, which is 1. The same holds without the factor $2^{a\omega_a}$, and for $`x_{*}`$. Conditioning along the run gives $\mathbb{E}[2^{a\Sigma_a}(\Xi/\mathrm{Lik})^a\mid c]\le 1$.

By Lemma 1 again, $\mathbb{E}[\Pi/\Xi;\text{stage}]\le\sum_c\chi(c)u^{|L|}\Pi(c)=\tilde{P}(\text{stage})\le 1$. By concavity, the same bound holds for $(\Pi/\Xi)^a$. Multiplying by this factor gives $\mathbb{E}[2^{a(\Sigma_a-B)};\text{stage}]\le 1$, and Markov's inequality gives the claim.

(b) For every oracle table $g$, we have $P(S,c,g)\le 2^B\tilde{P}(S,c,g)$. Under $\tilde{P}$, the view is independent of $S$ given $Z$. ∎

### Keeping the three digests apart

When the attacker lies about one digest, the other two must be real, so their runs must avoid the planted points. But the digests of a set and of its half may share a great many points, such as the hash of each element.

The attacker therefore draws its sets at random from a small pool. A call that depends on few elements then recurs in many subsets of the pool, and can be learned in advance by digesting enough of them. A call that depends on many elements is unlikely to be made for both a set and a random superset. The price of a small pool is that the hidden set has little entropy.

The *pool distribution* $(\alpha,\beta)$, for $`0<\alpha<\beta<1`$, draws sets $S\subseteq G$ from a fixed pool of $O$ distinct elements. Independently, each element lies in $S$ with probability $\alpha$, in $G\setminus S$ with probability $\beta-\alpha$, and otherwise outside $G$.

To make the argument precise for any digest we use hypercontractivity, as [Garg, Gunn and Wang](https://eprint.iacr.org/2025/1021) do in their random-oracle barrier for pseudorandom codes. Roughly, it says that a rare event about $G$ cannot predict a rare event about $S$ well. Let $(\mathsf{s},\mathsf{g})$ be the two membership bits of one element. For $\xi,\theta>0$ with $\xi+\theta\le 1$, *condition (HC)* is that

```math
\Vert\mathbb{E}[\varphi(\mathsf{s})\mid\mathsf{g}]\Vert_{1/\xi}\le\Vert\varphi\Vert_{1/(\xi+\theta)}\quad\text{for all }\varphi\ge 0\text{ on }\{0,1\}.
```

This is an inequality in one variable, and we prove it [by interval arithmetic](../../code/signing/opening-signature-floors/inequalities.py) for each choice of parameters in section F. Scale $\varphi$ to $(1,e^y)$, and let $\Gamma(y)$ be the logarithm of the right side minus that of the left, so that $\Gamma(0)=\Gamma'(0)=0$. The program shows that $\Gamma''>0$ near 0 and that $\Gamma>0$ on the rest of a compact interval, and it settles both tails by monotonicity.

**Lemma 8 (dilution).** Assume (HC) and fix $H$. Let $Q_1(S)$, which may be randomized, and $Q_2(G)$ be sets of at most $N$ points. Let $L^{\circ}$ be the union of $Q_1$ over $R$ independent copies of $S$. Put $g=N(\theta/(eR))^{\theta}$ and $\epsilon_R=e^{-10}+787N/\sqrt{R}$. Then

```math
\Pr[Q_1\cap Q_2\nsubseteq L^{\circ}\mid L^{\circ}]\le g+\epsilon_R,
```

except with probability $e^{-30}+Ne^{-190}$ over the copies.

*Proof.* Condition (HC) extends from one element to the whole pool by induction. Apply it to the first element, exchange the two norms by Minkowski's inequality, which is valid since $1/\xi\ge 1/(\xi+\theta)$, and apply the inductive hypothesis to the other elements.

For a point $p$, let $a_p=\Pr[p\in Q_1]$, $b_p=\Pr[p\in Q_2]$ and $\pi_p=\Pr[p\in Q_1\cap Q_2]\le a_p$. Hölder's inequality and (HC), for the function $\varphi_p(S)=\Pr[p\in Q_1\mid S]\in[0,1]$, give $\pi_p\le a_p^{\xi+\theta}b_p^{1-\xi}$. The probability in question is at most $`\sum_p\pi_p1_{p\notin L^{\circ}}`$, whose mean is

```math
\sum_p\pi_p(1-a_p)^R\le\sum_pa_p^{\xi}b_p^{1-\xi}\cdot a_p^{\theta}e^{-Ra_p}\le N\Big(\frac{\theta}{eR}\Big)^{\theta}=g.
```

It remains to show that the sum rarely exceeds this by much. Points with $a_p>200/R$ contribute a mean of at most $Ne^{-200}$, so they contribute more than $e^{-10}$ with probability at most $Ne^{-190}$. For the other points, changing one copy moves the sum by at most $200N/R$. By McDiarmid's inequality, it exceeds its mean by $787N/\sqrt{R}$ with probability at most $`\exp(-2\cdot 787^2/200^2)<e^{-30}`$. ∎

### The parameters of the attack

The attack on one digest is built to get past $\bar{q}$ checked members. It runs in phases $t=0,\ldots,m$, with an opening step between each phase and the next. It spreads about $K$ retries over the phases, with a share $\zeta_t$ in phase $t$, so that the checker cannot know where the planted points will be. An opening step discloses only $b-s$ bits of its point, and the attacker asks all $2^s$ candidates. That saves $s$ bits of the budget at every step.

The parameters are integers $\bar{q}\ge 1$, $m\ge 1$ and $0\le s\le b$; reals $`a_0,\ldots,a_{m-1}\in(0,1)`$, $\Lambda\le 128$, $K\ge 10$ and $x>0$; and shares $\zeta_0,\ldots,\zeta_m>0$ with sum 1, such that $K\zeta_m$ is an integer. The budgets of the phases are

```math
B_0=\ell,\qquad B_{t+1}=B_t+b-s+0.006+\min(0,\log(\sigma/B_t)),
```

and we require that $`B_{t+1}\ge B_t+8`$.

The dilemma now becomes a recursion. Think of $v(t,j)$ as a lower bound on the prospects of the retries from phase $t$ onward, weighted by their shares, when at most $j$ checked members remain outside the view. A *value array* is an array $v(t,j)\ge 0$, for $0\le t\le m$ and $0\le j\le\bar{q}$, with $v(m,j)\le\zeta_m2^{-j\sigma}$, $v(t,0)\le\zeta_t+v(t+1,0)$ and $v(t,j)\le v(t,j-1)$. For $`t<m`$, $j\ge 1$ and every $0\le I\le j\sigma$, it must also satisfy

```math
v(t,j)\le\zeta_t2^{-I}+(1-r)\,v(t+1,j)+r\,v(t+1,j-1),\qquad r=\min\Big(1,\frac{j\,\omega_{a_t}(I/j)}{A_{tj}}\Big),
```

where $`A_{tj}=B_t+f_{tj}/a_t`$ and $`f_{tj}=\max(0,\Lambda+\log v(t+1,j-1)+\log(m\bar{q})+10)`$.

Here $I$ stands for the number of bits that the view determines at the checked members, and we let the checker choose it. If $I$ is small, retries pass in this phase, which is the first term. If $I$ is large, the opening step removes a checked member with a fair probability $r$. The denominator $`A_{tj}`$ is the bound of Lemma 7(a) on the total weight of all the members. Every $v(t,j)$ is at most 1, and we write $v_0=v(0,\bar{q})$.

The parameters are *admissible* for $(k,z,\tau,T,R)$ if $v_0\ge 2^{-\Lambda}$ and four further conditions hold.

- The budget stays below the set's entropy: $B_m\le k-\log(K/v_0)-12$.
- Two members rarely share their $b-s$ disclosed bits: $mN^22^{s-b+\Lambda}\le 2^{-20}$.
- The queries suffice for $xK$ retries: $T\ge RN+xKz+m2^s+2^{17}Nz$.
- More retries are rarely needed: $`\sum_{t=0}^{m-1}(\zeta_t+1/K)e_t+\zeta_me_m`$ exceeds $x$ with probability at most $\tau$, where $`e_0,\ldots,e_{m-1}`$ are unit exponentials, $e_m$ is uniform on $[0,1]$, and all are independent.

### The bound for unions

**Theorem 6 (checking a union).** Let $N\le 2^{128}$. Draw $(S,G)$ from a pool distribution with $\beta=2\alpha$, and put $S_1=S$, $S_2=G\setminus S$ and $S_3=G$. Let (HC) hold for $(\alpha,\beta)$ and for $(\alpha,1-\alpha)$, each with its own $(\xi,\theta)$, and let $g$, $g'$ and $\epsilon_R$ be the resulting values in Lemma 8 for an integer $R\ge 1$. Fix a set of *typical* size pairs $(|S_1|,|S_2|)$, all with $|G|\le n$, and let $\epsilon_s$ be the probability of missing it. Let $\gamma$ be the probability that the sizes are typical and the honest run is not good. Suppose that

```math
p_0=1-2g-g'-\epsilon_s-3\epsilon_R\ge 0.1.
```

For $i=1,2,3$, let $`2^{-k_i}\ge\mathbb{E}[1_{\text{typical}}/\binom{O}{|S_i|}]`$ and $z_i=3N+q_P+q_V$. Take parameters that are admissible for $(k_i,z_i,\tau,T,R)$, and write $q_i$, $K_i$ and $`v_{0,i}`$ for their $\bar{q}$, $K$ and $v_0$. If $q\le q_1+q_2+q_3+2$, then

```math
\mathrm{adv}(T)\Big(1+\sum_{i=1}^3\frac{1.001}{p_0K_iv_{0,i}}\Big)\ge 1-\tau-\frac{\gamma+0.004}{p_0}.
```

In the disjoint game the same holds with $g'=0$, with $z_1=z_2=2N+q_P+q_V$, and with $`\binom{O-|S_{3-i}|}{|S_i|}`$ as the binomial coefficient in $k_1$ and $k_2$.

When this gives $\mathrm{adv}(T)\ge T/2^{128}$, a checker with 128-bit security needs at least $q_1+q_2+q_3+3$ calls. That is the lower bound that section F reports.

*Proof.* The attacker makes an honest run, sees which digest is lightly checked, and takes that digest as the hidden run. So we set up three versions of the attack. Write $Q_i=Q(S_i)$, and $C_V$ for the calls of $\mathsf{V}$.

*Three settings.* In setting $i$, the public data $Z$ holds $R$ copies of $S$ and both sizes. The hidden input is $S_i$, which given $Z$ is uniform among the pool's subsets of its size. The view $c_0$ asks the runs of $\mathsf{D}$ on the copies, which gives $L^{\circ}$, and outputs $d_i=\mathsf{D}^H(S_i)$. The continuation draws the other two sets from their distribution given $(S_i,Z)$, and runs their digests, $\mathsf{P}$ and $\mathsf{V}$. The checked points are $C_V$ and the points of those two digests. All three settings give the same distribution to the oracle, the copies, the sets and the honest run.

Let $Y_0$ be the event that the sizes are typical and that $Q_1,Q_2,Q_3$ are pairwise disjoint outside $L^{\circ}$. The pairs $(S_1,G)$ and $(S_2,G)$ have the pool distribution $(\alpha,\beta)$, while $S_1$ and the complement of $S_2$ have the pool distribution $(\alpha,1-\alpha)$. So by Lemma 8, $\Pr[Y_0\mid H,\text{copies}]\ge p_0$, except with probability $10^{-12}$.

On $Y_0$, the sets $R_i=C_V\cap Q_i\setminus L^{\circ}$ are disjoint, and $R_i=C\cap Q_i\setminus L^{\circ}$ in setting $i$. If the run is also good, then $|R_i|\le q_i$ for some $i$. Let $E_i$ be the event that $Y_0$ holds, the run is good, and $i$ is the least such index. Retries in setting $i$ plant softly and use the event $E_i$, and all closures are at $1/(1024z_i)$.

On a pass, the other two digests and $\mathsf{V}$ have run on real answers. So $\mathsf{V}^H$ accepts the real digest of $S_i$ together with those of the two new sets, and the sizes are those in $Z$. This wins unless $`S'_i=S_i`$. For $i=1$, for instance, $`S_1\cup S'_2=S'_1\cup S'_2`$ forces $`S_1=S'_1`$, because $`S'_1`$ is disjoint from $`S'_2`$ and has the size of $S_1$.

*The nominal process.* Fix a setting, and drop its index from the hidden run and the parameters. Opening step $t$ draws a public, uniform, surjective linear map $`\eta:\{0,1\}^b\to\{0,1\}^{b-s}`$. If $\eta$ is not injective on $Q\cap\mathcal{B}$, which has probability at most $N^22^{s-b-1}$, the step outputs a blank. Otherwise it picks $p\in Q\cap\mathcal{B}\setminus L$ with probability $`\omega_{a_t}(\iota_p)/\max(\Sigma_{a_t},B_t)`$ and outputs $\eta(p)$, or it outputs a blank with the remaining probability. It then asks the at most $2^s$ preimages, and closes.

The reference distribution is uniform on the digest. At an opening step, it gives $2^{-8}$ to the blank and is uniform on the rest. No point is picked with probability above $\sigma/B_t$, and $`-\log(1-2^{-8})<0.006`$. So $\mathrm{Lik}\le 2^{B_t}\Pi$ in phase $t$.

The process first closes $c_0$. At each time in a phase $`t<m`$, with probability $h_t=1/(1+K\zeta_t)$, it makes opening step $t$ and starts phase $t+1$. Otherwise it makes a retry. Phase $m$ consists of $K\zeta_m$ retries.

Given $Z$, the expected number of retries under $\tilde{P}$ is at most $K$. So by Lemma 7(b), the probability that the sizes are typical and some retry has $S'=S$ is at most $K2^{B_m-k}\le 2^{-12}v_0$. An overrun for $y=120$ has probability at most $e^{-120}$. Cut off after $xK+1$ retries or at an overrun, the nominal process is itself an attacker with $T$ queries. So the probability that one of its first $xK+1$ retries passes is at most $\mathrm{adv}(T)+2^{-12}v_0+e^{-120}$.

*The tilted process.* The attacker draws $(S_1,S_2)$ and computes the three digests, outside the view and up to 300 times, until $Y_0$ holds. Then it runs $\mathsf{P}$ and $\mathsf{V}$. From here on, we count only the runs in which a draw succeeds and the exceptional event of Lemma 8 does not occur, and $`P^{*}`$ gives the others no weight. The result then has ratio at most $1/p_0$ to the honest distribution. The events $E_1,E_2,E_3$ have probabilities $\mu_i$ with sum at least $1-\gamma/p_0-10^{-11}$, and on $E_i$ the attacker works in setting $i$.

Here a *catch* is an opening step that picks a point of $R_i$. Let $j$ be $\bar{q}$ less the number of catches so far. Then $|R_i\setminus L|\le j$, and so $I=I(c)\le j\sigma$. The *current value* is $v(t,j)$ in a phase $`t<m`$, and is $M2^{-j\sigma}/K$ in phase $m$ when $M$ retries are left.

At each time, the attacker picks an option with probability proportional to a weight. The weight of a nominal move is its nominal probability, times the value that it leads to. There are also two ways to end the attack, *stop* and *abort*. A stop is weighted like a nominal retry that passes, so frequent stops will mean that the nominal process often wins. In a phase $`t<m`$, the weights are these.

- A stop has weight $(1-h_t)2^{-I}/K=h_t\zeta_t2^{-I}$.
- A retry has weight $(1-h_t)v(t,j)$.
- If $j\ge 1$ and $`\Sigma_{a_t}>A_{tj}`$, the only other option is an abort, with weight $h_tv(t+1,j-1)$.
- Otherwise each outcome of the opening step has weight $h_t$, times its nominal probability, times a value. The value is $v(t+1,j-1)$ for a catch, 1 for a non-injective $\eta$, which is also an abort, and $v(t+1,j)$ for any other outcome.

In the last case, if $j\ge 1$, then $`\max(\Sigma_{a_t},B_t)\le A_{tj}`$. Since $`\omega_{a_t}`$ is convex and $`\omega_{a_t}(0)=0`$, a catch then has probability at least $r$, given an injective $\eta$. So in every case the weights sum to at least $v(t,j)$, by the definition of a value array. In phase $m$, with $M\ge 1$ retries left, a stop has weight $2^{-I}/K$ and a retry has weight $(M-1)2^{-j\sigma}/K$. These too sum to at least the current value, which on entry to the phase is at least $v(m,j)$.

So each move multiplies $`P^{*}/P`$ by at most the new value over the old, and the product telescopes. Pointwise in $(Z,W,H,\rho)$, a path has $`P^{*}\le 1_EP\cdot(\text{current value})/(p_0v_0)`$. A path to $c$ that is followed by a stop has $`P^{*}\le P\cdot\pi_cY(c)/(p_0Kv_0)`$, where $\pi_c$ is the nominal probability of a retry at $c$.

*The ways to fail.* Every path ends in a stop or an abort. So the tilted attacker wins unless one of the following happens, and we bound the probability of each in setting $i$.

- It makes more than $xK$ retries. A retry is chosen with probability at most $1-h_t\le e^{-1/(K\zeta_t+1)}$ in a phase $`t<m`$, and at most $(M-1)/M$ in phase $m$. So this costs at most $\mu_i\tau$.
- It stops within $xK$ retries, with no earlier pass. By Lemma 4 and our bound on nominal passes, this costs at most $1.001(\mathrm{adv}(T)+2^{-12}v_0+e^{-120})/(p_0Kv_0)$.
- It aborts. By Lemma 7(a), an abort at $(t,j)$ with $`\Sigma_{a_t}>A_{tj}`$ costs at most $`2^{-f_{tj}}v(t+1,j-1)2^{\Lambda}/p_0\le 2^{-10}/(m\bar{q}p_0)`$. Non-injective maps cost $2^{-21}/p_0$ in all.
- It resamples the true set, which costs $2^{-12}/p_0$, or overruns, which costs $2^{-45}/p_0$.

Over the three settings, the small terms total less than $0.004/p_0$, and the inequality follows. As for queries, the closures ask at most $121\cdot 1024Nz+2$ points, and the rest of the term $2^{17}Nz$ pays for the draws.

*The disjoint game.* In settings 1 and 2, put the other input set into $Z$ and its run into $c_0$, and keep that set in every retry. Drop the condition on $Q_1\cap Q_2$ from $Y_0$, and remove $`Q_{3-i}`$ from $R_i$ for $i=1,2$. The sets $R_i$ stay disjoint. The attacker outputs $(S_1,S_2,G')$ in these two settings, and $`(S'_1,S'_2,G)`$ in the third. ∎

## E. The advice needed to merge

A *merger* has kept only a short state in place of a set $S$. It is given a second set $V$ in full, and must output the digest of the union. A prover who knows both sets may help with advice. How short can the advice be?

The argument of section C returns, with the advice in place of the proof, and with Lemma 8 to keep the union's digest clear of planted points. Two things are new. The merger may be fully adaptive, so we charge for each of its calls as if it steered, and lower $x_0$ toward 2 so that a call is worth about one bit of advice. And a set from a small pool has little entropy to spare, so the random names must leak less than in Theorem 1. We arrange that by naming a member with a probability that falls with the square of its surprise.

### The merging game

Let $\mathsf{D}$ be a digest as in section D, but of any length. The hidden run is a randomized algorithm $\mathsf{St}^H(S;r)$. It asks a set $Q$ of at most $N$ points, and outputs an $\ell$-bit state $\mathsf{st}$, which might simply be $\mathsf{D}(S)$. A prover that knows $S$, $r$ and a set $V$ disjoint from $S$ sends advice $`X\in\{0,1\}^{\eta}`$. The deterministic merger $\mathsf{M}^H(\mathsf{st},|S|,V,\mathsf{D}(V),X)$ makes $q\ge 1$ calls, in any adaptive pattern. It outputs a digest, which should be that of $G=S\cup V$, or it rejects. The prover, the merger and $\mathsf{D}(G)$ together ask at most $z\ge 1$ points outside $Q\cup Q(V)$. An honest run draws $(S,G)$ from a pool distribution $(\alpha,\beta)$ and puts $V=G\setminus S$. We let $\mathrm{Dom}$ be the set of points that $\mathsf{St}$ can ask on its way to $\mathsf{st}$.

The attacker chooses disjoint sets $S$ and $V$ with $|G|\le n$, the randomness $r$, advice $X'$ and a set $G'\ne G$ with $|G'|=|G|$. It wins if $\mathsf{M}$, given the state $\mathsf{St}^H(S;r)$ and the advice $X'$, outputs $\mathsf{D}^H(G')$. A checker that is handed the union's digest, and only verifies it, is covered too if that digest counts toward $\eta$.

As before, fix a set of typical size pairs with $|G|\le n$, and let $\epsilon_s$ be the probability of missing it. Let $\gamma$ be the probability that the sizes are typical and $\mathsf{M}$ fails to output $\mathsf{D}(G)$.

### The bound for advice

In place of $\binom{q}{j}x_0^{q'}$, we count the ways to catch $j$ of the $q$ calls, with a factor $x_0$ for each other call that comes before the last catch but one. If that catch is call $i$, this gives $`\mathcal{G}_1=q`$ and

```math
\mathcal{G}_j=\sum_{i=j-1}^{q-1}\binom{i-1}{j-2}(q-i)\,x_0^{i-j+1}\quad\text{for }j\ge 2.
```

The attack learns the points of $R$ copies of $S$, closes at $2^{-a}$, and hides up to $J$ catches among random names, of which there are at most $m$ on average. It then makes $K$ retries.

**Theorem 7 (advice).** Assume (HC), with $g$ and $\epsilon_R$ as in Lemma 8 for an integer $R\ge 1$, and assume (F) for $(x_0,\vartheta)$. Let $N\le 2^{128}$, $p_0=1-g-\epsilon_s-\epsilon_R\ge 0.1$ and $`2^{-k}\ge\mathbb{E}[1_{\text{typical}}/\binom{O-|V|}{|S|}]`$. Choose integers $J\ge 1$ and $K\ge 100$, and reals $a\ge\log(1024z)$, $`0<m\le N`$, $\Lambda\ge 0$, $d>0$ and $f\ge\log(50e^{m/N}(J+1)/p_0)$. Put $`\mathcal{E}=\eta+f+\max_{j\le J}\log\mathcal{G}_j`$ and $f'=\Lambda+\log(200/p_0)$. Suppose that four conditions hold.

- (i) The advice is too short to name $J+1$ unlikely points: $`(J+1)a\ge\eta+f+\log\mathcal{G}_{J+1}`$.
- (ii) Making the catches by luck costs at most $\Lambda$ bits: $\log\frac{J!}{(J-j)!}+j\log\big(1+\frac{N}{m}(\frac{\mathcal{E}}{ja})^2\big)\le\Lambda$ for $1\le j\le J$.
- (iii) The set has more entropy than the view will leak: $\ell+\mathcal{E}+m(a+1.46)+da\sqrt{m}+f'/\vartheta\le k-f'-\log K$.
- (iv) The queries suffice: $T\ge RN+Kz+(\Lambda\ln 2+\ln(50/p_0)+2)N2^a$.

Then

```math
\mathrm{adv}(T)\Big(1+\frac{1.001\cdot 2^{\Lambda}}{p_0K}\Big)\ge 0.945-\frac{1}{1+d^2}-\frac{\gamma}{p_0}.
```

If the merger has naming algorithms with at most $q'$ steering calls, and $\gamma$ also counts the runs that violate this bound, then $`\mathcal{G}_j`$ may be replaced by $\binom{q}{j}x_0^{q'}$. For $q'=0$, no flags are needed: (F) is dropped, $`\mathcal{G}_j=\binom{q}{j}`$, and $\vartheta$ may be any number in $(0,1)$.

*Proof.* The public data $Z$ holds $V$, $|S|$, and $R$ copies of $S$ with their randomness. The continuation $\Phi$ runs the prover, the merger and $\mathsf{D}(G)$, and the checked points are the calls of the last two. The event $E$ says that the sizes are typical and $\mathsf{M}$ outputs $\mathsf{D}(G)$. So a pass with $S'\ne S$ wins.

*The nominal process.* Ask the runs of $\mathsf{St}$ on the copies, and the run of $\mathsf{D}(V)$, to get a view $`c_{-}`$. Output $\mathsf{st}$ to get $c_0$, and close at $2^{-a}$. For a large $M$, put $h=m/M$, and make $M$ name steps with $\phi(p,c)=(h/N)(a/s_p)^2$. The asks between $c_0$ and this point carry flags. Then make $K$ retries, with hard planting.

At $`c_{-}`$ we have $\mathrm{Lik}=\Xi=1$. So by Lemma 5(b), later views have $`\mathrm{Lik}/\Xi\le 2^{h'-\ell}/P(\mathsf{st}\mid c_{-})`$. Here $h'$ is the sum of $\ell$, the surprises of the names, the ask steps after $c_0$, and $1.46m\ge-M\log(1-h)$ for the blanks.

Put $B=k-f'-\log K$. Since $`\mathbb{E}[2^{-\ell}/P(\mathsf{st}\mid c_{-})\mid c_{-}]\le 1`$, Lemma 1 bounds the probability that the sizes are typical and some retry has $h'\le B$ and $S'=S$. It is at most $K2^{B-k}=0.005p_02^{-\Lambda}$. By Lemma 5(c), the same bound holds for the probability that the sum of the ask steps ever exceeds $f'/\vartheta$. An overrun for $y=\Lambda\ln 2+\ln(50/p_0)$ has probability at most $0.02p_02^{-\Lambda}$.

*The tilted process.* The attacker draws $S$, its randomness and $V$, outside the view and up to 300 times, until the sizes are typical and $Q\cap Q(G)\subseteq L^{\circ}$. By Lemma 8, outside a failure of probability below $10^{-11}$, the result has ratio at most $1/p_0$ to the honest distribution. The attacker then rehearses one honest merge $\rho$, in which the calls of $\mathsf{M}$ define the targets. It privately draws $J$ independent uniform steps from $`\{1,\ldots,M\}`$ to be forced, and these are distinct except with probability $J^2/M$. A forced step outputs the target if there is one. All other steps are nominal.

(a) *The targets run out.* Fix distinct forced steps, the advice $X$, indices $`i_1<\ldots<i_j`$ for the first $j$ catches, and the set $F$ of unforced steps among those catches. Every forced step before a catch is itself a catch, so the catches are made at $F$ and at the first $j-|F|$ forced steps. Let $\nu_i$ run $\mathsf{M}$ up to call $i$. By Lemma 6, $U\cap L^j$ consists of non-member calls before call $`i_{j-1}`$. There are at most $`i_{j-1}-j+1`$ of these, and none if $j=1$.

A forced catch multiplies $`P^{*}/P`$ by $1/\phi$, and an unforced one by $1\le(h/N)/\phi$. So by Lemma 6, the tilted mean of $2^{s_1+\ldots+s_j}$ on this event is at most $`(h/N)^{|F|}x_0^{i_{j-1}-j+1}/p_0`$. The sum over $F$, $X$ and the indices is at most

```math
(1+h/N)^M\,2^{\eta}\mathcal{G}_j/p_0\le e^{m/N}2^{\eta}\mathcal{G}_j/p_0.
```

With a bound on steering calls, keep to rehearsals $\rho$ that obey it, and use $|U\cap L^j|\le q'$ instead.

By Markov's inequality, for each $j\le J$, the surprises of the first $j$ catches total more than $\mathcal{E}$ with probability at most $1/(50(J+1))$. By (i), the same bound holds for a target left after the $J$-th catch and its closure, since every surprise is at least $a$; here we take $`e_{J+1}=e_J+1`$ in Lemma 6. These events cost 0.02 in all. Outside them, there are $j\le J$ catches with total surprise at most $\mathcal{E}$. No target is left after step $M$, since otherwise all $J$ forced steps would have been catches.

(b) *The ratio is at most $2^{\Lambda}/p_0$.* Fix such a path, and sum over the draws of distinct forced steps, each of which has probability $M^{-J}$. Each forced step must lie on a catch or on a step without a target. The draws that cover a given set of $r$ catches have total probability at most $M^{-r}J!/(J-r)!$, and each of those catches contributes $1/\phi$ to the ratio. The sum over all such sets is at most $`\frac{J!}{(J-j)!}\prod_{r\le j}(1+\frac{N}{m}(s_r/a)^2)`$. Since $N\ge m$, the logarithm of a factor is increasing and concave in $s_r\ge a$. So (ii) gives the claim.

(c) *The random names leak little.* Given $(W,H,\rho)$ and the past, the surprise that one nominal step adds has mean at most $ha$, and second moment at most $ha^2$. This is what the square in $\phi$ is for. By Cantelli's inequality for the centered sum, the total exceeds $ma+da\sqrt{m}$ with probability at most $1/(1+d^2)$.

(d) *Some retry passes.* Let $\mathrm{Ev}$ exclude the bad events of (a) and (c), a wrong output or too many steering calls in $\rho$, and an excess of ask steps, which costs 0.005 by (b). On $\mathrm{Ev}$, all $K$ retries have $Y=1$, and they have $h'\le B$ by (iii). The nominal process, cut off at an overrun, is itself an attacker with $T$ queries. So Lemma 4, with $`B_s=\{h'\le B\}`$, gives

```math
K\,P^{*}(\mathrm{Ev},\text{no pass})\le 1.001\,\frac{2^{\Lambda}}{p_0}\big(\mathrm{adv}(T)+0.025p_02^{-\Lambda}\big).
```

A pass may still be spoiled by $S'=S$, which costs 0.005, or by an overrun, which costs 0.02. So the tilted attacker wins with probability at least

```math
0.95-\frac{1}{1+d^2}-\frac{\gamma}{p_0}-\frac{1.001\cdot 2^{\Lambda}}{p_0K}\,\mathrm{adv}(T),
```

less terms that total below 0.005. That probability is at most $\mathrm{adv}(T)$, which gives the claim. In (iv), one unit $N2^a\ge 900N+z+2$ pays for the draws. A named point is a member, which the attacker has already asked. ∎

For an asymptotic statement, we need dilution in closed form. The proof of Theorem 4 in [the page on mergeable digests](../sets/mergeable-digest-barriers.md) gives it for what we call the *slot distribution*, in which $G$ picks one uniform element from each of $n$ disjoint lists, and $S$ keeps each element of $G$ independently with probability $1/8$. We take the size of the lists from the proof of Corollary 4 on that page.

**Corollary 8 (advice or state).** There are constants $c,c'>0$ such that the following holds for large $\lambda$. Let the universe have $n2^{\lambda}$ elements, and let $N\ge n\ge c'\lambda$, $\log(4Nz)\le\lambda/9$ and $q\le z$. Let a merger have at most $q'$ steering calls, with $\gamma\le 0.05$ under the slot distribution. Then $\lambda$-bit security needs

```math
\ell\ge\frac{cn\lambda}{\log N}\qquad\text{or}\qquad\eta+1.08q'\ge\frac{c\lambda^2}{\log N}.
```

Every merger has $`q'<q`$, so the corollary applies however adaptive the merger is.

*Proof.* Without the repeated draws, the proof of Theorem 7 holds with $p_0=1$ and with any public way of learning $L^{\circ}$. The right side then falls by the probability that the sizes are atypical or $Q\cap Q(G)\nsubseteq L^{\circ}$. Call the sizes typical if $|S|\ge n/16$, and let $L^{\circ}$ be the set of points that $\mathsf{D}$ asks on independent copies of $G$. Lemma 2, Theorem 4 and Corollary 4 of the cited page, with their proofs, then bound this probability by $0.05+1/4$ after $2^{\lambda}/(32e)+N$ queries. Here $V$ fixes $|S|$, and $k\ge 0.04n\lambda/\log(4N)$.

Take $(x_0,\vartheta)=(2.107,1/4)$, so that $`\log x_0<1.08`$. Take $a=\Lambda=\lambda/2$, $K=\lceil 2^{\Lambda+4}\rceil$, $m=1$, $d=3$ and $J=\max(1,\lfloor\lambda/(10\log N)\rfloor)$. If $\eta+1.08q'\le(J+1)(\lambda/2-\lambda/9)-f$, then (i) holds and $\mathcal{E}\le(J+1)a$. The left side of (ii) is at most $J\log(N\lambda^3)\le\Lambda$, and (iii) holds if $\ell\le k/2$ and $c'$ is large. So if both conclusions fail, $\mathrm{adv}(2^{\lambda}/64)>0.46$. ∎

The pair $(3,1/2)$ of Lemma 5(d) gives the corollary without interval arithmetic, with 1.6 in place of 1.08.

The argument needs a random split, with a constant share on each side. Small merges can be cheaper: a hash trie inserts one element with $O(\lambda\log n)$ bits of advice.

## F. The figures at 128 bits

At 128 bits, the closed forms give much less than the theorems, or nothing. The hypotheses of Corollaries 3 and 8 fail for $N\ge 2^{13}$ and the call counts below; those of the closed forms in Theorem 5 fail for the rows of the table of signatures. Corollary 2, however, applies. For the polynomial below, at the best $T$ and with $\delta$ enlarged where that helps, [its first case](../../code/signing/opening-signature-floors/further_cases.out) rules out 598 bits rather than 1,211 at $N=2^{13}$, and 162 rather than 352 at $N=2^{24}$. For $D\ge 1$ its second case reaches at most $\mu=205$, short of the 256 bits of the value, and so rules out no proof. So we search for parameters that meet the conditions of the theorems themselves. A length or call count is ruled out if they give $\mathrm{adv}(T)\ge T/2^{128}$ for some $T$, always for an attacker with classical queries and unlimited computation.

The searches run over grids in double precision, so an entry need not be the best that its theorem allows. They save the parameters of each entry, and [a separate program](../../code/signing/opening-signature-floors/check_entries.py) checks every condition of the theorem at those parameters, in integer and interval arithmetic. [Its output](../../code/signing/opening-signature-floors/check_entries.out) lists the entries. [Another program](../../code/signing/opening-signature-floors/further_cases.py) finds and checks by the same method [the figures outside the tables](../../code/signing/opening-signature-floors/further_cases.out) for a quantum claim, for steering rounds and for further signature lengths, and evaluates Corollary 2 in interval arithmetic. An entry is *vacuous* if the search finds no positive length.

The rows with 384-bit values are also computed at 128 bits: they hold at higher security levels too, but are not tuned for them. For proofs, signatures or advice of variable length, subtract one bit from each length that is ruled out.

A classical attacker is also a quantum one, so the theorems apply to schemes that must resist quantum queries, as long as the honest calls are classical. Every entry uses $`T<2^{128}`$, where $T^2/2^{256}\le T/2^{128}$. So each entry also holds for a scheme whose quantum advantage is below $T^2/2^{256}$, which is roughly the aim of [profile P2](../../conventions.md#profiles-p1-and-p2). A scheme that claims only $T^2/2^{128}$, with no separate classical claim, gets far less. We compute 17 bits in place of 1,211 for the polynomial at $N=2^{13}$, nothing at $N=2^{16}$, and 128 bits in place of 760 for the signature. We have no stronger bound that uses quantum queries.

### Openings

We [apply Theorem 1](../../code/signing/opening-signature-floors/opening_floors.py) with $q_O=2N$. Unless a row says otherwise, the commitment has $\alpha=256$ bits, the verifier has $q=2^{10}$ and $q'=0$, and the attacker chooses the request. The polynomial has degree below $2^{13}$, over a 256-bit field. The vector is opened at as many positions as condition (2) needs. Each entry is the longest proof, in bits, that we rule out.

| $\log N$ | 13 | 16 | 18 | 20 | 24 |
| --- | --- | --- | --- | --- | --- |
| Polynomial | 1,211 | 976 | 767 | 565 | 352 |
| Polynomial, $q=q'=128$ | 1,056 | 806 | 595 | 389 | 170 |
| Polynomial, $q=q'=512$ | 416 | 171 | vacuous | vacuous | vacuous |
| Polynomial, 384-bit field and commitment | 1,083 | 860 | 644 | 514 | 224 |
| Evaluation of a set of 8,191 elements of 255 bits | 1,212 | 954 | 766 | 566 | 353 |
| Vector of $2^{20}$ bits, opened at 227 to 266 positions, depending on $N$ | 927 | 688 | 559 | 453 | 293 |
| Polynomial, at a point that the verifier draws once | 153 | 132 | 68 | 13 | vacuous |

The first entry shows where the bits come from. With $T=2^{125.7}$, the attacker can close at $a=105.345$ and make $J=14$ catches among $M=504$ name steps. Fifteen names would take 1,580 bits. Condition (1) deducts about 113 for the choice of calls and its margin, and the value takes 256, which leaves 1,211.

That attacker tries $K=2^{110.5}$ requests against one commitment. In the last row it gets a single try, by remark (ii), and the bound is much lower. Hashing the point, in a domain that the committer never asks, does not have this effect if the prover has enough freedom in the hash's input. By remark (iii), the first row still holds if the prover chooses 240 bits of that input.

Each steering call lowers the bound by about 1.6 bits, and at $q=q'=1000$ every entry is vacuous. Condition (1′) allows any number of them in $D$ rounds, but gives little at these sizes. Under it, the first row falls to 95 bits at $D=1$ and $N=2^{13}$, with $J=M=8$ and $a=106.385$. It is vacuous at $D=1$ from $N=2^{16}$ on, and at $D=2$ for every $N$ in the table. So the table reaches an opening that builds its own trees, as a low-degree test does, only if the verifier checks few of their paths or their addresses lie outside $\mathrm{Dom}$.

### One-time signatures

We [apply Theorem 5](../../code/signing/opening-signature-floors/opening_floors.py) to perfectly complete schemes with $N=2^{10}$, $q_O\le 2N$ and $q'=0$, at $T=0.66\cdot 2^{128}$. For comparison we take the subset scheme, with the smallest subsets that can index the messages. With 130-bit secrets and answers of at least 131 bits, its bound $(T+1)(2^{-130}+u)$ gives 128-bit security. That is for one key, whose 1,024 images take at least 16.8 kB. Against many keys a query $(i,x)$ targets all of them, and the bound grows in proportion to their number, unless each key puts a distinct identifier into its hash inputs. Lengths are in bits.

| Message length | 16 | 32 | 64 | 88 |
| --- | --- | --- | --- | --- |
| Longest signature ruled out, $q=32$ | 107 | 297 | 542 | 760 |
| Longest signature ruled out, $q=512$ | 103 | 261 | 396 | 417 |
| Signature of the subset scheme | 260 | 520 | 1,040 | 1,560 |

At $q=32$, the two are a factor of about two apart. The bounds grow with the message because Theorem 5 needs $|\mathcal{M}|\ge 2^8N^J$. They stop growing at 88-bit messages, or 68-bit ones for $q=512$, so they stay far below the lengths of standard hash-based signatures.

If the verifier's calls may steer, in $D$ rounds, condition (1′) lowers the 760 to 325 at $D=1$ and to 180 at $D=2$.

The factor of two depends on $q$ and on the message length. For 88-bit messages the subset scheme makes only 12 verifier calls, and at $q=12$ the bound is 885 bits. To index 256-bit messages it reveals 44 secrets, or 5,720 bits, against a bound of 720 at $q=44$. In our game the signed message is uniform, so hashing it first to 133 bits adds only $(T+1)2^{-133}$ to the scheme's bound. The scheme then reveals 19 secrets, or 2,470 bits, against 903 at $q=20$.

### Unions

Sets have the capacity $n=8191$, the number of [published values under one proof](../../conventions.md). We [apply Theorem 6](../../code/signing/opening-signature-floors/union_floors.py) with $\gamma\le 0.003$ and $q_P+q_V\le 2N+64$. The prover's $q_P$ calls must include its own commitments, transcript hashing and grinding (proof of work), since every retry repeats them.

Each entry is a number of calls that a checker must make at points of the three digests. Unless a row says otherwise, digests and answers have $\ell=\sigma=256$ bits.

| $\log N$ | 13 | 15 | 17 | 18 | 20 | 22 | 23 | 24 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Points of $b=768$ bits | 60 | 58 | 56 | 55 | 53 | 52 | 52 | 51 |
| $b=768$, disjoint game | 60 | 58 | 56 | 55 | 53 | 52 | 50 | 49 |
| $b=896$ and $\sigma=512$, the widths of BLAKE3 | 58 | 55 | 54 | 52 | 51 | 49 | 49 | 47 |
| $b=1152$ and $\ell=\sigma=384$ | 53 | 52 | 49 | 49 | 46 | 44 | 43 | 41 |

An entry also covers every smaller $N$. So a cheap digest with a costly prover still gets the bounds of the last column, as long as $q_P+q_V\le 2^{25}+64$.

These bounds do not come from birthday collisions. Every entry stands if a secure scheme is allowed the advantage $T/2^{128}+T^2/2^{256}$, with $T^2/2^{384}$ as the second term in the last row.

A long digest weakens the bound, because it uses up much of the attacker's budget at the start. With $\ell=8192$, about 1 kB, the first row falls to 49, 42, 39, 34 and 29 at $\log N=13,18,20,22,24$.

Here is the 51 of the first row in more detail. The pool has $O=16{,}047$ elements, and $\beta=1/2$. Condition (HC) holds with $(\xi,\theta)=(0.34,0.2631)$ between a half and the union, and with $(0.3,0.38)$ between the halves. Spending an eighth of the queries on copies then gives $p_0=0.6436$. Each half has $k=12{,}788$ bits of entropy, enough for $m=19$ opening steps with $s=116$. The union has 16,038 bits, enough for 24. For 16 checked members, $\log(1/v_0)$ is then 98.54 for a half and 94.06 for the union, against $\log K=97.9$. With $\tau=0.08$, the theorem gives $\mathrm{adv}(2^{124.5})\ge 0.152$, where security allows 0.0962 even with the birthday term.

That entry has little to spare. It survives any one of the changes to $q_P=2^{26}$, $\ell=320$ or $\gamma=0.1$. But we get 50 at 127-bit security, or if a point carries a 24-bit address beyond its 768 bits, and we get 49 at $N=2^{25}$.

We do not know whether the bound is tight. The first row comes to 17 to 20 calls per digest. Without grinding, tying a set that is fixed in advance to its honest digest takes 66 calls with [a non-explicit 128-bit digest](../sets/coupled-short-tags.md), and 243 with [an explicit ternary tree](../recursion/foreign-object-absorption.md).

In our game the attacker chooses all three sets, and a 128-bit digest falls to a birthday search: the attacker hashes sets of one size until two collide, and presents the honest proof for one with the other. The 256-bit form of the non-explicit digest binds chosen sets in 72 calls, with the bound $`0.46\,T/2^{128}+T^2/2^{257}`$. It takes about 153,000 calls to compute, each with an address beside its 768 bits, and one of them has a 512-bit answer. So the entry to compare is the 52 in the third row at $N=2^{18}$, or about 17 calls per digest.

### Advice

We [apply Theorem 7](../../code/signing/opening-signature-floors/advice_floors.py) at the same capacity, with $\gamma\le 0.003$. The hidden set takes a share $\alpha/\beta=0.35$ of the union. We put $z=2N+q$, so the prover may make $N$ calls beyond those of $\mathsf{D}(G)$. Each entry is the longest advice, in bits, that we rule out.

| $\log N$ | 13 | 16 | 17 | 18 | 20 | 22 | 24 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| State of $\ell\le 8192$ bits, $q=64$ | 1,295 | 933 | 833 | 727 | 612 | 503 | 398 |
| $\ell\le 8192$, $q=128$ | 1,218 | 856 | 761 | 656 | 543 | 435 | 331 |
| $\ell\le 384$, $q=64$ | 1,399 | 948 | 836 | 811 | 613 | 503 | 490 |
| $\ell\le 8192$, $q=64$, no steering calls | 1,343 | 989 | 886 | 779 | 665 | 556 | 451 |

For mergers with at most 64 calls and $N\le 2^{17}$, the first row rules out the 100 bytes of advice in [Conjecture 4](../../13-open-problems.md). Each further call by the merger lowers the bound by about a bit, so it becomes vacuous from about $q=1300$ at $N=2^{13}$, and from about $q=450$ at $N=2^{24}$.

Allowing for a birthday term $T^2/2^{256}$ costs at most 8 bits in the first row of this table, and likewise in the first row for openings.

## G. Related work, Lean and open questions

### Related work

[The page on canonical set digests](../sets/canonical-set-digests.md) gives simpler forms of the arguments in sections D and E, with close relatives of our Lemmas 1 to 3, 7 and 8. Its Theorem 2 treats the disjoint game without the sizes, and gives 55 to 46 calls where our table has 60 to 49. Theorem 6 gains by asking $2^s$ candidates at each opening step, by letting the abort threshold depend on the state, by fixing the length of the last phase, and by using the nominal process as a second attacker. Outside the disjoint game, it also keeps the other input set hidden. That page's bound on advice restricts how the merger finds its calls, where Theorem 7 charges for each call instead.

[Boneh, Guan and Zhandry](https://eprint.iacr.org/2023/250) drew attention to the long-standing problem of proving any nontrivial bound on the length of random-oracle signatures. [Barak and Mahmoody](https://eprint.iacr.org/2008/033) bound calls rather than length: a one-time signature with $n$ calls in all falls to $2^{(1+o(1))n}$ queries, and with a constant factor lost in $n$ this extends to a random permutation or an ideal cipher.

Other results concern restricted families. [Bleichenbacher and Maurer](https://doi.org/10.1007/3-540-48658-5_9) model signatures as graphs of hashes, and [Zhang, Cui and Yu](https://eprint.iacr.org/2023/850) show that among trees of a given size, hash chains index the most messages, and that a constant sum is the best encoding for chains of equal length. For signatures built from hash chains, [Khovratovich, Kudinov and Wagner](https://eprint.iacr.org/2025/889) bound the cost of verification at a given length.

For many-time signatures, [Chayet, Haitner, Marty and Yogev](https://eprint.iacr.org/2026/2237) derive a nearly cubic bound from a conjecture. We treat that bound for stateless schemes on two other pages, one for [forgers that may redraw oracle answers](signature-redraw-floors.md) and one for [ordinary forgers](plain-signature-floors.md).

### Lean

The theorems are proved on paper, above. [Lean](../../lean/signing/opening-signature-floors/) proves single steps of them, each in a finite probability model of its own, with the facts that a step needs from elsewhere as hypotheses.

- **Lemmas.** The tail bound of Lemma 2, given its recurrence; the sum in Lemma 4, given the bound for one retry; Lemma 5, with part (b) for asks, part (c) under (F) and part (d) for $(3,1/2)$; and Lemma 7, given the formulas of Lemma 1, with part (b) for fixed public data. Soft planting for a fixed view and input is in [the folder for coupled short tags](../../lean/sets/coupled-short-tags/).
- **Theorem 1 and Corollary 2.** The ratio over one block; the union bound of step (a), assuming the moment bound; step (b); the constants $13/64$ and $7/64$, conditional on the inequalities of steps (a) to (c); and the parameter choice of Corollary 2, outside the setting of remark (ii), with an instance at 128 bits and a bound on the reach of its second case there.
- **Theorems 6 and 7.** The convexity step for catches, and the sums over the three settings and over unforced catches.

### Open questions

- **Are the bounds for openings tight?** With ordinary binding, a Merkle tree opens $\kappa$ positions in $O(\kappa\log(T/\varepsilon)\log n)$ bits. For $\kappa\le\log(T/\varepsilon)$, that is a factor $\log n\cdot\log N\cdot\log(T/\varepsilon)/\log T$ above the main term of Corollary 3. [Chiesa and Yogev](https://eprint.iacr.org/2021/281) get shorter arguments from a tree with weaker binding. Does our bound hold in a game weak enough for their tree to meet it, up to $\log n\cdot\log N$?
- **What about whole arguments?** The bound of [Haitner, Nukrai and Yogev](https://eprint.iacr.org/2022/178) for succinct non-interactive arguments assumes salted soundness. Does it hold with ordinary soundness?
- **What about fully adaptive verifiers?** Our bounds in bits become vacuous when there are many steering calls in many rounds.
- **Can a different kind of checker do better?** Theorem 6 is for a stateless, deterministic checker of one balanced, random split, with an unkeyed digest. We do not know whether it holds for a checker that sends fresh public challenges, or for each union in a small batch. Keyed digests and skewed splits are open too. So is a union whose digest is only a claim carried forward, although section H of [the page on canonical set digests](../sets/canonical-set-digests.md) sketches one case.
- **Can 100 bytes of advice suffice** with a state of 8,192 bits, if $N\ge 2^{18}$ or the merger makes many more than 64 calls? Theorem 7 also says nothing about a checker whose handed-in digest is longer than the table's entry, and it does not exploit a merge in which both sets are hidden.
- **Do the bounds survive in richer models,** with a random permutation as the oracle, or with a secret or preprocessed setup?
