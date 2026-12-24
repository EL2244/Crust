# A lower bound in bytes on the replies of one class of hash signers

A signing *device* keeps a seed and no other state. For each message it sends a *reply* to its *host*, the untrusted computer that drives it, and the host completes the reply to a signature. A signature takes 64 bytes with curves, and 17 kB with SLH-DSA-128f ([Chapter 4](../../04-signing.md) surveys the options). But the host is much stronger than the device, and can help. It can cache the top of the tree, *grind* counters until a message digest is convenient, and *search* for bits that the device leaves out. How short can the reply become?

Our [general lower bounds on stateless hash-based signatures](plain-signature-floors.md) are asymptotic, and say nothing at practical sizes. Here we get a bound in bytes by keeping to a narrow class of signers, which work as SPHINCS+ does, by revealing whole values from a fixed graph of hashes. At 126-bit security for $2^{64}$ replies, with a device and verifier that together compute $2^{15}$ to $2^{18}$ distinct hashes per reply, and a fixed cache built with $2^{16}$ to $2^{24}$, the bound runs from 1.3 to 5.7 kB, rounded down. The lower end allows the host $2^{30}$ hashes each for grinding and searching, and the upper end allows neither.

## The idea

Picture a hypertree: a tree of Merkle trees, in which each leaf is a one-time key that signs the root of the tree below. A forger collects $N$ signatures. It then turns the clock back to just before signature $i$, invents the secrets that it has not seen, and runs the signer on a new message. Any tree that the device had not yet visited it builds from scratch, with real hashes, so that tree verifies. But where its path leaves the old trees, an old one-time key has to sign a made-up root. Here is the forger's only obstacle: it cannot *open* an old hash value, by giving a preimage, unless one of the $N$ signatures opened it.

So in a secure scheme, a freshly made signature almost always needs an old value that was never opened. Yet the real signature $i$ needed none, since it was among the signatures that did the opening. The list of opened values therefore predicts the real signatures remarkably well, and a list that predicts so well must take many bits to describe. At 126-bit security, if one try costs the forger $2^{16}$ hashes, it takes at least 109 bits per signature. This holds at every scale, whether $N$ is a million, a billion or $2^{64}$.

No layer of the hypertree can provide those bits for long. Take a layer of a million trees with 16 leaves each. Well before a million signatures, a signature nearly always meets a new tree there, which the forger can make up. Well after 16 million, nearly every leaf has been used, and the forger can copy what it signed. The layer resists only in between, for about four doublings of $N$. Every doubling beyond the host's cache needs a layer that resists there, and every such layer adds its values to every reply. Wider trees last longer, but the device must compute all the leaves of each tree that it visits, so its budget limits their width.

## Result

We work in the random-oracle model, with a classical forger that has unlimited computation and pays only for its oracle queries. Take a signer with 128-bit values in the class of Section 1. Let it have 126-bit security for $2^{64}$ replies, in the sense that a forger gains at most $2^{-126}$ per query (*level* 126 in Section 1). Let its messages have 203 bits or more, and let its verifier make fewer than $2^{93}$ queries on any input.

Two budgets then determine the bound. The first, $q$, is roughly the most queries that the device can make for one reply, with any counter running to its cap. The verifier usually just repeats queries that the signer has made, but if it hashes the message further, those queries count too. Condition (W4) and Section 4 together give the exact count. The second, $Q_0$, counts the queries of the setup, from which the host keeps a fixed cache. The table gives lower bounds on the mean reply, and so on the longest, in bytes, summed over all rounds in a self-delimiting encoding (Proposition 5). On the left the host only caches. On the right it also spends up to $2^{30}$ queries per reply on grinding, and $2^{30}$ more on searching.

| $q$ | Cache only: $Q_0=2^{16}$ | $2^{20}$ | $2^{24}$ | Also grinding and search: $Q_0=2^{16}$ | $2^{20}$ | $2^{24}$ |
|-|-|-|-|-|-|-|
| $2^{15}$ | 5,759 | 5,119 | 4,511 | 3,747 | 3,326 | 2,932 |
| $2^{16}$ | 4,111 | 3,695 | 3,279 | 2,736 | 2,449 | 2,174 |
| $2^{17}$ | 3,119 | 2,799 | 2,495 | 2,109 | 1,900 | 1,692 |
| $2^{18}$ | 2,447 | 2,207 | 1,983 | 1,679 | 1,523 | 1,354 |

SLH-DSA-128f uses 22 layers of trees with 8 leaves, 35 chains of 15 steps under each leaf, and 33 few-time trees with 64 leaves. Let the host cache the top tree. Excluding the derivations of secrets from the seed, which Section 1 does not count, [the budgets](../../code/signing/hash-signer-reply-floor/bounds.out) are $q=92{,}708$ and $Q_0=4{,}215$. With a host that only caches, the bound there is 3.9 kB, against a signature of 17 kB. We do not know how much of that gap a scheme can close, and we do not show that the class contains a scheme for every entry.

The bound weakens if the host keeps adding to its cache. For a host that remembers every reply, the entry 3,279 becomes 2,495 after about 65,000 replies, and 1,791 after about 17 million. It also weakens for a host that works harder: with $2^{40}$ queries each for grinding and searching, the right half runs from 1,058 to 2,851 bytes. Section 4 gives the conditions. All these bounds use the scheme's classical level (Section 2).

## 1. The class $W(n)$

The random oracle is $f$. A scheme has *level $\lambda$ for $Q$ replies* if every forger with at most $Q$ replies and $C$ queries wins with probability at most $(C+v)2^{-\lambda}$, where $v$ is the number of the verifier's queries. A forger attacks one key and plays the host. It sees the cache, chooses the messages and the host's randomness, and sees every reply. It wins if its output is accepted on a message for which it asked no reply. Our forger in Section 2 asks only for uniform messages and follows the host's program, so Theorems 3 and 4 hold even for schemes that resist nothing more. They do not cover a scheme whose security needs the cache or the replies to stay secret.

The oracle's answers are cut into slices of one width $n\ge\lambda$, which we call *wires*. There may be no scheme with $\lambda=n$, so we take $\lambda=126$ for 128-bit wires. A *run* is the signing of one message. The class $W(n)$ is defined by five conditions.

**(W1) The hashes form a fixed graph.** Each query carries a *tag* $\theta$, like an address in SPHINCS+. The tags are well ordered by dependence, and each has a fixed list of input wires, produced by lower tags. A tag's *honest point* is $\theta$ together with the values of those wires, and $`y_\theta`$ is the oracle's answer there. The device queries only honest points, and we say that it *reads* their tags.

A *run tag* of a message $m$ holds all of $m$, or depends on a tag that does. Only a run on $m$ reads, queries or evaluates it. A tag is *sealed* if it is never evaluated in the sense of (W2), whatever the answers $y$ are. Tags that hold the seed are sealed. A tag that is neither sealed nor a run tag is *ordinary*. In a hypertree the message digest is a run tag, the derivations of secrets from the seed are sealed, and the chain steps and tree nodes are ordinary.

Setup reads a set $D_0$ of tags, closed under inputs, of which at most $Q_0$ are unsealed. The host keeps a named set $c_0$ of their wires, as its key and cache, and is reset to it before each run.

**(W2) The reply supplies wires.** In a run on a new uniform message $m$, the device reads a set of tags that is closed under inputs outside $D_0$. The host, the verifier and any circuit that checks the signature together *evaluate* a set $E$ of tags. Each of these is a run tag, is read by the device in this run, or lies in $D_0$. Each input of $E$ is a slice of a tag in $E$, is in $c_0$, or else is in the *supplied* set $S$. The tags that produce $S$ are outside $E$, and are read by the device in this run or lie in $D_0$. A wire of $S$ with an unsealed producer must be an input of $E$.

The reply is a function of $S$, with its values, and of a side string $\tau$. Acceptance is a function of $m$, $\tau$, $c_0$, $S$ and the answers on $E$, and completeness is perfect for every $y$. The host can list $E$ from $m$, its randomness, $c_0$, $S$, $\tau$ and the earlier answers on $E$. If the evaluators know the inputs of a non-run tag whose answer steers the run, such as a failed counter, that tag is put in $E$. Outside $D_0$ it then counts as read, even if the device could skip it.

**(W3) Hidden values never steer.** Fix $m$ and the host's randomness. Let $y'$ agree with $y$ on the sealed tags and the run tags, and also on the answers of $E$ and the wires of $c_0$ and $S$ that $y$ gives. Then $y'$ gives the same $D_0$, $c_0$, set of tags read, $E$, $S$ and $\tau$.

**(W4) Every new tag has a new input.** Each ordinary tag outside $D_0$ has a *birth wire* among its inputs, fixed by the tag. The producer of that wire is outside $D_0$, and is first read in the same run as the tag itself.

This condition also fixes the budgets. A run reads on average at most $q$ ordinary tags outside $D_0$. The tags of a run, sealed ones included, carry at most $q$ slices that are the birth wire of some tag, read or not. In any run, at most $q_1\ge q$ distinct unsealed tags outside $D_0$ are queried by the device or the host, or lie in $E$. Only $q_1$ has to cover a counter that runs to its cap, the host's grinding on run tags, or run tags that are left to the verifier.

**(W5) Tags are used at fixed rates.** A *world* is the part of $y$ outside the run tags, that is, everything about a key that does not depend on the message. A run *touches* a tag if the tag is in $E$ or has a slice in $S$. Each ordinary tag outside $D_0$ has two numbers $a\ge\eta>0$, fixed by the tag. In every world, either the tag is never touched, or a run reads it with probability $a$ and touches it with probability $\eta$. In our layer of a million trees, a chain step has $a=10^{-6}$ and $\eta=a/16$.

Theorem 4 uses an alternative to (W5), which fixes the rate of reading and leaves the rate of touching free.

**(W5′)** Each ordinary tag outside $D_0$ has a number $a>0$, fixed by the tag, and in every world a run reads it with probability $0$ or $a$. Ordinary tags outside $D_0$ that take the same supplied wire as input are first read in the same run.

Run tags are new in every run unless a message repeats, and Lemma 1 pays for repeated messages. Given the world, runs are then independent and identically distributed.

**A searching host.** The reply need not spell out $S$. The host may recover the missing bits by trial, with $z$ queries. A query at an honest point is a *hit*, and any other is a *miss*. The misses are not part of $E$ and do not count toward $q_1$. The object to be forged is $(S,\tau)$. A false match may make the search fail, and a trial may hit a non-run tag outside $E$ by accident. We require each to have probability at most $z2^{-n}$ per run, so that the two together have probability $\delta\le 2z2^{-n}$. This holds if the host checks each trial against a whole wire, and if each non-run tag outside $E$ that it queries has an input wire about which the cache and the run reveal nothing. We also require $n\ge\lambda+2$ for a searching host.

**What is inside.** The class contains hypertrees of hash chains, with a cached top and with forests or other few-time keys at the bottom. It allows merged authentication paths, wide answers cut into wires, secrets derived by sealed tags or from subkeys, and seed trees that are expanded whole in one run. It also allows secret indices and randomizers, capped counters with a sound fallback at the cap, and any number of rounds between device and host.

**What is outside.** The bound says nothing about signers that keep state, sometimes fail, use lattices, or reply with a proof about the hash. Nor does it cover values that are short, of mixed widths or summed, inner counters ground by the host, or a hidden child key that is redrawn until it fits. Condition (W5) allows positions picked by the message digest, as in SPHINCS+. It excludes random choices that are fixed with the key and change how often a tag is used, as can happen when the hash of a child key picks which key signs it, or when sibling nodes share a pool of keys. Such pools are covered only by Theorem 4.

Condition (W4) excludes an ordinary tag whose inputs are all old when a run first reads it, and the proof leans on this. Our [lower bounds against redraws](signature-redraw-floors.md) need no fixed graph, but their forger may redraw oracle answers after its last signing query. The forger here cannot redraw, and gets the same effect only through (W4): a birth wire is a free salt, and a new salt gives a new answer.

## 2. The forger

Inventing a key that fits the signatures is the method of [Barak and Mahmoody](https://eprint.iacr.org/2008/033). Signing by revealing values of a fixed graph of hashes goes back to the one-time signatures of [Bleichenbacher and Maurer](https://doi.org/10.1007/3-540-48658-5_9), and [Chayet et al.](https://eprint.iacr.org/2026/2237) survey the earlier bounds for that model and for other restricted families. Among these, [Khovratovich, Kudinov and Wagner](https://eprint.iacr.org/2025/889) bound the verifier's work at a given size, for one-time keys made of chains. Grinding a counter to shorten a signature comes from the SPHINCS+C of [Kudinov, Hülsing, Ronen and Yogev](https://eprint.iacr.org/2022/778). Section 11 of [the page on redraws](signature-redraw-floors.md) describes other related work.

Our forger asks for $N\le Q$ replies on uniform messages. Fix $i\le N$, and let $D$ be the old tags: $D_0$ and the tags read in the runs before $i$. The *frontier* $\mathrm{Fr}$ consists of the ordinary tags that have a slice in $c_0$ or in some $S$, but are in no $E$ of the $N$ runs. These are the values that the forger has seen but never seen opened. Let $\beta_i$ be the probability that a new run has $E\cap D\cap\mathrm{Fr}=\emptyset$, when it uses $y$ on $D$ and fresh draws at all other tags.

A try costs the forger $q_1$ queries and succeeds with probability about $\beta_i$. Security should therefore keep $\beta_i$ below about $q_12^{-\lambda}$, and the first lemma shows that it does so on a logarithmic average.

**Lemma 1 (new runs meet the frontier).** Let a scheme satisfy (W1) to (W4) and have level $\lambda\le2^{15}$ for $Q$ replies. Let its message space $M$ have $\vert M\vert\ge2^{\lambda+13}Q$, and suppose that $T_0=2Q_0+Q(2q_1+z)+v\le2^{\lambda-30}$. Then

```math
\mathbb E\ln\frac1{\beta_i}\ \ge\ \lambda_1:=-\ln\left(q_12^{-\lambda}+q2^{-n}\right)-10^{-3}.
```

*Proof.* The forger first invents a past. The answers $`y_\theta`$ are independent and uniform, and independent of $f$ away from the honest points. The forger's view is $c_0$ and, for each run, $m$, the host's randomness, $\tau$, $S$ and $E$, with their values. By (W3), given this view, the unknown slices of ordinary tags are uniform and independent of the other answers. The forger builds answers $y'$ on $D$, from the lowest tag upward:

- For sealed tags and old run tags, it draws from the distribution given the view, without queries.
- For evaluated tags, it uses the real answer.
- On $\mathrm{Fr}$, it keeps the known slices and draws the others.
- At any other tag, it queries $f$ at the point made from $y'$. Whether or not this point is honest, its value is uniform given the past.

So $y'$ on $D$ has the same joint distribution with the view as $y$ has, and $f$ agrees with $y'$ on the ordinary tags outside $\mathrm{Fr}$. These queries, the completion of the replies, the evaluation of each run's $E$ and the final verification together number at most $T_0$.

A *try* runs device and host on $y'$ with a new message, and evaluates $E$. It draws the answers of new sealed tags, and queries $f$ at new unsealed tags, at most $q_1$ times. By (W4), its points at new ordinary tags differ from the honest ones unless a new birth wire takes a given value. That has probability at most $\varepsilon=q2^{-n}$, and the same holds for the points of any one other try. If $E$ misses $D\cap\mathrm{Fr}$, then every evaluated point has its real answer, and the output is accepted.

Write $\beta$ for the value of $\beta_i$ on $y'$, and condition also on $y$ outside the run tags of unsigned messages. One try wins, with no honest point among its new ordinary tags, with probability $b\ge\beta-\varepsilon$. Two given tries both do so with probability at most $b(b+\varepsilon)$. By the second-moment inequality, one of $K$ tries wins with probability at least

```math
\frac{Kb}{1+K(b+\varepsilon)}\ \ge\ \phi(Y)-K\varepsilon,\qquad\text{where }Y=\ln\frac1\beta\text{ and }\phi(Y)=\frac1{1+e^Y/K}.
```

Take $K=\lceil2^{11}T_0/q_1\rceil$, so that the tries dominate the forger's cost. The level then gives

```math
\mathbb E\,\phi(Y)\ \le\ \omega:=K\left(q_12^{-\lambda}+q2^{-n}\right)\left(1+2^{-10}\right)\ <\ 2^{-17}.
```

The factor $1+2^{-10}$ absorbs the $T_0$ other queries, the repeated messages, which have probability at most $Q^2/\vert M\vert+K(Q+1)/\vert M\vert$, and the failed searches, which have probability at most $Q\delta\le2^{-12}Kq_12^{-\lambda}$.

It remains to pass from $\phi(Y)$ to $Y$. The function $\phi$ is decreasing, at least $1/2$ on $[0,\ln K]$ and convex beyond. So on $Y\ge0$ it lies above its tangent at any $y_0$ with $\phi(y_0)(1+y_0)\le1/2$. The point with $\phi(y_0)=\omega$ is one such, and its tangent gives $\mathbb EY\ge y_0=\ln K+\ln(1/\omega-1)\ge\lambda_1$. ∎

The forger makes about $2^{11}T_0$ queries, and the level is used only at that size. For the table of bytes this is [about](../../code/signing/hash-signer-reply-floor/bounds.out) $2^{91}$ to $2^{107}$ queries. So the bounds apply to a scheme that resists quantum forgers, but only at its classical level. A guarantee of the form $C^2\cdot2^{-\kappa}$ gives only level $\kappa-\log_2C$ at $C$ queries. At $\kappa=128$, which suits the $2^{64}$ quantum queries of [profile P1](../../conventions.md#profiles-p1-and-p2), it gives nothing at these sizes, and we have no quantum form of the lemma.

Next we bound the same quantity from above, by the length of a description of which tags were opened. We describe them by guessing. Color each tag at random, blue for "will be opened" and red for "will not", where *odds* $u$ mean blue with probability $u/(1+u)$. A correct guess of blue then costs $\ln(1+1/u)$ nats, and a correct guess of red costs $\ln(1+u)$.

**Lemma 2 (coloring).** Let the $N$ runs be those that arrive by time $t$ in a Poisson process of rate 1. The *history* is the runs' times and messages, the host's randomness, and the answers $y$ on $D_0$ and on the tags read or evaluated so far. Give each ordinary tag odds $u$, fixed by $t$ and by the history up to the end of the run that first reads the tag. Let $\mathrm{Re}$ be the set of ordinary tags that are evaluated by time $t$, but not in that first run. Then

```math
\mathbb E\sum_i\ln\frac1{\beta_i}\ \le\ \mathbb E\left[\sum_{\mathrm{Re}}\ln\left(1+\frac1u\right)+\sum_{\mathrm{Fr}}\ln(1+u)\right].
```

*Proof.* Color the tags independently at these odds, and include the colors in the history. Let $G_i$ be the event that in run $i$, every ordinary tag of $E$ that is in $D$ and not yet evaluated is blue. Let $b_i$ be its probability given the history before the run. Tags are read adaptively, so given that history the answers outside $D$ are fresh, as in the definition of $\beta_i$. Then $\prod_i\mathbf 1[G_i]/b_i$ has mean at most 1. If $\mathrm{Re}$ is all blue and $\mathrm{Fr}$ all red, then every $G_i$ holds and $b_i\le\beta_i$. So the probability of such a coloring, times $\prod_i1/\beta_i$, has mean at most 1. Take logarithms and apply Jensen's inequality. ∎

Call a tag's term on the right its *cost* at time $t$. Together the lemmas say that the costs must add up to about $\lambda_1t$ or more. Precisely, let $Q\ge2^{40}$ and $t\le t_1=Q(1-2^{-10})$, so that more than $Q$ runs almost never arrive. Lemma 1 bounds the left side below by $\lambda_1t(1-\exp(-2^{18}))$, and the $10^{-3}$ in $\lambda_1$ has room to absorb the last factor.

We now integrate against $dt/t^2$ over $[t_0,t_1]$, which gives the cost per run the same weight in every doubling of $t$. The tags of $D_0$ get odds 1, and contribute at most $Q_0\ln2/t_0$. Taking $t_0=Q_0\ln2/\lambda_1$ leaves a sum over the ordinary tags outside $D_0$:

```math
A:=\lambda_1\left(\ln\frac{t_1\lambda_1}{Q_0\ln2}-1\right)\ \le\ \sum_\theta\mathbb E\int_0^\infty\mathrm{cost}_\theta(t)\,\frac{dt}{t^2}.\qquad(\ast)
```

So $A$ is the security needed at each scale, times the logarithmic range of scales that the cache does not cover. At level 126 for $2^{64}$ replies, with $n=128$ and $q=q_1=Q_0=2^{16}$, it is about $76\times37$, or 2,810.

## 3. The lower bounds

It remains to see how much one tag can contribute to $(\ast)$. Under (W5) this depends on $B=a/\eta$, the number of times that the device reads the tag for each time that it is touched. In our example $B$ was the tree's width, 16. High odds make an opened tag cheap and an unopened one dear. We choose them so that the opened tags can be charged to the device's queries, at a price $\nu$ per query, and charge the rest to the supplied wires.

A tag that is supplied in the very run that first reads it needs a function of its own. Let $H_b(p)$ be the binary entropy, in nats, at $\min(p,1/2)$, and put

```math
T(B)=\int_0^\infty\int_0^\infty\frac{e^{-x}\,H_b(1-e^{-y/B})}{(x+y)^2}\,dx\,dy.
```

This decreases in $B$, and we compute $T(1)\le1.546$ and $T(16)\le0.449$.

**Theorem 3 (supplied wires).** Let a scheme in $W(n)$ meet the hypotheses of Lemma 1, with $Q\ge2^{40}$. Let $s$ be the mean number of wires of $S$ whose producers are ordinary tags outside $D_0$. Then for every $\nu>0$,

```math
A\le\max(\mu(\nu),0)\,s+\nu q,
```

where

```math
\mu(\nu)=\sup_{B\ge1}\left[\ln B\,\ln(1+u_B)+T(B)-\nu B\right],\qquad u_B=\max\left(1,\frac1{e^{\nu B/\ln B}-1}\right).
```

*Proof.* A tag that is never touched costs nothing. So fix a world and a tag that is touched in it. Put $B=a/\eta$, and split $\eta=b+\pi$ into the rate $b$ at which the tag is evaluated and the rate $\pi$ at which it is supplied. The odds depend on what happens in the run that first reads the tag.

If that run evaluates the tag, it has no cost.

If that run leaves it untouched, give it odds $u_B$, which (W5) fixes in advance. This case arises, with the first touch at time $x$, with density $\eta(e^{-\eta x}-e^{-ax})$. A constant cost that starts at $x$ has weight $1/x$ in $(\ast)$, and $1/x$ integrates against this density to $\eta\ln B$. In a share $b/\eta$ of cases the first touch is an evaluation, and the cost from then on is $\ln(1+1/u_B)$. Otherwise the cost is at most $\ln(1+u_B)$ whatever happens later, since $u_B\ge1$.

If that run supplies the tag, at time $x$, give it the odds of the true probability $p$, given the history, that it is evaluated by time $t$. Since $p\le1-e^{-\eta(t-x)}$, the mean cost given the history is at most $H_b(1-e^{-\eta(t-x)})$. This step averages over worlds, but its result depends only on the tag, $x$ and $t$, so we may fix the world afterwards. There $x$ has density $\pi e^{-ax}$, and the case contributes at most $\pi T(B)$.

The choice of $u_B$ makes $`\ln B\,\ln(1+1/u_B)\le\nu B`$. So in all the tag contributes at most

```math
\nu Bb+\pi\left[\ln B\,\ln(1+u_B)+T(B)\right]\ \le\ \mu(\nu)\pi+\nu B(b+\pi)\ =\ \mu(\nu)\pi+\nu a.
```

Sum over the tags and average over the worlds. The rates $a$ add up to at most $q$, and the rates $\pi$ to at most $s$. ∎

For small $\nu$, $\mu(\nu)$ grows as $\frac14\ln^2(1/\nu)$. So as $q/s$ grows, the choice $\nu=s/q$ gives

```math
s\ln^2(q/s)\ge(4-o(1))A.
```

The device's work thus lowers the bound only through a squared logarithm, and through the $\ln q_1$ in $\lambda_1$. The same constant 4 appears in the number of verifier queries of the subset tree, in Section 8 of [the page on redraws](signature-redraw-floors.md).

Under (W5′) the odds can no longer depend on $B$. They can still depend on $at$, the number of times that we expect the tag to have been read. This gives a second bound, whose figures in Section 4 are less than half of the first's.

**Theorem 4 (fixed rates of reading).** Take the hypotheses of Theorem 3 with (W5′) in place of (W5), and let $s$ be the mean number of all supplied wires. Put $d(r)=(1-e^{-r})/r$. Then for any function $u(r)$ with values in $(0,1]$,

```math
A\ \le\ s\int_0^\infty(1-d(r))\ln\frac1{u(r)}\,\frac{dr}r+q\int_0^\infty d(r)\ln(1+u(r))\,\frac{dr}r.
```

*Proof.* It will be enough to guess the tags at which supplied wires enter $E$. Fix a total order of the tags that extends dependence, with the run tags last. Call a tag of $E$ an *entry* if it has a supplied input that no lower tag of $E$ uses. A run has at most $\vert S\vert$ such entries, and the world fixes the rate $r_0$ at which a given tag is one. Call the tags of $E\cap D_0$ entries too, since they already pay $\ln2$.

The forger first draws the sealed tags and old run tags, which fix $D$ by (W3). It now evaluates every ordinary tag of $D$ whose inputs it knows, within the same $T_0$ queries, and drops those tags from $\mathrm{Fr}$. If a new run's entries in $D$ are evaluated tags, then so is all of $E\cap D$, by induction along the order. Indeed, if a tag of $E\cap D$ outside $D_0$ uses a supplied wire, then the first user of that wire is an entry, and by (W5′) it is in $D$ too.

Repeat the proof of Lemma 2 with the entries in place of $E$, and odds $u(at)$. A tag must now be blue if it is an entry at a time when it has been read before and not yet evaluated. It must be red if it is read and never evaluated. So it must be blue with probability at most $r_0t(1-d(at))$, and its color is forced at all with probability at most $`1-e^{-at}=at\,d(at)`$. A forced color costs $\ln(1+u)$, and blue costs $\ln(1/u)$ more. Integrate against $dt/t^2$, substitute $r=at$, and sum over the tags. ∎

A bound on wires is not yet a bound on bits, because the host can search. If it has $z'$ queries to spend on $s_0$ wires, it might try $z'/s_0$ values for each, and so save the device about $\log_2(z'/s_0)$ bits per wire. No encoding does much better than that.

**Proposition 5 (from wires to bits).** Let $\ell$ be the largest number of bits that the device sends in a run, over all rounds, in a self-delimiting encoding. Except with probability $\delta$, let the host find $(S,\tau)$, evaluate $E$ and hit no non-run tag outside $E$. Let it make $z'\le2^{n-20}$ queries in all, counting search, grinding and $E$. Suppose that $\delta(1.5+q_1n)\le1/4$, and let $s_0\le\min(z',2^{18})$ be a positive lower bound on $s$ given by Theorem 3. Then

```math
\ell+2\ \ge\ s_0\left(n-\log_2\frac{ez'}{s_0}\right).
```

If the host queries only honest points, at run tags too, then $\ell+1\ge ns_0$. Both inequalities also hold for a bound $s_0$ given by Theorem 4, provided that no slice that the setup examines to choose $D_0$ and $c_0$ is later supplied. All of this also holds with the mean number of bits, $\bar\ell$, in place of $\ell$.

*Proof.* The proof of Theorem 3 counts producers, so its bound holds for a set $S_1$ that keeps one of the counted wires per producer, and $\vert S_1\vert\le q_1$. Except with probability $\delta$, the host hits every tag of $E$ and no producer of $S_1$. Then each wire of $S_1$ is an input of some hit and the output of none.

Fix $m$ and the host's randomness, and run the host on a fixed string in place of the device's messages. Call a wire of an ordinary tag outside $D_0$ *unknown* if no earlier hit had it as an input or output. A query whose tag's honest point holds $j\ge1$ unknown wires hits with probability at most $2^{-nj}(1+2^{-19})$. Put $k=s_0/z'$, and form the product of $2^{nj}k$ over these hits. Each query multiplies its mean by at most $1+k(1+2^{-19})$. Summed over all strings, the product therefore has mean at most $2^{\ell+1}\exp(kz'(1+2^{-19}))$.

When the host succeeds, the product for the device's real string is at least $(2^nk)^{\vert S_1\vert}$. Jensen's inequality, conditioned on success, now gives the first claim. The conditioning costs at most $\delta(1.5+q_1n)$ bits.

For a host that queries only honest points, take $k=1$, and stop at the first miss, setting the product to 0. Its mean is then at most 1 for each string. For Theorem 4, let the unknown wires range over all wires of non-run tags outside $c_0$ that the setup does not examine. These are uniform given $c_0$ and the examined slices. The proof of Theorem 4 counts the ordinary entries outside $D_0$, so let $S_1$ keep, for each of them, a supplied input that no lower tag of $E$ uses. An ordinary tag has no input from a run tag, so by the proviso these wires are among the unknown ones.

For the mean $\bar\ell$, run the host on a stream of fair bits, from which it reads what it needs. The stream starts with the device's real string $x$ with probability $2^{-\vert x\vert}$, so $2^{-\vert x\vert}$ times the product for $x$ has mean at most $\exp(kz'(1+2^{-19}))$, or 1 in the second claim. Apply Jensen's inequality as before, and multiply by the probability of success. The successful runs contribute at most $\bar\ell$ to the mean of $\vert x\vert$, so nothing more is lost. ∎

## 4. The figures

The table gives the lower bound on the mean number of supplied wires from Theorem 3, with that from Theorem 4 in parentheses. Since $A$ depends on $Q$ and $Q_0$ only through their ratio, a cache 16 times as large has the same effect as 16 times fewer replies. The table holds for $\lambda=126$, $n=128$, $2^{40}\le Q\le2^{64}$, $q_1=q$, $z\le2^{30}$ and $`v<2^{93}`$, on messages of at least $\lambda+13+\log_2Q$ bits. We compute both tables with [a short script](../../code/signing/hash-signer-reply-floor/bounds.py), which bounds each integral by a one-sided sum in floating point and rounds the result down.

| $Q/Q_0$ | $q=2^{13}$ | $2^{14}$ | $2^{15}$ | $2^{16}$ | $2^{17}$ | $2^{18}$ |
|-|-|-|-|-|-|-|
| $2^{48}$ | 940 (310) | 547 (201) | 360 (142) | 257 (106) | 195 (83) | 153 (67) |
| $2^{44}$ | 815 (272) | 481 (178) | 320 (127) | 231 (96) | 175 (75) | 138 (61) |
| $2^{40}$ | 699 (236) | 419 (157) | 282 (112) | 205 (85) | 156 (67) | 124 (54) |
| $2^{32}$ | 494 (172) | 307 (117) | 212 (86) | 156 (66) | 121 (52) | 96 (42) |
| $2^{24}$ | 326 (118) | 211 (82) | 149 (61) | 112 (47) | 88 (38) | 71 (31) |
| $2^{20}$ | 255 (94) | 169 (67) | 121 (50) | 92 (39) | 72 (31) | 59 (26) |
| $2^{16}$ | 193 (72) | 130 (52) | 95 (40) | 73 (31) | 58 (25) | 47 (21) |

**From wires to bytes.** The table of bytes has $Q=2^{64}$. Its left half applies $\bar\ell+1\ge ns_0$ to the first three rows above, so there $q=q_1$. This budget is a maximum over all runs, and counts the distinct unsealed tags outside $D_0$ of the device, the host and $E$ together, with run tags and the caps of counters included. The right half takes $q_1=q+2^{30}$ in Theorem 3, and $z'=2^{31}+q+Q_0$ in Proposition 5. At $q=2^{16}$ and $Q_0=2^{24}$, for example, grinding lowers the bound from 205 wires to 169, and searching lowers each wire from 128 bits to about 103. That leaves 2,174 bytes.

**A stronger host.** At $\lambda=126$ and $Q=2^{64}$ the hypothesis on $T_0$ needs $2q_1+z\le2^{32}$, so Lemma 1 as stated stops just above budgets of $2^{30}$. For $\lambda\le128$ it also holds with $T_0\le2^{\lambda-20}$, if $5\cdot10^{-3}$ replaces $10^{-3}$ in $\lambda_1$. Then $`\omega<2^{-8}(1+2^{-9})`$ and $y_0\le89$, so $\omega(1+y_0)\le1/2$ still holds, and $\ln(1+2^{-10})-\ln(1-\omega)$ is below $4.9\cdot10^{-3}$. For a host that spends $2^{40}$ queries each on grinding and searching, the script gives 1,058 to 2,851 bytes over the same budgets, and 1,668 in place of 2,174.

**A cache that grows.** Take a host that remembers its runs, and neither grinds nor searches. Fix the messages and the host's randomness of the first $g$ runs, and count those runs as setup. Run tags are now those of later messages, and a tag that holds one of the first $g$ messages is classed afresh, as sealed or ordinary. Suppose that the host reset to this snapshot gives a scheme in $W(n)$, and that $q$ is a maximum that counts run tags as well. A forger that acts as the host can reset it, so that scheme keeps the level for $Q-g$ replies, apart from the $gq$ queries that complete the first $g$ runs. Lemma 1 has room for these: the invented past needs the setup's queries once, and $T_0$ counts them twice. The bounds then apply to reply $g+1$, with $Q_0+gq$ in place of $Q_0$ and $Q-g$ in place of $Q$. The figures 2,495 and 1,791 given earlier are for $Q_0+gq=2^{32}$ and $2^{40}$.

**Where the slack is.** The argument charges the forger a full $q_1$ queries for every try. And nothing in it forces a scheme to pay for authentication paths, for its top layer or for the few-time keys at the bottom, all of which take space in a real signature.
