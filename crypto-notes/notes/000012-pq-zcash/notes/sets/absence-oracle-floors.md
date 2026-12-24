# Random-oracle lower bounds for openings and for absence over many epochs

In [Tachyon](../../01-tachyon.md), a note (a coin) has a different *nullifier*, the value that marks it as spent, in each *epoch*, a fixed run of blocks. Validators forget old epochs, so a spender must prove that the note's nullifiers are absent from them ([Chapter 5](../../05-sets.md)). The obvious way to do this with hashes is to sort each epoch's values into a Merkle tree and to open every tree. For a note held for ten years, with epochs of 3.6 days, that is about a thousand lookups. Could a cleverer use of the hash avoid them?

It could not, if the hash is a random oracle, whoever indexes an epoch knows only a short summary of the past, and the check of absence knows the history only through those summaries. We call that check the *verifier*. In a shielded ledger it is the relation that the spender proves, so its queries are hash calls in a circuit.

With $k$ epochs of $n$ values and a summary of $S$ bits, we show that the verifier asymptotically needs $\Omega(k\log_2(n/S))$ queries, when the hash's input length is a fixed multiple of the security parameter. No witness, however long, can replace them.

The same method bounds the length of the witness. It also applies to the simpler task of opening one bit of an honestly committed string. There a Merkle tree of any fixed arity makes the fewest queries possible for its hash's input length, and has the shortest witness possible for that many queries. Both claims are asymptotic, leading constant included, and are for deterministic verifiers. At 128-bit security, a 7-ary tree over $0.92\cdot 10^8$ bits makes 6.74 queries per opening. Our bound for the same input length is 4.8, or 5.1 for schemes that take as few queries to build as that tree. Our bounds on length are several times below the trees.

All algorithms here are classical. Attackers are limited in their queries and have unlimited computation.

## 1. The idea and the results

Take a binary Merkle tree with $\lambda$-bit labels over $n$ random bits, and a spectator who knows only the root. The spectator knows almost nothing about the data, but does know one fact about the oracle: the answer to the last query made by the tree's *builder*. Now uncover that query's input. It consists of two labels, so the spectator knows the answers to two queries that it has not seen. Uncover those, and it knows four. Each step exposes one query on every Merkle path and doubles what the spectator knows. The data come into view only when that knowledge has grown from $\lambda$ bits to about $n$, which takes $\log_2(n/\lambda)$ steps.

Every scheme can be peeled in this way. We measure the spectator's knowledge by a *potential* $\Phi$, which counts the bits that it knows about the data and about the answers to the builder's unseen queries. At the start it has seen only the summary, so $\Phi\le S$.

While $\Phi$ is well below $n$, most of the data are still uncertain, and an attacker can try to forge. It samples a second run of the builder that fits everything the spectator has seen, and offers that run's witness for a claim that is false in the real run. The second run's oracle answers are invented. But an answer of which the spectator's view fixes only $\iota$ bits can be made to agree with the true oracle with probability $2^{-\iota}$. So a scheme has $\lambda$-bit security only if the view fixes about $\lambda$ bits in all on the unseen queries that the verifier checks.

Those fixed bits tell us which layer to peel next. Uncover each unseen query with probability about $\iota/\lambda$. On average this catches one of the verifier's queries. It uncovers about $\Phi/\lambda$ queries altogether, and if each has an $l$-bit input, the potential grows by a factor of at most about $1+l/\lambda$. We can repeat this until $\Phi$ nears $n$, catching a new query every time. The argument applies to each epoch separately, because later epochs reveal only $S$ bits about it, and so the counts add.

To bound the witness, we peel in order of *popularity*, the share of all openings that make a query. In the tree, the root's query has popularity 1 and its children's have 1/2. Once everything more popular than $\tau$ is uncovered, an average opening meets at most a share $\tau$ of the fixed bits. It must meet $\lambda$ of them, so $\Phi$ is at least about $\lambda/\tau$. Each bit of potential uncovered at popularity $\tau$ is in turn paid for by a share $\tau$ of the witnesses. Adding up as $\tau$ runs from $\lambda/n$ to $\lambda/S$, the witness has about $`\int\Phi\,d\tau\ge\lambda\ln(n/S)`$ bits, less a small loss for each query.

Here are the results in asymptotic form. Suppose that $T$ queries forge with probability at most $T/2^{\lambda}$, that all sizes and honest query counts are $2^{o(\lambda)}$, and that honest proofs are rejected with probability $o(1)$.

- **Queries (Theorem 1).** The verifier makes on average at least $(1-o(1))\log_A(n/S)-O(1)$ queries per epoch, where $A=1+l/\lambda$ and $l=\Omega(\lambda)$. If it is deterministic and $l/\lambda\ge 1+\Omega(1)$, we can take $A=l/\lambda$, the arity of a tree. Even a long summary, with $`n<S\le kn`$, leaves $\Omega(kn/S)$ queries in all, if only the last summary is public.
- **Length (Theorems 2 and 3).** If $S=o(n)$, the witness and the public digest of the history together have at least $(1-o(1))k\lambda$ bits. For a verifier that makes few queries, in a sense given in Section 5, this rises to $(1-o(1))k\lambda\ln(n/S)$.
- **Length against queries (Theorem 4).** Let $n/S\to\infty$. If a deterministic verifier checks one opening, or absence from one epoch, with at most $t\le\log_2(n/S)$ queries, the witness has at least $`(1-o(1))\lambda t\,((n/S)^{(1-o(1))/t}-1)`$ bits. An opening of an $a$-ary tree of depth $t$, for which $a=(n/S)^{1/t}$, has about $\lambda t(a-1)$.

## 2. Model

The oracle $H$ is a uniformly random function from a finite set of *points* to $`\{0,1\}^{\sigma}`$, and $u=2^{-\sigma}$. We write $E$ for expectation, $\mathrm{Ent}$ for entropy, $h$ and $d(\cdot\Vert\cdot)$ for binary entropy and divergence, and $x^{+}$ for $\max(x,0)$.

**Game EX (absence).** Each epoch $e\le k$ publishes a list of $n$ *tags*, which stand for nullifiers. They are $`\mathsf{Tag}^H(s_{e,i},e,st_{e-1})`$ for $i\le n$, with seeds $`s_{e,i}`$ drawn independently from any distribution $\nu$. An honest *builder* then maps the state $`st_{e-1}`$, the list and its own randomness to a new state $`st_e\in\{0,1\}^S`$. This state is the summary: it is all that later builders learn of the epochs up to $e$. The public digest $\mathsf{d}$ is a function of $st_k$.

To show that a seed $s$ was never used, a prover talks to a verifier $V^H(\mathsf{d},s)$ and sends a witness $\pi$ of $b$ bits. The prover holds $s$ and the whole history: all the used seeds, and everything that the tag computations and the builders saw. A fresh $s\sim\nu$ is rejected with probability $\varepsilon$. An attacker sees the same history, names a seed that was used, and wins if $V$ accepts. Its best probability of winning with $T$ queries is $\mathrm{adv}(T)$. The game asks for no privacy.

We group the epochs into $K=\lfloor k/w\rfloor$ *parts* of $w$ consecutive epochs; $w=1$ will do unless the state is long. The tags and builders of a part ask at most $N$ points. Prover and verifier ask at most $z$ points between them, and $V$ asks a set $C$ of at most $t_V$. The points of $C$ that a part also asks lie in a fixed set of size $2^l$, so each has an $l$-bit *name*. When $w=1$ all the states may be public, and then $|\mathsf{d}|=kS$.

**Game VC (one opening).** A single builder commits to a uniform $`m\in\{0,1\}^n`$ with a digest $\mathsf{d}$ of $S$ bits. The verifier is $V^H(\mathsf{d},x)$ for a uniform position $x$, and the honest $\pi$ starts with $m_x$. The attacker sees all that the builder saw, names a position $x$ of its choice, and wins if $V$ accepts $1-m_x$ there. Theorems 1 and 3 hold in this game with $K=1$.

**Views.** The spectator is formalized as follows. We condition throughout on a *base* $B$, which consists of public randomness and of points with their answers. A hidden input $X$ has prior $\mathrm{pr}$ and is independent of $H$. A run on $X$ asks a set $Q$ of at most $N$ points, and $W$ is $X$ together with the run's transcript. A *view* $c$ starts as $B$ and grows by three moves:

- adding fresh randomness;
- an *ask*, which adds $H(v)$ for a point $v$ determined by $c$;
- an *output*, which adds a symbol drawn from a distribution $\kappa(\cdot\mid W,c)$, and so leaks something about the run.

Let $L$ be the set of points asked so far, and let $P$ denote probability in this process. If the asks were all that the view knew, a run that agrees with it on $L$ would have probability $`\mathrm{Ref}_c(W)=\mathrm{pr}(X)u^{|Q\setminus L|}`$. The potential measures how much more it knows:

```math
\varphi=\log_2\frac{P(W\mid c)}{\mathrm{Ref}_c(W)},\qquad \Phi=E\varphi\ge 0.
```

For an unseen point $v\in Q\setminus L$, let $P_v$ be the distribution of its answer $y$ given $c$, $X$ and the earlier answers. The view *fixes* $\iota_v=\log_2(P_v(y)/u)$ bits of this answer, and the fixed bits that the verifier meets number $`\Sigma(c)=\sum_{v\in(C\cap Q)\setminus L}\iota_v^{+}`$. Since $\iota_v$ can be negative, a sum of $\iota_v^{+}$ can exceed the potential. So we also use a slightly smaller weight, $\omega(\iota)=\iota-(1-2^{-\iota})\log_2 e$ for $\iota>0$ and $0$ otherwise. From $-\ln(1-a)-a\ge a^2/2$ we get

```math
\iota^{+}-\omega\le\min\big(\log_2 e,\ \sqrt{2.89\,\omega}\big).
```

Last, a view is *$`\theta`$-closed* if $P(v\in Q\mid c)\le\theta$ for every $v\notin L$. We *close* a view by asking any likelier point until none is left, as the attackers of Barak and Mahmoody do for [key agreement](https://eprint.iacr.org/2008/032) and [signatures](https://eprint.iacr.org/2008/033).

## 3. Forging by resampling

**Lemma 1 (views).**

(a) Given $(c,W)$, the oracle is uniform outside $Q\cup L$.

(b) With probability at most $e^{-\upsilon}$, all $\theta$-closures together ask more than $(\upsilon+1)N/\theta+2$ points. We call this an *overrun*.

(c) Fresh randomness leaves $\Phi$ unchanged, an ask does not raise it, and an output $o$ adds at most $\mathrm{Ent}(o\mid c)$.

(d) With sums over $Q\setminus L$, we have $I(X;c)+E\sum\omega(\iota_v)\le I(X;c)+E\sum\iota_v=\Phi$.

*Proof.* (a) $P(W,c,H)$ is $\mathrm{pr}(X)\Pr[H]$ times the probabilities of the moves, which read $H$ only on $Q\cup L$.

(b) Let $`\mathcal{E}_i`$ be the event that closures make an $(i+1)$-th ask, and just before it let $`\mu_i=E[\,|Q\setminus L|;\mathcal{E}_i]\le NP(\mathcal{E}_i)`$. That ask hits $Q$ with probability above $\theta$, so $`\mu_{i+1}\le\mu_i-\theta P(\mathcal{E}_i)\le(1-\theta/N)\mu_i`$. Summing the first inequality over $\lceil N/\theta\rceil$ steps gives $`P(\mathcal{E}_{i+\lceil N/\theta\rceil})\le e^{-i\theta/N}`$.

(c) An ask with answer $y$ adds $\log_2(u/P(y\mid c))$ to $\varphi$, whether or not its point is in $Q$, and this has mean at most 0. An output adds $\log_2(\kappa(o\mid W,c)/P(o\mid c))$.

(d) By the chain rule, $\varphi=\log_2(P(X\mid c)/\mathrm{pr}(X))+\sum\iota_v$. Given the past, $E2^{-\iota}\le 1$, so subtracting $(1-2^{-\iota})\log_2 e$ from each term does not raise the mean. What remains is nonnegative for every real $\iota$, and equals $\omega$ for $\iota>0$. ∎

The next lemma samples a second run that fits the view, while disturbing the oracle as little as possible.

**Lemma 2 (soft planting).** Let $H_0$ be $H$ with fresh answers on $Q\setminus L$. Draw $X'\sim P(\cdot\mid c)$ and run on it. At each new point $v\notin L$, read $y=H_0(v)$ and keep it with probability $\min(1,P_v(y)/u)$. Otherwise draw an answer in proportion to $(P_v-u)^{+}$, and *mark* $v$. Let $H'$ be $H_0$ overwritten with this run $W'$.

Then $(W',H',c)$ is distributed as $(W,H,c)$, and is independent of $W$ given $c$. Given $(W',H',c)$, the new points of $W'$ outside $L$ are unmarked independently, each with probability $2^{-\iota_v^{+}}$.

*Proof.* By Lemma 1(a), $H_0$ is uniform outside $L$ given $(c,W)$. An answer $y'$ is read and kept with probability $\min(u,P_v(y'))$, and planted with probability $(P_v(y')-u)^{+}$. The sum is $P_v(y')$, and the kept share of it is $2^{-\iota_v^{+}}$. The run reads $H_0$ only at its own points, so $H'$ is uniform outside them and $L$. None of these distributions depends on $W$. ∎

For the second run to yield a forgery, a seed that is absent from it must have a fair probability of being present in the real run. So we turn the data of a part into a multiple-choice question.

**Setting $j$.** Publish $\varkappa\ge 2$ independent candidate seeds for each of the $wn$ slots of part $j$. The run is that of part $j$, and its input $X$ consists of a uniform pick in each slot and the builders' randomness. The seed $s$ to be proved absent is uniform among the $n_0=(\varkappa-1)wn$ candidates that were not picked. All the seeds in play are then distributed as in the honest game. An attacker can realize the setting itself, by placing each used seed at random among $\varkappa-1$ fresh ones.

Let $\beta$ be the probability that the view assigns to the candidate $s$ having been picked. It starts at $1/\varkappa$, and we need it to stay above a fraction $`0<\vartheta<1`$ of that. Put

```math
2\gamma=\vartheta/\varkappa,\qquad n'=wn\,(1-1/\varkappa)\,(1-\vartheta\ln(e/\vartheta))\log_2 e.
```

In game VC, $\beta$ is the probability that the view assigns to the bit which the run does not have at $x$, $n'=n(1-h(2\gamma))$ and $n_0=n$. In either game, $n'$ is the effective size of the data.

**Lemma 3 (the forgery).**

(a) $`\Pr[\beta<2\gamma]\le I(X;c)/n'`$.

(b) Suppose that $c$ holds the state after part $j$ and all the other epochs, is $\gamma/t_V$-closed, and takes $T_c$ asks unless there is an overrun. Then an honest proof satisfies

```math
\Pr[V\text{ accepts and }\Sigma(c)\le\Lambda]\le 2^{\Lambda}\mathrm{adv}(T_c+2N+z)/\gamma+I(X;c)/n'+e^{-\upsilon}.
```

(c) If $V$ is deterministic, the attacker can test a forgery and try again. Close at $\gamma/(N+z)$. A *retry* plants a run on $H$ itself, draws $s'$ for that run, runs prover and verifier on $H'$, and adds all this to $c$. It then outputs a flag, which is raised if $s'$ is picked in $W$ and $V$ accepted without asking a marked point. Finally it closes the view. No retry follows a raised flag or an overrun. A *phase* is a number of retries that is uniform in $[0,\rho)$.

After a phase, (b) holds with $`(1+2^{\Lambda}/(\gamma\rho))\,\mathrm{adv}(T)`$ as its first term, where $T$ is the whole query budget. The flags of $J+1$ phases add at most $\phi=1+\mathrm{adv}(T)\log_2((J+1)\rho)$ to $\Phi$.

*Proof.* (a) The picks are independent, so the information that $c$ holds about each sums to at most $I(X;c)$. A slot in which a share $\varsigma$ of the candidates lies below $2\gamma$ has divergence at least $d(\vartheta\varsigma\Vert\varsigma)\ge\varsigma(1-\vartheta\ln(e/\vartheta))\log_2 e$ from uniform. Drawing $s$ among the unpicked candidates, rather than among all, raises a probability by a factor of at most $\varkappa/(\varkappa-1)$. In VC, a bit with $`\beta<2\gamma`$ has divergence at least $1-h(2\gamma)$.

(b) The attacker holds $W$, so it can simulate $H_0$. It plants $W'$, draws $s'$, and plays the honest prover with oracle $H'$ against $V^H$. The run of $V^{H'}$, with queries $C'$, is an honest one and is independent of $W$ given $c$. It meets no mark with probability $2^{-\Sigma}$. Since $c$ is closed, $W$ picked $s'$ and misses $C'\setminus L$ with probability at least $\beta-\gamma$. When all this happens, $V^H$ runs exactly as $V^{H'}$ does. So, overruns aside, $`\mathrm{adv}\ge E[1_{\mathrm{accept}}2^{-\Sigma}(\beta-\gamma)^{+}]`$, and (a) finishes the proof.

(c) A retry changes $H$ only at marked points, so a raised flag is a win. It agrees with its copy on $H_0$ unless it reads a point of $Q\setminus L$. The copy is independent of $W$ given $c$ and reads at most $N+z$ points, so $`P(\text{flag}\mid c)\ge E[1_{\mathrm{accept}}2^{-\Sigma}(\beta-\gamma)^{+}\mid c]`$. First flags at different times are disjoint wins. Sum over the $\rho$ times for the views with no earlier flag, and charge the other views to $P(\text{some flag})\le\mathrm{adv}(T)$. The time of the first flag determines all the flags, so their entropy is at most $1+\mathrm{adv}(T)\log_2((J+1)\rho)$. ∎

## 4. Queries

In the theorem, $\Lambda$ plays the part of $\lambda$, $\xi$ collects the small errors, and we peel $J+1$ layers. The attacker saves potential by searching for the last $r$ bits of each name instead of revealing them.

**Theorem 1 (queries).** Let $\Lambda'=\Lambda-(J+1)\log_2 e>0$ and $`0\le r<l`$. Put $A=1+(l-r)/\Lambda'$ and $S'=S+\phi+(\log_2 e)/(A-1)$. Then for every $J'\le J$,

```math
E|C|\ge K\sum_{i=0}^{J'}\Big(1-\xi-\frac{S'A^i}{n'}\Big).
```

If $\Delta=\log_A((1-\xi)n'/S')$ has $0\le\lfloor\Delta\rfloor\le J$, this gives $E|C|\ge K(1-\xi)\big(\Delta-\frac{1}{A-1}\big)$. The errors are as follows.

(a) For any $V$, take $\phi=0$ and $\xi=\varepsilon+e^{-\upsilon}+2^{\Lambda}\mathrm{adv}(T)/\gamma$, with $T=(K+3+2^r)N+(\upsilon+1)Nt_V/\gamma+z+2$.

(b) For deterministic $V$, take $\phi$ from Lemma 3(c) and $`\xi=\varepsilon+e^{-\upsilon}+(1+2^{\Lambda}/(\gamma\rho))\,\mathrm{adv}(T)`$, with $T=(K+1+2^r)N+((\upsilon+1)N/\gamma+(J+1)\rho)(N+z)+2$.

*Proof.* In setting $j$, let the base hold the earlier parts. Output the state after part $j$, and run the later epochs by asks. Now $\Phi\le S$. The set $O_j=Q\setminus L$ holds the points that part $j$ alone asks, so these sets are disjoint, and it is enough to bound $E|C\cap O_j|$.

Stage $i$ first closes the view, at $\gamma/t_V$ in case (a) and at $\gamma/(N+z)\le\gamma/t_V$ in case (b). In case (b) it then runs a phase, reaching a view $c_i$ of potential $\Phi_i$. It puts each $v\in Q\setminus L$ that has a name into a set $U_i$, independently with probability $\min(1,\omega(\iota_v)/\Lambda')$. It then outputs the $(l-r)$-bit prefixes of $U_i$, and asks every name with one of these prefixes.

By Lemma 1(d), $E|U_i|\le\Phi_i/\Lambda'$. A random set of mean size $\mu$ among $2^{l-r}$ prefixes has entropy at most $\mu\log_2(e2^{l-r}/\mu)\le(l-r)\mu+\log_2 e$. So, flags aside, $`\Phi_{i+1}\le A\Phi_i+\log_2 e`$, and in all $\Phi_i\le S'A^i$.

The $U_i$ are disjoint subsets of $O_j$, drawn with randomness independent of the honest proof. Suppose that $|C\cap O_j|\le J+1$, since otherwise it already exceeds the number of stages. If $\Sigma(c_i)>\Lambda$, the weights $\omega$ on $C$ then sum to at least $\Lambda'$, and $U_i$ meets $C$ at least once on average. Hence $E|C\cap O_j|\ge\sum_i\Pr[\Sigma(c_i)>\Lambda]$, and by Lemma 3 each term is at least $1-\xi-\Phi_i/n'$.

For the closed form take $J'=\lfloor\Delta\rfloor$ and $x=\Delta-J'$. The sum is at least $(1-\xi)\big(\Delta+1-x-\frac{A^{1-x}}{A-1}\big)$, and the terms after $\Delta$ are concave in $x$ and equal $-\frac{1}{A-1}$ at both $x=0$ and $x=1$. ∎

The asymptotic forms take $\Lambda=(1-o(1))\lambda$, $J=\lfloor\Delta\rfloor$, and $w=\lceil S/n\rceil$ if $S>n$. In (a) the attacker has a single attempt, so $2^{\Lambda}T$ must stay below $2^{\lambda}$, and we take $r=0$. In (b) it can spend nearly $2^{\lambda}$ queries on retries and as many on searching, so we take $r=\Lambda$. That is why the base falls from $1+l/\lambda$ to $l/\lambda$. Both forms need $l-r=\Omega(\lambda)$, which gives $J=o(\lambda)$ and $1/(A-1)=O(1)$. This asks for $l=\Omega(\lambda)$ in (a), and for $l/\lambda\ge 1+\Omega(1)$ in (b).

## 5. Witness length

We measure the witness by the entropy of the verifier's transcript, less the part that fresh oracle answers explain. Let $\zeta$ be $s$ with the verifier's randomness, let $\psi$ be the answers to $C$, and put $\mathsf{v}=(\mathsf{d},\pi,\psi)$. Define

```math
f(c)=\mathrm{Ent}(\mathsf{v}\mid c,\zeta)-\sigma E|C\setminus L|.
```

Then $f\le b+|\mathsf{d}|$, and $f\le b$ if $c$ holds $\mathsf{d}$. For a base, $f\ge 0$, because any fixed transcript has probability at most $u^{|C\setminus L|}$. So if peeling makes $f$ fall a long way, the witness must be long.

Suppose that $\zeta$ is independent of $(W,H)$. The popularity of a point is $p_v=\Pr[v\in C\mid W]$. Fix $q$, put $\delta=1/\sigma$ and $\tau_i=(1+\delta)^{-i}$, except that $`\tau_{q+2}=0`$, and let $`\varpi_i=\tau_i-\tau_{i+1}`$. For $0\le i\le q$, *class* $i$ holds the points of $Q$, outside the base's points $L_B$, with $`\tau_{i+1}<p_v\le\tau_i`$. The view $c_0$ is $B$ with the state, and $`c_{i+1}`$ names and asks class $i$. Write $\Phi_i$ for the potential of $c_i$. In the next lemma, part (a) is the integral $`\int\Phi\,d\tau`$ of Section 1, and part (c) evaluates it.

**Lemma 4 (peeling by popularity).**

(a) Let $`t_{-}`$ be the mean number of verifier queries in classes $i_0$ and above. Let $\chi$ be the mean length of a code for their class labels, given $\mathsf{v}$ and $`c_{i_0}`$. Then

```math
f(c_{i_0})-f(c_{q+1})\ge\sum_{i>i_0}\varpi_i(\Phi_i-\Phi_{i_0})-2.45t_{-}-\chi.
```

(b) If $`t_{+}`$ is the mean number of verifier queries in classes below $i$, then $`f(B)-f(c_i)\ge-2-t_{+}\log_2(4t_VN)`$.

(c) Suppose that $\Phi_0\le S$, that $`\tau_{q+1}\le a\le\Gamma/S\le 1`$, and that $\Phi_i\ge(\Gamma-g_i)/\max(\tau_i,a)$ for all $i$, with $g_i\ge 0$. Then for some $i_0$ the sum in (a) is at least

```math
\frac{\Gamma}{1+\delta}\Big(\ln\frac{\Gamma}{Sa}-2\delta\Big)-\sum_{\tau_i\le\Gamma/S}\frac{g_i\varpi_i}{\max(\tau_i,a)}.
```

*Proof.* (a) The outputs are functions of $W$, so $\varphi=\log_2(u^{|L\setminus L_B|}/P(c))$. Reveal a class by scanning all names in a fixed order, outputting a membership bit for each and asking the point on a 1. A 1 with answer $y$ adds $e_v=\log_2(u/P(1,y\mid\text{past}))\ge-\sigma$ to $\varphi$, and a 0 adds on average at most $P(1\mid\text{past})\log_2 e$. So if class $i$ has mean size $M_i$, its $e_v$ sum on average to at least $`\Phi_{i+1}-\Phi_i-M_i\log_2 e`$.

Knowing $\mathsf{v}$ helps to predict this scan. Guess the class labels of the verifier's queries, predict $(1,\psi(v))$ at each query labeled with the class being scanned, and otherwise follow $P$. Since divergence is nonnegative, $`I(\mathsf{v};c_{q+1}\mid c_{i_0},\zeta)\ge E\sum p_v(e_v+\sigma)-\chi`$. The fall in $f$ is this information less $`\sigma t_{-}`$. In class $i$ we have $`p_v\ge\tau_{i+1}`$, and the mean number of verifier queries lies between $`\tau_{i+1}M_i`$ and $\tau_iM_i$. That leaves $`\sum_{i\ge i_0}\tau_{i+1}(\Phi_{i+1}-\Phi_i)-(1+\log_2 e)t_{-}-\chi`$, which we sum by parts.

(b) Let $\mathsf{a}$ be these queries with their answers. Given $\zeta$, we have $I(\mathsf{v};c_i)\ge\mathrm{Ent}(\mathsf{a})-\mathrm{Ent}(\mathsf{a}\mid\mathsf{v})-\mathrm{Ent}(\mathsf{a}\mid c_i)$. The points of $\mathsf{a}$ lie outside $L_B$, so any fixed value has probability at most $u^{|\mathsf{a}|}$, and $`\mathrm{Ent}(\mathsf{a})\ge\sigma t_{+}`$. For the other two terms, encode $\mathsf{a}$ by its size and its indices. An integer of mean $\mu$ has entropy at most $\mu+1$, so the two sizes cost $`2+2t_{+}`$ bits and the indices $`t_{+}\log_2(t_VN)`$.

(c) Let $i_1\ge 1$ be least with $`\tau_{i_1}\le\Gamma/S`$, and let $i_0$ minimize $\Phi_i$ below $i_1$. The terms below $i_1$ are nonnegative. On $`(\tau_{i+1},\tau_i]`$ we have $\max(\tau_i,a)\le(1+\delta)\max(\tau,a)$. So, apart from the $g_i$, the terms from $i_1$ on are at least $`\frac{\Gamma}{1+\delta}\int_0^{\tau_{i_1}}d\tau/\max(\tau,a)-\tau_{i_1}\Phi_{i_0}`$, where $`\tau_{i_1}\Phi_{i_0}\le\tau_{i_1}S\le\Gamma`$. If $`\tau_{i_1}\ge a`$, the integral is $`1+\ln(\tau_{i_1}/a)\ge 1+\ln\frac{\Gamma}{Sa}-\delta`$, which gives the claim. Otherwise $`\ln\frac{\Gamma}{Sa}<\delta`$, while these terms are at least $`\tau_{i_1}(\Gamma/a-S)\ge 0`$. ∎

**Theorem 2 (length).** With $T$ as given in each case, let $`\xi=\varepsilon+e^{-\upsilon}+2^{\Lambda}\mathrm{adv}(T)/\gamma<1`$ and $\Gamma=\Lambda(1-\xi)$. Let $\Lambda\ge 1$, pad the state so that $S\ge\Lambda$, and suppose that $\ell=\ell(\Gamma)=\ln(n'\Gamma/(S\Lambda))\ge 0$.

(a) *One epoch or one opening.* Take EX with $k=1$, or VC, with deterministic $V$ and $t=E|C|$. Let $N^{+}$ bound the points asked by the part and by one run of prover and verifier on each of the $n_0$ inputs. Put $T=((\upsilon+1)t_V/\gamma+3)N^{+}+2$ and $\chi_0=t\log_2(5.5(\sigma+1)\ln(en_0))+1$. Then

```math
b\ge\Gamma\,\frac{\ell-2\delta}{1+\delta}-\sqrt{2.89\,\Gamma t(\ell+1)}-\chi_0.
```

(b) *Many epochs.* Take any $k=Kw$ and any $V$, with $\bar{t}=E|C|/K$. For $`0<\eta<1`$ put $D=\big(\frac{1+\eta}{1-\eta}\big)^2$ and $a=\Lambda/(Dn')$. Choose $R$ so that $N^{+}=N+R(KN+z)\ge\sigma^2+64$, and put $T=(K+3+(\upsilon+1)(KN+t_V)/\gamma)N^{+}+2$. Raise $\xi$ by $\gamma+(2+\frac{1}{\eta})(\frac{2t_V}{a}+1)e^{-\eta^2a\min(R,n_0)/3}$, and suppose that it is still below 1. Then, with $G(\Gamma)=\Gamma^{+}(\ell(\Gamma)-2\delta)^{+}/(D(1+\delta))$,

```math
b+|\mathsf{d}|\ge K\big[G(\Gamma-\bar{t}\log_2 e)-\bar{t}\log_2(12t_VN^{+})-4\big].
```

(c) *Fixed addresses.* Take VC, with any $V$ and any number of queries. Suppose that points carry public addresses, as the nodes of a tree do. The builder asks one point at each address, $V$ asks at most one, and $x$ fixes the set of addresses of $C\cap Q$. Then $b\ge\Gamma'\ell(\Gamma')$, where $\Gamma'=\Gamma-0.54>0$ and $T$ is as in Theorem 1(a) with $r=0$.

Each bound has the main term $\lambda\ln(n/S)$ for one epoch or opening. In (b), the losses are of lower order if the number of queries per epoch, times $\log_2(nkNz\sigma)$, is $o(\lambda\ln(n/S))$.

*Proof of (a).* Let $W$ include all $n_0$ runs of prover and verifier, so that the real run is a uniform one among them. Every query then has popularity at least $1/n_0$. Take $q$ least with $`\tau_{q+1}<1/n_0`$, so that every query has one of $q+1\le(\sigma+1)\ln(en_0)$ classes. The seed $s$ is not quite independent of $W$, which costs $I(s;W)\le 1$.

Close $c_i$ to a view $c$, and put $\Phi'=E\sum\iota_v$ there. By Lemma 1, $\Phi_i\ge\Phi'+I(X;c)$. With $`m_i=E\sum_{p_v\le\tau_i}p_v^2`$, Lemma 3(b) and the Cauchy–Schwarz inequality give

```math
\Gamma-\Lambda I(X;c)/n'\le E\Sigma(c)\le\tau_i\Phi'+\sqrt{2.89\,m_i\Phi'}.
```

Put $a=\Lambda/n'\ge 1/n_0$ and $`g_i^2=2.89\,\Gamma m_i/\max(\tau_i,a)`$. Either $\Phi'\ge\Gamma/\max(\tau_i,a)$, or the square root is at most $g_i$. In both cases $\Phi_i\ge(\Gamma-g_i)/\max(\tau_i,a)$, so Lemma 4(c) applies. Since $\sum_i\varpi_im_i/\tau_i^2\le t$, Cauchy–Schwarz bounds its last sum by $`\sqrt{2.89\,\Gamma t(\ell+1)}`$. Finally, $`f(c_{i_0})\le b`$ because $`c_{i_0}`$ holds $\mathsf{d}$, and $`f(c_{q+1})\ge 0`$ because every query has a class, so that $C\subseteq L$ at $`c_{q+1}`$. Lemma 4(a) therefore bounds $b$. Each label costs $\log_2(q+1)$ bits, and $`2.45<\log_25.5`$, so its losses and the bit for $s$ make up $\chi_0$. ∎

*Proof of (b).* Now we sample runs instead of listing them. A *decoy* runs the later parts on $H$ with fresh seeds and randomness, draws a fresh seed, and runs prover and verifier. Let $W_j^{+}$ be part $j$ with $R$ decoys, and $Q^{+}$ its at most $N^{+}$ points. Then $`B_{j+1}=B_j+W_j^{+}`$ is a base. The real run is distributed as one more decoy, and $\zeta$ is independent of $(W_j^{+},H)$. The sum $`\sum_j(f(B_j)-f(B_{j+1}))`$ telescopes to at most $b+|\mathsf{d}|$. Let $t_j$ be the mean number of verifier queries in $Q^{+}$ and outside the points of $B_j$. These sets of points are disjoint, so $\sum_jt_j\le K\bar{t}$. We bound each term by Lemma 4, with $W_j^{+}$ as the run.

*Losses.* Take $q$ least with $`\tau_{q+1}\le 1/(\sigma N^{+})`$. Then $q+1\le(\sigma+1)\ln(\sigma N^{+})+1\le N^{+}$. Also $`\tau_{q+1}\le 1/R<a`$, because $`\xi<1`$ forces $aR>1$. The verifier makes at most $1/\sigma$ queries without a class on average, so going from $`c_{q+1}`$ to $`B_{j+1}`$ raises $f$ by at most one bit. In Lemma 4(a), write the number of labels in unary, and give each its position among $t_V$ queries and its class. Then $`2.45t_{-}+\chi\le 1+t_{-}\log_2(12t_VN^{+})`$. With Lemma 4(b), part $j$ loses at most $t_j\log_2(12t_VN^{+})+4$ bits.

*Forging.* We bound $\Phi_i$ from below in setting $j$, with the decoys' seeds and randomness added to $X$. This is enough, because $\Phi_i=\mathrm{Ent}(c_i\mid B_j)-\sigma E|L\setminus L_B|$, and publishing the candidates lowers the entropy. Close $c_i$ at $\theta=\gamma/(KN+t_V)$ to a view $c$, which holds the state after part $j$ but not the later parts. Repeat the proof of Lemma 3(b), with an attacker that reruns the later parts under $H'$, with their real seeds and randomness, and plays the prover on that history.

Call an honest game *clear* if the later parts miss $Q^{+}\setminus L$. It is clear except with probability $KN\theta\le\gamma$, because on $H_0$ the later parts are independent of $W_j^{+}$ given $c$. We count only planted games that are clear, in which the rerun meets none of the planted run's points outside $L$. The rerun and $C'$ are independent of $W_j^{+}$ given $c$, so they meet $Q^{+}\setminus L$ with conditional probability at most $(KN+t_V)\theta=\gamma$, as in $\beta-\gamma$. Otherwise the rerun is the real run of the later parts, and gives the real digest. Besides the closure, the attacker asks at most $(K+3)N^{+}$ points. So $`\mathrm{adv}(T)\ge E[1_{\mathrm{accept},\,\mathrm{clear}}2^{-\Sigma}(\beta-\gamma)^{+}]`$, overruns aside. The planted game is distributed as an honest one, so the bound of Lemma 3(b) holds with this $T$ and a further $\gamma$ for the games that are not clear.

*Popularity.* Given part $j$ and $H$, let $p_v^H$ be the probability that a decoy's verifier asks $v$, so that $\sum_vp_v^H\le t_V$ and $p_v=E[p_v^H\mid W_j^{+}]$. Pack the points with $`p_v^H<a`$ greedily into bins of total at most $a$. Two consecutive bins hold more than $a$, so the bins and the other points make at most $2t_V/a+1$ *objects*. An object is reached if one of its points is asked, which has some probability $p^H$. The decoys are independent samples. So are the $n_0$ unpicked seeds, where the share of a seed is the probability that a run on it reaches the object.

Let $\delta_v$ be the share of the decoys whose verifier asks $v$, and let $F$ be the event that some object is reached by a share of the decoys above $(1+\eta)\max(p^H,a)$. Call the outcome *regular* if three things hold: $P(F\mid W_j^{+})\le\eta$; every point with $p_v^H\ge a$ has $\delta_v\ge(1-\eta)p_v^H$; and no object has a mean share of the seeds above $(1+\eta)\max(p^H,a)$. By the inequalities of Chernoff and Markov, this fails with probability at most the last term added to $\xi$. In a regular outcome, a point with $\delta_v>(1+\eta)a$ has $p_v^H\ge\delta_v/(1+\eta)$ outside $F$, and so $p_v\ge\frac{1-\eta}{1+\eta}\delta_v$. Hence

```math
\Pr[v\in C\mid W_j^{+},H,\text{candidates}]\le(1+\eta)\max(p_v^H,a)\le\frac{1+\eta}{1-\eta}\max(\delta_v,a)\le D\max(p_v,a).
```

*The potential.* The forgery shows that the outcome is regular and has $\Sigma(c)>\Lambda$ with probability at least $1-\xi-I(X;c)/n'$. The view $c$ and the $\iota_v$ are independent of the real run given this conditioning, and every $v\in Q^{+}\setminus L$ has $p_v\le\tau_i$. With $\iota^{+}-\omega\le\log_2e$ and Lemma 1(d),

```math
\Gamma-\Lambda I(X;c)/n'\le E[\Sigma(c);\text{regular}]\le t_j\log_2e+D\max(\tau_i,a)\,(\Phi_i-I(X;c)).
```

As $D\max(\tau_i,a)\ge Da=\Lambda/n'$, this gives $\Phi_i\ge\Gamma_j/(D\max(\tau_i,a))$ for $\Gamma_j=\Gamma-t_j\log_2e$. Where $G(\Gamma_j)>0$, Lemma 4(c) applies with $\Gamma_j/D$ in place of $\Gamma$ and $g_i=0$, and its bound is $G(\Gamma_j)$. Elsewhere we use only Lemma 4(b). The function $G$ is convex and nondecreasing, so $\sum_jG(\Gamma_j)\ge KG(\Gamma-\bar{t}\log_2e)$. ∎

*Proof of (c).* The order of popularity is now public, so we peel directly, with no scan and no code. Let the base be empty, let $W$ be the builder's run, and put $a=\Lambda/n'$ and $`\tau^{*}=\Gamma'/S`$. We may assume that $`a<\tau^{*}`$, since otherwise the bound is not positive. Let $A(x)$ be the set of addresses of $C\cap Q$, and list the addresses $\alpha_0,\ldots,\alpha_J$ of positive popularity $p_j=\Pr[\alpha_j\in A(x)]$ in falling order, with $`p_{J+1}=0`$. The view $c_0$ holds $\mathsf{d}$, and $`c_{j+1}`$ names and asks the builder's point $v_j$ at $\alpha_j$. Write $\Phi_j$ for the potential of $c_j$, so that $\Phi_0\le S$.

*Peeling.* As in Lemma 4(a), $\varphi=\log_2(u^{|L|}/P(c))$, so $`\Phi_{j+1}-\Phi_j=\mathrm{Ent}(v_j,H(v_j)\mid c_j)-\sigma`$. If $\alpha_j\in A(x)$, then $v_j\in C$, and $(\mathsf{v},\zeta)$ determines $v_j$ and its answer. Otherwise $v_j\notin C$. This case distinction depends on $\zeta$ alone, which is independent of $(W,H)$. So step $j$ lowers $f$ by at least $`p_j(\Phi_{j+1}-\Phi_j)`$. The last view has $`f(c_{J+1})\ge f(W)\ge 0`$, because the rest of $W$ adds no point of $C$. Summing by parts, for every $j_0$,

```math
b\ge f(c_{j_0})\ge\sum_{j\ge j_0}(p_j-p_{j+1})(\Phi_{j+1}-\Phi_{j_0}).
```

*Forging.* Close $c_j$ at $\gamma/t_V$ to a view $c$, and put $\Phi'=E\sum\iota_v$ there, so that $\Phi_j\ge\Phi'+I(X;c)$. The attacker draws a uniform $x$, independent of $c$. It draws $X'\sim P(\cdot\mid c)$, and runs the builder on $X'$. At a new point $v\notin L$ with address in $A(x)$ it keeps $y=H_0(v)$, and gives up if $P_v(y)=0$. At other new points it draws the answer from $P_v$. Let $Z$ be the sum of $\iota_v$ over the points of the first kind. A run $W'$ then has probability $P(W'\mid c)2^{-Z}$, and so $E2^{-Z}\le 1$ in the honest game. The verifier meets the points of $W'$ only at addresses in $A(x)$, where nothing was planted. As in Lemma 3(b), this run and the verifier's queries under the resulting oracle are independent of $W$ given $c$. So $`\mathrm{adv}(T)\ge E[1_{\mathrm{accept}}2^{-Z}(\beta-\gamma)^{+}]`$, overruns aside. As at the end of that proof, Lemma 3(a) then gives $\Pr[Z>\Lambda]\ge 1-\xi-I(X;c)/n'$, and hence $EZ^{+}\ge\Gamma-aI(X;c)$.

Given the past, each $\iota_v$ has a nonnegative mean, and the addresses not yet revealed have popularity at most $p_j$. So $EZ\le p_j\Phi'$. Also $`y2^{-y}\le(\log_2e)/e<0.54`$ for $y>0$, which gives $`E(-Z)^{+}<0.54\,E2^{-Z}\le 0.54`$. Hence $p_j\Phi'+aI(X;c)\ge\Gamma'$, and $\Phi_j\ge\Gamma'/\max(p_j,a)$ for every $j\le J+1$.

*The integral.* For $j=0$ this gives $`p_0\ge\tau^{*}`$. Let $j_1\ge 1$ be least with $`p_{j_1}\le\tau^{*}`$, and let $j_0$ minimize $\Phi_j$ below $j_1$, so that $`\Phi_{j_0}\le S`$. The terms with $`j+1<j_1`$ are nonnegative. In the others, $`\Phi_{j+1}\ge\Gamma'/\max(\tau,a)\ge S`$ for all $\tau$ between $`p_{j+1}`$ and $`\min(p_j,\tau^{*})`$, and these intervals cover $`(0,\tau^{*}]`$. So

```math
b\ge\int_0^{\tau^{*}}\Big(\frac{\Gamma'}{\max(\tau,a)}-S\Big)d\tau=\Gamma'\ln(\tau^{*}/a)=\Gamma'\ell(\Gamma').\ \text{∎}
```

A verifier that makes many queries can swamp the bounds (a) and (b). A weaker bound survives, for a simpler reason. In every part the verifier must still reach a point that nobody could have guessed, and pointing it there takes about $\lambda$ bits.

**Theorem 3 (length, for any number of queries).** Take $\xi$ and $T$ from Theorem 1(a) with $\Lambda=r=0$, and add $K((\upsilon+1)N/\theta+2)$ queries to $T$. If $p=1-\xi-e^{-\upsilon}-S/n'\ge t_V\theta$, then

```math
b+|\mathsf{d}|\ge K\,d(p\Vert t_V\theta).
```

If also $K=1$ and $\theta\le\gamma/t_V$, then $b\ge\log_2(p/(2t_V\theta))$.

*Proof.* Work in the honest game, where a part's input is its seeds and the builders' randomness, and is independent of $\zeta$. Add the parts to the base one at a time. Before each part, $\theta$-close the base for that part's run, stopping at an overrun. These asks do not raise $f$, because each answer is uniform and appears in $\mathsf{v}$ whenever $V$ asks the point.

The fall $f(B)-f(B+W)$ is the mean divergence of $P(W\mid\mathsf{v},\zeta)$ from a fresh run on an oracle that answers $\psi$ on $C$. Consider the event that the base is closed and $Q\setminus L_B$ meets $C$. For the fresh run it has probability at most $t_V\theta$. For the real run, realize part $j$ as in setting $j$, which leaves the distribution of the game as it is. Extend the base to a view $c$ by publishing the candidates, outputting the state after part $j$, running the later epochs by asks and closing at $\gamma/t_V$. Then $I(X;c)\le S$, and Lemma 3(b) with $\Lambda=0$ gives $\Sigma(c)>0$ with probability at least $1-\xi-S/n'$. In that case a point of $C\cap Q$ lies outside $L\supseteq L_B$. So the event has probability at least $p$, and each part lowers $f$ by at least $d(p\Vert t_V\theta)$.

For $K=1$, close that view $c$ at $\theta\le\gamma/t_V$ instead. It holds $\mathsf{d}$, and the verifier asks a point of $Q\setminus L$ with probability at least $p$. Up to the first such query it runs as $V^{H_0}$ on one of $2^b$ strings. For a fixed string and a uniform candidate, that run is independent of $W$ given $c$, and $s$ has density at most $\varkappa/(\varkappa-1)\le 2$ against a uniform candidate. So $p\le 2^{b+1}t_V\theta$. ∎

Taking $\theta=2^{-(1-o(1))\lambda}$ gives $(1-o(1))k\lambda$ bits. If all $k$ states are public, the digest can account for that by itself, and the sum says nothing about the witness.

## 6. Length against queries, and two other games

A verifier with very few queries has few layers to peel, so each layer must multiply the potential by a large factor. A shallow tree pays for this with wide nodes, and hence with many siblings in the witness. Every scheme with a deterministic verifier pays in much the same way.

**Theorem 4 (length against queries).** Take the setting of Theorem 2(a), with names of any length. Let $\Lambda'=\Lambda-t_V\log_2 e>0$, let $`0<\epsilon_0<1-\xi`$, and let $\varrho=\epsilon_0n'/S>1$. Then

```math
b\ge\frac{\Lambda't}{1+\delta}\big(\varrho^{(1-\xi-\epsilon_0)/t}-1\big)-\chi_0.
```

The map $t\mapsto t(\varrho^{\alpha/t}-1)$ decreases for $\alpha>0$, so the bound also holds with $t_V$ in place of $t$. For the form in Section 1, let $t_V\le\log_2(n/S)$ and take $\epsilon_0=1/\ln(n/S)$. Then $\chi_0=o(\lambda t_V)$. Also $\delta=o(1)$, because $t_V\sigma>\Lambda$: we have $\Sigma(c)\le t_V\sigma$, while Lemma 3(b) at the closure of $c_0$ gives $\Sigma(c)>\Lambda$ with probability at least $1-\xi-\epsilon_0>0$.

*Proof.* Order the verifier's queries by falling popularity. On average $`\mathsf{s}(\tau)=E\sum_{p_v>\tau}p_v`$ of them are more popular than $\tau$. Let $M(\mathsf{s})$ be the mean number of points that carry the first $\mathsf{s}$ of this mass. So $M$ is convex, with $M(0)=0$ and slope $1/p$ on the mass of popularity $p$, and it is infinite past $t$. Put $\alpha=1-\xi-\epsilon_0$ and $\Psi(\mathsf{s})=M(\mathsf{s}+\alpha)-M(\mathsf{s})$, the number of points in the next layer. We first show that the potential must cover that whole layer.

Close $c_i$, and put $w_v=\min(1,\omega(\iota_v)/\Lambda')$. Unless $\Phi_i\ge\epsilon_0n'$, Lemma 3(b) gives, for any $\tau'$,

```math
\alpha\le E\sum_{p_v\le\tau_i}p_vw_v\le E\sum_{\tau'<p_v\le\tau_i}(p_v-\tau')+\tau'\Phi_i/\Lambda'.
```

When $1/\tau'$ is the slope of $M$ just left of $\mathsf{s}(\tau_i)+\alpha$, this says that $\Phi_i\ge\Lambda'\Psi(\mathsf{s}(\tau_i))$. So in either case $\Phi_i\ge\Lambda'F(\tau_i)$, where $F(\tau)=\min(Y,\Psi(\mathsf{s}(\tau)))$ and $Y=\epsilon_0n'/\Lambda'$. The function $F$ is nonincreasing, and $\Phi_0\le S$ gives $F(1)\le Y_0=Y/\varrho$. Let $i_1\ge 1$ be least with $`F(\tau_{i_1})>Y_0`$, and let $i_0$ minimize $\Phi_i$ below $i_1$. In the sum of Lemma 4(a), the terms below $i_1$ are nonnegative, and the others have $`\Phi_i-\Phi_{i_0}\ge\Lambda'(F(\tau_i)-Y_0)`$. For $i\le q$ we have $`\varpi_i=(\tau_{i-1}-\tau_i)/(1+\delta)`$ and $F\le F(\tau_i)$ on $`[\tau_i,\tau_{i-1}]`$. The last term covers $(0,\tau_q]$ in the same way, since $`\varpi_{q+1}=\tau_q/(1+\delta)`$ and $`F(\tau_{q+1})=Y`$. So the sum is at least $\Lambda'\mathcal{J}/(1+\delta)$, where $\mathcal{J}=\int_0^1(F-Y_0)^{+}d\tau$.

It remains to show that layers which grow by equal factors are the cheapest. Rescale $\mathsf{s}$, $t$ and $\tau$ so that $\alpha=1$; the claim is then $\mathcal{J}\ge t(\varrho^{1/t}-1)$. Here $t\ge 1$, since otherwise $\Psi(0)$ is infinite and $F(1)=Y>Y_0$. Let $z_1=\min(t-1,\Psi^{-1}(Y))$, and let $\mathsf{m}\le\Psi(z_1)$ be the slope of $M$ just right of $z_1$. If $\Psi(z_1)\le Y_0$, then $\mathcal{J}\ge(Y-Y_0)/\mathsf{m}\ge\varrho-1$, which is enough as $t\ge 1$. Otherwise let $\Psi(z_0)=Y_0$. Integrating over the level sets of $F$,

```math
\mathcal{J}\ge\int_{z_0}^{z_1}\Big(\frac{M'(\mathsf{s}+1)}{M'(\mathsf{s})}-1\Big)d\mathsf{s}+\frac{Y-\Psi(z_1)}{\mathsf{m}}.
```

Cap $M'$ at $\mathsf{m}$, and let $\mathsf{e}$ be the area cut off on $[z_1,z_0+1]$. Then $\mathcal{J}$ is at least the same integral with capped ratios, plus $(Y-\mathsf{e})/\mathsf{m}-1$, which we count as one more ratio of unit weight. The logarithms of all these ratios telescope to at least $\ln\frac{Y-\mathsf{e}}{Y_0-\mathsf{e}}\ge\ln\varrho$, and their total weight is $z_1-z_0+1\le t$. Jensen's inequality gives the claim. ∎

### Vouching for a list of tags

One way out of game EX is to let a helper, who does not know the seed, vouch for the absence of a list of tags that is named by a digest. The spender then has only to show that the digest is of its own tags. But if the tags are pseudorandom and honest proofs almost never fail, this alone takes about one query for every $\sigma$ bits by which they stretch the seed.

**Theorem 5 (binding tags to a keyless digest).** Let $s\sim\nu$ be independent of $H$. Suppose that the list $`\mathsf{x}=(\mathsf{Tag}^H(s,e))_{e\le k}`$ has $k\mu\ge\upsilon$ bits and is computed deterministically, asking a set $Q$ of at most $N$ points. Suppose that it is $\delta_1$-close to uniform for a distinguisher that makes $(\upsilon+1)N/\theta+2$ queries and does not know $s$.

The digest $\mathsf{d}=\mathsf{Dg}^H(\mathsf{x})$ uses no key and asks $N_D$ points. The prover holds $s$ and all that $\mathsf{Dg}$ saw. It and $V^H(s,\mathsf{d})$ ask $z$ points, and an honest proof is rejected with probability $\varepsilon$. The seed's owner wins if $V$ accepts $\mathsf{Dg}^H(\mathsf{x}')$ for some $\mathsf{x}'\ne\mathsf{x}$ of its choice. Then

```math
E|C\cap Q|\ge\frac{1-u}{\sigma}\Big[(1-\delta_1-2^{1-\upsilon})(k\mu-\upsilon)-\mathrm{Ent}(s)\Big]-N\big(\varepsilon+\mathrm{adv}(2N+N_D+z)+N_D\theta\big).
```

Let $\upsilon\to\infty$ with $\upsilon=o(k\mu)$. The bound is then $((1-o(1))k\mu-\mathrm{Ent}(s))/\sigma$ if $\delta_1$ and $u$ are $o(1)$, and if $\varepsilon$, $\mathrm{adv}$ and $N_D\theta$ are $o(k\mu/(\sigma N))$. Recomputing tags that are packed into oracle answers takes $k\mu/\sigma$ queries. The independence of $s$ matters: a note that carries $\mathsf{Dg}(\mathsf{x})$ from its creation needs no query at all.

*Proof.* We show that there are many points at which a new answer changes the list, and let the owner resample one of them.

*The view.* Let $c$ start as $\mathsf{x}$ and be $\theta$-closed for the run of $\mathsf{Tag}^H(s,\cdot)$, stopping at an overrun. Put $\varphi=\log_2(u^{|L|}/P(c))$. If $\mathsf{x}$ were uniform and independent of $H$, a view $c$ would have probability $2^{-k\mu}u^{|L|}$, and the event $`\varphi<k\mu-\upsilon`$ would have probability at most $2^{-\upsilon}$. A distinguisher can test this event with the queries of the closure, so its real probability is at most $\delta_1+2^{-\upsilon}$. An overrun adds $e^{-\upsilon}$. Let $G$ be the event that neither happens, so that $P(G)\ge 1-\delta_1-2^{1-\upsilon}$.

*Sensitive points.* Given $(s,c)$, the oracle outside $L$ is uniform on the set of tables that give $\mathsf{x}$. Let $\Xi$ be the measure of this set. Then $P(c)\ge u^{|L|}\nu(s)\Xi$, so $\log_2(1/\Xi)\ge\varphi-\log_2(1/\nu(s))$. For $v\notin L$, let $a_v\ge u$ be the share of answers at $v$ that leave $\mathsf{x}$ unchanged, which is 1 unless $v\in Q$. Han's inequality, and the chord of the convex function $\log_2(1/a)$ on $[u,1]$, give

```math
\log_2(1/\Xi)\le\sum_vE[\log_2(1/a_v)\mid s,c]\le\frac{\sigma}{1-u}\sum_vE[1-a_v\mid s,c].
```

So $`E[\sum_{v\in Q\setminus L}(1-a_v);G]`$ is at least the first term of the theorem.

*The digest.* Let $D$ be the points that $\mathsf{Dg}^H(\mathsf{x})$ asks. With fresh answers on $Q\setminus L$, this run is independent of $Q$ given $c$, by Lemma 1(a), and it is the real run until it meets $Q\setminus L$. On $G$ the view is closed, so $D$ meets $Q\setminus L$ with probability at most $N_D\theta$, and $E[\,|D\cap Q\setminus L|;G]\le NN_D\theta$.

*The attack.* The owner draws $i\le N$ uniformly, and gives up if $i>|Q|$. Let $v$ be the $i$-th point of $Q$, and $H'$ be $H$ with a fresh answer at $v$. The owner computes the list $\mathsf{x}'$ and its digest under $H'$, and plays the honest prover under $H'$. It wins if $\mathsf{x}'\ne\mathsf{x}$, if $\mathsf{Dg}^{H'}(\mathsf{x}')$ misses $v$, and if $V^{H'}$ accepts without asking $v$. The earlier answers determine $v$, so it is the $i$-th point under $H'$ too, and $(s,H,H')$ is distributed as $(s,H',H)$. Exchange the two oracles. For fixed $i$, the owner wins with probability at least

```math
\Pr[G,\ v\notin L,\ \mathsf{x}'\ne\mathsf{x}]-\Pr[G,\ v\in D\setminus L]-\varepsilon-\Pr[v\in C],
```

where $L$, $D$ and $C$ belong to an honest game on $H$, and the events include $i\le|Q|$. Sum over $i\le N$. ∎

[Barbara, Chiesa and Guan](https://eprint.iacr.org/2024/728) treat such resampling in their Theorem 1, and [Gennaro and Trevisan](https://eprint.iacr.org/2000/017) bound the queries of a pseudorandom generator itself.

### Builders with any amount of state

Another way out is to let the builder keep everything. Some cost per epoch remains even then, in a game where the other values in the lists are just random strings, with no seeds behind them that the prover could reveal. We also need the spender's tags to be independent, each taking a few queries to a part of the oracle that the builder cannot find without the seed.

**Theorem 6 (any state).** Let $s$ be independent of $H$. Suppose that $\mathsf{Tag}^H(s,e)$ asks at most $g$ points, all in a domain $`\mathcal{D}_s`$, and that the tags of each seed are independent with distribution $\nu_0$. The $k$ lists hold independent samples of $\nu_0$ that do not depend on $H$. There is one builder, with any state, and the prover, $V$ and $\varepsilon$ are as in EX.

In the attack, $\mathsf{Tag}^H(s,e)$ fills a uniform slot of a uniform list $e$, and the builder asks a point of $`\mathcal{D}_s`$ with probability at most $\gamma_B$. The attacker holds $s$, $e$ and all that the builder saw, and wins if $V$ accepts. Let $`t=E|C\cap\mathcal{D}_s|`$ in the honest game, and let $T$ be the honest query count plus $g$. Then for $`0<p_0<1/g`$ and $\Theta>2$,

```math
2^g(\mathrm{adv}(T)+\gamma_B)\ge\Big(1-\frac{\sigma t/(p_0k)+0.54}{\log_2\Theta}\Big)(1-p_0g)-\varepsilon-\sqrt{\frac{\Theta}{kn}}\,\big(1+\sqrt{tg}\big).
```

Let $n\to\infty$, with $g\le\lambda/2$ and $\gamma_B=o(2^{-g})$. Then $t\ge(1-o(1))k\log_2n/(\sigma g)$. Indeed, if $t\le ck\log_2n/(\sigma g)$ for a constant $`c<1`$, then $\Theta=n/\log_2^2n$ and $p_0=\sqrt{c}/g$ make the right side $(1-\sqrt{c})^2-o(1)$, while the left side is $o(1)$. For $g=1$, that is enough answers to hold $\log_2n$ bits per tag. Tags from key trees or delegated keys lie outside this game. The bound fails in EX, where the prover can reveal all the used seeds and have $t=0$.

*Proof.* Take the honest game on an oracle $H'$, and put $p_v=\Pr[v\in C\mid H',s]$. Let $\mathcal{K}$ hold the $`v\in\mathcal{D}_s`$ with $p_v>p_0$, so that $E|\mathcal{K}|\le t/p_0$.

*Planting.* Define a game $P_1$. Draw $s$, $H'$, the lists, and a uniform epoch $e$ and slot. Run $\mathsf{Tag}(s,e)$ with the answers of $H'$ on $\mathcal{K}$ and fresh answers on its other points $U$. Put the output $x$ in the slot, and let $H$ be $H'$ overwritten on $U$. Then run the builder, the prover and $V$ on $H'$.

In the attack $P_2$, the attacker computes $\mathsf{Tag}^H(s,e)$ and picks a uniform subset $U$ of its points. It lets $H'$ be $H$ with fresh answers on $U$, and plays the honest prover on $H'$. In $P_1$ the run that made $x$ is $\mathsf{Tag}^H(s,e)$, and a possible triple $(H',U,H)$ has probability $\Pr[H']u^{|U|}$. In $P_2$ it has at least $2^{-g}$ times that. A run on $H'$ and the same run on $H$ agree until they meet $`U\subseteq\mathcal{D}_s`$. So the builder meets $U$ in $P_1$ with probability at most $2^g\gamma_B$, and the attacker wins whenever the builder and $V$ miss $U$ and $V$ accepts. Therefore the left side of the theorem is at least $P_1(V\text{ accepts and misses }U)$.

*Tags.* Fix $(s,H')$, and let $\rho_e$ be the density of $x$ against $\nu_0$ for epoch $e$. Fixing the answers on $\mathcal{K}$ raises any probability by a factor of at most $2^{\sigma|\mathcal{K}|}$, and under a uniform oracle the $k$ tags are independent. So the divergences of the $\rho_e$ sum to at most $\sigma|\mathcal{K}|$. Each is at least $q_e\log_2\Theta+(1-q_e)\log_2(1-q_e)\ge q_e\log_2\Theta-0.54$, where $q_e$ is the probability that $\rho_e(x)>\Theta$. The average $\bar{q}$ of the $q_e$ therefore has $E\bar{q}\le(\sigma t/(p_0k)+0.54)/\log_2\Theta$.

*Lists.* Given $(s,H')$, the runs in $P_1$ depend on $e$, the slot and $U$ only through the lists. Keep only the outcomes with $\rho_e(x)\le\Theta$. Their density against the honest game is $Z$, the average of $\rho_{e'}(y)1[\rho_{e'}(y)\le\Theta]$ over the $kn$ entries $y$, each in its list $e'$. These terms are independent and lie in $[0,\Theta]$, so $Z$ has mean $1-\bar{q}$ and variance at most $\Theta/(kn)$. Let $Z_v$ be the density of those outcomes that also have $v\in U$. It has some mean $r_v$ and variance at most $r_v\Theta/(kn)$. Here $\sum r_v\le g(1-\bar{q})$, and $r_v=0$ on $\mathcal{K}$ and outside $`\mathcal{D}_s`$.

With expectations in the honest game, $`P_1(V\text{ accepts and misses }U)\ge EZ-E[Z1_{\mathrm{reject}}]-\sum_vE[Z_v1_{v\in C}]`$. By the Cauchy–Schwarz inequality, the second term is at most $\varepsilon+\sqrt{\Theta/(kn)}$. Given $(s,H')$, the third is at most $\sum_v(r_vp_v+\sqrt{r_vp_v\Theta/(kn)})$. Now $\sum r_vp_v\le p_0g(1-\bar{q})$, and $`E\sum\sqrt{r_vp_v}\le E\sqrt{g\sum_{v\in\mathcal{D}_s}p_v}\le\sqrt{tg}`$. ∎

## 7. Numbers, limits and related work

### What trees achieve

In game VC, split $m$ into $\lambda$-bit labels and build $a$-ary trees over them, with $S/\lambda$ roots as the digest (for $S$ a multiple of $\lambda$). Hash each node under its own address, as [Hülsing, Rijneveld and Song](https://eprint.iacr.org/2015/1256) do. The builder is honest, so a forger needs a second preimage at some address, and $\mathrm{adv}(T)\le(T+t)/2^{\lambda}$. The verifier makes $t=\lceil\log_a(n/S)\rceil$ queries of $l=a\lambda+o(\lambda)$ bits, and $b\le(a-1)\lambda t+\lambda$.

For fixed $a\ge 2$ and $n/S\to\infty$, this matches Theorem 1(b) in query count and Theorem 4 in length, to within a factor $1+o(1)$. At a fixed depth $t$, our proof loses a factor of about $(e\ln(n/S))^{1/t}$.

The same trees work in game EX, if all the states are public. Let seeds be uniform $\lambda$-bit strings, and let a tag be $H(s,e)$, truncated to a position in a table of about $nk/\varepsilon$ bits. The builder sets the bits at its epoch's $n$ tags and commits to the table. The verifier opens the seed's position in every epoch and requires a 0, so it rejects a fresh seed with probability about $\varepsilon$. Take $\varepsilon=1/\log_2(n/S)$, and suppose that $\log_2k=o(\log_2(n/S))$. The trees are then deeper by only a factor $1+o(1)$, so they again meet Theorem 1(b) in queries and, for one epoch, Theorem 4 in length.

### At 128-bit security

[We compute](../../code/sets/absence-oracle-floors/floors.py) the bounds for $\lambda=128$, $S=\sigma=256$, $\varepsilon\le 2^{-20}$ and $N=2^{28}w$, and round them down. For absence a secure scheme has $\varepsilon>0$, since a fresh seed or tag may equal a used one. We take $n=0.92\cdot 10^8$, an epoch at 100 payments per second and three tags per payment.

**One opening.** With 1,024-bit inputs and $z=2^{10}$, a deterministic verifier needs 4.8 queries on average. A 7-ary tree with 994-bit leaves makes 6.74 on average. Its builder asks fewer than $2^{17}$ points, and at that $N$ the bound rises to 5.1.

The bounds on length are much farther from the trees. Here the verifier is deterministic and $t_V=z=t$.

| Queries $t$ | Lower bound (bits) | From | Tree (bits) |
|-|-|-|-|
| 3 | 4,230 | Theorem 4 | 27,046 |
| 7 | 1,080 | Theorem 4 | 4,814 |
| 19 | 380 | Theorem 2(a) | 2,480 |

The last tree is binary, and sends 18 siblings and a 176-bit leaf. For schemes with fixed addresses and up to 27 queries, Theorem 2(c) gives 920 bits.

**Ten years of epochs.** Take $k=1{,}027$, $t_V=2^{14}$ and $z=2^{24}$. With 1,336-bit inputs, Theorem 1 requires 4.6 queries per epoch on average, or 3.9 if the verifier is randomized. Our [proof of non-spend over pruned epochs](pruned-epoch-nonspend.md) makes 14 queries of that width per lookup, in 4-ary trees with 256-bit labels. Those labels are twice as long as a tree needs in game EX at $\lambda=128$. With all the states public, sorted 10-ary trees with 128-bit labels and tags fit the same width, with room for an address that names the epoch and the node. They take at most 9 queries per epoch, one of them for the tag.

A longer state weakens the bound: 4.6 falls to 1.6 for $S=2^{21}$, and to 0.007 for a state of 0.5 GB (with $w=64$). For witness and digest together, Theorem 3 gives 61 bits per epoch, about half of its asymptotic $\lambda$. Theorem 2(b) is vacuous at these sizes, on the script's grid of parameters.

For builders with any state, Theorem 6 gives far less. With its left side at $2^{-40}$, it requires 54, 27 and 5 queries in all for $g=1$, 2 and 10.

[Two further scripts](../../code/sets/absence-oracle-floors/) test steps of the proofs. One checks Lemmas 1(d), 4(a) and 4(b), and the divergence identity in the proof of Theorem 3, on random schemes small enough to enumerate every oracle. The other checks the inequality that ends the proof of Theorem 4.

### What lies outside the model

A succinct proof that $V$ accepts uses the hash's code, so the theorems limit neither its size nor the cost of verifying it. They also leave out computational assumptions, secret state or setup, public data that depend on $s$, and claims that are left for a holder of the history to check. They treat a single seed, and give no extra factor for several.

The sum over epochs depends on the builders forgetting. It says little once the state can hold whole epochs, for instance as tables like those that [Campanelli et al.](https://eprint.iacr.org/2025/238) preprocess. It does not apply at all if someone who holds the history advises the builders. With insertion witnesses, like those of [Reyzin, Meshkov, Chepurnoy and Ivanov](https://eprint.iacr.org/2016/994), they can maintain one tree for all epochs.

Forward queries to a random permutation of $\sigma\ge 2\lambda$ bits are covered, since they add only $T^2/2^{\sigma}$ to $\mathrm{adv}$. Honest inverse queries are not.

### Open questions

The first two questions concern proving one seed absent with a *hash graph*. There, as in a Merkle tree, an answer is used only by copying its bits into later queries or into the state.

(i) We conjecture that hash graphs need a full $`\log_{l/\lambda}(n/S)`$ queries per epoch on average. Theorem 1(b) has this base, but loses a factor $1-o(1)$ and $O(1)$ queries per epoch.

(ii) Do they need $\lambda\ln(n/S)$ bits per epoch, however many queries the verifier makes, and $\lambda\log_2(n/S)$ if the graph is a forest?

(iii) If all the states are public, does the witness alone need on the order of $k\lambda$ bits?

Even for one opening, a factor $1/\ln 2$ is open: with more queries than a binary tree makes, $\lambda\ln(n/S)$ bits might do where the tree sends $\lambda\log_2(n/S)$. With very many queries at addresses that $x$ does not fix, even the order is open; [the bound for slow verifiers](../short-proofs/slow-verifier-opening-floors.md) comes within a factor $\log_2\log_2 n$ of the tree's order when the verifier is deterministic and each hash input shows the step at which it is first used. It does so for digests and witnesses of $o(\lambda^2/\log_2 N^{+})$ bits, with $N^{+}$ as in Theorem 2(a). We also do not know whether a randomized verifier can reach the base $1+l/\lambda$.

Our builders are honest. Against a malicious one, trees need labels of $2\lambda$ bits, and we do not know whether every scheme must pay that factor of two.

A classical attacker is also a quantum one, so the theorems cover schemes that resist quantum queries, as long as the honest parties are classical. Suppose that $T$ quantum queries forge with probability at most $T^2/2^{2\lambda}$, the rate of Grover's search. Theorems 1(a), 2 and 4 need only $T=2^{o(\lambda)}$, so their asymptotic forms hold with $2\lambda$ in place of $\lambda$, while Theorem 3 stays at $k\lambda$ bits. A tree with $2\lambda$-bit labels is forged with probability at most $8(T+t)^2/2^{2\lambda}$, by [a bound on quantum search](../delivery/sealed-address-handles.md) (Lemma 4 there), so it still meets Theorem 4 in length. In queries it has base $l/(2\lambda)$, against the $1+l/(2\lambda)$ of Theorem 1(a), and the retries of Theorem 1(b) do not close that gap. We do not know whether quantum attacks give stronger bounds.

### Related work

[Tamassia and Triandopoulos](https://doi.org/10.1007/11523468_13) (2005) show that logarithmic proof size and verification time are optimal for hash graphs. The bounds here cover any use of the oracle in our games. [Haitner, Nukrai and Yogev](https://eprint.iacr.org/2022/178) show that a commitment and an opening of $\lambda$ positions together need $\Omega(\lambda^2/\log_2 N)$ bits, where the committer makes $N$ queries. Per position, that is the order of Theorem 3 up to the logarithm. They assume the randomized exponential-time hypothesis, a salted form of binding and a deterministic, non-adaptive verifier. [Chayet, Haitner, Marty and Yogev](https://eprint.iacr.org/2026/2237) bound the length of signatures. Our own [bounds for openings, one-time signatures and unions](../signing/opening-signature-floors.md) also use forms of Lemmas 1 and 2. The one for unions peels the digest of a whole set, and the one for openings has no factor $\log_2(n/S)$.

[Chiesa and Yogev](https://eprint.iacr.org/2020/1427) study the verifier's queries in succinct arguments. For data that change, [Boyle, Komargodski and Vafa](https://eprint.iacr.org/2024/123) give lower bounds on memory checking, and [Falzon, Malvai and Opel](https://eprint.iacr.org/2025/1160) on authenticated dictionaries.
