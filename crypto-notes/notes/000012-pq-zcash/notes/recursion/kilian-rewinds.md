# Soundness of Kilian's protocol from a square-root number of rewinds

[Hash-based proofs](../../06-short-proofs.md) descend from [Kilian](https://doi.org/10.1145/129712.129782)'s protocol. The prover commits to a long string, a probabilistically checkable proof (PCP) of $\ell$ cells. The verifier sends a random challenge, and the prover opens the few cells that it calls for. We would like this to be sound assuming only that the commitment is *position binding*: nobody can open one cell to two values.

The usual proof rewinds a cheating prover and reruns it on fresh challenges until it has seen nearly the whole string, which takes on the order of $\ell$ runs. Every run adds to the time for which the commitment must hold, and so to the length of the hash. [Chiesa, Guan, Wang and Wu](https://eprint.iacr.org/2026/2209) (Section 1.1.2) ask whether soundness can be proved at a cost independent of $\ell$. We show that, if the bound may lose a constant factor, order $\sqrt{\ell}$ runs on average are enough for every PCP. We also show that, to lose no more than a constant factor, a black-box reduction that works for every PCP and every commitment needs that many. All provers and reductions here are classical.

## 1. The idea and the results

The reduction has no use for the string itself. It needs only two runs that disagree at some cell, which we call a *clash*.

Suppose that the statement is false and the prover is nevertheless always accepted. No fixed string satisfies the verifier often, so whichever string we hold it to, the prover lies in nearly every run. How long can it go without contradicting itself? If each run opens one random cell and gives it a fresh value, a clash comes when two runs pick the same cell. That is the birthday problem, and with a million cells it takes about 1,250 runs on average. Lemma 1 says that no prover who lies as often lasts longer, whatever the verifier and the alphabet.

A knowledge extractor does need the string, and ours still makes order $\ell$ reruns. But when two of them clash it can cancel both and carry on. That works unless clashes are common, and if they are, a much shorter experiment finds one. Only the short experiment is charged to the commitment.

Write $B(t)$ for the best probability of breaking position binding in *strict*, or worst-case, time $t$. Write $`\varepsilon_{ARG}(t)`$ and $`\kappa_{ARG}(t)`$ for the protocol's soundness and knowledge errors, where $t$ includes verification. A star marks the same quantity for expected time.

**Main theorem (one round).** Take any PCP of length $\ell$, with challenges of $r$ bits and statistical soundness and knowledge errors $\varepsilon$ and $\kappa$.

- In strict time, $`\varepsilon_{ARG}(t)\le\varepsilon+B(Nt)+(1+o(1))\,\ell/(2N^2)`$ for $N\gg\sqrt{\ell}$.
- In expected time, $`\varepsilon_{ARG}^{*}(t)\le 1.21\,(\varepsilon+B^{*}((2\sqrt{\ell}+1)t))`$ for $\ell>10^4$. Without loss, $`\varepsilon_{ARG}^{*}(t)\le\varepsilon+B^{*}((11r\sqrt{\ell}+1)t)`$.
- For $`0<\alpha\le 1`$, an extractor that makes $O(\ell/\alpha)$ reruns on average has $`\kappa_{ARG}^{*}(t)\le(1+\alpha)(\kappa+2B^{*}(O(\sqrt{\ell}\log\frac{2}{\alpha})\,t))`$.

A cleverer reduction might choose two challenges that read the same cell. Section 5 defeats this with a PCP in which the address of the crucial cell depends on other cells, so that the reduction learns it only after paying for the run. With that PCP and one ideal commitment, a black-box reduction that makes $N$ calls to the prover and has coefficient 1 on $B$ cannot avoid the last term of the strict bound. In expected time, the *loss* (the coefficient on $`B^{*}`$) times the mean number of calls is asymptotically at least $1.25\sqrt{\ell}$, if the bound's other terms are $o(1)$.

At the benchmark of Chiesa, Guan, Wang and Wu, where $\ell=2^{30}$, their lossless bound for expected time needs a hash of 261 bits. Our bound with constant loss needs 234, and the lower bound stands at 228 (Section 6).

## 2. Setting

We work with several rounds. In round $i$ of a $k$-round *interactive oracle proof* (IOP), the prover sends a string of $\ell_i$ cells over an alphabet $\Sigma$ and receives a uniform public challenge $\rho_i$. The challenges have $r$ bits in all. At the end a verifier $V$ reads some cells and decides. It may be *adaptive*, choosing each cell from the values read so far. The errors $\varepsilon$ and $\kappa$ hold against unbounded provers, and the IOP's extractor is *straight-line*: it needs only the strings and challenges of one execution.

In the compiled protocol, known as interactive BCS, the prover picks the instance $x$, sends a commitment $cm_i$ in place of each string, and opens at the end. Kilian's protocol is the case $k=1$. The commitment has public parameters $pp$ and a deterministic algorithm Check, and any two accepted openings that disagree at a cell break binding. The knowledge games are Definitions 3.5 and 3.6 of Chiesa, Guan, Wang and Wu.

Fix the prover's random tape, and let $s_i$ be its state after sending $cm_i$. A *run* from $s_i$ replays the prover to $s_i$ and continues on fresh challenges $\rho_i,\ldots,\rho_k$. Its time $t$ includes verification and bookkeeping. If the run is accepted, its *view* is the partial map from cells to values that $V$ read in string $i$. A rejected run has the empty view. Two views *clash* if they differ at a cell, and a *finder* is an algorithm that reruns the prover in search of a clash.

Let $T_i$ be a string that is most likely to contain the view. No finder computes it. A run *deviates* if its view is not contained in $T_i$, and we put

```math
a_i=\Pr[\text{accept}\mid s_i],\qquad D_i=\Pr[\text{deviate}\mid s_i],\qquad d_i=D_i/a_i.
```

So $d_i$ is the fraction of accepted runs that deviate. An unbounded IOP prover can send $T_i$ in round $i$, since it depends only on $s_i$, and it is accepted on every accepted run that never deviates. For the language $L$, that proves:

**Fact 0.** $`\Pr[\text{accept},\,x\notin L]\le\varepsilon+\sum_i\mathbb{E}[D_i;\,x\notin L]`$.

## 3. The birthday lemma

It remains to turn deviations into clashes. The answer is exact when the number of runs is $\mathrm{Poi}(\lambda)$, a Poisson variable of mean $\lambda$, because different views then occur independently. Define

```math
\sigma(y)=1-\left(e^{-y/\ell}(1+y/\ell)\right)^{\ell},
```

the probability that two of $\mathrm{Poi}(y)$ people share a birthday in a year of $\ell$ days. It is about $1-e^{-y^2/(2\ell)}$ for $y\ll\ell$.

**Lemma 1 (birthdays are the worst case).** Let $X$ be a random partial map $[\ell]\to\Sigma$, and let $D=1-\max_T\Pr[X\subseteq T]$. Among $\mathrm{Poi}(\lambda)$ independent copies of $X$, two clash with probability at least $\sigma(\lambda D)$. The bound is attained, as $|\Sigma|$ grows, by the map that with probability $D$ gives one uniform cell a uniform value, and is otherwise empty.

The proof builds a string one cell at a time. At each cell it keeps the value that best supports the event "no clash" and discards the maps that disagree, and what it discards is worth one factor of the birthday formula.

*Proof.* The copies form a Poisson process on partial maps, with some intensity $\nu$. Let $G(\nu)$ be the probability of no clash. Fix a cell $p$, let $x_c>0$ be the intensity of the maps that give it the value $c$, and let $x=\sum_cx_c$. Let $\nu_0$ be $\nu$ restricted to the maps undefined at $p$, and let $\nu_c$ also keep those with value $c$. Without a clash at most one value occurs at $p$, so

```math
G(\nu)=e^{-x}\Big(G(\nu_0)+\sum_c\psi_c\Big),\qquad\psi_c=e^{x_c}G(\nu_c)-G(\nu_0).
```

Take the $c$ with the largest $\psi_c/x_c$, and bound the sum by $x\psi_c/x_c$. Now $G(\nu_0)$ has coefficient $1-x/x_c\le 0$, so we may replace it by the smaller $G(\nu_c)$. With $u=x-x_c$ for the discarded intensity,

```math
G(\nu)\le G(\nu_c)\,e^{-u}\left(1+u\,\frac{1-e^{-x_c}}{x_c}\right)\le G(\nu_c)\,e^{-u}(1+u).
```

Repeat with $\nu_c$ and the next cell. The maps left at the end lie in one string, so the discarded intensities satisfy $\sum_pu_p\ge\lambda D$. Since $\ln(1+u)-u$ is concave and decreasing, the product of the factors is largest when every $u_p$ is $\lambda D/\ell$. ∎

Integrating, the first clash takes at most $W_0/D$ copies on average, where

```math
W_0=\int_0^{\infty}(1-\sigma(y))\,dy=\sqrt{\pi\ell/2}+O(1).
```

For a string of bits, the lemma holds with $\ell/2$ in place of $\ell$. Number the two values so that $\tau=e^{-x_2}\le\tau'=e^{-x_1}$. Then $G(\nu)\le\tau(1-\tau')G(\nu_1)+\tau'G(\nu_2)$ and $\frac{1-\tau'}{2-\tau}+\frac{1}{2-\tau'}\le 1$, so one of the two choices gives the factor $e^{-u}(2-e^{-u})$, whose square is at most $e^{-2u}(1+2u)$.

We need two estimates of $\sigma$. The first says that a Poisson batch in which $Y(z)=\sqrt{2\ell z}+2z$ runs deviate on average contains a clash, except with probability $e^{-z}$. The second bounds $`h(\lambda)=\max_{0\le d\le 1}(d-\sigma(\lambda d))`$, the most by which the probability of deviating can exceed that of being caught. Both come from $\frac{u^2}{2(1+u)}\le u-\ln(1+u)\le\frac{u^2}{2}$.

- (F1) $\sigma(y)\ge 1-e^{-y^2/(2(\ell+y))}$. Hence $\sigma(\theta Y(z))\ge 1-e^{-\theta^2z}\ge\theta^2(1-e^{-z})$ for $0\le\theta\le 1$.
- (F2) $`h(\lambda)\le\max\left\{\frac{\ell(1+2/\lambda)}{2(\lambda^2-\ell)},\ e^{-\lambda^2/(2(\ell+\lambda))}\right\}`$ for $\lambda\ge\max(2\sqrt{\ell},10)$.

For (F2), $\sigma'(y)=y(1-\sigma(y))/(\ell+y)$ is log-concave, so $d-\sigma(\lambda d)$ rises, falls and rises again. It is falling at $d_0=2\ell/\lambda^2$, since $2\lambda e^{-2\ell/\lambda^2}>\lambda+2$, so its maximum is at $d=1$ or below $d_0$. Below $d_0$, (F1) and $1-e^{-z}\ge z-z^2/2$ give $`\sigma(\lambda d)\ge\frac{\lambda^2-\ell}{2\ell(1+2/\lambda)}\,d^2`$, which leaves a quadratic to maximize.

## 4. Upper bounds

In strict time the finder has a fixed budget of runs. When $D$ is small a clash may have probability of order only $D^2$, and that leaves an additive error. In expected time the finder can run once and go on only if that run is accepted. It can then afford to wait for more accepted runs, however rare they are, so only the fraction $d$ matters. Below, $h_i$ and $Y_i$ are $h$ and $Y$ at length $\ell_i$.

**Theorem 1 (soundness).** For any $\lambda_i>0$:

(a) *Strict time.* With $N_i$ runs for round $i$,

```math
\varepsilon_{ARG}(t)\le\varepsilon+\sum_i\big(B(N_it)+h_i(\lambda_i)+\Pr[\mathrm{Poi}(\lambda_i)>N_i]\big).
```

For $k=1$, $N/\sqrt{\ell}\to\infty$ and $\lambda=N-N^{2/3}$, the last two terms come to $`(1+o(1))\,\ell/(2N^2)`$.

(b) *Expected time.*

```math
\Big(1-\sum_ih_i(\lambda_i)\Big)\,\varepsilon_{ARG}^{*}(t)\le\varepsilon+\sum_iB^{*}((1+\lambda_i)t).
```

For $\ell>10^4$ we have $`h(2\sqrt{\ell})<0.17`$.

(c) *Small loss, or none.* For $`0<\delta\le\frac{1}{2}`$, (b) holds with $\delta$ in place of $h_i(\lambda_i)$, and $N_i=2Y_i(\ln\frac{1}{\delta})+2Y_i(\ln 2)(1+\ln\frac{1}{2\delta})$ in place of $\lambda_i$. At $\delta=2^{-r}$ it holds with 0 in place of $h_i(\lambda_i)$, and $N_i\le 11r\sqrt{\ell_i}$.

(d) *Fiat–Shamir.* Let a random oracle $H$, which Check does not call, supply the challenges with $g_i$ bits of proof of work: $`H(x,cm_{\le i},\text{nonces}_{\le i})=(0^{g_i},\rho_i)`$. Let the IOP have round-by-round errors $e_i$, meaning that a false instance starts out doomed, doomed transcripts are rejected, and $\rho_i$ rescues one with probability at most $e_i$. Take a strict-time prover that makes the queries of its output, each after its prefixes, and makes $Q_i$ round-$`i`$ queries on average. With $`Q'_i=2^{-g_i}Q_i`$, its probability $`\varepsilon_{FS}`$ of proving a false instance satisfies

```math
\Big(1-\sum_ih_i(\lambda_i)\Big)\,\varepsilon_{FS}\le\sum_i\big(Q'_ie_i+B^{*}((1+\lambda_iQ'_i)t)\big).
```

For an expected-time prover that never makes more than $Q_i$ round-$`i`$ queries, the same holds with $Q_i$ in place of $`Q'_i`$ inside $`B^{*}`$.

(e) *A fixed instance.* For $k=1$ and a fixed $x\notin L$,

```math
\varepsilon_{ARG}^{*}(t)\le\max_D\,(\varepsilon+D)(1-\sigma(\lambda D))+B^{*}((1+W_0+\varepsilon\lambda)t).
```

For large $\ell$ and $\lambda=c_0\sqrt{\ell}/\varepsilon$, the first term is at most about $(1+0.61/c_0)\varepsilon$, and the second counts about $(1.25+c_0)\sqrt{\ell}$ runs.

In (a) to (c), if all rounds share one $pp$, twice the binding error at the summed time can replace the sum of the binding errors.

*Proof.* (a) By Lemma 1, $N_i$ runs from $s_i$ clash with probability at least $\sigma(\lambda_iD_i)$ less the Poisson tail, and $D_i\le h_i(\lambda_i)+\sigma(\lambda_iD_i)$. Apply Fact 0.

(b) Run once. On acceptance, rerun from $s_i$ until $\mathrm{Poi}(\lambda_i)$ runs are accepted. Given $s_i$, this loop is entered with probability $a_i$, independently of the reruns, so the mean time is $(1+\lambda_i)t$ by Wald's identity. A clash has probability at least $a_i\sigma(\lambda_id_i)\ge D_i-a_ih_i(\lambda_i)$. Average over false $x$.

(c) The finder does not know $d$, so it guesses the scale. It draws $\theta$ uniformly from $(0,1]$ and takes for $\lambda$ the larger of $2Y(\ln\frac{1}{\delta})$ and $Y(\ln 2)/\max(\delta,\theta/2)$, whose mean is at most $N_i$. If $\delta\le d\le\frac{1}{2}$, then $\theta\le 2d$ gives $\sigma(\lambda d)\ge\frac{1}{2}$ by (F1), so the loop finds a clash with probability at least $d$. If $d>\frac{1}{2}$, it does so with probability at least $1-\delta$. In every case that is at least $d-\delta$. Finally, probabilities are multiples of $2^{-r}$ and any one accepted view fits a string, so $d=0$ or $2^{-r}\le d\le 1-2^{-r}$, and $\delta=2^{-r}$ loses nothing.

(d) A *fork* $s$ is the prover's state at a new round-$`i`$ query whose answer starts with $g_i$ zeros, before $\rho_i$ is drawn. Count a run from $s$ as accepted only if its output uses this query, and let $T(s)$ be the best string. A fork determines the earlier forks that it extends. An accepted output that agrees with $T(s)$ at all its $k$ forks is an accepted IOP transcript, so some challenge rescued it, which has probability at most $`\sum_iQ'_ie_i`$. For the deviations, act as in (b) at the output's round-$`i`$ fork. Each fork that arises contributes $\lambda_i$ reruns on average, so they take mean time $`\lambda_i\,\mathbb{E}[\text{forks}\cdot\text{time}]`$. A strict bound on either factor takes it out of the expectation.

(e) On acceptance make $\mathrm{Poi}(\lambda)$ reruns, accepted or not, and stop at the first clash. Their mean number is at most $`a\int_0^{\lambda}(1-\sigma(yD))\,dy\le a\min(\lambda,W_0/D)`$, and $a\le\varepsilon+D$.

For the last claim, one finder tries every round along a single run, with a fresh $\theta$ for each. Before choosing $T_i$, empty the views of the runs that deviated in an earlier round, so that deviations are disjoint. Above, we showed that round $i$ clashes with probability at least some $u_i\le D_i$: its probability of deviating, less the error terms, or 0 if that is negative. So if the claim for this round is $u$, those for the later rounds sum to some $v\le 1$ on average (given acceptance, in (b) and (c)). Given $s_i$, the reruns for round $i$ are independent of the later states. Induct backward on $u+(1-u)v/2\ge(u+v)/2$. ∎

### The canceling table

An extractor must assemble a string from views that may contradict each other. It reads them in order into a list $U$. A view that clashes with no member joins the list. Any other view is dropped, together with the earliest member that it clashes with. The union of the survivors, with 0 in the empty cells, is the *table*.

To see how well a table made from $n$ views predicts one more, take $n+1$ independent views and a uniform index $J$. Call $J$ *good* if its view survives and the other survivors cover its cells.

- (i) If $J$ is good, no decision depended on it, so $U\setminus J$ is the list that would have been made without it. The table of that list contains view $J$.
- (ii) If $m$ pairs are dropped, at most $2m+\ell$ indices are not good, since each cell has at most one survivor that alone covers it.
- (iii) Every dropped pair holds a deviating view, so $m$ is at most a binomial variable $\mathrm{Bin}(n+1,D_i)$.

**Theorem 2 (knowledge).** (a) *Strict time.* Let $\Delta$ be the sum over $i$ in Theorem 1(a). The extractor that builds its tables from $n_i$ reruns at each $s_i$ has

```math
\kappa_{ARG}(t)\le\kappa+\sum_i\frac{\ell_i}{n_i+1}+2\Delta.
```

(b) *Expected time.* Let $j_i\ge 1$ be integers, put $\beta_i=j_i/(n_i+1)$, and suppose that $\varphi=1-\sum_i(2\beta_i+\ell_i/(n_i+1))$ is positive. An extractor that makes at most $(1+\sum_in_i)/\varphi$ reruns on average has

```math
\varphi\,\kappa_{ARG}^{*}(t)\le\kappa+2\sum_iB^{*}\Big(\big(1+2Y_i(\ln 2)(1+\ln\tfrac{1}{2\beta_i})\big)t\Big).
```

*Proof.* (a) Put the real run's view at $J$. By (i) to (iii), the table fails to contain it with probability at most $2D_i+\ell_i/(n_i+1)$. An efficient IOP prover can send these tables, so here a computational $\kappa$ is enough.

(b) On acceptance, repeat the following trial. Draw a fresh accepted run $X$ from $s_1$, draw $n_i$ accepted runs from each of its states $s_i$, and put $X$ at $J$ in each list. If $X$ is good in all rounds, stop and run the IOP's extractor on the challenges of $X$ and the tables made without $X$. Otherwise abort if, in some round, $X$ is dropped and more than $j_i$ pairs are.

By (ii), a trial ends the loop with probability at least $\varphi$. By (i), it ends in a failed extraction with probability at most $\kappa(s_1)/a_1$, where $\kappa(s_1)$ is the error from $s_1$ of the IOP prover that sends such tables. By (iii), it aborts in round $i$ with probability at most $2d\Pr[\mathrm{Bin}(n,d)\ge j]\le 2\min(d,d^2/\beta)$.

Now take the finder of Theorem 1(c) with $\lambda=Y(\ln 2)/\max(\beta,\theta/2)$. Its loop finds a clash with probability at least $d^2/\beta$ for $`d<\beta`$, by (F1), at least $d$ up to $d=\frac{1}{2}$, and at least $\frac{1}{2}$ beyond. So an abort is at most twice as likely as a clash. ∎

The main theorem's knowledge bound is (b) with $j=\ell$ and $n+1=\lceil 6\ell/\alpha\rceil$.

## 5. Lower bounds for black-box reductions

To limit what a reduction can prove, we give it a commitment that it cannot break alone, and a prover that cheats while rarely contradicting itself.

The commitment is ideal. Its $pp$ is uniform on $10w$ bits, and all oracles are drawn afresh for each $pp$. Com and $F$ are random functions with $w$-bit values. A string's commitment $cm$ is its value under Com, and the opening of cell $p$ to $c$ is the tag $F(cm,p,c)$. Only two oracles reach $F$: Check, and Open, which tags the true cells of a given string. The prover $P$ is a deterministic oracle that sends a uniform $cm$ and can tag any value.

The reduction $R$ has unlimited computation, knows the PCP and the probability $a$ that $P$ is accepted, and chooses the challenges. It makes $N$ *calls*, each for one final response of $P$, and handles $M$ oracle messages and outputs in all. It *wins* if it breaks binding under its own $pp$. Unless two responses under that $pp$ clash, it must find equal commitments or guess a tag, which has probability at most $`\xi=2\,\mathbb{E}\min(1,(M+2)^2/2^w)`$. We take $\mathbb{E}M=2^{o(w)}$, so $\xi$ is exponentially small. Even $2^w$ bits of advice, fixed before $pp$, move the winning probability and $\mathbb{E}N$ by only $O(2^{-w})$, which we count in $\xi$: cut the run at $2^{2w}$ messages and presample $2^{6.5w}$ values of $pp$, by Lemma 1 of [Coretti, Dodis, Guo and Steinberger](https://eprint.iacr.org/2017/937).

To prove a bound $(1+\alpha)\varepsilon+CB+\zeta$, with loss $C\ge 1$ and additive error $\zeta$, $R$ must win with probability at least $(a-(1+\alpha)\varepsilon-\zeta)/C$, and so also on average over the oracles. We take $a$ as that average. The exact value for given oracles is a single short number, an average over all $pp$, and so is advice of the kind above. Our PCPs are for the empty language and do not depend on the oracles. An adaptive one can be grafted onto any other PCP, at the larger of the two errors, by a cell that says which to run.

### Hiding the address

The string has $\ell_0$ *key* cells and $\ell_1$ *target* cells. On challenge $\rho$, the verifier reads $q$ keys, computes from them and $\rho$ the address of one target, and accepts if that cell holds $\rho$. A fixed string can satisfy only one challenge for each target. The prover keeps its keys consistent and simply opens the target to $\rho$.

A clash now needs two challenges with the same target, and $R$ cannot compute a target until it has seen all its keys. We lay the keys out on an expander, so that $n$ responses reveal the targets of barely more than $n$ challenges. That leaves $R$ with the birthday problem.

**Theorem 3 (order $\sqrt{\ell}$ calls).** Let $`0<\eta<\frac{1}{2}`$, $\chi=(1-\eta)^{-3}$ and $\ell=\ell_0+\ell_1$, and let $`K\supseteq\mathbb{F}_{\ell_1}`$ be a finite field with $\vert K\vert>2^r$. Choose a cutoff $n_0$, put $m_0=n_0/(1-\eta)+1$, and suppose that

```math
\eta q\log_2\frac{\eta\ell_0}{2.72\,qm_0}\ge r+2.
```

Then some PCP with $q+1$ adaptive queries has $\varepsilon\le\ell_1/2^r$ and, for each $a$, a prover accepted with probability $a$ against which $R$ wins with probability at most

```math
\xi+\frac{\chi}{\ell_1}\,\mathbb{E}\binom{\min(A,n_0)}{2}+\Pr[A>n_0],
```

where $A$ counts the challenges on which $R$ gets an answer. Now let $\ell$ grow, with $\ell_0\approx\eta\ell$, $\eta\to 0$ slowly, and $q=O(r/(\eta\log_2\ell))$ at most $\ell^{0.4}$.

(a) *Strict time.* With at most $N\ge\sqrt{\ell}$ calls, $R$ wins with probability at most $`\xi+(1+o(1))\,a^2N^2/(2\ell)`$. Hence $`\zeta\ge(1-o(1))\,\ell/(2CN^2)-(1+\alpha)\varepsilon-C\xi`$.

(b) *Expected time.* $R$ wins with probability at most $`\xi+(1+o(1))\,a\,\mathbb{E}N\sqrt{2/\ell}`$. For $a\gg\ell_1/2^r$ this improves to $`\xi+e^{-\ell}+(1+o(1))\,a\,\mathbb{E}N/W_0`$, which the run count of Theorem 1(e) meets as $c_0\to 0$, with $\alpha\approx 0.61/c_0$.

(c) *Many forks.* Let $\varepsilon_i$ be this PCP's error at length $`\ell'_i`$, and $`\Lambda=\sum_{i\le k}\sqrt{\ell'_i}`$. Some IOP with $k+1$ rounds and error $\sum_i\varepsilon_i$ has a prover with $a>0.6$ against which $R$ wins with probability at most $`\xi+(2+o(1))\,\mathbb{E}N/\Lambda`$. The same holds with $\Lambda=2^{-g}Q\sqrt{\ell}$ for the PCP under Fiat–Shamir with $g$ bits of proof of work, where the prover makes $2Q$ queries, $Q\ge 2^g$, and $R$ answers them.

*Proof.* The challenges are $2^r$ nonzero elements of $K$. Give each $\rho$ the set $`S_{\rho}`$ of distinct cells among $q$ uniform draws from $[\ell_0]$. The draws of $m\le m_0$ fixed challenges have $\eta qm$ repeats with probability at most $`(2.72\,qm/(\eta\ell_0))^{\eta qm}\le 2^{-(r+2)m}`$. So, for some choice of the sets, any $m\le m_0$ challenges cover $(1-\eta)qm$ cells. The verifier reads the keys $z_u\in K$ for $`u\in S_{\rho}`$, and its target is the trace $`\mathrm{tr}(\rho\sum z_u)\in\mathbb{F}_{\ell_1}`$. The prover draws uniform keys, answers each challenge independently with probability $a$, and is otherwise silent.

Call a challenge *complete* when all its keys have been shown. After $n\le n_0$ answers at most $n/(1-\eta)$ are complete, making at most $\chi\binom{n}{2}$ pairs. Show the keys one at a time. The difference of two targets is the trace of a linear form in the keys, whose coefficients $\rho$, $-\rho'$ and $\rho-\rho'$ are nonzero. So it vanishes with probability $1/\ell_1$ when the pair's last key is shown, a step that the past determines. That gives the general bound.

(a) We have $\mathbb{E}\binom{A}{2}\le\binom{N}{2}a^2$. Put $\binom{n_0}{2}\approx\ell/\eta$, and then $a=\ell/(CN^2)$.

(b) We have $`\mathbb{E}A\le a\,\mathbb{E}N`$. Put $n_0=\sqrt{2\ell_1/\chi}$ and use Markov's inequality.

For the sharper bound take $n_0$ as in (a), and put $n_2=\eta^{-1/4}\sqrt{\ell}$, so that $3n_2\le n_0$. Stop $R$ at $n_2$ answers, which costs $\Pr[A>n_2]\le\mathbb{E}A/n_2$. Except with probability $e^{-\ell}$, $P$ answers far more than $\ell$ challenges. Let $\tau$ be the number of answers when two complete challenges first have equal targets. We let a continuation take over if $R$ stops before that, and compare two bounds on $\min(\tau,2n_2)$.

A key's *hazard* is the number of pairs that it completes, divided by $\ell_1$. Between $n$ and $n/(1-\eta)$ challenges are complete after $n$ answers, so up to $n=n_2$ each hazard is $O(\eta^{1/2})$, and they sum to at most $\chi n^2/(2\ell_1)$. The indicator of "no equal targets yet" divided by $\prod(1-\text{hazard})$ is a submartingale. So for any strategy, and given any past with $\tau>n_1$, for an $n_1$ that we choose last, we have $\Pr[\tau>n]\ge e^{-(1+o(1))n^2/(2\ell)}$ for $n\le n_2$. Summing over $n$ gives $\mathbb{E}\min(\tau,2n_2)\ge(1-\delta)W_0$, where $\delta\to 0$ does not depend on $n_1$.

The continuation asks, each time, for a challenge that $P$ answers and that is not yet complete. Up to $n_0$ answers there is one. It has a key that was never shown, so its target is uniform given the past. Two such targets are equal after $W_0$ answers on average, the mean for birthdays, at length $\ell_1\le\ell$. Let $R$ reach equal targets with probability $p$, given that past. Then $(1-\delta)W_0\le\mathbb{E}A+(1-p)W_0$, and $p\le\mathbb{E}A/W_0+\delta$. Now average over the pasts with $A\ge n_1$, and add the probability of equal targets within $n_1$ answers, at most $\chi n_1\mathbb{E}A/(2\ell_1)$. The total is at most $\mathbb{E}A\,(1/W_0+\delta/n_1+\chi n_1/(2\ell_1))$, and $n_1=\lceil\sqrt{\delta\ell}\rceil$ makes the last two terms $o(1/\sqrt{\ell})$.

(c) In the IOP, string $i$ is this PCP, and a last one-cell string names the round that $V$ tests. Under Fiat–Shamir, a *trial* is one query on a fresh commitment. $P$ makes $Q$ trials, continuing even after a success so that only its final response reveals one, and then $Q$ dummy queries. Each list of challenges so far, a *site*, has its own $cm$ and keys. At a site whose string has length $\ell'$, each challenge (with its $g$ zeros) is marked with probability $\sqrt{\ell'}/\Lambda$, and $P$ opens at its first mark. So $a\ge 1-1/e$.

A clash needs two responses that open the same site. A call can reopen only the deepest opened site on its path, since the challenges above that site are unmarked, and a new challenge there is marked with probability $\sqrt{\ell'}/\Lambda$. Give each such new reopening the weight $1/\sqrt{\ell'}$. The total weight $W$ has mean at most $\mathbb{E}N/\Lambda$, and while $W\le 1$ the pairs at all sites contribute at most $(1+o(1))W^2$. ∎

For (a) to say anything at large $N$, $\varepsilon$ must be tiny, which seems to need many key sets and so many queries. A variant avoids that. Take challenges $(\rho,j)$, with $\rho$ of $\log_2(\ell/\eta^2)$ bits and $j\in[Z]$. The keys and target depend only on $\rho$, and the target must hold $(\rho,j)$. For each $\rho$, with probability $\eta$, the prover answers one hidden $j$. Then $a=\eta/Z$, $\varepsilon\le\eta a$, a call is answered with probability at most $a/(1-\eta)$, and $q=O(1/\eta)$ serves for every $N$.

The explicit expanders of [Guruswami, Umans and Vadhan](https://doi.org/10.1145/1538902.1538904) (stated as Theorem 2 by [Chandran, Ostrovsky and Skeith](https://eprint.iacr.org/2008/429)) can replace the random sets, with $`q=\mathrm{polylog}\,\ell`$ when $\rho$ has $O(\log_2\ell)$ bits. In the original PCP, take $\ell$ superpolynomial, $r=2\log_2\ell$ and $a=1$: binding then survives polynomially many calls. So no black-box finder for all adaptive verifiers has both its time and its loss independent of $\ell$.

### Non-adaptive verifiers, and the price of no loss

For a verifier with $q$ non-adaptive queries, Theorem 2 of [Chiesa et al.](https://eprint.iacr.org/2024/1434) does choose challenges that read the same cell, and it loses a factor $q$ with logarithmically many calls. Part (a) below shows that loss times calls can be forced to order $q$ when challenges are short and $q$ is well below $\ell^{1/3}$. Part (b) returns to adaptive verifiers, and shows that a lossless bound can be forced to pay for long challenges, as Theorem 1(c) does.

**Theorem 4 (order $q$ calls).** (a) Let $q$ divide $\ell$, take $f>0$ with $`f\log_2\frac{2f^2\ell}{2.72\,q^3}\ge r+2`$, and let $2^r\ge 3\vert\Sigma\vert(\ell\ln\vert\Sigma\vert+1)$. Some PCP with $q$ non-adaptive queries has $\varepsilon\le 2/\vert\Sigma\vert$, and a prover with $a=1$ against which $R$ wins with probability at most $`\xi+6f\,\mathbb{E}N/q`$. For $q\le\ell^{1/3-\Omega(1)}$ and $r=O(\log_2\ell)$, $f$ can be a constant.

(b) For each $q\le\ell$, some PCP on $q$ cells with $r=4q\log_2q$ forces $`\mathbb{E}N\ge(\frac{1}{2}-o(1))\,q/C`$ whenever $\alpha$, $\zeta$ and $C\xi$ are at most $2^{-r}$, as $q$ grows.

*Proof.* (a) Each challenge reads one uniform cell in each of $q$ segments. As before, we can arrange that any $m\le q/(2f)$ challenges have fewer than $fm$ repeats. The verifier accepts if the symbols, read modulo $\vert\Sigma\vert$, sum to $\gamma(\rho)$. With the cells fixed, Chernoff's bound and a union over strings give $\varepsilon$ for a random function $\gamma$. The prover opens a uniform string, except at one uniform slot of each challenge, where it lies to fix the sum. Count it as a win for $R$ when such a slot is shared with another call. Until then there is no clash, new cells are uniform given the sum, and the lie is uniform among at least $q/2$ unshared slots. This is so because $m\le q/(2f)$ calls have fewer than $fm\le q/2$ repeats. A repeat meets the new call's lie with probability $1/q$, and that of the cell's first reader with probability at most $2/q$. So these calls share a lie with probability at most $`3f\,\mathbb{E}N/q`$. Add $`\Pr[N>q/(2f)]\le 2f\,\mathbb{E}N/q`$.

(b) Let $b=q^4$, $\rho\in[b]^q$ and $\mu_j=b^{-j}$. Cell $j$ holds a guess at the first $j$ letters of $\rho$. The verifier reads the cells in order and accepts at the first correct guess, a *hit*, so $\varepsilon=\sum_j\mu_j$. The prover $P_0$ opens uniform guesses with distinct first letters, and is silent without a hit. The prover $P_j$ also has a second such guess $v$ at cell $j$, which gains it $\mu_j$. It shows $v$ only on a hit, and its first guess otherwise. For each $pp$, let $P$ be $P_j$ with probability $\mu_q/(\mu_j\sqrt{q})$, and otherwise $P_0$, so that $`a=\varepsilon+\sqrt{q}\,\mu_q`$. The reduction does not know $j$, and has to pay separately at each of the $q$ scales.

The mean number of calls under $P_0$ is at most $`E=(1+o(1))\,\mathbb{E}N`$. There, a hit at $i$ before any higher hit has probability at most $5E\mu_i$: bound each call's hazard until half the prefixes have been tried, and then use Markov's inequality. Until both its guesses are shown, $P_j$ acts as $P_0$ with one of them. If the first guess is shown first, a clash needs a later hit on $v$. If $v$ is shown first, it needs a later hit on the first guess, which is the mirror image, or a hit above $j$, which has probability at most $\sum_{i>j}5E\mu_i\le 6E\mu_j/b$. So $P_j$ clashes with probability at most

```math
6E\mu_j/b+2\Pr_0[v\text{ is hit after cell }j\text{ is shown}],
```

where $v$ is independent of the run with $P_0$ and nearly uniform. Each call therefore tries it with probability $(1+o(1))\mu_j$. Put $n_j=b^{j-1/2}$. Of the first $n_j$ calls, at most $6E\mu_jn_j=6E/q^2$ on average come after cell $j$ is shown. The calls numbered in $`(n_j,n_{j+1}]`$ have some mean $E_j$, with $\sum_jE_j\le E$, and $`\Pr[N>n_{j+1}]\le E\mu_j/q^2`$. Weighting and summing over $j$, $R$ wins with probability at most $\xi+(2+o(1))E\mu_q/\sqrt{q}$. ∎

The bound in (a) is of order $q\log_2\ell/r$, so it is vacuous for independent queries, and for 128 queries at the benchmark it is only 3.6 calls. Its verifier stores data for all $2^r$ challenges. Part (b) needs $w>2r$, to make $\xi$ small enough. For longer challenges it says nothing, and Theorem 1(c) with $\delta=2^{-w}$ is then nearly lossless with $O(w\sqrt{\ell})$ calls, however large $r$ is.

### Other queries and other commitments

**Polynomial queries.** The square root does not extend to polynomial commitments, by a folklore argument that reads special soundness backward. Let binding mean that all opened values fit one polynomial of degree below $\ell$, and let $V$ accept if the value at $\rho\in K$ is $\rho^{\ell}$, so that $\varepsilon\le\ell/\vert K\vert$. The prover answers each challenge with probability $a$, always with the value $\rho^{\ell}$. Any $\ell$ answers fit a polynomial, so $R$ wins with probability at most $\xi+\Pr[A>\ell]$. Loss times mean calls is therefore at least about $\ell+1$, which meets the call count in Theorem 5.1 of [Chiesa, Guan, Wang and Wu](https://eprint.iacr.org/2026/2209). In strict time, taking $a$ just below $\ell/N$ gives $`\zeta\ge(1-o(1))\,\ell/N-C\xi`$ for constant $C$ and $\alpha$, if $\ell\le N\ll\min(\vert K\vert,2^{\sqrt{\ell}})$.

**Merkle trees.** An opening shows a whole lowest node of the tree. Take those nodes as the cells, and Theorem 1 holds with $\ell$ counting them. A node of a binary tree over a $w$-bit hash holds $2w$ bits, so for a string of bits packed 450 to a node, [the 234 bits of Section 6 become 225](../../code/recursion/kilian-rewinds/benchmark_bits.py).

Openings also share upper nodes, and we sketch why these need not help a reduction. In Theorem 3, with $r\le w$, digest a leaf $c$ by encrypting a uniform pad under an ideal cipher keyed by $c$, which only $P$ can invert, and build the upper nodes honestly. A digest is then uniform and independent of $c$, so siblings show nothing of unopened keys. And $P$ can open any leaf to any value without changing a node above it, so upper nodes never clash.

Our lower bounds are for one commitment and PCPs built for the purpose. They say nothing about other commitments, such as the somewhere statistically binding hashes that [Kalai, Vaikuntanathan and Zhang](https://eprint.iacr.org/2021/788) pair with non-signaling PCPs.

## 6. Numbers, open questions and related work

The benchmark of [Chiesa, Guan, Wang and Wu](https://eprint.iacr.org/2026/2209) asks for total error $2^{-40}$ against time $t=2^{60}$, for a PCP with $\varepsilon=2^{-42}$ and $\ell=2^{30}$. It gives a $w$-bit hash the binding errors $B(t)=t^2/2^w$ and $`B^{*}(t)=t/2^{w/2}`$. We [compute](../../code/recursion/kilian-rewinds/benchmark_bits.py) the $w$ that each bound needs. Ours hold for any verifier.

| Hash bits for | From published bounds | Here | Lower bound |
| --- | --- | --- | --- |
| Strict-time soundness, Theorem 1(a) | 308 | 232 | 229.4 |
| The same, for a string of bits | 232 | 231 | |
| Expected-time soundness, Theorem 1(b) | 261 | 234 | 228.1 |
| Lossless, Theorem 1(c), $r=78$ | 261 | 246 | 228.1 |
| Lossless, Theorem 1(c), $r=3{,}840$ | 261 | 257 | 228.1 |
| Expected-time knowledge, Theorem 2(b) | 261 | 240 | 228.1 |

The 308, which includes a factor 4 on time, and the 261 for soundness are from the benchmark's own table. We compute the 232 for bits from the two-run bound of [Huang, Ilango and Ren](https://eprint.iacr.org/2023/528), and the 261 for knowledge from Section 2.3 of [Attema, Klooß, Lai and Yatsyna](https://eprint.iacr.org/2024/2038), which needs a strongly extractable PCP.

The first two rows assume binding in strict time only. With binding in expected time, the third row covers strict-time provers as well. The 232 in the first row takes about $2^{35}$ runs, more than $\ell$, where the 234 takes $2^{16}$ on average.

The bounds behind 234 and 240 multiply the PCP's error by a constant, unlike those behind 261. The extractor behind 240 makes fewer than $12\ell$ reruns on average. The lossless rows use the exact $N_i$ of Theorem 1(c); the rounded $11r\sqrt{\ell}$ would give 251 and 262. The PCP in the last column has $r=78$, and $r=3{,}840$ is enough for 128 independent queries.

The last column uses Theorem 3 with 128 queries, letting the verifier sometimes accept outright to raise $\varepsilon$ to $2^{-42}$. It charges $t$ for each call, and sets aside $\xi$, the reduction's own search, which the binding error already allows for. With a shorter hash, the probability of a clash never exceeds the binding error for the time spent, so the reduction contradicts nothing. More structure gets below this: the benchmark's table has 161 bits with a random oracle, and for 128 non-adaptive queries Theorem 2 of [Chiesa et al.](https://eprint.iacr.org/2024/1434) gives 227, if we take its hidden constant as 1 and count only calls.

All rows are for the interactive protocol. Under Fiat–Shamir, Theorem 1(d) multiplies the reruns by the prover's number of queries. With at most $2^{60}$ queries and no proof of work, the PCP's error must fall to $2^{-102}$ to keep its share, and [the 234 becomes 354](../../code/recursion/kilian-rewinds/benchmark_bits.out). For a strict-time prover, each bit of proof of work takes about two bits off.

[Small experiments](../../code/recursion/kilian-rewinds/README.md) check Lemma 1 exactly and play toy versions of Theorems 3 and 4(a) against a greedy reduction.

### Open questions

- **Short symbols.** The cells of Theorem 3 hold about $r$ bits, so writing them out in bits weakens the lower bound by a factor $\sqrt{r}$. Can that be $\sqrt{\log_2(1/\varepsilon)}$, or less?
- **No loss.** For $r\ge 2\log_2\ell$, the number of calls lies, in order, between $\max(\sqrt{\ell},\min(\ell,r/\log_2r))$ and $\min(r\sqrt{\ell},\ell)$.
- **Many rounds.** In strict time we use $k\sqrt{\ell/(2\zeta)}$ runs for total length $\ell$, with no matching lower bound. In expected time at constant loss, a factor $\log k$ separates Theorems 1(c) and 3(c).
- **The constant.** When the prover chooses $x$, loss times calls lies between $1.25\sqrt{\ell}$ and $2.22\sqrt{\ell}$ for large $\ell$. The latter is the least $\lambda/\sigma(\lambda)$. The finder of Theorem 1(b) proves a bound $`(1+\alpha)\varepsilon+CB^{*}`$ whenever $C\sigma(\lambda d)\ge(1+\alpha)d-\alpha$ for all $d$, and [we compute](../../code/recursion/kilian-rewinds/benchmark_bits.py) that for large $\ell$ this holds at that $\lambda$, about $1.585\sqrt{\ell}$, with $C=1/\sigma(\lambda)$ and $\alpha=\frac{1}{4}$.
- **Non-adaptive verifiers.** Does Theorem 4(a) extend to larger $q$? And does a reduction need the $\ell$ runs of $V$ that Chiesa et al. spend on choosing challenges?

### Related work

[Barak and Goldreich](https://eprint.iacr.org/2001/105) find a collision from two runs of the prover, as do Huang, Ilango and Ren, whose Theorem 5.8, for bits, has $\ell$ in the error instead of the time. [Our page on one rerun](../short-proofs/kilian-bcs-soundness.md) repairs a step in their proof and covers any alphabet, at 233 hash bits against 232 when $t$ includes verification.

[Chiesa, Dall'Agnol, Guan and Spooner](https://eprint.iacr.org/2023/1737), and then [Chiesa et al.](https://eprint.iacr.org/2024/1434), use order $\ell/\zeta$ runs for additive error $\zeta$ in strict time, and ask whether that is tight. For one-round soundness by a black-box reduction with coefficient 1 on $B$, Theorems 1(a) and 3(a) put the answer at $\sqrt{\ell/(2\zeta)}$.

Extraction is different. Chiesa, Guan, Wang and Wu prove barriers for every commitment, against extractors that ignore its internals. In strict polynomial time, for zero-knowledge PCPs, $n$ reruns leave an error above $1/n$ unless the language is in BPP (their Corollary 4.17). In expected polynomial time, under the randomized exponential time hypothesis, a class of PCPs needs $`\ell/\mathrm{polylog}\,\ell`$ reruns on average (their Theorem 4.24 and Corollary 4.25). Their own extractor (Section 2.2.3 and Corollary 6.2) has the outline of our Theorem 2(b): it fills a table from accepted runs, and waits for an accepted run that the table covers. It loses the same factor $1+\alpha$ on $\kappa$ and none on $`B^{*}`$, but charges all its $O(k\ell/\log(1+\alpha))$ reruns to binding. By our Theorem 2, the reduction to binding need not share that cost.

Each target cell of our Theorem 3 acts as the one-cell PCP with which [Chiesa et al.](https://eprint.iacr.org/2024/1434) relate Kilian's protocol to Schnorr's (their Construction 8.8). [Haitner and Makriyannis](https://eprint.iacr.org/2025/1535) prove the counterpart of Theorem 3 for sigma protocols, where in effect there is a single target cell, against reductions that draw their challenges uniformly (their Theorem 1.3). Provers that stay silent or mark challenges also appear in Chiesa, Guan, Wang and Wu and in [Seurin](https://eprint.iacr.org/2012/029). Fiat–Shamir is analyzed for special-sound proofs by [Attema, Fehr, Klooß and Resch](https://eprint.iacr.org/2023/1945), and for functional commitments by [Chiesa, Guan, Knabenhans and Yu](https://eprint.iacr.org/2025/902). The integral for $W_0$ is from [Klamkin and Newman](https://doi.org/10.1016/S0021-9800%2867%2980075-9). Distribution-free testing has birthday lemmas of the same shape as Lemma 1. In Lemmas 2.1 and 2.2 of [Chen, Fei and Patel](https://arxiv.org/abs/2404.11103), the first implicit in the work of Dolev and Ron, a sample contains an edge of a graph once its size is a constant times the square root of the number of vertices, divided by the least weight of a vertex cover.

For quantum provers, [collapsing hashes suffice](../quantum-proofs/quantum-kilian-rewinding.md) for the interactive protocol over Merkle trees, in linearly many runs. The bounds here change no size in [our ledger theorem with no oracle in circuits](../systems/ledger-theorem-no-oracle.md), whose digests are commitments to a single cell and whose reduction must extract witnesses to use against the same hash.
