# Soundness of Kilian's protocol and interactive BCS from one rerun

In Kilian's protocol, a prover commits to a long proof string, receives a random challenge, and opens the few positions that the verifier wants to read. *Interactive BCS*, named for [Ben-Sasson, Chiesa and Spooner](https://eprint.iacr.org/2016/116), does the same with several strings over several rounds. This is the interactive core of a [hash-based proof](../../06-short-proofs.md). How sound is it if all we know of the commitment is *position binding*, that it is hard to open one position to two different symbols?

The usual analysis reruns the prover on fresh challenges until it has pieced a string together, so the number of reruns grows with the string's length $\ell$. But soundness needs only that the string exists. We define it without ever computing it, and rerun the prover once. Against classical provers, committing to a single string then adds at most $`\sqrt{\ell\,\epsilon_{VC}}`$ to the soundness error, where $`\epsilon_{VC}`$ is the probability of breaking position binding in the time of two runs.

[Huang, Ilango and Ren](https://eprint.iacr.org/2023/528) give a bound of this shape for one string of bits in a Merkle tree. Here it covers any alphabet, any vector commitment and, with a further factor $\sqrt{r}$, any number $r$ of rounds.

## The idea

Stop a malicious prover just after it has committed. At each position, write down the symbol that it is most likely to show there in an accepted run. We call the resulting string the *plurality table*. The table is fixed before the challenge is drawn, so a prover that answers from it can do no better than one that had sent the whole string in the clear. To gain anything, it has to deviate from its own table.

A prover that often deviates will contradict itself. Suppose that at some position it gives the accepted answers 0, 1 and 2 in 40%, 20% and 10% of its runs. In the other runs it is rejected or leaves the position closed. The table holds 0, and 30% of runs deviate there. If one run answers 1, a second run contradicts it 50% of the time, and if it answers 2, then 60% of the time. Neither figure can fall below the 30% that deviate, because no answer is more popular than the table's. And two accepted runs that contradict each other break position binding.

So a position at which the prover deviates with probability $d$ yields a contradiction with probability at least $d^2$. That guarantee is weakest when the deviations are spread thinly. If the prover deviates with probability $\delta/\ell$ at each of $\ell$ positions, and never at two in one run, these squares add up to $\delta^2/\ell$. Solving $`\delta^2/\ell\le\epsilon_{VC}`$ for $\delta$ gives the square root.

## The theorem

**The proof system.** In an $r$-round public-coin *interactive oracle proof* (IOP), round $j$ has the prover send a string $\Pi_j\in\Sigma^{\ell_j}$ over a finite alphabet $\Sigma$, and the verifier reply with a uniform challenge $\rho_j$. Afterwards a deterministic algorithm $V^{\Pi_1,\ldots,\Pi_r}(x;\rho_1,\ldots,\rho_r)$ queries the strings and decides whether to accept that $x$ is in the language $L$. Its queries may be *adaptive*, each depending on the earlier answers. The total length is $\ell=\sum_j\ell_j$.

The IOP has *statistical soundness error* $`\epsilon_{IOP}`$ if, for $x\notin L$, every unbounded, randomized prover is accepted with probability at most $`\epsilon_{IOP}`$. A *probabilistically checkable proof* (PCP) is the case $r=1$, and we write $`\epsilon_{PCP}`$ for its error.

**The commitment.** A vector commitment has parameters $pp\gets\mathsf{Gen}$ and a deterministic algorithm $\mathsf{Check}(pp,cm,Q,a,pf)$. Here $cm$ is a commitment, $Q$ a set of positions, $a:Q\to\Sigma$ the symbols claimed for them and $pf$ an opening proof. An adversary given $pp$ wins if it outputs one $cm$ and two openings $(Q,a,pf)$ and $(Q',a',pf')$, both passing $\mathsf{Check}$, with $a(i)\ne a'(i)$ for some $i\in Q\cap Q'$. The *binding error* $`\epsilon_{VC}(T)`$ bounds the probability of winning in strict time $T$, for every vector length that the protocol uses. *Strict* time bounds every run, where *expected* time bounds only the average.

**The argument.** Once $pp$ is drawn, the prover sends a commitment $cm_j$ in each round $j$ and receives $\rho_j$. At the end it sends an opening $(Q_j,a_j,pf_j)$ for every $j$. The verifier accepts if every $\mathsf{Check}(pp,cm_j,Q_j,a_j,pf_j)$ passes, every query of $V$ to string $j$ lies in $`Q_j\subseteq\{1,\ldots,\ell_j\}`$, and $V$ accepts when answered by the $a_j$. This is interactive BCS, and $r=1$ is Kilian's protocol.

Let $t_V$ be this verifier's time, including sampling the challenges and reading the prover's messages. For a fixed $x\notin L$, let $`\epsilon_{ARG}(t)`$ be the largest probability with which a classical prover of total strict time $t$ is accepted.

**Theorem (soundness from one rerun).** Take a PCP of length $\ell$ and statistical soundness error $`\epsilon_{PCP}`$, whose verifier may be adaptive, and a vector commitment with binding error $`\epsilon_{VC}`$. Then Kilian's protocol has

```math
\epsilon_{ARG}(t)\le\epsilon_{PCP}+\sqrt{\ell\,\epsilon_{VC}(2t+2t_V)}.
```

For an $r$-round public-coin IOP of total length $\ell$ and statistical soundness error $`\epsilon_{IOP}`$, interactive BCS has

```math
\epsilon_{ARG}(t)\le\epsilon_{IOP}+\sqrt{r\ell\,\epsilon_{VC}(2t+2t_V)}.
```

## The proof

Fix a prover $P$, and write $\omega$ for its randomness. The state $`s_j=(pp,\omega,\rho_1,\ldots,\rho_{j-1})`$ determines the commitment $cm_j$. A *continuation* of $s_j$ draws fresh $\rho_j,\ldots,\rho_r$ and runs $P$ to the end.

Each state has its own plurality table. Fix $j$ and $s=s_j$. For a position $i$ and a symbol $\sigma$, let $`p_{i,\sigma}`$ be the probability that a continuation is accepted with $i\in Q_j$ and $a_j(i)=\sigma$, and put $`p_i=\sum_{\sigma}p_{i,\sigma}`$. The table's entry $\Pi_j^s(i)$ is the first symbol that maximizes $`p_{i,\sigma}`$.

A run *deviates at* $(j,i)$ if it is accepted, $i\in Q_j$ and $a_j(i)\ne\Pi_j^s(i)$. Given $s$, this has probability $`d_i=p_i-\max_{\sigma}p_{i,\sigma}`$. Let $D_j$ be the event that the run deviates at $(j,i)$ for some $i$.

**Lemma 1 (runs that follow the tables).** $`\Pr[\text{accept and no }D_j\text{ occurs}]\le\epsilon_{IOP}`$.

*Proof.* Let an unbounded IOP prover sample $pp$ and $\omega$, and send the table $\Pi_j^{s_j}$ in round $j$. That table depends on no challenge from round $j$ onward, so this is a legitimate prover, and $(pp,\omega,\rho_1,\ldots,\rho_r)$ is distributed as in the argument. If the run is accepted and no $D_j$ occurs, then $a_j$ agrees with $\Pi_j^{s_j}$ on $Q_j$ for every $j$. By induction on the queries, $V$ makes the same queries to the tables and receives the same answers as in that run, so it accepts. ∎

**Lemma 2 (runs that deviate).** $`\Pr[D_j]\le\sqrt{\ell_j\,\epsilon_{VC}(2t+2t_V)}`$.

*Proof.* The adversary $B_j(pp)$ runs $P$ once with fresh $\omega,\rho_1,\ldots,\rho_r$, and then again with the same $s_j$ and fresh $`\rho'_j,\ldots,\rho'_r`$. It outputs $cm_j$ and the two openings for round $j$. Its time is at most $2t+2t_V$. Given $s=s_j$, the two continuations are independent and identically distributed.

A run may deviate at several positions, so we count it only at the first. Let $E_i$ be the event that $i$ is the smallest position at which the first run deviates in round $j$, and put $e_i=\Pr[E_i\mid s]$. The $E_i$ are disjoint, their union is $D_j$, and $e_i\le d_i$.

Fix any first run in $E_i$, and let $\sigma=a_j(i)$ be its answer. The second run is accepted and opens $i$ to a symbol other than $\sigma$ with probability $`p_i-p_{i,\sigma}\ge d_i\ge e_i`$, and then $B_j$ wins. By disjointness and Cauchy–Schwarz,

```math
\Pr[B_j\text{ wins}\mid s]\ge\sum_{i=1}^{\ell_j}e_i^2\ge\frac{1}{\ell_j}\Big(\sum_ie_i\Big)^2=\frac{\Pr[D_j\mid s]^2}{\ell_j}.
```

Averaging over $s$ with Jensen's inequality gives $`\epsilon_{VC}(2t+2t_V)\ge\Pr[D_j]^2/\ell_j`$. ∎

*Proof of the theorem.* A union bound and the two lemmas give

```math
\epsilon_{ARG}(t)\le\epsilon_{IOP}+\sum_{j=1}^r\sqrt{\ell_j\,\epsilon_{VC}(2t+2t_V)},
```

and $\sum_j\sqrt{\ell_j}\le\sqrt{r\ell}$ by Cauchy–Schwarz. Setting $r=1$ gives the bound for Kilian's protocol. ∎

The same proof works for circuits of size $t$. It also works if the prover chooses $x$ after seeing $pp$, with $`\epsilon_{IOP}`$ the maximum over the allowed $x\notin L$. In that case $(pp,\omega)$ determines $x$, so we apply Lemma 1 to each $(pp,\omega)$ that gives $x\notin L$. Lemma 2 never uses that $x\notin L$.

The theorem is for one session. A prover of total time $t$ that tries $K$ sessions under one $pp$, all on false statements, is accepted in some session with probability at most $`K\epsilon_{IOP}+\sqrt{Kr\ell\,\epsilon_{VC}(2t+2Kt_V)}`$. To see this, count a session as accepted only if it is the first to be. Lemma 1 then gives $`\epsilon_{IOP}`$ for each session. Let $B_j$ run all the sessions and rerun from round $j$ of the first one accepted. Its wins for different sessions are disjoint, so Cauchy–Schwarz puts $K$ under the root.

The [Lean development](../../lean/short-proofs/kilian-bcs-soundness) checks the bound on deviations (`ForkRerunSoundness.plur`), the theorem for one round (`ForkRerunSoundness.kilian`) and the sum over rounds displayed above (`ForkRerunSoundness.ibcs`). It uses finite distributions and does not model time, so the binding error appears as the probability that two runs give conflicting valid openings.

## What it means for the length of a hash

[Chiesa et al.](https://eprint.iacr.org/2024/1434) analyze Kilian's protocol by piecing the string together. For any $\epsilon>0$, their Theorem 1 bounds the soundness error by $`\epsilon_{PCP}+\epsilon_{VC}(O(\ell t/\epsilon))+\epsilon`$. There $\ell$ multiplies the adversary's time, whereas in our bound it multiplies the probability of success.

That matters for a hash, because the probability of finding a collision grows with the square of the time. Take $`\epsilon_{VC}(T)=T^2/2^{\lambda}`$, as for an ideal hash with $\lambda$ bits of output, assume $t_V\le t$, and ask that the commitment add an error of about $\epsilon$. Their bound needs

```math
\lambda=2\log_2t+2\log_2\ell+3\log_2(1/\epsilon)+O(1).
```

Ours needs $\ell(4t)^2/2^{\lambda}\le\epsilon^2$, for which it suffices to take

```math
\lambda=2\log_2t+\log_2\ell+2\log_2(1/\epsilon)+4.
```

This is about $\log_2\ell+\log_2(1/\epsilon)$ bits fewer, for the same protocol. The gain depends on how the binding error grows with time. For $`\epsilon_{VC}(T)=T/2^{\lambda}`$, both bounds add $\sqrt{\ell t/2^{\lambda}}$ up to constants, and for a binding error independent of time theirs is better. In the linear case, Theorem 1(a) of [our analysis with many reruns](../recursion/kilian-rewinds.md) adds only order $\ell^{1/3}(t/2^{\lambda})^{2/3}$ once $2^{\lambda}/t\gg\sqrt{\ell}$.

[Chiesa, Guan, Wang and Wu](https://eprint.iacr.org/2026/2209) start from the stronger assumption of binding in expected time, and cover expected-time provers too. Their reduction makes at most $\ell+1$ runs on average and loses no probability. But a square root enters through the assumption: an ideal hash's binding error in expected time $T$ is $T/2^{\lambda/2}$, the square root of its error in strict time.

They compare analyses at a benchmark with $t=2^{60}$, $\ell=2^{30}$, $`\epsilon_{PCP}=2^{-42}`$ and a total error of $2^{-40}$, which leaves $\epsilon=2^{-40.42}$ for the commitment. Here are their three figures, with the one that [we compute](../../code/short-proofs/kilian-bcs-soundness/hash_bits.py) from our theorem.

| Analysis | Assumption | Added error | $\lambda$ |
|-|-|-|-|
| Chiesa et al., Theorem 1 | Binding in strict time | $O(\ell^{2/3}(t^2/2^{\lambda})^{1/3})$ | 308 |
| Chiesa, Guan, Wang and Wu, Theorem 2 | Binding in expected time | $(\ell+1)t/2^{\lambda/2}$ | 261 |
| One rerun | Binding in strict time | $`4\sqrt{\ell}\,t/2^{\lambda/2}`$ | 235 |
| No rerun | A random oracle | $t^2/2^{\lambda}$ | 161 |

If $t$ is taken to include verification, our 235 becomes 233. Counted that way, the bound of Huang, Ilango and Ren gives 232 for strings of bits, and [our analysis with many reruns](../recursion/kilian-rewinds.md) gives 232 for any alphabet.

These figures are for one round. The first bound for interactive BCS, Theorem 2 of [Chiesa, Dall'Agnol, Guan and Spooner](https://eprint.iacr.org/2023/1737), is $`\epsilon_{IOP}+\epsilon_{VC}(O(r\ell t/\epsilon))+\epsilon`$. At the same total length $\ell$, going to $r$ rounds costs $2\log_2r$ bits under that bound and at most $\log_2r$ under ours, while the 261 does not depend on $r$.

## Where it stops

The tables are sent only by the unbounded prover of Lemma 1, and nothing efficient ever computes them. That is why the IOP's soundness must be statistical, which leaves out computationally sound PCPs. It is also why we get no extractor, and so no support for [recursion](../../07-recursion.md). Chiesa, Guan, Wang and Wu prove a barrier to rewinding in strict time, but it concerns extractors, so it does not apply here.

Those authors ask whether soundness can be proved at a rewinding cost independent of $\ell$ (their Section 1.1.2). One rerun is such a cost, but $\ell$ has only moved into the error. Section 5 of [the analysis with many reruns](../recursion/kilian-rewinds.md) shows, for one ideal commitment, that a classical black-box reduction covering all adaptive verifiers must pay for $\ell$ in one place or the other.

The theorem covers the interactive protocol, without Fiat–Shamir, against classical provers of strict time. For bounds from binding in expected time, see the analysis with many reruns. Quantum provers, whose state is disturbed by a run, need [another kind of rewinding](../quantum-proofs/quantum-kilian-rewinding.md).

## Related work

Theorem 5.8 of Huang, Ilango and Ren is the closest result. It uses the same table and the same two runs, and for bits it has $\ell/2$ in place of our $\ell$. Its proof adds up the probabilities of a conflict at each position, although one pair of runs can conflict at several. Counting first deviations, as in Lemma 2, repairs that step with $\ell$. To keep their $\ell/2$, choose the table one position at a time, counting only the runs that agree with it so far. A conflicting pair is then counted at no later position, since one of its runs has left the table.

Beside their strict-time bound, [Chiesa et al.](https://eprint.iacr.org/2024/1434) give an expected-time analysis of their own (Section 2.3), which also uses an uncomputed string of most frequent answers. For non-adaptive verifiers with $q$ queries and the ideal expected-time binding error, their Theorem 2 adds $O(q\log(q/\epsilon)(t+\ell t_V))/2^{\lambda/2}+\epsilon$. That can beat our theorem when $\ell t_V\le t$ and $q\log(q/\epsilon)\ll\sqrt{\ell}$.

[Barak and Goldreich](https://eprint.iacr.org/2001/105) already find a collision from two runs, in their Section 3.4. Their PCP is non-adaptive and *reverse-samplable*: one can efficiently sample a challenge that queries a chosen position, and so aim both runs at the same place. If that challenge is uniform among those that query the position, the argument of Lemma 2 removes $\ell$ altogether. Let $V$ make $q$ distinct queries, let $\pi_i$ be the probability that it queries position $i$, divided by $q$, and count only deviations at queried positions. Take the table's entry at $i$, and the probability $d'_i$ of deviating there, over challenges conditioned on querying $i$. An adversary that picks $i$ among the first run's queries, and aims the second run at it, wins with probability at least $`\sum_i\pi_id_i'^2\ge(\sum_i\pi_id'_i)^2`$. A run deviates with probability at most $`q\sum_i\pi_id'_i`$, so the added error is $`q\sqrt{\epsilon_{VC}}`$, with the reverse sampling counted in the time.

Without a reverse sampler we can aim by rejection, as Chiesa et al. do in their Section 2.3. Draw up to $N$ challenges, computing only $V$'s queries, until one queries $i$. This succeeds with probability at least $Nq\pi_i/(1+Nq\pi_i)$, and Cauchy–Schwarz with $\sum_i(1+Nq\pi_i)/N=q+\ell/N$ gives the added error $`\sqrt{q(q+\ell/N)\,\epsilon_{VC}(2t+(N+2)t_V)}`$. It holds for every non-adaptive verifier with $q$ queries in all, over any number of rounds. One adversary serves every round, rerunning from the round of the position it picked, so there is no factor $r$. Each $\pi_i$ is then conditioned on the challenges before that round, and Cauchy–Schwarz runs over those too. Lean checks this form (`ForkRerunSoundness.ibcsRobust`).

With $N=\ell/q$ and an ideal hash, the added error is $O(q(t+t_V)+\ell t_V)/2^{\lambda/2}$, which for provers of strict time improves on Theorem 2 of Chiesa et al. At the benchmark above, with $q=128$ and $t_V\le 2^{30}$, [we compute](../../code/short-proofs/kilian-bcs-soundness/hash_bits.py) $\lambda=218$, where our theorem gives 233.

For $\ell=1$ our argument is that of the reset lemma of [Bellare and Palacio](https://doi.org/10.1007/3-540-45708-9_11) (CRYPTO 2002), with its familiar square root. Theorem 3 of [Chiesa et al.](https://eprint.iacr.org/2024/1434) explains why that root is hard to remove: a general bound from strict-time binding that avoided it would also give a tighter strict-time security proof for Schnorr identification.
