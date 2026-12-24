# Refinements of blind-log extraction: better reads, pointers first and hiding

In [blind logs](blind-log-rewinding.md), which we call the main page, the witnesses of recursive proofs are extracted, at any depth, from a public log. Each proof logs one random evaluation $a\Omega a'$ of its witness matrix $\Omega$. The extractor replays the run with the point $(a,a')$ moved along a line, lets the logged values vote on one coefficient, and assembles $\Omega$ from many such lines.

Here we prove the refinements that Section 4 of that page states. Two better ways to read a witness each raise the bound on extraction, at error $2^{-20}$, from 82 to 99 bits (S1). Reading the pointers from parents to children before the witnesses raises it, at error 1/2, from 114.8 to [118.7 bits](../../code/recursion/blind-log-rewinding/bits/uniform_directions.py) (S2). And a prover that is never cloned can hide which witnesses it used, even from whoever makes its challenges, if the proof that it hands on is zero knowledge (S3). That last property is an assumption.

Attackers are classical, except in the remark after the proof of Theorem 3. The figures are for ideal oracles and, unless we say otherwise, the main page's running parameters, with its merge proof (Theorem 4), which combines proofs into one, and its final proof (Proposition 3), which cannot be merged again. [Two scripts](../../code/recursion/blind-log-rewinding-pointers) go with this page.

The notation, Sections 1 to 10, Lemmas 1 to 6 and 8, Theorems 1, 4 and 5 and property (D) are the main page's. In brief, a *site* is one prover's place in the oracle query that gives it a challenge, and a *draw* is one replay from there. A run or draw is *true* if it logs the right evaluation of the committed witness $`\Omega^{*}`$. Lemma 5 bounds (a) the draws on a line, (b) the probability that lies *flood* it with more than $\nu$ values, and (c) the probability that it otherwise fails or errs.

## S1. Two better reads (Propositions 1 and 2)

**Skipping flooded lines.** The Read of Section 3 needs a result on every one of its $n_0$ lines, so flooding any one defeats it. With uniform directions no line is essential: stage $x$ can try $l_x$ lines, and any $k_x$ independent results will do. Lemma 5(b), which concerns flooding, contributes a term $E$ for each line. Proposition 1 says that this shrinks the term $n_0E$ of Theorem 1 to $13E$. Section 4.1 gives the exact reads and constants.

*Proof of Proposition 1.* A direction is independent of the run and of earlier lines, so Lemma 5 applies if it is nonzero, and (a) also bounds the draws on a skipped line. It is zero with probability at most $1/|K|$. Each result is a linear form in the stage's unknowns. The forms kept so far lie in a hyperplane that is fixed before the next direction is drawn. The next form has degree at most 2 in that direction, so it falls in the hyperplane with probability at most $2/|K|$. Add both terms to (c). $Z_1$, the term of the bound that covers (c), has room for them, since $(\nu+11)^2\ge\nu^2+121$.

Otherwise a stage fails only if more than $l_x-k_x$ of its lines are flooded. By Markov's inequality, that is at most $l_x/(l_x-k_x+1)$ times as likely as a flood on one line. The three factors are below 2, 2 and 9. ∎

**Waiting for more votes.** We can also let the lies come, without limit, and wait until $g$ votes agree. Picture each lie as a point in a plane, with its *spot*, or position on the line, on one axis and its error on the other. Lies vote alike when they fall on a straight line that crosses zero at the real run's spot, which the attacker cannot see. Any two points are collinear, so at $g=2$ each pair of lies can be a new guess at that spot. At larger $g$ a guess takes $g$ collinear lies, at spots that the attacker does not choose. Proposition 2 says that the term $n_0E$ then disappears, and $\hat{Z}$, which bounds this read's failed or wrong results, replaces $Z$.

*Proof of Proposition 2.* We replace Lemma 5. As there, the read starts from a true run, and its draws and failures count as 0 on other runs. On a fixed line of Read, let a draw be true with probability $\vartheta>0$ and have $\psi$ false values on average. Cut the ideal read at $D_0$, the wait for $g$ true draws. By Lemma 3 with $`j^{*}=g`$, this costs at most $g$ draws on average. The read has ended by then, unless two of the spots of these draws and the run coincide, which has probability at most $\binom{g+1}{2}/|K|$, by the cancellation in the proof of Lemma 5(c).

It remains to bound wrong results, so let $\psi>0$. Plot a false value at spot $\eta$, in the fixed coordinate of Lemma 4, as the point $(\eta^{\iota},\omega')$, where $\omega'\ne 0$ is its error. A point's *mass*, the probability that a draw shows it, is at most $1/|K|$. If the run is at spot $\eta_0$, the votes that are off by $\sigma\ne 0$ come from the straight line $\lambda$ given by $\omega'=\sigma(\eta^{\iota}+\eta_0^{\iota})$. Let $`\mu_{\lambda}`$ be its mass, and call it *heavy* if $`\mu_{\lambda}\ge\bar{\mu}=\sqrt{2\psi/|K|}`$.

At most $2\psi/\bar{\mu}$ straight lines are heavy. To see this, let $m$ be their number, let $d$ count those through a point, and let $\Sigma\ge m\bar{\mu}$ be the sum of $d$ times the mass. Two straight lines share at most one point, so the sum of $d(d-1)$ times the mass is at most $m^2/|K|$. By the Cauchy–Schwarz inequality, $\Sigma^2\le\psi\Sigma+\psi m^2/|K|$. If $m\bar{\mu}\ge\psi$, the same holds with $m\bar{\mu}$ for $\Sigma$, and since $\psi/|K|=\bar{\mu}^2/2$ it gives $m\bar{\mu}\le 2\psi$. Each heavy line determines $\eta_0$, so the run is at such a spot with probability at most $2\psi/(\bar{\mu}|K|)=\bar{\mu}$.

For any other $\lambda$, count the $g$-tuples of draws, up to $D_0$, that show distinct points of $\lambda$. Of the $x$ other draws before a tuple's last, fewer than $g$ are true. That event is independent of the tuple, and

```math
\sum_x\binom{x+g-1}{g-1}\Pr[\mathrm{Bin}(x,\vartheta)<g]=\binom{2g-1}{g}\vartheta^{-g}.
```

So the mean count is at most $`\binom{2g-1}{g}\vartheta^{-g}\bar{\mu}^{g-2}\mu_{\lambda}^{(2)}`$, where $`\mu_{\lambda}^{(2)}`$ is the mass of ordered pairs of distinct points of $\lambda$, and $`\sum_{\lambda}\mu_{\lambda}^{(2)}\le\psi^2`$. The draws are independent of the run, which is at $\lambda$'s spot with probability $1/|K|$. These $\lambda$ therefore give a wrong result with probability at most $\frac{1}{2}\binom{2g-1}{g}\psi(\bar{\mu}/\vartheta)^g$. The run must be true, so $\vartheta$ is a bound too, and the smaller of the two is at most $c_g\psi^{\alpha}|K|^{\alpha-1}$.

Sum the three kinds of failure over lines and sites, using Hölder's inequality, Lemma 2 and $\sum\Pr[s]\psi\le N$. This gives the three terms of $\hat{Z}$. In the proof of Theorem 1, call a label spoiled if it has such a failure. In a label that is neither spoiled nor caught, Ext draws no more than the waits $D_0$, and its limit bounds the rest. ∎

At error $2^{-20}$, more votes do about as well as uniform directions, or better. The table gives bits over $2^{32}$ blocks, with 30 grinding bits and, in parentheses, with 24. [One script](../../code/recursion/blind-log-rewinding-pointers/more_votes.py) computes the last column, and [the main page's scripts](../../code/recursion/blind-log-rewinding/bits) the other two. The last row rests on the proof sketch of Theorem 5, and uses labels, $n=128$, 19,200 steps per block and 56-byte hash values.

| Bound | Original read | Uniform directions | More votes |
|-|-|-|-|
| Extraction, at the running parameters | 82.0 (76.0) | 99.2 (96.1) | 99.9 (97.9) at $g=4$ |
| The same, with only one label | 82.0 (76.0) | 95.6 (92.5) | 95.5 (92.5) at $g=3$ |
| Supply integrity (Section 9) | 76.4 (70.4) | 97.2 (91.8) | 99.7 (96.6) at $g=4$ |

The difference is larger at low work. At the running parameters and $2^{68.2}$ queries, the honest grinding of the whole chain, the same scripts give an error of $2^{-31}$ with uniform directions. With $g=8$ it is $2^{-50}$, close to the final proof's own error $\kappa$.

The number $g$ is the extractor's choice, so at error 1/2 we can take $g=2$ and keep the figures of Theorem 1. This read stores votes without bound, and its mean time grows by a factor of $g/2$. Whether it combines with Theorem 2 is open.

## S2. Pointers first (Theorem 2)

The collision finder of Lemma 6 compares a proof in the real run with proofs at the same site in replays, its *probes*. To get at that one proof, it runs the whole extractor Ext on the probe. So the bound multiplies the number of logged steps by the lines per witness, about 25,000.

Yet a probe needs only one witness, that of the proof's parent. A blind log does not say which step is the parent, so we let each witness keep its children's places and pointers in at most two fixed *tied entries*. A probe can then *walk* the graph at 16 lines per proof, find the parent, and read that witness alone in full.

The full read must stay affordable even where a prover has lied. For this the walk doubles as a stopwatch: its draws show how long true values take to arrive, and we cut off the full read at $L$ times as many. This needs true values to arrive at about the same rate on all lines of a stage, which uniform directions ensure.

**Lemma 7 (lines are alike).** Fix a site and a stage of Read. Let $\vartheta$ be the probability that a run through the site is true, given $`a'_0`$ in stage 1, $a_0$ in stage 2 and nothing in stage 3. Let $\vartheta_1$ be that probability on the line through the run's point in a uniform direction. The probability that the run is true and $|\vartheta_1-\vartheta|>\vartheta/10$ is at most $110/|K|$.

*Proof.* Over the choice of point and direction, the $|K|$ points of the line are pairwise independent. So $\vartheta_1$ has mean $\vartheta$ and variance at most $\vartheta/|K|$. Given the line, the run is true with probability $\vartheta_1$, and if $|\vartheta_1-\vartheta|>\vartheta/10$ then $\vartheta_1\le 110(\vartheta_1-\vartheta)^2/\vartheta$. Take the mean. ∎

*Proof of Theorem 2.* The constants are those of Section 4.2. In the analysis and in the finder, we replace Ext by one walk per label, limited to $B'=1/(2y')$ draws.

*The walk.* It takes items in the order of Ext. At a fresh item with a child, it takes the logged value $`w_{\gamma}[j]`$ as $\omega_0$ and reads two tied entries, or the only one twice. To read an entry, it writes each of the two unit vectors that select it as $v+(\mathbf{e}-v)$, with its own uniform $v$. That takes $2+2+4$ lines, so the item has $g_x$ lines in stage $x$. The walk queues the children that the tied entries name. It stops at a blank, at a $j_c$ that is not a place, or at a line with no result.

Each such item also has one *full read*, by the Read of Proposition 1, with each stage cut at $L$ times the walk's draws in that stage at that item.

A top is *opened* if its body shows V's values. Any other item is opened if its body, as given by the full read of its first parent, passes Check on V's values and agrees with the tied entry. The entries at sites, the candidates and $`\Omega^{*}`$ of Section 3 now come from opened items. As before, a body that passes Check but differs from V's lists is an immediate collision.

*Misses.* At a site where the run is true, consider the ideal walk and the ideal full read, as in Lemma 5. The candidate's pointers fix which tied entries are read. The site has a *miss* if either read fails, if one of their lines meets (c) or the event of Lemma 7, or if the cut interrupts the full read.

To bound the last case, exclude the others. The walk's draws $D_1$ in stage $x$ are then the waits for two true draws on each of $g_x$ lines, at a rate of at most $1.1\vartheta$. The draws $D_2$ that the full stage needs are independent of them, and are dominated by the wait for $2l_x$ successes at rate $0.9\vartheta$. So

```math
\Pr[D_1<\zeta]\le\frac{(1.1\vartheta\zeta)^{2g_x}}{(2g_x)!},\qquad\mathbb{E}\big[D_2^{2g_x}\big]\le\frac{(2l_x+2g_x-1)!}{(2l_x-1)!\,(0.9\vartheta)^{2g_x}}.
```

At $\zeta=D_2/L$ the unknown $\vartheta$ cancels, and the three stages sum to $o$. A run is true at no more than $N$ sites. $Z_1$ covers (c) and Lemma 7, and floods cost $16E$ in the walk and $13E$ in the full read. So the expected number of labels with a miss is $m'\le Z_1+(16+13)E+No$.

*Induction.* In a label that is not caught and has no miss, every walked item is opened. For a top, anything else is an immediate collision. Any other item has an opened first parent, by induction. By step 1 in the proof of Theorem 1, the parent's value is true, and its $`\Omega^{*}`$ is valid for the pointers that the walk used. With no miss the full read returns $`\Omega^{*}`$, so the item's body passes Check and agrees with the tied entry. It shows V's values, as the label is not caught.

Every line of such a walk is therefore ideal. So these walks reach the limit with total probability at most $X_2/B'=2y'X_2$. With $\pi$ the expected number of caught labels, all the walks together make $\bar{D}'\le X_2+(\pi+m')B'$ draws on average.

*The finder.* It works as in Lemma 6. In the main run it makes all the full reads and tests their child bodies, even where the walk stopped. Because of the cut, these take at most $L\bar{D}'$ draws on average, whether items lie or not.

A probe runs the walk only if it holds the site. It makes one full read, and only if the cohort that its walk names for the item passes through the site; for a column, that cohort's last challenge must also name the wanted position. A full read serves at most $\bar{c}$ items. So a walk is charged at most $(r+t)N_1$ times, as Ext was, but a full read only $(r+t)\bar{c}$ times. Hence $\pi\le\epsilon+y'\bar{D}'$, which gives $\pi\le 2\epsilon+2y'X_2+m'$.

*Back to Ext.* If no label is caught, has a miss or reaches its limit, Ext meets the same first proof of each item as the walk does, and all its reads are ideal. They go wrong with probability at most $Z_1+13E$. The losses so far add up to

```math
\pi+m'+2y'X_2+Z_1+13E\le 2\epsilon+4y'X_2+3Z_1+71E+2No=\epsilon^{*}.
```

Ideal reads take at most $X_1$ draws on average, so they reach Ext's limit of $X_1/\delta$ with probability at most $\delta$, and Ext makes at most $`X_1(1+\epsilon^{*}/\delta)`$ draws on average. In a good run, the only other way to fail is at a later or simulated proof of an item, and then Ext has itself found a collision, in time $T(1+X_1/\delta)$. ∎

At the running parameters the gain is at large errors. The term $2No$ does not fall with $T$, and at $L=2^{18}$ it is $2^{-27.1}$. So at $2^{68.2}$ queries [we compute](../../code/recursion/blind-log-rewinding/bits/uniform_directions.py) an error of $2^{-26}$, against $2^{-31}$ for Proposition 1. Taking $L=2^{19}$ lowers that error to $2^{-29}$ and keeps the 118.7 bits at error 1/2. The script finds those bits at $\delta=2^{-12.9}$, where the bound on the mean time of Ext is $2^{239}$. At $\delta=2^{-5}$ that bound is $2^{231}$, for 118.6 bits.

## S3. Hiding (Theorem 3)

A prover shows three things: the hashes that it posts in each round, its logged evaluations $\omega$, and the proof that it hands on. We salt the posts and mask the evaluations. Then we hand on only a *wrap*, a zero-knowledge proof that the last proof verifies. The *inner* proofs beneath it never leave the prover, so they need not be zero knowledge.

**The game.** Fix the hash $h$, with 512 output bits. Then draw a public Hankel matrix $\mathsf{A}$ and vector $\mathsf{b}$ uniformly over $\mathrm{GF}(2^{16})$; deriving them from a hash would be a heuristic. The challenge oracle $G$ may be any function, even one that depends on them. The attacker makes all the *ticks*, the queries that give provers their challenges.

A *release* is a graph of inner proofs and a one-slot wrap of the last of them. The wrap has the same ports $z$ as that proof, and uses the least pointer to its cohort. A release may also be one childless proof, treated as a wrap. Its *leak* is $z$, the wrap's pointer, and the type, ticks, class and place of each proof.

The attacker describes pairs of releases with equal leaks, giving each step's ports, local data and children. Both must be *admissible*: each step's witness, as it comes to be made, is valid (Definition 3) for the announced child lists and the true log rows. The challenger carries out the one that a hidden bit $\beta$ selects, and the attacker guesses $\beta$. The game does not model timing. Its prover follows three rules.

1. It answers one challenge per round, and is never cloned or rewound.
2. It takes its randomness from a PRF, applied to all its inputs and 256 fresh bits, under a key that is in no witness.
3. It recomputes each table whole. It aborts the entire release on a false table, a missed tick, a header other than the one announced, a post or $\omega$ not logged at its place, an invalid challenge, or, among all the ticks that it is shown, two with the same link or a cycle of links. As $G$ is arbitrary, it is these last two tests that make a cohort's name fix one log row, which we take as the true one.

**The assumptions.** A public test tells which challenges are *valid*, and every valid sequence of challenges extends to a complete one.

- **(Z)** On valid challenges, the wrap's interactive oracle proof is perfect special honest-verifier zero knowledge, with $\omega$ included in the view.
- **(S)** An inner witness has a random entry that, on valid challenges, makes $\omega$ uniform given the rest of the witness.
- **(E)** Every post, and every leaf of a wrap's column tree, is a digest $h(h(\cdot)+\mathsf{A}\varsigma+\mathsf{b},\varsigma)$ with its own 1,344-bit salt $\varsigma$. Tags are fixed, and a leaf's includes its position. Only the salts of a wrap's posts and opened leaves are shown.
- **(C)** Completeness is perfect on valid challenges.

Theorem RH-Z and Section 3 of [pad columns and masks](../zero-knowledge/pad-column-masks.md) give (Z) for a proof close to that of [merging and cutting proofs](merging-cutting-proofs.md). We assume it for a masked form of our merge proof. A wrap that has both (Z) and (D) is an open problem. For inner proofs, Section 5 gives (S), (C) and the salted posts of (E).

The digests of (E) still bind, since two openings give a collision of $h$. So Section 3 applies, with M drawing $\mathsf{A}$ and $\mathsf{b}$. They would not bind if the prover supplied $\mathsf{b}$, which could then absorb any change of input.

**Theorem 3 (hiding).** Assume (Z), (S), (E) and (C). Let the challenger make at most $n_s$ proofs, $Q_1$ leaves and posts of wraps ($\ell+r$ per wrap) and $Q_2$ posts of inner proofs. The attacker's advantage is at most $`2\,\mathrm{Adv}^{\mathrm{prf}}`$ for each PRF key, plus

```math
n_s^2\,2^{-256}+\big(\sqrt{2Q_1}+\sqrt{2Q_2}\big)\,2^{-160}.
```

Here $`\mathrm{Adv}^{\mathrm{prf}}`$ is for a distinguisher that runs the attacker and the challenger, evaluates $h$ and $G$, and queries the PRF once for each proof under that key. So the bound helps only if the PRF stays secure given $G$.

*Proof.* Replace the PRF by true randomness; the term in $n_s$ pays for repeats among the fresh bits. Drop the prover's tests of its own inner proofs, which always pass by (C).

By Lemma 2 of [unlinkable re-proofs](../zero-knowledge/unlinkable-reproofs.md), the digest of a fixed input is within $\chi^2$ distance $2^{512-1344}$ of a distribution that does not depend on the input, on average over $\mathsf{A}$ and $\mathsf{b}$. Summing over the $2^{512}$ values of the inner hash gives $2^{-320}$ for the worst input. Now draw the wraps' digests first, from that distribution, and each salt from its conditional distribution. By the chain rule and Pinsker's inequality, this costs the term in $Q_1$.

The last inner proof is a valid witness for the wrap. So by (Z), every prefix of the wrap's view has a distribution fixed by $z$, the pointer, the log row and the challenges. Lemma 1 of unlinkable re-proofs extends this to adaptive challenges.

Now only the inner posts and evaluations depend on the inner proofs. Replace the inner posts in the same way, for the term in $Q_2$. Then take the evaluations in order of time. Parents start after their children, so nothing shown before a proof's $\omega$ depends on its random entry, and by (S) each $\omega$ is uniform given the past. Aborts depend only on the leak and the attacker's moves, so nothing depends on $\beta$. ∎

The theorem also holds against a quantum attacker whose messages to the prover are classical, with the PRF's advantage taken against quantum distinguishers that query it classically. The functions $h$ and $G$ are fixed, so quantum queries to them are the attacker's own computation. Given the classical history, its next move has the same distribution whichever challenger answers, and so the statistical steps carry over.

For $2^{40}$ releases of one inner proof and a wrap, with $r=8$ and $\ell=65{,}280$, [we compute](../../code/recursion/blind-log-rewinding-pointers/hiding_terms.py) the last term as $2^{-131.4}$. The terms for the PRF can be larger. If we assume only $`\mathrm{Adv}^{\mathrm{prf}}\le T2^{-256}`$, as for keys of 256 bits, then at $T=2^{128}$ they give $2^{-127}$ for one key, and $2^{-87}$ if each release has a key of its own.

The price of hiding is a second logged step for the wrap, and provers that repeat V's work on the log. A block's tops must be wrapped too, unless its final proof is zero knowledge.

The guarantee is witness indistinguishability, which is less than privacy for a ledger. It hides nothing that $z$ fixes, and it hides a child only among those that the lists allow, which a malicious list can narrow to one. Even with the masks, a clone of a running prover can leak its witness (Section 7).
