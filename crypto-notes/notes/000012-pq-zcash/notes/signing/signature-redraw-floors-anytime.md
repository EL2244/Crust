# Lower bounds for stateless signatures under early redraws, and for few signatures

This page continues [the lower bounds against forgers that redraw the oracle](signature-redraw-floors.md), and uses that page's model, notation and numbered results. A scheme's only source of hardness is a random oracle, whose inputs we call *cells*. The forger is classical, with unlimited computation. It may *redraw* a cell's value or *restore* an earlier one, for one query each, but only *late*, after its last signing query. The bounds say nothing about schemes that need only ordinary unforgeability (EUF-CMA).

We add two theorems. The first lets redraws and restores come *early* as well, between signatures. Polynomially many signatures and queries then suffice against a broad class of deterministic signers (Theorem A). The second concerns a stateless key for a small number $Q$ of long messages. Suppose that a late forger with $t$ queries may win with probability at most $t2^{-\lambda}$, even for small $t$, and that the verifier is deterministic, makes at most $v$ queries and accepts honest signatures with constant probability. If $Q^2\ln(v+1)=o(\lambda)$, then generating the key, signing once and verifying must together read $(1-o(1))\lambda Q/\log(Q+1)$ cells, almost linear in $Q$ (Theorem B). With the main page's bound and two tree schemes, this puts the least total of queries, for perfectly complete schemes and any $Q\le 2^{\lambda}$, at $\lambda(\log Q+\min(Q,\sqrt{\lambda}))$, up to a factor of $O(\log^{3/2}\lambda)$ (Corollary B″). The page ends with a conjecture on signature length and two sketches of short signatures.

## A. Early redraws

An early redraw acts like a fault in the signer, which reads the oracle as it stands. In our subset tree (Section 8 of the main page), a one-time key signs the digest of the node below it. Redraw that digest and ask for the same message again, and the key opens other secrets. Repeating this exposes them all. [Castelnovi, Martinelli and Prest](https://eprint.iacr.org/2018/102) force the same kind of reuse in their fault attack on SPHINCS.

Against a general scheme, the forger redraws everything that the verifier reads, so that no value serves to verify two messages. This can spoil later signatures, because the public key depends on some of those cells. When it does, the forger finds the cells responsible by trial and error, and spares them from then on. It then invents a secret key and replays the whole experiment on new messages. Few values in the replay are false, and each can spoil only one signature, so most of the replay's signatures are forgeries.

**Theorem A (early redraws).** Take a stateless, perfectly complete scheme with a deterministic signer, and a verifier whose randomness, if any, enters only its final decision. Suppose that key generation makes at most $q_G$ queries. Suppose that on every oracle, even one changed since key generation, signing and verifying together make at most $q$, and verifying at most $v$. Put $c=\max(1,q_G)$, and let $`0<\delta<\frac{1}{3}`$, the integer $n$ and the message space $\mathcal{M}$ satisfy

```math
n\ge\frac{8q^2c\ln(nqc+2)}{\delta},\qquad|\mathcal{M}|\ge\frac{16n}{\delta}.
```

Then a forger that may redraw and restore at any time wins with probability at least $1-3\delta$, using $N=n+c(nv)^2$ signatures and $O(Nq/\delta)$ queries. For the least such $n$, both counts are $(qc/\delta)^{O(1)}$.

The replay uses Lemma 4 to *plant* invented values, by redrawing a cell until a suitable value comes up. This costs at most $2^{\gamma}$ expected queries per cell. It misses only the *pinned* values, which are more than $2^{\gamma}$ times as likely in the replay as in a fresh draw.

*Proof.* A *run* signs a message and verifies the result, and its *view* is all that it reads. Say that it accepts if the verifier accepts for every choice of its randomness.

*Collecting signatures.* The forger keeps a set $Y$ of spared cells, at first empty. It makes $n$ *main* runs on uniform messages. After each, it redraws the cells outside $Y$ that the verifier read.

If a main run rejects, the forger first looks for the cause. It restores one altered cell to its first value, repeats the run, and keeps the change only if the run still rejects. It goes on until no change can be kept, which takes at most $(nv)^2$ repeats. The rejecting run now reads every cell that is still altered, so there are at most $q$ of them. By perfect completeness, key generation read at least one. The forger adds them to $Y$ at their first values, and undoes its other changes. So at most $q_G$ main runs reject, and $|Y|\le qq_G$.

Treat the successive values of a cell as independent cells, its *versions*. Apart from the first versions of the cells in the final $Y$, each version is read by the verifier of at most one main run.

*Few values are pinned.* Let $\mathcal{K}$ hold $Y$, the view of key generation, and the views of the runs that first read the cells of $Y$. It also holds a *label*, which names each of these runs by its main run and repeat, lists the version numbers that it reads, and locates the cells of $Y$ in the views. There are at most $e^{\Lambda}$ labels, where $\Lambda=4q^2c\ln(nqc+2)\le\delta n/2$.

For a fixed label, the named runs can be executed first, which leaves the other versions and messages independent. So given $\mathcal{K}$, their expected Kullback–Leibler divergence from independent draws is at most $\Lambda$. Take $\gamma=3$, and count each message as one more value. A value that is pinned with probability $\varpi$ adds at least $(\ln 8-1)\varpi\ge\varpi$ to the divergence, so on average at most $\Lambda$ values are pinned.

*The replay.* The forger draws $\mathcal{K}'$ from the distribution of $\mathcal{K}$ given what it has seen. It replays the experiment given $\mathcal{K}'$ up to a uniform main run, planting as it goes. It gives up after $8Nq/\delta$ queries, which has probability at most $\delta$. Then it restores each cell that this run's verifier read to the version that was read, and outputs the run's message and signature.

The first versions of $Y$ are true, because the forger saw them. So the signature is valid unless the run rejects, or is named in the label, or its verifier reads a pinned version or one of the at most $c+q^2c$ other versions in $\mathcal{K}'$. On average, that excludes at most $\Lambda+4q^2c\le\delta n$ main runs. Finally, the message is pinned with probability at most $\Lambda/n\le\delta/2$. A run outside the label has an unpinned message that was already signed with probability at most $8n/|\mathcal{M}|\le\delta/2$. ∎

The polynomial is large. For the least $n$, $N$ is of order $q^4c^3v^2/\delta^2$ up to logarithms. For shape (ii) of Proposition B′ below, at $\lambda=128$ and $Q=2^{64}$, it [exceeds](../../code/signing/signature-redraw-floors/checks/few_signatures.out) $2^{145}$ for every $\delta$. The direct attack at the start of this section is far cheaper on that tree. A root slot has 144 groups of two secrets, so 12 signatures open them all, except with probability at most $144\cdot 2^{-11}<0.08$.

One-time keys can withstand early redraws, by Proposition 23(iii). Can any stateless key for many long messages? That is open for constant but imperfect completeness, for randomized signers, for verifiers whose randomness picks their queries, and for signers with no query bound on a changed oracle.

## B. Few signatures

Back in the late game, how many queries does a key for only $Q$ signatures need, counting key generation and one run of signer and verifier? Theorem 12 gives $\Omega(\lambda\log Q)$, the cost of one path in a binary tree with $Q$ leaves. There each node's one-time key signs its children's keys, and the signer rebuilds only the path that it needs. But a stateless signer picks its leaf at random, and can be unlucky. *Level $\lambda$* caps the success of a forger with $t$ queries at $t2^{-\lambda}$, even for small $t$, so very rare bad luck counts. Either the tree grows much taller, or its leaves must withstand several uses.

To turn bad luck into a general bound, the forger invents a key generation that fits the signatures it saw, and plants a run on a new message. If the verifier reads a pinned cell, the forger bets that a second run avoids that cell, and so on for $J$ runs. Roughly, it takes $\lambda$ bits of information to pin a cell. The planted runs are told only which of key generation's $d$ cells each verifier was the first to read, which is $d\log(J+1)$ bits. To stop all $J$ runs, that must reach about $\lambda J$.

**Theorem B (few signatures).** Take a stateless scheme whose deterministic verifier accepts an honest run with probability $\alpha>0$. Suppose that verifying takes at most $v\le q$ queries, that a run reads at most $q$ cells, and that key generation and one run together read at most $d\ge q$ cells. For an integer $J\ge 1$ and $\gamma>0$, put

```math
\xi=\binom{J}{2}\ln(v+1)+J\ln\frac{4J}{\alpha},\qquad p=\frac{\alpha e^{-\xi}}{2J}.
```

Suppose that $|\mathcal{M}|\ge 4J2^{\gamma}/p$ and

```math
J\big(\gamma\ln 2-\ln(e(q+1)J)\big)\ge d\ln(J+1)+\xi+\ln\frac{4}{\alpha}.
```

Then a late forger with $J$ signatures and $Jv+4Jq2^{\gamma}/p$ queries wins with probability at least $p/2$. So if the scheme has level $\lambda$ for $Q$ signatures, with constant $\alpha$, $\log d=o(\lambda)$ and $|\mathcal{M}|\ge 2^{\lambda}$, then

```math
d\ge\Big(\frac{3}{4}-o(1)\Big)\frac{\lambda J}{\log(J+1)}\qquad\text{for}\qquad J=\min\Big(Q,\Big\lfloor\sqrt{\frac{\lambda}{4\log(v+1)}}\Big\rfloor\Big).
```

If also $Q^2\ln(v+1)=o(\lambda)$, then $d\ge(1-o(1))\lambda Q/\log(Q+1)$.

*Proof.* Let $F$ be the view of key generation together with one extra run $\rho_0$, which the forger never asks for. Let $V_j$ be the cells that the verifier reads in run $j$, counting its message as one more cell, private to that run. Let $\Sigma_j$ say, for each cell of $F$, which of $V_1,\ldots,V_j$ first contains it, if any. Given $F$, the list $\Sigma_J$ has at most $(J+1)^d$ values.

We follow the runs, collecting pinned cells in a set $Z_j$. Let $G_0$ be the event that $\rho_0$ accepts, and $Z_0=\emptyset$. For $j\ge 1$:

- $A_j$ is the event that $`G_{j-1}`$ holds, run $j$ accepts and $V_j$ misses $`Z_{j-1}`$. Let $\pi_j$ be the distribution of the views of runs $1,\ldots,j$ given $F$, $\Sigma_j$ and $A_j$.
- $\Phi_j$, the event that the forger wants, is that $A_j$ holds and no cell of $V_j$ is pinned for $\pi_j$.
- $G_j$ is the rest of $A_j$. There $Z_j$ is $`Z_{j-1}`$ with the first pinned cell of $V_j$.

*Being stopped $J$ times is unlikely.* On $G_J$, the $J$ cells of $Z_J$ are distinct, and lie among the $J(q+1)$ or fewer that the runs read. For a fixed list $\Sigma_J$, a new cell's value is pinned for some $j$ with probability below $J2^{-\gamma}$. A union bound over lists and positions gives

```math
\Pr[G_J]\le(J+1)^d\big(e(q+1)J2^{-\gamma}\big)^J\le\alpha e^{-\xi}/4.
```

*The bets cost a factor of at most $e^{\xi}$.* Given the oracle and the key, let $a_i$ be the probability that a run accepts and its verifier misses $Z_i$. In a second experiment, draw each run $j$ conditioned on accepting and missing $`Z_{j-1}`$. On $A_j$, this multiplies probabilities by $`\prod_{i<j}1/a_i`$. Whenever $\rho_0$ accepts, the second experiment ends in $G_J$ or in some $\Phi_j$.

The extra run shows that $a_i$ is rarely tiny, because it accepts and its cells are never pinned. If each new cell of $Z_i$ were picked at a uniform position of $V_j$, then $\rho_0$ would be independent of $Z_i$, given the oracle and the key. It would accept and miss a set with $`a_i<\varepsilon`$ with probability at most $\varepsilon$. The uniform picks match the true ones with probability at least $(v+1)^{-i}$. So, except with probability $\alpha/4$, every $a_i$ that arises with $`i<J`$ is at least $\frac{\alpha}{4J}(v+1)^{-i}$, and the factor is at most $e^{\xi}$. Hence $\frac{3}{4}\alpha\le e^{\xi}(\Pr[G_J]+\sum_j\Pr[\Phi_j])$, and some $j$ has $\Pr[\Phi_j]\ge p$.

*The forger* asks for $j$ signatures on uniform messages and verifies them. It invents $F$ and the views given what it has seen. If $A_j$ holds for them, it plants new views from $\pi_j$, and runs out of queries with probability at most $p/4$. On $\Phi_j$, every value in $V_j$ is true, having been either planted or read by a real verifier. The message is unpinned, so the probability of $\Phi_j$ with a message already signed is at most $J2^{\gamma}/|\mathcal{M}|\le p/4$.

For the bounds on $d$, take $2^{\gamma}=p^22^{\lambda}/(16Jq)$, at which this forger would contradict the level. The stated $J$ has $p\ge 2^{-\lambda/8-o(\lambda)}$, so $\gamma\ge(\frac{3}{4}-o(1))\lambda$. If $Q^2\ln(v+1)=o(\lambda)$, then $p=2^{-o(\lambda)}$ and $\gamma=(1-o(1))\lambda$. ∎

### Schemes that nearly match

The upper bounds come from the subset tree of Section 8, with the last level shaped apart from the others. Fix an arity $a\in\{1,2\}$ and integers $L,k,r_0\ge 1$. The nodes are the strings over $[a]$ shorter than $L$, with $a$ slots each. A slot has $k$ groups of secrets, each secret with its hash. A group has $2r_0$ secrets at the last level and two at the other levels, so a message's digest lies in $[2r_0]^k$ and a child's digest in $[2]^k$. The index lies in $[a]^L$, and the cells for digests and for the index have uniform values in these sets. The seed, salts, secrets and hashes have $k+1$ bits. Keys, signing and verifying are otherwise as in Section 8, so the scheme is stateless and perfectly complete, takes messages of any length, and has a deterministic verifier with $v=L(k+1)$ fixed queries.

A last-level slot is the few-time key FORS of [Bernstein et al.](https://eprint.iacr.org/2019/1086), a variant of the HORS of [Reyzin and Reyzin](https://eprint.iacr.org/2002/014), with its hashes listed in place of Merkle trees.

Let $d$ be the number of cells that key generation and one run read together. The path has $L-1$ inner nodes with $4ak$ cells each, a last node with $4akr_0$ cells and $L$ digests, and there are a salt and an index. So $d=4ak(L-1+r_0)+L+2$. Key generation makes fewer than $d$ queries, and a run at most $d+v$.

**Proposition B′ (trees for few signatures).** A late forger with $Q$ signatures and $t$ queries wins against this tree with probability at most

```math
(t+v)2^{1-k}+\binom{Q}{r_0+1}a^{-Lr_0}.
```

For $1\le Q\le 2^{\lambda}$, take the least $k$ with $k\ge\lambda+2+\log(L(k+1)+1)$. In each of the shapes below, $k=\lambda+O(\log\lambda)$.

- (i) With $a=L=1$ and $r_0=Q$, the tree is a single slot, with level $\lambda$ for $Q$ signatures and $d=4kQ+3=O(\lambda Q)$.
- (ii) With $a=2$, $r_0=\lceil\sqrt{2\lambda+1}\rceil$ and $L=\lceil\log Q\rceil+r_0$, the tree has level $\lambda$ for $Q$ signatures, and $d=O(\lambda\log Q+\lambda^{3/2})$.
- (iii) Let $\eta\in(0,1]$ be a constant. With $a=2$, $r_0=1$ and $L=\max(1,\lceil\log(Q^2/\eta)\rceil)$, the forger wins with probability at most $t2^{-\lambda}+\eta$ for $t\ge 1$, and $d=O(\lambda\log(Q+1))$.

*Proof.* We follow the proof of Proposition 22, with the same seven bad events and the same second game, in which the honest values are drawn first and each index has a list of $r_0$ digests. Signing is deterministic, so only distinct messages count.

In the second game, each query has one kind. A query whose cell contains a seed causes (1) with probability at most $2^{-k-1}$. A hash query causes (3) or (4) with probability at most $2\cdot 2^{-k-1}$. A query for a child's digest causes (5) with probability $2^{-k}$. A query for a message's digest causes (2) with probability at most $2^{-k-1}$. It causes (6) with probability at most $2^{-k}$, because a list of $r_0$ digests opens at most half of each group. So every query causes a bad event with probability below $2^{1-k}$. The indices of distinct messages are independent and uniform, and unseen until the message is signed. A union bound over indices and sets of $r_0+1$ signed messages bounds (7) by $a^L\binom{Q}{r_0+1}a^{-L(r_0+1)}$. A forgery needs a bad event, by the last paragraph of that proof. The one point to check is an inner slot, which only ever signs the honest digest of its child, so any other digest opens a secret that the signer never opened.

For the shapes, the choice of $k$ gives $(t+v)2^{1-k}\le t(v+1)2^{1-k}\le t2^{-\lambda-1}$. In each, $L=O(\lambda)$, so $k=\lambda+O(\log\lambda)$. In (i) the second term is 0. In (ii) it is at most $Q^{r_0+1}2^{-Lr_0}\le Q2^{-r_0^2}\le 2^{-\lambda-1}$. In (iii) it is at most $Q^22^{-L}\le\eta$. ∎

**Corollary B″ (the least total).** Among stateless, perfectly complete schemes with a deterministic verifier, $|\mathcal{M}|\ge 2^{2\lambda}$ and level $\lambda$ for $Q$ signatures, $1\le Q\le 2^{\lambda}$, let $D$ be the least value of $q_G+q$. Put $J_0=\min(Q,\lfloor\sqrt{\lambda/(12\log\lambda)}\rfloor)$. As $\lambda$ grows, uniformly in $Q$,

```math
\Omega\Big(\lambda\Big(\log Q+\frac{J_0}{\log(J_0+1)}\Big)\Big)\le D\le O\big(\lambda(\log Q+\min(Q,\sqrt{\lambda}))\big).
```

The bounds meet up to a factor of $O(\log^{3/2}\lambda)$. The factor is $O(\log(Q+1))$ if $Q^2\log\lambda\le\lambda/12$, and a constant if $\log Q\ge\sqrt{\lambda}$.

*Proof.* For the upper bound, use shape (i) if $Q\le\sqrt{\lambda}$ and shape (ii) otherwise. For the lower bound, take a scheme with $q_G+q=D$, where $D=O(\lambda^2)$ by the upper bound. Theorem 12, with $D$ as the bound on both $q_G$ and $q$, and the remark after it on bounded $Q$ give $D=\Omega(\lambda\log Q)$. Theorem B applies with $d=D$. Since $v\le D$, we have $4\log(v+1)\le 12\log\lambda$ for large $\lambda$, so $J\ge J_0$. The function $J/\log(J+1)$ is increasing, so $D=\Omega(\lambda J_0/\log(J_0+1))$. For the factors, $J_0=\Omega(\min(Q,\sqrt{\lambda})/\sqrt{\log\lambda})$ and $\log(J_0+1)\le\log\lambda$. If $Q^2\log\lambda\le\lambda/12$, then $J_0=Q$. ∎

The forger of Theorem B wins only rarely, and shape (iii) shows that the near-linear cost disappears once a constant is added to the allowed probability of forgery. A negligible term does almost as well. For $2^{-\lambda}\le\eta\le 1$, take $a=2$, $r_0=\max(1,\lceil\sqrt{\log(Q/\eta)}\rceil)$, $L=\lceil\log Q\rceil+r_0$ and $k$ as in Proposition B′. As in (ii), the second term of the bound is at most $Q2^{-r_0^2}\le\eta$. So the forger wins with probability at most $t2^{-\lambda}+\eta$ for $t\ge 1$, and $d=O(\lambda(\log(Q+1)+\sqrt{\log(1/\eta)}))$. With $\eta=2^{-\log^2\lambda}$ and $Q=\lambda^{O(1)}$, this is $O(\lambda\log\lambda)$.

A signer that keeps a counter avoids the near-linear cost too. Take $a=2$, $r_0=1$ and $L=\max(1,\lceil\log Q\rceil)$, let the number $i$ of the signing query be the index, and read the salt from $f(\mathsf{sd},i,m)$. No index is used twice, so (7) cannot happen. Count (2) as a query that contains $i$, $m$ and that salt before the pair is signed, and (6) as before. The same proof then gives level $\lambda$ with $d=O(\lambda\log(Q+1))$.

[A script](../../code/signing/signature-redraw-floors/checks/few_signatures.py) evaluates the finite form of Theorem B, with $\alpha=1$ and $q=v=d$, beside shapes (i) and (ii). In [its output](../../code/signing/signature-redraw-floors/checks/few_signatures.out) at $\lambda=128$, the theorem gives $d\ge 100$, the same for every $Q$. At $\lambda=256$ it gives $d\ge 225$ for one signature and $d\ge 244$ for two or more, where the single slot has $d=1071$ and $2139$. The growth with $Q$ shows at larger $\lambda$: at $\lambda=65536$, the lower bound rises from 65,489 at $Q=1$ to 238,223 at $Q=16$.

## C. A conjecture on length

When the verifier's queries are fixed by its input, part (d) of the main theorem says that an $\ell$-bit signature needs $`\ell\log(q\ell/\lambda)\ge(1-o(1))\lambda\log Q\,(\lambda-\frac{1}{2}\log Q)`$. Take $q=\lambda^{\kappa}$ with $\kappa>3$, and $\log\lambda\ll\log Q\le\lambda$. The chain tree of Proposition 23(ii) can afford an arity of nearly $q\lambda/\ell$, and so achieves $\ell\log(q\lambda/\ell)=(1+o(1))\lambda^2\log Q$. This suggests a smaller logarithm in (d).

**Conjecture C.** Part (d) holds with $\log(q\lambda/\ell)$ in place of $\log(q\ell/\lambda)$, provided that $\log(q\lambda/\ell)\gg\log\log\lambda$.

For these $q$, the tree would then be optimal up to a factor of $1+o(1)$ when $\log\lambda\ll\log Q=o(\lambda)$, and $2+o(1)$ at $Q=2^{\lambda}$.

## D. Two sketches of signatures below $\lambda^2$ bits

With long hash chains, a one-time signature takes only $O(\lambda^2/\log\lambda)$ bits. We sketch two stateless keys for several messages whose counts also stay below $\lambda^2$, at level $\lambda$ and polynomial cost. The sketches count lengths and failure probabilities only, and are not security proofs.

**A key for $r$ signatures.** A signature opens one position on each chain, and anyone can hash onward from there. So for any digest and any $r$ others, some chain must put the first strictly before all the others. Such families of orders go back to [Dushnik](https://doi.org/10.1090/s0002-9939-1950-0038922-4) (*Concerning a certain set of arrangements*, 1950). With chains of one step they are cover-free families, from which [Zaverucha and Stinson](https://eprint.iacr.org/2010/446) build $r$-time signatures. For $r=O(\log\lambda)$, cut the digest into $g=\Theta(\log\lambda/\log(r+1))$ pieces. On each chain, the position is a $g$-digit number in base $r+1$, and each digit is a fixed random function of its own piece. Two digests share their leading digits up to the first piece where they differ, so a chain puts one digest before $r$ others with probability $\Omega(2^{-r})$. Only $r$ pairs of pieces are involved, so a union bound needs $O(r2^r\lambda/g)$ chains. The public key and signature take $`O(r\log(r+1)\,2^r\lambda^2/\log\lambda)`$ bits, which is $o(\lambda^2)$ for $2\le r\le 0.9\log\log\lambda$.

**A key for $\lambda^{O(1)}$ signatures.** Here the expense of the chain tree in Proposition 23(i) is its bottom key, which opens one leaf in each of many Merkle trees. [Zhang, Cui and Yu](https://eprint.iacr.org/2022/059) put a hash chain at each such leaf, in their few-time scheme FORC. Make each leaf an $r$-time key for $r\log\lambda$ bits of the digest instead, with $r$ about $\frac{1}{2}\log\log\lambda$. Opening it takes $O(\log\lambda)$ values, as a Merkle path does. A bottom key must withstand fewer than $\lambda$ uses, so a tree with $\lambda^2$ leaves overuses one of them with probability at most $\lambda^{1-r}$. Then $O(\lambda/(r\log\lambda))$ trees suffice, and $\ell=O(\lambda^2/\log\log\lambda)$.

**Question D.** Among keys built from chains and trees of $\lambda$-bit values, is the first scheme's factor $2^r$ necessary for $r\le 0.9\log\log\lambda$, and can any bottom key be shorter in order than the second?
