# Steps that leave no trace: partial barriers in ideal models

In [Tachyon](../../01-tachyon.md), Zcash's proposed next protocol, a proof can pass through many hands on its way to a block. A *sync service* proves that a note, or shielded coin, is unspent, yet cannot tell which payment then spends it. *Strangers*, who share no secret with the wallet, *rerandomize* proofs so that they cannot be linked to the originals, and *lift* them to a newer *anchor*, the state of the chain that a proof refers to. Strangers also merge proofs, and the result hides what went into it, even from those who hold the parts.

Our [logged design](../systems/logged-design.md) lacks [all four features](logged-design-hiding.md). It keeps the random oracle out of circuits, so each proof leaves a few digests on chain, its *stub*, from which validators derive its challenges. The rest of the proof, its long *body*, is checked inside a later proof and dropped. Strangers can merge such proofs, and *cut* a payment out of a merge again, but whoever has handled a proof can find its stub in the block. Could a cleverer design, still with no oracle in its circuits, let a step leave no trace, even for the party that took it?

Here is the obstacle. Suppose that a merger turns two proofs into one and sends it on. To get its challenge, it queries the oracle on a fresh commitment, an input that nobody else would choose. If validators query that input, the merger finds out by running the validator itself, and knows that the block holds its work. So validators must not query it. But then they never see the true answer, and a cheating merger, helped by the parties after it, can make one up. A prover that picks its own challenge can prove anything, so the merged proof is worthless as evidence. The two original proofs must be handed on and checked again, which is just what merging was meant to avoid.

We prove the first half of this argument. If a step is one message, later steps use no keys, and the step's maker cannot spot its work, then validators almost never query an input that is the maker's own (Lemma 2). Lemma 3 is a version for merges, and Corollaries 4 to 6 treat rerandomizing, sync services and hiding the number of signers.

We sketch the second half, in an ideal world where proofs are opaque (results 9 to 19). As an illustration, let a merger that leaves no trace take 64 payments at random from a pool of 1,024, and let merging cost validators three more oracle queries per payment. With the scheme's error probabilities taken as zero, and no tools beyond hashes and proofs, the merger's message to somebody who holds none of the 64 must have room for 37 of their bodies (Theorem 12). The bound weakens as merging adds queries, and at eight per payment it says nothing. It is for random batches. At three queries per payment, a batch of a sixth of the pool or more needs an assumption on how the added queries are grouped. For a batch that is most of the pool, a strong bound needs a further hypothesis (Theorem 14). The appendix gives schemes that meet the hypotheses of each theorem in that world. The simplest hands on every proof, and so shows that Theorem 12 is nearly tight when merging adds no query.

The table gives the shape of each barrier. Results 4, 5 and 22 are proved, and the others in it are sketched.

| Step | The price of leaving no trace | Results |
|-|-|-|
| Merge | If the batch is random and merging adds few queries, a share of the payments' own proofs is checked again, and is handed on unless later parties already hold it | 12, 14 |
| Cut | The same price, to cut any batch down to any one payment. To remove one payment from a tree, given its proof, the share is about a quarter | 13, 15 |
| Rerandomize | Proofs that use fresh oracle inputs stay recognizable. So does the first proof made with a spending key, to a signer that picks its randomness maliciously | 4, 17, 22 |
| Hide a sync service's proof | Each hash call in the note's history is proved again or made by validators, unless it is covered by a proof that also serves other notes | 5, 18 |
| Lift, hiding the first anchor | Each level of the note's Merkle path is evaluated again, unless an older proof, or one also made from the earlier anchor, is checked | 19, 20 |

The barriers are partial. Parties are classical and oracles are ideal throughout. Our [recursive](../systems/recursive-design.md) and [lattice-node](../systems/lattice-folding-build.md) designs, which merge by hash-based recursion and by lattice folding, compute challenges inside circuits, and so lie outside every result but Proposition 20(a) and (c). The ideal world treats a proof as a black box, which the logged design itself does not. And we prove no lower bound on the length of a real body: Theorem 21 gives 1.8 kB, at 32-byte digests and 112 bits of soundness per try, but only for an idealized class of proofs and under a further hypothesis. Section 8 maps the ways around. The scripts behind the figures are in [one folder](../../code/zero-knowledge/untraceable-steps-barriers).

## 1. Points

A wallet hands a proved payment to strangers as a *release*. In the logged design, a release holds *group proofs*, which the wallet's computer, or *host*, makes for each group of two inputs and two outputs, and *approval proofs*, which its signing device makes in place of signatures. In that design's first stage, a *block prover* checks their bodies inside a *block proof*. In the second stage, strangers may first combine them in *merge proofs*. What a release is allowed to reveal is its *leak*, listed for Theorem B of [the design's theorems](../systems/logged-ledger-theorems.md).

Our model keeps very little of this. It has one party whose step should be hidden, and lumps together everything that happens afterwards. A *point* is an input to the oracle, and a party is *keyless* if it holds no secret key.

**(H1)** $G$ is a random oracle, used by explicit classical queries, so never from inside a circuit. Reference strings, assumptions and simulators are unrestricted.

**(H2)** A *maker* Mk queries a set $Y$ of at most $m$ points and sends one message $O$. All later steps, together called Up, are keyless. They output a block $B$ that covers the statements in play (for a merge, those of the payments that are kept), as can be seen from $B$ and the validator's queries. The public validator V queries a set $q(B)$ of at most $v$ points, and accepts except with probability $\gamma$.

**(H3, traceless)** Let $B'$ be a block made without Mk's run. A distinguisher D, given Mk's inputs, $O$ and $Y$, tells $B$ from $B'$ with advantage at most $\varepsilon$ in $Q$ queries and matching work. In the *mirror* form, D also holds the inputs from which $B'$ is made, but not the randomness of later steps.

A scheme may also use an *add-on*: a further primitive, such as homomorphic encryption, perhaps with trapdoors. We study add-ons that are there for privacy, and on which safety does not rest. So we assume that *supply integrity* (no value is created) and *spend authority* (only approved spends pass) hold against holders of all the add-on's trapdoors, except with probability $\varepsilon_s$ in $Q$ queries. The attackers that we build in Section 3 need those trapdoors, and the Remark there shows that the hypothesis cannot be dropped. D gets no trapdoor, which makes (H3) a weaker hypothesis.

### A maker's own points

Validators need not avoid all of $Y$. The maker may well hash the chain's identifier, as everybody does, and that point gives nothing away. To sort common points from telling ones, we rerun the maker. Let $Z(I)$ be the set of all points queried in $N$ runs of Mk that keep some inputs $I$ and redraw the rest. The maker's *own* points are those in $Y-Z(I)$, which no rerun repeats.

What is redrawn must be samplable, and independent of $B'$ given $I$ and the oracles. The budget $Q$ covers all reruns and a run of V, and $\mathrm{e}$ is Euler's number. Reruns work for a simple reason: a likely point turns up in one of them, and an unlikely point seldom turns up at all.

**Lemma 1 (reruns).** Fix all oracles and a point. The probability that the point lies in one run, and in none of $N$ further independent runs with the same distribution, is below $1/(\mathrm{e}N)$.

*Proof.* If one run holds it with probability $\xi$, this is $\xi(1-\xi)^N$. ∎

**Lemma 2 (one step).** Assume (H1) to (H3).

1. If $B'$ reads only the part $I$ of Mk's inputs, then $q(B)$ meets $Y-Z(I)$ with probability at most $\eta=\varepsilon+v/(\mathrm{e}N)$.
2. In the mirror form, let $Z'$ hold all points of $N$ reruns of the making of $B'$ and of V. Then $q(B)$ meets $Y-Z'$ with probability at most $\eta=\varepsilon+m/(\mathrm{e}N)$.
3. Let $Y_0$ hold the points queried in making the inputs, other than $O$ and $B$, of Mk, Up, V and the reruns. Suppose that Mk answers its queries outside $Y_0$ and $Z(I)$ (or $Z'$) from private randomness, and that Up uses the same answers at those points. Then V, which uses the true $G$, still accepts except with probability $\gamma+\eta$.

*Proof.* D can make the reruns and test the event, so we may replace $B$ by $B'$ at a cost of $\varepsilon$. Given $I$, $B'$ and the oracles, Mk's run is distributed like the $N$ reruns, and Lemma 1 applies to each point of $q(B')$. In the mirror form, given $Y$, the making of $B'$ is distributed like its reruns, and Lemma 1 applies to each point of $Y$.

For the last part, overwrite $G$ with the private answers. The result is again a uniform oracle, and every run is honest under it, including those that made the inputs. So except with probability $\gamma+\eta$, V accepts under that oracle and queries no overwritten point. It then accepts under $G$ too. ∎

This lemma and Section 2 follow two earlier arguments. [Hall-Andersen and Nielsen](https://eprint.iacr.org/2022/542) show that the verifier of a zero-knowledge incremental proof must check points that the simulator programs (their Lemmas 4 and 5). [Chalkias, Garillot, Kondi and Nikolaenko](https://eprint.iacr.org/2021/350) show that if Schnorr signatures are aggregated with the hash treated as an oracle, the verifier must repeat every signer's query (their Theorem 9).

### Points that join two payments

The first part of Lemma 2 says nothing about a deterministic merger. The comparison block is made from the same releases, so $I$ is the merger's whole input, and every rerun repeats every point. For merges we need a finer statement, about the points that tie one payment to the others.

Such a point can reach a block by luck. Suppose that a public rule pairs off the releases in the pool, and that everybody merges pairs deterministically. If the merger holds a random sixteenth of the pool, then about one of its payments in sixteen has its partner there too. For such a pair, the merger makes the very proof that an independent block prover would have made, and that proof leaves no trace. Lemma 3 bounds the share of payments that can be lucky in this way, whatever the scheme.

**(H4, merges)** Releases $o=(\mathsf{pub},\mathsf{priv})$, each with a public and a private part, are independent and identically distributed given the oracles, and samplable with access to them. A *pool* $\mathcal{S}$ holds $n$ of them, which their leaks do not tell apart. The *batch* $\mathcal{T}$ is a uniform subset of $\tau$ *members*. Put $p=\tau/n$ and $L=\lfloor 1/p\rfloor$. Mk reads only $`o_{\mathcal{T}}`$. Up reads $O$, $`o_{\mathcal{S}-\mathcal{T}}`$ and perhaps $`o_{\mathcal{T}}`$, and any other run on releases counts as part of Up. $B'$ is made from $`o_{\mathcal{S}}`$ without knowledge of $\mathcal{T}$.

Validators would query many points with or without merging, and we leave those out of the count. Let Pub be a fixed algorithm that reads the public parts of the whole pool. It may also run a fixed algorithm Lone on each single release, and none of its other calls evaluates an item, in the sense of Section 3. Its points are the *free* points, and we write Pub for that set too. The mean number of *added* points is $v'=\mathbb{E}|q(B')-\mathrm{Pub}|$. Here we count only the domains of $G$ that Mk uses, and nonces are sent whole, so that V searches for none.

Let $`Z_{\mathrm{pub}}`$ hold the points of $N'$ runs of Pub on the batch with the rest of the pool redrawn, and those of reruns of Lone. For a member $a$, put

```math
R_a=Z(a)\cup Z(\mathcal{T}-a)\cup Z_{\mathrm{pub}}.
```

These are the points that can be reproduced from $a$ alone, from the other members alone, or by Pub. What remains of $Y$ joins $a$ to the others. In the lemma, think of $J_y$ as the releases without which the merger would almost never query $y$.

**Lemma 3 (joint points).** Assume (H1) to (H4). Each point $y$ has a set $J_y\subseteq\mathcal{S}$, fixed by the oracles and $`o_{\mathcal{S}}`$, such that for $a$ uniform in $\mathcal{T}$, the set $q(B)$ meets $Y-R_a$ with probability at most

```math
\eta=\varepsilon+\mathbb{E}\sum_y\frac{\varphi(J_y)}{pn}+2\sqrt{\frac{mnv'}{p\mathrm{e}N}}+\frac{Lm}{2\mathrm{e}N}+\frac{m}{\mathrm{e}N'},\qquad\varphi(J)=|J|\min(p^{|J|},p/L),
```

where $y$ ranges over $q(B')-\mathrm{Pub}$. For $p\le 2/3$, the second term is at most $2pv'/n$. The part of the sum with $|J_y|\ge 2$ may be replaced by the mean over $a\in\mathcal{S}$ of $\sum_J p^{|J|-1}$, where $J$ ranges over the distinct sets that are minimal under inclusion among those $J_y$ that contain $a$.

The last three terms shrink as the reruns grow, so the one to watch is $2pv'/n$. For a batch of 64 in a pool of 1,024, it is $3/8$ at three added points per payment, and 1 at eight.

*Proof.* Replace $B$ by $B'$, at a cost of $\varepsilon$. By Lemma 1, some point of $Y$ lies in Pub but outside $`Z_{\mathrm{pub}}`$ with probability at most $m/(\mathrm{e}N')$, which leaves the added points. Given $`o_{\mathcal{S}}`$ and the oracles, batches and Mk's runs on them are independent of $B'$. Write $`Y_{\mathcal{T}}`$ for the points of a run on $\mathcal{T}$, let $\mathcal{T}'$ be an independent batch, and put

```math
\pi_y(a)=\Pr[a\in\mathcal{T},\ y\in Y_{\mathcal{T}}-R_a],\qquad\nu_y(a)=\Pr[a\notin\mathcal{T}',\ y\in Y_{\mathcal{T}'}].
```

These are probabilities for fixed $`o_{\mathcal{S}}`$ and oracles. The probability that we want is at most the mean of $`\sum_{y,a}\pi_y(a)/(pn)`$, over added points $y$. We bound $\pi_y(a)$ in two ways. Each has an error term that sums over all points $y$, added or not, and there we average over $`o_{\mathcal{S}}`$, so that releases are fresh draws.

(i) A point that is often queried without $a$ is seldom outside $Z(\mathcal{T}-a)$. Indeed, given everything but $o_a$, the run on $\mathcal{T}$ is distributed like the reruns of $Z(\mathcal{T}-a)$. So Lemma 1, applied to the points of $`Y_{\mathcal{T}'}`$, gives $\mathbb{E}\sum_y\pi_y(a)\nu_y(a)\le pm/(\mathrm{e}N)$. For a threshold $\theta$, let $`J_y=\{a:\nu_y(a)<\theta\}`$. The pairs with $a\notin J_y$ then have total mean weight at most $npm/(\mathrm{e}N\theta)$. For the others, the probability that $`y\in Y_{\mathcal{T}}`$ while $J_y\not\subseteq\mathcal{T}$ is at most $n\theta$, so $\pi_y(a)\le p^{|J_y|}+n\theta$.

(ii) A point that many batches around $a$ share is seldom outside $Z(a)$. Take $L$ batches that meet only in $a$. Given the run on one, the run on another is distributed like the reruns of $Z(a)$. So the mean number of times that two of them share a point outside $Z(a)$ is at most $\binom{L}{2}m/(\mathrm{e}N)$. Apart from those cases, at most one of the $L$ batches counts $y$. Hence $\pi_y(a)\le p/L$, up to an excess whose sum over $y$ is $p/L$ times that mean.

Add up, divide by $pn$, and choose $\theta$ to balance $m/(\mathrm{e}N\theta)$ against $v'n\theta/p$. For $p\le 2/3$ we have $\varphi(J)\le 2p^2$, since $L\ge 1/(2p)$, and $jp^j\le 2p^2$ for $j\ge 2$. Finally, given $a\in\mathcal{T}$, if some $J_y$ that contains $a$ lies inside $\mathcal{T}$, then so does a minimal one. ∎

Luck can be substantial when the batch is most of the pool. A *canonical* merge tree is one fixed by the block's list of payments, such as a trie on the releases' names, and it falls under (H4). We [simulated](../../code/zero-knowledge/untraceable-steps-barriers/merge_floors.py) a four-way trie on 910 payments. A member is *served* if the lowest merge proof above it in the pool's trie is also in the batch's trie.

| Batch's share $p$ of the pool | 0.5 | 0.9 | 0.99 |
|-|-|-|-|
| Share of members served | 0.18 | 0.75 | 0.97 |
| The lemma's term, the mean of $p^{\vert J\vert-1}$ | 0.26 | 0.78 | 0.97 |
| Share of the pool's merge proofs reused | 0.07 | 0.58 | 0.92 |

Payments on one shared chain are not independent, as (H4) requires. We can sketch a way to cover them: draw the other members from a trapdoor-free simulator with error $\varepsilon_B$, and read $J_y$ and $v'$ on simulated members. Then $\eta$ grows by $3\varepsilon_B$. Theorem B, [itself a sketch](../systems/logged-ledger-theorems.md), supplies such a simulator for a chain with no upgrades, or with upgrades that keep its timing and capacity, on a schedule fixed in advance.

## 2. Rerandomizing, sync services and thresholds

### Rerandomizing

A zero-knowledge proof in the random-oracle model is usually simulated by programming a few fresh points. A validator that queried none of them would accept the simulated proof, which was made with no witness. So it must query one, and that point marks the proof for good.

To make this precise, let a *session* make a release $O$ from a secret and public inputs $I_0$. These hold the statement and everything else that Up reads besides $O$, such as *ports* fixed in advance (values that a proof shares with its parent, off chain). We need two hypotheses, both about true statements only, and both for $Q$ queries, where $Q$ covers the runs in the proofs below.

**(Prog)** A simulator with no trapdoor makes $O$ from $I_0$ and programs a set $`Y^{*}`$ of at most $m$ points, aborting if one was queried or programmed before. An observer tells it from a real session with advantage at most $\varepsilon_z$. The observer may query $G$ before and after, and holds everything but this session's secret and randomness. In Corollary 4 that includes an earlier release on the same inputs, so each session's points must be new.

**(Hard)** Given a sampled $I_0$ alone, nobody makes V accept a block that covers the statement, except with probability $\varepsilon_w$.

**Corollary 4 (rerandomizing).** Assume (H1), (H2), (Prog) and (Hard). Let $O_0$ and $O_1$ come from two sessions on the same inputs, and let $B=\mathrm{Up}(I_0,O_i)$. In $N+N'$ runs, a holder of $I_0$ and $O_0$ finds $i$ with advantage at least

```math
1-\gamma-\varepsilon_w-3\varepsilon_z-\frac{m}{\mathrm{e}N}-\frac{Nv}{\mathrm{e}N'}.
```

*Proof.* The tester learns which points follow from $O_0$, and discards those that would follow from any release. Let $E$ be the union of V's points over $N$ runs of Up on $O_0$. Let $E'$ hold all points of $N'$ runs of the simulator, Up and V, each on its own patched copy of $G$; the tester then queries $G$ at all of them. It answers 0 exactly if $q(B)$ meets $E-E'$.

Let $i=0$. Query $E'$ first, and then simulate $O_0$. The simulator aborts or V rejects with probability at most $\gamma+\varepsilon_z$. If V accepts and misses $`Y^{*}`$, it also accepts under the unpatched $G$, which is a win against (Hard). Otherwise $q(B)$ holds a point of $`Y^{*}`$. That point is outside $E'$, as there was no abort, and by Lemma 1 it is in $E$ except with probability $m/(\mathrm{e}N)$. Returning to a real $O_0$ costs $\varepsilon_z$.

Let $i=1$. Make $O_0$, $E$ and $E'$, and then simulate $O_1$, at a cost of $\varepsilon_z$. If we ignore its abort, the making of $B$ is distributed like the $N'$ runs, and Lemma 1 applies to the $Nv$ points of $E$. ∎

A [small simulation](../../code/zero-knowledge/untraceable-steps-barriers/tester_toys.py) runs this tester, and the service of Corollary 5, on toy schemes.

A scheme escapes (Prog) if proving again reuses the same points, whether or not the bytes are equal. So does a proof that uses no oracle and is [simulated with a trapdoor, advice or a superpolynomial search](ideal-real-privacy-lifting.md). Points can also be *posted*, that is, put on chain whether or not they end up being used, and then $B$ may depend on both releases.

Another way out takes *round trips*, in which a party waits for a reply. A *clock* is a service that hashes many wallets' digests into shared roots, round by round, so that sessions under the same roots have the same points. Up then reads other wallets' releases, which depend on those roots, so $I_0$ is not fixed in advance. This helps only if a session really shares its roots. Suppose that Up and V allow a clock with one wallet, and that the clock serves each of the two sessions alone. Count wallet and clock as one session, and let $O$ include the roots. Then Up reads only $I_0$ and $O$, so if (Prog) and (Hard) hold for this joint session, Corollary 4 applies as it stands. A clock that also holds $I_0$ and $O_0$ finds $i$. Sessions that share their roots with other wallets lie outside the corollary.

For the logged design, the corollary's conclusion is plain, because validators query every stub. What it adds is that, while (Hard) holds, no keyless processing of $I_0$ and $O$ alone that keeps the oracle out of circuits could hide such a proof from somebody who holds both. Here is a sketch of why the group proofs fit, in the notation of [the design's theorems](../systems/logged-ledger-theorems.md) and their [supplement](../systems/logged-ledger-theorems-pruning.md):

- Put the approval proofs in $I_0$. Put the first stage's ports $\nu$, $\mathsf{tg}$ and $\mathsf{ce}$ in $O$, since they depend on the proof's seed $fr'$. These ports carry the witness, encrypted under a key that only the prover holds, so the simulator draws them at random, for one more PRF term. The payment's statement in $I_0$ stays true, although together with the random ports it has no witness.
- With a fresh $fr'$, (Prog) follows from hop (3) in Section S8 of the supplement. A repeated $fr'$ gives equal bytes.
- (Hard) holds under the design's own validator for spends whose *plan*, the payment as laid out for approval, is *private*: prepared and proved unobserved. This follows from the proof of Lemma S7.2, or from the proof of the extraction theorem, Theorem M, and the one-wayness of the hash on secret keys. Like that lemma, we leave out deposits on the ring route, which show a blind.

Approval proofs do not meet (Prog), since the same request and firmware give the same bytes. Proposition 22 deals directly with those made with an account's honest keys, under the design's own validator only.

### Sync services

A sync service is a maker like any other. If it cannot tell its client's payment from a stranger's, Lemma 2 applies, and the service can be left to answer its own queries.

**Corollary 5 (sync).** Assume (H1) to (H3) and supply integrity, except that Up may hold the wallet's keys. Let Mk be a keyless service, let $I$ be the chain and the leak, and let the wallet's request be samplable from $I$. Let $B'$ hold a stranger's payment with the same leak. Then V queries a point of $Y-Z(I)$ with probability at most $\eta=\varepsilon+v/(\mathrm{e}N)$.

Suppose also that a list, or tags on the points, tell the service $Y_0$: here, the points queried in making the chain, the request, the wallet, Up's other inputs apart from $O$, and the reruns' requests. Let the service answer the rest of $Y-Z(I)$ from private randomness, and send the table of those answers along. Then V accepts except with probability $\gamma+\eta$, and a false block is still accepted with probability at most $\varepsilon_s$.

*Proof.* The distinguisher of Lemma 2 never runs Up, so it does not need the wallet's keys. Whatever table is sent, V judges the block under the true $G$, so the service and Up together are just one attacker on supply integrity. ∎

So soundness needs none of the service's own points. That falls short of a proof system with no oracle, since points queried earlier are still used, and those of the reruns act as a reference string drawn after the chain and the leak. Its verifier is Up together with V, which is slow and holds the wallet's secrets. The table is also long, and whether a short key could replace it is open.

If requests can only be simulated, with no trapdoor, the sketch is to add the simulator's error and rerun on patched oracles, as in Corollary 4. (Theorem B does not supply this simulator, as it covers no requests to a service.) Posted points fall outside (H3), and so does a service that hides a client only among its own clients. Round trips fall outside (H2), and an oracle evaluated under an add-on falls outside (H1).

### Hiding the number of signers

A shared account has a list of keys, its *seats*, and a threshold $t$ of them must sign each *bundle*, the shielded part of a transaction. If each signer sends a proof of its own, the reasoning of Corollary 4 makes validators query at least as many points as there are signers.

**Corollary 6 (thresholds).** Assume (H1) and (H2), except that Up may hold any secret but the signers'. Let $t$ signers run sessions in turn. Let (Prog) hold over oracles patched earlier, and let (Hard) hold for each signer against holders of all the other signers' secrets and Up's. Then $|q(B)|\ge t$ except with probability $\gamma+t\varepsilon_w+t(t+1)\varepsilon_z$.

Suppose further that blocks of $k$ bundles with no signer in common are complete for all thresholds up to $`t^{*}`$, and that changing one threshold can be detected with advantage at most $\varepsilon$. Then a block so made has $`|q(B)|\ge kt^{*}`$, except with probability $k\varepsilon$ more than the error above at $`t=kt^{*}`$.

*Proof.* Simulate all sessions, at a cost of $t\varepsilon_z$. A simulator aborts or V rejects with probability at most $\gamma+t\varepsilon_z$, and with no abort the programmed sets are disjoint. V accepts and misses signer $j$'s set with probability at most $\varepsilon_w+(t-1)\varepsilon_z$: ignore $j$'s abort, make the other sessions real again, and use (Hard). For the second part, anybody can count $q(B)$, so raise the thresholds to $`t^{*}`$ one at a time. ∎

Here (Hard) says that $t-1$ signers, the host and the block provers together cannot steal. So if a block may consist of such bundles alone, hiding thresholds up to $`t^{*}`$ takes $`t^{*}`$ points per bundle, counted over the block. This is only a count. It does not tie a point to each signer, it includes points that validators query anyway, and it forces nothing on the logged design. There a bundle of $C$ groups shows $C$ and has at most $\min(C,16)$ signers. Even with one signer it has $7\lceil C/8\rceil+3\min(C,2)$ points, which is ten for one group and always more than $\min(C,16)$.

Signers who combine their shares, and signatures checked inside circuits, fall outside (Prog), and signing in rounds falls outside (H2). The count also does not cover points posted unlinkably in other blocks, or a padded pool of points that serves a capped number of shared accounts. Other pages give related counts for [audits of supply](../commitments/named-spends-nizk.md) (Theorem 8 there) and for [proofs of absence](../sets/absence-oracle-floors.md).

## 3. An ideal world

So far we know that a traceless maker can answer its own queries. We would like to conclude that it can forge its proofs. For that we need a model in which a proof is sound exactly as far as its challenge is out of the prover's hands, and in which no hash that a circuit can compute will put it there.

The world $\mathcal{W}$ consists of stateless tables. A proof in it is two opaque strings: a *label*, sent before the challenge, and a *token*, which answers it. They play the parts of stub and body. A proof has one challenge, where the logged design's approval, group and merge proofs have three to eight. A circuit, label and challenge have just one valid token. For a string, $|\cdot|$ is its length in bits.

- **Hashes.** Besides $G$ there is a random $H$, with a separate domain for each use. For a scheme that uses a block cipher, one domain holds a random permutation for each key, with its inverse.
- **Proofs.** For a circuit $C$, witness $w$ and salt $s$, the label $\sigma=\mathrm{Com}(C,w,s)$ is random. The token at challenge $\rho$ is a random $\beta$-bit string $F(C,\sigma,\rho)$, and $\mathrm{Rsp}(C,w,s,\rho)$ returns it if $C(w)=1$. Chk tests a token, and needs only a digest of $C$. Outside Brk, nobody calls $F$ directly.
- **The add-on.** This is a table tbl, of any distribution independent of the above, with a procedure $\Gamma$ that may use tbl, $H$, Com, Rsp, Chk and Sim. We have ideal homomorphic encryption, NIZKs and obfuscation in mind; whether they all fit this form is an open question.
- **Circuits.** These have gates for $H$, Chk and $\Gamma$, but never for $G$.
- **Forgery.** $\mathrm{Brk}(P)$ runs a program $P$ and returns its log. $P$ may call Rsp, Chk, Brk and every table but $G$ and $F$. It may also call $\mathrm{Fake}(C)$ for a label with no witness, which is a random function of $P$ and an index, and it may call $F$ on its own fake labels. $P$ takes no input, and the labels of a program that it runs through Brk are not its own.
- **Simulation.** $\mathrm{Sim}(C,\rho,s)$ returns a label, which is a random function of $(C,\rho,s)$, and its token at $\rho$. Anybody may call it.

Attackers on supply integrity and spend authority hold Brk, and also tbl, which fixes every trapdoor of the add-on. D holds neither. A call costs 1 plus everything that it evaluates, and we count in this way an attacker's calls $T$, the budget $Q$, and the calls $Q_1$ of Up and V. Section 1 still holds: points are still inputs to $G$, and wherever we fixed the oracles we now fix all the tables.

Sections 4 and 5 apply to schemes that use $G$, $H$, a succinct public-coin argument for circuits with $H$ gates, and an add-on, all as black boxes. The scheme's safety proof must relativize and rest on Lemma 7 below. Its hiding, (H3) and (H7) below, is a hypothesis about the scheme as it runs in $\mathcal{W}$. The appendix gives schemes that meet all the hypotheses there.

The first two lemmas show that Brk has just the strength that we wanted.

**Lemma 7 (soundness in $\mathcal{W}$).** Against $T$ calls, even with Brk and tbl, $H$ is collision resistant, one-way and a PRF, and the cipher is a PRP. If a challenge is drawn after $(C,\sigma)$, or is $G(C,\sigma)$, then producing its token needs a logged call of Rsp on a witness, except with probability $T(2^{-|\rho|}+2^{-|\sigma|}+2^{-\beta})$ per try.

*Proof.* Sample the tables lazily. Since nested calls are charged, $H$ is a random function called $T$ times. Programs and calls of Sim that ran before the challenge gave at most $T$ tokens, each of which is at that challenge with probability $2^{-|\rho|}$. A later run of an old program repeats its calls. New programs, and new calls of Sim, give new labels, each equal to $\sigma$ with probability $2^{-|\sigma|}$. Any other token is a guess. ∎

**Lemma 8 (challenges need $G$).** In $\mathcal{W}$, if the challenge is computed from $\sigma$ by a circuit without $G$, then a holder of Brk can forge the proof.

*Proof.* One program fakes a label, computes the challenge and calls $F$. ∎

So, by construction, the argument of $\mathcal{W}$ does not merge by itself. A circuit can check a token, but cannot derive a sound challenge for it.

### Planting a false witness

To see what a block must check, we take one hash call that a payment depends on, and let an attacker pretend to know its preimage. The attacker runs the honest scheme inside that pretense, and uses Brk to turn the maker's proofs into ones that really verify. Validators must still reject the result. So something after the maker must look at the original evidence again.

**(H5)** Parties read the chain as a string. The errors $\gamma$ and $\varepsilon$ hold however the string and a valid witness are made, in $Q$ calls without tbl, as long as each secret of the witness that D is not given keeps $\kappa$ bits of min-entropy given D's inputs, the string holds nothing computed from such a secret beyond what earlier honest use of the ledger puts on chain, and the blinds of new notes are drawn afresh. A *plant* is a call $H(u)=z$ in the relation being proved, where $z$ is in the statement or is hashed up to a value on chain. The preimage $u$ is drawn from a samplable distribution, independently of the tables. It has $\kappa$ bits of min-entropy given the chain, the statements and tbl, and only the run that makes the release reads it.

**(H6)** A holder of tbl and Brk gets V to accept the statement with probability at most $\varepsilon_s$ in two cases. Either $z$ is the hash of somebody else's spending key $\mathsf{ask}$, and its owner has approved nothing (spend authority). Or $z$ is the holder's own note commitment, of value 0, and the statement needs an opening $u$ of greater value (supply integrity). The holder itself makes the rest of the statement and witness, of the type in play, and that includes every other value that is computed from $u$. The results below concern plants of these two kinds.

**(H7)** The logs of the scheme's keyless parties, with circuits unrolled as far as their $\Gamma$ gates, contain the call $H(u)$ with probability at most $\varepsilon_h$.

Fix a *real set* $R$, the points at which the attacker will use the true $G$. It is one of $Z(I)$, $Z'$ and $R_a$, and $\eta$ is the matching error from Section 1. *Phase 1* consists of the runs that make $R$ and the inputs counted in $Y_0$. Mk's own run is not part of it.

Next we name the evidence. A call of Com or Rsp on $(C,w)$, even inside $\Gamma$, *evaluates* everything that $C(w)$ calls or evaluates. *Items* are defined inductively: $u$ is one, and so is every token on a label in $\Lambda$, the set of labels whose Com call lies in phase 1 and evaluates an item. A call is *on* an item if it is $H(u)$, or a call of Chk that tests the item under its own label and challenge. For example, the token of the wallet's proof is an item, and a merge proof that checks it evaluates that item. Put

```math
\mathsf{sh}=1-\gamma-\eta-\varepsilon_s-Q^22^{-\min(\beta,|\sigma|,|z|,\kappa,|s|)},
```

where the last term pays for lucky guesses. This will be the share of a merge's members whose evidence is checked again.

**Lemma 9 (planting).** In $\mathcal{W}$, assume (H1) to (H6). Count as items also the tokens returned by those of Up's new Rsp calls that evaluate an item. Then with probability at least $\mathsf{sh}$, V makes a call on an item or evaluates one.

*Proof sketch.* The attacker draws $\tilde{u}$ as an honest party draws $u$, and patches its own copy of the tables so that $H(\tilde{u})=z$.

1. It runs phase 1 on the true $G$ and Com. The true Rsp would refuse its witness, so it makes up the tokens on $\Lambda$ and patches Chk to accept them. It runs $\Gamma$ itself, from tbl, so that $\Gamma$ sees the patches too.
2. It runs Mk inside one call of Brk, with the patches and phase 1's part of $G$ wired in, and private randomness for the rest of $G$. Each new label that evaluates an item is faked, so its tokens are true ones. If Mk asks for a token on $\Lambda$ at a new challenge, that token is made up as in step 1.
3. It runs Up on the patches, with Mk's answers on $Y$. If Up repeats a call of Com or Rsp whose answer was made up in phase 1 or faked for Mk, it gets the same answer again. The attacker makes up the answers to Up's new Rsp calls that evaluate an item.

Every answer is fresh and uniform, so apart from lucky guesses this is distributed as an honest run on the patched tables. If V accepts, misses $Y-R$ and meets no item, then it also accepts on the true tables, against (H6). ∎

**Lemma 10 (counting).** In $\mathcal{W}$, a call of Rsp that returns an item evaluates an earlier one. So the item of Lemma 9 leads back to a *source*, an item that no call after Mk returned. Fix the message $O$, and consider members of whom Up gets nothing else, apart from statements made before any call of Rsp. Set aside the runs in which a token was guessed before Up ran, or two different calls gave the same label, which the last term of $\mathsf{sh}$ covers. Then those of their sources that are tokens are guesses. Among $\tau$ members, $k$ distinct guesses of $\beta$ bits are right with probability at most $(Q_1\tau 2^{-\beta})^k$.

*Proof sketch.* Name the $k$ calls of Chk and the $k$ members. Each call names a label and a challenge, so one value is right for it, and that value is fresh and uniform. ∎

This is how Section 4 turns a share of members into a length: a message that lets Up produce $k$ such tokens needs about $k(\beta-\log_2(Q_1\tau))$ bits.

But a source need not be a token on $\Lambda$. It can be $u$ itself, which a release might carry under an add-on's encryption. Then $H(u)$ is called in one of three places:

- *Log:* in the log of Up or V, unrolled as in (H7), which bars this case.
- *Gate:* inside $\Gamma$, called by V or within one of Up's proofs.
- *Print:* inside a direct call of $\Gamma$ by Up, such as one that outputs tokens.

We write $\mathsf{gl}$ for the share of the gate and print cases. For a spending key, a safe scheme must avoid all three. Here *theft* is the first case of (H6), except that the holder also gets the release that the owner approved, and wins with a statement on $z$ that the owner did not approve. We take statements to name a payee, which whoever knows $\mathsf{ask}$ can choose.

**Lemma 11 (spending keys).** In $\mathcal{W}$, assume (H2) and (H5), and let $u=\mathsf{ask}$. Suppose that a keyless party, given the approved release, can sample the other inputs of Up and V, as under (H4). The probability that any of the three cases occurs is at most the probability of theft plus $\gamma$.

*Proof sketch.* A holder of tbl runs Up, V and $\Gamma$ itself on the approved release, and reads $u$ from its log. It makes the rest of a statement and witness that pay itself, and releases them. The owner could have made these without tbl, so by (H5) they are rejected with probability at most $\gamma$. ∎

### Why attackers hold the trapdoors

If safety were allowed to rest on the add-on, then the add-on could simply be a proof system that merges.

**Remark (tbl is needed).** Suppose that $\varepsilon_s$ covers only attackers that reach tbl through $\Gamma$ alone, inside Brk too. Then Lemma 9 and Theorems 12 and 13 are false.

*Proof.* Let tbl be a random function from sets of statements to $\beta$-bit tags, and give $\Gamma$ four calls. Leaf evaluates the relation, a circuit with $H$ gates, on $(x,w)$, and returns the tag of $`\{x\}`$ if it holds. Test checks the tag of a set. Join takes two sets with valid tags and returns the tag of their union. Cut takes a set with a valid tag and returns the tag of a subset.

A release is a statement with its tag. Mk sends the tag of the batch, Up joins or cuts, and a block lists its statements in sorted order with their one tag. No honest party queries $G$, and a block depends on its statements alone, so $\gamma=\varepsilon=\eta=0$ for both merges and cuts.

For safety, sample tbl lazily. In $T$ calls, a tag that no call returned for its set passes with probability at most $T2^{1-\beta}$. Otherwise, by induction on the calls, each member of a set whose tag passes went through Leaf with a witness. So $\varepsilon_s$ is at most that term plus the probability of inverting $H$ or finding a collision (Lemma 7), and $\varepsilon_h$ is the probability of guessing $u$.

Yet Up and V evaluate no item, $\mathsf{gl}=0$, and $|O|$ is $\beta$ for merges and $\beta+\tau|x|$ for cuts, where $O$ also carries the statements. If $|x|\le\beta/4$ and $\log_2(Q_1\tau^2)\le\beta/2$, the bound of Theorems 12 and 13 is about $\tau\beta/2$ or more, which exceeds both for large $\tau$. ∎

This $\Gamma$ is an ideal argument that merges by itself, in the spirit of [Chiesa and Tromer](https://conference.iiis.tsinghua.edu.cn/ICS2010/content/papers/25.html)'s signed oracle for proof-carrying data (2010). A holder of tbl can forge its tags, so under (H6) as stated $\varepsilon_s=1$ and our bounds are vacuous for it. Results 12 to 19 therefore say nothing about add-ons of this kind, which are the subject of [the chapter on recursion](../../07-recursion.md).

## 4. Merges and cuts

A merger that leaves no trace cannot vouch for its members, apart from the lucky ones of Lemma 3, so somebody after it must see their own evidence. If that evidence can arrive only in the merger's message, the message must be long, since tokens are random strings.

A member's *own* items are those that owe nothing to the pool's other releases, such as its preimage $u$ and the token of its wallet's proof. Throughout, $|O|$ is the length of the longest message, $\lambda\ge\log_2(2\tau)$ is a slack term, and a bound is claimed only where both of its factors are positive. Work is counted as in $\mathcal{W}$, where every call of Rsp evaluates its circuit again.

**Theorem 12 (merges).** In $\mathcal{W}$, assume (H1) to (H7), and take $\mathsf{sh}$ with the $\eta$ of Lemma 3. For a mean share of at least $\mathsf{sh}$ of the members, Up or V evaluates one of the member's own items again, even if Up holds all the releases. Suppose also that Up gets nothing of the batch but $O$, stubs included, and statements made before any call of Rsp. Then

```math
|O|\ge((\mathsf{sh}-\mathsf{gl}-\varepsilon_h)\tau-2)(\beta-\log_2(Q_1\tau))-\lambda.
```

If the plant is a spending key, used once by a signer that proves knowledge of it as in the logged design, then $\mathsf{gl}$ is at most the probability of theft plus $\gamma$.

*Proof sketch.* Plant at a uniform member $a$, with $R=R_a$ and the $\eta$ of Lemma 3. Apart from Lone, Pub evaluates no item, so the labels in $\Lambda$ come from runs that read no release of the pool but $o_a$. Barring guesses, distinct members therefore have distinct items. On average, at least $(\mathsf{sh}-\mathsf{gl}-\varepsilon_h)\tau$ members have an own token as their source, so with probability at least $1/\tau$ their number falls short of this by at most one. Apply Lemma 10 and a union bound over messages. The last claim is Lemma 11. ∎

To illustrate the bound, [we compute it](../../code/zero-knowledge/untraceable-steps-barriers/merge_floors.py) with $\mathsf{gl}$ and the scheme's errors taken as zero. The pool has $n=1{,}024$ payments, each adding three points. We assume that a run of Mk or Pub costs at most $2^{19}$ calls per member, counted as in $\mathcal{W}$, and take this as the bound $m$ on points too. Then $Q=2^{96}$ calls pay for $N=N'=Q/(8m)$ reruns.

| Batch | $m$ | Lemma 3's second term | The bound, in bodies | At 109 kB each | At 30 kB each | The logged design hands on |
|-|-|-|-|-|-|-|
| 64 | $2^{25}$ | $3/8$ | 37.8 | 4.1 MB | 1.1 MB | 0.3 MB |
| 512, equal sets | $2^{28}$ | $1/3$ | 335.1 | 36.5 MB | 10.1 MB | 0.8 MB |
| 512, nested sets | $2^{28}$ | $1/2$ | 249.8 | 27.2 MB | 7.5 MB | 0.8 MB |

The first row uses the bound $2pv'/n$, which at three points per payment reaches 1 at $p=1/6$. The others need the last clause of Lemma 3, and suppose that the added points belong to $n/3$ merge proofs, and that within each one the sets $J_y$ have two or more members and are equal or nested.

The figures depend on $Q$ in both directions. The errors must be small against that many calls, and with fewer reruns the bound drops. The first row gives 35.0 bodies at $Q=2^{88}$ and 26.1 at $2^{84}$, and the three rows are void below about $2^{80.6}$, $2^{83.3}$ and $2^{84.2}$. The table also leaves out the last term of $\mathsf{sh}$, which at $Q=2^{96}$ is at most $2^{-64}$ if $\beta$, $|\sigma|$, $|z|$, $\kappa$ and $|s|$ are all 256 or more. If the least of them is 192, the first row still gives 37.0 at $Q=2^{92}$. If it is 165 or less, as with 16-byte salts, that row is void at every $Q$ for this choice of $N$.

The theorem leaves $\beta$ free, so we borrow sizes from [the logged design](../systems/logged-ledger-theorems-stages.md) (Section S10 there), where a merge proof on one input takes 109 kB. If the scheme has an add-on, we rule out the gate and print cases only for spending keys that are used once, so only their 30 kB approval proofs are forced. The design's own merges, which do leave a trace, [hand on](../../code/systems/logged-design/bytes/tables.py) 232 kB plus 1.2 kB per payment.

In the other direction, it is enough to hand on all $\tau$ labels and tokens, and to check them inside the block proof (Proposition 25). There the merger makes no query, so $\mathsf{sh}$ is close to 1, and the theorem's bound is met up to two tokens, the labels and the logarithmic terms.

### Cutting down to one member

A block that is cut down to one member must look like a block made from that member alone. Luck no longer helps, so the batch may have any size.

**Theorem 13 (cuts without the removed releases).** In $\mathcal{W}$, assume (H1) to (H7), where Up cuts $O$ down to any one member and $B'$ reads that member only. Let Up get only $O$ of the batch. Then the bound of Theorem 12 holds for every $\tau$, with the $\eta$ of Lemma 2 and with $Q_1\tau$ in place of $Q_1$. Here $\mathsf{gl}$ and $\varepsilon_h$ refer to all $\tau$ cuts run as one, so that a member counts if any cut calls $H$ on its $u$.

*Proof sketch.* Plant with $I=a$, run all $\tau$ cuts from the same $O$, and count as before. ∎

### Dense batches

When the batch is most of the pool, a canonical merge tree lets the block reuse much of the merger's work. But the merger does not know the rest of the pool, and a newcomer could part almost any member from its neighbor in the tree. Few members are parted in any one block, yet the message must be ready for every case.

To state this, call a label of Mk a *face* on a member $a$ if it is made on an own token of $a$ (Lone's included) and an item of another member. The other members below it are the *partners* of $a$. In a tree, the one face on $a$ is the lowest merge proof that joins $a$ to anybody.

**(H8)** D also holds $`o_{\mathcal{S}}`$ and Mk's randomness. Up gets only $O$ of the batch, and in Theorem 15 the removed release. Mk calls Com outside $\Gamma$ and checks tokens by gates. Each member has at most $r$ faces. Finally, take any token on a label of Mk that is evaluated for $a$, by V or by Up on the way from V's item to its source (Lemma 10). Unless it is an own token of $a$, there is a face on $a$ below it that $B$ names in full.

The logged design does not meet (H8), since its merge proofs share Merkle roots on chain, and these name no face in full.

**Theorem 14 (dense batches).** In $\mathcal{W}$, assume (H1) to (H8). Fix $\delta$, and put $`N_{\delta}=2\lambda/\delta`$, $\bar{p}=1-p$ and $\bar{n}=n-\tau$. Take $\mathsf{gl}$ and $\varepsilon_h$ at $`Q_1N_{\delta}`$ calls, let $Q$ cover $1{,}200\ln(20/\varepsilon)/\delta$ runs of Up and V with $\bar{n}$ runs of Mk for each, and let $\varepsilon_s$ include the last term of $\mathsf{sh}$. Then

```math
|O|\ge((1-\mu-2(\gamma+\varepsilon_s)/\delta-\mathsf{gl}-\varepsilon_h)\tau-2)(\beta-\log_2(Q_1N_{\delta}\tau))-\lambda,
```

where $\mu\le 3.3\delta p/\bar{p}+(3.3\varepsilon p/\bar{p})^{1/2}$ if $r=1$ and $p\ge 1/2$. Otherwise $\mu\le 2.2\delta/\zeta^2+(2.2\varepsilon)^{1/2}/\zeta$, with $\zeta=\binom{\bar{n}}{r}/\binom{n-1}{r}$.

*Proof sketch.* Plant at $a$ with Mk inside phase 1, so that some token on $a$ is evaluated. Fix Mk's randomness separately for each possible batch, and first let $r=1$. Then $X=\mathcal{T}-a$ determines the face on $a$, and we write $\psi(X)$ for the least partner in it, in byte order. A *rival* of $X$ is a set $X-\psi(X)+x$, with $x\notin\mathcal{T}$, whose least partner is $x$.

Say that $X$ *errs* if $B$ does not name its face, or names a rival's. Either event exposes an own token of $a$. In the first no named face lies below the token evaluated, and in the second Up made the face, since Mk lacks $x$. Call $X$ *good* if it errs with probability below $\delta$ when $\mathcal{S}-\mathcal{T}$ is redrawn, and let $\mu$ be the share of good sets. D can test this by sampling, which adds a tenth to the constants. So we may pass to $B'$, where $X$ is good and errs with probability at most $\delta\mu+\varepsilon$.

Good sets are rare, because $B'$ cannot please two rivals. For $X_0$ of size $\tau-2$, fix the releases of $a$ and $X_0$. Let $\alpha$ be the probability that $X_0+x$ is good with least partner $x$, over a fresh release $x$ and Mk's randomness for that batch. Its mean is $\mu/(\tau-1)$. Releases are independent, so the number $k$ of such sets in the pool is binomial with parameters $\bar{n}+1$ and $\alpha$. They are mutual rivals, so at least $k-1$ err, and each good set has one $X_0$. Hence

```math
\delta\mu+\varepsilon\ge\frac{\tau-1}{\bar{n}+1}\mathbb{E}\max(k-1,0)\ge\frac{\mu^2\bar{p}}{3p},
```

by Jensen's inequality, since the mean given $\alpha$ is convex and at least $\binom{\bar{n}+1}{2}\alpha^2-\binom{\bar{n}+1}{3}\alpha^3$.

For general $r$, keep the least partner of each face, and let a rival be a uniform set of size $\tau-1$ whose least partners all miss $X$. Now $X$ errs if $B$ names none of its faces, or one of the rival's. By Cauchy–Schwarz given their common part, the two sets are good and miss each other's least partners with probability at least $\zeta^2\mu^2$, and then one errs.

Finally, planting fails with probability above $\delta/2$ for a share of at most $2(\gamma+\varepsilon_s)/\delta$ of the members. The others whose sets are not good are exposed by $`N_{\delta}`$ runs from the same $O$, each with $\mathcal{S}-\mathcal{T}$ redrawn. Count as before. ∎

So under (H8), with $\mathsf{gl}$ and the errors small, canonical merge trees save work but few bytes. A [script](../../code/zero-knowledge/untraceable-steps-barriers/clique_bound.py) checks the inequality above numerically, and the bound on $\mu$ against several rules for choosing partners.

We [evaluate the bound](../../code/zero-knowledge/untraceable-steps-barriers/merge_floors.py) at $n=910$ and $\varepsilon=2^{-46}$, the best case of Theorem B's bound on a full chain. For $r=1$, $\gamma+\varepsilon_s=10^{-6}$ and the best $\delta$, the terms in $\mu$ and $\delta$ together lose 1.5% of the batch at $p=0.9$ and 5% at $p=0.99$. At $2^{19}$ calls per member, as for Theorem 12, this needs $Q$ of about $2^{62.5}$ and $2^{61.1}$, and strings of at least 145 and 143 bits to keep the last term of $\mathsf{sh}$ below $10^{-6}$. Even at the least $\lambda$, the theorem takes $\mathsf{gl}$ and $\varepsilon_h$ over $`N_{\delta}`$ of about $2^{16}$ and $2^{18}$ runs, which can multiply them by as much.

The bound weakens quickly with $r$. At these two densities it is vacuous from $r=3$ and $r=2$ respectively, and from $r=7$ and $r=4$ however small $\gamma+\varepsilon_s$ is. How long the message must be in those cases is open.

One round trip, which (H2) forbids, changes the picture. [In a simulation](../../code/zero-knowledge/untraceable-steps-barriers/opened_proofs.py) of a binary trie, a block prover that fetches just the tokens it needs saves 68% of them at $p=0.9$ and 94% at $p=0.99$. On a four-way trie at the logged design's sizes, it saves 54% and 90% of the bytes.

### Removing one member

Can the message be short if Up removes only one member $b$, and is given its release? In a binary tree of deterministic merges, Up needs the tokens of the siblings along the path from $b$. A tempting trick is to send, for each merge proof, the XOR of its two children's tokens. Up then starts from the token of $b$, recovers its sibling, remakes their parent, and climbs. But the $\tau-1$ XORs and the top token come to $\tau$ tokens again.

**Theorem 15 (one cut, given the removed release).** In $\mathcal{W}$, assume (H1) to (H8) with $r=1$, where Up removes a uniform member $b$, given $o_b$, and $B'$ reads $\mathcal{T}-b$. Let each member point to a partner in its face, with at most $c$ pointing to any one. (This is possible if every face is made on 2 to $c$ own tokens.) Then the bound of Theorem 13 holds with $(1-c(\gamma+\varepsilon)-\varepsilon_s-\mathsf{gl}-\varepsilon_h)/4$ in place of $\mathsf{sh}-\mathsf{gl}-\varepsilon_h$, and with $\varepsilon_s$ as in Theorem 14.

*Proof sketch.* Plant as in Theorem 14. $B'$ names no label made on $b$, so neither does $B$, except with probability $\varepsilon$. The cut therefore exposes the members that point to $b$, and a member's partner is at most $c$ times as likely as a uniform $b$ to be a failing case. Now give Up the releases of a uniform half of the batch, and run each of their cuts from $O$. With probability $1/4$, a member is outside that half and its partner is inside. Count those members' tokens. ∎

If Mk's labels form a forest, we can sketch a bound of $\tau-1$ tokens. The XORs alone meet it, since for a cut Up can remake every parent and needs no top token. The sketch needs $`\tau(\gamma+\eta)+\tau^2\varepsilon_s<1/2`$, and leaves $\mathsf{gl}$ and $\varepsilon_h$ aside. By Lemma 2 with $I=\mathcal{T}-b$, the labels on $b$ are new and can be faked, so for every other member the cut evaluates an item that is free of $b$. Give Up the members that it does not yet know, one at a time. Each after the first uses up one guessed token, that of its lowest guessed ancestor.

## 5. Rerandomizing, hidden sync proofs and anchors

### Rerandomizing

Corollary 4 left a way out: make every proof of a payment use the same points. The next two theorems show what that runs into when two proofs have different witnesses, or when the signer does not cooperate. In both, Mk runs the wallet's program Rel, which makes a release. We add to (H5) that no Com or Rsp evaluates $u$ before Mk, and that Up holds nothing else made on $u$. For a key, this means its first use.

**Theorem 16 (differing secrets).** In $\mathcal{W}$, assume (H1) to (H3) in the mirror form, and (H5) to (H7). Let one statement have witnesses $`(w^{*},w_0)`$ and $`(w^{*},w_1)`$. Mk runs on the second, $B'$ comes from the first, and Up holds no release made on $w_0$. Let each $w_i$ hold a plant whose preimage has $\kappa$ bits of min-entropy given $`w^{*}`$, the other $w_i$ and tbl, and let (H6) hold for both plants at once. Then each such plant of $w_1$ is called again after Mk with probability at least $\mathsf{sh}$. Except with probability $\varepsilon_h$, this is in the gate or print case.

*Proof sketch.* Plant in both witnesses, with $R=Z'$. No label of phase 1 evaluates the plant of $w_1$, and no later party evaluates the items of $w_0$. So the source is the preimage in $w_1$. ∎

This says little about the logged design. Barring collisions, a statement there fixes the preimage of every plant, apart from throwaway keys, the blind of the key commitment $\mathsf{rk}$, and the key $\mathsf{ke}$ that encrypts the witness. And two proofs on the same witness need only have equal points. But a signer that wants to recognize its proof can change its salts.

**(H9)** In a run of Rel, no nested call of Com or Rsp evaluates $u$, and the maker knows which of its direct calls do.

**Theorem 17 (fresh or malicious randomness).** In $\mathcal{W}$, assume (H1) to (H3), (H5), (H6) and (H9); Up may hold tbl. Let Mk run Rel with the salts of those calls shifted by a fresh string. D is the signer, and $B'$ comes from another run of Rel on the same inputs $I$. (H3) need only hold when $O$ passes Up's tests, whose failure on honest releases counts in $\gamma$. Then each plant that meets (H6) is called again after Mk with probability at least $\mathsf{sh}$, where $\eta=\varepsilon+v/(\mathrm{e}N)$. For $u=\mathsf{ask}$, if the other inputs of Up and V can be sampled as in Lemma 11, the probability of theft is at least $\mathsf{sh}-\gamma$.

*Proof sketch.* Labels are random, so the run is distributed like an honest one until a shifted call is repeated, which evaluates $u$. Let $R$ come from $N$ reruns of Mk, as in Lemma 2. The shifted labels are new, so they are faked and have true tokens, and the calls above them hold fresh tokens. So $\Lambda$ is never met and the source is $u$. Apply Lemma 11. ∎

So a safe scheme of this kind cannot hide a key's first approval proof from a signer that picks its own salts. If Rel draws fresh salts anyway, an honest signer is enough.

Two kinds of scheme lie outside the hypotheses. In one, the key fixes the labels or trees, as when signatures are checked inside circuits. In the other, stubs are forced to be unique, and so are not rerandomized. For example, an extra proof for relays could show that every round was committed as prescribed, or an add-on could tag the canonical labels. [Quach, Tyner and Wichs](https://eprint.iacr.org/2025/1898) construct zero-knowledge proofs with a related uniqueness property.

### Hidden sync proofs

A note has a different nullifier in each *epoch*, a fixed span of blocks, and the nullifiers published in a closed epoch form a sorted Merkle tree, its *epoch tree*. The sorted list starts with the least value, at index 0, and ends with the largest, which also pads it. A leaf holds four consecutive entries, and adjacent leaves share one. Validators keep the nodes at one height, the *subroots*. To show that a note was not spent in that epoch, a *history read* finds the two neighbors between which its nullifier falls strictly, and hashes their leaf up to a subroot.

A sync service is meant to take these hash calls off the wallet's hands. If it leaves no trace, it could lie about any one of them. The *twin* of a call is the call at the same node when the note's nullifier replaces a neighbor.

**Theorem 18 (hidden sync proof).** In $\mathcal{W}$, assume (H1) to (H3) and supply integrity, for the parties of Corollary 5, with one service in all and one payment per block. As in the second stage, let statements and V reach the epochs before the anchor's only through subroots. Let parties read those epochs only as epoch trees. Both conditions leave aside the Merkle tree of notes, which all may read. Let parties read the chain as in (H5), and let $\gamma$ and $\varepsilon$ hold for every tree that (H5) allows. Fix a node, up to the subroot, on one history read, for a note of positive value that could have been spent in that epoch. Let the epoch hold $M$ nullifiers, those of other notes being uniform.

Then with probability at least $\mathsf{sh}-29\varepsilon_s-2^{-34}-1/M$, one of two things is evaluated, before or after the request, by a circuit of the wallet or a block prover, or by V on this block. One is that node's call or its twin. The other is a token of a proof that was also made for other notes.

*Proof sketch.* The attacker has spent the note in that epoch. In its copy of the tree, it replaces the recorded nullifier by a fresh neighbor in the same gap. That nullifier must lie in one leaf only, so its index must not be a multiple of 3. The attacker goes on only if a fixed rule, choosing between the nullifier's two neighbors, picks the new one, and then with probability equal to the gap's length over 30 times the mean length. The rule picks the lower neighbor unless that neighbor's index is a multiple of 3. A fresh neighbor has density one over the gap's length, which the last coin cancels. So the attacker goes on with a given copy with $1/30$ of the density that the copy has in an honest run, and this multiplies $\varepsilon_s$ by 30. The exceptions are the last gap, where the rule may find no neighbor, which costs $1/M$, and gaps over 30 times the mean, which cost $`481\mathrm{e}^{-30}<2^{-34}`$.

The attacker rehashes up to the node, and swaps the values of $H$ on the node's old and new inputs, which both count as items. This gives a well-formed tree on a uniform table, with the true subroot, and all parties but V run on it. Apply Lemmas 2 and 9 with the swap as the plant. If V accepts, the note is spent twice. ∎

Replies by private information retrieval fall under the theorem, and requests that can only be simulated are handled by the sketch after Corollary 5. Real work can be less than $\mathcal{W}$ counts: a service that hands on its whole codeword does save the wallet some, at a cost of megabytes.

### Hidden anchors

The same swap works in the Merkle tree of notes, whose root is part of the anchor. Here the twin of a call on the note's path is the call at the same node when another note fills the leaf.

**Theorem 19 (hidden anchor).** In $\mathcal{W}$, assume supply integrity and (H1) to (H3) in the mirror form, in the second stage and with one release per block. Take anchors $`\ell_0<\ell_1`$ that agree on their epoch index, on whether they stay valid into the next epoch, and on the type of proof. For a note of positive value, Mk is a wallet or a lifter that ends at $\ell_1$, and $B'$ comes from a release at $\ell_0$. Let all parties but V read the chain as in (H5). Let each call in the note tree name its height, and let statements and challenges read that tree only through its roots, apart from V's appending of new notes.

Then for each height $j$, with probability at least $\mathsf{sh}$, a later proof or V evaluates one of two things. One is a call of the note's path at height $j$, or its twin. The other is a token on a label that occurs in an input other than $O$, or is also made in the runs that start from $\ell_0$.

*Proof sketch.* The true leaf is the attacker's own. In its copy of the chain, it puts a note of greater value there, rehashes below height $j$, and redoes the headers. For every list of siblings that appears in its log, it swaps the values of $H$ on the two inputs at height $j$, which are the items. As calls name their height, the table stays uniform and all roots stay true. All parties but V run on this copy. Apply Lemmas 2 and 9 with $R=Z'$. If V accepts, a note outside the tree is spent. ∎

The [simulation of Section 2](../../code/zero-knowledge/untraceable-steps-barriers/tester_toys.py) also tests this swap and the rule of Theorem 18.

Near the root, V's appending meets the conclusion by itself. The next three limits on lifts need no ideal world.

**Proposition 20 (lifts).**

(a) Assume supply integrity, and let a release be liftable without keys across $k$ epochs, which hold $K$ blocks, with V accepting except with probability $\gamma$. Then throughout those epochs, a holder of an unmined release can find the block in which its note, of positive value, is spent, except with probability $\lceil\log_2K\rceil\max(\gamma,\varepsilon_s)$. If it can make forks at no cost, it finds the spend itself.

(b) Assume (H1) to (H3), with samplable blocks. Let a stranger lift $o$ at a block height $j$, reading only $o$ and the chain up to $j$, and let $B'$ be made from $o$ unlifted. Let $j$ be uniform among $K$ heights, even given $o$, $B'$, the chain and the oracles. Let $Y_j$ hold the points of its run, and $Z_j$ those of reruns that keep $o$ and the chain below $j$, and redraw block $j$. Let Pub use its own randomness, and read only $o$, the chain and the block being judged, all held by D. Then V queries a point of $Y_j-Z_j-\mathrm{Pub}$ with probability at most $\varepsilon+v'/K+Km/(\mathrm{e}N)$.

(c) Take a commitment to the root at position $i$ of a list, where each root names its position, with a *ticket* that anybody can lift to a position $j\ge i$. Lifting and testing read the list up to $j$. Let the two hide $i$, once lifted to $j$ on a list chosen in advance, with advantage at most $\varepsilon$, and pass only on lists that hold that root at $i$, except with probability $\varepsilon_s$. Then they form an *append-only signature*: anybody can turn the signature on a list into one on any extension of it. Given the signature on one list of $j$ roots chosen in advance, a signature on a list that lacks one of them is forged with probability at most $j(\varepsilon+\varepsilon_s)$.

*Proof sketch.* (a) Truncate the chain at a candidate block, lift, and run V. It accepts before the spend, except with probability $\gamma$, and rejects after it, except with probability $\varepsilon_s$. Search by halving. (b) Pass to $B'$, and consider a lift at each of the $K$ heights. For $`j<j'`$, given $o$, the chain below $j'$ and $Y_j$, the lift at $j'$ is distributed like the reruns of $`Z_{j'}`$. So by Lemma 1, two of the $K$ sets $Y_j-Z_j$ share at most $m/(\mathrm{e}N)$ points on average. So together they meet the added points at most $v'+K^2m/(\mathrm{e}N)$ times on average, and $j$ is uniform. (c) Make keys by committing at position 1, and append by lifting. For each position $i\le j$, anybody can test whether a forgery passes on a list that lacks root $i$. By hiding, this happens about as often if the key commits at $i$, and there it has probability at most $\varepsilon_s$. Sum over $i$. ∎

By (a), such a release keeps tracking its note even after the nullifier changes. By (b), validators seldom derive a challenge from the lifter's message, outside the free points, unless $v'$ approaches $K$. And (c) is a selective form of the append-only signatures of [Kiltz, Mityagin, Panjwani and Raghavan](https://eprint.iacr.org/2005/124), with a key made from the list's first root. [The page on lifting anchors](../sets/anchor-lifting.md) outlines a hash-based ticket, which it calls a token.

## 6. How short a lone body can be

Section 4 counts bodies, which would matter little if a body could be tiny. A hash-based proof opens a few paths of a Merkle tree, and a cheater that guesses which symbols will be read can prepare just those. A body as long as $j$ digests can open the tree in at most $4^j$ essentially different ways, so each digest buys at most two bits of soundness.

We prove this for an idealized class, which real codes and proximity tests do not fit. Before its last challenge, a proof is a forest of $H$ calls of fixed shape. Their inputs are symbols and whole $\omega$-bit digests, each read by one call. The challenges alone choose a *view*, a set of calls to open that includes the parent of each. The view's *cost* is the bits of its symbols, plus $\omega$ for each child that is left shut. The *mass* of a call is the number of symbol bits below it, and the call is *light* if this is at most $\omega$, and otherwise *heavy*. One try by a cheater passes with probability at most $`2^{-\lambda'}<1`$.

**(Fill)** Any set $U$ of symbols with fewer than $\chi'$ bits, named before the challenges, can be filled in so that all views inside $U$ pass.

**Theorem 21 (length of a body).** Assume (Fill), and let the costliest view cost $`\chi<\chi'`$. For one tree, $\chi\ge\omega(\lambda'+1)/2$. For $k$ heavy roots kept outside the body, $\chi\ge\omega(\lambda'/2-0.3k)$, with 0.5 in place of 0.3 for light roots. The mean cost of a view is at most $0.73\omega$ below these bounds.

*Proof.* Split the symbols into bits and refine the tree to a binary one, which does not increase the number of shut nodes. A set of bits covers the same views as the whole symbols inside it, so (Fill) applies to it. The heavy calls form chains with light children hanging off them, and each chain stops at a fork into two heavy calls or at an end.

We map each view to a set $U$ that holds its symbols, and whose mass is at most the view's cost. First open every shut node that is light, which its $\omega$ pays for. Then cut the symbols along each chain into pieces of mass $\omega$, and move every remaining shut node down to the first cut strictly below it, again paid for by its $\omega$. A view that stops at the $i$-th cut then costs at least $i\omega$ on that chain.

Give each such set the weight $4^{-c/\omega}$, where $c$ is the least cost of a view that maps to it. By induction, the weights of the sets below the top of a chain sum to at most $1/2$. Indeed, a chain of $j$ whole pieces above a fork gives at most $4^{-1}+\dots+4^{-j-1}$ for views that stop on it, and $4^{-j}/4$ for those that pass the fork. At an end, $j\ge 1$ and the sum is at most $4^{-1}+\dots+4^{-j}$ plus $4^{-j}$.

So at most $4^{\chi/\omega}/2$ sets cover all views, and a cheater that fills the likeliest passes with probability at least $2\cdot 4^{-\chi/\omega}$. (If the root were light, one set would cover them all.) A kept root may stay shut at no cost, so it contributes a factor of $3/2$, or of 2 if it is light. The same count shows that a view costs $j\omega$ less than the bound with probability at most $4^{-j}$, and integrating over $j$ gives the mean, since $`1/\ln 4<0.73`$. ∎

A [script](../../code/zero-knowledge/untraceable-steps-barriers/opened_proofs.py) checks the count on small random trees.

Take $\lambda'=112$, near the 111.5 bits of the [last round](../systems/logged-ledger-theorems-stages.md) of the logged design's group proof (Section S10 there). The bound is then 1.8 kB for 32-byte digests, or 3.4 kB for 60-byte ones (the width in that design's stubs), provided that $\chi'$ is larger. With three kept roots it is 1.8 kB and 3.3 kB.

For comparison, take an ideal proof that commits to a message as long as the proof itself, as in recursion. The message is encoded, and its codeword lies under one binary tree of depth 16 to 24. A cheater can fill as many leaves as the message has symbols, and challenges pick only views with few shut nodes. [We compute](../../code/zero-knowledge/untraceable-steps-barriers/self_verifying_size.py) that the proof takes 4.3 to 4.6 kB at the first width, and 8.1 to 8.6 kB at the second.

Theorem 21 opens the proofs that $\mathcal{W}$ keeps opaque, so combining it with Section 4 rests on the conjecture in Section 8. Suppose that this holds with Theorem 21's bound on the mean cost for each member, less a chosen allowance of about 1%, and take a scheme whose releases have one view each. With errors taken as zero, [we compute](../../code/zero-knowledge/untraceable-steps-barriers/merge_floors.py) that the cuts of Theorem 13 on 910 payments then need 1.6 MB, or 3.0 MB at the second width. A merge of 455 of them needs 0.4 to 1.0 MB, over both widths and shares of 1/2 to 2/3. The logged design, which is not such a scheme, hands on 1.3 MB and 0.8 MB for these two batches.

## 7. The logged design's own validator

With the logged design's validator unchanged, [its own theorems](../systems/logged-ledger-theorems.md) limit what can be hidden. We use their notation. An attacker does work $T$ and makes $Q$ queries, the extraction theorem (Theorem M) has error $\varepsilon_M$, and the safety theorem (Theorem A) has error $\varepsilon_0$ in its part (a). A proof's *stem* consists of the fields of its first oracle query, which include its first digest $d_1$. For an approval proof, the others are the proof's type, the transaction's identifier and the group's index.

**Proposition 22 (approval proofs keep their stems).** Take the game and hypotheses of Theorem A(b). An attacker names an account of threshold $t$, a note of that account, and a mined *action* (an input and an output) that shows a nullifier of the note. Let all but $h$ of the account's seats be *held* in that game's sense, with keys from seeds that are fixed in advance and never revealed. Then, except with the probability that Theorem A(b) bounds, $t-h$ approval proofs in that bundle each have the stem of a reply from a held key's device. This is so whatever is computed in work $T$ from viewing secrets, public keys, the devices' requests and replies, and an add-on made independently of their seeds.

*Proof.* The event is a test on the chain and the replies, so the game hops in the proof of Theorem A(b) preserve it. By steps (iv) and (v) of that proof, the bundle uses $t$ distinct seats, and the approval proof for a held one has a stem that was programmed in one of the simulator's tries for that key. Approval proofs have no nonce, so every try is a reply. Devices that use true randomness enter the argument after the PRF hop. ∎

The proposition does not cover the later digests $d_2$ and $d_3$, deposits of public coins, approval proofs made with throwaway keys, or devices that send longer replies.

The stem of a group proof can be changed, but only by parties that between them know a witness for it. Up to eight groups, an *octet*, share one stem. Consider a coalition that holds any keys and one release, includes all later parties, and makes the block proofs' queries. It uses $G$ by explicit queries, so never under an add-on. It lists in advance the points of earlier parties that it will meet. These are the points of the chain, those that derive the release's challenges, those of the nonces that the wallet tried before the ones it kept, and those that derive any secrets that the wallet handed to it.

**Proposition 23 (changing a stem).** Suppose that the coalition gets the wallet's bundle into an accepted block or merge, and was the first to query the stem that some octet has there. Then it can jointly compute witnesses for that octet, losing $\varepsilon_M+\delta$ in probability. This takes $1/\delta$ times the mean time of Theorem M's extractor, which [Section S10](../systems/logged-ledger-theorems-stages.md) computes as $2^{12.9}QT$ to $2^{15.6}QT$, by the reading of the hashes, at the $T$ where its bounds reach 1/2. Except with probability $\varepsilon_0$, these witnesses agree with the wallet's on every field that is hashed into the bundle itself, stubs aside.

Those fields include the notes spent, the outputs' values and the account. Others, such as the key $\mathsf{ke}$, may differ.

**Proposition 24 (making a merge proof).** Suppose instead that the coalition was the first to make the second query of a merge proof, which stands uncut in the accepted result. Then at a similar cost, it can compute valid bodies for all of that proof's uncut inputs.

*Proof sketch.* Apply Theorem M to the run of all parties from the first block, since its collision finders take no advice. For Proposition 24 the analysis also forks at the merge proof's first query, which an earlier party may have made, but those forks only bound the error. The replays that compute the result start at the coalition's query or later. Each runs the coalition alone, with clashes tested against its list. So the coalition can make the replays itself, on private randomness. It selects that octet for extraction, or interpolates the bodies from replays of that second query. Two witnesses that differ on a field hashed into the bundle give a collision, as in the proof of Theorem A. ∎

So helpers who rerandomize a group proof jointly learn at least its octet, and the whole plan of the payment if they change every stem. Safety is unaffected. For privacy, Theorem B bounds what they learn only if the wallet lends them the plan, with just the values that its model gives to an outside prover.

## 8. Outside the hypotheses

The barriers bear on the goals of [unlinkable proofs](../../goals.md#r18), [blind](../../goals.md#r15) and [outsourced](../../goals.md#r23) sync, and [merging by anybody](../../goals.md#r26). Each hypothesis suggests a way around them.

| Way around | What it escapes | Example |
|-|-|-|
| Let the maker see its work | (H3) | The logged design, and a variant that [hides merge trees from readers of the chain](masked-merge-tree.md) |
| Let block provers hold the bodies | The lengths in 12 to 15, but not the work in 12 | The logged design's first stage |
| Let the releases determine the batches | (H4) | [Sorted covers](logged-design-hiding-proofs.md) (Section 3 there) |
| Add $n/(2p)$ joint points, or give members several faces | Lemma 3; Theorems 14 and 15 | None known |
| Post points, used or not | (H3) | [History proofs posted by a service](logged-design-hiding-proofs.md) (Section 5 there) |
| Allow round trips, or keys in later steps | (H2), (H7) | Clocks, fetches, outside provers |
| Run the code of $G$ under an add-on | (H1) | An open idea: a maker that merges under homomorphic encryption, and never sees its points. Malicious makers and the cost are the obstacles |
| Keep positions in a tree under $\Gamma$, and let block provers prove the tree once | (H5) | None known |
| Look inside the argument | $\mathcal{W}$ | Folding on free points, batching, whole codewords |
| Prove how a commitment was made, or let the key fix it | (H9); (H5), (H6) | Unique stubs; signatures in circuits |
| Make the add-on itself the argument | (H6) | [Homomorphic folding and batch arguments](../../07-recursion.md) |
| Compute $G$ in circuits | All but 20(a) and (c) | The recursive and lattice-node designs |

Black-box use is a narrow hypothesis. The logged design's own proofs are rewound, interpolated and batched, and their first digests are opened, none of which $\mathcal{W}$ models. And since we have no lower bound on real bodies, nothing here excludes a traceless scheme that hands on as little as that design does.

A natural next step is a second ideal world, whose proofs are symbols under hash trees, opened by views as in Section 6. A circuit there could derive the last challenge, but none that the prover answers with a further message. Extraction would read the log of hash calls, and whether Theorem M holds in that setting is open.

Theorems 12, 13 and 21 lead us to conjecture that in this world, if each release has just one view, merges and the cuts of Theorem 13 have lower bounds that are linear in the batch, and at most those of Section 6. Without that condition, the bounds can be beaten. The members' whole codewords can be put under one tree and opened at common positions, so that they share their paths. With 32-byte digests, a [toy calculation](../../code/zero-knowledge/untraceable-steps-barriers/opened_proofs.py) gives 0.1 to 0.9 kB per member, against 1.8 kB. Does a lower bound of about one digest per member survive even then?

## 9. Other related work

Closest to Theorem 21 is the work of [Haitner, Nukrai and Yogev](https://eprint.iacr.org/2022/178), who prove an asymptotically tight lower bound on length for a broad class of arguments in the random-oracle model, assuming the randomized exponential-time hypothesis. Their class has a non-adaptive deterministic verifier and a salted form of soundness. Their proof builds on [Chiesa and Yogev's barrier](https://eprint.iacr.org/2020/1427) for verifiers that make few queries. Up to logarithmic factors, their bound matches [a later construction by Chiesa and Yogev](https://eprint.iacr.org/2021/281), which cuts the tree below its root and uses digests so short that the attacker can find collisions. Our count gives constants, for one idealized class, and is proportional to the width of the digests.

The world $\mathcal{W}$ has several relatives. [Brakerski, Katz, Segev and Yerukhimovich](https://doi.org/10.1007/978-3-642-19571-6_34) extend black-box separations to constructions that use zero-knowledge proofs relative to an oracle. Inspired by that work, [Asharov and Segev](https://eprint.iacr.org/2015/341) prove limits on obfuscation for circuits with oracle gates. [Yamashita, Tibouchi and Abe](https://eprint.iacr.org/2019/859) simplify the framework of Brakerski et al., with a plainer oracle for the proof system. [Zhandry](https://eprint.iacr.org/2022/783) augments the random-oracle model so that it captures many of that model's known failures. [Barbara, Chiesa and Guan](https://eprint.iacr.org/2024/728) show that no succinct argument in the random-oracle model can prove computations that query the oracle. They build on [Chiesa and Liu](https://eprint.iacr.org/2019/1430), who show the same for probabilistic proofs.

## Appendix. Schemes that meet the hypotheses

Three schemes in $\mathcal{W}$, the first in two variants, show that the hypotheses of Sections 4 and 5 can hold together with small errors. Each pays the price that its theorems name. A [script](../../code/zero-knowledge/untraceable-steps-barriers/ideal_world.py) runs the first two on lazily sampled tables.

In all three, a *proof* for a circuit $C$ is a label $\sigma=\mathrm{Com}(C,w,s)$ with its token at the challenge $G(C,\sigma)$. A circuit that checks another proof has that proof's circuit, label and challenge as constants, and takes the token as witness. V computes every challenge itself. Let $T\ge 2$ count the calls of the attacker and of V together, and put $`\varepsilon_{\mathcal{W}}=T^2(2^{-|\rho|}+2^{-|\sigma|}+2^{-\beta})`$.

All three bound $\varepsilon_s$ by the same argument, for (H6) in the first two and for supply integrity in the third. At most $T$ pairs $(C,\sigma)$ are put to $G$. By Lemma 7, except with probability $`\varepsilon_{\mathcal{W}}`$, each token that passes Chk at such a challenge comes with a logged call of Rsp on a witness. If V accepts, the token that it checks gives a witness, the tokens in that witness give further witnesses, and so on down. We call this *reading the log*.

### Handing on every proof

Let a statement $x$ hold $z$, and let its circuit $C_x$ call $H(u)=z$ as in (H5) and (H6). There is no add-on. A release has public part $(x,\sigma)$, made with a fresh salt, and private part its token. A fixed rule maps each set of public parts to a tree with those leaves. Each inner node has a proof that checks the tokens of its children, made with salt 0. A block lists the public parts in sorted order, the labels of the inner nodes and the token of the root. V derives the challenges from the leaves up, and checks the root. Pub queries $G$ at the leaves.

There are two variants. In the *flat* scheme the tree has one inner node, and Mk just sends the batch's releases. In the *trie* scheme the tree is the binary trie on the strings $\sigma\Vert x$, with no node of one child, and Mk also sends the labels and tokens of the batch's trie. In both, Up takes the set in play: the pool for a merge, one member for Theorem 13, and $\mathcal{T}-b$ for Theorem 15. It proves that set's tree, and takes from $O$ each node that $O$ holds. The tree on one release is that leaf.

**Proposition 25 (merges and cuts).** In $\mathcal{W}$, both schemes meet (H1) to (H7), for merges and for the cuts of Theorems 13 and 15. They have $\gamma=\varepsilon=\varepsilon_h=\mathsf{gl}=0$ and $`\varepsilon_s\le\varepsilon_{\mathcal{W}}+T2^{-\kappa}+T^22^{-|z|}`$. In the flat scheme Mk makes no query, so $\eta=0$ for merges, and its message holds $\tau$ labels and $\tau$ tokens besides the statements. For $\tau\ge 2$ the trie scheme also meets (H8) with $r=1$, and the condition of Theorem 15 with $c=2$.

*Proof.* All labels and tokens of a tree are functions of its set of releases and the tables, and in a trie a node depends only on the leaves below it. So $B$ and $B'$ are the same string, whatever D holds, and V accepts it. Mk, Up and V never call $H$ on $u$. For (H6), reading the log gives a witness for $C_x$, and so a preimage of $z$. In the first case this is $u$ or another preimage, found from $z$ alone. In the second it collides with the holder's own opening.

In the trie scheme the one face on $a$ is its parent in the batch's trie. Up uses a node of Mk only if it is a node of the tree in play. Then so are all nodes below it, and $B$ lists their labels. For the pointers, go up the trie, and let each subtree hand up a member to which at most one other points. Two sibling leaves point to each other, and hand up either. A leaf beside a larger subtree points to the member that the subtree handed up, and is itself handed up. Two larger subtrees hand up either of their members. ∎

With $Q=T=2^{96}$, and $\kappa$ and all lengths at 256 bits or more, the flat scheme has $`\mathsf{sh}>1-2^{-61}`$. The trie scheme adds $v'=n-1$ points, so at $p=1/16$ Theorem 12 says that at least $7/8$ of the members' own tokens are checked again, less the terms for reruns. In the script's pools of 256 the share is 0.96.

### Sealing the witness

Theorems 16 and 17 leave one way open, in which the release carries the witness under an add-on. For Theorem 16, let $x=(z_0,z_1)$, let $C_x$ test that $H(w)$ is $z_0$ or $z_1$, and let $`w^{*}`$ be empty. The two plants go together, so the holder in (H6) chooses neither value. For Theorem 17, let $x$ hold $z$ and a payee, and let $C_x$ test that $H(w)=z$. For plants of the second kind in (H6), $C_x$ also tests that $w$ holds a positive value. The table tbl holds a random injection $E$ and a random function $S$ whose values are salts. $\Gamma$ has three calls.

- $\mathrm{Seal}(x,w,r)$ returns $c=E(x,w,r)$.
- $\mathrm{Lab}(c,s')$ decodes $c$, and returns $\mathrm{Com}(C_x,w,S(c,s'))$.
- $\mathrm{Tok}(c,s',\rho)$ decodes $c$, and returns $\mathrm{Rsp}(C_x,w,S(c,s'),\rho)$.

Rel draws $r$ and releases $x$ and $c$. Up draws $s'$, of the same length as a salt, and obtains the label, its challenge and the token. The block is $x$ with this proof.

**Proposition 26 (rerandomizing).** In $\mathcal{W}$, this scheme meets (H1) to (H3) in both forms, (H5) to (H7) and (H9), and the other conditions of Theorems 16 and 17. It has $\gamma=\varepsilon_h=0$, $\varepsilon\le Q2^{2-|s|}$ and $`\varepsilon_s\le\varepsilon_{\mathcal{W}}+T2^{1-\kappa}+T^22^{-|z|}`$.

*Proof.* Rel makes no call of $G$, Com or Rsp. Whichever release Up starts from, the label is the value of Com at a point with the salt $S(c,s')$, and the token is $F$ at that label and its challenge. The label is uniform and independent of D's view unless D calls $\Gamma$ on $s'$, or some call that it makes evaluates Com or Rsp on that salt. For each of the two blocks this has probability at most $Q2^{1-|s|}$. For (H6), the table tbl is independent of the preimages, and no release has been made on them. Reading the log, with $\Gamma$ unrolled, gives a preimage of a value in $x$, as before. Up calls $H(w)$ only inside $\Gamma$, and V does not call it. ∎

Here every block calls the plant again, in the print case. A holder of tbl reads $w$ from any release and can prove a statement with another payee. So for a spending key the probability of theft is 1, as Theorem 17 requires.

### A small ledger

For Theorems 18 and 19 we need notes, epochs and anchors. There is no add-on, and each use of $H$ has its own domain. A note has an epoch $e$, a value $v$, an address $H(\mathsf{ask})$ and a blind $r$. The key $\mathsf{ask}$ and $r$ are uniform strings of $\kappa$ bits or more. Its commitment is $\mathsf{cm}=H(e,v,k)$ with $k=H(H(\mathsf{ask}),r)$, and its nullifier in epoch $f$ is $`\mathsf{nf}_f=H(\mathsf{ask},\mathsf{cm},f)`$. New value enters by *mints*, which show $(e,v,k)$. V tests that $e$ is the current epoch, and computes and appends $\mathsf{cm}$ itself. The note tree's calls name their height. For a closed epoch, parties read only its epoch tree and its leaves of the note tree, and V keeps the subroots.

A payment in epoch $E$ spends one note and makes one. Its statement is $`x=(E,\mathsf{nf}_E,\mathsf{cm}',\mathsf{pt})`$, with the port $\mathsf{pt}=H(\mathsf{cm},r'')$.

- The wallet's circuit has $x$ and the subroots of all closed epochs as constants. It recomputes the old note's address from $\mathsf{ask}$, and the values in $x$ from $\mathsf{ask}$, $r''$ and the two notes. It also tests that the new note has epoch $E$ and a value no larger than the old one's. For each closed epoch $f$, it makes a history read for $`\mathsf{nf}_f`$, up to a subroot of epoch $f$, if $f\ge e$. The wallet derives $r''$ and its salt by hashing $\mathsf{ask}$, $E$ and the two notes.
- A release has public part $(x,\sigma)$. Its private part is the token, $\mathsf{cm}$, $r''$ and the path of $\mathsf{cm}$ at some anchor in epoch $E$. A lifter brings the path up to a later anchor.
- The block prover brings the path up to the tip. With a fresh salt, it proves that the token passes, that $\mathsf{pt}$ opens to some $\mathsf{cm}$, and that $\mathsf{cm}$ has a path to the tip's root.
- V tests that $E$ is the current epoch and that $`\mathsf{nf}_E`$ is new in it, builds both circuits from $x$, $\sigma$, its own subroots and the tip's root, checks the block proof, and appends $`\mathsf{nf}_E`$ and $\mathsf{cm}'$.
- The sync service takes an empty request, and sends the epoch trees.

**Proposition 27 (sync and anchors).** In $\mathcal{W}$, this ledger has $\gamma=0$ and supply integrity with $`\varepsilon_s\le\varepsilon_{\mathcal{W}}+T^22^{-|z|}`$, where $|z|$ is the length of the values of $H$. It meets the hypotheses of Theorem 18 with the leak $E$ and $\varepsilon\le Q2^{1-\min(\kappa,|z|,|s|)}$. It meets those of Theorem 19 with $\varepsilon=0$, where Mk is a wallet or a lifter and $B'$ comes from a release of the same payment.

*Proof.* A witness is valid if the note is in the tree, and each nullifier $`\mathsf{nf}_f`$ with $e\le f\le E$ differs from all entries of epoch $f$. Then every history read finds two neighbors, since the sorted list starts with the least value and ends with the largest. So V accepts a block made in epoch $E$.

For safety, read the log for every accepted block, and suppose that it shows no collision in $H$ and no preimage of an empty leaf. The port makes the two witnesses of a payment agree on $\mathsf{cm}$, and the path makes $\mathsf{cm}$ a leaf. So the spent note was made by a mint or a payment, in the epoch $e$ and with the value that the witness shows. Suppose that one $\mathsf{cm}$ is spent in epochs $E_1\le E_2$. Both witnesses have the same $\mathsf{ask}$. If $E_1=E_2$, the nullifiers are equal and V rejects the second. Otherwise $`e\le E_1<E_2`$, and the second witness shows $`\mathsf{nf}_{E_1}`$ strictly between two neighbors in a true leaf of the epoch tree that holds it, which is impossible. So each note is spent once, for no more than its value.

For Theorem 18, the service reads only the chain and makes no query to $G$. The circuits depend only on $x$, the wallet's label and the chain. In the client's block and in the stranger's, the values $`\mathsf{nf}_E`$, $\mathsf{cm}'$, $\mathsf{pt}$ and both labels are answers of $H$ or Com at new points. Each point holds $\mathsf{ask}$, the new note's $k$, $r''$ or a salt, and the new $k$ is the answer at a point that holds its $r$. A call by D lies in one domain, so in each block these values are uniform, given that the witness is valid, except with probability $Q2^{-\min(\kappa,|z|,|s|)}$.

For Theorem 19, the two releases differ only in their paths, since the anchors share an epoch. The block prover replaces either by the path at the tip, so $B$ and $B'$ have the same distribution given everything that D holds. ∎

In this ledger the wallet's circuit makes every history read, and the block prover's makes every call on the note's path. These are the first alternatives of the two theorems.
