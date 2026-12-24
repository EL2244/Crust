# Five barriers for merged and hidden proofs

[Tachyon](../../01-tachyon.md) merges proofs by recursion. But a circuit that computes the Fiat–Shamir hash leaves the random-oracle model, so recursive designs assume extraction ([Chapter 7](../../07-recursion.md)). What would it cost to prove extraction instead, and still hide what was merged?

This page gives five lower bounds, each in its own model and each argued on paper. They come from two ideas. First, if no circuit computes the hash, someone outside must, or a cheater could make up its challenges. That query can cost bits on chain and can show which proof was used (Sections 1 and 5). In particular, take $m$ proofs that cannot be made without their witnesses, and that are zero-knowledge by a simulator that programs the oracle only at a few points that nobody has asked yet. Let strangers build a block from them, for a verifier that accepts it but accepts no block made without one of the witnesses, even by a party that holds all the others. Then that verifier makes at least $m$ queries, except with small probability (Theorem 5(c), which is close to Lemma 5 of [Hall-Andersen and Nielsen](https://eprint.iacr.org/2022/542)). Second, an extractor has to recover what merging has dropped. Doing so by nested rewinding takes a number of runs exponential in the depth (Sections 2 and 3), and a short summary carried upward is no substitute (Section 4).

Throughout, $G$ is a random oracle that no circuit evaluates, a *point* is an input to $G$, and $V$ is the final verifier. The *body* of a proof is the part that its parent *absorbs*: the parent proves that it knows a valid body, and does not pass it on. All parties are classical, and logarithms are to base 2. Other letters are local to their section. [A short script](../../code/recursion/merge-barriers/) computes the worked values.

## 1. Posted bits, a round trip or a registration

Consider a ledger with a public log. Its entries name points, validators ask $G$ there and append the answers, and circuits read this table. We want *unlinkability*: the output does not tell the holder of a child proof whether it was absorbed. How little can be posted?

Suppose that a point holds a statement and a 30-bit digest of the prover's first message. A cheater asks for the challenge first, then samples cheating messages for that challenge until one has the right digest. This takes only about $2^{30}$ tries. So the digest must be hard to hit, which makes the point expensive to name.

By the *verifier* we mean the validators and $V$ together. In an *honest run* two children $\pi_0,\pi_1$ are made, from efficiently sampled statements and witnesses, and post their entries, a merger absorbs $\pi_b$, and the verifier reads the log and the output. We assume the following.

- *Completeness.* Under every oracle, merging a child that passes under that oracle gives an output that the verifier accepts under it.
- *Soundness.* An efficient cheater makes the verifier accept a false statement with probability at most $\varepsilon_s$.
- *Unlinkability.* From $\pi_0$, the log and the output, an efficient test with access to $G$ finds $b$ with advantage at most $\varepsilon_u$, the difference between its rates of answering 0 in the two cases.

A round of the child is *critical* if knowing its answer in advance lets one cheat. That is, an efficient cheater draws an answer $\rho$ and makes a child, for a statement that makes the merged statement false, whose point in that round is $y$. Except with probability $\phi$, this child passes under $G'=G[y\mapsto\rho]$. Let experiment C put it in place of $\pi_0$, with $b=0$ and every party running under $G'$. The probability that the verifier asks the round's point in C exceeds that in the honest run with $b=0$ by at most $\delta$, as zero knowledge for a hard language would ensure.

Let $c$ be the cost of sampling one cheating message, and $\lambda$ the security level. Theorem 3 of [the page on keeled nodes](keeled-escrow-nodes.md) counts bits for provers whose rounds are all critical and whose points hold only their own statement and digests. We take the case in which its two small terms, for the proof of work and for its error ($\log P-b$ and $\eta(\lambda+\sigma+b)$ in its notation), sum to at most $1/3$.

**Theorem 1 (critical points are asked and paid for).**

(a) Let $y$ be the point of a critical round of $\pi_0$ in an honest run. The verifier asks $y$ except with probability $\phi+\varepsilon_s+\delta$ if $\pi_0$ is absorbed, and except with probability $\phi+\varepsilon_s+\delta+\varepsilon_u$ if $\pi_1$ is.

(b) If each point belongs to one proof alone, under the hypotheses of the cited theorem, the log and the final proof, written as one self-delimiting string, spend on average at least $\lambda-\log c-\log v-4$ bits on each round of the absorbed proofs. Here $v$ counts the verifier's queries per proof and round ($q_V/M$ there).

*Proof.* (a) In C the verifier accepts under $G'$ except with probability $\phi$, by completeness. The cheater can play every party of C but the verifier. If the verifier does not ask $y$, it acts under the true $G$ as it does under $G'$. So it accepts without asking $y$ with probability at most $\varepsilon_s$, and asks $y$ except with probability $\phi+\varepsilon_s$. Criticality carries this to the honest point at a cost of $\delta$. The holder of $\pi_0$ can run the verifier and look for $y$, so the probabilities for $b=0$ and $b=1$ differ by at most $\varepsilon_u$.

(b) Apply the cited theorem to that string. Its constant and small terms sum to at most $\log e+2.2+1/3<4$. ∎

At $\lambda=100$, $c=2^{24}$ and $v=4$, a round costs 70 bits. By (a) the point is asked even for a child that was left out, so in an unlinkable ledger the log or the output names the point of each critical round of every proof that could have been absorbed.

Part (b) counts only absorbed rounds, but the left-out child pays too. Let the children have distinct statements, and let the hypotheses of the cited theorem hold for each child when it is the one absorbed. Suppose that $\pi_1$ is absorbed, and let $M\le q_V$ count the rounds of both. Steps (2) and (3) of the cited proof bound the entropy of the provers' strings, which does not depend on the merger's choice. Step (1) holds for $\pi_0$ with $\eta+\varepsilon_u$ in place of $\eta$, as in (a), and step (4) needs nothing more. So the bound holds per round of both children, provided that the small terms still sum to at most $1/3$. For $\lambda\le 128$, $\sigma\le 256$ and at most 32 zero bits of proof of work, the error term is below $0.21$ when $\eta+\varepsilon_u\le 2^{-11}$.

Two ways of forming a point lie outside (b), and each has a price of another kind.

- *A shared point.* If $y$ depends on the digests of $n$ proofs, one entry serves them all. But no prover can learn $G(y)$ until the other digests are fixed, so each but the last sends its own, waits and then answers. This is a round trip, unless one party owns all $n$ proofs.
- *A registered point.* If $y$ depends on a per-wallet registration that precedes all proofs, its bits are posted once, and every wallet must register before it proves.

We know no fourth way, and the theorem does not rule one out.

A proof can need $G$ and have no critical round: prove the statement twice, on separate points, and one challenge is of no use alone. So take a minimal *set* of rounds that is critical in the same sense: its answers together let one cheat, and the verifier asks one of its points about as often in the honest run as in C. Reprogramming the whole set in the proof of (a) shows that the verifier asks at least one of its points. We conjecture that at least one of its rounds also pays the bits in (b), though one round may serve several sets.

## 2. Hidden chains

To recover an absorbed body, a reduction *forks* the parent: it reruns the adversary with the same first message and a new challenge. Suppose that the adversary posts $n$ entries and builds on only one. A fork pays off only if the same entry is picked again. If the pick is public, a failed try is discarded at once. If it is hidden, the reduction learns the outcome only by extracting everything above, and the costs of the levels multiply.

The *ideal-fork model* keeps just this structure. At each of $D$ levels the adversary $A$ posts $n$ entries of its own, each receiving its challenge before the next is posted, so $A$ takes at least $nD$ times a prover's time. It draws each entry by a random function $F$ of the history, and an entry's first point names that history, so that different histories never share a point. It then picks one entry, which the next level absorbs, and it outputs the last pick with its body. Any earlier pick and its body are revealed only by a *pair*: two completed runs that reveal bodies of its parent, with the same first point and different challenges. A pair at the first level reveals the bottom witness.

**Theorem 2 (hidden chains).** Let $`0<c\le n`$. Let $A$ mark each entry with probability $c/n$, by applying $F$ to the history up to and including that entry's challenge. At each level it picks the last marked entry, and aborts if there is none. Then $A$ completes a run with probability at least $1-De^{-c}$, while $R$ runs, partial runs included, extract the bottom witness with probability at most

```math
R(c/n)^D+RDe^{-c}.
```

*Proof.* A level has no mark with probability $(1-c/n)^n\le e^{-c}$, which gives the first claim. View the histories as a tree whose nodes are entries and whose edges are challenges, each edge with an independent mark.

First let $A$ carry on when a level has no mark, with a dummy pick that belongs to no pair. Fix a level, and take the histories up to the end of that level whose pick there has been revealed, in the order of their reveals. They span a subtree. A pair needs two marked edges at one node of the subtree, and the later of the two entered it when a new history branched off there. Each new history branches off at most once. Whether it is revealed depends on the marks of higher levels and on what the reduction has seen, which at this level is marks inside the subtree. So the branching edge is marked with probability $c/n$. Pairs that reveal different histories of the level below sit at different nodes. The expected number of reveals, at most $R$ at the top, therefore shrinks by a factor $c/n$ or more at each level.

The real $A$ differs only once the reduction completes a level that has no mark. To bound that event, tell the reduction the last mark of every level that it completes. Until a level has none, every edge known to be unmarked follows a known mark in its level. So a path through a level either contains a known mark or has $n$ unseen edges, and is markless with probability at most $e^{-c}$. There are at most $RD$ such paths. ∎

With $c=D\ln n$, constant success takes on the order of $(n/(D\ln n))^D$ runs or more. At $n=2^{20}$ and $D=8$ the adversary posts $2^{23}$ entries, while extracting with probability 1/2 takes over $2^{104}$ runs. This limits a style of security proof, and gives no way to forge.

The function $F$ is ideal, and the reduction runs $A$ as a black box. An efficient $A$ uses a PRF instead, here and in Proposition 3, under a key that all its runs share and the reduction does not see. This adds the PRF's advantage at the reduction's size, with up to $2RnD$ queries, which is $2^{128}$ at $R=2^{104}$. A reduction of that size could search for a 128-bit key, so the example needs a longer one.

[Bernhard, Fischlin and Warinschi](https://eprint.iacr.org/2015/648) and [Bernhard, Warinschi and Nguyen](https://eprint.iacr.org/2015/712) study the exponential cost of rewinding through chains of adaptively chosen proofs, a problem that both trace to Shoup and Gennaro. The first paper shows that extracting adaptively from a chain of $D$ Fiat–Shamir Schnorr proofs takes $\Omega(2^D)$ copies of the prover, unless one-more discrete logarithms are easy. The chain prover of the second draws each proof's randomness by a function of the history, as ours does. Their count matches Proposition 3 at $k=2$, and Theorem 2 adds the hidden pick.

The theorem does not cover quantum reductions, or a level whose entries share one challenge. Three techniques also lie outside the model: [one final proof over all wallet proofs](flat-block-seal.md), [a witness encrypted under a key that the extractor recovers from oracle queries](keeled-escrow-nodes.md), and [claims registered on the ledger](ledger-registered-claims.md). Is every way around the bound a form of one of these?

The second technique is a form of straight-line extraction. So is [Fischlin](https://doi.org/10.1007/11535218_10)'s transform, which reads the witness from the prover's queries, and which Bernhard, Fischlin and Warinschi show to be adaptively secure. Its verifier asks $G$ at points that hold the responses, so these must be posted and cannot be absorbed. This is why a wallet proof for keeled nodes lets the extractor read only a short key in this way.

## 3. Public chains

Forks nest even when the picks are public. In a chain of three proofs, or *hops*, the body of hop 1 needs two bodies of hop 2, and each of those needs two of hop 3.

**Proposition 3 (public chains).** In the ideal-fork model, take $D$ hops, each absorbing the one before, with public points and with claims that the reduction can enumerate and decide. Let a body below the top be revealed only by $k\ge 2$ accepted bodies of its parent, with one first point and different challenges. Suppose that $A$ draws each entry by $F$ from the history, and that the only thing of use to the reduction (a hash collision, say) lies in the body of hop 1. Then the reduction needs $k^{D-1}$ completed runs.

*Proof.* The $k$ bodies that reveal a child have different challenges, so their histories differ from that hop on. Their parents therefore have different first points, and the bodies needed form a full $k$-ary tree. Its $k^{D-1}$ leaves are bodies of hop $D$ with different histories, one per completed run. ∎

It does not help that the reduction can tell which claims are false, as it can for a deterministic computation. It may know which hop it wants, and must still fork its way down to it. So in this model an efficient reduction reaches only logarithmic depth. A deeper body must show in another way. It can be seen in one run, say under [one final proof over all wallet proofs](flat-block-seal.md) or with [a trapdoor that the reduction plants in the public keys](merged-sentinels.md).

## 4. A carried summary is not enough

Inner bodies can also be seen a little at a time. With [one kept symbol per merge](kept-symbol-merge-node.md), whoever absorbs a merge publishes a random evaluation of its body, and the extractor decodes the body from reruns. Could a short summary, carried up the chain, replace those symbols? The inner challenges would come from a keyed hash, and the extractor would vary the public keys. The trouble is that a prover may choose its inputs by the keys. New keys then bring new bodies, and old keys bring the same summary.

Take a chain $`\mathrm{acc}_i=\mathrm{acc}_{i-1}+c_i(w_i)`$ that folds bodies $`w_0,\ldots,w_{L-1}`$ into an accumulator under challenges $c_i$. Each step commits to its body and refers to earlier claims by short hashes, all under the public keys. A final proof sits above the whole chain. Let $Y$ be the last accumulator and everything carried beside it, $S$ bits in all, and let $W$ be the chain's transcript: its claims, commitments, hashes and challenges. Assume the following.

- Under every tuple of keys, the bodies can be guessed from $W$ with probability at most $2^{-LH}$, and the final proof is made from the keys, $W$, $Y$ and randomness of its own. For example, if each body has $\ell$ uniform bits and each step adds $u$ bits to $W$ beside its challenge, then $H=\ell-u$, whether or not the commitments hide.
- All keys exist before the first step, so there is no randomness beacon. Every challenge below the final proof, and so every $c_i$, is a function of the keys and the transcript before it.
- The extractor picks the keys of each run and forks the final proof freely. It runs the prover as a black box, and sees of each run only $W$, $Y$ and the final proof with its queries to $G$. The steps below the final proof do not ask $G$. It answers for one tuple of keys, and must output bodies that open the commitments made under it. It uses $q$ tuples in all, this one included.
- Under the keys for which it answers, the commitments and hashes are binding against the extractor and the prover together.

**Proposition 4 (carried bits).** Against the honest prover whose inputs and randomness are a PRF of the keys and the transcript, the extractor recovers all bodies with probability at most $q2^{S-LH}$, plus the PRF and binding advantages.

*Proof.* Replace the PRF by a random function. Runs under different keys are then independent, and all runs under one tuple have the same bodies, $W$ and $Y$. An output other than the prover's own bodies is a second opening, and breaks binding. Now fix $j\le q$, and consider the event that the extractor answers for the $j$-th tuple that it uses and outputs the prover's bodies. Given $W$ and $Y$ for that tuple, all else in its view can be sampled without the bodies. A guesser that sees $W$ alone can guess $Y$ with probability $2^{-S}$, so the event has probability at most $2^{S-LH}$. Sum over $j$. ∎

[Campanelli, Ganesh, Khoshakhlagh and Siim](https://eprint.iacr.org/2022/638) discuss this count for black-box extraction in their Section 1. They also show that varying the keys can help when the statement is fixed first: their extractor reruns the prover under new reference strings, and succeeds for statements with polynomially many witnesses. The third result of [Hall-Andersen and Nielsen](https://eprint.iacr.org/2022/542) uses a prover like ours. It draws a stretch of witnesses by a PRF of the transcript so far, so that rewinding brings other witnesses, and the short state passed on cannot encode them.

The proposition concerns recovering all bodies, and says nothing about soundness or about recovering one chosen body. It leaves a question. Suppose that a step refers to earlier claims only by short hashes, which the extractor cannot open with a trapdoor or from a log. Must the last of those hashes be followed by a challenge that can be forked?

## 5. What a block must show

A simulator makes a proof without a witness by programming $G$ at a few points. If the block's verifier asked none of them, the block would be valid under the true oracle too, and would be a forgery. So $V$ asks one, and nobody had asked it before the proof was made. Real proofs look like simulated ones, so they leave such a fingerprint too.

A *session* $S^G(\kappa,\beta)$ makes an object $o$ from an input $\kappa$ and a private input $\beta$. For a wallet's proof these are the statement and the witness. For a merge, $\beta$ is the children's bodies and $\kappa$ is the rest of its input. A public, efficient algorithm $\mathrm{Pipe}^G(\kappa,o)$ then merges, cuts (drops parts of a merge) and makes the final proof. It does so without $\beta$, and $\kappa$ holds all else that it reads. Its output is a prefix-free block $B$ that covers the statements in $\kappa$. The verifier accepts $B$ except with probability $\delta$, asking a set $q(B)$ of at most $t$ points. We assume soundness and simulation:

- **(S)** Given a sampled $\kappa$ alone, no efficient $A^G$ makes $V$ accept a block covering its statements, except with probability $\varepsilon_s$.
- **(Sim)** A simulator $\mathrm{Sim}^G(\kappa)$ outputs $o$ and a set $P$ of at most $p$ points to program, and the run aborts if one was already asked. An observer who knows $\beta$ and all that went into sampling $(\kappa,\beta)$, and asks $G$ at most $2Q$ times before and after the session, tells real from simulated with advantage at most $\varepsilon_z$.

(S) says that a session cannot be skipped: it follows from knowledge soundness when the witness is hard to find from $\kappa$. (Sim) is the usual zero knowledge of a Fiat–Shamir proof, for statements and witnesses that the observer chooses.

Let $\tau$ bound $p$ plus the queries of $S$, Sim, Pipe and $V$. Take numbers of runs $J$ and $J'$ with $(J+J'+1)\tau\le 2Q$, and put $\varepsilon=\delta+\varepsilon_s+2\varepsilon_z+p/(J+1)$. The proof uses (S) only against one run of Sim and Pipe. It uses (Sim) against observers that build up to $J+J'+1$ blocks, or $mJ+1$ in (c), and store the points that $V$ asks.

**Theorem 5 (what a block shows).**

(a) *The holder of a proof can tell that it was used.* Draw $o_0,o_1\leftarrow S(\kappa,\beta)$ and $B\leftarrow\mathrm{Pipe}(\kappa,o_b)$. From $(\kappa,o_0,B)$, a test with $J+J'$ runs finds $b$ with advantage at least $1-\varepsilon-\varepsilon_z-Jt/(J'+1)$.

(b) *Each session costs bits.* Let $m$ sessions run in turn, each meeting (S) and (Sim). Let $\kappa_v$ hold all that the later sessions read, their witnesses included, apart from $o_v$ and their own outputs. They are then part of Pipe for session $v$. Take $J'=Q/\tau$ and $`0<c\le J'/(Jt)`$. Then the block's length in bits satisfies the following bound. If the block is a list of statements fixed before the first session, followed by a prefix-free remainder, the bound holds for the remainder.

```math
\mathbb{E}|B|\ge m\Big((1-\varepsilon-te^{-c})\log\frac{Q}{c\tau Jt}-1\Big).
```

(c) *Each session costs a query.* For these $m$ sessions, suppose also that $(mJ+1)\tau\le 2Q$. Then $V$ asks at least $m$ points, except with probability $m\varepsilon$. Anyone can count these queries, so a verifier that hides $m$ must ask at least as many points as the largest possible $m$.

*Proof.* Let $U$ be the union of the sets $q(\cdot)$ over $J$ fresh runs of $\mathrm{Pipe}(\kappa,o)$, and let $U'$ be any set that the observer asks before $o$ is made. We claim that $q(B)$ meets $U\setminus U'$ except with probability $\varepsilon$. Simulate $o$. The run aborts or $V$ rejects with probability at most $\delta+\varepsilon_z$. Call it a *miss* if $V$ accepts and $q(B)$ avoids $P$. Then $V$ also accepts under the true $G$, and neither $\beta$ nor $U'$ was read, so a miss wins against (S). Otherwise $q(B)$ holds a point of $P$, and $P$ is disjoint from $U'$. Since $B$ and the $J$ runs are independent and identically distributed, each point of $P$ lies in $q(B)$ but outside $U$ with probability at most $1/(J+1)$. Returning to the real $o$ costs $\varepsilon_z$ again and proves the claim.

(a) Build $U$ from $o_0$. Build $U'$ from the points that $V$ asks in $J'$ runs of Sim, Pipe and $V$, each on its own programmed copy of $G$, and ask the true $G$ at these points. Answer 0 exactly when $q(B)$ meets $U\setminus U'$. If $b=0$ the claim applies, since $U'$ could have been built first. If $b=1$, make $o_1$ last and simulate it. Now $B$ is distributed like each of the $J'$ runs, so each of the at most $Jt$ points of $U$ lies in $q(B)$ but outside $U'$ with probability at most $1/(J'+1)$.

(b) Condition on $G$, the inputs and everything made before session $v$. Build $U'$ from $J'$ fresh completions of that state to a block. Call a point *rare* if $V$ asks it on such a block with probability at most $c/J'$. Any other point escapes $U'$ with probability at most $e^{-c}$. So by the claim, $q(B)$ holds a rare point of $U$ except with probability $\varepsilon+te^{-c}$. A block independent of $(o_v,U)$ would do so with probability at most $cJt/J'$, and $U$ tells no more about $B$ than $o_v$ does. Hence the mutual information between $B$ and $o_v$, under this conditioning, is at least the bracket in the bound. By the chain rule these terms sum to at most the entropy of $B$ given $G$ and the inputs, which is at most the mean length of $B$, or of its remainder.

(c) Let $U_v$ be the set $U$ of session $v$, built right after $o_v$ is made. It needs only $\kappa_v$ and $o_v$, so $`U'_v=U_1\cup\cdots\cup U_{v-1}`$ is asked before session $v$, by an observer who makes at most $(mJ+1)\tau$ queries in all. The block $B$ is a run of Pipe for every session, so the claim applies to each $v$. Except with probability $m\varepsilon$, the set $q(B)$ meets all $m$ sets $`U_v\setminus U'_v`$, and these are disjoint. ∎

The errors can be sharpened. Let the observer report that the run did not abort, that $V$ accepts and that $q(B)$ misses $U\setminus U'$. With a simulated $o$ this has probability at most $\varepsilon_s+p/(J+1)$, as in the claim, and with the real $o$ at most $\varepsilon_z$ more. So one $\varepsilon_z$ can be dropped from $\varepsilon$, and (c) fails with probability at most $\delta+m(\varepsilon_s+\varepsilon_z+p/(J+1))$, with $\delta$ counted once. The last term needs $J$ well above $mp$. At $m=2^{10}$ and $p=2^5$, $J=2^{15}$ makes $mp/(J+1)$ about 1, and $J=2^{40}$ brings it below $2^{-25}$.

Part (a) compares two proofs of one statement, and its test holds $\kappa$, so it knows every other input of the block, such as the other wallets' proofs. Theorem 1(a) treats a holder that has only its proof, the log and the output, but needs a critical round. For $p\le 2^5$ and $t=2^{10}$, the test can take $J=2^{10}$ and $J'=2^{25}$, which keep $p/(J+1)$ and $Jt/(J'+1)$ below $2^{-5}$ each. It then rebuilds the block about $2^{25}$ times.

For part (b), take $Q=2^{100}$, $\tau=2^{30}$, $t=2^{10}$, $c=2^4$ and $J=2^{15}$. Then $cJt=2^{29}$ and $te^{-c}<2^{-13}$, and for small $\varepsilon$ the bound is about 40 bits, or 5 bytes, per session. Losing less than one bit to $\varepsilon$ needs $`\varepsilon<1/41`$, and so $`p<800`$. The observer builds about $2^{70}$ blocks and stores up to $2^{80}$ points, so computational zero knowledge must hold at that size. The term $\varepsilon_z$ also covers the chance of an abort. If a programmed point can be guessed with probability at most $2^{-h}$, that chance is at most $2Qp2^{-h}$. At $p=2^5$ this is $2^{-22}$ for $h=128$, and says nothing for $h\le 106$.

These values also limit $m$. Part (c) applies to the first $t+1$ sessions alone, with the later ones in Pipe, so $m\le t$ as soon as some $J$ with $((t+1)J+1)\tau\le 2Q$ makes $`(t+1)\varepsilon<1`$. Then $t=2^{10}$ allows at most 1,024 sessions. Moreover, $\tau$ must cover the queries of all later sessions. If $t$ and $\tau$ grow in proportion to $m$, each doubling of $m$ costs two bits per session. With $c=2^5$ and the same $Q$ and $J$, the bound is about 19 bits at $m=t=2^{20}$ and $\tau=2^{40}$, and gives nothing at $m=t=2^{30}$ and $\tau=2^{50}$.

[The logged design](../systems/logged-design.md) pays the prices of (b) and (c) openly: every proof leaves on chain its *stub*, the digests from which its challenges are drawn, and validators ask the oracle at each of them.

The step from programmed points to the verifier's queries is related to arguments of [Chalkias, Garillot, Kondi and Nikolaenko](https://eprint.iacr.org/2021/350) for aggregate signatures and of [Hall-Andersen and Nielsen](https://eprint.iacr.org/2022/542) for incrementally verifiable computation. Part (c) is close to Lemmas 4 and 5 of the latter. They too simulate one step, collect the points that verifiers ask in many runs forward from it, leave out those collected earlier, and carry the count to real proofs by zero knowledge. For chains built to need every witness, as (S) assumes here, they find that the verifier of one of $\ell$ steps sometimes asks at least $(\ell-1)/4$ points. Part (c) gives the count $m$ for the final verifier, with explicit errors.

Our [lower bounds for batching](stub-batching-barriers.md) also pass from programmed points to queries. [Note 000001](../../../000001-threshold-ml-dsa/ideas/walls/aggregation-bounds.md#merging-at-any-depth) takes the same step, in Lean, for trees of zero-knowledge proofs with one signer at each node. Its count has the form of Theorem 1(b), with the length of a salt in place of $\lambda-\log c$ and its own constant: a node leaves 224 of the 256 bits of a salt that enters each challenge input, for a verifier that makes $2^{30}$ queries.

The hypotheses show the ways out. A proof may have no programming simulator, like the malleable proofs of [Chase, Kohlweiss, Lysyanskaya and Meiklejohn](https://eprint.iacr.org/2012/506) and [Chakraborty et al.](https://eprint.iacr.org/2025/311), and the batch arguments of [Devadas, Goyal, Kalai and Vaikuntanathan](https://eprint.iacr.org/2022/1236) and [Goyal](https://eprint.iacr.org/2024/737). Also outside the theorem are merges that do not hide, sessions with a unique output, relations that evaluate $G$, and a Pipe that holds $\beta$.
