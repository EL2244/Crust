# Extracting through recursive hash-based proofs: two models and a barrier

In [Tachyon](../../01-tachyon.md), proofs are made out of other proofs, by parties who do not trust each other. [Anyone can merge](../../goals.md#r26) two proofs into one. A proof can also be moved to a newer state of the chain, or rerandomized so that it [cannot be linked](../../goals.md#r18) to the one it came from. To show that no value is created and that only approved spends pass, we have to start from the last proof and extract a witness for every step behind it. Tachyon builds these steps from folding over curves. This page asks what can be proved when they are built from hashes, and the adversary is quantum.

We bound the extraction error in two models. If the random oracle signs its answers, we can extract through any graph of proofs, with an error that does not depend on its depth. If instead each level of the recursion has a hash of its own, we need one heuristic step per level, and the losses add. [The short tower](short-proof-tower.md) takes the same step for a fixed stack of proofs. Neither result is a reduction to a standard assumption about a concrete hash, and our third result is a barrier to finding a black-box one.

## Why recursion is hard to analyze

To analyze a hash-based proof, one models the hash as a random oracle. The extractor looks at the prover's queries, rebuilds from them the arrays under the Merkle roots, and decodes a witness.

Now take two *wallet proofs*, each for one payment, and a *merge proof* that verifies them both. The merge circuit recomputes their Merkle paths and challenges, so it contains the code of the hash. Suppose that we have extracted the two wallet proofs from the merge proof. To go further we need the oracle queries that made them, yet all we know is that they pass a computation on that code. The same hash has to be an oracle for the extractor and a program for the circuit.

This is more than a matter of bookkeeping. [Barbara, Chiesa and Guan](https://eprint.iacr.org/2024/728) prove that the random-oracle model has no succinct arguments for computations that call the oracle. [Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118) show that a circuit which computes the challenge hash can make a standard protocol unsound. [Chapter 7](../../07-recursion.md) has more background.

## Signing the oracle's answers

[Chiesa and Tromer](https://conference.iiis.tsinghua.edu.cn/ICS2010/content/papers/25.html) found a neat way around this in *Proof-Carrying Data and Hearsay Arguments from Signature Cards* (ICS 2010). Their oracle returns, with each answer, a signature on the input and the answer. A circuit then has no need to hash: it is handed each input, answer and signature, and it checks the signature. A valid signature shows that someone really made that query, so the queries behind the inner proofs are in the same log as those behind the outer one. The extractor decodes a witness, finds the inner proofs in it, looks them up in the log, and repeats. [Chiesa, Guan, Samocha and Yogev](https://eprint.iacr.org/2023/1646) show that with such an extractor, recursion loses essentially no security against classical adversaries.

A quantum adversary queries in superposition, and leaves no log. In its place we use [Zhandry's](https://eprint.iacr.org/2018/276) *compressed oracle*, which simulates a random oracle by a superposition of small databases. We measure the database once, when the adversary has finished. Two facts make that one measurement enough.

First, signed pairs are recorded. If the extractor meets a validly signed input and answer that the database lacks, we can forge a signature (Lemma 3).

Second, the accidents that would stop the extractor can be seen in the database. They include a collision, a lucky challenge, and a cycle, in which the witness of one proof contains a second proof whose witness contains the first. A new random answer rarely causes any of them. So we bound their probability once, for the whole database, however many proofs it holds (Lemma 6).

The result is Theorem 1. Suppose that a cheating prover gets a lucky challenge with probability at most $\varepsilon$ in each round, that digests have $\sigma$ bits, and that the adversary's $q$ queries far outnumber the honest ones. Then, at any depth, the main term of the extraction error is about

```math
8q^2\left(\varepsilon+\frac{q}{2^{\sigma}}\right).
```

The theorem also lets the adversary ask for simulated proofs and build on them. These are made with a *simulation trapdoor*, the technique of [Feige, Lapidot and Shamir](https://doi.org/10.1137/s0097539792230010): a preimage of a public constant counts as a witness for every statement. Outside the security game nobody generates this secret, and whoever found it could forge proofs. So the error also includes the probability of finding the trapdoor, along with that of forging a signature.

The signed oracle is a model, and not a system to deploy. Every hash call goes to the holder of the signing key, who can forge any step and sees every witness, against the goals of [no trusted setup](../../goals.md#r10) and [retroactive privacy](../../goals.md#r19). The signature's own verifier may not call an oracle either, and in the plain-model lattice scheme of Section G it is far more work than the hash call that it replaces. What Theorem 1 gives is evidence that, in one consistent model, extraction survives unbounded depth, repeated statements and quantum queries together.

One part of it does apply to ordinary proofs. With a single layer and no recursion, no signature is needed, and the same argument gives a bound in the usual quantum random-oracle model, for any relation that does not call the proof's hash (Corollary 2).

## One hash for each level

The second model keeps ordinary hashes and gives up unbounded depth. Number the levels of the recursion, give each level its own keyed hash, and let a proof verify only proofs of lower levels. We call these *typed levels*.

The top circuit contains the code of the lower hashes, but no circuit contains the top hash. So we may treat that one hash as a random oracle, just as for a proof without recursion; this is the usual *random-oracle heuristic*. Corollary 2 extracts the top witnesses. The adversary and the extractor together are now a new adversary, whose proofs are one level lower, and we do the same again.

This descent is folklore. Theorem 2 carries it out for quantum adversaries who also see simulated proofs, and shows that the losses add, one for each level. The number of proofs enters through the extractor's running time, which counts as queries at the levels below. At the bottom there remains a game about the ledger with no proofs in it, whose hardness is a hypothesis on the application. Since every level takes a heuristic step, this too is evidence rather than a reduction. It also constrains the design: a proof cannot verify another of its own level, so a step that only rerandomizes still uses up a level.

## Why not a reduction?

We would rather do without heuristics. Take a proof of knowledge of a preimage under a function $f$, built from a concrete hash $h$. One would like to turn any forger into an algorithm that either inverts $f$ or finds a collision in $h$.

Suppose that $f$ is onto, and that the proof hides its witness statistically under every hash key. Consider an inefficient forger that inverts $f$ by brute force and then proves honestly. It uses $h$ only as an honest prover does, so it should be no help in finding collisions. But its proofs look just like those of a second forger, which knows no preimage and instead inverts $h$ by brute force on the Merkle leaves. So it should be no help in inverting $f$ either.

Theorem 3 makes this precise for black-box reductions that query the forger classically. It is a barrier as long as each problem stays hard given an inverter for the other function, which is not a falsifiable hypothesis. The condition that $f$ be onto matters too, since a random-looking map from 256-bit secrets to 256-bit digests does not meet it. Dual-mode proofs such as [Peikert and Shiehian's](https://eprint.iacr.org/2019/158) escape the barrier, because some of their keys let a reduction decrypt the witness. Nor does the barrier cover proofs whose challenges come from a random oracle rather than from $h$. Such proofs can still be merged if their challenges are [derived outside the merge circuit](native-challenge-aggregation.md).

## What the bounds come to

We [evaluate the bounds](../../code/recursion/soundness-through-recursion/bounds.py) at two [profiles](../../conventions.md#security-bounds). P1 has $\varepsilon=2^{-128}$ and 256-bit digests, and P2 has $\varepsilon=2^{-256}$ and 384-bit digests. Before constants, they allow about $2^{64}$ and $2^{128}$ quantum queries. In the table, $b$ bits means that the main term of the error reaches $1/2$ at $2^b$ quantum queries to ideal oracles. For six levels, every step of the adversary's running time counts as a query. Section A gives a proof system that meets our hypotheses with these errors. The figures take its circuits to be correct, and those for six levels also assume a bound on their size (A1).

| | One layer | Six typed levels |
|-|-|-|
| Covers | proofs without recursion | a merge of 1,024 transactions |
| Uses of the random-oracle heuristic | one | six |
| Distinct hash functions, with the application's | two | seven |
| Bits at P1 | 62.0 | 60.7 |
| Bits at P2 | 125.8 | 124.6 |

Summing over six levels costs little more than one bit. Honest traffic can cost far more. The one-layer bound does not charge honest provers for lucky challenges. The six-level bound, whose merge proofs are not hiding, counts the work of merging, and of extracting from the merges, as the adversary's own quantum queries. Take a year at 50,000 transactions per second, at P1, with no queries beyond that traffic. The one-layer term is then below $2^{-31}$, but by our estimate the six-level bound is already vacuous.

The extractor's speed also matters, because the witnesses go on to feed reductions to the application's hash. With quantum-addressable memory, the extractor takes time about $Q$ for $Q$ queries, plus one decoding per proof. Without such memory it takes about $Q^2$. We estimate that those reductions then certify nothing beyond $Q=2^{51}$ at P1, where collisions in 256-bit digests set the limit, and $2^{64}$ at P2, where the search for a 256-bit secret does. Both are fewer than that year's honest calls. Section G has the calculations.

Last, the circuits in [our prototype](../../code/shared/blake3-proof) call the proof's own hash. The wallet circuits do so under other *tweaks*, or domain separators. These bounds can reach them only if tweaks of one hash may be counted as distinct functions, and that question is open (Section E). Some merge circuits call the hash under the very tweaks that their own proof uses, so merging would also need separate tweaks for each level.

## A. The proof system

We start from an interactive oracle proof (IOP), in which the prover sends long arrays and the verifier reads a few symbols of each, and we compile it with Merkle trees and Fiat–Shamir. Two features of the compiler are there for the extractor. Every hash input says what it is for and which of its fields are digests, so a database without collisions can be parsed in only one way. And a proof's salted leaves are bound to its statement and a nonce, so the leaves of a simulated proof are of no use under any other statement or nonce.

A *call* is a hash call made by an honest prover or verifier, and a *query* is any use of the oracle.

### The oracle's format

The oracle maps a set $X$ of at most $2^m$ inputs to $`Y=\{0,1\}^n`$. An input is $`\xi=(t,u_1,\ldots,u_{w_0})`$, with a tweak $t$ and $w_0$ *slots* $`u_j\in\{0,1\}^{\sigma}`$. The *digest* $\mathrm{dg}(a)$ of an answer $a\in Y$ is its first $\sigma$ bits.

Answers are long, since one answer must hold the whole challenge of a round. We also need $n\ge\sigma+11$ and $n\ge 24$. With an extendable-output hash, the answer consists of all the output blocks on one input. A quantum query to one block then costs one query to the whole answer, made with the other response blocks in uniform superposition.

### The IOP

A recursive verifier postpones one expensive check. In our instance, it needs an evaluation of the public circuit matrices. It takes the value as a hint, and outputs a *claim* that the value is right. A recursive step *folds* its children's claims into one, so that they do not pile up. Abstractly, a claim is a string, and $\mathrm{True}$ is a fixed efficient predicate on claims that calls no oracle. It is evaluated only outside circuits.

Let $`R^{*}`$ be a relation that calls no oracle and is fixed before the oracle is drawn. A statement $x$ names its circuit and its *shape*, which is the list of all lengths in the protocol. In round $i=1,\ldots,\mu$ the prover sends a clear message $m_i$ and possibly some arrays of symbols, and receives a challenge $c_i\in Y$. Each array is either *open*, and could be shown in full, or *sealed*, so that only the symbols read may be shown. A *prefix* of round $i$ is all that precedes its challenge: $x$, the messages and arrays of rounds up to $i$, and $`c_1,\ldots,c_{i-1}`$.

Write $\mathbf m$ and $\mathbf c$ for the vectors of messages and challenges. The *succinct verifier* takes a hint string $\beta$ and reads symbols at positions determined by $(x,\mathbf m,\mathbf c)$. It accepts or rejects, and it outputs a list of claims that is a function of $(x,\mathbf m,\mathbf c,\beta)$. A transcript is *accepted* if, for some $\beta$, the succinct verifier accepts and all its claims are true. The *IOP view* $v$ consists of all clear messages, all open arrays in full, the sealed symbols at the positions read, and $\beta$.

We need three properties. A prover without a witness can succeed only by a lucky challenge. The IOP view can be simulated exactly, apart from some recognizable views, which the prover will withhold. And folding can turn a false claim into a true one only by a lucky challenge.

- **(H1) Round-by-round knowledge.** For every prefix $\pi$ of round $i$ there is a set $\mathrm{Bad}(\pi)\subseteq Y$ of density at most $\varepsilon$. There are an *extraction round* $`i^{*}`$ and a deterministic map $E$ on prefixes of that round, of time $t_E$, with the following property. If a transcript is accepted and none of its challenges is in the bad set of its prefix, then $`(x,E(\pi_{i^{*}}))\in R^{*}`$.
- **(H2) Perfect straight-line simulator.** There are an efficient predicate $\mathrm{Good}(x,v,\mathbf c)$ and an efficient simulator $\mathrm{Sim}(x)$. The simulator outputs $m_i$ and the open arrays of round $i$ from its randomness and $`c_1,\ldots,c_{i-1}`$, and at the end it outputs the sealed symbols that are read, and $\beta$. For every $`(x,W)\in R^{*}`$ and every good $(v,\mathbf c)$, the prover $P(x,W)$ and $\mathrm{Sim}(x)$, each fed with $\mathbf c$, produce $v$ with the same probability.
- **(H3) Folding.** A public-coin protocol with clear messages maps a list of claims to one claim. Every prefix (input claims, messages and earlier challenges) has a bad set of density at most $\varepsilon_F\le\varepsilon$. If its verifier accepts, no challenge is bad and the output claim is true, then all input claims are true. If all input claims are true, the honest folder is accepted with a true output for every sequence of challenges.

An extraction round can always be had by appending an empty round, at the price of one call. Completeness of the IOP is not among the hypotheses. Theorems 1 and 2(a), (b) hold even if no view is good, and then say nothing about honest proofs; Theorems 2(c) and 3(a) carry the prover's failure probability as a term.

Proposition 1, at the end of this section, shows that a variant of our [hiding binary-field IOP](../zero-knowledge/hiding-binary-iop.md) meets all three hypotheses, given a correct circuit and, for (H2), a hiding shape.

### The compiler

Each call below has its own tweak, which names the shape, the kind of call and its position. A slot of a tweak either holds *data* or is *wired* to exactly one child tweak, whose digest it must hold. For example, a node of a binary Merkle tree has two slots, wired to the tweaks of its left and right children. The wiring is acyclic, and no tweak has two slots wired to the same child tweak.

1. *The chain.* The transcript is hashed by a chain of calls, each wired to the one before. The first calls are the *preamble*. They absorb $x$ and a nonce $`\nu\in\{0,1\}^{\sigma}`$, which fills one data slot, and the digest of the last of them is the proof's *tag*. The calls of round $i$ absorb $m_i$, a *leaf key* $\kappa$ for each sealed array of that round, and the roots of the round's trees, which go in wired slots. The whole answer to the last call of round $i$ is $c_i$. The last call of round $`i^{*}`$ is the *extraction call*, and its input and answer are the *extraction pair*.
2. *Grinding.* The last call of a round may hold a proof-of-work counter in a data slot. The IOP verifier then asks for zero bits in $c_i$, and $\varepsilon$ includes this gain. The prover takes the least working counter below a cap, and aborts the attempt if there is none.
3. *Trees.* The call for a node is wired to lower nodes or to the last calls of leaves. A leaf is itself a chain of calls over a *leaf string*, in which call $j\ge 2$ has a *key slot* wired to call $j-1$. In an open array the leaf string is just the symbol.
4. *Sealed leaves.* In a sealed array the leaf string for a symbol $u$ is $\mathrm{enc}(\kappa,u,s)$, with a fresh uniform salt $s$ of at least $\sigma$ bits, and a public map $\mathrm{dec}(\kappa,\cdot)$ returns $u$. The leaf's first call has the tag in one data slot, and the first $\sigma$ bits of $s$ in another, which is its key slot. So every call of a sealed leaf has a key slot that is hard to guess until the leaf is opened. Salts, leaf strings and paths are never absorbed into the transcript. We write $c$ for the number of calls in one leaf, summed over the sealed arrays.
5. *The proof.* A proof $o$ holds $\nu$, the leaf keys, clear messages, roots and counters, the hint $\beta$, and the leaf strings and sibling digests of the positions read. The verifier $V'(x,o)$ makes the chain calls and the leaf and path calls of those positions, filling in the tag and the wired digests from its own calls. It checks each path against its root and runs the succinct verifier. The full verifier $\mathrm{Check}(x,o)$ runs $V'$ and evaluates $\mathrm{True}$ on all its claims.
6. *The prover.* An *attempt* draws a fresh nonce, leaf keys, salts and IOP randomness. It releases $o$ if the IOP view is good, and aborts otherwise. A request for a proof gets at most $n_a$ attempts. One attempt makes at most $q_P$ calls, counting all grinding tries up to the cap and the folding calls of its request.
7. *The fold chain.* Folding has a chain on its own tweaks, which name the children's shapes. Before its first challenge it absorbs, for each child, the digest of the child's last chain call (in a wired slot, one child per call) and the child's $\beta$. It then absorbs the folding messages, and its challenges are whole answers.

A *challenge tweak* is the tweak of the last call of a round, in a proof or in a fold chain, and $\mu$ bounds the number of rounds of both.

### The signed oracle

Let $(\mathrm{Gen},\mathrm{Sig},\mathrm{Ver})$ be a perfectly correct signature scheme on $X\times Y$ whose verifier calls no oracle. Let $H:X\to Y$ be uniform, and let the verification key $vk$ be public. A query draws fresh classical randomness $r$ and maps

```math
|\xi,y\rangle\mapsto|\xi,\ y\oplus(H(\xi),\mathrm{Sig}_{sk}(\xi,H(\xi);r))\rangle.
```

The key $sk$ is used nowhere else. If the scheme has correctness error $e$ per message, add $Qe$ to both bounds of Theorem 1, where $Q$ counts all queries; correctness is used only for the honest parties' classical calls.

A *signed pair* $(\xi,a,\alpha)$ is an input and an answer with a signature $\alpha$ such that $`\mathrm{Ver}_{vk}((\xi,a),\alpha)=1`$. A *trace* of an oracle algorithm is a list of signed pairs such that, when the algorithm's calls are answered in order from the list, its $l$-th call is the $l$-th $\xi$. Checking a trace takes no oracle, so a circuit can do it.

An implementation would need a trusted online party to hold $sk$, and every leaf string would pass through its hands. One cannot avoid this by dropping the signatures and using a public hash. The recursive relation is then a different circuit, and neither (H1) nor Lemma 3 carries over.

### The recursive relation

The application supplies a base relation $R_0$ and a step predicate $`\varphi(x;x_1,\ldots,x_{k'};w)`$, which says that $x$ may follow from $k'\le k$ earlier statements. For the simulation trapdoor we fix a predicate $\mathrm{Trap}(\tau,td)$ with an efficient sampler of pairs $(\tau,td)$. For instance, $td$ is uniform and $\tau=g(td)$ for a concrete function $g$. None of these calls $H$.

A pair $(x,W)$ is in $`R^{*}`$ if $W$ contains a true claim $`cl^{*}`$ and one of the following.

- *Base:* a witness $w$ with $(x,w)\in R_0$.
- *Trapdoor:* a value $td$ with $\mathrm{Trap}(\tau,td)$.
- *Step:* a witness $w$ and children $(x_j,o_j)$ with $`\varphi(x;x_1,\ldots,x_{k'};w)=1`$, an accepting trace of $V'(x_j,o_j)$ for each $j$, and an accepting trace of the fold verifier. The fold is wired to the last chain calls of the children's traces, absorbs their hints, and takes their claims to $`cl^{*}`$.

No circuit evaluates $\mathrm{True}$ on $`cl^{*}`$, and the outside verifier never sees it. Instead, to meet (H1) for this relation, the IOP itself has to reduce the truth of $`cl^{*}`$ to the claims that its verifier outputs, and to meet (H2) it has to hide $`cl^{*}`$ while doing so.

Base and trapdoor provers use a fixed true claim. An honest step always has a witness: if its children pass $\mathrm{Check}$ and $\varphi$ holds, then by (H3) and the correctness of the signature, the traces of these checks and of the honest folder form a valid $W$, whatever the oracle answered.

Statements need no height or counter, and $\varphi$ may allow $x=x_1$, as it does when a step only rerandomizes a proof. So nothing in the relation makes the extractor's descent stop, and we will have to prove that it does.

### An instance

Our [hiding binary-field IOP](../zero-knowledge/hiding-binary-iop.md) meets the three hypotheses after one addition. We use the terms of its Sections 3 and 4. It proves that a table $W$ of 64-bit words satisfies a circuit, with challenges from an extension $F$ of the field of words. A statement consists of the circuit's identifier and seven public words. The matrices of all circuits are stacked into one public matrix $M$, whose multilinear extension $\widetilde M$ has $n_M$ variables. A claim says that $\mathbf u^{\top}M\mathbf v=y$, for vectors with short descriptions. The hint $\beta$ holds the two values $v_1,v_2$ that the verifier cannot afford to compute, and each gives a claim. The folding protocol is that of its Section 4.8, and it outputs a *point claim* $(\mathsf p,\mathsf y)$, which says that $\widetilde M(\mathsf p)=\mathsf y$.

A merge proof there publishes this claim. But the point depends on the children, so whoever holds them could recognize it. We keep it in the witness, and publish instead a random point on a random line through it. On a line, $\widetilde M$ is a polynomial of degree at most $n_M$ in one variable, and the prover commits to that polynomial with everything else.

**The line step.** The circuit holds $`cl^{*}=(\mathsf p,\mathsf y)`$ in designated words outside the zone. Further such words hold a direction $\mathsf d\in F^{n_M}$ and the coefficients of a polynomial $\mathsf g$ of degree at most $n_M$, and the only constraint on them is $\mathsf g(0)=\mathsf y$. The honest prover draws $\mathsf d$ uniformly and puts $\mathsf g(Z)=\widetilde M(\mathsf p+Z\mathsf d)$. The protocol changes in four places.

1. The first challenge also holds a uniform $\vartheta\in F$, and the abort rule asks that $\vartheta\ne 0$.
2. With the message of step 1, the prover sends $\mathsf p'=\mathsf p+\vartheta\mathsf d$ and $\mathsf y'=\mathsf g(\vartheta)$, unpadded.
3. These $n_M+1$ equations are linear in $W$, and join the sum of step 4 under the next powers of $\alpha$.
4. The succinct verifier also outputs the claim $(\mathsf p',\mathsf y')$.

An empty round at the end is the extraction round. The sealed array lists the symbols $u[x]$ of level 0. Their salts and the key $a$ of the coset coding belong to the compiler, as the salts and the leaf key.

A circuit is *correct* for $`R^{*}`$ if two efficient maps exist. One takes every table that satisfies the circuit at $x$, and whose claim $(\mathsf p,\mathsf y)$ is true, to a witness for $x$. The other takes every witness to a table that holds its $`cl^{*}`$ if that is a point claim, or else a fixed true point claim, and satisfies the circuit for all $\mathsf d$ and $\mathsf g$ with $\mathsf g(0)=\mathsf y$. A relation whose witnesses never hold a claim, as in Corollary 2, omits the line step and every mention of $\mathsf p$, $\mathsf y$, $\mathsf d$ and $\mathsf g$ here and below.

**Proposition 1 (the hypotheses can be met).** Take a circuit that is correct for $`R^{*}`$, or several that all are, and let the succinct verifier reject a statement whose identifier names none of them.

- (a) (H1) holds with the round errors of Theorem 1 there, except that the error of the first challenge is the larger of the listed one and $n_ML_0/|F|$, and that of $\alpha$ grows by $(n_M+1)L_0/|F|$.
- (b) In a hiding shape, (H2) holds, with the oracle of level 0 sealed and the later oracles open.
- (c) The folding protocol for $N_c$ claims meets (H3) with $\varepsilon_F=\max(N_c-1,2)/|F|$.

All three hold for any finite extension $F$ of the field of words, and for a zone of $2^z\ge 256$ positions with the same four parts in the same order: the first $2^{z-2}\ge t_0$ positions, a mask on the next 32, one position $`p^{*}`$, and in the rest as many pads as Section 3.3 there counts.

*Proof.* (a) On an accepted transcript all claims are true, so the hints are the true values and the full verifier of that page accepts. We follow the proof of its Theorem 1. A candidate $(W,G)$ determines $\mathsf p$, $\mathsf y$, $\mathsf d$ and $\mathsf g$. At the start, call it live if $W$ satisfies the circuit and $(\mathsf p,\mathsf y)$ is true. After the first challenge, add to the conditions listed there that $\mathsf g(\vartheta)=\widetilde M(\mathsf p+\vartheta\mathsf d)$.

A candidate that violates the circuit is revived no more often than before. One that satisfies it and is dead has $\mathsf g(0)=\mathsf y\ne\widetilde M(\mathsf p)$. So $\mathsf g(Z)+\widetilde M(\mathsf p+Z\mathsf d)$ is a nonzero polynomial of degree at most $n_M$, and at most $n_M$ values of $\vartheta$ revive it.

If the claim $(\mathsf p',\mathsf y')$ is false, no continuation is accepted, and we leave the later bad sets empty. Otherwise, from the challenge $z$ up to $\alpha$, the added condition is that the $n_M+1$ new equations hold. They give $\mathsf g(\vartheta)=\mathsf y'=\widetilde M(\mathsf p')=\widetilde M(\mathsf p+\vartheta\mathsf d)$, and no challenge before $\alpha$ changes them. At $\alpha$ their errors are further coefficients of the same polynomial. The rest of the proof is unchanged. The map $E$ sees the whole transcript, follows the live parents back to the start, and applies the first map of correctness.

(b) Let $\mathrm{Good}$ say that the challenges pass the abort rule and have zero check bits, and fix such challenges. Since $\vartheta\ne 0$, the point $\mathsf p'$ is uniform, and $\mathsf y'=\widetilde M(\mathsf p')$. Now fix $\mathsf d$. The words outside the zone are then fixed, and satisfy the circuit and the new equations. These equations read no word of the zone, their weights depend only on the challenges, and their constants only on $(\mathsf p',\mathsf y')$. So the proof of Theorem 3 there goes through. The other messages of steps 1 to 9 apart from $e_0$, the vector $f_1$ and the first $R$ entries of the opened symbols are jointly uniform, whatever $\mathsf d$ is. They determine the rest of those symbols, and they determine $e_0$ by the equation for $\langle f_1,\mathbf A_1\rangle$ in step 9.

A straight-line simulator has to send $e_0$ before it knows $\lambda_3$. But $\mathbf A_1\ne 0$, because its entry at the position $`p^{*}`$ is $\lambda_3v_1\lambda_2$ times the weight of row 0, and the abort rule asks that all four be nonzero. So the same distribution has $e_0$ uniform as well, and $f_1$ uniform among the solutions of that equation. The simulator sends a uniform $\mathsf p'$ with $\widetilde M(\mathsf p')$, and uniform values for the other messages of steps 1 to 9. After $\lambda_3$ it draws $f_1$, from which it computes the later messages and oracles as the prover does. At the end it draws the opened symbols, and computes $\beta$ from the challenges. Like $\mathrm{True}$, it takes time linear in the size of $M$.

(c) Let a challenge be bad if the running claim is false before it and true after it. Lemma 10 there gives the densities and the conclusion. With true inputs the honest messages keep the running claim true for every challenge, so the true value of $\widetilde M$ at the final point passes the last check.

For the last sentence, the proofs of Theorems 1 and 3 and Lemma 10 there use $F$ only through its size and through the spans that the abort rule tests. They use the size of the zone only in that its first part spans the polynomials of degree below $2^{z-2}$, and that the zone and the mask are subcubes. ∎

Part (b) has content only if good challenges are likely, and whether they are depends on the field and on the shape. Over the 192-bit field, Lemma 7 of that page caps the abort probability at about $2^{-184}$. Over the 320-bit field we take $R\ge 32$ rows. The count in the same lemma then shows that the mask weights fail to span $F$ with probability less than $2^{-317}$. As the degree 5 is prime, each of the five row variables that falls outside the field of words enlarges the span of the row weights until it is $F$; hence that test can fail only if two of them fall inside, which has probability below $2^{-508}$. The remaining tests contribute no more than $2^8/|F|$.

In the line step the prover sends $n_M+1$ elements, the same number as a published point claim, and evaluates $\widetilde M$ at $n_M+1$ points. A point claim occupies at most 1,176 bytes in [the prototype](../../code/short-proofs/blake3-leaf-proof/counts.out), which means $n_M\le 48$.

The round errors depend on the shape, and on the matrices only through $n_M$. [We compute them](../../code/recursion/soundness-through-recursion/shapes.py) for $n_M\le 64$. At P1, the main shape of that page, which is hiding and has $2^{11}$ blocks of 256 words, has $\varepsilon\le 2^{-128}$. At P2, with a field of 320 bits and a zone of 512 positions, a hiding shape of $2^{13}$ such blocks has $\varepsilon\le 2^{-256}$. These are our *wallet proofs*. At both profiles there are plain shapes of up to $2^{20}$ blocks with the same errors. The figures for typed levels assume that these are large enough.

**Assumption A1 (circuit sizes).** Each typed level above the wallet proofs has a correct circuit in a plain shape of at most $2^{20}$ blocks.

The prototype's merge circuits make [under 30,000 hash calls](../../code/short-proofs/blake3-leaf-proof/counts.out), at one block each. So A1 leaves about 35 blocks per call, for wider hashes and for levels that compute two of them.

Theorem 1 needs (H1)–(H3) for the recursive relation, for every $vk$ and $\tau$, which enter the circuit and $M$ as constants. Proposition 1 gives them for any hiding shape with a correct circuit. Such a shape must be large enough to hold its own verifier with a signature check for each call (Section G). We know no concrete one, and so we give no security figure for the signed system.

## B. The extraction game and Theorem 1

### Two computational problems

The usual definition of a forgery, a signature on a message that was never queried, makes no sense when one query can touch every message. We use the *blind unforgeability* of [Alagic, Majenz, Russell and Song](https://eprint.iacr.org/2018/1150), here for signatures: the signer refuses a random set of messages, and the adversary has to sign one of those.

Their definition ranges over all blinding rates, and we need only the rate $3/4$. Each message is put in a set $B$ of *blinded* messages independently with probability $3/4$. The adversary gets $vk$ and quantum XOR access to the map that sends $M$ to $(1,0\ldots 0)$ if $M\in B$, and to $`(0,\mathrm{Sig}_{sk}(M;r))`$ otherwise, with a fresh classical $r$ for each query. It wins by outputting $(M,\alpha)$ with $M\in B$ and $`\mathrm{Ver}_{vk}(M,\alpha)=1`$. We write $`\mathrm{Adv}_{BU}`$ for the probability that it wins.

The second problem is *trapdoor search*. Here $`\mathrm{Adv}_{TD}`$ is the probability of finding, given $\tau$, some $td'$ with $\mathrm{Trap}(\tau,td')$. For $\tau=g(td)$ this is the quantum one-wayness of $g$.

### The game

A challenger plays all the honest provers and verifiers, and the adversary $A$ plays everyone else, including the environment. The challenger draws $(vk,sk)$, $H$ and $(\tau,td)$. The adversary gets $vk$ and $\tau$, runs in time $T$ and makes $q_A$ quantum queries. It also sends classical messages of three kinds, in any adaptive order.

- A *request of type (i)*, $`(x,(x_j,o_j)_j)`$, asks for a simulated proof of $x$. The proofs $(x_j,o_j)$ in a request are its *inputs*; there are at most $k$ of them, where $k\ge 1$, and there may be none. The challenger runs $\mathrm{Check}$ on each input and refuses if one fails. Otherwise it runs the prover on the trapdoor witness.
- A *request of type (ii)* asks for an honest proof. It is either $(x,w)\in R_0$ or a step $`(x,w,(x_j,o_j)_j)`$. The challenger tests $R_0$ or $\varphi$, runs $\mathrm{Check}$ on each input, and refuses on any failure. Otherwise it runs the prover on the honest witness $W$.
- A *submission* is a pair $(x,o)$. The challenger runs $\mathrm{Check}$ and returns the verdict.

All the challenger's calls are classical, and it never programs the oracle. It never reveals an attempt's randomness, apart from what its answer to the request shows. So a prover whose randomness may leak, even after its proofs are out, has to be played by $A$ from the start, and its calls count in $q_A$. The adversary's *view* is its final state together with all messages, answers and verdicts. A proof is *covered* if it is an accepted submission or an input of a request that was not refused. These are the proofs that the extractor must explain.

A check is *foreign* if the statement and nonce $(x,\nu)$ of its proof are not those of a proof that the challenger released earlier. The challenger refuses every message that could exceed one of three caps: $N$ attempts, $n_F$ foreign checks, and $q_V$ calls in all checks, where each check is counted with one extra call. Put

```math
q_{*}=q_A+\mu n_F,\qquad q_C=q_V+N(q_P+1),\qquad Q=q_A+q_C.
```

So $q_C$ counts the challenger's calls, and $Q$ counts all queries. The number $`q_{*}`$ counts the queries that could give the adversary a lucky challenge: its own, and those that the challenger makes to derive the challenges in foreign checks.

### What the extractor returns

Suppose that the adversary asks for a simulated proof of $x_1$, proves $x_2$ itself from a base witness, and submits a merge of the two. We want the extractor to return a graph with three nodes: a valid step, with one child marked as simulated and another that carries a witness for $x_2$.

In general, a *compliant DAG* is a finite directed acyclic graph in which each node carries a statement $x$ and one of three labels:

- a base witness for $x$;
- a witness $w$ and ordered children, with $\varphi=1$;
- the mark "simulated by request $r$", where $r$ is a request of type (i) for $x$ that was not refused, and the node's children carry the statements of that request's inputs.

The DAG *covers a view in order* if each covered proof is assigned a node with its statement, and every simulated node reachable from that node, itself included, belongs to a request that ended before the proof was checked. Without this last condition, an adversary could excuse a forgery by asking afterward for a simulated proof of the same statement.

Knowledge soundness is the case $N=0$, where the calls behind any honest proof that $A$ uses are counted in $q_A$. The general case is simulation-extractability with controlled malleability: simulated proofs can be extended only by valid steps. It is a notion about statements, so a new proof of a simulated statement does not count as a forgery. A step with a secret witness and adversarial inputs, such as a wallet's spend, is moved from type (ii) to type (i) by Corollary 1.

### How time is counted

The reductions have to store a compressed oracle, and we give their cost both with and without quantum-addressable memory. A *sparse memory* has one cell per address, each starting in the empty state $|\bot\rangle$. One step swaps the cell named by a quantum address register with a work register. A range of cells can be measured, and its entries listed, at one step per entry. After $t$ steps at most $t$ cells are off $|\bot\rangle$. So an ordinary circuit can keep them in a sorted list, as Zhandry does, and simulate $t$ steps in size $\tilde{O}(t^2)$.

### The theorem

Our extractor is an *emulator*. It plays the oracle and the challenger for $A$, and then explains the proofs that it has seen.

**Theorem 1 (signed oracle).** Suppose that (H1)–(H3) hold for the recursive relation, for every $vk$ and $\tau$, and compile the IOP as in Section A with the signed oracle. There is an emulator that runs $A$ once and outputs a view and a graph. The view is within trace distance

```math
\delta_{view}=cN'+2Q\sqrt{N/2^{\sigma}},\qquad N'=2N\sqrt{Q/2^{\sigma}},
```

of the real view. The graph is a compliant DAG of at most $Q$ nodes that covers the view in order, except with probability

```math
\delta_{ext}=\delta_{ro}+\frac{4}{3}(\mathrm{Adv}_{BU}+N')+\mathrm{Adv}_{TD}+\delta_{*},
```

where the advantages are those of two reductions, and

```math
\delta_{ro}=8\left(q_{*}\sqrt{\varepsilon+I}+q_C\sqrt{I}\right)^2,\qquad I=\frac{Q+N}{2^{\sigma}}+\frac{kQ}{2^n},
```

```math
\delta_{*}=\frac{4}{3}\delta_0+5Q^{3/2}2^{-n/2},\qquad\delta_0=\sqrt{8Q/2^n}+Q2^{9-n/2}+Q2^{-848}+2^{m-2953}.
```

The emulator and both reductions take $`T+\tilde{O}(Q)+n_Dt_{node}`$ steps with a sparse memory. If $A$ is a circuit of size $T$, they are circuits of size $T+\tilde{O}(Q^2)$ followed by $`n_Dt_{node}`$ classical steps. Here $\tilde{O}$ hides the work per call (signing, simulating and checking), $n_D\le Q$ is the number of nodes expanded, and $`t_{node}`$ is $t_E$ plus the time to read one prefix and test one witness. The reduction to blind unforgeability makes at most $5Q$ queries, plus 2048 for each call in an opened sealed leaf of a released proof.

The main term is $`\delta_{ro}`$. In it, $I$ bounds the probability that one new answer matches something that was fixed before it. Every query pays $I$, but only the $`q_{*}`$ queries that could help a cheating prover pay $\varepsilon$. Depth appears nowhere, and the arity $k$ appears only over $2^n$. The remainder $`\delta_{*}`$ is below $2^{-720}$ at the sizes of Section G.

The theorem takes the prover's salts and other randomness to be uniform. An attempt may instead expand them from a fresh seed. Suppose first that it does so with $H$, by calls that each have a tweak of their own, count in $q_P$ and hold a $\sigma$-bit seed in the key slot. In the proof of Lemma 5 these calls form one more layer, and the seeds are key strings that are never read. So $c$ becomes $c+1$, and a chain of calls that first derives the key from the seed, again with a tweak for each call, adds its length.

Suppose next that the seed has $\sigma'$ bits and is expanded by a further random oracle, which no circuit computes and whose queries count in $Q$. If the seeds are distinct, this is the same as giving each attempt uniform randomness and resetting that oracle to it at the attempt's seed. Replacing queries one at a time, as in Lemma 5, removes the resets. So $`\delta_{view}`$ grows by $`2Q\sqrt{N/2^{\sigma'}}+N^2/2^{\sigma'+1}`$. Our hiding IOP takes $\sigma'=\sigma$ (its Section 3.5), and the growth is then at most $5/4$ of the second term of $`\delta_{view}`$. For a concrete generator the added term is $N$ times its advantage, against a distinguisher that also simulates $H$, and the bound then covers efficiently decidable events.

To use the theorem, take any event on views, such as a ledger that has gained value. Its real probability is at most $`\delta_{view}+\delta_{ext}`$, plus the probability that the emulator outputs such a view together with a compliant DAG that covers it in order. The emulator programs its simulated oracle, but that happens only inside this argument.

## C. Four lemmas

A classical proof would use the log of queries in two ways: accidents in the log are rare, and every answer that anyone relies on is in the log. Lemma 1 gives the first fact for a measured database. Lemmas 2 and 3 give the second, for honest calls and for signed pairs. Lemma 4 prepares the IOP's simulator for Fiat–Shamir.

### The compressed oracle

Put $L=2^n$. We defer all measurements and purify all randomness. In the *purified picture*, each input $\xi$ has a *cell* $\mathbb{C}^Y$ that holds its answer, and starts in the uniform superposition $|+\rangle=L^{-1/2}\sum_a|a\rangle$. A query is a unitary

```math
U=\sum_{\xi,a}|\xi\rangle\langle\xi|\otimes|a\rangle\langle a|_{\xi}\otimes U_{\xi,a}.
```

It is controlled on the input register and on the value in that input's cell, and $`U_{\xi,a}`$ acts on the remaining registers outside the cells. This form covers plain, signed and classical queries, and queries that are answered from a side table without reading the cell. Cells are used only as controls, so tracing them out gives the run with a uniform $H$.

A cell that is still in $|+\rangle$ holds an answer about which nobody knows anything, and compression relabels that state as empty. Add a basis vector $|\bot\rangle$ to each cell, extend $U$ by any unitary $`U_{\xi,\bot}`$, and let

```math
C=1-zz^{*},\qquad z=|+\rangle-|\bot\rangle,\qquad\Vert z\Vert^2=2.
```

Then $C$ swaps $|+\rangle$ and $|\bot\rangle$ and fixes their orthogonal complement, and $C^2=1$. The *compressed picture* conjugates everything by $C$ on every cell. Cells now start in $|\bot\rangle$, and a query acts as $CUC$ on the queried cell. The registers outside the cells have the same state in both pictures.

A basis state of the cells is a partial function $D$, the *database*, whose pairs we call *entries*. A query changes one cell, so after $q$ queries the state lies on databases with $|D|\le q$. A sparse memory with address set $X$ holds the cells, at two steps per query. In the purified picture, measuring $D$ means testing each cell for $|+\rangle$, recording $\bot$ if the test succeeds, and measuring the cell's value if not.

The emulator will want to put some of its own random choices in the database, so that properties of databases can refer to them. A *private entry* is an extra cell $\eta$, outside $X$, that is named by a register and never queried. It is taken once from $|\bot\rangle$ to $L^{-1/2}\sum_a|a\rangle|a\rangle$, with the copy in a register outside the cells.

We use two facts throughout. For unit vectors $\phi$ and $\phi'$, the probabilities of any event differ by at most $\Vert\phi-\phi'\Vert$, and so do reduced states in trace distance. Also, classical messages and calls are copied to *records* that are never changed, so different histories stay orthogonal. A bound on a squared norm that holds given each history therefore holds on average, even when the history decides at what time a step occurs.

### Accidents are rare

Suppose that adding one random answer to a database changes whether it has some property with probability at most $I_1$. After $Q$ classical queries the property holds with probability at most $QI_1$. Quantum queries add amplitudes in place of probabilities, which gives a constant times $Q^2I_1$. Such *instability* bounds are due to [Chiesa, Manohar and Spooner](https://eprint.iacr.org/2019/834), and [Don, Fehr, Majenz and Schaffner](https://eprint.iacr.org/2022/270) use related ones to extract from commit-and-open proofs. Don et al. work in the framework of [Chung, Fehr, Huang and Liao](https://eprint.iacr.org/2020/1305), whose Lemma 5.6 bounds the final amplitude by a sum of one term for each round of queries.

We need a version that charges different queries at different rates. Section G counts up to $2^{68}$ honest calls in a year, and charging each of them for a lucky challenge at $\varepsilon=2^{-128}$ would make the bound vacuous.

**Lemma 1 (instability).** Let $\mathcal{P}$ be a fixed property of databases that is false on the empty one. A *block* is a pair $(\xi,D')$ with $`|D'|<Q`$ and $`\xi\notin\mathrm{dom}\,D'`$. Its *flip fraction* is the fraction of values $a$ with $`\mathcal{P}(D'\cup\{(\xi,a)\})\ne\mathcal{P}(D')`$. Suppose that every block has flip fraction at most $I_1$, and that there are at most $Q$ *steps*, each a query or a private entry.

(a) $\Pr[\mathcal{P}(D)]\le 8Q^2I_1$.

(b) Call a block *light* if its flip fraction is at most $I_0$. Suppose that before each step a mark, heavy or light, is written to a record, with at most $q_1$ heavy and $q_0$ light marks in every history. Suppose that before each step marked light, given the marks so far, measuring $\xi$ and the database off $\xi$ would give a light block except with probability $\zeta_0$. Then

```math
\sqrt{\Pr[\mathcal{P}(D)]}\le q_1\sqrt{8I_1}+q_0\left(\sqrt{8I_0}+\sqrt{\zeta_0}\right).
```

*Proof.* Part (a) is part (b) with all marks heavy. Let $`\Pi_{\mathcal{P}}`$ project on the databases with the property. Operations outside the cells commute with it, so we first bound the amplitude that one step moves into $\mathcal{P}$.

A query $O=CUC$ is a direct sum over blocks, and the state lies on $`|D'|<Q`$. In a block of flip fraction $I'$, let $\Pi$ project the cell on the values that flip $\mathcal{P}(D')$, so that $|\bot\rangle$ is in the range of $1-\Pi$. On this block $`\Pi_{\mathcal{P}}`$ is either $\Pi$ or $1-\Pi$. Since $\Pi z=\Pi|+\rangle$ has norm $\sqrt{I'}$, we get $`\Vert\Pi zz^{*}\Vert\le\sqrt{2I'}`$. As $U$ commutes with $\Pi$,

```math
\Pi CUC(1-\Pi)=-U\Pi zz^{*}(1-\Pi)-\Pi zz^{*}UC(1-\Pi),
```

which has norm at most $2\sqrt{2I'}$. The operator $(1-\Pi)O\Pi$ is the adjoint of the same expression for $`U^{*}`$. So $`\Upsilon=\Pi_{\mathcal{P}}O(1-\Pi_{\mathcal{P}})`$ is block diagonal, with norm at most $\sqrt{8I'}$ on this block. The same holds for a private entry, which is an isometry that puts amplitude $\sqrt{I'}$ on $\mathcal{P}$ in a block where $\mathcal{P}(D')$ is false.

Now we add up the steps. The heavy steps may come at different times in different histories, so we group them by rank: the first heavy step of every history together, then the second, and so on.

Pad each history to $Q$ steps with idle steps, on which $\Upsilon=0$. Let $O_l$ and $\Upsilon_l$ be the operators of step $l$, and let $\phi_l$ be the state just before it, with the marks $b_1,\ldots,b_l$ written. Unrolling $`\Pi_{\mathcal{P}}O_l\phi_l=\Pi_{\mathcal{P}}O_l\Pi_{\mathcal{P}}\phi_l+\Upsilon_l\phi_l`$ shows that the part of the final state in $\mathcal{P}$ is $\sum_l\Psi_l\Upsilon_l\phi_l$. Here $\Psi_l$ is the product of all later operations, with $`\Pi_{\mathcal{P}}`$ inserted after each. It is a contraction, and both $\Psi_l$ and $\Upsilon_l$ preserve $b_1,\ldots,b_l$.

Let $`\Pi_{l,b,j}`$ project on the event that step $l$ is the $j$-th step with mark $b$, and fix $(b,j)$. These projectors are orthogonal for different $l$. So the vectors $`\Psi_l\Upsilon_l\Pi_{l,b,j}\phi_l`$ are orthogonal, and $`\sum_l\Vert\Pi_{l,b,j}\phi_l\Vert^2\le 1`$. For a heavy mark, each vector has norm at most $`\sqrt{8I_1}\,\Vert\Pi_{l,b,j}\phi_l\Vert`$. For a light mark, split $`\Pi_{l,b,j}\phi_l`$ into its part on light blocks and the rest, to get norm at most $`(\sqrt{8I_0}+\sqrt{\zeta_0})\Vert\Pi_{l,b,j}\phi_l\Vert`$. So the sum over $l$ has norm at most $\sqrt{8I_1}$ in the first case and $\sqrt{8I_0}+\sqrt{\zeta_0}$ in the second. Add these over the $q_1+q_0$ pairs $(b,j)$. ∎

### Answers are recorded

**Lemma 2 (classical calls are recorded).** If $q'$ calls are classical and answered from their cells, then at any later time, given the records, measuring $D$ shows all their pairs except with probability $2q'/2^n$.

*Proof.* In the purified picture, such a call copies the cell's value to a record that is never changed, and later steps use the value only as a control. Given the records, each such cell is therefore in a basis state $|a\rangle$, in product with the rest. The measurement shows $a$ with probability $\langle a|C|a\rangle^2=(1-1/L)^2\ge 1-2/L$. ∎

To simulate proofs, the emulator will program the oracle. It keeps the programmed points in a *side table* $\mathrm{Ov}$, which overrides the cells. Programming goes unnoticed at a point with a fresh random key slot, because that point's cell is almost surely untouched and can be swapped for a new one. The next observation makes this precise, and plays the part of the reprogramming lemma of [Grilo, Hövelmanns, Hülsing and Majenz](https://eprint.iacr.org/2020/1361).

**The swap step.** Suppose that a step concerns points $\xi_1,\ldots,\xi_b$ with distinct tweaks. Suppose that the key slot of each $\xi_l$ holds a string $ks_l$ that is uniform and independent of the joint state of the cells at these tweaks, the list of tweaks and the part of $\mathrm{Ov}$ at these tweaks. Suppose also that the state $\phi$ lies on configurations with at most $Q$ points that are off $|+\rangle$ or in $`\mathrm{dom}\,\mathrm{Ov}`$. Let $\Pi_0$ project on the event that all $\xi_l$ are in $|+\rangle$ and outside $`\mathrm{dom}\,\mathrm{Ov}`$. Then $\Vert(1-\Pi_0)\phi\Vert^2\le Q/2^{\sigma}$, and so two isometries that agree on the range of $\Pi_0$ differ on $\phi$ by at most $2\sqrt{Q/2^{\sigma}}$.

To see this, measure the set of those at most $Q$ points. Each has the tweak of at most one $\xi_l$, and can equal $\xi_l$ only if its key slot equals $ks_l$, which has probability $2^{-\sigma}$. The bound does not depend on $b$, so we can treat one call in every leaf of a tree for the price of a single point.

### Signed pairs are recorded

The pairs inside a witness were not queried by the emulator, and all that vouches for them is a signature. Classically that is plainly enough, since a pair that is missing from the log was never signed. But one quantum query returns a superposition of signatures on all pairs. We have to turn a signed pair that is missing from the database into a signature on a *blinded* message.

The idea is to let the blinding choose the oracle. For each input $\xi$, about a quarter of the pairs $(\xi,a)$ are unblinded, and the reduction draws $H(\xi)$ from among those answers. Since the blinding is random, $H$ still looks uniform, and the reduction never needs a signature that its signer would refuse. Yet a pair that the database does not hold is blinded with probability about $3/4$, and a signature on it then wins the game.

Two things need care. The reduction's cells start in the uniform superposition over the unblinded answers only, so it measures a slightly different database, and we must show that the difference is small. It also has to prepare that superposition, although it can see the blinding only by querying the signer. This is where the rate $3/4$ helps. When exactly a quarter of all values are marked, one Grover iteration takes the uniform superposition over all values to the uniform superposition over the marked ones.

**Lemma 3 (signed pairs are recorded).** Consider a process that makes signed queries and at most $N$ programming steps, and uses $sk$ only to answer queries. Let its queries and programmed points number at most $Q$.

A *programming step* takes classical digests $y_l$ and classical points $\xi_l$ with distinct tweaks, whose key slots hold uniform strings drawn at that step, after the tweaks are fixed. It draws $\omega_l$ uniformly from $`\{0,1\}^{n-\sigma}`$ and sets $\mathrm{Ov}(\xi_l)=(y_l,\omega_l)$. Later queries on $`\mathrm{dom}\,\mathrm{Ov}`$ are answered and signed from $\mathrm{Ov}$.

At the end $D$ is measured, and an algorithm $F$, which makes no query and does not read $sk$, reads $D$ and the registers. Let $p$ be the probability that $F$ returns a signed pair $(\xi,a,\alpha)$ with $`\xi\notin\mathrm{dom}\,\mathrm{Ov}`$ and $D(\xi)\ne a$. Then, with $N'$ and $\delta_0$ as in Theorem 1,

```math
p\le\frac{4}{3}(\mathrm{Adv}_{BU}+N'+\delta_0)
```

for an adversary that runs the process and $F$ once.

*Proof.* Let $`S_{\xi}=\{a:(\xi,a)\notin B\}`$ be the set of unblinded answers at $\xi$. For a set $S\subseteq Y$, write $s=|S|$, and write $|u_S\rangle$ for the uniform superposition over $S$. Put $\theta=2^{5-n/2}\le 2^{-7}$, and call $S$ *typical* if $s/L\in[\frac{1}{4}-\theta,\frac{1}{4}+\theta]$. By Hoeffding's inequality, $`S_{\xi}`$ is atypical with probability at most $`2e^{-2L\theta^2}=2e^{-2048}<2^{-2953}`$. Let $\rho$ be the distribution of $`S_{\xi}`$ given that it is typical. It is invariant under all permutations of $Y$.

*Attaching a set to each cell.* We can draw a set and then an answer in it, or an answer and then a set around it. The second order is described by

```math
J|a\rangle=|a\rangle\sum_{S\ni a}\sqrt{\rho(S)L/s}\,|S\rangle.
```

By symmetry $\Pr[a\in S\mid s]=s/L$, so $`\sum_{S\ni a}\rho(S)L/s=1`$ and $J$ is an isometry. It is controlled on $a$, so it commutes with queries and with measuring $a$. Put

```math
\psi=J|+\rangle=\sum_S\sqrt{\rho(S)}\,|u_S\rangle|S\rangle,\qquad\Pi=\sum_S|u_S\rangle\langle u_S|\otimes|S\rangle\langle S|,\qquad P_{+}=|+\rangle\langle+|.
```

The real process tests a cell for emptiness with $`P_{+}`$, and the reduction will use $\Pi$. We have $\Pi\psi=\psi$. The matrix $`J^{*}\Pi J`$ has entries $`\sum_{S\ni a,a'}\rho(S)L/s^2`$, which equal $\mathbb{E}[1/s]$ on the diagonal and $(1-\mathbb{E}[1/s])/(L-1)$ off it. So the two tests nearly agree:

```math
J^{*}\Pi J=P_{+}+\delta^2(1-P_{+}),\qquad\delta^2=\frac{L\,\mathbb{E}[1/s]-1}{L-1}\le\frac{3.2}{L-1}\le\frac{4}{L}.
```

We now pass from the real process to the reduction through three worlds.

*World 0: the real process, with sets attached.* Apply $J$ to every cell at the start, which changes nothing observable. To draw $\omega_l$, take an ancilla cell in the state $\psi$, list 2048 distinct uniform candidates, and output the first $\omega$ for which $(y_l,\omega)$ is in the ancilla's set. If there is none, output the first candidate and raise a private flag. By symmetry $\omega_l$ is uniform and independent of the other registers, so the process is unchanged. Without the condition of typicality, all the candidates would miss the set with probability exactly $(3/4)^{2048}$, and conditioning at most doubles this. So a flag is raised with probability at most $`2(3/4)^{2048}<2^{-848}`$ per point.

At the end, measure each cell by $\Theta_0$, which records $\bot$ if the cell is in $\psi$ and otherwise measures $a$. This is the measurement of $D$. Then measure all the sets $`S_{\xi}`$. Let $\mathcal{E}$ be the event that $F$ succeeds, its answer $a$ is outside $`S_{\xi}`$, and no flag is raised.

Since $J$ could as well be applied last, we know the distribution of $`S_{\xi}`$ given $D$ and all the registers. It is $\rho$ if $D(\xi)=\bot$. If $D(\xi)=a'\ne a$, then $`S_{\xi}`$ is a typical set that contains $a'$ and is otherwise symmetric. Given $s$, the probability that $`a\in S_{\xi}`$ is $s/L$ in the first case and $(s-1)/(L-1)$ in the second, and both are at most $\frac{1}{4}+\theta$. So in World 0,

```math
\Pr[\mathcal{E}]\ge\frac{3}{4}p-\theta-Q2^{-848}.
```

*World 1: programmed points use their own sets.* A programmed answer has to be signed too, so it should be unblinded at its own input. In each programming step, first raise a flag if some $`\xi_l\in\mathrm{dom}\,\mathrm{Ov}`$, and otherwise swap each cell $\xi_l$ with its ancilla while that is still in $\psi$, and only then draw $\omega_l$ from the set that the ancilla now holds. All cells stay in the range of $J$, with $\psi$ in the role of $|+\rangle$, and swaps do not add cells off $\psi$. On the range of $\Pi_0$ both registers are in $\psi$, so the swap is the identity. The key strings are fresh in every hybrid, so the swap step applies, and changing the $N$ steps one at a time costs $N'$ in all.

*World 2: the reduction's measurement.* Replace $\Theta_0$ by $\Theta_1$, which records $\bot$ if $\Pi$ holds and otherwise measures $a$. As isometries from $\mathbb{C}^Y$ that write a record bit, the two are

```math
\Theta_0=|0\rangle\psi\langle+|+|1\rangle J(1-P_{+}),\qquad\Theta_1=|0\rangle\Pi J+|1\rangle(1-\Pi)J.
```

Both are followed by the same measurement: of the bit, of $S$ and, if the bit is 1, of $a$. Using $`\psi^{*}\Pi J=\psi^{*}J=\langle+|`$,

```math
\Theta_0^{*}\Theta_1=P_{+}+(1-P_{+})(1-J^{*}\Pi J)=P_{+}+(1-\delta^2)(1-P_{+}).
```

Split the final state by the set $Z$ of cells that are off $|+\rangle$, where $|Z|\le Q$. On each part, the tensor power of $`\Theta_0^{*}\Theta_1`$ is the scalar $(1-\delta^2)^{|Z|}$. So the squared distance between Worlds 1 and 2 is at most $2-2(1-\delta^2)^Q\le 8Q/L$.

*The forger.* In World 2 every $S$ register is only a control, so it can be measured first. Each cell then starts in $`|u_{S_{\xi}}\rangle`$ with $`S_{\xi}\sim\rho`$, and stays supported on $`S_{\xi}`$. A programmed point uses its original $`S_{\xi}`$ to choose $\omega$, and its replacement cell is untouched and recorded as $\bot$. Until a flag is raised, only unblinded pairs are signed. Finally, $\Theta_1$ is the database measurement for the compression $C_S$ that swaps $|u_S\rangle$ and $|\bot\rangle$.

So, given that all the sets $`S_{\xi}`$ are typical, World 2 is a compressed run against the blinded signer. The forger drops the entries of programmed points, tests candidates for $\omega$ by classical queries, and stops at a flag. On $\mathcal{E}$, its output is a signature on a blinded message.

*Implementing the compression.* It remains to apply $C_S$. Let $\Pi_S$ project on the values in $S$. Query the signer once, with the signature register in uniform superposition and the qubit that reports blinding in $|-\rangle$, or in $|+\rangle$ when the cell is $\bot$. This gives the phase $\pm(1-2\Pi_S)$, and a controlled sign fixes the $\pm$. So one query implements the Grover iteration $`\mathrm{Gr}=(2P_{+}-1)(1-2\Pi_S)`$ on $\mathbb{C}^Y$, extended by $`\mathrm{Gr}\,|\bot\rangle=|\bot\rangle`$. With $\sin^2\chi=s/L$,

```math
\mathrm{Gr}\,|+\rangle=\sin 3\chi\,|u_S\rangle+\cos 3\chi\,|u_{Y\setminus S}\rangle,
```

which is at angle $3|\chi-\pi/6|$ from $|u_S\rangle$. The derivative of $\sin^2\chi$ is $\sin 2\chi\ge 0.85$ on the typical range, so this angle is at most $3.6\theta$.

The forger uses $`\mathrm{Gr}\,C\,\mathrm{Gr}^{-1}=1-z'z^{\prime*}`$ in place of $`C_S=1-z_Sz_S^{*}`$, where $`z'=\mathrm{Gr}\,|+\rangle-|\bot\rangle`$ and $z_S=|u_S\rangle-|\bot\rangle$. These are real vectors of squared norm 2, and if $\chi'$ is the angle between them, then

```math
\Vert z'z^{\prime*}-z_Sz_S^{*}\Vert=2\sin\chi'\le\sqrt{2}\,\Vert z'-z_S\Vert\le 5.1\theta.
```

The exact run with $C_S$ meets only unblinded values, and this bound on each replacement is in operator norm, so the errors add. With two compressions per query they come to $10.2\theta Q$, and each query takes five queries to the signer.

Collecting the losses, and adding the probability that any of the at most $2^m$ sets is atypical,

```math
\mathrm{Adv}_{BU}\ge\frac{3}{4}p-\theta-Q2^{-848}-N'-\sqrt{8Q/L}-10.2\theta Q-2^{m-2953}.
```

Since $11.2\theta Q\le Q2^{9-n/2}$, the lemma follows. ∎

### Simulating with Fiat–Shamir challenges

(H2) speaks of challenges that are fixed in advance, while Fiat–Shamir computes them from the messages. Since the simulation is exact, this makes no difference.

**Lemma 4 (adaptive challenges).** Let each $c_i$ be any function of the clear messages and open arrays of rounds up to $i$, with a value in $Y$ or "abort". Let the outcome be the IOP view if it is good and there was no abort, and "abort" otherwise. Under (H2), for $`(x,W)\in R^{*}`$, the outcome has the same distribution for $P(x,W)$ and for $\mathrm{Sim}(x)$.

*Proof.* A view $v$ determines the challenges $\mathbf c(v)$ that it induces. By induction on the rounds, for each value of a machine's randomness, the interaction yields $v$ exactly when the machine fed with the fixed vector $\mathbf c(v)$ yields $v$. So each good $v$ has the same probability under both machines, and "abort" has the remaining mass. ∎

## D. The emulator

### Proving without a witness

The emulator has to answer requests without the trapdoor, since a trapdoor that it extracts should be a solution to trapdoor search. In fact its proofs use no witness at all. It picks the digests of the sealed leaves at random, builds the trees over them, and runs the IOP's simulator. Only at the end does it learn which sealed symbols are read and what they should be. It then programs the oracle so that those symbols, with fresh salts, hash to the digests that it picked.

In detail, the emulator runs the compressed signed oracle with a side table $\mathrm{Ov}$, empty at first. For each attempt $i\le N$ and each tweak $t$ of a sealed leaf, let $`y_{i,t}\in\{0,1\}^{\sigma}`$ be uniform, and sampled when it is needed. The emulator runs checks by classical queries, and keeps their traces.

It also keeps a diary in the database, as private entries numbered in time order. The *name* of a private entry holds its number, a statement or a blank, a list $\Lambda$ of at most $k$ pairs, and a *pointer*, which is the number and value of the previous private entry. After each accepted submission, the emulator makes a private entry with a blank, whose list is the extraction pair in the submission's trace. Attempt $i$, for the statement $x=x_i$, runs as follows.

1. Make a private entry $\eta_i$ with statement $x_i$, whose list $\Lambda_i$ holds the extraction pairs in the traces of the request's inputs, if any. Set the nonce $\nu_i$ to the digest of this entry's value. Draw the leaf keys $\kappa$.
2. Run $\mathrm{Sim}(x)$. The digest of a sealed leaf is $`y_{i,t}`$, where $t$ is the tweak of its last call. Make all calls for the chain, the tree nodes and the open leaves as classical queries, and keep the signed pairs of the preamble.
3. If the IOP view is good, draw a salt for each sealed leaf that is read, and form its leaf string and the inputs of its calls. The key slot of call $j\ge 2$ is $`y_{i,t'}`$, where $t'$ is the tweak of call $j-1$. Program each of these points, of tweak $t$, to $`(y_{i,t},\omega)`$ with $\omega$ uniform, and release $o$.

Queries, programmed points and private entries number at most $Q$. Step 3 is a programming step in the sense of Lemma 3: its tweaks are distinct, and each key slot holds a salt or an inner digest $`y_{i,t'}`$ that is first drawn at that moment.

**Lemma 5 (the simulated view).** The real and simulated views differ by at most $`\delta_{view}`$.

*Proof.* Hybrid 0 is the real game. We make the answers in sealed leaves fresh, then forget the leaves that are never opened, and then replace the prover by the simulator. The prover's witness is valid in every hybrid, since it is built from signed answers.

*Fresh answers.* The prover's calls in sealed leaves are classical. Order them in layers, one for each array and each position $j$ in a leaf's chain. There are $c$ layers per attempt, and the tweaks within a layer are distinct. Hybrid 1 swaps the cells of each layer with fresh cells in $|+\rangle$ before the calls are made.

Introduce the swaps in time order, so that each is evaluated on a state in which all earlier layers are swapped. The key slots are then fresh salts if $j=1$, and otherwise digests of the fresh cells of layer $j-1$, drawn by steps that do not touch cells at the tweaks of layer $j$. At most $Q$ points have been queried or swapped. So the swap step applies $cN$ times, at $2\sqrt{Q/2^{\sigma}}$ each.

In Hybrid 1 these calls get fresh uniform answers $`(y_{i,t},\omega)`$ that override the oracle from then on, which is to say that they form a side table. After its inputs are checked, a request makes no other call on the tweaks of sealed leaves and uses no other answer there. So the table's entries may be written at the end of each attempt.

*Forgetting the unopened leaves.* Hybrid 2 writes only the chains of leaves that are read in released attempts. Fix $H$, $sk$ and the signing randomness. Let $\Pi_1$ project on the inputs that have the tweak of a call in a sealed leaf, and whose key slot equals the key string of that call in some finished attempt in which the leaf was not released. The oracles of the two hybrids differ only on such inputs. Replacing queries one at a time, starting from the last, shows that the final states differ by at most $\sum_l 2\Vert\Pi_1\phi_l\Vert$, where $\phi_l$ is the state of Hybrid 2 before query $l$.

Hybrid 2 never reads these key strings, which are the salts and inner digests of unreleased leaves. So they are uniform given everything else, and there are at most $N$ for each tweak. Hence $\Vert\Pi_1\phi_l\Vert^2\le N/2^{\sigma}$, and the cost is $2Q\sqrt{N/2^{\sigma}}$.

*Replacing the prover.* In Hybrid 2, fix $H$, the table, and the nonce, leaf keys and sealed-leaf digests of an attempt. These are independent of the IOP's randomness. Each challenge, with its counter or an abort, is now a function of the messages and open arrays so far. The released proof and the new table entries are a randomized function of the IOP view and the fixed data, and the prover's calls to a fixed function leave no other mark. So Lemma 4 replaces $P(x,W)$ by $\mathrm{Sim}(x)$ exactly. The folding calls are then unused, and we drop them. Drawing $\nu$ as the digest of a private entry does not change its distribution. ∎

### Reading a database

Let $\mathrm{Col}$ be the property that two entries of $D$ on $X$ have the same tweak and the same digest. Outside $\mathrm{Col}$, a wired slot points to at most one entry, the one with the child tweak and that digest. Starting from an input $\xi$, follow each wired slot to its entry, if there is one, and repeat. Since the wiring is acyclic, this stops, and it never looks at an entry with the tweak of $\xi$. It defines the *reading* $`\mathrm{rd}_D(\xi)`$ in two cases.

- If $\xi$ is a last call of round $i$ and its chain is complete back to the first call, the reading is a prefix of round $i$. It takes $x$, $\nu$, the messages and the keys from data slots, and the challenges from the entries' values. It takes each symbol from its leaf string, or uses a default symbol if the path or the leaf's chain is incomplete. (H1) covers all prefixes, so default symbols need no special treatment.
- If $\xi$ is a challenge call of a fold chain, and that chain and the children's chains are complete, the reading is a folding prefix. Its input claims are computed from the children's $(x,\mathbf m,\mathbf c,\beta)$.

Otherwise the reading is undefined.

### Bad databases

Could a proof contain itself? Its witness is determined by the reading of its extraction call, and so, unless someone guessed a digest, it is fixed before that call is answered. But a witness contains the extraction pairs of its children, answers included. A proof that contained itself would have predicted its own $n$-bit answer. In a longer cycle, the same is true of whichever extraction call was answered last. [Chakraborty et al.](https://eprint.iacr.org/2025/311) rule out cycles by such a last-query argument for classical adversaries. Quantum queries come in no order that we can observe, so we make a cycle a property of the database, and bound its instability.

To do so, we define a graph from $D$. Its *extraction vertices* are the entries $\xi$ on the tweak of an extraction call whose reading is defined. Parse $`E(\mathrm{rd}_D(\xi))`$ as a witness, and let the list $\Lambda(\xi)$ hold the at most $k$ pairs that stand where the children's extraction pairs belong. The private entries are also vertices, with the lists in their names. There are three kinds of edge:

- from any vertex to an extraction vertex $\xi'$, if its list holds $(\xi',D(\xi'))$;
- from an extraction vertex to a private entry $\eta$, if its nonce is $\mathrm{dg}(D(\eta))$;
- from a private entry to a private entry $\eta$, if its pointer is the number of $\eta$ and the value $D(\eta)$.

Each edge says that its source quotes the value or digest of its target, and so ought to have come later.

The emulator's own proofs are never decoded, so a lucky challenge in one of them does no harm. The diary lets us say this in terms of the database. An input $\xi$ is *exempt* in $D$ if $`\mathrm{rd}_D(\xi)`$ is a prefix of a proof whose statement $x$ is that of some private entry $\eta$ of $D$, and whose nonce $\nu$ is $\mathrm{dg}(D(\eta))$.

Now fix $vk$, $sk$, $\tau$ and all the $`y_{i,t}`$. The bad property $\mathcal{P}$ is the union of four:

- $\mathrm{Col}$, as above;
- $\mathrm{Hit}$: an entry of some tweak $t$ has digest $`y_{i,t}`$ for some $i$;
- $\mathrm{Luck}$: an entry that is not exempt has $`D(\xi)\in\mathrm{Bad}(\mathrm{rd}_D(\xi))`$, in a proof or in a fold;
- $\mathrm{Cyc}$: the graph has a cycle.

**Lemma 6 (bad databases are rare).** (a) For $\mathcal{P}$, every block $(\xi,D')$ has flip fraction at most $\varepsilon+I$. It has flip fraction at most $I$ if $\xi$ is private, or has no challenge tweak, or is exempt in $D'$, or if $D'\in\mathrm{Col}$.

(b) In the emulator, $`\Pr[\mathcal{P}]\le\delta_{ro}+5Q^{3/2}2^{-n/2}`$.

*Proof.* (a) Adding an entry cannot undo $\mathrm{Col}$ or $\mathrm{Hit}$, so let $D'$ be outside both, and add $(\xi,a)$. We collect in a set $\Xi$ the digests by which the new entry could disturb the old ones. If $\xi$ has tweak $t$, these are the digests of the entries of tweak $t$, the values of the slots wired to $t$, and the $`y_{i,t}`$. An entry of tweak $t$ has no slot wired to $t$, and any other entry has at most one. If $\xi$ is private, they are the values of the nonce slots, at most one per entry. In both cases $|\Xi|\le Q+N$.

Suppose that $\mathrm{dg}(a)\notin\Xi$. Then $\mathrm{Col}$ and $\mathrm{Hit}$ stay false, and every lookup made from an old entry has the same result as before. So the old readings, exemptions and vertices, and the edges among them, are unchanged. Hence $\mathcal{P}$ is not lost, and it can be gained only through $\xi$.

The reading, list and exemption of $\xi$ do not depend on $a$. So $\mathrm{Luck}$ is gained for a fraction at most $\varepsilon$ of the values, and never in the cases named. A new cycle needs an edge into $\xi$. This cannot be a nonce edge, so the whole value $a$ must appear in a list or a pointer. Each vertex offers at most $k$ such values if $\xi$ is an extraction vertex, and one if $\xi$ is private, which makes at most $kQ$ in all.

(b) Mark as heavy the queries of $A$, and the calls of foreign checks on challenge tweaks, at most $`q_{*}`$ in all. Mark all other steps as light, at most $q_C$ in all. The marks are functions of the records.

The emulator makes no folding call. So a light step on a challenge tweak is a call in an attempt $i$, grinding tries included, or in a check with $(x,\nu)=(x_i,\nu_i)$ for an earlier attempt $i$. The entry $\eta_i$ is in $D'$ with digest $\nu_i$, since its cell is never touched again. The earlier chain calls of the same run are classical, have other tweaks, and are answered from their cells. If $D'$ holds them, then either $D'\in\mathrm{Col}$, or the reading of $\xi$ follows them and $\xi$ is exempt. By Lemma 2 it holds them except with probability $\zeta_0=2Q/2^n$. All other light steps are on light blocks.

Apply Lemma 1(b), with $I_1=\varepsilon+I$ and $I_0=I$, for each value of the fixed data. It gives $\Pr[\mathcal{P}]\le(u+v)^2$, where $`u=\sqrt{\delta_{ro}}`$ and $v=q_C\sqrt{2Q/2^n}$. The claim follows from $(u+v)^2\le u^2+3v$ for $u,v\le 1$, and from $`3\sqrt{2}<5`$. ∎

### Extraction

When the adversary has finished, the emulator measures $D$. From then on it is classical, and before relying on a signed pair $(\xi,a,\alpha)$ it *tests* it. If $`\xi\in\mathrm{dom}\,\mathrm{Ov}`$, it stops and fails. Otherwise, if $D(\xi)\ne a$, it stops and returns the signed pair.

It first tests the preamble pairs that it kept from released attempts, and fails if $D\in\mathrm{Col}$. It then runs the procedure $\mathrm{Visit}$ on each covered proof with its trace, and assigns to the proof the node returned. $\mathrm{Visit}(x,o,\mathrm{trace})$ works as follows.

1. Test the pairs of the chain. Let $`\xi^{*}`$ be the extraction call.
2. If $(x,\nu)=(x_i,\nu_i)$ for some attempt $i$, released or not, take the first such attempt, and let the node be $\eta_i$. If the node is new, label it as simulated for a request of type (i), or with the witness supplied for a request of type (ii). Its children are the nodes that $\mathrm{Visit}$ returns on the request's inputs, with their kept traces.
3. Otherwise the node is $`\xi^{*}`$. If it is new, test all the remaining pairs, set $`W=E(\mathrm{rd}_D(\xi^{*}))`$, and fail if $`(x,W)\notin R^{*}`$. If $W$ holds a base witness, label the node with it. If it holds a trapdoor, stop and return the trapdoor. If it holds a step, label the node with $w$, test the pairs of the children's chains and of the fold, and then run $\mathrm{Visit}$ on each child with its trace in $W$.

Extraction fails if it meets a node whose visit is still in progress. Each node is an entry of $D$ and is expanded once, so there are at most $Q$ expansions.

*Proof of Theorem 1.* Lemma 5 gives the view, and Lemma 6(b) bounds the probability of $\mathcal{P}$. Lemma 3 bounds the probability of returning a signed pair, if we take the extraction as $F$ and treat the private entries as registers. The emulator never uses $td$, so it returns a trapdoor with probability at most $`\mathrm{Adv}_{TD}`$. These bounds add up to $`\delta_{ext}`$, so assume that none of the three events occurs.

Call $(x,o,\mathrm{trace})$ *sound* if the trace is an accepting trace of $V'$ and all its claims are true. Covered proofs are sound. We show that $\mathrm{Visit}$ does not fail on a sound proof, and that it recurses only on sound proofs, along edges of the graph. Outside $\mathrm{Cyc}$ it then never meets a visit in progress, and its result is acyclic.

*The chain.* Only the tweaks of sealed leaves occur in $\mathrm{Ov}$, so the pairs of chains, tree nodes, open leaves and folds are in $D$ once they are tested. Outside $\mathrm{Col}$, the readings from the proof's round calls follow its own chain. So they are defined, they extend one another, and they carry its $x$, $\nu$, messages and challenges. Thus $`\xi^{*}`$ is a vertex, and it determines $(x,\nu)$.

*Step 2.* There is an edge from $`\xi^{*}`$ to $\eta_i$. The label is compliant, because attempts are made only for requests that passed the challenger's tests. And $\eta_i$ has edges to the extraction vertices of its inputs, once these are tested.

*Step 3.* The danger is that the proof reuses a programmed leaf, which is in the side table and not in $D$. The tag prevents this. Suppose that the first call of one of its sealed leaves were a point programmed in attempt $i$. Equal tweaks give equal shapes, and equal tag slots give two entries of $D$ with the last preamble tweak and equal digests. Outside $\mathrm{Col}$ the two preamble chains then coincide, so $(x,\nu)=(x_i,\nu_i)$, and we would be in step 2.

So that call is outside $`\mathrm{dom}\,\mathrm{Ov}`$, and in $D$. Outside $\mathrm{Hit}$ its digest is no $`y_{i,t}`$, so the key slot of the next call differs from that of every programmed point of its tweak. By induction the whole trace is in $D$.

Each leaf that is read now has a complete chain and path at the tweaks of its position, ending in a root slot. Outside $\mathrm{Col}$, the symbol read from $D$ is therefore the opened one, and the IOP transcript read from $D$ is accepted. The only private entries with a statement are the $\eta_i$, so this proof's round calls are not exempt, and outside $\mathrm{Luck}$ none of its challenges is bad. By (H1), $W$ is valid.

If $W$ holds a step, the fold chain and the children's chains are in $D$, so the folding transcript read from $D$ is the one in $W$. Its output is true, and since fold calls are never exempt, none of its challenges is bad. By (H3) all the children's claims are true. So each child is sound, and its extraction pair gives an edge.

*The order.* Let a covered proof have extraction call $`\xi^{*}`$, and let $\eta$ be the first private entry made after its check. Then $\eta$ lists the proof's extraction pair. If the proof's node reaches $\eta_i$, the graph has a path from $`\xi^{*}`$ to $\eta_i$. Were $\eta_i$ equal to $\eta$ or later, pointers would lead from $\eta_i$ back to $\eta$, and close a cycle through $`\xi^{*}`$. So attempt $i$ precedes the check. Since messages are served one at a time, with their inputs checked first, its request had ended.

The running times follow because the emulator and the forger of Lemma 3 keep their cells in a sparse memory. ∎

### Consequences

The emulator simulates by programming the oracle. The trapdoor gives a simulator that needs no programming.

**Corollary 1 (zero knowledge without programming).** Take any of the type (ii) requests that are not refused, and answer them with the trapdoor prover, as type (i) requests with the same inputs. This changes the view by at most $`2\delta_{view}`$.

*Proof.* Lemma 5 applies to both games, and the simulated view does not depend on the witness. ∎

If the public $\tau$ is a uniform string, one first moves to $\tau=g(td)$. The bounds, both here and in Theorem 1, then apply to efficiently decidable events, and grow by the advantage $`\mathrm{Adv}_{PRG}`$ of distinguishing $g(td)$ from uniform, at the running times of Theorem 1 plus the time to decide the event. Without requests of type (i), Theorem 1 holds for any distribution of $\tau$, with $`\mathrm{Adv}_{TD}`$ taken for that distribution.

Signatures were needed only for the pairs inside witnesses. Without recursion, the emulator has made every relevant call itself.

**Corollary 2 (one layer, plain quantum oracle).** Let $`R^{*}`$ be any relation that calls no oracle, with an IOP that meets (H1) and (H2). Let $H$ be unsigned, let requests be valid pairs $(x,W)$, and put $k=1$ in $I$. The emulator needs only the $x$ of each request, and takes $`T+\tilde{O}(Q)+n_Ft_{node}`$ steps with a sparse memory. Its view is within $`\delta_{view}`$ of the real view. For each accepted submission it returns a valid witness or an earlier request with the same statement, except with probability

```math
\delta_1=\delta_{ro}+7Q^{3/2}2^{-n/2}.
```

Under (H3), $A$ may also submit a fold chain that absorbs its input claims in data slots, which counts as a foreign check. Outside the same event, such a chain is not accepted with a false input and a true output. If the relation has a trapdoor branch for simulation, add $`\mathrm{Adv}_{TD}`$ to obtain witnesses of the other branches.

*Proof.* Drop the signatures and the recursion, give extraction vertices and attempts the empty list, and read the claims of a fold chain from its data slots. Every tested pair is now a classical call of the emulator, and a call outside the final $`\mathrm{dom}\,\mathrm{Ov}`$ was answered from its cell. So Lemma 2 replaces Lemma 3, at a cost of $2Q/2^n\le 2Q^{3/2}2^{-n/2}$. Step 3 of $\mathrm{Visit}$ runs only on the proofs in foreign checks. The calls that check a fold chain are in $D$, so outside $\mathrm{Col}$ and $\mathrm{Luck}$, (H3) applies. ∎

If queries are classical, as they would be with a real key holder, there is a log again, and neither Lemma 1 nor Lemma 3 is needed.

**Corollary 3 (classical queries).** In Theorem 1, let $A$ be classical or quantum but make only classical queries, and let $`\mathrm{Adv}_{EUF}`$ be the advantage of such an adversary in forging under a chosen-message attack. Then classical memory suffices, and the two bounds improve to

```math
\delta_{view}\le\frac{2NQ}{2^{\sigma}},\qquad\delta_{ext}\le q_{*}\varepsilon+\frac{Q^2/2+NQ}{2^{\sigma}}+\frac{kQ^2}{2^n}+\mathrm{Adv}_{EUF}+\mathrm{Adv}_{TD}.
```

*Proof.* Sample the oracle lazily, and let $D$ be the log of the private entries and of the queries that are answered from $H$. As in the compressed picture, queries answered from $\mathrm{Ov}$ do not enter it. In Lemma 5, Hybrids 0 and 1 agree until a call in a sealed leaf repeats a point, which has probability at most $Q/2^{\sigma}$ per attempt, summed over the tweaks. Hybrids 1 and 2 agree until a query falls in the range of $\Pi_1$, which has probability at most $N/2^{\sigma}$ per query. In Lemma 6 the log holds all earlier calls, so only the $`q_{*}`$ heavy steps pay $\varepsilon$, and a log of size $`j<Q`$ has $|\Xi|\le j+N$. Finally, a returned signed pair is on a message that was never signed. ∎

### What the extractor does not give

The DAG has at most $Q$ nodes, but it may unfold into an exponentially large tree. If $\varphi$ says that $x=x_1+x_2$ modulo $2^b$, then starting from $x=1$ and merging a proof with itself $b$ times gives a compliant DAG for $0$. So a statement that carries a sum should also carry a range-checked count of the nodes in the unfolded tree behind it. Without such a count, the only bound that we prove on $n_D$ is $Q$. Depth and the number of nodes are free in the error, but not in the reductions' running time.

The database is measured once, at the end, so no witness is available while the adversary is still running.

Finally, the theorems need a fold's inputs to be bound as the compiler binds them. They do not cover the fold with padded messages in Appendix D of [unlinkable re-proofs](../zero-knowledge/unlinkable-reproofs.md), whose inputs are bound through an encoding that is not wired, or the simulator in Appendix E there, whose trapdoor is a second preimage.

## E. Typed levels

We now drop the signatures and return to concrete hashes. In the smallest case, wallet proofs are made with a hash $h_0$, and the merge proofs that verify them are made with a second hash $h_1$. An adversary attacks some application, say by trying to make a ledger gain value. We take the proofs out of its game one level at a time.

1. In the real game, all proofs are checked. The merge circuit contains the code of $h_0$, but no circuit contains $h_1$. So we treat $h_1$ as a random oracle, and Corollary 2 extracts wallet proofs from the adversary's merge proofs.
2. The adversary and the extractor together now play a game without merge proofs. Merged statements are taken on trust, and the adversary has to back them with wallet proofs at the end. The merge circuit has left the game, and it was the only circuit that contained $h_0$. So we treat $h_0$ as a random oracle, and extract again.
3. What remains is a game with no proofs, in which the adversary has to show its witnesses in the clear.

The adversary of step 2 still handles the merge circuit, so it depends on the code of $h_0$, and we cannot simply run it with an oracle. We therefore apply the heuristic to the game: we assume that it is no easier to win with the concrete $h_0$ than with a random oracle. Most of the work is in defining these intermediate games.

The same descent appears elsewhere in these notes. Corollary 9 of [aggregation with challenges computed outside the circuit](native-challenge-aggregation.md) is a classical form, and Theorem 4 of [the quantum bounds from proof layer to ledger](../quantum-proofs/quantum-layer-ledger-bounds.md) is a quantum form for one particular ledger. Here we leave the application abstract, and we simulate the proofs of its honest parties. In this section, $t$ denotes time.

### The system

The levels are $0,\ldots,d$, and a statement names its level. There are $d+2$ functions, namely $h_0,\ldots,h_d$ and the application's hash. All are keyed by a public uniform string $K$ that is drawn in the game. Level $\ell$ is compiled as in Section A, with the hash $`h_{\ell}`$ and no signatures.

Claims need levels too, because a circuit's matrices contain the hashes that it computes. Each claim names a level. In our instance a claim of level $j$ is about the matrix $M_j$ that stacks the circuits of levels up to $j$. Lay out $`M_{j+1}`$ so that $M_j$ is the block where its further index bits are zero. A claim of level $j$ is then also a claim about each later matrix, with its vectors extended by zeros, which multiplies their extensions by one factor per further bit. So a fold under $h_j$ is the fold of Proposition 1 for $M_j$, and its output has level $j$. Proposition 1 applies to level $j+1$ with the line step and correctness taken for $M_j$, and the hints for $`M_{j+1}`$. Level 0 omits the line step. We write $`\mathrm{True}_{\ell}`$ for the restriction of $\mathrm{True}$ to claims of level at most $\ell$, and a level-$`\ell`$ verifier outputs only such claims. A *fold chain under* $h_j$ has its own tweaks of $h_j$ and absorbs its input claims in data slots. It is rejected if an input or the output has level above $j$. It is *winning* if it is accepted with a false input and a true output.

A witness for the relation $`R_{\ell}`$ of level $\ell$ holds $w$ and at most $k$ children, which are proofs of levels below $\ell$, such that $\varphi=1$. Each child has to pass its own verifier $V'$, which the circuit computes exactly, from the code of that child's hash. There may be no children, and at level 0 there are none. If there are some, the witness also holds an accepted fold chain under $`h_{\ell-1}`$ that takes their claims to a true claim.

We make two requirements.

- *The levels are separated.* The predicate $\varphi$ calls none of $h_0,\ldots,h_d$. Neither $`R_{\ell}`$ nor $`\mathrm{True}_{\ell}`$ calls any $h_j$ with $j\ge\ell$, or holds one in circuit matrices.
- *Each level meets the hypotheses,* for every $K$. (H1) and (H3) hold at every level, and the honest folder's output respects the chain's bound on levels. (H2) holds at the levels where honest provers run. At a level without (H2), the adversary makes all the proofs itself.

### The games

The application is an efficient *core* challenger $\mathcal{C}$, which may hold secrets and calls none of $h_0,\ldots,h_d$. Think of it as the ledger together with the honest wallets. It deals only in *items* $(j,x)$, each a level and a statement. Its state $st$ logs, in time order, the items that it receives and those that it orders to be proved.

Proofs are handled by a *wrapper* that stands between the adversary $A$ and the core. In the game $`G_{\ell}`$, for $-1\le\ell\le d$, the wrapper makes and checks proofs only up to level $\ell$. It collects the items that it has checked in a set $\mathcal{L}$, and relays all messages other than the following.

- *Submissions.* The adversary may make at most $n_S$ submissions $(j,x,o)$, accepted or not. If $j\le\ell$, the wrapper checks $o$, and on acceptance passes $(j,x)$ to $\mathcal{C}$ and adds it to $\mathcal{L}$. If $j>\ell$, it passes $(j,x)$ to $\mathcal{C}$ unchecked.
- *Orders.* The core may order a proof by naming $j$, $x$, $w$ and items of levels below $j$ that it has received, with $\varphi=1$. The adversary gets $(j,x)$, and if $j\le\ell$ it also gets the honest prover's output. The core gets nothing back.
- *The final output.* The adversary ends with a string $aux$, at most one fold chain under some $h_j$ with $j\le\ell$, and at most $`M_{\ell}`$ further proofs of level at most $\ell$. The items of those proofs that are accepted join $\mathcal{L}$.

The adversary wins if its fold chain is winning, or if $`\mathrm{Win}_{\ell}(st,\mathcal{L},aux)`$ holds. This is an efficient predicate that calls none of $h_0,\ldots,h_d$, and is false when $`|\mathcal{L}|>M_{\ell}`$.

The real game is $G_d$ without the option of a fold chain, so it is no easier than $G_d$. At the other end, $`G_{-1}`$ has no proofs and no chains. Every $`G_{\ell}`$ has an efficient challenger, so its hardness is falsifiable.

### From one game to the next

The winning conditions have to fit together, so that a win in $`G_{\ell}`$ becomes a win in $`G_{\ell-1}`$ once we have extracted. Extraction gives an *explanation* $\Omega$, which assigns one of two things to each level-$`\ell`$ item of $\mathcal{L}$:

- a witness $w$ and at most $k$ child items of levels below $\ell$, with $\varphi=1$; or
- the mark "ordered". The mark must be true: $\mathcal{C}$ ordered the item, and did so before it first received it, if it ever did.

Call $(st,\mathcal{L})$ *consistent* if $\mathcal{L}$ has only levels up to $\ell$, and holds every item of such a level that $\mathcal{C}$ received. This is always so in $`G_{\ell}`$. The *lower part* of $\mathcal{L}$ is the set of its items of level below $\ell$.

The simplest way to define the next game is to hand everything down. Its adversary outputs $aux'=(\mathcal{L},aux,\Omega)$, and we put $`M_{\ell-1}=(k+1)M_{\ell}`$. The predicate $`\mathrm{Win}_{\ell-1}(st,\mathcal{L}',aux')`$ tests that $(st,\mathcal{L})$ is consistent, that $\Omega$ is an explanation, that $\mathcal{L}'$ is the lower part of $\mathcal{L}$ plus all the children, and that $`\mathrm{Win}_{\ell}(st,\mathcal{L},aux)`$ holds. These *canonical* games always exist, and their $`G_{-1}`$ asks for a winning forest of valid steps, in the clear.

In the canonical games, the set can grow by a factor of $k+1$ per level. An application may prefer to keep only the children that it needs, say one per ledger action, and to count any obstacle, such as a collision in its own hash, as a separate event. So we allow an efficient map $\mathrm{Open}(\mathcal{L},aux,\Omega)$, which does not read $st$, to return $aux'$ and a selection of the children. Let $\mathcal{L}'$ be the lower part of $\mathcal{L}$ plus that selection, and let $`\mathrm{Brk}_{\ell}`$ be an efficient predicate. The games have *closure* if, for every $\ell\ge 0$, every consistent $(st,\mathcal{L})$ and every explanation $\Omega$,

```math
\mathrm{Win}_{\ell}(st,\mathcal{L},aux)\quad\text{implies}\quad\mathrm{Win}_{\ell-1}(st,\mathcal{L}',aux')\ \text{ or }\ \mathrm{Brk}_{\ell}(st,\mathcal{L},aux,\Omega).
```

The canonical games have closure, with all children selected and $`\mathrm{Brk}_{\ell}`$ always false.

### The descent

The adversary for each game contains the previous adversary and a compressed oracle. If simulating a query cost even a constant factor, that factor would compound over the levels. So we count time in a model where it costs one step.

Let $\mathcal{A}(t)$ be the class of quantum programs of $t$ steps, with a sparse memory and with at most $t$ words of advice that are independent of $K$. Such a program may also run compressed oracles of its own, with side tables and private entries. A query to one costs one step, and measuring its database is free. A lookup in the measured database, by input or by tweak and digest, costs one step. A member of $\mathcal{A}(t)$ evaluates the hashes at most $t$ times, and an ordinary circuit that scans a list at each step can simulate it in size $\tilde{O}(t^2)$. Our reductions stay within this model, so that squaring is paid once for all the levels.

Let $`e_{\ell}(t)`$ be the best probability of winning $`G_{\ell}`$ over $\mathcal{A}(t)$. Let $`e_{\ell}^O(t)`$ be the same when a quantum random oracle takes the place of $`h_{\ell}`$ for $A$, for the level-$`\ell`$ provers and checks, and for the check of a fold chain under $`h_{\ell}`$. All relations stay as they are. Let $`\mathrm{brk}_{\ell}(t)`$ be the best probability of making $`\mathrm{Brk}_{\ell}`$ hold against the wrapper of $`G_{\ell-1}`$.

Finally, let $`N_{\ell}`$ bound the honest attempts at level $\ell$. We write $`\delta_{1,\ell}(t)`$ and $`\delta_{view,\ell}(t)`$ for the two bounds of Corollary 2 with $q_A=t$, $`N=N_{\ell}`$ and $`n_F=n_S+M_{\ell}+1`$, where $q_V$ counts the calls of that many checks.

**Theorem 2 (typed levels).** Take a system that meets the two requirements above, and games that have closure.

(a) For all functions $h_0,\ldots,h_d$, and for $0\le\ell\le d$,

```math
e_{\ell}^O(t)\le\Delta_{\ell}(t)+e_{\ell-1}(t'),\qquad\Delta_{\ell}(t)=\delta_{1,\ell}(t)+\delta_{view,\ell}(t)+\mathrm{brk}_{\ell}(t'),
```

where $t'-t$ is the time of $`N_{\ell}`$ simulations, $`n_S+(k+1)M_{\ell}+1`$ checks, $`M_{\ell}`$ extractions and one run of $\mathrm{Open}$.

(b) Put $t_d=t$, and let $`t_{\ell-1}`$ be the time $t'$ that part (a) gives for $`t_{\ell}`$. If $`e_{\ell}(t_{\ell})\le e_{\ell}^O(t_{\ell})`$ for $\ell=0,\ldots,d$, then

```math
e_d(t)\le e_{-1}(t_{-1})+\sum_{\ell=0}^{d}\Delta_{\ell}(t_{\ell}).
```

(c) For canonical games in which level-$`\ell`$ items may not be submitted, and appear only in the final output,

```math
e_{\ell-1}(t)\le e_{\ell}(t+t_C+M_{\ell}t_P)+(M_{\ell}+N_{\ell})e_P.
```

Here $t_C$ is the time of $`n_S+M_{\ell-1}`$ checks, and $t_P$ is the time of the level-$`\ell`$ prover. Its failure rate $e_P$ is the mean over $K$ of the largest probability, over valid witnesses, that it returns no accepted proof.

*Proof.* (a) Fix $K$. Then $`R_{\ell}`$ and $`\mathrm{True}_{\ell}`$ are fixed and call no oracle. No prover above level $\ell$ runs in $`G_{\ell}`$. So apart from $A$, the oracle is used only by the level-$`\ell`$ checks and provers, and by the check of a chain under $`h_{\ell}`$. The witnesses of ordered proofs are valid by (H3), since their inputs passed their checks. We can therefore apply Corollary 2, with $A$, $\mathcal{C}$ and the rest of the wrapper as its adversary, and with all the level-$`\ell`$ proofs that $A$ presents as submissions. Winning is an event on the view, so passing to the emulator costs $`\delta_{view,\ell}`$.

We build an adversary $A'$ for $`G_{\ell-1}`$. It runs $A$ and the emulator on a compressed oracle of its own, and skips the test for $\mathrm{Col}$, which would only turn an excluded event into a failure. It simulates each ordered level-$`\ell`$ proof from its statement. It checks level-$`\ell`$ submissions itself and forwards those that pass, relays all other messages, and drops every submission after the first $n_S$. So $\mathcal{C}$ sees the same messages as in the emulated game.

At the end, $A'$ extracts from the first accepted proof of each level-$`\ell`$ item, checks the lower proofs in the final output of $A$, runs $\mathrm{Open}$, and checks the selected children. It outputs $aux'$ and one accepted proof for each item of $\mathcal{L}'$ that its wrapper does not yet hold. It also outputs a winning chain under some $h_j$ with $`j<\ell`$, if $A$ gave one or an extracted witness holds one.

Exclude the event of probability $`\delta_{1,\ell}`$, and suppose that $A$ wins. A chain under the oracle is then not winning, every mark is true, and each unmarked item has a valid witness $W$. If $A'$ has a winning chain, it wins. Otherwise $`\mathrm{Win}_{\ell}`$ holds, and the children in each $W$ pass $V'$ and have true claims, so they pass $\mathrm{Check}$. Closure now gives either $`\mathrm{Brk}_{\ell}`$ or $`\mathrm{Win}_{\ell-1}`$. In the second case $`|\mathcal{L}'|\le M_{\ell-1}`$, so $A'$ has kept to its cap, and it wins. It lies in $\mathcal{A}(t')$, and the adversary for $`\mathrm{Brk}_{\ell}`$ is $A'$ with the output $(\mathcal{L},aux,\Omega)$.

(b) Apply the hypothesis and part (a) in turn, from level $d$ down.

(c) Run the adversary for $`G_{\ell-1}`$, hiding from it the level-$`\ell`$ proofs received, and forward its chain. If it wins with $aux'=(\mathcal{L},aux,\Omega)$, then it has given an accepted proof for every child and every lower item, and we find these by checking. Prove each unmarked level-$`\ell`$ item from $\Omega$ and the children's proofs, and take the received proofs for the marked items. Output these, one proof for each lower item of $\mathcal{L}$ that $\mathcal{C}$ has not received, and $aux$. Unless a prover fails, the wrapper of $`G_{\ell}`$ forms exactly the set $\mathcal{L}$, and $`\mathrm{Win}_{\ell}`$ holds. ∎

No loss is multiplied by the arity or by the number of proofs. These enter through the caps and the running time, and each step of that time counts as a quantum query at every lower level. Section G shows how much this can cost.

Part (c) is a partial converse. To apply at every level, it needs games without submissions ($n_S=0$), so that the core receives no items. In that case, if the provers rarely fail, the hardness of $G_d$ implies that of every lower canonical game. So the hardness of $`G_{-1}`$, which part (b) relies on, is then necessary as well.

### What the descent rests on

*The heuristic.* The hypothesis of part (b) is the random-oracle heuristic. We use it $d+1$ times, folding included, and with distinct hashes each use is in a game whose circuits and predicates do not contain the hash concerned.

Even so, the hypothesis is false for contrived systems. Take a proof system whose second round has no arrays, and let its verifier also accept when $c_2=p(c_1,m_2)$, for a program $p$ that it reads from $m_2$. This adds one bad value per prefix, so (H1) still holds, with $\varepsilon+2^{-n}$. But with any concrete hash whose code fits in $m_2$, the prover can send the program that computes the chain, and be accepted on any statement. [Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118) and [Fenzi](https://eprint.iacr.org/2026/1838) give attacks on natural protocols, through computation that the prover chooses or that the transcript does not commit to. So we intend part (b) for systems in which no verifier, relation or predicate runs a program chosen by the prover. That fixed, fully committed circuits escape such attacks is part of the heuristic.

*The bottom game.* The theorem carries $`e_{-1}`$ as a term, and a bound on it has to come from the application. Section E of [the quantum bounds from proof layer to ledger](../quantum-proofs/quantum-layer-ledger-bounds.md) bounds a game of this kind for the ledger of our registry design, which has stateful wallets and a fixed table of circuits. It models the compression function as a random oracle and has no simulated proofs. Its theorem carries theft as a term, which Proposition (theft) there bounds under conditions on the devices that exclude faults, with the hashes for transaction ids, signature hashes, derived keys and device seeds taken as random oracles too. It rests on some facts about how and when that ledger's sorted trees of nullifiers are published, labeled (T1)–(T4) there. Lemma (listing) there proves them for the design's rule, if validators build all these trees themselves, the ledger's constants and table of eras stay fixed, and the chain has at most 318,864 epochs.

The bottom game can be easy even when the real one is hard, because witnesses arrive only at the end. Suppose that the core reveals a secret as soon as it receives a statement that claims knowledge of it. In $`G_{-1}`$ the adversary submits the statement unchecked, learns the secret, and hands it back as the witness. Likewise, extracted children carry no time, so a child may be explained by an order that was placed after its parent was submitted. If the core reacts to a submission in either way, part (b) can be vacuous.

*The key.* Without $K$, an adversary's advice could hold collisions, and the bound would be vacuous wherever a collision wins a game. For unkeyed hashes one would have to speak of the work needed to find an attack, which Theorem 2 does not formalize. The key must also be long. Advice of $t$ words can hold collisions for about $t$ keys, and so wins such a game with probability about $t/2^{|K|}$. A key of $\log_2(1/\varepsilon)$ bits, 128 at P1 and 256 at P2, keeps this below the $`\delta_{ro}`$ of $t$ queries.

*Distinct hashes.* Separation only says which subroutines a level may call, so part (a) holds formally for any functions, including two hashes used in alternation, or one hash under different tweaks. But then the lower checks and the circuits contain the code of the very hash that we replace by an oracle, and the heuristic becomes self-referential. Can tweaks of one function be counted as distinct functions here? We leave this open. The answer decides whether typed levels need $d+2$ hash designs or one.

## F. The two-inverter barrier

A black-box reduction has to work with every successful forger, however slow. So we look for a forger whose proofs the reduction could have made for itself in two different ways.

Let the statement be "I know a preimage of $y$ under $f$", and let the proof be compiled with a concrete hash $h$. The first way is to invert $f$ and prove honestly. The second is the way of the emulator in Section D: choose the digests of the sealed leaves first, run the IOP's simulator, and then make the simulated symbols hash to those digests. The emulator did this by programming the oracle. A concrete hash cannot be programmed, but if the salts are long and suitably encoded, then some salt almost always does the job, and an inverter for $h$ can find it. This way never uses a preimage of $y$.

Suppose that the reduction cannot tell the two ways apart. If it uses the forger to find a collision in $h$, then by the first way, an inverter for $f$ is enough to find collisions in $h$. If it uses the forger to invert $f$, then by the second way, an inverter for $h$ is enough to invert $f$. For unrelated functions we expect neither to be possible.

The reduction chooses the key and the statement that it gives to the forger, so the two ways have to agree on all of them. This is why we need hiding under every key. It is also why we need $f$ to be onto: on a $y$ with no preimage the first way fails, while the second may still succeed.

### The setting

A key is any string $K$ of a fixed length, and honest keys come from some given distribution. Each key defines concrete efficient functions $h_K:X\to Y$ and $f_K$. We assume that $f_K$ is onto $`\{0,1\}^{l_f}`$ for every string $K$; for a concrete compressing hash, this is itself unproved. The relation consists of the pairs $(y,s')$ with $f_K(s')=y$. The *child* system is an IOP for this relation that meets (H2), compiled as in Section A with $h_K$ and no signatures. We write $\mathrm{Prove}(K,y,s')$ for its prover, which makes at most $n_a$ attempts.

One might hope to help the reduction by wrapping the child in an outer proof that has a true random oracle, so we allow for that. The *parent* is any pair of efficient classical algorithms $\mathrm{Wrap}^{\mathcal{O}}(K,y,o)$ and $\mathrm{Acc}^{\mathcal{O}}(K,y,o')$, with an oracle $\mathcal{O}$ that the child never calls. The first makes an outer proof $o'$ from $o$, and the second verifies it. To have no outer proof, let $\mathrm{Wrap}$ be the identity.

In the *theft game*, $K$ is honest, $\mathcal{O}$ is drawn from its distribution, and $y=f_K(s')$ for a uniform $s'$. The forger gets $K$ and $y$, and wins with any $o'$ that $\mathrm{Acc}^{\mathcal{O}}$ accepts. The completeness error $e_c$ is the mean over honest $K$ of the largest probability, over pairs in the relation, that $\mathrm{Prove}$ followed by $\mathrm{Wrap}$ is not accepted.

### The inverters and the ideal prover

The first inverter, $`\mathrm{Inv}_f(K,y)`$, returns the least preimage of $y$. For the second, fix a tag and the position $j$ of a sealed leaf, and let $\lambda_j$ map a leaf string to the digest of its chain under $h_K$. Given a symbol $u$ and a digest $\zeta$, the inverter $`\mathrm{Inv}_h(K,\text{tag},j,\kappa,u,\zeta)`$ returns a fresh uniform salt $s$ with $\lambda_j(\mathrm{enc}(\kappa,u,s))=\zeta$, or a fixed salt if there is none.

The second way of making a proof is the *ideal prover* $\mathrm{Ideal}(K,y)$. In each of at most $n_a$ attempts, it draws $\nu$ and $\kappa$, and sets the digest $\zeta_j$ of each sealed leaf to $\lambda_j$ of a fresh uniform leaf string. It runs $\mathrm{Sim}(y)$, with all other calls answered by $h_K$. If the IOP view is good, it asks $`\mathrm{Inv}_h`$ for the salts of the leaves that are read, and releases $o$. This prover uses no witness, and it is efficient given $`\mathrm{Inv}_h`$.

We say that the child is $\gamma$-*hiding under every key* if $\mathrm{Prove}(K,y,s')$ and $\mathrm{Ideal}(K,y)$ are within statistical distance $\gamma$, for all $K$ and all pairs in the relation.

That may sound like a strong demand on the hash, but if the sealed symbols are uniform, the right encoding of leaves meets it with any hash at all. A *coset leaf* has a salt much longer than a digest, and adds a random linear function of it to the symbol. A typical digest then has a huge set of preimages, and decoding acts on this set as a universal hash. As in the leftover hash lemma, the preimages decode to each symbol about equally often, so the digest says almost nothing about a uniform symbol. The following adapts Lemma 9 and Theorem 4 of [the hiding binary-field IOP](../zero-knowledge/hiding-binary-iop.md).

**Lemma 7 (coset leaves hide under every key).** Suppose that the child has one sealed array, sent in round 1. Let it have $n_0$ symbols in a finite abelian group $\mathcal{U}$, each of which is uniform over the prover's randomness, for every valid witness. Let salts range over a finite abelian group $\mathcal{S}$, let leaf strings be the pairs in $\mathcal{S}\times\mathcal{U}$, and let

```math
\mathrm{enc}(\kappa,u,s)=(s,\ u+T_{\kappa}s),
```

where each $`T_{\kappa}`$ is additive, and $`T_{\kappa}s`$ is uniform over $\kappa$ for every $s\ne 0$. Then, for every function $h_K$, the relative entropy (in nats) of $\mathrm{Prove}$ to $\mathrm{Ideal}$ is at most $2\gamma^2$, and their distance is at most $\gamma$, where

```math
\gamma=\sqrt{\frac{n_an_02^{\sigma}}{2|\mathcal{S}|}}.
```

*Proof.* Fix $\nu$, and with it the tag and all the $\lambda_j$, none of which depends on $\kappa$. We first compare the two distributions of the digest at one position. Let $`n_{\zeta}=|\lambda_j^{-1}(\zeta)|`$. The ideal prover draws $\zeta$ with probability $`p_{\zeta}=n_{\zeta}/(|\mathcal{S}||\mathcal{U}|)`$, and the real one with probability $`p(\zeta\mid u,\kappa)=\Pr_s[\lambda_j(s,u+T_{\kappa}s)=\zeta]`$.

For fixed $\kappa$, the map $`(u,s)\mapsto(s,u+T_{\kappa}s)`$ is a bijection, so the mean of $p(\zeta\mid u,\kappa)$ over $u$ is $`p_{\zeta}`$. The mean of its square over $u$ is the number of ordered pairs in $\lambda_j^{-1}(\zeta)$ that decode to the same symbol, divided by $|\mathcal{U}||\mathcal{S}|^2$. Two distinct strings with equal salts never decode alike, and two with distinct salts do so with probability $1/|\mathcal{U}|$ over $\kappa$. Hence

```math
\mathbb{E}_{u,\kappa}\left[p(\zeta\mid u,\kappa)^2\right]\le\frac{n_{\zeta}+n_{\zeta}^2/|\mathcal{U}|}{|\mathcal{U}||\mathcal{S}|^2}=\frac{p_{\zeta}}{|\mathcal{S}|}+p_{\zeta}^2.
```

So the variance is at most $`p_{\zeta}/|\mathcal{S}|`$. Divide it by $`p_{\zeta}`$, and sum over the at most $2^{\sigma}$ digests with $`p_{\zeta}>0`$. This shows that the mean $\chi^2$ divergence is at most $2^{\sigma}/|\mathcal{S}|$, and that divergence bounds the mean relative entropy.

A real attempt can be described as follows. It draws $\kappa$ and the IOP's randomness, which fixes the symbols $u_j$ independently of $\kappa$. Then, independently for each $j$, it draws $\zeta_j\sim p(\cdot\mid u_j,\kappa)$ and takes the salt from $`\mathrm{Inv}_h`$. Let an *intermediate* attempt draw $\zeta_j\sim p$ instead. By the chain rule, the relative entropy between the two is at most $n_02^{\sigma}/|\mathcal{S}|$, and the output is the same function of these variables in both.

In the intermediate attempt, $\nu$, $\kappa$ and the digests are independent of the IOP's randomness, so we may fix them. Each challenge is then a function of the messages and open arrays so far, and the output is a randomized function of the IOP view. So Lemma 4 replaces $P$ by $\mathrm{Sim}$ exactly, which gives an ideal attempt.

Relative entropy adds over $n_a$ independent attempts, and does not grow when we keep only the first released proof. Pinsker's inequality gives the distance. ∎

When $\mathcal{U}$ and $\mathcal{S}$ are vector spaces over a finite field, the Hankel map $`(T_{\kappa}s)_i=\sum_l\kappa_{i+l}s_l`$ qualifies, for $\kappa$ uniform with $\dim\mathcal{U}+\dim\mathcal{S}-1$ entries. For if $l_0$ is the highest index at which $s$ is nonzero, then coordinate $i$ is $`\kappa_{i+l_0}s_{l_0}`$ plus terms in lower entries of $\kappa$.

Our hiding IOP does have one sealed array, sent first, with uniform symbols (Section 4.4 there). With $n_0=48\cdot 2^{12}$ leaves, 256-bit digests and 512-bit salts, [we compute](../../code/recursion/soundness-through-recursion/sealed_leaves.py) $\gamma=2^{-119.7}$ for one attempt and $2^{-118.7}$ for four. These figures are for true randomness, which is what our forger uses, so no pseudorandom generator enters.

### Black-box reductions

A *forger* is a deterministic function of $(K,y,lb,a_1,\ldots,a_l)$, which returns either its next query to $\mathcal{O}$ or its output. The $a_i$ are the answers to its earlier queries. The *label* $lb$ is a string of fixed length, by which a reduction can ask for another run on the same $K$ and $y$. The theft game uses the zero label.

A *reduction* $\mathcal{R}$ is a classical or quantum algorithm that plays some game $\Gamma$, with no advice that depends on the forger. It may evaluate the forger classically at up to $q$ points of its choice. So it can choose keys and statements, rewind the forger, and observe or program $\mathcal{O}$. We write $`\mathrm{win}_{\Gamma}`$ for the probability that the challenger of $\Gamma$ outputs 1.

Our forgers $A_f^{\Phi}$ are indexed by a uniformly random function $\Phi$, which maps each triple $(K,y,lb)$ to a string. The forger computes $`o=\mathrm{Prove}(K,y,\mathrm{Inv}_f(K,y))`$, and then runs $\mathrm{Wrap}(K,y,o)$ on the answers that it is given. The two algorithms take separate parts of $\Phi(K,y,lb)$ as their randomness.

**Theorem 3 (barrier).** In this setting, with $f_K$ onto for every $K$, let the child be $\gamma$-hiding under every key.

(a) For all but a fraction $2e_c$ of the functions $\Phi$, the forger $A_f^{\Phi}$ wins the theft game with probability at least $1/2$.

(b) For every game $\Gamma$ and reduction $\mathcal{R}$, there are an algorithm $`\mathcal{R}_f`$ with oracle $`\mathrm{Inv}_f`$ and an algorithm $`\mathcal{R}_h`$ with oracle $`\mathrm{Inv}_h`$ such that

```math
\mathbb{E}_{\Phi}\,\mathrm{win}_{\Gamma}(\mathcal{R}^{A_f^{\Phi}})=\mathrm{win}_{\Gamma}(\mathcal{R}_f)\le\mathrm{win}_{\Gamma}(\mathcal{R}_h)+q\gamma.
```

Each takes the time of $\mathcal{R}$, plus $q$ runs of $\mathrm{Wrap}$ and $q$ runs of $\mathrm{Prove}$ or of $\mathrm{Ideal}$. With the hypotheses and the $\gamma$ of Lemma 7, the term $q\gamma$ improves to $`\sqrt{q}\,\gamma`$.

(c) Let $\Gamma_1$ and $\Gamma_2$ be games with thresholds $`\mathrm{thr}_1,\mathrm{thr}_2\in[0,1]`$, and put $`\mathrm{adv}_i=\mathrm{win}_{\Gamma_i}-\mathrm{thr}_i`$. At the running times of part (b), let $b_1$ bound $`\mathrm{adv}_1`$ for algorithms with oracle $`\mathrm{Inv}_f`$, and let $b_2$ bound $`\mathrm{adv}_2`$ for algorithms with oracle $`\mathrm{Inv}_h`$. Suppose that $a_0\le 1$, and that two reductions have $`\mathrm{adv}_1(\mathcal{R}_1^A)+\mathrm{adv}_2(\mathcal{R}_2^A)\ge a_0`$ for every forger $A$ that wins the theft game with probability at least $1/2$. Then

```math
a_0\le b_1+b_2+q\gamma+6e_c.
```

*Proof.* (a) Over the choice of $\Phi$ the forger's randomness is uniform, and the least preimage is a valid witness. So its mean probability of failure is at most $e_c$. Apply Markov's inequality.

(b) The algorithm $`\mathcal{R}_f`$ runs $\mathcal{R}$ and samples $\Phi$ lazily, which is exact because the access is classical. For each triple it stores one output of the child and one random string for $\mathrm{Wrap}$, and every answer is a function of these and the query. Since $f_K$ is onto, $`\mathrm{Inv}_f`$ is defined on every input.

The algorithm $`\mathcal{R}_h`$ does the same, but draws each output of the child from $\mathrm{Ideal}(K,y)$. At most $q$ triples occur, and at each new triple the two distributions are within $\gamma$, whatever the history. A hybrid argument over the triples gives $q\gamma$.

Under Lemma 7, consider the classical record of the queries, the random strings of $\mathrm{Wrap}$, the child's outputs and the verdict. Only the child's outputs have different conditional distributions in the two runs, so the chain rule bounds the relative entropy of the record by $2q\gamma^2$. Apply Pinsker's inequality.

(c) The sum of the advantages is at least $a_0$ on the successful $\Phi$ of part (a), and at least $-2$ on the others. So its mean is at least $a_0-2e_c(a_0+2)\ge a_0-6e_c$. By part (b), the mean of the first advantage is at most $b_1$, and that of the second is at most $b_2+q\gamma$. ∎

### What the barrier covers

We have in mind a game such as finding collisions in $h$ for $\Gamma_1$, and the one-wayness of $f$ for $\Gamma_2$. An unrelated lattice problem could stand in either place. The theorem is a barrier when $b_1$ and $b_2$ are small, and that they are is a heuristic. The inverters are inefficient, so the hypothesis is not falsifiable. Nor can we justify it by modeling the functions as random oracles, since $f$ sits in a circuit. On the other hand, the argument needs no succinctness, no recursion, no efficient simulator for the compiled proof, and no forger that chooses its own statement.

Reductions are often stated in other forms, which come down to part (c).

- Suppose only that each successful forger gives advantage $a_0$ in one of the two games. For search games, whose thresholds are 0, this already gives the hypothesis of (c).
- Suppose that one reduction plays two search games at once, and wins if it wins either. Let the challengers be independent and efficiently samplable given a public-coin first message, such as $K$. Then the reduction splits into two, each of which receives that message and simulates the other challenger. Their advantages sum to at least the joint one.
- In a game of guessing a bit, the reduction wins with probability $\frac{1}{2}+\alpha'$, and $|\alpha'|\ge a_0$ counts as success, so $\alpha'$ may be negative. If the challenger is efficient, the reduction can first play a private copy of the game with the same forger, and flip its real guess if it lost. It then wins with probability $(\frac{1}{2}+\alpha')^2+(\frac{1}{2}-\alpha')^2=\frac{1}{2}+2\alpha^{\prime 2}$, so its advantage is never negative. Part (c) holds with $\min(a_0,2a_0^2)$ for $a_0$, with $2q$ for $q$, and with the added time.

### What escapes it

- *Keys with a binding mode.* If hiding fails under some keys, a reduction can use those. The dual-mode proof of [Peikert and Shiehian](https://eprint.iacr.org/2019/158) lets it switch the reference string and decrypt the preimage.
- *Games that are easy given either inverter.* The theft game itself is one, and so are the games $`G_{\ell}`$ with $\ell\ge 0$ by which Theorem 2 would analyze it. Related functions have a similar effect. If $h_K$ embeds $f$, then $b_2$ can be large, and if $f$ embeds or equals $h$, then $b_1$ can be.
- *Functions that are not onto.* We can let $A_f^{\Phi}$ refuse values outside the image of $f$. The proof then goes through if $`\mathcal{R}_h`$ also gets an oracle that tests membership in the image. But that test tells a sparse image from uniform, so reductions to the pseudorandomness of such an image are not excluded.

The theorem also says nothing about children that are not hiding, children whose challenges come from $\mathcal{O}$, reductions that use the forger's code, or reductions that query it in superposition.

Two of these exceptions touch [the prototype](../../code/shared/blake3-proof) of our hiding IOP. There $f$ is the proof's own hash on another tweak, with a 768-bit input at P1. So the barrier applies only if collisions on the proof's tweaks stay hard given $`\mathrm{Inv}_f`$, and games on the tweak of $f$ stay hard given $`\mathrm{Inv}_h`$. This is the open question of Section E again. And if the circuit restricts $f$ to 256-bit secrets, then a random-looking $f$ misses about $1/e$ of the values at P1, so only the form with an image test applies. At P2 its image is sparse, which leaves room for reductions to pseudorandomness.

## G. Parameters

We [compute](../../code/recursion/soundness-through-recursion/bounds.py) the bounds with $(\varepsilon,\sigma)=(2^{-128},256)$ at P1 and $(2^{-256},384)$ at P2, for the wallet proofs of Section A. We take $w_0=3$ slots and a 256-bit tweak, so $m=3\sigma+256$. Answers have $n=2048$ bits, which holds a wallet proof's longest challenge, of 1,664 bits at P2. Merge proofs may need longer answers, which only lowers the errors. There are $k\le 16$ children, and for a wallet proof we allow $c=8$ calls per sealed leaf, and $\mu=64$ rounds at P1 or 68 at P2.

Honest calls count too. Capping the grinding for $g$ zero bits at $2^{g+8}$ tries gives [at most $q_P=2^{27.6}$ calls](../../code/recursion/soundness-through-recursion/shapes.out) per attempt at P1, and $2^{26.7}$ at P2. We allow one attempt per transaction for a year, at a *low load* of 100 transactions per second or a *high load* of 50,000. That is $N=2^{31.6}$ or $2^{40.5}$ attempts, and at most about $2^{59}$ or $2^{68}$ calls. The tables round bits down and errors up.

### One layer

The first table gives $`\log_2q_{*}`$ at the point where the main term of Corollary 2 reaches $1/2$, with an ideal oracle.

| Term | P1 | P2 |
|-|-|-|
| $`\delta_{ro}`$, at either load | 62.0 | 125.8 |
| Its part for lucky challenges, $`8q_{*}^2\varepsilon`$ | 62.0 | 126.0 |
| Its part for collisions, $`8q_{*}^3/2^{\sigma}`$ | 84.0 | 126.6 |
| With classical queries, counted as in Corollary 3 | 126.7 | 192.0 |

Lucky challenges set the limit at P1, while at P2 the two parts are nearly balanced. Both profiles fall about two bits short of their nominal 64 and 128. Reaching 64 bits takes $\varepsilon$ just below $2^{-132}$. Reaching 128 by this bound takes longer digests as well, for instance $\varepsilon=2^{-261}$ and $\sigma=389$.

The second table gives $\log_2$ of the errors after a year of traffic.

| Error | P1, low | P1, high | P2, low | P2, high |
|-|-|-|-|-|
| $`\delta_{ro}`$ from honest proving alone | −75 | −48 | −206 | −179 |
| $`\delta_{ro}`$ with $N$ foreign checks added | −49 | −31 | −177 | −159 |
| $`\delta_{view}`$, with the $`q_{*}`$ at which $`\delta_{ro}=1/2`$ | −49 | −38 | −49 | −44 |

At these counts, both $`\delta_{*}`$ and the remainder $7Q^{3/2}2^{-n/2}$ of Corollary 2 are below $2^{-720}$.

The view distances are for uniform randomness. Seeds of $\sigma$ bits expanded with $H$, as in Section B, make $c=9$ and leave the last row as it is. With the $10^4$ calls of [the prototype's chain](../short-proofs/blake3-leaf-proof.md#seeded-randomness) before the expansion, the two entries at P1 become −48 and −37. Seeds have to grow with the digests: for 256-bit seeds at P2, the term $`2Q\sqrt{N/2^{\sigma'}}`$ exceeds 1 at $2^{125.8}$ queries.

### The reductions' running time

To conclude that no value is created or stolen, we pass the extracted witnesses to a reduction that attacks the application's hash. That reduction runs the emulator, as do the adversaries behind $`\mathrm{Adv}_{BU}`$, $`\mathrm{Adv}_{TD}`$, $`\mathrm{brk}_{\ell}`$ and $`e_{-1}`$. Once it takes as long as a generic attack, it proves nothing.

We count one step per hash call and drop logarithmic factors. Grover's search finds a $b$-bit secret in $2^{b/2}$ steps. A collision takes $2^{\sigma/3}$ steps with quantum-addressable memory, by the algorithm of [Brassard, Høyer and Tapp](https://arxiv.org/abs/quant-ph/9705002), or $2^{2\sigma/5}$ with few qubits, by that of [Chailloux, Naya-Plasencia and Schrottenloher](https://eprint.iacr.org/2017/847). The table estimates $\log_2$ of the largest $Q$ for which the reduction says anything. Its middle row takes $`t_{node}=2^{25}`$, a little more than the $2^{23.7}$ steps, or 0.18 s, that it takes to make a wallet proof at P1.

| The reduction's cost | Collisions, P1 | Collisions, P2 | 256-bit secrets |
|-|-|-|-|
| Sparse memory and few nodes, $`n_Dt_{node}\le Q`$ | 85 | 128 | 128 |
| Sparse memory and $n_D=Q$ nodes | 60 | 103 | 103 |
| A circuit of size $Q^2$ | 51 | 76 | 64 |

So 62.0 and 125.8 bits carry through to the application only if few nodes are expanded and the assumptions hold against quantum memory at unit cost. Even then, the margin at P2 is within the factors that we dropped. In the last row, a year's honest calls already pass the limit at P1 at either load, and pass the limit for 256-bit secrets at P2 at the high load.

The last column is for one secret. Suppose instead that any of $N$ secrets will do, and that their images under one tweak are known. The search then takes $2^{128}/\sqrt{N}$ steps with quantum-addressable memory, or $2^{128}/N^{1/6}$ with few qubits, by the multi-target algorithm in the same paper of Chailloux et al. With one secret per attempt, the column reads 112, 87 and 61 at the low load, and 107, 82 and 60 at the high one. The limits at P1 stay as they are, but 125.8 bits carry through at P2 only with longer secrets or a tweak for each.

The running times also size the trapdoor's image $\tau$, which is a single target. Against circuits it needs more than $4\log_2Q$ bits. If $Q$ is the first table's $2^{62.0}$ or $2^{125.8}$ queries plus a year's honest calls, that is 249 to 273 bits at P1, depending on the load, and about 500 at P2. With a sparse memory it needs half as many if few nodes are expanded, and 50 bits more than that if $n_D=Q$. A uniform $td$ must meet the same bounds, since one can also search for $td$ itself.

### Typed levels

For Theorem 2 we use one bound on all the counts of queries, and solve $`(d+1)\delta_{ro}=1/2`$. The figures assume A1 and the heuristic of part (b) at every level, and leave out the view distances and the application's terms $`\mathrm{brk}_{\ell}`$ and $`e_{-1}`$. Folding adds nothing to $\varepsilon$: with at most 64 claims over fields of 192 and 320 bits, $\varepsilon_F$ is at most $2^{-186}$ at P1 and $2^{-314}$ at P2.

| Levels | 1 | 2 | 4 | 6 | 8 | 11 |
|-|-|-|-|-|-|-|
| Bits at P1 | 62.0 | 61.5 | 61.0 | 60.7 | 60.5 | 60.2 |
| Bits at P2 | 125.8 | 125.3 | 124.9 | 124.6 | 124.4 | 124.2 |

A full block of 910 payments takes 11 levels if each merge has two children, and 8 if it has three. [The prototype](../../code/short-proofs/blake3-leaf-proof/counts.out) takes six levels for 1,024 transactions: the wallet proofs, merges of 16, 8 and 8, and two steps that shrink the result to a final proof. Recursion in wallets, or in the sync services that keep their proofs up to date, would add levels.

The prototype's merge proofs are not hiding, so in our games the adversary makes them, and extraction repeats about the same work. With one hash throughout, merging takes about 73 ms per transaction, and a hash call about 13 ns (Section 6.1 of [the hiding IOP](../zero-knowledge/hiding-binary-iop.md)). From these we estimate that a year adds $2^{55.0}$ steps to the adversary's time at the low load, and $2^{63.9}$ at the high one. Before the adversary does anything of its own, the six-level bound's main term $`6\delta_{ro}`$ at P1 is then about $2^{-12}$ at the low load, and vacuous at the high one. At P2, where merging [takes](../../code/zero-knowledge/hiding-binary-iop/hashes.out) about 9.9 times the work, that term is below $2^{-115}$ at both loads. The view distances come on top of it, and at P2 they are the larger part.

Theorem 2(a) charges $`M_{\ell}`$ extractions, and these estimates take each cap $`M_{\ell}`$ to be about the year's number of level-$`\ell`$ proofs. Games can have such caps when only final proofs are submitted, and $\varphi$ gives each level its own number of children, all from the level just below. The canonical caps with $k=16$, from one final proof per 1,024 transactions, are about 1,300 times that number at level 1. At P1 a year then adds about $2^{64}$ steps at the low load, so the bound is vacuous at both loads. At P2 its main term is below $2^{-97}$.

### What it would take to build

The [prototype](../../code/shared/blake3-proof) of our hiding IOP uses one hash throughout: its circuits have one kind of block, which computes the same hash as the proof. So Corollary 2 covers none of its merge proofs, and it can cover its wallet proofs only if tweaks count as distinct functions. It also needs the tag of Section A, which is cheap: a $\sigma$-bit nonce and, at P1, one more call for each of the 48 opened leaves, on top of the verifier's 1,466.

Typed levels need blocks for both the children's hashes and the application's, and room for the key $K$. The prototype passes data through BLAKE3's key input. Binary trees free it in the nodes, though not in the chains, and [raise](../../code/short-proofs/blake3-leaf-proof/counts.out) the verifier's calls to 1,818.

Finding seven distinct functions takes some care, too. The permutation of TurboSHAKE ([Bertoni et al.](https://eprint.iacr.org/2023/342)) is the last twelve of SHAKE256's 24 rounds. A circuit for SHAKE256 therefore contains it, and TurboSHAKE cannot serve at a level above SHAKE256.

A signed circuit checks one signature for each call that it would otherwise have hashed, which is about 1,500 for one child of the main shape and more for a larger one. The signature's verifier may call no oracle. [Chatterjee, Chung, Liang and Malavolta](https://eprint.iacr.org/2021/1616) give a blind-unforgeable lattice scheme in the plain model (their Construction 2), whose verifier evaluates a pseudorandom function homomorphically on matrices. That is far more work than a hash call. Their Construction 1 is much smaller, but it is stated with a random oracle of its own, which would add a heuristic step.

## H. Related work, Lean and tests

The signed oracle, and proof-carrying data built from it, are Chiesa and Tromer's. Theorem 5.2 of [Chiesa, Guan, Samocha and Yogev](https://eprint.iacr.org/2023/1646) gives the security of recursion from straight-line extraction in general. Both works treat classical adversaries, and Corollary 3 is the corresponding case for our compiler. In a similar spirit, [Ghosal et al.](https://eprint.iacr.org/2026/2114) take Fiat–Shamir challenges from an external service that evaluates a verifiable random function, so that a circuit can check them. Their analysis is also classical.

Other oracle models support recursion too: the low-degree random oracle of [Chen, Chiesa and Spooner](https://eprint.iacr.org/2022/383), and the arithmetized one that [Chen et al.](https://eprint.iacr.org/2023/587) introduce. [Campanelli, Fiore and Pancholi](https://eprint.iacr.org/2025/1413) study how security degrades with the depth of recursion, and [reach unbounded depth](https://eprint.iacr.org/2025/2086) for proofs analyzed in the algebraic group model. [Fiore and Nitulescu](https://eprint.iacr.org/2016/112) study extraction from provers who have access to oracles, such as signers.

In the quantum random-oracle model, [Chiesa, Di, Hu and Zheng](https://eprint.iacr.org/2025/2166) prove straight-line extraction for the succinct hash-based reductions that are used in recursion. Lemma 1(b) is akin to the separate counting of classical and quantum queries by [Hamoudi, Liu and Sinha](https://eprint.iacr.org/2024/360), which [Hülsing, Kudinov and Majenz](https://eprint.iacr.org/2025/633) extend. [Unruh](https://eprint.iacr.org/2014/587) and [Katsumata](https://eprint.iacr.org/2021/927) give quantum straight-line extraction for proofs that are not succinct. Classically, [Chiesa and Fenzi](https://eprint.iacr.org/2024/724) prove a strong form of simulation-extractability for compiled IOPs, and [Abdolmaleki, Campanelli, Dao and Khoshakhlagh](https://eprint.iacr.org/2025/2037) develop the notion for proof-carrying data. Controlled malleability is due to [Chase, Kohlweiss, Lysyanskaya and Meiklejohn](https://eprint.iacr.org/2012/012), and [Chakraborty et al.](https://eprint.iacr.org/2025/311) extend it to steps with several inputs (their Definition 10). [Bounded-depth merging](bounded-depth-merging.md) surveys the earlier constructions with levels.

Theorem 3 belongs to a line of black-box barriers. [Gentry and Wichs](https://eprint.iacr.org/2010/610) separate adaptively sound succinct non-interactive arguments from falsifiable assumptions, and [Campanelli, Ganesh, Khoshakhlagh and Siim](https://eprint.iacr.org/2022/638) and [Chen and Jin](https://eprint.iacr.org/2026/1144) give further barriers for succinct arguments. [Bitansky, Garg and Wichs](https://eprint.iacr.org/2012/705) give one for Fiat–Shamir. The barrier of [Pass](https://doi.org/10.1007/978-3-642-36594-2_19) (TCC 2013) rests on statistical hiding, as ours does, and concerns adaptive soundness; [Lu and Pappu](https://eprint.iacr.org/2024/1847) extend it to quantum reductions that query the adversary classically.

### Lean

Three of the lemmas are proved in Lean, in whole or in part; the other lemmas and the theorems are proved only on this page. In [our development of compressed oracles](../../lean/recursion/ledger-registered-claims), `CompressedOracleModel.instability_bound` is Lemma 1(a), private entries included, and `CompressedOracleModel.view_eq` shows that a compressed run without private entries gives the same view as a uniform oracle. In [the development for coset leaves](../../lean/zero-knowledge/statistical-unlinkability), `AdaptiveIndist.adaptive_wi_abort` is Lemma 4. There, `CompileCore.compilation_theorem` derives the distance bound of Lemma 7 from the bound on $\chi^2$, for an ideal prover built on any oracle prover with uniform symbols and the same good views in place of $\mathrm{Sim}$, and `CompileCore.compilation_toeplitz` proves the distance bound outright for the Hankel map with its columns reversed. These do not give the bound on relative entropy that we use for $`\sqrt{q}\,\gamma`$.

### Tests

[The scripts](../../code/recursion/soundness-through-recursion) check two steps in the proof of Lemma 3 on small cases, with sets conditioned on their size: the overlap of the two measurements in World 2, and the Grover iteration. They also test the count in Lemma 7, the line step of Proposition 1 over a field of eight elements, and a toy case of Lemma 1(b) in which light blocks have flip fraction zero.
