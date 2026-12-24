# Barriers to rerandomizing proofs in the random-oracle model

In [Tachyon](../../01-tachyon.md), Zcash's proposed next protocol, a proof passes from hand to hand. Someone who does not know its witness can merge it with other proofs and then *rerandomize* the result, so that [the output cannot be linked to its inputs](../../goals.md#r18), even by their makers. With curves this is natural, because random masks fold into a proof linearly. Can hash-based proofs do the same if the hash is only an oracle, which algorithms query and no circuit computes?

Not with the simulators and extractors that such proofs normally use, if the inputs hide their witness and even a malicious maker must be unable to link them. We show this by turning the rerandomizer into a cheating prover. If the inputs are zero knowledge through a simulator that programs the oracle, which is the standard kind for hash-based proofs, the cheater is accepted without knowing a witness. If they only hide which witness was used, it still defeats the usual extractor, which recovers a witness from the prover's queries.

## The idea

Take a small case. The input proof contains a random salt $s$ and its digest $H(s)$, which the input's verifier recomputes. Could the output's verifier also query $s$? If it did, the maker could hand over two proofs with different salts, verify the one that comes back, and watch which salt gets hashed. So unlinkability keeps that verifier away from $s$.

But then the true value of $H(s)$ no longer matters. A cheater invents a value for it, and builds an input around that value. It runs the rerandomizer itself, answering with the invented value at $s$ and with the real oracle everywhere else. The rerandomizer sees a consistent world, and outputs a proof that is valid there. That world differs from the real one only at $s$, where the verifier does not look, so the output is valid in the real world too.

In general, the cheater makes its whole input under a private oracle of its own invention, and rerandomizes under the real one, patched with those invented values that the rerandomizer needs in order to believe the input. The difficulty is that some oracle inputs, or *points*, are common to many proofs. If every prover hashes the same fixed label, the verifier can hash it too without linking anything, and there the cheater needs the real value. It finds such points by rehearsing. It makes proofs in private, checks and rerandomizes them as anyone could, and looks up in the real oracle every point that those public steps touch.

Inventing oracle values is just the power that a zero-knowledge simulator needs. So if inputs can be simulated that way, the cheater can do without a witness. And a cheater that does use a witness gives nothing away about it beyond what its inputs would, since the proving itself never touches the real oracle. An extractor that reads its queries is no better placed than someone who is shown those inputs.

## Results

Each result points this cheater at one kind of scheme. In all four, the scheme is complete, and its output does not reveal which of two valid inputs for a statement it came from, even if those inputs were made maliciously. The first holds for any relation that does not itself query the oracle. The others use a statement with two witnesses, "I know a preimage of $y_0$ or of $y_1$" under a one-way function, which every proof system for NP supports. They extend to any relation whose statements can be sampled efficiently together with two witnesses, if an efficient test sorts all witnesses into two kinds, one for each, and whoever holds either cannot find any witness of the other kind (Proposition 6). Inputs are *witness indistinguishable* if they hide which of the two was used.

1. **Zero-knowledge inputs let anyone forge outputs** (Theorem 1). If inputs can be simulated by programming the oracle, adaptively and without a trapdoor, then a prover with no witness is accepted. So where witnesses are hard to find, no efficient extractor exists.
2. **Observing the prover's queries is not enough** (Theorem 2). If inputs are witness indistinguishable, an efficient extractor that only observes queries fails. One rerandomization, or *hop*, already makes a proof witness indistinguishable, so such an extractor cannot survive a second hop (Corollary 2). A single hop is possible if the input is the witness itself (Proposition 1).
3. **Rewinding and programming do not help, if inputs hide more strongly** (Theorem 3). Here inputs must stay witness indistinguishable to an adversary who chooses some of the oracle's values in advance, and who holds any trapdoor that the extractor has. Then every efficient extractor that uses the prover as a black box fails.
4. **Extraction with a trapdoor needs public-key cryptography** (Theorems 4 and 5). If inputs are witness indistinguishable, an extractor that observes queries and holds a trapdoor for the reference string yields public-key encryption with no oracle. One that programs the oracle during a single run yields key agreement. This is no obstacle to lattices, but neither primitive is known from hashes alone.

The first three results are inequalities between a scheme's errors, and they apply at concrete sizes. Suppose that proving takes $2^{22}$ queries, and that checking an input, rerandomizing it and checking the output take another $2^{22}$. Our reductions then make about $2^{73}$ queries, and store up to as many answers. Against adversaries of their size, results 1 and 2 exclude any scheme whose inputs hide with error below $2^{-29}$, as long as the terms for completeness, unlinkability, extraction and the hardness of finding a witness are each below $1/8$ (Section I). Only the hiding has to be strong, because its error is paid again in every rehearsal.

We take the honest algorithms to be classical. The cheater is classical too, so a scheme that is meant to resist quantum attackers must resist it as well.

## Where the barriers stop

The plainest way out is to compute the hash inside a circuit, and to rerandomize by proving that one has checked the old proof. On a toy relation, [our prototype](../../code/zero-knowledge/unlinkable-reproofs/) for [re-proving in this way](unlinkable-reproofs.md) merges two checked proofs into one of 109 kB, in 0.57 s. The soundness of that recursion is an assumption, and its unlinkability rests on a condition on the circuit, which we test on the prototype and prove for a simpler circuit. Our [ranked records](../systems/ranked-records-ledger.md) also re-prove at every hop, with a public-key assumption (LWE) and no oracle, but they are only asymptotic. Another way out is to ask for less, hiding the witness once, at the wallet, and leaving later steps linkable.

The model also leaves out interaction, oracles other than a random function, and relations that query the proof system's oracle. A setup that queries the oracle in public is covered (Proposition 5), but not one that does so with secret randomness, for instance to publish a fixed proof.

Within the model, only result 1 speaks to plain soundness, to extractors that rest on knowledge assumptions, or to a proof system for fixed predicates whose witnesses are computationally unique. A ledger's predicate is of that kind when the statement binds every field of the witness, and it is not when the proof hides which member of a shared account signed (Section H). Result 1 does not cover simulators that hold a trapdoor. We leave open whether the barriers hold when the last hop is unlinkable only for honestly made inputs. Section F has a second open question, on extractors that run the prover several times.

## Related work

That unlinkability keeps a verifier away from the maker's points is an idea from blind signatures, where the maker is the signer. [Katz, Schröder and Yerukhimovich](https://doi.org/10.1007/978-3-642-19571-6_37) rule out black-box constructions of blind signatures from one-way permutations, and [Dietz, Kastner and Tessaro](https://eprint.iacr.org/2026/090) prove a barrier to round-optimal ones in generic groups with a random oracle, for long messages and logarithmically many queries to that oracle. [Hall-Andersen and Nielsen](https://eprint.iacr.org/2022/542) use cheaters that simulate a step, or prove it under a private oracle, in their barriers to incrementally verifiable computation from random oracles. Their barriers rest on succinctness. Ours rest on unlinkability, and allow proofs of any size.

[Belenkiy et al.](https://eprint.iacr.org/2008/428) define randomizable proofs, and [Chase, Kohlweiss, Lysyanskaya and Meiklejohn](https://eprint.iacr.org/2012/012) define malleable ones, whose statement may also change. Both works build them from pairings, and [Afshar et al.](https://eprint.iacr.org/2024/1806) build homomorphic proofs from LWE. The standard random-oracle constructions tend the other way. [Faust, Kohlweiss, Marson and Venturi](https://eprint.iacr.org/2012/704) show that Fiat–Shamir proofs are non-malleable under mild conditions. [Chiesa and Fenzi](https://eprint.iacr.org/2024/724) prove composable security, which includes non-malleability, for zero-knowledge hash-based arguments of the kind that [Ben-Sasson, Chiesa and Spooner](https://eprint.iacr.org/2016/116) compile from interactive oracle proofs.

Two other pages in these notes take up rerandomization without recursion. One finds [limits on four classes of schemes](lattice-rerandomisation-growth.md), and the other relates [lattice certificates that never grow](lattice-certificate-lightning.md) to quantum money.

## A. Model and definitions

### Oracles, schemes and relations

An oracle is a function $\mathcal{X}\to\mathcal{Y}$ between finite sets, where $\mathcal{X}$ holds all strings up to the longest query that any algorithm makes. A *uniform* oracle is uniform among all such functions. A *fresh* oracle is uniform and independent of everything sampled so far, and efficient algorithms sample it lazily. We write $`[n]=\{1,\ldots,n\}`$, and $\mathrm{SD}$ for statistical distance.

Much of the argument consists of patching oracles. A *table* $t$ is a partial function, with domain $`\mathrm{dom}\,t`$. The oracle $t\triangleright G$, read "$`t`$ over $G$", answers from $t$ on $`\mathrm{dom}\,t`$ and from $G$ elsewhere.

A scheme starts with $\mathsf{Setup}$, an efficient sampler that makes no oracle query and outputs a common reference string $\mathrm{crs}$. The string is an implicit input of every algorithm, and may rest on any computational assumption. The other four algorithms are classical, may be randomized, and use the oracle $H$ only by querying it:

- $o\gets\mathsf{Prove}^H(x,w)$ makes an input proof, with at most $q_P$ queries and time $t_P$.
- $`\mathsf{Check}_{in}^H(x,o)\in\{0,1\}`$ verifies it.
- $o'\gets\mathsf{Rerand}^H(x,o)$ turns it into an output proof.
- $`\mathsf{Check}_{out}^H(x,o')\in\{0,1\}`$ verifies that.

Inputs and outputs may have different types, and any sizes. A *public run* $\mathsf{Pub}^H(x,o)$ is what anyone who holds an input can do with it: $`\mathsf{Check}_{in}^H(x,o)`$, then $o'\gets\mathsf{Rerand}^H(x,o)$, then $`\mathsf{Check}_{out}^H(x,o')`$. It always executes all three, with fresh randomness, and it accepts if both checks accept. It makes at most $T$ queries and takes time $t_T$. The query bounds hold for every oracle.

A relation makes no use of the oracle. It comes with an efficient oracle-free sampler $\mathsf{Samp}$ of statements with witnesses, independent of $\mathrm{crs}$ and of the oracle. Lemma 3 and Section D hold for any such relation, with $(x,w)\gets\mathsf{Samp}$.

Elsewhere we use the *two-witness relation*. Let $`f:\{0,1\}^{\ell}\to\{0,1\}^m`$ be an efficient oracle-free function. A statement is $x=(y_0,y_1)$, and $w$ is a witness if $`f(w)\in\{y_0,y_1\}`$. Here $\mathsf{Samp}$ draws independent uniform $w_0,w_1$, sets $y_c=f(w_c)$ and outputs $(x,w_0,w_1)$. Any scheme that handles all circuits of the size of $f$ supports this relation.

### Resources

The cheater has two parameters, integers $M\ge 1$ and $N\ge 2$. It makes at most $M$ proofs, and tries each in fewer than $N$ public runs. They determine the queries and time of our reductions:

```math
q^{*}=(M(N-1)+1)T+2q_P\le MNT+2q_P,\qquad t^{*}=(M+1)t_P+MNt_T+t_E.
```

The time is stated up to table lookups, one run of the setup and of $\mathsf{Samp}$, and a few evaluations of $f$. Here $t_E$ is the extractor's time on a prover with $MNT$ queries, and in Section D $t_P$ also bounds the simulator's time.

Unless stated otherwise, each error below is the maximum over adversaries with at most $`q^{*}`$ queries and time $`t^{*}`$. A superscript $\infty$ means that the adversary keeps the query bound, but has unbounded time after it receives its challenge. Statistical security implies security in this form. The time-bounded adversaries that we build need no advice beyond the algorithms that they run, because each hybrid index may be drawn uniformly.

### Completeness and privacy

**Definition 1 (one-wayness).** $`\varepsilon_{ow}=\max_A\Pr[f(A(f(w)))=f(w)]`$, for uniform $w$.

**Definition 2 (completeness).** The error $\gamma$ is the probability that $\mathsf{Pub}^H(x,\mathsf{Prove}^H(x,w))$ rejects, over $\mathrm{crs}$, $\mathsf{Samp}$, a uniform $H$ and all randomness. For the two-witness relation it is the larger of the values for $w=w_0$ and $w=w_1$.

**Definition 3 (witness indistinguishability).** The game draws $\mathrm{crs}$, a uniform $O$ and $(x,w_0,w_1)\gets\mathsf{Samp}$. It gives the distinguisher $D^O$ the values $(\mathrm{crs},x,w_0,w_1)$ and $`o\gets\mathsf{Prove}^O(x,w_{\beta})`$. Then $`\varepsilon_{WI}`$ is the maximal difference between $\Pr[D=1]$ for $\beta=0$ and for $\beta=1$. Nothing is programmed, so it does not matter whether $D$ queries before or after seeing $o$.

In the unlinkability game the adversary is the maker, and may make its inputs however it likes.

**Definition 4 (unlinkability for valid malicious inputs).** The game draws $\mathrm{crs}$ and a uniform $O$, and the adversary $A^O$ outputs $(x,o_0,o_1)$. The challenger runs $`\mathsf{Check}_{in}^O`$ once on each input. If either run rejects it returns $\bot$, and otherwise it returns $`\mathsf{Rerand}^O(x,o_{\beta})`$. Then $`\varepsilon_{UL}`$ is the maximal difference between $\Pr[A=1]$ for $\beta=0$ and for $\beta=1$.

The usual notion is the *derivation privacy* of [Chase, Kohlweiss, Lysyanskaya and Meiklejohn](https://eprint.iacr.org/2012/012), which [Chakraborty et al.](https://eprint.iacr.org/2025/311) (Section 2.2) restate. Read in our model, it has the adversary supply one input and a witness for the statement. The challenger checks both, and the adversary must tell the rerandomized input from a fresh output proof made from that witness. Our adversaries against Definition 4, in Lemmas 3 and 6, always hold a witness. They can supply the same one with either input, and check the other input themselves. Both replies are then close to the same fresh proof. So that notion serves as well. Its error, again a difference of probabilities, counts twice in place of $`\varepsilon_{UL}`$, and the adversary checks one more input.

### Extractors

An extractor must recover a witness from any prover whose output proof is accepted. The simplest kind just watches: it runs the prover once, holds no trapdoor and programs nothing. Merkle-tree arguments are usually analyzed this way. This is *straight-line* extraction, which [Kondi and shelat](https://eprint.iacr.org/2022/393) trace to Pass and to Fischlin.

**Definition 5 (extraction by observing queries).** A prover receives $\mathrm{crs}$ and the output of $\mathsf{Samp}$, queries a uniform $G$, and outputs $o'$. Let $Q$ be the ordered list of its queries with their answers. The extractor computes $w\gets\mathsf{Ext}^G(\mathrm{crs},x,o',Q)$. Then $\kappa$ is the maximal probability that $`\mathsf{Check}_{out}^G(x,o')=1`$ and $w$ is not a witness.

The prover does not choose the statement, which asks less of the extractor and so only strengthens a barrier. The next kind also knows a secret behind the reference string, such as a decryption key.

**Definition 6 (trapdoor extraction).** An efficient oracle-free $\mathsf{Setup}'$ outputs $(\mathrm{crs},\mathrm{td})$. Its $\mathrm{crs}$ is indistinguishable from that of $\mathsf{Setup}$ up to $`\varepsilon_{crs}`$. Definition 5 holds with error $\kappa$ when $\mathrm{crs}$ comes from $\mathsf{Setup}'$ and $\mathsf{Ext}$ also receives $\mathrm{td}$. Definitions 2 to 4 always refer to $\mathsf{Setup}$.

A third kind may run the prover many times, and choose the oracle's answers.

**Definition 7 (black-box extractor with $R$ runs).** Fix the prover's randomness, $\mathrm{crs}$ and the output of $\mathsf{Samp}$. The prover is then a deterministic interactive machine, which emits oracle queries and finally $o'$. The extractor receives $(\mathrm{crs},x)$ and, optionally, a value $\mathrm{td}$ sampled efficiently together with this same $\mathrm{crs}$. It does not see the prover's randomness. It may start the machine at most $R$ times, interleave the runs, and answer each query classically as it likes. Rewinding is a rerun with a shared prefix of answers, and programming the first run is allowed.

Such an extractor can feed the cheater far-from-random answers, which then become part of the oracle that it proves under. So against it we need inputs that hide even when part of the oracle was chosen by the adversary.

**Definition 8 (indistinguishability under preset points).** The game draws $\mathrm{crs}$, the value $\mathrm{td}$ of Definition 7 if there is one, and $(x,w_0,w_1)$, and gives them to $D$. Then $D$ outputs a table $k$ with at most $`q^{*}`$ points. The game draws a fresh $F$, and gives $D$ the proof $`o\gets\mathsf{Prove}^{k\triangleright F}(x,w_{\beta})`$ and $(N-1)T$ queries to $k\triangleright F$. Then $`\varepsilon_{pre}`$ is the maximal difference between $\Pr[D=1]$ for $\beta=0$ and for $\beta=1$.

### Two special kinds of scheme

A proof that has been rerandomized once may be rerandomized again by its next holder.

**Definition 9 (two hops).** A two-hop scheme has algorithms $`\mathsf{Prove}_0`$, $`\mathsf{Check}_0`$, $`\mathsf{Rerand}_1`$, $`\mathsf{Check}_1`$, $`\mathsf{Rerand}_2`$ and $`\mathsf{Check}_2`$. Hop $i$ maps proofs checked by $`\mathsf{Check}_{i-1}`$ to proofs checked by $`\mathsf{Check}_i`$, and has unlinkability error $`\varepsilon_{UL,i}`$. Let $\gamma_0$ be the larger, over $b$, of the probabilities that $`\mathsf{Check}_0`$ rejects $`\mathsf{Prove}_0(x,w_b)`$. A type-preserving scheme is the case where all checks coincide, as do both rerandomizers.

The cheater is much cheaper if one public run finds all the prover's points that another would touch.

**Definition 10 (local scheme).** Under a uniform $H$, draw $o\gets\mathsf{Prove}^H(x,w)$, with $w=w_0$ for the two-witness relation, and make two public runs on $o$. The scheme is $\nu$-*local* if, except with probability $\nu$, every point queried by both $\mathsf{Prove}$ and the second run is also queried by the first run.

For example, suppose that $`\mathsf{Check}_{in}`$ is deterministic, and that the other two algorithms could only guess at any of the prover's points that it does not query. Then $\nu$ is the probability of a lucky guess.

### Programming the oracle

A simulator makes an input without a witness, by choosing the oracle's values at some points. It is *adaptive* if it fools a distinguisher that has already queried the oracle.

**Definition 11 (adaptive zero knowledge).** An efficient simulator, which has no trapdoor, outputs $(o,\theta)\gets\mathsf{Sim}^O(\mathrm{crs},x)$, where $\theta$ is a table. The game draws $\mathrm{crs}$, a uniform $O$ and $(x,w)$. First $D^O(\mathrm{crs},x,w)$ may query. If $\beta=0$, it then receives $o\gets\mathsf{Prove}^O(x,w)$ and continues with $O$. If $\beta=1$, it receives the simulated $o$ and continues with $\theta\triangleright O$. Then $`\varepsilon_{ZK}`$ is the maximal difference between $\Pr[D=1]$ in the two cases.

[Chiesa and Fenzi](https://eprint.iacr.org/2024/724) (Lemma 2.20) show a stronger property for salted hash-based arguments, when the interactive oracle proof underneath is honest-verifier zero knowledge.

An extractor can program too. Our last kind plays both the setup and the oracle during a single run of the prover, and has to play them convincingly.

**Definition 12 (one-run programming extractor).** The extractor is a stateful oracle-free machine of time $t_E$. It outputs $\mathrm{crs}$, receives $x$, answers the prover's queries, receives $o'$ and outputs $w$. Let $`\varepsilon_{prog}`$ be the maximal advantage of a distinguisher, which holds the output of $\mathsf{Samp}$, in telling the machine's $\mathrm{crs}$ and answers from those of $\mathsf{Setup}$ and a uniform oracle. Let $\kappa$ be the maximal probability that $w$ is not a witness and $`\mathsf{Check}_{out}(x,o')`$ accepts, where the check's queries are answered by a copy of the machine taken just before it receives $o'$.

## B. Two lemmas

The first lemma says why rehearsing works. Think of $Z$ as the points that we care about, and of $P_j$ as the points touched in the $j$-th rehearsal. Each point of $Z$ can be met for the first time only once. So if we stop at a random one of many rehearsals, it is unlikely to turn up a new point of $Z$.

**Lemma 1 (disjointness).** Let $Z,P_1,\ldots,P_n$ be jointly distributed sets with $|Z|\le q$, and let $J$ be uniform in $[n]$ and independent of them. Then

```math
\Pr[P_J\cap Z\nsubseteq P_1\cup\ldots\cup P_{J-1}]\le q/n.
```

*Proof.* Fix the sets. The sets $`P_j\setminus(P_1\cup\ldots\cup P_{j-1})`$ are pairwise disjoint, so at most $|Z|$ of them meet $Z$. The event says that the $J$-th one does. ∎

The second lemma is lazy sampling: whatever an algorithm has not asked is still uniform, and may as well be drawn afresh.

**Lemma 2 (resampling).** Let $O$ be uniform, and let $A^O$ have input and randomness independent of $O$. Let $v$ be its view (input, randomness, queries and answers), and $t$ the table of its queries. Given $v$, the oracle $O$ is distributed as $t\triangleright F$ with $F$ fresh. In particular $(v,O)$ and $(v,t\triangleright F)$ have the same distribution, so $t\triangleright F$ is uniform and independent of the input and randomness.

*Proof.* Fix the input and randomness. By induction on the queries, the view equals $v$ exactly when $O$ agrees with $t$ on $`\mathrm{dom}\,t`$. A uniform function conditioned on that event is uniform elsewhere. ∎

Both lemmas are [proved in Lean](../../lean/zero-knowledge/rerandomising-proof-barriers/), as `indexGuess` (on a finite sample space) and `resample` with `loc_run` (for an oracle on a finite domain).

## C. The cheating prover

The cheater $\mathsf{Cheat}^G(\mathrm{crs},x,w)$ has access to the real oracle $G$, and never repeats a query to it. For now it uses a witness $w$, which Section D will take away. It keeps two tables: $k$ holds the real values of the common points that it has learned, and $\tau$ holds the values of its private oracle that the rerandomizer will need in order to believe the input.

1. Draw $J\gets[M]$ and $I\gets[N]$, and set $k_0=\emptyset$.
2. *Learning sessions*, the rehearsals, for $j=1,\ldots,J-1$. Take a fresh private $F_j$, and set $`H_j=k_{j-1}\triangleright F_j`$. Compute $o_j\gets\mathsf{Prove}^{H_j}(x,w)$. Let $P_j$ be the set of all points queried by $N-1$ runs of $\mathsf{Pub}^{H_j}(x,o_j)$. Query $G$ on the new points of $P_j$ in sorted order, and let $k_j$ be the table of $G$ on $P_1\cup\ldots\cup P_j$.
3. *Final session*, numbered $J$. Let $`k=k_{J-1}`$, and $H=k\triangleright F$ with a fresh private $F$. Compute $o\gets\mathsf{Prove}^H(x,w)$. Let $\tau$ be the table of $H$ on the points queried by $I-1$ runs of $\mathsf{Pub}^H(x,o)$.
4. Output $o'\gets\mathsf{Rerand}^{\tau\triangleright G}(x,o)$. Values of $G$ that the cheater already holds, in $k$ or from earlier in this step, are read from its tables.

The cheater makes at most $M(N-1)T$ queries to $G$. We call everything that it has seen by the end of step 2 the *history*.

It would be simpler to give the rerandomizer the prover's own table in step 4. But then the queries that reach $G$ would depend on which points the prover had asked, and that might betray the witness. By building $\tau$ from public runs, the cheater uses nothing of $\mathsf{Prove}$ except its output.

### The cheater is accepted

**Lemma 3 (acceptance).** Take any relation, and a scheme with the errors $\gamma$ and $`\varepsilon_{UL}`$ of Definitions 2 and 4. For a uniform $G$, the cheater's output satisfies $`\Pr[\mathsf{Check}_{out}^G(x,o')=1]\ge 1-\eta`$, where

```math
\eta=2\gamma+\varepsilon_{UL}+\frac{q_P+T}{M}+\frac{q_P}{N}.
```

For a $\nu$-local scheme and the witness of Definition 10, the variant of the cheater with $N=2$ and $I$ fixed at 2 has $`\eta=2\gamma+\varepsilon_{UL}+(q_P+T)/M+\nu`$.

The two fractions are the price of stopping early. The first pays for common points that the learning sessions missed, and the second for points of the prover that are missing from $\tau$. A learning session makes $N-1$ public runs because the final session may make as many, and the common points of all those runs must be learned. A short [script](../../code/zero-knowledge/rerandomising-proof-barriers/toy_cheater.py) runs the cheater on a toy scheme, where the two fractions total 25%. It is rejected in 12 to 15% of trials, and in up to 40% if each learning session makes a single run.

*Proof.* After step 3, consider one more public run on $o$, in either of two worlds. World 0 uses the private oracle $H$, under which $o$ is an honest proof. World 1 uses $\tau\triangleright G$, as the cheater does. Let $C$ be the set of points queried by the run's $`\mathsf{Check}_{out}`$. Call the run *good* if that check accepts without touching an invented value of $\tau$, that is, with $`C\cap\mathrm{dom}\,\tau\subseteq\mathrm{dom}\,k`$. The lemma follows from three claims.

*Claim 1: if the run is good in world 1, the cheater is accepted.* In world 1 the output $o'$ is produced as in step 4. Both $\tau$ and $G$ agree with $k$ on $`\mathrm{dom}\,k`$, so $\tau\triangleright G$ and $G$ differ only on $`\mathrm{dom}\,\tau\setminus\mathrm{dom}\,k`$. A good run's check queries no such point. So $`\mathsf{Check}_{out}^G`$, with the same randomness, sees the same answers and accepts.

*Claim 2: the two worlds differ by at most $q_P/N$.* Condition on everything seen through step 3, and let $z$ be the table of the final $\mathsf{Prove}$. By Lemma 2, applied to $F$ and to $G$, the oracle $H$ is distributed as $`(k\cup z\cup\tau)\triangleright F^{*}`$ and $G$ as $`k\triangleright F^{*}`$, with $`F^{*}`$ fresh. From here on world 0 queries only $H$ and world 1 only $G$, so we may couple them with the same $`F^{*}`$ and the same randomness. Then $H$ and $\tau\triangleright G$ agree outside $`\mathrm{dom}\,z\setminus\mathrm{dom}\,\tau`$, and the two runs coincide unless the run in world 0 queries a point of that set.

In world 0, imagine $N$ public runs under $H$, which query the sets $S_1,\ldots,S_N$. The extra run is run $I$, and $`\mathrm{dom}\,\tau=S_1\cup\ldots\cup S_{I-1}`$. Since $I$ is independent of $z$ and the $S_i$, Lemma 1 bounds the probability by $q_P/N$. In the local variant, $H$ is uniform and independent of $(\mathrm{crs},x,w)$ by Lemma 2, so Definition 10 bounds it by $\nu$ instead.

*Claim 3: the run is good in world 0 with probability at least $`1-2\gamma-(q_P+T)/M-\varepsilon_{UL}`$.* Here we play the maker of the opening example. We submit two inputs, and watch whether the output's verifier touches a private point of the first. That is unlikely if the second was rerandomized, so unlinkability makes it unlikely if the first was. The adversary $A^O$ works as follows.

- It runs $\mathsf{Samp}$, and then steps 1 and 2 with $G=O$.
- It runs step 3 with $H=O$. This gives the input $o_0=o$, the tables $z$ and $\tau$, and the set $`Z=\mathrm{dom}\,z\cup\mathrm{dom}\,\tau`$ of all points queried in that step.
- It lets $H'$ equal $O$, except for private uniform values on $`Z\setminus\mathrm{dom}\,k`$. It computes $o_1\gets\mathsf{Prove}^{H'}(x,w)$, and submits $(x,o_0,o_1)$.
- On the reply $\bot$ it outputs 0. On a reply $o'$ it runs $`\mathsf{Check}_{out}^O(x,o')`$, which queries a set $C$, and outputs 1 if the check accepts and $`C\cap\mathrm{dom}\,\tau\subseteq\mathrm{dom}\,k`$.

It makes at most $`M(N-1)T+2q_P+T=q^{*}`$ queries. Its second input is made under an altered oracle, and this is the one place where the proof needs unlinkability for inputs that are not honestly made.

Suppose that $\beta=0$. By Lemma 2, the history and $O$ are jointly distributed as the history and $k\triangleright F$. So $\mathsf{Rerand}^O(x,o_0)$ and the final check are distributed as in world 0, and $\Pr[A=1]$ is at most the probability that the run there is good.

Suppose now that $\beta=1$. Consider the run $\mathsf{Pub}^{H'}(x,o_1)$ that uses the challenger's randomness for $`\mathsf{Check}_{in}(x,o_1)`$ and $\mathsf{Rerand}$, and the adversary's for $`\mathsf{Check}_{out}`$. Let $P$ be the set of points that it queries, and consider three events:

- (a) the challenger's check of $o_0$ accepts;
- (b) this run accepts;
- (c) $`P\cap Z\subseteq\mathrm{dom}\,k`$.

Under (c), the oracles $O$ and $H'$ agree on $P$, so the real executions under $O$ coincide with this run. The three events together therefore give $o'\ne\bot$, an accepting check, and $`C\cap\mathrm{dom}\,\tau\subseteq P\cap Z\subseteq\mathrm{dom}\,k`$, so that $A=1$. It remains to show that each is likely.

Event (a) fails with probability at most $\gamma$, because $o_0$ is an honest proof under the uniform $O$. For (b), condition on everything seen through step 3. Then $H'$ equals $k$ on $`\mathrm{dom}\,k`$, is freshly uniform on $`Z\setminus\mathrm{dom}\,k`$, and is uniform elsewhere by Lemma 2. So it is distributed as $k\triangleright F'$ with $F'$ fresh. By Lemma 2 again, without the conditioning it is uniform and independent of $(\mathrm{crs},x,w)$. So (b) also fails with probability at most $\gamma$.

Event (c) is what the learning sessions are for. Given the history, it compares two independent experiments. By Lemma 2 and the previous paragraph, $(z,\tau)$ comes from a proof and $I-1$ public runs under $k\triangleright F$, while $P$ comes from a proof and one public run under $k\triangleright F'$, with $F$ and $F'$ independent and fresh. Either experiment can be seen as the start of one more learning session, and that lets us apply Lemma 1.

To make this precise, we produce the same distribution in a second probability space. Draw $O$ and $I$. Under $O$, make one *direct* proof and one direct public run on it, with their own randomness. Run all $M$ learning sessions with $G=O$, which defines $P_1,\ldots,P_M$. Draw $J$ last, so that it is independent of all these sets. Given the history up to session $J-1$, the oracles $O$ and $`k_{J-1}\triangleright F_J`$ are independent, and each is $`k_{J-1}`$ over a fresh oracle (Lemma 2). So either can play either role, and we choose differently for the two halves of (c). In both, $`P_1\cup\ldots\cup P_{J-1}\subseteq\mathrm{dom}\,k`$.

- For $`P\cap\mathrm{dom}\,z\subseteq\mathrm{dom}\,k`$, let $z$ be the table of the direct proof, and $P$ the points of the first public run of session $J$. Then $P\subseteq P_J$, and Lemma 1 with the set $`\mathrm{dom}\,z`$ bounds the probability of failure by $q_P/M$.
- For $`P\cap\mathrm{dom}\,\tau\subseteq\mathrm{dom}\,k`$, let $P$ be the points of the direct run, and $`\mathrm{dom}\,\tau`$ the points of the first $I-1\le N-1$ public runs of session $J$. Then $`\mathrm{dom}\,\tau\subseteq P_J`$, and Lemma 1 with the set $P$ bounds the probability of failure by $T/M$.

So $\Pr[A=1]\ge 1-2\gamma-(q_P+T)/M$ when $\beta=1$. When $\beta=0$ it is smaller by at most $`\varepsilon_{UL}`$, which proves Claim 3. ∎

### The cheater hides its witness

Now take the two-witness relation, and write $`\mathsf{Cheat}_b`$ for the cheater with $w=w_b$. What it shows to an observer is the *view* $V_b=(\mathrm{crs},x,w_0,w_1,o',Q)$. Here $Q$ lists its queries to a uniform $G$ with their answers, and marks the end of each session. We include both witnesses, so that only the choice between them is secret. That choice enters only through at most $M$ input proofs, each of which hides it.

**Lemma 4 (the view hides the witness).** For every test $B$ of time $t$, the probabilities $\Pr[B^G(V_0)=1]$ and $\Pr[B^G(V_1)=1]$ differ by at most $`M\varepsilon_{WI}`$, with $`\varepsilon_{WI}`$ taken at time $`t^{*}-t_E+t`$. Also $`\mathrm{SD}(V_0,V_1)\le M\varepsilon_{WI}^{\infty}`$.

*Proof.* We change the witness one session at a time. In hybrid $`i\in\{0,\ldots,M\}`$, session $j$ (learning or final) uses $w_1$ if $j\le i$, and $w_0$ otherwise. Hybrid 0 is $`\mathsf{Cheat}_0`$, and hybrid $M$ is $`\mathsf{Cheat}_1`$.

For $i\in[M]$ we define a distinguisher $D_i^O$ for Definition 3. The trick is that its one oracle $O$ serves first as the real oracle, and then as the private oracle of session $i$. It draws $J$ and $I$. If $`J<i`$, hybrids $i-1$ and $i$ are the same, and it ignores its challenge and runs that hybrid with a $G$ of its own. Otherwise it runs sessions $1,\ldots,i-1$ with $w_1$, answering queries to $G$ from $O$, and obtains $`k_{i-1}`$. It takes its challenge as the proof of session $i$, and makes that session's public runs under $O$. From then on it sets $`G=k_{i-1}\triangleright F'`$, with a fresh private $F'$, and completes the experiment with $w_0$. In either case it outputs $B^G(V)$, for the resulting view $V$.

In the hybrids, given everything before session $i$, that session's oracle and $G$ are independent, and each is distributed as $`k_{i-1}`$ over a fresh oracle (Lemma 2). The same holds for $O$ and $`k_{i-1}\triangleright F'`$ in $D_i$. The cheater uses nothing of $\mathsf{Prove}$ except its output. So $D_i$ simulates hybrid $i-1$ for $\beta=0$ and hybrid $i$ for $\beta=1$, with at most $M(N-1)T$ queries to $O$. Summing over $i$ gives the first bound. For the second, let $B$ be the optimal unbounded test, which makes no query to $O$. ∎

So an extractor that observes queries, and returns $w_0$ when the cheater used $w_0$, must return it about as often when the cheater used $w_1$. But then it has inverted $f$ on a value whose preimage nobody used.

**Lemma 5 (no cross inversion).** In any experiment that uses $`w_{1-b}`$ only through $`y_{1-b}`$, the output $w$ satisfies $`f(w)=y_{1-b}`$ with probability at most $`\varepsilon_{ow}`$, taken at the running time of the experiment.

*Proof.* The inverter plants its challenge as $`y_{1-b}`$, samples $w_b$, the setup and all oracles itself, and runs the experiment. ∎

## D. Zero-knowledge inputs

A simulator is normally harmless, because a real prover cannot program the oracle. But the cheater's private oracles are its own to program. So it can run the simulator wherever it ran the prover.

**Theorem 1 (a prover without a witness).** Take any relation, and a scheme with the errors $\gamma$, $`\varepsilon_{UL}`$ and $`\varepsilon_{ZK}`$ of Definitions 2, 4 and 11. There is a prover $`\mathsf{Cheat}_S^G(\mathrm{crs},x)`$ with no witness, at most $M(N-1)T$ queries and time $`t^{*}`$, that is accepted with probability at least $`1-\eta-M\varepsilon_{ZK}`$, for a uniform $G$ and a statement $x$ drawn by $\mathsf{Samp}$.

*Proof.* Write $H_J=H$ for the oracle of the final session. Call session $j$ *simulated* if it computes $(o_j,\theta_j)\gets\mathsf{Sim}^{H_j}(\mathrm{crs},x)$ in place of the proof, and uses $\theta_j\triangleright H_j$ for its public runs and, in the final session, for $\tau$. In hybrid $`i\in\{0,\ldots,M\}`$ the sessions $j\le i$ are simulated, and the others are as in $\mathsf{Cheat}$. Hybrid 0 is $\mathsf{Cheat}$. We let $`\mathsf{Cheat}_S`$ be hybrid $M$, which never uses $w$.

The distinguisher $D_i^O(\mathrm{crs},x,w)$ follows that of Lemma 4. It draws $J$ and $I$, and if $`J<i`$ it ignores its challenge and runs the common hybrid with a $G$ of its own. Otherwise it runs the simulated sessions $1,\ldots,i-1$ with $G=O$, and obtains $`k_{i-1}`$. It does so *before* its challenge, which is why zero knowledge must be adaptive. It takes the challenge, and the oracle that it is left with, as the proof and the oracle of session $i$. From then on it sets $`G=k_{i-1}\triangleright F'`$, with a fresh private $F'$, and completes the experiment with $w$. In either case it outputs $`\mathsf{Check}_{out}^G(x,o')`$.

As in Lemma 4, given everything before session $i$, the pair $(H_i,G)$ in the hybrids is distributed as $`(O,k_{i-1}\triangleright F')`$ in $D_i$. A session uses only its proof and the oracle of its public runs. So $D_i$ simulates hybrid $i-1$ for $\beta=0$ and hybrid $i$ for $\beta=1$, with at most $M(N-1)T$ queries. Summing over $i$, and applying Lemma 3 to hybrid 0, gives the bound. ∎

[The Lean](../../lean/zero-knowledge/rerandomising-proof-barriers/) proves the theorem and the general case of Lemma 3 in this model, with queries counted and time left to the text (`no_witness`, `acceptance`). The cheater, the adversary of Claim 3 and the $D_i$ are written out as oracle programs. The bound needs only their advantages (`no_witness_of_reductions`), so it covers computational errors once their running times are read off, with private oracles drawn lazily. The Lean also gives an example, with Fiat–Shamir proofs of a preimage under an injective linear map as inputs. If the rerandomizer checks its input and outputs the hash of the statement, the hypotheses hold, and the prover is accepted. If it passes the input on, and witnesses are nonzero, the prover fails, and the scheme is linkable.

This prover holds no witness, so even an extractor that reads its code and randomness has nothing to find. And if false statements look like true ones, the prover proves those too.

**Corollary 1 (no extraction, no soundness).** Under the hypotheses of Theorem 1, let $\varepsilon_R$ be the best probability of finding a witness from $x$ alone in time $`t^{*}+t`$.

- (a) Let an extractor of time $t$ receive $\mathrm{crs}$, $x$, and the code and randomness of the prover. It may query a uniform oracle or answer queries itself, and it may rerun the prover, within its time $t$. Suppose that it outputs a witness with probability at least $a-\kappa$, where $a$ is the probability that the prover is accepted under a uniform oracle. Then $`1\le\eta+M\varepsilon_{ZK}+\kappa+\varepsilon_R`$. If the extractor works under $\mathsf{Setup}'$ with $\mathrm{td}$ (Definition 6), add $`\varepsilon_{crs}`$ to the right side.
- (b) Let a distribution of false statements, independent of $\mathrm{crs}$ and the oracle, be $`\varepsilon_{st}`$-indistinguishable at time $`t^{*}`$ from the statements of $\mathsf{Samp}$. Then $`\mathsf{Cheat}_S`$ is accepted on it with probability at least $`1-\eta-M\varepsilon_{ZK}-\varepsilon_{st}`$.

*Proof.* (a) Given $x$, sample the setup, the randomness of $`\mathsf{Cheat}_S`$ and a lazy oracle, and run the extractor. This finds a witness with probability at least $a-\kappa$, so $a-\kappa\le\varepsilon_R$, and Theorem 1 bounds $a$ from below. Acceptance can be tested from $\mathrm{crs}$ alone, so under $\mathsf{Setup}'$ its probability falls by at most $`\varepsilon_{crs}`$. (b) Running $`\mathsf{Cheat}_S`$ and checking its output is a test on $x$ of time $`t^{*}`$. ∎

The proof of (a) bounds the extractor's success by $\varepsilon_R$, whatever it promises. If it promises only $(a-\kappa)/d$, as in Definitions 2 and 10 of [Attema, Fehr and Klooß](https://eprint.iacr.org/2021/1377) with a polynomial $d$, then $d\varepsilon_R$ takes the place of $\varepsilon_R$. Those definitions bound the time only in expectation. Stopping such an extractor at $8d$ times its mean time $t$ adds $1/8$ to the right side, by Markov's inequality, with $\varepsilon_R$ taken at time $`t^{*}+8dt`$.

The input may itself be a rerandomized proof: take $`\mathsf{Prove}=\mathsf{Rerand}_1\circ\mathsf{Prove}_0`$. So if a first hop makes proofs zero knowledge in this sense, the barrier applies to the second.

## E. Extractors that only observe queries

Now suppose only that inputs are witness indistinguishable, and that the extractor works from the prover's output and its list of queries (Definition 5). The cheater that uses $w_0$ is accepted, so the extractor must find a witness. It cannot invert $y_1$, so it must find a preimage of $y_0$. Then it also finds one when the cheater uses $w_1$, which it should not be able to do. One of these steps has to fail, so the errors cannot all be small.

**Theorem 2 (observing queries).** Take the two-witness relation, and a scheme with the errors of Definitions 1 to 5. Then

```math
1\le\eta+\kappa+2\varepsilon_{ow}+M\varepsilon_{WI}.
```

*Proof.* Let $`p_{b,c}`$ be the probability that $\mathsf{Ext}$, run on $`\mathsf{Cheat}_b`$, outputs $w$ with $f(w)=y_c$. Lemma 3 and Definition 5 give $`p_{0,0}+p_{0,1}\ge 1-\eta-\kappa`$. Lemma 5 gives $`p_{0,1},p_{1,0}\le\varepsilon_{ow}`$. Lemma 4, with a test $B$ that runs $\mathsf{Ext}^G$ and checks $f(w)=y_0$, gives $`p_{0,0}\le p_{1,0}+M\varepsilon_{WI}`$. ∎

### One hop, but not two

The theorem needs inputs that hide their witness. Without that, one hop is easy: the maker hands over the witness itself, and the rerandomizer writes an ordinary proof.

**Proposition 1 (one hop from the witness).** Take any non-interactive argument in the random-oracle model that meets Definition 5, and is witness indistinguishable for adaptively chosen statements and witnesses. Let $o=w$, let $`\mathsf{Check}_{in}`$ test the relation, and let $\mathsf{Rerand}$ and $`\mathsf{Check}_{out}`$ be the argument's prover and verifier. This one-hop scheme satisfies Definitions 2, 4 and 5.

*Proof.* Valid inputs are exactly witnesses, so the game of Definition 4 is the argument's adaptive indistinguishability game. Completeness and extraction are inherited. ∎

The usual compiler, with salted Merkle trees and Fiat–Shamir, gives such an argument. [Chiesa and Fenzi](https://eprint.iacr.org/2024/724) (Theorem 1.3) analyze it for interactive oracle proofs that are honest-verifier zero knowledge and have a straight-line state-restoration extractor.

The trick works only once. An output hides which input it came from, so it also hides which witness was used. That makes it just the kind of input to which Theorem 2 applies. Recall that in a two-hop scheme (Definition 9), $\gamma_0$ is the probability that an honest proof fails the very first check.

**Lemma 6 (a hop gives indistinguishability).** In a two-hop scheme, let $`\mathsf{Prove}=\mathsf{Rerand}_1\circ\mathsf{Prove}_0`$. Then $`\varepsilon_{WI}\le\varepsilon_{UL,1}+2\gamma_0`$ and $`\varepsilon_{WI}^{\infty}\le\varepsilon_{UL,1}^{\infty}+2\gamma_0`$, where the adversary against unlinkability is allowed two more calls to $`\mathsf{Prove}_0`$. It submits only honestly made inputs.

*Proof.* Given a distinguisher $D$, the adversary $A$ samples $(x,w_0,w_1)$ and submits $`o_c\gets\mathsf{Prove}_0^O(x,w_c)`$ for $c=0,1$. It outputs 0 on $\bot$, and otherwise runs $D$ on the reply. Let $E$ be the event that both checks accept, so that $\Pr[\neg E]\le 2\gamma_0$ whatever $\beta$ is. Imagine that $`\mathsf{Rerand}_1(x,o_{\beta})`$ and $D$ are run even when $E$ fails. Then $\Pr[D=1]=\Pr[A=1]+\Pr[D=1,\neg E]$, and the last term lies in $[0,2\gamma_0]$ for both values of $\beta$. ∎

**Corollary 2 (two hops).** Take a two-hop scheme for the two-witness relation. Let $q_P$ count the queries of $`\mathsf{Rerand}_1\circ\mathsf{Prove}_0`$, and let $T$ and $\gamma$ refer to the public run $`\mathsf{Check}_1,\mathsf{Rerand}_2,\mathsf{Check}_2`$. If the outputs of the second hop meet Definition 5, then

```math
1\le 2\gamma+\varepsilon_{UL,2}+\frac{q_P+T}{M}+\frac{q_P}{N}+\kappa+2\varepsilon_{ow}+M(\varepsilon_{UL,1}+2\gamma_0).
```

With $N=8q_P$ and $M=8(q_P+T)$, the two fractions total $1/4$. So if $f$ is one-way, no efficient scheme of this kind has all its errors negligible.

*Proof.* Apply Theorem 2 and Lemma 6. The distinguishers of Lemma 4 make at most $M(N-1)T$ queries, so the adversary of Lemma 6 stays within $`q^{*}`$. ∎

The completeness error $\gamma_0$ is multiplied by $M$, but retrying reduces the part of it that comes from the prover's own randomness. Suppose that $`\mathsf{Check}_0`$ is deterministic, and that for every $\mathrm{crs}$, oracle, statement and witness, $`\mathsf{Prove}_0`$ fails with probability at most $1/2$ over its own randomness. Then $\rho$ attempts give $\gamma_0\le 2^{-\rho}$, for $\rho$ times the queries of proving and checking.

## F. Rewinding and programming extractors

A black-box extractor (Definition 7) may run the prover $R$ times on the same randomness, with oracle answers of its choice. That is a danger to our cheater. The answers go into the table $k$, and so into the oracle under which it proves. Two proofs with the same randomness and different oracle values can give the witness away, as two Schnorr proofs with one nonce do.

So the cheater derives each session's randomness from the table that the session starts with. If the extractor repeats a table, it gets the same proof again and learns nothing new. If it changes the table, it gets an independent proof. In all, it learns no more than it would from $RM$ independent proofs, each made under an oracle in which it has preset some points. Definition 8 asks that such a proof still hide its witness, with error $`\varepsilon_{pre}`$. [Hall-Andersen and Nielsen](https://eprint.iacr.org/2022/542) (Result 3) likewise defeat rewinding by keying a cheater's randomness to its transcript.

**Theorem 3 (rewinding and programming).** Take the two-witness relation, and a scheme with the errors of Definitions 1, 2, 4 and 8. There is a prover with at most $M(N-1)T$ queries that is accepted under a uniform oracle with probability at least $1-\eta$, and from which every black-box extractor with $R$ runs obtains a witness with probability at most

```math
2\varepsilon_{ow}+RM\varepsilon_{pre}.
```

Here $`\varepsilon_{ow}`$ and $`\varepsilon_{pre}`$ are taken at time $`Rt^{*}`$ plus the extractor's time, and the probabilities include the prover's randomness.

*Proof.* Let $`\mathsf{Cheat}'_b`$ be $`\mathsf{Cheat}_b`$ with randomness $(J,I,\Phi)$, where $\Phi$ is a uniform function on pairs $(j,k)$ of an index and a table. Session $j$ takes all its randomness from $`\Phi(j,k_{j-1})`$: its private oracle, the randomness of $\mathsf{Prove}$ and of the public runs, and for $j=J$ the randomness $r$ of step 4. The prover of the theorem is $`\mathsf{Cheat}'_0`$. A single run evaluates $\Phi$ once for each $j$, so it is distributed as a run of $`\mathsf{Cheat}_b`$, and Lemma 3 gives acceptance.

Fix $(\mathrm{crs},\mathrm{td},x,w_0,w_1,J,I)$. Let the *entry* $S_b(j,k)$ be the outcome of session $j$ on the table $k$, which is the set $P_j$ if $`j<J`$, and $(o,\tau,r)$ if $j=J$. The cheater repeats no query, so whatever the extractor answers, the answers define tables $k_j$ of at most $`q^{*}`$ points. The behavior of $`\mathsf{Cheat}'_b`$ in a run is then a function, the same for both $b$, of the answers and of at most $M$ entries. Distinct entries are independent. Each is computed from $o\gets\mathsf{Prove}^{k\triangleright F}(x,w_b)$ with a fresh $F$, at most $(N-1)T$ further queries to $k\triangleright F$, and independent randomness. That is exactly what Definition 8 gives a distinguisher.

The $R$ runs read at most $RM$ distinct entries, chosen adaptively. In hybrid $i$, the first $i$ distinct entries read are drawn from $S_1$, and the rest from $S_0$. The distinguisher $D_i$ draws $J$ and $I$, runs the extractor, and samples entries lazily, with $w_1$ before the $i$-th new entry and with $w_0$ after it. At the $i$-th new entry $(j,k)$ it submits $k$, and computes the entry from its challenge. If no $i$-th entry is read, it submits the empty table and ignores the reply. It outputs 1 if the extractor's output $w$ has $f(w)=y_0$.

Given $(j,k)$, the new entry is independent of the past, so $D_i$ simulates hybrid $i-1$ for $\beta=0$ and hybrid $i$ for $\beta=1$. With $`p_{b,c}`$ as in Theorem 2, this gives $`p_{0,0}\le p_{1,0}+RM\varepsilon_{pre}`$. The extractor succeeds with probability at most $`p_{0,0}+p_{0,1}`$, and Lemma 5, with $\Phi$ sampled lazily, bounds $`p_{0,1}`$ and $`p_{1,0}`$ by $`\varepsilon_{ow}`$. ∎

The function $\Phi$ is exponentially large. If extraction is promised only for provers with short randomness, replace it by an oracle-free pseudorandom function, evaluated on $(j,u,\mathrm{position})$. Here $u$ is a digest of the list of queries and answers so far, since the table itself can be $`q^{*}`$ points long. The proof is unchanged if entries are indexed by lists in place of tables. For the digest, take a polynomial hash over a field $\mathbb{F}$, with a secret key and an injective encoding, and update it as the answers arrive.

With a uniform function, the key stays hidden until two lists of one session collide. Each session sees at most $R$ lists, so for lists of at most $L$ field elements that has probability at most $MR^2L/(2|\mathbb{F}|)$. Acceptance and extraction can be tested efficiently, so each bound moves by at most this term and the function's distinguishing error, at time $`Rt^{*}`$ plus the extractor's time. In the table for rewinding in Section I, that time is about $2^{203}$ or $2^{331}$ hash calls, so the function's key must be longer than 203 or 331 bits. With $`L=q^{*}`$, the field must be well above $2^{359}$ or $2^{615}$ in size.

Many extractors are bounded only in expectation. One that makes $\bar{R}$ runs on average can be stopped after $8\bar{R}$, which by Markov's inequality lowers its probability of success by at most $1/8$. The same goes for its own time.

### When inputs hide under preset points

There are two natural ways to meet Definition 8. The prover may hide its witness under every oracle, random or not. Or its queries may be so hard to guess that it never meets a preset point.

**Lemma 7 (three bounds for preset points).**

- (a) Let $\delta(\mathrm{crs})$ be the maximum of $\mathrm{SD}(\mathsf{Prove}^h(x,w),\mathsf{Prove}^h(x,w'))$ over all functions $h$, statements $x$ and witnesses $w,w'$, where the distance is over the prover's randomness. Let $\delta=\mathbb{E}[\delta(\mathrm{crs})]$. Then $`\varepsilon_{pre}\le\delta`$, at any time bound.
- (b) Suppose that there is no $\mathrm{td}$. Let $\mu$ be the maximal probability, over $D$ and $\beta$ in Definition 8, that $`\mathsf{Prove}^F(x,w_{\beta})`$ queries a point of $`\mathrm{dom}\,k`$. Then $`\varepsilon_{pre}\le\varepsilon_{WI}+2\mu`$, with $`\varepsilon_{WI}`$ taken at $(N-1)T$ queries and the same time.
- (c) Suppose that for all $\mathrm{crs},x,w$, each index $i$ and each point, the $i$-th query of $\mathsf{Prove}^F(x,w)$ equals that point with probability at most $2^{-\sigma}$, over the prover's randomness and a uniform $F$. Then $`\mu\le q^{*}q_P2^{-\sigma}`$.

*Proof.* (a) Fix everything except the prover's randomness, including $h=k\triangleright F$. The two proofs are then within $\delta(\mathrm{crs})$ of each other, and we average over the rest.

(b) Run $\mathsf{Prove}^{k\triangleright F}$ and $\mathsf{Prove}^F$ with the same randomness. They coincide unless the second queries $`\mathrm{dom}\,k`$. So for each $\beta$ we may replace the challenge by $`\mathsf{Prove}^F(x,w_{\beta})`$, at a cost of $\mu$. The resulting game is that of Definition 3 with $O=F$, for a distinguisher that lays $k$ over the oracle itself.

(c) Given $(\mathrm{crs},x,w_0,w_1)$, the table $k$ is independent of $F$ and of the prover's randomness. Take a union bound over queries and points. ∎

A small $\mu$ is the property that [Chiesa and Fenzi](https://eprint.iacr.org/2024/724) call *unpredictable queries* (their Definition 5.8). Part (c) is meant for provers whose every query contains a random salt or a fresh digest. One query on the statement alone, or on a fixed label, makes $\mu=1$, and then part (b) says nothing. Part (a) gives a barrier for two hops, if the first is statistically unlinkable under every oracle.

**Corollary 3 (two hops, with rewinding).** Suppose that for every $\mathrm{crs}$ and function $h$, the check $`\mathsf{Check}_0^h`$ is deterministic and always accepts $`\mathsf{Prove}_0^h(x,w)`$, and that $`\mathrm{SD}(\mathsf{Rerand}_1^h(x,o_0),\mathsf{Rerand}_1^h(x,o_1))\le\delta(\mathrm{crs})`$ for all accepted $o_0,o_1$. Then Theorem 3 applies to the second hop, with $`\varepsilon_{pre}\le\mathbb{E}[\delta(\mathrm{crs})]`$.

*Proof.* The outputs of $`\mathsf{Rerand}_1\circ\mathsf{Prove}_0`$ on two witnesses are mixtures over accepted pairs $(o_0,o_1)$, and statistical distance is jointly convex. Apply Lemma 7(a). ∎

### Is witness indistinguishability enough?

An extractor presets points only by tampering with the answers in the learning sessions. If it leaves those alone, and has no trapdoor, ordinary witness indistinguishability defeats it.

**Proposition 2 (rewinding after the learning sessions).** Suppose that a black-box extractor with $R$ runs has no trapdoor, has access to a uniform oracle $G$, and in every run of $`\mathsf{Cheat}_b`$ answers the queries of step 2 from $G$. Then it obtains a witness from $`\mathsf{Cheat}_0`$ with probability at most $`2\varepsilon_{ow}+M\varepsilon_{WI}`$, with both errors taken at time $`t^{*}+Rt_T`$ plus the extractor's time.

*Proof.* All runs share steps 1 to 3, so they are determined by the ordered table $k$, the pair $(o,\tau)$, the randomness $r$ of step 4 and the extractor's answers. The distinguishers of Lemma 4 hold these values and $G$, so they can simulate every run with no further query to $O$. Conclude as in Theorem 2. ∎

Against other extractors, witness indistinguishability need not be enough, because a scheme can read a reference string from the oracle. An extractor that chooses the answers can then plant a string whose trapdoor it knows.

**Proposition 3 (a reference string read from the oracle).** Let $`\mathcal{Y}=\{0,1\}^{\lambda}`$. Take an oracle-free scheme, with any number of hops, that has a trapdoor extractor (Definition 6) and whose $\mathsf{Setup}$ outputs a uniform $n$-bit string. Build a new scheme with an empty $\mathrm{crs}$. Each of its algorithms first reads the string $c$ whose bit $i$ is the first bit of $H(i)$, for $i\in[n]$, and then runs the old algorithm with $c$ as its $\mathrm{crs}$.

The new scheme has the same $\gamma$, $`\varepsilon_{WI}`$ and $`\varepsilon_{UL}`$ as the old, and likewise with $\infty$. It has a black-box extractor with $R=1$ and no input $\mathrm{td}$, which succeeds with probability at least $`a-\varepsilon_{crs}-\kappa`$ on every prover that is accepted with probability $a$. These two errors are taken at that prover's time.

*Proof.* Under a uniform oracle $c$ is uniform, and given $c$ the rest of the oracle can be sampled lazily. So every adversary or prover for the new scheme is one for the old scheme, with the same probability of success. The extractor draws $(c,\mathrm{td})\gets\mathsf{Setup}'$, answers queries lazily and consistently with $c$, and applies the old extractor to the output. Acceptance can be tested from $c$, so its probability is at least $`a-\varepsilon_{crs}`$, and Definition 6 gives the rest. ∎

Our [ranked records](../systems/ranked-records-ledger.md) can serve as the old scheme, asymptotically and under the hypotheses stated there: take the scheme of Section H of that page for lists of one item, with its extraction key as $\mathrm{td}$. Given any such scheme with small errors, the bound of Theorem 3 fails for the new one if $`\varepsilon_{pre}`$ is replaced by $`\varepsilon_{WI}`$, or even by $`\varepsilon_{WI}^{\infty}`$. Rewinding alone can plant the string too: rerun with a fresh uniform answer at point $i$ until its first bit is $c_i$, which costs $n$ extra runs in expectation.

The same example shows why Theorem 1 asks for *adaptive* zero knowledge. Suppose that the old scheme also has a trapdoor simulator, whose reference string is indistinguishable from uniform. Then the new scheme has a simulator that programs the points $1,\ldots,n$. It fools distinguishers that make no query before their challenge, and yet the scheme has an extractor.

**Open question.** This way around Theorem 3 uses a public-key assumption. Theorem 5 will show that, with witness-indistinguishable inputs, extraction by programming one run needs public-key cryptography. Does extraction with several runs need it too, with or without a trapdoor? The open case is that of large $`\varepsilon_{pre}`$ and $`\varepsilon_{ZK}`$, where Theorems 1 and 3 say nothing.

## G. Trapdoor or programmed extraction implies public-key cryptography

An extractor that holds a trapdoor for the reference string (Definition 6) escapes Theorem 2, because inputs need not hide their witness from someone who has the trapdoor. But then the cheater's view $V_b$ reveals the bit $b$ to the holder of a secret, while witness indistinguishability hides it from everyone else. In other words, it is a ciphertext. It does not even need an oracle, since the sender can make up the answers and send them along.

If the hiding is statistical under the ordinary setup, we get more. The encryption is then *lossy*: real keys look like other keys under which a ciphertext carries almost no information.

**Definition 13 (lossy bit encryption).** A bit-encryption scheme $(\mathsf{Gen},\mathsf{Enc},\mathsf{Dec})$ has errors $\alpha_b=\Pr[\mathsf{Dec}(sk,\mathsf{Enc}(pk,b))\ne b]$, over keys and randomness. Its *advantage* is the best distinguishing gap between $(pk,\mathsf{Enc}(pk,0))$ and $(pk,\mathsf{Enc}(pk,1))$. It is $`(\varepsilon_{key},\delta_L)`$-*lossy* if an efficient $\mathsf{LGen}$ samples keys that are $`\varepsilon_{key}`$-indistinguishable from real public keys, and $\mathbb{E}[\mathrm{SD}(\mathsf{Enc}(pk,0),\mathsf{Enc}(pk,1))]\le\delta_L$ over $pk\gets\mathsf{LGen}$.

Here is the scheme. None of its algorithms has an oracle.

- $\mathsf{Gen}$ draws $(\mathrm{crs},\mathrm{td})\gets\mathsf{Setup}'$ and $(x,w_0,w_1)\gets\mathsf{Samp}$, and sets $pk=(\mathrm{crs},w_0,w_1)$ and $sk=(pk,\mathrm{td})$. For a lossy key, $\mathsf{LGen}$ uses $\mathsf{Setup}$ instead.
- $\mathsf{Enc}(pk,b)$ runs $`\mathsf{Cheat}_b^G`$ with a lazily sampled $G$, and outputs the proof $o'$ and the list $Q$ of queries and answers.
- $\mathsf{Dec}$ computes $w\gets\mathsf{Ext}^{Q\triangleright F}(\mathrm{crs},\mathrm{td},x,o',Q)$ with a lazily sampled $F$. It outputs 0 if $f(w)=y_0$, and 1 otherwise.

**Theorem 4 (trapdoor extraction gives encryption).** Take the two-witness relation, and a scheme with the errors of Definitions 1 to 4 and 6. The encryption scheme above has these properties.

- (a) Its errors are $`\alpha_0\le\eta+\varepsilon_{crs}+\kappa+\varepsilon_{ow}`$ and $`\alpha_1\le\varepsilon_{ow}`$.
- (b) The advantage in time $t$ is at most $`2\varepsilon_{crs}+M\varepsilon_{WI}`$, with both errors taken at time $`t^{*}+t`$.
- (c) It is $`(\varepsilon_{crs},M\varepsilon_{WI}^{\infty})`$-lossy. Lossy keys are uniform strings if $\mathsf{Setup}$ outputs a uniform string.

For a two-hop scheme, Lemma 6 replaces $`\varepsilon_{WI}`$ by $`\varepsilon_{UL,1}+2\gamma_0`$, and likewise with $\infty$.

*Proof.* (a) By Lemma 2, decryption is distributed as the extraction game against $`\mathsf{Cheat}_b`$. Acceptance can be tested from $\mathrm{crs}$ alone in time $`t^{*}`$, so Lemma 3 holds under $\mathsf{Setup}'$ with error $`\eta+\varepsilon_{crs}`$. For $b=0$, the value $w$ is therefore a witness except with probability $`\eta+\varepsilon_{crs}+\kappa`$. Computing $w$ uses $w_1$ only through $y_1$, so by Lemma 5 it inverts $y_1$ with probability at most $`\varepsilon_{ow}`$, and any other witness has $f(w)=y_0$. For $b=1$, an error means that $f(w)=y_0$, and Lemma 5 applies again.

(b) Switch the reference string to $\mathsf{Setup}$, which is allowed because the adversary never sees $\mathrm{td}$. Now $(pk,\mathsf{Enc}(pk,b))$ is $V_b$. Apply Lemma 4, and switch back.

(c) Real and lossy keys differ only in $\mathrm{crs}$. The key has the same distribution in $V_0$ and $V_1$, so $\mathrm{SD}(V_0,V_1)$ equals the expected distance in Definition 13. Apply the second bound of Lemma 4. ∎

Rerandomization is what makes it safe to send $Q$. An ordinary prover's queries can reveal the witness to anyone who reads them, as in Proposition 1. A scheme with no oracle has no queries to send, and there an honest proof will do as the ciphertext.

**Proposition 4 (oracle-free schemes, one hop).** Suppose that no algorithm of the scheme uses an oracle, drop Definition 3 from the hypotheses of Theorem 4, and take $\mathsf{Enc}(pk,b)=\mathsf{Rerand}(x,\mathsf{Prove}(x,w_b))$. Then $`\alpha_0\le\gamma+\varepsilon_{crs}+\kappa+\varepsilon_{ow}`$ and $`\alpha_1\le\varepsilon_{ow}`$, the advantage is at most $`2\varepsilon_{crs}+\varepsilon_{UL}+2\gamma`$, and the encryption is $`(\varepsilon_{crs},\varepsilon_{UL}^{\infty}+2\gamma)`$-lossy. Unlinkability is needed only for honest inputs with different witnesses.

*Proof.* Repeat the proof of Theorem 4, with Definition 2 in place of Lemma 3 and Lemma 6 in place of Lemma 4. ∎

Here the hop serves only to hide the witness, so the argument works for any oracle-free witness-indistinguishable proof with a trapdoor extractor. It is in the spirit of [De Santis, Di Crescenzo and Persiano](https://doi.org/10.1007/3-540-45022-x_38) (2000), who study the public-key assumptions that non-interactive proofs of knowledge need, and of [Damgård, Nielsen and Orlandi](https://eprint.iacr.org/2009/247), who ask the same of composable computation.

An extractor that plays both the setup and the oracle during one run (Definition 12) has to be present while the cheater works. So in place of a ciphertext we get a conversation, in which Bob sends a secret bit $b$ to Alice. With a uniform $b$, that is key agreement.

1. Alice runs the extractor, and sends its $\mathrm{crs}$.
2. Bob draws $(x,w_0,w_1)\gets\mathsf{Samp}$ and sends $(w_0,w_1)$. Alice gives $x$ to the extractor.
3. Bob runs $`\mathsf{Cheat}_b`$. He sends each query to $G$ to Alice, who returns the extractor's answer. At the end he sends $o'$.
4. Alice gives $o'$ to the extractor, which returns $w$. She outputs 0 if $f(w)=y_0$, and 1 otherwise.

**Theorem 5 (one-run programming gives key agreement).** Take the two-witness relation, and a scheme with the errors of Definitions 1 to 4 and 12. The protocol above is oracle-free, and has at most $M+T$ round trips. Alice errs with probability $`\alpha_0\le\eta+\varepsilon_{prog}+\kappa+\varepsilon_{ow}`$ for $b=0$, and $`\alpha_1\le\varepsilon_{ow}`$ for $b=1$. An eavesdropper of time $t$ has advantage at most $`2\varepsilon_{prog}+M\varepsilon_{WI}`$, with both errors taken at time $`t^{*}+t`$.

*Proof.* The queries of one learning session are known at once and go in one message, and the cheater's step 4 makes at most $T$ adaptive queries. This gives the number of round trips.

Running $`\mathsf{Cheat}_0`$ and then $`\mathsf{Check}_{out}`$ is a distinguisher with at most $`q^{*}`$ queries. So by Lemma 3 the check of Definition 12 accepts except with probability $`\eta+\varepsilon_{prog}`$, and $w$ is a witness except with probability $`\eta+\varepsilon_{prog}+\kappa`$. Computing $w$ uses $`w_{1-b}`$ only through $`y_{1-b}`$, so Lemma 5 gives both error bounds, as in Theorem 4(a).

The eavesdropper sees $V_b$, but with the extractor's $\mathrm{crs}$ and answers. Switch these to $\mathsf{Setup}$ and a uniform oracle, apply Lemma 4, and switch back. ∎

In both theorems $\alpha_0$ includes $\eta$, which need not be small. With $M$ and $N$ as in Corollary 2 and all errors negligible, they give only $\alpha_0\le 1/4+o(1)$. But a 1 is almost never read as a 0, so repetition makes both errors negligible in polynomial time.

**Lemma 8 (amplification).** Use $n$ independent key pairs, encrypt the bit under each, and decrypt to 0 if any copy gives 0. The errors become $\alpha_0^n$ and at most $n\alpha_1$. The advantage, $`\varepsilon_{key}`$ and $\delta_L$ grow by at most a factor $n$. The same holds for $n$ independent copies of the protocol of Theorem 5.

*Proof.* The copies are independent, including their keys, which gives $\alpha_0^n$. The rest is a union bound and a hybrid over the copies, each of which the reduction can sample itself. ∎

### What the implications mean

The implications are asymptotic. At the sizes of Section I, one encryption samples up to $2^{73}$ oracle answers, and the ciphertext lists them.

Nor are they impossibilities. Key agreement from a random oracle alone has at most quadratic security against an eavesdropper with unlimited computation, as [Barak and Mahmoody](https://eprint.iacr.org/2008/032) show, sharpening a theorem of [Impagliazzo and Rudich](https://doi.org/10.1145/73007.73012). But our constructions prove statements about $f$, so they may use its code, and such black-box separations do not cover them. What Theorems 4 and 5 say is that a hash-based scheme of this kind would give public-key cryptography from hashes, which nobody knows how to build.

In the lossy case it would give more. Lossy encryption yields semi-honest oblivious transfer, in which the receiver sends one real key and one lossy key. It also yields a hard problem in SZK, the class of problems with statistical zero-knowledge proofs. For one could tell real keys from lossy ones by deciding whether the encryptions of 0 and 1 are statistically far or close, and [Sahai and Vadhan](https://eprint.iacr.org/2000/056) show that deciding this for two circuits is complete for SZK.

None of this stands in the way of lattices. [Hemenway, Libert, Ostrovsky and Vergnaud](https://eprint.iacr.org/2009/088) give general constructions of lossy encryption, and [Peikert, Vaikuntanathan and Waters](https://eprint.iacr.org/2007/348) build it from LWE. Even SIS leads to public-key encryption, for suitable parameters, through the quantum reduction from SIS to LWE of [Stehlé, Steinfeld, Tanaka and Xagawa](https://eprint.iacr.org/2009/285). [Dao and Jain](https://eprint.iacr.org/2024/175) obtain lossy primitives from an assumption on codes.

## H. Reach of the model

### Hops that change the statement

In a ledger, a hop usually does more than rerandomize. It may merge two proofs, or *lift* one to a newer state of the ledger, so that the output proves a new statement $x'$. The model covers this whenever a witness for $x'$ efficiently yields one for $x$. Since outputs may have any type, we let $o'$ contain $x'$, and let $`\mathsf{Check}_{out}(x,o')`$ also test the public relation between $x$ and $x'$. An extractor that finds a witness for whichever $x'$ the prover outputs, followed by the map between witnesses, is then an extractor for $x$. For a merge, $\mathsf{Rerand}$ makes the second input itself, and $T$ counts those queries. No definition or proof changes.

Unlinkable hops of this kind have been built by other means than an oracle. [Ananth, Deshpande, Kalai and Lysyanskaya](https://eprint.iacr.org/2019/732) build fully homomorphic proofs from pairings, and [Chakraborty et al.](https://eprint.iacr.org/2025/311) build malleable succinct arguments by recursion. Succinct recursion cannot simply keep the hash as an oracle, since [Barbara, Chiesa and Guan](https://eprint.iacr.org/2024/728) rule out succinct arguments in the random-oracle model for computations that query that oracle.

### A setup that queries the oracle

A real proof system often hashes its circuit into a verification key. The cheater can do the same before its first session, and treat those points as common from the start.

**Proposition 5 (a public setup that queries the oracle).** Let every algorithm also receive a key $\mathrm{vk}=\mathsf{Key}^H(\mathrm{crs})$, where $\mathsf{Key}$ is deterministic and makes $q_S$ queries. Let each game compute $\mathrm{vk}$ under its own oracle: under $k\triangleright F$ in Definition 8, and under the extractor's answers in Definitions 7 and 12. Then Theorems 1 to 5 and Corollaries 1 and 2 hold with the same $\eta$, with $q_S$ added to every query bound and to the number of round trips, and with the time of $\mathsf{Key}$ added to $`t^{*}`$.

*Proof.* In step 1 the cheater runs $\mathsf{Key}^G$ and lets $k_0$ be the table of these queries, and each $k_j$ includes $k_0$. Every oracle that extends $k_0$ yields the same $\mathrm{vk}$. This covers each $H_j$, $H$, $H'$, $O$ and $`k_{i-1}\triangleright F'`$, so each proof or simulation is made with the key of its own oracle. Lemma 2 applies to the longer history, and the uses of Lemma 1 need only $`P_1\cup\ldots\cup P_{J-1}\subseteq\mathrm{dom}\,k`$. Every reduction that has an oracle runs $\mathsf{Key}$ first. In Theorem 3 the entries are indexed by tables that contain $k_0$, and so fix $\mathrm{vk}$. In Theorem 4 the list $Q$ contains $k_0$. ∎

Lemma 7(b) does not carry over, because the preset points can now steer $\mathrm{vk}$.

### Two kinds of witness

A proof system for a few fixed predicates need not support the two-witness relation. But Theorems 2 to 5 use only one property of it: whoever holds one witness cannot find one of the other kind.

**Proposition 6 (two kinds of witness).** Take any relation, an efficient oracle-free sampler $\mathsf{Samp}$, independent of $\mathrm{crs}$ and of the oracle, that outputs a statement $x$ with witnesses $w_0$ and $w_1$, and an efficient oracle-free test $`\mathsf{K}(x,w_0,w_1,w)\in\{0,1\}`$. Let $`\varepsilon_{\times}`$ be the larger of two probabilities, each at its maximum over algorithms: that one given $(x,w_0)$ outputs a witness $w$ with $\mathsf{K}=1$, and that one given $(x,w_1)$ outputs any $w$ with $\mathsf{K}=0$. Read the definitions with this sampler. In Section G, let $x$ go along with $(w_0,w_1)$, and replace the test $f(w)=y_0$ by $\mathsf{K}=0$.

- (a) Theorems 2 to 5, Corollaries 2 and 3 and Propositions 2, 4 and 5 hold with $`\varepsilon_{\times}`$ in place of $`\varepsilon_{ow}`$, apart from the remark in Theorem 4(c) that lossy keys are uniform strings.
- (b) If $w_0=w_1$ with probability $1-\xi$, then $`2\varepsilon_{\times}\ge 1-\xi`$.

*Proof.* (a) Lemmas 3, 4, 6 and 7 use nothing of the relation but its sampler. Let $`p_{b,0}`$ be the probability that the extractor, run on the cheater that uses $w_b$, outputs $w$ with $\mathsf{K}=0$, and $`p_{0,1}`$ the probability for $b=0$ that it outputs a witness with $\mathsf{K}=1$. The extractor's output is computed from $x$, $w_b$, the setup and the oracles. An algorithm given $(x,w_b)$ samples the last two itself, so $`p_{0,1},p_{1,0}\le\varepsilon_{\times}`$, which replaces Lemma 5. Every witness has $\mathsf{K}=0$ or $\mathsf{K}=1$, and the distinguishers hold $(x,w_0,w_1)$ and can evaluate $\mathsf{K}$. So the rest of each proof is unchanged.

(b) Let both algorithms output the witness that they are given. When $w_0=w_1$, one of the two succeeds. ∎

The two-witness relation is the case where $\mathsf{K}=0$ means $f(w)=y_0$.

### A shielded ledger

A ledger that aims at [unlinkable released proofs](../../goals.md#r18) rerandomizes a proof each time it is handed to strangers, and Definition 4 states the goal of that step. If the proof system's hash is only an oracle, the barriers concern any such hop whose input already hides its witness. They also need the hash $h$ inside the ledger's predicates to be a fixed function and not that oracle. We take it to be one-way and collision resistant. Which barriers apply then depends on the predicate.

*Shared accounts.* Suppose that the predicate checks signatures from $t$ seats of the spent note's account and hides which seats signed, as the authorization statement of [the recursive design](../systems/recursive-design.md) does. The account's keys are the leaves of a tree under $h$, and the statement binds its root through further calls of $h$. Let $\mathsf{Samp}$ make an account with two seats and threshold 1, and a payment from it. The witness $w_b$ holds the signature of seat $b$, and $\mathsf{K}=0$ means that $w$ holds a valid signature under the key of seat 0. Finding such a $w$ from $(x,w_1)$ is a forgery, with no query to the signer. A witness with $\mathsf{K}=1$ holds a valid signature under some other key with a path to the account's root. Found from $(x,w_0)$, it is a forgery under the key of seat 1, or else it gives a collision in $h$ with the openings that $\mathsf{Samp}$ made. So $`\varepsilon_{\times}`$ is at most the sum of these two errors, and all the barriers apply.

*Merkle paths.* Suppose that a nullifier does not depend on the note's position. Let $\mathsf{Samp}$ put one note commitment $\mathsf{cm}$ at two leaves, under the root $h(h(\mathsf{cm},s_0),h(\mathsf{cm},s_1))$ with uniform siblings $s_0$ and $s_1$. The witness $w_b$ holds the path through $s_b$, and $\mathsf{K}=0$ means that $w$ holds a valid path through the root's left child. The path in $w_b$ shows only the digest $`h(\mathsf{cm},s_{1-b})`$, so finding a valid path on the other side means finding a collision, or inverting $h$ at that digest with $\mathsf{cm}$ known. If $s\mapsto h(\mathsf{cm},s)$ is one-way in this sense, all the barriers apply to an extractor that is promised for every root. This example says nothing about one that is promised only for trees whose leaves are public and distinct.

*Bound witnesses.* Suppose instead that every field of the witness is hashed into the statement, directly or through other digests. Keys, spent notes and new notes are bound in this way by nullifiers and commitments, and so are paths, if the nullifier binds the position or the extractor is promised only for trees whose leaves are public and distinct. Two different witnesses for one such statement give a collision in $h$, in the last case with the help of the tree's own paths. So a sampler of such statements is a collision finder that succeeds whenever $w_0\ne w_1$. If that probability is small, then by Proposition 6(b) the bounds of Theorems 2 to 5 say nothing. Only Theorem 1 and Corollary 1 apply to a proof system for such predicates alone.

## I. Parameters

To put numbers on the inequalities, we take $q_P=T=q=2^{22}$, an assumed size for a hash-based prover and a public run of similar cost. The script `bounds.py`, among [this page's programs](../../code/zero-knowledge/rerandomising-proof-barriers/), computes the figures below, and the field sizes in Section F.

Write $\varepsilon$ for the hiding error, which is $`\varepsilon_{WI}`$ in Theorem 2 and $`\varepsilon_{ZK}`$ in Corollary 1. Besides $M\varepsilon$ and the fractions in $\eta$, each bound has four *other terms*: $2\gamma$, $`\varepsilon_{UL}`$, $\kappa$, and either $`2\varepsilon_{ow}`$ or $\varepsilon_R$. For a local scheme (Definition 10), $\nu$ is a fifth. In each row of the table, no scheme meets the conditions in the last two columns at $`q^{*}`$ queries, since the terms would then sum to less than 1. The last two rows give the limit as the other terms go to zero. If those terms sum to $s$, the threshold falls by $s/M$.

| Case | $N$ | $M$ | Fractions in $\eta$ | Queries $`q^{*}`$ | Hiding error | Other terms |
| --- | --- | --- | --- | --- | --- | --- |
| General | $2^{25}$ | $2^{26}$ | $1/8+1/8$ | $2^{73}$ | $`\varepsilon<2^{-29}`$ | below $1/8$ each |
| Local | 2 | $2^{25}$ | $1/4$ | $2^{47}$ | $`\varepsilon<2^{-28}`$ | below $1/8$ each |
| General, least $`q^{*}/\varepsilon`$ | $4q$ | $4q$ | $1/2+1/4$ | $2^{70}$ | $`\varepsilon<2^{-26}`$ | zero |
| General, least $`q^{*}/\varepsilon^2`$ | $6q$ | $4q$ | $1/2+1/6$ | $2^{70.6}$ | $`\varepsilon<2^{-25.6}`$ | zero |

The first row has $1/8$ to spare, so it also covers two hops, with $`\varepsilon_{UL,1}<2^{-29}`$ and $`\gamma_0<2^{-30}`$. Its reductions make up to $2^{26}$ proofs and $2^{51}$ public runs, and keep a table of up to $2^{73}$ points. The scheme's arithmetic and the extractor's time come on top of the hashing.

Security is often quoted as a ratio of work to advantage, and the last two rows make that ratio least. Put $u=2q/M$ and $v=q/N$, so that $`q^{*}\approx 2q^3/(uv)`$ and the threshold is $\varepsilon=u(1-u-v)/(2q)$. By the inequality of arithmetic and geometric means, $`q^{*}/\varepsilon`$ is least at $u=1/2$ and $v=1/4$. There it is $256q^4=2^{96}$. So a scheme whose other terms are negligible cannot have 128 bits of hiding in this sense, and the same holds for any $q$ below $2^{30}$. For distinguishing games, [Micciancio and Walter](https://eprint.iacr.org/2018/077) argue for squaring the advantage. The ratio $`q^{*}/\varepsilon^2`$ is least at $u=1/2$ and $v=1/6$, where it is $3456q^5=2^{121.8}$. So at $q=2^{22}$, 128 bits are out of reach by that measure too.

Both ratios count queries as the work, and take memory to be free. The first conclusion has a factor of $2^{32}$ to spare. The second has a factor just under 76. It lapses by $q=2^{23.3}$, or if arithmetic, table lookups and the extractor multiply the work by 76 or more.

### The usual bounds at this many queries

The first row needs errors that are still small at $2^{73}$ queries, so we evaluate bounds of the usual forms there. With a round-by-round error of $2^{-128}$ and 256-bit digests, an extraction error of the form $`q^{*}2^{-128}+(q^{*})^2\,2^{-256}`$ is $2^{-55}$. If $f$ is a 256-bit hash, we estimate that generic inversion succeeds with probability about $2^{-183}$. Both are far below $1/8$.

Take as the hiding error the bound $`q^{*}q_P2^{-\sigma}`$ on guessing any of the prover's $\sigma$-bit salts, with no error from the interactive oracle proof underneath. That is $2^{-33}$ for $\sigma=128$ and $2^{-161}$ for $\sigma=256$, against the threshold of $2^{-29}$. The bound of [Chiesa and Fenzi](https://eprint.iacr.org/2024/724) (Lemmas 2.12 and 2.20) has a further factor for the number of opened positions, which can use up the four bits to spare at $\sigma=128$. The third row has ten, with $2^{-36}$ against $2^{-26}$.

A short seed is a close case too. Suppose that hiding rests on an $n$-bit seed that is expanded without the oracle, and that errors are measured against adversaries with advice. The generic distinguishers of [De, Trevisan and Tulsiani](https://doi.org/10.1007/978-3-642-14623-7_35) (2010), which Micciancio and Walter discuss, have advantage about $\sqrt{t/2^n}$ in time $t$. Take that as the hiding error, and count hash calls as time. For $n=128$ it is $2^{-27.5}$ in the first row, which misses the threshold. The last row still applies, with $2^{-28.7}$ against $2^{-25.6}$. For $n=256$ the first row has $2^{-91.5}$.

### Rewinding

With the first row's $M$, $N$ and other terms, the prover of Theorem 3 is accepted with probability at least $1/2$. An extractor that promises success with the probability of acceptance, less $\kappa$, must then succeed with probability above $3/8$. The theorem holds it below $1/4$ as long as $`RM\varepsilon_{pre}\le 1/8`$, that is, for $`R\le 2^{-29}/\varepsilon_{pre}`$.

To bound $`\varepsilon_{pre}`$, take a prover with true randomness that meets Lemma 7(c), with $\sigma$ the length of its salts and digests. Let the setup be oracle-free, and the extractor have no trapdoor. Suppose that $`\varepsilon_{WI}`$ at $(N-1)T\approx 2^{47}$ queries is the salt-guessing bound $2^{69-\sigma}$, with no hiding error from the interactive oracle proof underneath. Any such error would add to $`\varepsilon_{pre}`$ and lower $R$. Then Lemma 7(b) gives these figures, with $R$ rounded down to a power of two.

| $\sigma$ | Bound on $\mu$ | Runs covered, $R$ | Hash calls of the inverter |
| --- | --- | --- | --- |
| 256 | $2^{-161}$ | $2^{130}$ | $2^{203}$ |
| 384 | $2^{-289}$ | $2^{258}$ | $2^{331}$ |

The last column is $`Rq^{*}`$, roughly the work at which $f$ must still be one-way. For a $\sigma$-bit $f$, we estimate that generic inversion then succeeds with probability about $2^{-53}$ in both rows. In the ledger examples of Section H, $`\varepsilon_{\times}`$ is taken at the same work, which is past the birthday bound of a $\sigma$-bit $h$. There it matters that each collision is with an input that $\mathsf{Samp}$ made, so that it is a second preimage. For shared accounts, the signature must also resist forgery at that work.

Short salts or seeds lower these figures. At $\sigma=128$ the bound on $\mu$ is $2^{-33}$, and the same formula and rounding give only $R=4$. If the prover expands an $n$-bit seed with the oracle, $\mu$ gains the probability $`q^{*}2^{-n}`$ that a preset point holds the seed. For $n=256$ this leaves the table's first row as it is, and brings the second down to $R=2^{152}$.

For comparison, the extractor of [Attema, Fehr and Klooß](https://eprint.iacr.org/2021/1377) collects a tree of $K$ transcripts from a prover with $`q^{*}`$ queries in $`K+q^{*}(K-1)`$ runs on average. Stopped at eight times that mean, it is covered at $\sigma=256$ for trees of up to $K=2^{54}$ transcripts.

Two other kinds of extractor are covered too. The first forks once, at a random query, and promises about $`a^2/q^{*}`$ for acceptance probability $a$, which is $2^{-75}$ here. With $R=2$, $\sigma=256$ and the estimate above for a 256-bit $f$, the theorem holds it to about $2^{-133}$.

The second kind finds a witness whenever $`a>\kappa`$, in a mean of at most $c/(a-\kappa)$ runs, where $a$ is now taken over the oracle alone, for the fixed values of Definition 7. These $a$ average at least $1/2$, so $a\ge1/4$ with probability at least $1/3$, and there $`\kappa<1/8`$ puts the mean below $8c$. Stopped after $64c$ runs, the extractor succeeds with probability at least $7/24$, which is above $1/4$. So it is covered for $64c\le R$, if its time per run is bounded.

### Quantum extractors

All these figures use classical costs. Corollary 1 and Theorems 2 and 3 also hold for a quantum extractor with classical input, output and queries, if $`\varepsilon_{ow}`$, $\varepsilon_R$, $`\varepsilon_{WI}`$ and $`\varepsilon_{pre}`$ are taken against quantum time and classical queries. The extractor enters the proofs in four reductions: the inverter of Lemma 5, the witness finder of Corollary 1(a), the test $B$ of Lemma 4 and the distinguishers of Theorem 3. Each runs it once, from start to end, and never copies or rewinds it. Each answers its queries from lazily sampled tables and from runs of the classical cheater. So these reductions become quantum algorithms with classical interfaces and the same probabilities of success. The terms $\eta$, $`M\varepsilon_{ZK}`$ and $`\varepsilon_{crs}`$ concern the cheater alone and stay classical.

The figures change, since the errors are now taken at quantum time. We estimate that search inverts a $\sigma$-bit $f$ with probability about $4t^22^{-\sigma}$ in $t$ calls. At $2^{73}$ calls that is $2^{-108}$ for $\sigma=256$. But at the inverter's calls in the table for rewinding it reaches 1, and keeping $`2\varepsilon_{ow}`$ below $1/8$ lowers $R$ to $2^{51}$ and $2^{115}$. In the two-witness relation $f$ is ours to choose, and one of $2\sigma$ bits restores both rows, with an estimate of $2^{-104}$. Search also finds a 128-bit seed in about $2^{64}$ steps, within $`t^{*}`$ in the general rows, so a bound on $`\varepsilon_{WI}`$ that rests on such a seed says nothing there. The bounds on guessing salts stand, because the queries are classical.

In the same way, the bounds on the advantage in Theorems 4(b) and 5 hold for a quantum adversary, if both their errors are taken against quantum time and classical queries. The adversary is run once, at the end, and has no oracle.

None of the results covers an extractor that queries the oracle in superposition, and Theorem 3 does not cover one that runs the prover in superposition.
