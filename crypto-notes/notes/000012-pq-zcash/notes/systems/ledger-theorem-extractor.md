# Rewinding at the last challenge, and other extensions of the ledger theorem

This page continues [the ledger theorem with no random oracle in any circuit](ledger-theorem-no-oracle.md), which we call the main page. There a prover encodes its witness as $\ell$ *columns*, commits to them in a Merkle tree under a fixed hash $h$, answers a few challenges, and opens the columns that the last challenge picks. It leaves one digest per round on chain, and one proof, the *aggregate*, vouches for the rest of every transcript. An extractor, Ext, recovers the witnesses of a whole ledger. After one *main run* of the adversary, it replays from each proof's first challenge and collects columns. The longer it runs, the wider the ledger's hashes must be, since they have to resist collisions for that long.

Ext may have to collect all $\ell$ columns. Theorem 5 gives a second extractor, which replays from the *last* challenge and stops at a fixed number of columns, provided that the witness can be decoded despite some wrong ones. With it a ledger can truncate its hashes further. [The flat design](flat-design.md), an experimental ledger of ours without recursion, uses it in [its parameters](flat-parameter-set.md). For the spend proof at our 112-bit parameters, the bound on the number of replays falls by a factor of about 1,200.

We also carry the ledger theorem over to proofs that commit again in later rounds (Theorem 6), to six variants of the format that our ledgers use, and to an aggregate that is slow to extract from. The variants depart in small details from the theorem's definitions, for example by hashing part of a statement into a short name, or by hashing the transcript in a chain. Since the proofs rest on replays, they cover classical adversaries.

## Notation

The notation, Definitions 1 to 5, Lemmas 1 to 9, Theorems 1 to 4, Proposition 1 and the appendices are those of the main page. A proof is compiled from an $r$-round interactive oracle proof (IOP), whose *oracle* $f$ is the list of columns. Each challenge $\rho_i$ comes from a digest of the transcript, through a random oracle $G$, and is usable only if it comes with $b_i$ zero bits (*grinding*).

The moment before a usable challenge is drawn is a *fork point*, and the main run $H$ has $N_i$ of them in round $i$, on average. Each has a *tape* of independent replays, called *draws*. A draw's *value* records how it opens that digest, and a *filter* passes only the *listed* values, the first $K_i$ on the tape. A value's *table* holds the first column that its draws open at each position.

For runs of time $T$ with $Q$ queries, the main term of Theorem 2 is $Q\max_iK_i2^{-b_i}(\varepsilon_i+T/W_i+\chi_iT)$. Here $\varepsilon_i$ is the IOP's error, the *work factor* $W_i$ measures the collision resistance of digest $i$, and $\chi_i$ pays for extraction. Ext has only $`\chi_1=(\ell+1)/W^{*}`$, where $`W^{*}`$ is the work factor of $h$ truncated to the width of the ledger's hashes.

## 1. Forking at the last challenge

Take a replay from the last challenge that has the same value as the main run. It shares the main run's messages and earlier challenges. Each column that it opens has passed the verifier's checks against those very messages. So we can hope to stop at a fixed number $`a^{*}`$ of columns, where Ext may collect all $\ell$.

The catch is that these columns were chosen after the earlier challenges, and an IOP is sound only for an oracle fixed before them. So the analysis still needs the table $f$ from the first challenge. A column that differs from $f$ gives a collision, but computing $f$ is the expense that we set out to avoid. We therefore split the work. The extractor decodes without ever looking at $f$. A separate program, a *finder* of collisions, makes the slow comparison. Its collisions lie in the proof's Merkle tree, where $h$ has its full width.

That finder needs only a spot check. For our spend proof, the extractor takes one column from each of 861 replays, and the decoder tolerates 81 wrong ones. The finder has two things to catch: 82 or more replays that disagree with $f$, or a main run that does. It checks one run at random, giving the main run the weight of 82 replays, and catches either with probability at least $82/(82+861)=1/11.5$.

### The extractor and the finder

Let $r\ge 2$, and let $c$ be a *prefix*: the instance, the messages after the oracle, and all challenges but the last. A column is *admissible* for $c$ at position $p$ if some accepted transcript with prefix $c$ opens it there. The *lead* of a collection of columns is the number that equal $f$'s, less the number that do not. Column knowledge, condition (CK) of Definition 1, has a decoder Dec return a witness from $c$ and the columns of $f$ at a set of positions. We replace that condition with one that uses an error-correcting decoder, Dec⁺.

- **(CK+)** Let $c$ and $f$ have no $\rho_i$ in its bad set $B_i$, and let the set $\mathrm{Acc}(c,f,[\ell])$ of accepted last challenges have density above $\varepsilon_r$. Then Dec⁺ returns a witness from $c$ and any admissible columns, at distinct positions, whose lead is at least $\Delta$.

Let $\mathrm{cov}(a)$ be the largest probability that the positions $\mathrm{pos}(\rho_r)$ all lie in a given set of size $a$. Fix $`a^{*}\ge\max(\Delta,1)`$ with $`\mathrm{cov}(a^{*}-1)\le\varepsilon_r`$. The number of wrong columns that we tolerate, and the factor that the spot check loses, are

```math
\Gamma=\Big\lfloor\frac{a^{*}-\Delta}{2}\Big\rfloor,\qquad\omega=1+\frac{a^{*}}{\Gamma+1}.
```

Take a fork point $s$ of the last round and a value $u$, and start from $`A'_0=\emptyset`$. For $`n=1,\ldots,a^{*}`$, *growth draw* $n$ is the next draw of value $u$ that opens a position outside $`A'_{n-1}`$. Adding its first such position gives $`A'_n`$, and its column there is *held*. Growth draws are close to the useful challenges of [Attema, Fehr and Resch](https://eprint.iacr.org/2023/818), which for a Merkle tree are those that open a new leaf (their Example 4).

**Extractor Ext′.** Make the main run. For each opened proof $\pi$, filter at its last fork point $s_r(\pi)$, and read on through the growth draws of its value. Look for growth draw $n$ only while $`\mathrm{pos}(\rho_r)\nsubseteq A'_{n-1}`$, so that the main run is itself an example of the draw that we are waiting for. Then run Dec⁺ on the held columns.

**Finder $`\mathsf{F}_0`$.** There is one for each type of proof, and it reads as Ext′ does. With probability $1/\omega$ it takes $H'=H$ for each $\pi$. Otherwise it picks a uniform $`n\le a^{*}`$, and takes $H'$ to be growth draw $n$ of each $\pi$, if that was found. It compares $H'$ with the table at $s_1(\pi)$, as Ext does with the main run. Let $\delta_0$ be the probability that it finds a collision.

**Theorem 5 (extraction from the last challenge).** Let every type have $r\ge 2$ and (CK+), and let $\delta_i$ be the probability that a filter fails in round $i$. Then Ext′ outputs a witness for every opened proof, except with probability

```math
\sum_i(K_i\varepsilon_iN_i+\delta_i)+\sum\omega\delta_0.
```

Sums over $i$ cover the rounds of all types, and sums without an index run over types. In expectation, Ext′ makes at most $`1+\sum K_ra^{*}N_r`$ runs, and $`\mathsf{F}_0`$ at most $`1+K_ra^{*}N_r+K_1\ell N_1`$. So if $W$ is a work factor of collisions of the full $h$ for each $`\mathsf{F}_0`$, Theorem 2 holds for Ext′ with $\sum\omega T/W$ added to its bound, and with

```math
\chi_1=\frac{\omega\ell}{W},\qquad\chi_r=\frac{\omega a^{*}}{W}+\frac{a^{*}+1}{W^{*}}.
```

Here $`W^{*}`$ and the probability $\xi$ of a hit are taken for Ext′, and Dec⁺ replaces Dec in the condition on time.

*Proof.* *Cost.* A tape has at most $`K_ra^{*}`$ growth draws of listed values, and Ext′ reads on only while $H$ would be one. So Lemma 1 bounds its runs.

For $`\mathsf{F}_0`$, we show that, at each last fork point $s$, no run is more likely to be picked there than to be the main run. Fix $n$, a run $H_0$ of value $u$ at $s$, and the tape up to growth draw $n-1$. Let $P$ be the probability that a draw has value $u$ and opens a position outside $`A'_{n-1}`$. We look for growth draw $n$ only if $H$ does this, which has probability $\Pr[s]P$. Independently, that draw is $H_0$ with probability at most $\Pr[H_0\mid s]/P$. The factors $P$ cancel, so $\Pr[H'=H_0]\le\Pr[H=H_0]$ at $s$. A run and a first fork point $s_1$ determine the last one, so nothing is counted twice, and the tape of $s_1$ is independent of $H'$. Hence the comparisons cost no more than in Theorem 1.

*Bad challenges.* For $`i<r`$, keep the table $f$ and the sets $B(s,u)$ from the proof of Theorem 1. In round $r$, let $B(s,u)=\mathrm{Acc}(c,f,[\ell])$ if that has density at most $\varepsilon_r$. Otherwise let it hold the $\rho_r$ whose positions all lie in the last $`A'_n`$ with $`n<a^{*}`$, a set of density at most $`\mathrm{cov}(a^{*}-1)\le\varepsilon_r`$. These sets depend only on $s$, $u$ and the tapes. So the event Bad has the same bound as there.

*Correctness.* Let Off be the event that all values of $H$ are listed, and some $\pi$ disagrees with $f$ in one of its own columns or in more than $\Gamma$ held columns. Given Off, the finder of that type picks a disagreeing run with probability at least $1/\omega$, so $\Pr[\mathrm{Off}]\le\sum\omega\delta_0$. Now let all values be listed, with neither Off nor Bad. Then $\rho_r$ lies in $\mathrm{Acc}(c,f,[\ell])$ but not in $B(s,u)$, so we are in the second case, where the density exceeds $\varepsilon_r$. Ext′ does not stop early, and holds $`a^{*}`$ admissible columns. Their lead is at least $`a^{*}-2\Gamma\ge\Delta`$, so (CK+) applies. ∎

The bound on $\xi$ in Theorem 4 carries over: without its filter, the output of Ext′ depends only on $H$ and on the draws from $s_r(\pi)$ that have the value of $H$ there, label included. Lemma 9, for hidden signers, has an extractor of its own, which Theorem 5 does not cover.

The Reed–Solomon IOP of Appendix A has (CK+) with $\Delta=k$, the dimension of its code. Taking $A=[\ell]$ in the proof of Lemma 8 shows that the rows $\varphi$ encode a witness. Admissible columns that equal $f$'s lie in $`A^{*}`$, where $f$ agrees with $\varphi$, and the Berlekamp–Welch algorithm corrects $n$ errors among $k+2n$ points.

### What it saves

The factor $\ell$ has moved from $`W^{*}`$ to $W$, which helps only if the ledger truncates $h$. At 112 bits in Appendix C, the spend proof has $\ell=2^{16}$, $b_1=16$ and $b_r=20$. [The end-to-end analysis](end-to-end-theorem.md) calls it the cell proof. By Corollary (column knowledge) in Appendix E there, it has (CK+) with $\Delta=698$ and $`a^{*}=861`$ if its circuit is correct. With $K_i=1$, Ext makes at most $`\ell\,2^{-16}Q=Q`$ replays on average, and Ext′ at most $861\cdot 2^{-20}Q$. Those ten bits of time are worth twenty bits of hash.

[We compute](../../code/systems/ledger-theorem-no-oracle/bits.py) the least width of the ledger's hashes at which the bound on *supply integrity*, that no value is created, stays within $1/2$ at $T=2^{\lambda}$. With ideal oracles, the assumptions in Section 7 of the main page and its *level* reading (collision resistance at the birthday level), it falls from 51, 57 and 61 bytes to 48, 54 and 58 at the targets $\lambda=100$, 112 and 120. Spend authority in the format of that section rests on Lemma 9, so for both properties together [the least widths](../../code/systems/end-to-end-theorem/variants.py) stay at 54, 59 and 63 bytes.

The proofs' own Merkle trees gain nothing. The term for their collisions grows by the factor $\omega=11.5$, or seven bits of node width, which 64-byte nodes can spare at these targets.

## 2. Oracles in later rounds

Definition 1 allows one oracle, but many IOPs commit to more as they go. Let message $i\ge 2$ also hold an oracle $f_i$ of $\ell_i$ columns, whose Merkle root is part of $\tau_i$, and let $\rho_r$ name a nonempty set of positions in each oracle. The bad set of round $i$ may depend on $f,f_2,\ldots,f_i$. In (CK), the set $\mathrm{Acc}(c,f,A)$ uses all later oracles in full, and restricts only the positions of $f$ to $A$. The decoder still gets only $c$ and $`f|_A`$.

**Theorem 6 (later oracles).** Under this form of (CK), Theorem 1 holds with one more term $`\delta''_i`$ for each such round. It is the success probability of a finder for collisions of $h$ that makes at most $1+K_i\ell_iN_i$ runs in expectation. So if $W$ is a work factor for these finders, Theorem 2 holds with $\chi_i=\ell_i/W$ in those rounds, and with $T/W$ added for each.

*Proof.* For each fork point of round $i$ and each value, define a table from that point's tape, as in round 1. The finder filters at $s_i(\pi)$, reads until the positions of $f_i$ in $\pi$ are covered, and compares. Lemma 1 gives its cost. A listed value at $s$ fixes the fork points $s_1,\ldots,s_i$ and the values there, and so all tables up to round $i$. Hence the sets $B(s,u)$ still depend only on $s$, $u$ and the tapes. If no column of $\pi$ differs from a table, then $\rho_r$ is accepted on the tables, and the proof ends as before. ∎

We do not know whether IOPs like the FRI low-degree test have (CK) in this form. Attema, Fehr and Resch extract from interactive FRI on Merkle trees by forking in every round, for a range of parameters and in expected quasi-polynomial time.

## 3. Variants of the format

The ledger specified in [the end-to-end analysis](end-to-end-theorem.md), like [the flat ledger](flat-ledger-theorems.md), departs in details from Definitions 2 to 4 and from the signer in Section 5 of the main page, which authorizes a spend with an *approval*, a proof that it knows the spending key. The theorems carry over to the six variants below, at no cost beyond the terms named.

**(a) Names.** In place of a part $x'$ of the instance, a statement holds a $\mu$-bit *name* $G(\text{tag},x')$, which the validator computes and which is never programmed. We must show that $x'$ is fixed before the first challenge. Let each step of a run make at most one new name, and write at most two fields that parse as names. Call the run *clashing* if a new name equals an earlier name or field. Step $j$ clashes with probability below $`3j\,2^{-\mu}`$, so clashes cost at most $2T^22^{-\mu}$ for $T\ge 3$. Let $\mathrm{Out}(H)$ be empty on clashing runs. On any other, each name in an opened proof's first query $q_1$ has one logged preimage, which was asked before $q_1$. So for a listed value the log before $s_1$ fixes $x'$, and Theorems 1 and 2 are otherwise unchanged.

With $Q2^{-256}$ from Lemma 3, names and the order of queries together cost at most $`2.25\,T^22^{-256}`$, which is the charge in Appendix C.

**(b) Aggregates over items.** An *item* $(\mathrm{id},x,\text{stub})$ is what a proof leaves on chain, where the *stub* is its digests. The *long aggregate* in Section 7 of the main page passes the items to its own oracle $G'$, but not their challenges. Theorems 3 and 4 need its extraction error $\kappa$ only in a game with no programming. There we can condition on the whole of $G$, which makes the challenges a fixed function of the items. Names inside items are resolved by the log as in (a), with the fields of queries to $G'$ counted too. So at each query to $G'$ the instance is fixed independently of the answer, which is all that a round-by-round analysis of $\kappa$ uses.

**(c) Chained digests.** The transcript is hashed in a chain, $`c'_1=h(\tau_1)`$ and $`c'_i=h(c'_{i-1},m_i,\nu_i)`$, and the digest $d_i$ is a truncation of $`c'_i`$. Take $K_i+1$ transcripts with one $d_i$. If two share the input of the last call, following their chains back gives a collision of $h$. Otherwise we have $K_i+1$ inputs of $h$ with one truncated output, just as without chaining.

**(d) Links that include the zeros.** Each query $`q_{i+1}`$ holds a *link* from the previous answer, which forces the queries into order. Let the link be the first $\mu$ bits of the whole answer, grinding bits included. An accepted link then starts with known zeros. But all $\mu$ bits are uniform while $q_i$ is unread, so Lemma 3 stands.

**(e) Invalid challenges.** Some strings are not valid challenges, and the verifier rejects them. A set of valid challenges is no denser among all strings than among the valid ones, so (CK) holds with the same errors. The simulator Sim draws valid challenges at the start, and treats an invalid answer as a failed try.

The same works for challenges that only the prover refuses, by a test that reads only the challenges. Zero knowledge, (Z1), is then needed only for the others. The verifier would accept a refused challenge, but Theorem 4 treats every programmed triple $(\mathrm{id},x,d_1)$ alike.

**(f) Randomness and nonces.** For each approval that it is asked for, the signer derives a 64-byte key from its seed, through an oracle. Its masks, its salts and a 32-byte string are outputs of $h$ under that key. To make them uniform we assume that $h$ is a multi-key pseudorandom function with the generic advantage, $2T^22^{-512}+(T2^{-512})^{1/2}$. The first term covers $T$ guesses against up to $T$ keys, and the $T^22^{-513}$ in the security claim of [Bertoni et al.](https://eprint.iacr.org/2023/342) for TurboSHAKE256, the $h$ of Section 7 of the main page. The second is needed because even a random function, once fixed, has output bits that are slightly biased over the keys. The sum is about $2^{-200}$ at $T=2^{112}$, too small to affect our figures.

The nonce $\nu_1$ is that string with a counter, whereas Lemma 7 needs a fresh one at each try, to keep Sim off triples that were already queried. Assume (Z3), that the first digest is unpredictable, for each fixed counter. Draw the grinding bits $g$ of the tries first, and apply (Z3) to the digests queried before this approval. What remains is a repeat among its own tries, which is a collision of the digest function $D_1$ in one run, and costs $`T/W'_1`$ more. Charged as the other collisions in one run are in Appendix C, this term is [below $2^{-16}$](../../code/systems/ledger-theorem-no-oracle/bits.py) for all its parameter sets when the bound reaches $1/2$.

## 4. Slow readers and the short aggregate

Suppose that a run takes $T_0$ steps, of which $n$ are queries to $G$, and that the aggregate's extractor, the *reader*, then goes over all the other steps again. A replay may now cost $2T_0$, which seems to double the product $QT$ in the main term. But the adversary cannot have both many fork points and slow replays, because $n(2T_0-n)\le T_0^2$. It might choose $n$ after seeing its luck in grinding, and the lemma shows that this gains almost nothing.

**Lemma 10 (slow readers).** Let no run sample more than $T_0$ queries, and let a run that samples $n$ cost at most $2T_0-n$. Let each witness cost at most $T_0$ in all, for its decoding and for its share of Brk, the search that turns witnesses into a collision. Then the main term of Theorem 2 may be evaluated at $Q=T=T_0$ and multiplied by $1+(2^b/T_0)^{1/2}$, where $b=\max_ib_i$. The other terms take $T=2T_0$.

*Proof.* Whether draw $j$ is read does not depend on draw $j$, so in Lemma 1 each draw from $s$ is charged the mean cost of a run through $s$. Put $\Lambda_i=K_i(1/W_i+\chi_i)$ and $\Lambda=\max_i2^{-b_i}\Lambda_i$. The replays and decodings then contribute at most the mean of $(2T_0-n)Y$, where $Y$ sums $\Lambda_i$ over the fork points of $H$.

First replace $Y$ by $Y'$, which sums $2^{-b_i}\Lambda_i$ over the sampled queries of $H$. With the IOP's errors, each query contributes $2^{-b_i}(K_i\varepsilon_i+(2T_0-n)\Lambda_i)$. Since $n(2T_0-n)\le T_0^2$, on every run these sum to at most the main term at $Q=T=T_0$.

The difference $Y-Y'$ is the end of a martingale, with mean 0 and variance at most $2^b\Lambda^2T_0$. So the mean of $(2T_0-n)(Y-Y')$ is that of $(T_0-n)(Y-Y')$, which is at most $T_0\Lambda(2^bT_0)^{1/2}$ by Cauchy–Schwarz. The main term is at least $T_0^2\Lambda$, which gives the factor. ∎

The lemma is meant for the *short aggregate*, which is [the short block proof](../short-proofs/short-block-proof.md). Its reader is slow and is shown all the evidence at once, but otherwise fits Definition 3, since only the analysis of its error $\kappa$ rewinds. Theorem S there bounds $\kappa$, given collision resistance and Assumption (row form), on the circuit's correctness and shape. A run costs at most $2T_0-n$ if reading a logged query to $G'$ takes no longer than asking it, and if we neglect verifying and decoding, as that page's figures do. Appendix C of [the end-to-end analysis](end-to-end-theorem.md) gives parameters for this aggregate. The lemma removes at most a factor of 2 from a term that is quadratic in $T_0$. So it saves at most half a bit over charging $QT=2T_0^2$, and comes close to that where $2^b\ll T_0$ and the cost of replays dominates the bound.

## 5. More on the limits

Proposition 1 shows that black-box reductions need long digests. It treats an idealized digest, in a round that a prover with no witness can pass if it sees the challenge first. How much could a stronger assumption save? Suppose that, for every $n$, the probability of finding $K_i+1$ inputs with one digest in $n$ steps is less than twice the generic success bound. For small $K_i$, a reduction to this assumption still needs nearly $2\lambda-b_i$ bits against time $2^{\lambda}$.

**Proposition (doubling the generic bound).** In Proposition 1, put $\varpi=(2^{\sigma_i}-1)^{-1}$ and $\varrho=2^{b_i}/Q^{\prime 2}$. The finder succeeds with probability at most

```math
\frac{n^{K_i+1}\varpi^{K_i}}{(K_i+1)!}\Big(1+\frac{\varrho}{\varpi}\Big)^{K_i+1},
```

where the first factor is the generic bound. If $2Q'=2^{\lambda}$ and the finder doubles that bound at some $n\le 2^{2\sigma_i}$, the digest has $\sigma_i\ge 2\lambda-b_i-\log_2(K_i+1)-3$ bits.

*Proof.* In the terms of the proof of Proposition 1, call a complete run a *repeat* if it shows a new edge at a site with an edge shown earlier. By the argument there for the event Two, at most $n/Q'$ runs can be repeats, each with probability at most $2^{b_i}/Q'$ whatever came before. For some $j\le K_i$, a solution needs $j$ repeats, and $K_i+1-j$ equal strings among the digests of sites and the new evaluations. A union bound over which runs and strings these are, conditioning in time order, gives at most

```math
\sum_j\frac{(n\varrho)^j}{j!}\cdot\frac{n^{K_i+1-j}\varpi^{K_i-j}}{(K_i+1-j)!},
```

and the binomial theorem gives the bound. Doubling needs $(K_i+1)\varrho/\varpi\ge\ln 2$, and $\varrho=2^{b_i+2-2\lambda}$. ∎

**Wide ledger hashes (sketch).** The ledger's own hashes seem to face a similar limit. Suppose that the proofs hide their witnesses, and that a prover knows a collision of the commitment hash, which it uses only inside its witnesses. To learn it, a reduction must see one proof's Merkle tree opened under at least two last challenges.

The prover makes $T/(2t_P)$ honest proofs at cost $t_P$ each, with randomness tied to the history so far. It secretly marks about one of $G$'s answers to their last queries, and releases the first marked proof at time $T$. Seeing that tree opened again takes about $T/(2t_P)$ replays of $T/2$ steps each, or $T^2/(4t_P)$ in all. So a black-box reduction would beat a birthday search only for widths of about $2(2\lambda-\log_2t_P)$ bits or more.

## Lean

In [the Lean development](../../lean/systems/ledger-theorem-no-oracle), `last_fork` proves the error and the counts of Theorem 5 for finite tapes, with an extra error that tends to zero as the tapes grow. Then `last_fork_ledger` proves the ledger bound, with time modeled as $T$ times a count. The reader's error, the work factors and (CK+) are hypotheses. For the Reed–Solomon IOP of Appendix A, `rs_ck_plus` proves (CK+), with a decoder defined as the unique rows that agree with $k$ more of the columns than they disagree with.
