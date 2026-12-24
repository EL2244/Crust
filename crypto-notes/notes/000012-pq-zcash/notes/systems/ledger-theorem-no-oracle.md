# A ledger theorem with no random oracle in any circuit

In [Tachyon](../../01-tachyon.md), Zcash's proposed next protocol, [anyone can aggregate](../../goals.md#r26) the proofs of many payments into one. With hash-based proofs, the usual way to do that is recursion: the aggregator proves that the verifier accepts each of them. But that verifier hashes to get its Fiat–Shamir challenges, so one hash is a random oracle at one level and a circuit at the next. This leaves the random oracle model, which has no succinct arguments for general computations that call the oracle, as [Barbara, Chiesa and Guan](https://eprint.iacr.org/2024/728) show. Can a ledger aggregate proofs and stay inside the model?

It can, if the challenges are derived outside the circuit. Each prover leaves one digest per round on chain, and validators derive the challenges from those digests themselves. The aggregator proves everything else, which involves only a fixed, collision-resistant hash. We show how to extract the witnesses of all the proofs in such a ledger by rewinding. This needs proofs whose witness can be decoded from part of the committed data, like the Ligero-style proof of Appendix A, and an aggregator's proof that can be extracted without rewinding.

For an example shielded ledger, extraction gives *supply integrity*: no value is created. With long keys, zero-knowledge proofs and a hash that is also pseudorandom, it gives *spend authority*: only approved spends pass. That holds even if the adversary corrupts other keys as it goes, provided that signers erase their randomness.

Rewinding has a price. Our reduction takes about the square of the adversary's time, so against time $2^{\lambda}$ the digests need about $4\lambda$ bits, twice the usual length. Validators also do some work for every proof, and there is only one level of aggregation. Section 7 puts numbers on this for a concrete format. At 112 bits, under the assumptions listed there and the weakest of its three readings of collision resistance, the three proofs of a payment leave 649 bytes of digests. We compare this with [the cell design](cell-design.md), one of our experimental ledgers, which builds each transaction from identical units that each spend two notes and create two, and merges its proofs recursively. Apart from its share of the aggregate, our payment uses about a third more bytes on chain than in that design. With both designs' aggregates shared over blocks of 1,024 payments, it takes 57% more.

The proofs replay the adversary from its oracle queries, so they cover classical adversaries. A related ledger has [quantum reductions](../quantum-proofs/quantum-ledger-reductions.md), and [Chapter 12](../../12-quantum-proofs.md) explains what such proofs take.

## 1. The idea

### Splitting the verifier

A hash-based proof starts from an *interactive oracle proof* (IOP). In the IOPs that we use, the prover encodes its witness as a long list of $\ell$ *columns*, and commits to them in a Merkle tree under a fixed hash $h$. It then answers a few random challenges with short messages. The last challenge picks a few positions, and the prover opens the columns there.

Fiat–Shamir computes each challenge by hashing the transcript so far. We do that in two steps: $h$ compresses the transcript to a digest, and a random oracle $G$ turns the statement and the digests into the challenge. The digests, one per round, are the proof's *stub*. The messages, opened columns and Merkle paths are its *body*. The verifier now falls into two halves. One derives the challenges from the stub, and calls only $G$. The other checks the body against the stub and the challenges, and calls only $h$.

Stubs go on chain, where every validator runs the first half. Bodies go to an aggregator, who proves that it knows, for each stub, a body that passes the second half. This proof is the *aggregate*. It may use a random oracle of its own, because no circuit verifies it.

### Getting the witnesses back

The usual extractor for a hash-based proof reads the committed columns from the prover's oracle queries. Our Merkle trees make no such queries. We can extract the bodies from the aggregate, but a body opens too few columns to decode. So we rewind.

Run the adversary once, to the end, and extract all the bodies. This is the *main run*. Now pick one proof, go back to the moment when its first challenge was drawn, and replay everything from there with fresh randomness. The replay may finish a proof from the same first digest. That proof has the same Merkle root, or we hold a collision, and it opens columns of its own. We keep a table of the first column seen at each position, and stop as soon as the table covers the positions that the main run opened. Then we decode from the table.

Why should that give a witness? The table's entries come from the replays alone, so they are independent of this proof's challenges in the main run, and can stand for the columns to which the prover committed. The main run's own columns agree with them, or two paths under one root give a collision. So the main run is an accepting IOP transcript for the table, and the IOP's soundness applies.

Waiting for a fixed number of columns could take forever, since the adversary may refuse to open some. Our stopping rule is cheap on average. Count its cost for each first challenge that the adversary draws, whether or not it goes on to finish that proof. From that moment on, the main run is distributed just like a replay. So the probability that it opens a position still uncovered after $j-1$ replays is the probability that replay $j$ adds a position to the table. At most $\ell$ replays can ever add one, so the challenge costs at most $\ell$ replays on average. An abandoned challenge costs nothing, and one that is rarely used takes many replays, but is paid for just as rarely. [Chiesa, Guan, Wang and Wu](https://eprint.iacr.org/2026/2209) use this table and this count to prove Kilian's protocol sound (their Section 2.2.2).

To extract a witness we also need the table to be big enough when we stop. Take six columns, and suppose that any four are enough to decode. Let the last challenge open one position from $`\{1,2,3\}`$ and one from $`\{4,5,6\}`$. If the replays open $`\{1,4\}`$, then $`\{2,4\}`$, then $`\{3,5\}`$, the table grows along the chain

```math
\emptyset\subset\{1,4\}\subset\{1,2,4\}\subset\{1,2,3,4,5\}.
```

Where we stop depends on the main run's last challenge, but the chain does not. We stop too early only if the main run's positions lie inside the largest set of the chain that is too small. Here that set is $`\{1,2,4\}`$, which catches two of the nine challenges. So stopping early is just one more set of bad challenges, like those that the IOP has in its other rounds.

Every proof in the ledger is treated in this way, from the same main run. No replay calls the extractor, so the costs simply add over the first challenges that the adversary draws. The total depends on its oracle queries, and not on how many proofs the ledger holds.

### The bound

Here is the simplest case of Theorem 2. Let a whole run take time $T$ and make $Q$ oracle queries, counting the validator and the extraction of the bodies. Let the IOPs decode from part of their columns, in the sense of Definition 1. Suppose that any witnesses for the accepted proofs turn a violation of the ledger's security into a collision of $h$, by a search that always takes at most $T$, plus $T$ for each witness and its decoding. Then a violation has probability at most

```math
\kappa+\frac{Q}{2^{\mu}}+Q\max_i2^{-b_i}\Big(\varepsilon_i+\frac{T}{W_i}+\chi_iT\Big)+\sum_i\frac{T}{W_i}+\frac{2T}{W^{*}}.
```

Here $\kappa$ is the probability that the aggregate fails to yield the bodies, and $\mu$ is the length of a value that chains each proof's oracle queries together. The index $i$ runs over the rounds of every type of proof. The *work factors* $W_i$ and $`W^{*}`$ measure the collision resistance of digest $i$ and of $h$: our reductions find a collision with probability at most their expected time divided by the work factor. The number of proofs enters only through $T$, $Q$ and $\kappa$.

The middle term counts challenges. A challenge of round $i$ is usable only if it comes with $b_i$ zero bits, a small proof of work called *grinding*, so $Q$ queries give the adversary $2^{-b_i}Q$ challenges on average. We pay up to three times for each. The challenge may be bad for the IOP, with probability $\varepsilon_i$. Testing whether its digest has a second opening takes at most one replay on average, which costs $T/W_i$. And a first challenge needs at most $\ell$ replays on average, and a decoding, so $`\chi_1=(\ell+1)/W^{*}`$, while $\chi_i=0$ in later rounds.

With $Q=T$, the second and third charges grow as $T^2$. This is the *square loss*. For example, take a 440-bit digest, and assume that $2^{220}$ steps find a collision with probability at most $1/2$. Lemma 4(ii) gives $W_i=2^{220}/\sqrt{2}$. With $b_i=6$ the digest contributes $T^22^{-6}\sqrt{2}/2^{220}$, which reaches $1/2$ at $T=2^{112.25}$. That is why the parameters for 112 bits in Appendix C have digests of up to 55 bytes.

Stronger assumptions on the hash allow shorter digests. Could a better proof do the same? Consider a round in which a prover with no witness could always pass, if it saw the challenge before fixing its message. For an idealized digest in such a round, Section 6 shows that a black-box reduction to the same birthday assumption can save at most 14 bits of digest, at success probability $1/2$.

## 2. Setting

### Hashes and their hardness

$G$ and $G'$ are independent random oracles, one for the provers and one for the aggregate. No relation calls them. The function $`h:\{0,1\}^{*}\to\{0,1\}^{\sigma}`$ is fixed, and $h_n$ is its first $n$ bits. Tuples are encoded injectively, with a tag for each use.

Since $h$ has no key, some program simply prints a collision, and hardness cannot be a statement about all programs. We follow [Rogaway](https://eprint.iacr.org/2006/281): we build explicit programs, called *finders*, from the adversary, and bound its success by theirs.

A *search problem* is a fixed set of strings with a membership test, and has no instance. The problem $\mathsf{C}$ asks for a collision of $h$. A problem has *work factor* $W$ for a finder of expected time $\theta$ if that finder succeeds with probability at most $\theta/W$. Our theorems hold whatever the work factors are. Hardness enters through Lemma 4, which derives a work factor from an assumption about programs with a strict time limit.

### The proofs

Besides its public statement, a proof may have *ports*: values that it shares with the aggregate, and that stay off chain.

**Definition 1 (IOP with one oracle).** An instance $X=(x,y)$ has a statement $x$ and ports $y$. In $r\ge 1$ rounds the prover sends first an oracle $f\in\Sigma^{\ell}$ of $\ell$ columns, and then messages $m_2,\ldots,m_r$ that are read whole. Challenge $\rho_i$ follows message $i$ and is uniform in a finite set. The *prefix* is $`c=(X,\rho_1,m_2,\ldots,\rho_{r-1},m_r)`$. The last challenge names a nonempty set of positions $\mathrm{pos}(\rho_r)\subseteq[\ell]$, and the verifier decides from $c$, $\rho_r$ and the columns of $f$ at those positions. For $A\subseteq[\ell]$, let $\mathrm{Acc}(c,f,A)$ be the set of accepted $\rho_r$ with $\mathrm{pos}(\rho_r)\subseteq A$.

The IOP has *column knowledge* for a relation $R$, with errors $\varepsilon_1,\ldots,\varepsilon_r\ge 0$, if there are *bad sets* $B_i(X,f,\rho_1,m_2,\ldots,m_i)$ of density at most $\varepsilon_i$ for $`i<r`$, and an algorithm Dec, such that the following holds for all $c$ and $f$ with no $\rho_i\in B_i$.

- **(CK)** For every $A$, if $\mathrm{Acc}(c,f,A)$ has density above $\varepsilon_r$, then $`(X,\mathrm{Dec}(c,f|_A))\in R`$.

In words: unless an earlier challenge was bad, any set of columns that answers more than an $\varepsilon_r$ fraction of the last challenges is enough to decode a witness. This is round-by-round knowledge soundness, with a decoder that sees only part of the oracle and bad sets that do not depend on which part. The relation $R$ may evaluate $h$.

Appendix A proves column knowledge for a Reed–Solomon IOP. For IOPs of the form used in Section 7, Theorem 2 of [the page on polynomial multipliers](../short-proofs/reed-solomon-polynomial-multipliers.md) reduces it to bounds on rounds 2 and 3.

**Definition 2 (compiled proof).** Fix grinding lengths $b_i$, a length $\mu$, and *digest functions* $D_i$ with $\sigma_i$ output bits, such as $`h_{\sigma_i}`$. Let $rt$ be the root of a Merkle tree under $h$ over the salted columns. With nonces $\nu_i$, the transcripts and their digests are

```math
\tau_1=(y,rt,\nu_1),\qquad\tau_i=(\tau_{i-1},m_i,\nu_i),\qquad d_i=D_i(\tau_i).
```

The oracle query of round $i$ and its answer are

```math
q_i=(\mathrm{id},i,x,d_1,\ldots,d_i,lk_{i-1}),\qquad G(q_i)=(g_i,lk_i,\rho_i).
```

The string $g_i$ has $b_i$ bits, and the prover changes $\nu_i$ until $g_i=0$, up to a cap on its tries. The *link* $lk_i$ has $\mu$ bits, and $lk_0$ is empty. Since each query contains the link from the answer before it, the queries have to be asked in order (Lemma 3).

- The *stub* is $(d_1,\ldots,d_r)$. The *body* is $\tau_r$ and the opened columns, with their salts and paths.
- $\mathrm{Derive}^G(\mathrm{id},x,\text{stub})$ asks $q_1,\ldots,q_r$ in order, rejects unless every $g_i=0$, and returns the *record* $(\mathrm{id},x,\text{stub},\rho_1,\ldots,\rho_r)$.
- $\mathrm{Check}(\text{record},\text{body})$ tests the digests and the paths, and runs the IOP verifier. It does not call $G$.

A ledger has finitely many *types* of proof, each with its own IOP and lengths, though all share $\mu$. The string id names the type, its parameters and the ledger. A *kind* is a type together with one of its rounds. Our subscripts show only the round, and a sum or maximum over $i$ runs over all kinds. The shape of each Merkle tree is fixed, so two valid paths to different columns, at one position under one root, give a collision of $h$.

**Definition 3 (aggregate argument).** The relation $R'$ holds for a list of records and a list of bodies if each record passes Check with its body, and a predicate Tie of the statements and ports holds. An aggregate argument has a verifier $V'$ that calls $G'$. It also has a deterministic extractor, the *reader*, which is given the log of queries to $G'$, a list of records and a proof. For a program that outputs lists of records with proofs, the *error* $\kappa$ is the probability that the reader returns no witness of $R'$ for some list whose proof is accepted.

So the reader works in a straight line, without rewinding. Simply sending the bodies gives $\kappa=0$. The intended case is the BCS transform of [Ben-Sasson, Chiesa and Spooner](https://eprint.iacr.org/2016/116), with Merkle trees and challenges both from $G'$, applied to an IOP with straight-line round-by-round knowledge.

### Runs and replays

We rewind the whole experiment as one program, including the honest parties and the oracles.

**Definition 4 (main line).** A *main line* M is a probabilistic program that contains all parties and keeps $G$ and $G'$ as tables. At a new query to $G$, it first decides whether to *sample* the answer, drawing $g$ and then $(lk,\rho)$ uniformly, or to *program* any answer. It samples at most $Q$ queries. Its runs are the paths of a finite probability tree.

A run $H$ ends with a set $\mathrm{Out}(H)$ of *opened proofs* $\pi=(\text{record},\text{body},\beta)$. Each passes Check, its record is the output of Derive, and its queries were sampled in the order $q_1,\ldots,q_r$. No two have the same first query. Depending on the type, the *label* $\beta$ is either always empty or always a preimage under $h$ of a fixed port.

Programming and labels serve only for spend authority (Theorem 4), and can be ignored until then.

A *fork point* is a node $s$ of the tree at which $g=0$ has just been drawn and $(lk,\rho)$ comes next. It is the moment just before a usable challenge appears. Let $N_i$ be the expected number of fork points of kind $i$ on a run. A *draw* from $s$ is a random run through $s$.

The query at $s$ holds a digest, and a run through $s$ may go on to open it. If some $\pi\in\mathrm{Out}(H)$ has its $i$-th query at $s$, we write $s=s_i(\pi)$ and say that $H$ has *value* $(\tau_i,\beta)$ at $s$. Otherwise its value there is $\bot$.

Two different values at one fork point, other than $\bot$, give a collision. More generally we can tolerate $K_i\ge 1$ values, and rely on the hardness of finding $K_i+1$, which allows shorter digests. On a first reading, take $K_i=1$. The problem $`\mathsf{S}_i`$ asks for $K_i+1$ inputs of $D_i$ with one output, or for a collision of $h$. Any $K_i+1$ such values at $s$ solve it: all their $\tau_i$ hash to $d_i$, and two labels with the same $\tau_i$ collide under $h$.

Finally, $T=2^{\lambda}$ bounds the time of one run. This includes keeping the oracle tables, the randomness used so far and a clock, and storing and testing one value with its columns. A random choice may have any finite range, and memory is not counted. We use one property of the machine, which is true of a RAM that takes fresh memory: a program can be started again, on randomness that begins with a stored string, at the cost of its running time. So we make a draw by replaying M from the start, with the stored randomness up to $s$, and it costs at most $T$.

## 3. Extracting every witness

### The extractor

It helps to imagine that all the replays were made in advance. Attach to every fork point $s$ of the tree a *tape* $H_1^s,H_2^s,\ldots$ of independent draws from $s$, whether or not the main run $H$ goes through $s$. The tapes are independent of each other and of $H$, and a program pays only for the draws that it reads. Write $\Pr[s]$ for the probability that $H$ goes through $s$, so that $N_i=\sum_s\Pr[s]$ over the fork points of kind $i$.

For $s$ of kind $i$, call the first $K_i$ distinct values on its tape, other than $\bot$, *listed*. These are the openings that we will hold the adversary to. To test a value $u$, $\mathrm{Filter}(s,u)$ reads the tape until $u$ appears, when it *passes*, or $K_i$ other such values have appeared, when it *fails*. If $u\ne\bot$ is the value of a run, the filter passes exactly when $u$ is listed, and a failure solves $`\mathsf{S}_i`$.

**The finder $`\mathsf{F}_i`$** runs M once, and filters the value at $s_i(\pi)$ of each opened proof $\pi$ of its type. Let $\delta_i$ be the probability that one of these filters fails.

A fork point $s$ of round 1 and a value $u$ also define a *table* $`f_{s,u}`$. Its entry $`f_{s,u}(p)`$ is the column at $p$ in the first draw of value $u$ that opens $p$, or a fixed symbol if there is no such draw. Let $A_j$ be the set of positions opened by the draws of value $u$ among the first $j$. These sets form the *chain* $\emptyset=A_0\subseteq A_1\subseteq\cdots$ of $(s,u)$.

**The extractor Ext** runs M once. Then it does the following for each $\pi\in\mathrm{Out}(H)$, with first fork point $s=s_1(\pi)$, value $u$ there, prefix $c$ and last challenge $\rho_r$.

1. Run $\mathrm{Filter}(s,u)$, and give up on $\pi$ if it fails.
2. Read on to the first $j$ with $\mathrm{pos}(\rho_r)\subseteq A_j$.
3. If a column of $\pi$ differs from $`f_{s,u}`$, output the collision given by the two Merkle paths.
4. Otherwise set $`w_{\pi}=\mathrm{Dec}(c,f_{s,u}|_{A_j})`$.

Both programs keep reading only while the main run shows something that the tape has not yet shown. The count from Section 1 bounds the cost of any such program.

**Lemma 1 (exchange).** Let New be a predicate of a finite sequence of draws from $s$ and a run through $s$. Suppose that every tape has at most $n$ indices $j$ with $`\mathrm{New}(H_{<j}^s,H_j^s)`$. A program that reads draw $j$ only if $H$ goes through $s$ and $`\mathrm{New}(H_{<j}^s,H)`$ holds reads at most $n\Pr[s]$ draws in expectation.

*Proof.* Given that $H$ goes through $s$, the runs $H$ and $H_j^s$ have the same distribution, and both are independent of $`H_{<j}^s`$. So we may exchange them, and draw $j$ is read with probability at most $`\Pr[s]\Pr[\mathrm{New}(H_{<j}^s,H_j^s)]`$. Summed over $j$, the second factor is the expected number of new draws, which is at most $n$. ∎

**Theorem 1 (all witnesses).** Let every type have column knowledge, here and in Theorems 2 to 4. Except with probability $\sum_i(K_i\varepsilon_iN_i+\delta_i)$, summed over all kinds, Ext outputs either a collision of $h$ or a witness $`w_{\pi}`$ for the instance $(x,y)$ of every $\pi\in\mathrm{Out}(H)$. In expectation, $`\mathsf{F}_i`$ makes at most $1+K_iN_i$ runs of M, and Ext makes at most $1+\sum K_1\ell N_1$ runs and $\sum N_1$ calls of Dec, with these sums taken over types.

*Proof.* *Cost.* For $`\mathsf{F}_i`$, call a run new if its value is not $\bot$ and has not been seen, and fewer than $K_i$ values have been seen. A tape has at most $K_i$ new draws. For Ext, call a run new also if its value $u$ is already listed and it opens a position outside the current set of $u$. Each new draw increases the total size of the sets of the listed values, which is at most $K_1\ell$. Both programs read a draw only while $H$ is new. Apply Lemma 1 and sum over $s$. In particular, every reading stops with probability 1. Each $\pi$ has its own $s_1(\pi)$, which bounds the calls of Dec.

*Candidates.* Fix all the tapes. A *candidate* is a fork point $s$, of round $i$ say, with a value $u=(\tau_i,\beta)$ listed there. We give each candidate a set $B(s,u)$ of bad challenges, without looking at the main run.

Some run through $s$ has an opened proof of value $u$, with its queries in order, so $`q_1,\ldots,q_{i-1}`$ were answered before $s$. The query at $s$ determines $q_1$, whose answer determines $q_2$, and so on. Hence $s$ determines the first fork point $s_1$ and the challenges $`\rho_1,\ldots,\rho_{i-1}`$. The value $u$ determines the ports, the messages and the round-1 value $u_1=(\tau_1,\beta)$. Take the table $`f=f_{s_1,u_1}`$ as the IOP's oracle.

For $`i<r`$, let $B(s,u)$ be the IOP's bad set $B_i(X,f,\rho_1,\ldots,m_i)$. For $i=r$, let $A^{\circ}$ be the largest set in the chain of $(s_1,u_1)$ for which $\mathrm{Acc}(c,f,A^{\circ})$ has density at most $\varepsilon_r$. It exists, because the empty set $A_0$ qualifies. Let $B(s,u)=\mathrm{Acc}(c,f,A^{\circ})$.

*Bad challenges.* Let Bad be the event that, at some fork point $s$ on $H$, the challenge lies in $B(s,u)$ for a listed $u$. There are at most $K_i$ such sets at $s$. They depend only on $s$ and the tapes, and the challenge is uniform given that $H$ reaches $s$. So

```math
\Pr[\mathrm{Bad}]\le\sum_s\Pr[s]K_i\varepsilon_i=\sum_iK_i\varepsilon_iN_i.
```

*Correctness.* With probability $\delta_i$, some opened proof of $H$ has an unlisted value at kind $i$. Suppose that all their values are listed and that Bad does not occur, and take any $\pi\in\mathrm{Out}(H)$. Values contain the root $rt$, so a column of $\pi$ that differs from the table gives two valid paths under one root, and hence a collision.

If no column differs, then $\rho_r\in\mathrm{Acc}(c,f,A_j)$. But $\rho_r$ is not bad, so $\rho_r\notin\mathrm{Acc}(c,f,A^{\circ})$. Since Acc grows with its set, $A_j\nsubseteq A^{\circ}$. In a chain, this makes $A_j$ strictly larger than $A^{\circ}$, so $\mathrm{Acc}(c,f,A_j)$ has density above $\varepsilon_r$. No earlier challenge is bad for $(c,f)$, and (CK) says that $`w_{\pi}`$ is a witness. ∎

The theorem needs no cap on the number of proofs. Types that never occur in $\mathrm{Out}(H)$ have no values, and drop out of the sums. The extraction is not adaptive: the witnesses come after the run has ended, so nothing in M can wait for one.

### Counting and ordering the queries

Theorem 1 counts fork points, and we would rather count queries. All the kinds draw on the same $Q$ queries, so a sum over kinds becomes a maximum.

**Lemma 2 (query budget).** For any numbers $\Lambda_i\ge 0$, $\sum_i\Lambda_iN_i\le Q\max_i2^{-b_i}\Lambda_i$.

*Proof.* A sampled query has at most one kind, and becomes a fork point with probability $2^{-b_i}$ whatever came before. So $2^{b_i}N_i$ is the expected number of sampled queries of kind $i$, and these numbers sum to at most $Q$. ∎

Theorem 1 also needs each proof's challenges to be drawn in order. The links see to that.

**Lemma 3 (order).** Call a triple $(\mathrm{id},x,d_1)$ *untouched* in a run if no query that contains it is programmed. Except with probability $Q2^{-\mu}$, whenever Derive accepts a stub with an untouched triple, its queries were sampled in order.

*Proof.* Draw a uniform table $\tilde{G}$ first, and let sampling read from it. For an untouched triple, $\tilde{G}$ determines the queries of Derive. If the order fails, some $q_i$ was asked while $`q_{i-1}`$ was still unread. Fix the view at the moment when the $j$-th sampled query is asked. That query names $x,d_1,\ldots,d_i$ and a link $lk$. Reveal $\tilde{G}$ at $`q_1,\ldots,q_{i-2}`$, which determines $`q_{i-1}`$. If $`q_{i-1}`$ is unread, then $`lk_{i-1}`$ is uniform, and equals $lk$ with probability $2^{-\mu}$. Sum over $j$. ∎

### Where work factors come from

Our finders are bounded in expected time, while claims about hash functions are made for a strict number of steps. Such a claim may give a *success bound* $\psi(n)$ for every number $n$ of steps. Or it may give only a *level* $L$, meaning that $L$ steps succeed with probability at most $1/2$. The *birthday level* of a $\sigma$-bit digest is $2^{\sigma/2}$. Either claim gives a work factor.

**Lemma 4 (expected to strict time).** Let $\mathsf{F}$ solve a search problem with probability $\delta>0$ in expected time $\theta$, its membership test included, and let it always take at least one step. Let $\mathsf{F}[n]$ repeat $\mathsf{F}$ with fresh randomness until it succeeds, stopping after $n$ steps at most.

- (i) If $\mathsf{F}[n]$ succeeds with probability at most $\psi(n)$ for all $n$, then $`W=\sum_{n\ge 0}\max(0,1-\psi(n))`$ is a work factor.
- (ii) Consider the $L$-step program that draws $n$ uniformly from $0,\ldots,L$, and runs $\mathsf{F}[n]$ and then $\mathsf{F}[L-n]$. If it succeeds with probability at most $1/2$, then $W=L/\sqrt{2}$ is a work factor.

*Proof.* Repeat $\mathsf{F}$ with no time limit. Repetition $j$ is run with probability $(1-\delta)^{j-1}$, independently of its own time, so the total time has mean $\theta/\delta$. This mean is also $`\sum_{n\ge 0}\eta_n`$, where $\eta_n$ is the probability that $\mathsf{F}[n]$ fails. That gives (i).

In (ii), the program fails with probability at least $1/2$, and this probability is the mean of $`\eta_n\eta_{L-n}`$. One factor falls with $n$ and the other rises, so by Chebyshev's sum inequality it is at most the square of the mean of $\eta_0,\ldots,\eta_L$. Hence $\sum_n\eta_n\ge L/\sqrt{2}$. ∎

So an adversary that beats the bounds below yields an explicit program, with a strict time limit, that beats the assumed level or success bound.

The lemma needs independent repetitions, and so a hash with no key. For a random function drawn once there is a direct argument. Let $W$ be the mean time to find a collision by fresh queries, which is the best that any program can do. Run $\mathsf{F}$, and turn to fresh queries if it fails. A head start never hurts, so $W\le\theta+(1-\delta)W$, and $W$ is a work factor there too. [Jaeger and Tessaro](https://eprint.iacr.org/2020/1213), who study hardness against expected time, prove a bound of this order for random oracles, and show that it is tight.

## 4. The ledger theorem

We now put the extractor into a ledger. The rules of the ledger are left open, so that one theorem serves for many ledgers and many properties.

**Definition 5 (ledger game).** An adversary runs all provers, aggregators and block producers, interacts with honest parties, and outputs a ledger and some claims. A block lists items $(\mathrm{id},x,\text{stub})$, and aggregate proofs that partition them, with items related by Tie in the same part. The validator runs Derive on every stub and $V'$ on the records. It also checks the ledger's own rules, outside any circuit, and these make the triples $(\mathrm{id},x,d_1)$ distinct.

The main line runs the game, the validator and the reader. A run is *open* if the reader succeeds on all blocks and the queries are in order, as in Lemma 3. A rule of the game *selects* some proofs with untouched triples, and gives them labels. $\mathrm{Out}(H)$ is this selection if $H$ is accepted and open, and is empty otherwise.

The theorem bounds any event that witnesses would turn into a break. Let $`\mathsf{C}^{*}`$ ask for a collision of $h$ truncated to some fixed width; at full width it is $\mathsf{C}$. An event Win of accepted runs is *witnessed* outside an event Short if some algorithm Brk has the following property. On every open run $H$ in Win and not in Short, and for every choice $w$ of witnesses for $\mathrm{Out}(H)$, either $\mathrm{Brk}(H,w)$ solves $`\mathsf{C}^{*}`$, or $w$ guesses a secret that the game names, such as an honest spending key. We call the second case a *hit*.

The event Short lets some strings escape the square loss. Witnesses are known only after time about $QT$, so strings that we compare on witnesses need about $4\lambda$ bits. Bodies are known after one run, at time $T$. Strings compared only there need about $2\lambda$ bits, and their collisions go into Short. A port can then tie a wide string in a witness to a short one on chain.

**Theorem 2 (ledger).** Let Win be witnessed outside Short. On every input, let Brk take time at most $T$ plus a share for each witness, and let that share and one call of Dec together take at most $T$. Let $W_i$ be a work factor of $`\mathsf{S}_i`$ for $`\mathsf{F}_i`$, and $`W^{*}`$ a work factor of $`\mathsf{C}^{*}`$ for Ext followed by Brk. Let $\xi$ be the probability that the witnesses of Ext hit, and $\kappa$ the aggregate's error for M. Put $`\chi_i=(\ell+1)/W^{*}`$ in first rounds and $\chi_i=0$ otherwise. Then

```math
\Pr[\mathrm{Win}]\le\kappa+\frac{Q}{2^{\mu}}+\Pr[\mathrm{Short}]+\xi+Q\max_i\frac{K_i}{2^{b_i}}\Big(\varepsilon_i+\frac{T}{W_i}+\chi_iT\Big)+\sum_i\frac{T}{W_i}+\frac{2T}{W^{*}}.
```

*Proof.* By Definition 3 and Lemma 3, a run is accepted but not open with probability at most $\kappa+Q2^{-\mu}$. The sets $\mathrm{Out}(H)$ meet Definition 4, so Theorem 1 applies. On an open run in Win, outside Short and outside the exception of Theorem 1, either Ext followed by Brk solves $`\mathsf{C}^{*}`$ or there is a hit. That program has expected time at most $T(2+\sum K_1(\ell+1)N_1)$, and dividing by $`W^{*}`$ bounds its success. In the same way $\delta_i\le T(1+K_iN_i)/W_i$. Collect the terms in $N_i$ and apply Lemma 2. ∎

If the number of proofs is capped, there is another way to pay for the digests. Replay just once, from a proof picked at random. This finder succeeds less often, but it takes only two runs.

**Lemma 5 (one replay).** Let every $K_i=1$, and let no run have more than $n_i$ opened proofs of the type of kind $i$. Consider the finder that runs M, picks one of $n_i$ indices of these proofs uniformly, draws once from that proof's $s_i$, and compares the two values there. It takes at most $2T$ steps. Let $`\delta'_i`$ be its probability of success. Then

```math
\sum_i\delta_i\le\Big(Q\sum_i2^{-b_i}n_i\delta'_i\Big)^{1/2},
```

and this bound can replace the terms in $W_i$ in Theorem 2.

*Proof.* At a fork point $s$, let each value $u\ne\bot$ have probability $P_u$, and let $P$ be their sum. Given that $H$ goes through $s$, a filter fails there with probability $\upsilon_s=\sum_uP_u(1-P_u/P)\le P$. Two draws have different values other than $\bot$ with probability $P\upsilon_s\ge\upsilon_s^2$. Since $\delta_i\le\sum_s\Pr[s]\upsilon_s$, Cauchy–Schwarz gives $`n_i\delta'_i\ge\sum_s\Pr[s]\upsilon_s^2\ge\delta_i^2/N_i`$. Apply it again over kinds, with $\sum_i2^{b_i}N_i\le Q$. ∎

This pays off when the cap is well below $T$, under a stronger assumption than a level. If collisions obey the generic success bound even at time $2T$, then $`\delta'_i`$ is of order $T^22^{-\sigma_i}$, and digests of about $3\lambda+\log_2n_i$ bits suffice in place of $4\lambda$.

[A supplement](ledger-theorem-extractor.md) extends Theorem 2 to IOPs with oracles in later rounds, and to readers that take as long as the rest of the run. Under a second decoding property, (CK+), it also gets all the witnesses by forking at the last challenge. That helps only if the relations truncate $h$. Theorem 4 of [the end-to-end analysis](end-to-end-theorem.md) is a variant for violations that involve at most two witnesses.

## 5. An example ledger

Here is a small ledger in the style of Zerocash, with every key, commitment and nullifier made from $h$. We use it to prove supply integrity and spend authority, and do not model privacy, liveness, the rule that limits issuance or what a signer is shown. Superscripts on $h$ are tags.

- A spending key is $`sk\in\{0,1\}^{2\sigma}`$, and its digest is $ak=h^1(sk)$.
- A note is $o=(ak,nk,v,rc,\iota)$. It has a nullifier key $nk$, an integer amount $`0\le v<2^{64}`$, commitment randomness $rc$, and a leaf index $\iota$ with one bit for each level of the note tree. Its commitment is $cm(o)=h^2(h^3(ak,nk),v,rc)$.
- With $\alpha(o)=h^4(nk,cm(o),\iota)$, the note's *wide nullifier* is $y(o)=h^5(ak,\alpha(o))$. Its *nullifier*, which is published when it is spent, is $`nf(o)=h_{\sigma'}^6(y(o))`$. Of these hashes, only this one is truncated, to $\sigma'$ bits.

The validator keeps an append-only list of leaves, a set of published nullifiers and an integer *pool balance*. The list and the set start empty, and the balance starts at 0. The leaves form the note tree, a Merkle tree of fixed depth with nodes under $h^7$ and empty leaf $h^8()$. The validator stores its root at the start and after each block.

A transaction is

```math
tx=(rt^{*},nf_1,\ldots,nf_I,cm_1,\ldots,cm_O,v^{*},\text{memo}),
```

with $I$, $O$ and $`v^{*}`$ bounded. It spends $I$ notes from under the root $`rt^{*}`$, creates $O$ notes, and takes the integer amount $`v^{*}`$ out of the pool. A negative $`v^{*}`$ is issuance, and the theorems hold whatever amounts are issued. The transaction has $1+I$ proofs.

- The *spend proof* shows that the notes exist and the amounts balance. Its statement is $tx$, and it has no port. The witness holds input notes $o_i$ with $nf_i=nf(o_i)$, paths from $cm(o_i)$ to $`rt^{*}`$ along $\iota_i$, and preimages $`(\cdot,v'_j,\cdot)`$ of the $cm_j$ under $h^2$. Ranges are checked, and $`\sum v_i=\sum v'_j+v^{*}`$ over the integers.
- The *approval proof* for input $i$, or just approval $i$, serves as the owner's signature. Its statement is $(tx,i)$, and it has a port $y$. The witness is $(sk,\alpha)$ with $y=h^5(h^1(sk),\alpha)$.

The predicate Tie says that $`nf_i=h_{\sigma'}^6(y)`$ for the port $y$ of approval $i$. So the wide nullifier doubles as the approval's *blinded key*, a hash of the key's digest with a value from the note. It stays off chain, and the aggregate ties it to the short nullifier.

The validator takes transactions one at a time. It checks that exactly these $1+I$ items are present, that $`rt^{*}`$ is an earlier root, that $tx$ is new, that the nullifiers are new and distinct, and that the tree has room. It then adds the nullifiers to its set, appends the $cm_j$ as leaves, and subtracts $`v^{*}`$ from the pool balance.

### Supply integrity and double spending

Amounts are hidden in commitments, so we let the adversary open some to show that it has created value. It *claims* notes $o$ with distinct indices, such that $cm(o)$ is the leaf at $\iota$ and $nf(o)$ is unpublished. Sup is the event that the ledger is accepted and the claimed amounts sum to more than the pool balance. With no claims, this means that the balance is negative. A prefix of a ledger is a ledger, so here and for spend authority the adversary may stop at any violation that it can name.

The game selects all spend proofs, and programs none. Given their witnesses, the rest is bookkeeping.

**Lemma 6 (the pool covers the claims).** Take an accepted, open run and any witnesses for its spend proofs. Suppose that no two calls of $h$ made by the validator, the claims and the witnesses collide on all $\sigma$ bits. Then:

- (a) every input $o$ has $cm(o)$ equal to the leaf at its index;
- (b) its amount is the $v'$ in the witness that made that leaf;
- (c) no index is an input twice;
- (d) a claimed index is not an input, and its claimed amount is the one that its leaf was made with.

So Sup fails.

*Proof.* With no collisions, equal outputs of $h$ mean equal tags and equal inputs.

(a) The top calls of the input's path and of the validator's tree both give $`rt^{*}`$. So they have the same children, and the child chosen by $\iota$ is the validator's node. Descend in this way. At the bottom, $cm(o)$ is the entry at $\iota$, which is not the empty leaf because the tags differ. Leaves never change afterward.

(b) Both witnesses call $h^2$ with this leaf as the output.

(c) Two inputs at $\iota$ agree in the inputs of $h^2$ and $h^3$. So they are the same note, with the same nullifier, and the validator refuses the second.

(d) By the same steps, an input at a claimed index would be the claimed note, and its nullifier would be published. The amount is as in (b).

By the balance equations, the pool balance is the total amount of the leaves that are not inputs, and this covers the claims. ∎

The length of the nullifier played no part here. All that supply integrity needs is that one note always has the same one.

**Theorem 3 (supply integrity).** Sup is witnessed, with $`\mathsf{C}^{*}=\mathsf{C}`$, Short empty and $\xi=0$. So Theorem 2 bounds its probability over the kinds of the spend proofs alone, even if the adversary holds every key.

*Proof.* Brk looks among the calls of $h$ for two different inputs with equal outputs. On Sup, Lemma 6 says that they exist. ∎

### Spend authority

An approval proves knowledge of a preimage of $ak$. A key is twice as long as its digest, so on average $2^{\sigma}$ keys share each digest. If the honest approvals are zero knowledge, the adversary cannot tell which of them the owner holds. The key that we extract from a forged approval is then almost never the owner's, and the two keys together are a collision.

Corruption complicates this. The victim's key stays secret in the main run, but a replay may ask for it. This is what labels are for. We label a forged approval with its victim, and do so only in runs where the victim's key is never revealed. A table is built from draws with the same label, so none of its columns comes from a run that reveals the key.

**The game.** The challenger first draws uniform keys $sk_1,\ldots,sk_U$ and publishes their digests $ak_j$. The adversary may then make two kinds of request, at any time.

- $\mathrm{Approve}(j,tx,i,o)$ requires $ak(o)=ak_j$. It logs $(tx,i,o)$ and returns, atomically, the stub and body of an approval for $(tx,i)$ with witness $(sk_j,\alpha(o))$. Its randomness is fresh, and is then erased.
- $\mathrm{Reveal}(j)$ returns $sk_j$.

Theft is the event Thf that the ledger is accepted, and the adversary names $j$, $o$, $i$ and a transaction $tx$ in it such that $ak(o)=ak_j$ and $nf_i=nf(o)$, although $j$ was never revealed and $(tx,i,o)$ was not logged. If neither Sup nor Thf can happen, a note stays backed by the pool until its owner approves its use.

**Simulating approvals.** The Merkle leaves of an approval are $h(\text{salt},\text{column})$, and each grinding try in the first round draws a fresh uniform nonce $\nu_1$. The salts and the later nonces are independent of each other and of all other randomness, with fixed distributions that do not depend on the witness. Let there be at most $n_A$ honest approvals, and $`n'_A`$ such tries in all. We assume the following, for the explicit programs of time $T$ that our proof builds.

- **(Z1)** The IOP has a simulator that, given $X$ and any challenges $\rho_1,\ldots,\rho_r$, outputs $m_2,\ldots,m_r$ and the opened columns with exactly the honest distribution. Appendix A gives an example.
- **(Z2)** A list of $n_A\ell$ leaves, each on a chosen column and a fresh secret salt, can be told from uniform strings with advantage at most $\gamma$. A column may be chosen after the earlier leaves are seen.
- **(Z3)** The digest $D_1(y,rt,\nu_1)$ falls in a set listed before $\nu_1$ is drawn with probability at most $\gamma_1$.

The last two ask the hash to be pseudorandom. Their generic values are $\gamma_1=n2^{-\sigma_1}+T2^{-|\nu_1|}$, for a set of $n\le T$ strings, and $\gamma=n_A\ell T2^{-|\text{salt}|}$. We take $\gamma$ no lower than $(n_A\ell2^{-|\text{salt}|})^{1/2}$, since even a random function, once fixed, has output bits that are slightly biased over the salts.

The simulator $\mathrm{Sim}(X)$ draws the challenges first, runs (Z1), and makes the unopened leaves uniform. Then it grinds as the prover does. It programs each new query with uniform $g$ and $lk$, and with the challenge $\rho_i$ if $g=0$, or else a fresh uniform one. It stops the run if the triple $(\mathrm{id},x,d_1)$ of a first-round try already occurs in the oracle's table.

**Lemma 7 (simulation).** Consider an event that is decided, within the run's time $T$, from the other parties' views, the keys, the logs and the oracle tables, without knowing which answers were programmed. Replacing the honest prover by Sim changes its probability by at most $`\zeta=n'_A\gamma_1+\gamma`$.

*Proof.* First let the honest prover draw the challenges in advance, and program and stop as Sim does. Until a stop, each of its queries is new or repeats one of its own failed tries, so the distribution is unchanged. By (Z3), each first-round try stops the run with probability at most $\gamma_1$. The opened positions are now known before the salts are drawn, and the salt of an unopened leaf is used only once, so (Z2) makes these leaves uniform. The witness then affects only the IOP verifier's view, which (Z1) simulates. These reductions hold all the keys, so they can answer Reveal. ∎

**Theorem 4 (spend authority under adaptive corruption).** Assume (Z1) to (Z3). Then $\Pr[\mathrm{Thf}]$ is at most $\zeta$ plus the bound of Theorem 2 over the kinds of the approvals alone, with $`\mathsf{C}^{*}=\mathsf{C}`$ and

```math
\xi\le U2^{-\sigma},\qquad\Pr[\mathrm{Short}]\le\frac{T}{W'}+\frac{T}{W'_1}+U^22^{-2\sigma}.
```

Here $W'$ and $`W'_1`$ are work factors of collisions of $`h_{\sigma'}`$ and of $D_1$, for a finder that makes one run, and $\kappa$ is the aggregate's error in the real game. Taken over all kinds, the same bound covers the event that Thf or Sup occurs.

*Proof.* We pay $\kappa$ first, in the real game. Whether the event occurs and the reader succeeds is decided from the view and the logs. So Lemma 7 takes us to the simulated game, where we apply Theorem 2 without $\kappa$.

*The main run.* On an open run in Thf, let $\pi$ be approval $i$ of $tx$, and let $y'$ be its port. Three cases need no witness.

- Two of the digests $ak$ are equal. Then their keys are equal, or collide under $h$.
- The port $y'$ is not $y(o)$. By Tie, the two collide under $`h_{\sigma'}^6`$.
- The port is $y(o)$, but the triple of $\pi$ was programmed. Then that triple comes from a try for some logged request $(tx,i,o_0)$, and $o_0\ne o$. Either the two transcripts $\tau_1$ collide under $D_1$, or $y(o_0)=y'=y(o)$, which gives a collision under $h^5$, $h^4$ or $h^2$.

Brk outputs the collisions of $h$, and the other outcomes make up Short.

*The witness.* On any other run in Thf, select $\pi$ with the label $(ak_j,\alpha(o))$, which is a preimage of its port. On the remaining runs select nothing or, for the joint bound, the spend proofs. A witness $(sk',\alpha')$ for $\pi$ either collides with the label under $h^5$, or has $h^1(sk')=ak_j$. In the second case, $sk'\ne sk_j$ is a collision and $sk'=sk_j$ is a hit.

*Hits.* Fix $j$ and the other keys. Whether Ext gives up depends on draws of other values, which may reveal $j$. So consider $\mathrm{Ext}^{\circ}$, which is Ext without giving up, and which returns any witness that Ext returns. Its output is a function of $H$ and of independent draws conditioned on having the value of $H$. If $H$ selects a theft from $j$, all these runs carry $ak_j$ in their label. The digests are distinct, so each of these runs is a theft from $j$ too. None reveals $j$, and they read $sk_j$ only to compute $ak_j$.

Hence the probability $\Xi(ak_j,sk')$ that $H$ selects a theft from $j$ and the output holds the key $sk'$ depends on $sk_j$ only through $ak_j$. For each of the $2^{\sigma}$ digests, these probabilities sum over $sk'$ to at most 1. So a hit at $j$ has probability at most

```math
2^{-2\sigma}\sum_{sk}\Xi(h^1(sk),sk)\le 2^{-2\sigma}2^{\sigma}.
```

Sum over $j$. ∎

The proof uses no spend witness, and does not assume that $h^1$ is one-way. The replays call only the simulator, so their many approvals count against no signing budget. Appendix B treats approvals whose key is identified only by a spend witness.

Other keys work too, as long as nothing but $ak$ is derived from $sk$. Uniform keys of any length give $\xi\le U2^{\sigma-|sk|}$. For independent keys from another distribution, replace $2^{-|sk|}$ by the largest probability of a key, in $\xi$, in the term of Short for equal keys and in Lemma 9.

### Seed-only signers, clones and rollback

A real signer may be cloned or rolled back, so it should not depend on fresh randomness. Let signer $j$ keep only a uniform $\mu$-bit seed. A third random oracle, which no relation calls, derives $sk_j$ from the seed. It derives all the randomness for a request from the seed, an *extra string*, id and $(tx,i,o)$. The extra string is whatever fresh randomness the signer happens to have, and we let the adversary choose or repeat it.

Suppose that id also fixes one deterministic program, for instance by including a digest of its code. Then a repeated input returns the same bytes, and Sim can do likewise by storing its answers. Any other input gives fresh uniform randomness, unless two seeds coincide or the adversary queries a hidden one, which has probability at most $UT2^{-\mu}$. With this term added, Theorem 4 holds for keys that are fixed in advance as never revealed.

Adaptive corruption is harder, because an adversary that learns a seed could recompute an earlier Merkle root and see that it was simulated. It cannot if the earlier extra strings had $\mu$ uniform bits and stay hidden. The theorem then covers adaptive Reveal of seeds, at $n_AT2^{-\mu}$ more: we draw the seed when it is revealed, program the oracle to give $sk_j$, and answer new requests for $j$ honestly.

Without such strings, we guess the victim and lose a factor $U$: we bound theft from $j$ as above, with only $j$ fixed as never revealed, and sum over $j$. If every note has one key, the level set for target 112 in Section 7 then [gives](../../code/systems/ledger-theorem-no-oracle/limits.py) 99.6 bits for $2^{19}$ keys, and about one bit less for each further doubling.

All of this, Theorem 4 included, assumes a signer that computes correctly. In [the end-to-end analysis](end-to-end-theorem.md#where-it-stops), one flipped bit makes an emulated device send its seed.

## 6. Limits of this design

### The square loss

Call round $i$ *critical* if some efficient prover with no witness is always accepted when it sees $\rho_i$ before fixing message $i$. [Abe et al.](https://eprint.iacr.org/2024/1766) study a related notion for simulators. The last round of the IOP in Appendix A is an example, when $k_0+t\le k'$ in the notation there. The prover commits to zero rows, and then picks a last polynomial that meets the target and passes the checks at the $t$ known positions. Rounds 3 and 4 of the IOPs in Section 7 likewise test a message at one point or at a few positions, and Appendix D of [the end-to-end analysis](end-to-end-theorem.md) shows that they are critical too. Those IOPs reject some challenges as invalid, and we count the search for a valid one as part of grinding.

In a critical round, all that stops a forgery is that the digest binds the message. So imagine a prover that can invert the digest, and that uses this power as sparingly as it can. It asks for $Q'$ challenges on random digests, each digest depending on all the answers so far. It secretly picks about one of these challenges, and wastes $Q'$ more queries. Only then does it open that one digest, to a message that suits the challenge.

A reduction that wants a collision from this prover must make it open the same digest twice. Each attempt costs at least $Q'$ steps, and without grinding it succeeds with probability $1/Q'$. So a collision costs about $Q^{\prime 2}$ steps, though the prover makes only about $2Q'$ queries. [Seurin](https://eprint.iacr.org/2012/029) uses a prover of this kind to limit reductions for Schnorr signatures. Like that result, ours is about what a reduction can prove, and gives no attack.

The known limits for Kilian's interactive protocol concern other costs of rewinding. [Chiesa, Guan, Wang and Wu](https://eprint.iacr.org/2026/2209) treat extractors that see only the opened columns. For some PCPs with few queries and a small alphabet, these need $\ell/\mathrm{polylog}(\ell)$ rewinds on average, under the randomized exponential time hypothesis (their Section 4.8). [Chiesa et al.](https://eprint.iacr.org/2024/1434) show that much better bounds than theirs would improve the analysis of Schnorr's protocol.

**Proposition 1 (the square loss).** Let round $i$ be critical, and let $Q'\ge 2^{b_i}$. Idealize $D_i$ as the first $\sigma_i$ bits of a uniform permutation of a $3\sigma_i$-bit nonce $\nu_i$, with an independent permutation for each value of the rest of $\tau_i$.

There is a prover Prv, with hidden randomness and access to the inverse permutations, that asks $2Q'$ more queries than an honest prover. Ignoring the caps on grinding, it is accepted without a witness with probability at least $0.63-Q'2^{-\sigma_i}$.

Let a finder $\mathsf{F}$ evaluate $D_i$, answer the queries of Prv as it likes, and resume Prv from any earlier state. Let it see $n\le 2^{2\sigma_i}$ evaluations and queries in all, counting those of its output. Then it finds $K_i+1$ inputs of $D_i$ with one output with probability at most

```math
\frac{2^{b_i}n}{Q^{\prime 2}}+\binom{n}{K_i+1}(2^{\sigma_i}-1)^{-K_i}.
```

For $K_i=1$ and $n\le 2^{\sigma_i/2}$, the second term can be replaced by $0.4$.

*Proof.* *The prover.* After round $i-1$, Prv asks $Q'$ trial queries $q_i$. The possible answers form a tree. A *site* is a list of the answers so far, and has its own independent uniform string, which Prv uses as the digest in the next trial. An *edge* is a site with one more answer. Each edge with $g=0$ is independently *marked* with probability $2^{b_i}/Q'$.

After the trials, Prv asks $Q'$ dummy queries, and takes the first marked edge on its path. It picks the message that suits that edge's $\rho_i$, and finds a nonce by inverting the permutation at the site's digest followed by uniform bits. These choices are fixed for the edge. Then it finishes the proof. With a true oracle, whatever came before, each trial has a new digest and a marked edge with probability at least $(1-Q'2^{-\sigma_i})/Q'$. Since $1-1/e>0.63$, this gives the probability of acceptance.

*Two openings.* A run is *complete* after its dummy queries. It then *shows* its first marked edge and its $\tau_i$, and nothing else depends on the marks. Let Two be the event that two edges of one site are shown. Take a run that completes before Two has occurred, and the deepest site on its path that has an edge shown earlier. All the edges above that site are unmarked. So Two can come only from the run's own edge at that site, and only if no earlier complete run used that edge. In that case its mark is independent of the finder's view, and the run's $Q'$ dummy queries are shared with no earlier complete run. There are at most $n/Q'$ such runs, and each causes Two with probability at most $2^{b_i}/Q'$.

*Other collisions.* Without Two, a solution gives $K_i+1$ equal strings among at most $n$ digests of sites and results of new evaluations. Sample the permutations lazily. Whatever came before, each of these strings equals a given one with probability at most $2^{2\sigma_i}/(2^{3\sigma_i}-n)\le 1/(2^{\sigma_i}-1)$. A union bound gives the second term, and the birthday product gives $0.4$. ∎

The long nonce stands for the prover's freedom in message $i$. A black-box reduction must use Prv either to get a witness or to solve some hard problem. Lazy sampling runs Prv and $D_i$ together efficiently, so Prv can help only with problems about $D_i$. The proposition covers its collisions.

The second term is what the finder could get by searching alone, and the first is what Prv adds. With $T=Q=2Q'=2^{\lambda}$, the first term is $2^{b_i+2}n/T^2$. For the reduction to contradict an assumption about $D_i$, this term must matter before searching alone succeeds, and that forces the digest to be long.

- **The birthday level.** To succeed with probability $1/2$ at $n=2^{\sigma_i/2}$, the first term must reach $0.1$, so $\sigma_i\ge 2(2\lambda-b_i)-11$. The digest's term in Theorem 2 is $1/2$ at $\sigma_i=2(2\lambda-b_i)+3$, which is 14 bits more. It takes two more bits for each halving of that term, and there we have no matching lower bound. If the assumed level is 1.05 to 1.17 times the birthday level, [the gap](../../code/systems/ledger-theorem-no-oracle/replay_cost.py) is 14.4 to 22.7 bits.
- **The generic success bound.** Completing a run costs at least $T/2$. For the first term to exceed $n^2/2^{\sigma_i+1}$ at some $n\ge T/2$, we need $\sigma_i>3\lambda-b_i-4$. Lemma 5 asks for $7+\log_2n_i$ bits more.
- **Multi-collisions.** Ask that the first term exceed $0.1$ while the second is still below 1. With $K_i=15$, $\lambda=112$ and $b_i=16$ this takes 27 bytes, where Theorem 2 asks for 29. By the same test, no $K_i$ allows fewer than $2\lambda-b_i-\log_2K_i-6$ bits. Section 5 of [the supplement](ledger-theorem-extractor.md) shows that as many are needed just to double the generic success bound at some $n$.

We have no such limit for other rounds. Round 2 of Appendix A, for example, is not critical when the oracle $f$ has few decodings. Let $n_f$ bound the number of vectors of rows that agree with $f$ on at least $`a^{*}`$ positions. Take a prover that is always accepted and sees $\rho_2$ before it fixes $m_2$, and let $\rho_1\notin B_1$ and $`\varepsilon_3<1`$. For each $\rho_2$, the proof of Lemma 8 decodes one of these vectors, which meets the target of that $\rho_2$. A vector that encodes no witness meets at most an $\varepsilon_2$ fraction of the targets. So the decoded rows encode a witness with probability at least $1-n_f\varepsilon_2$ over $\rho_2$. As a sketch, the digest of round 2 could be dropped by sending $\rho_1$ and $\rho_2$ together, at the price of multiplying $\varepsilon_2$ by $n_f$. [The flat design](flat-design.md) is a full ledger on this compiler, and Section S5 of [its supplement](flat-ledger-theorems-details.md) proves this for an approval proof under unique decoding, where $n_f=1$.

### Other limits (sketches)

**Long strings.** If $D_i$ were a random oracle, digests of about $2\lambda$ bits would suffice, but then the aggregate's relation $R'$ would call an oracle. A black-box reduction also seems to need the ledger's own hashes to be wide. The argument, outlined in Section 5 of the supplement, uses a prover that marks whole zero-knowledge proofs in place of single challenges.

**Linear verification.** Whoever supplies a critical challenge in place of $G$ can forge. So the validator has to query $G$ itself, for each proof that its prover makes alone and sends in one message.

**Depth one.** The set $\mathrm{Out}(H)$ must be computed within the run, so we need the bodies without rewinding. Aggregating the aggregates would prove $V'$ in a relation, which puts $G'$ in a circuit. We could instead make the aggregate a compiled proof, with a stub of its own, and get the bodies from Ext. But then the bodies would be known only after time $QT$, so the strings compared on them would need about $4\lambda$ bits too. Each of the $\ell$ draws for a table would also have to run Ext itself. Every level would therefore multiply the extraction time by that number of replays, and by the number of proofs that it aggregates. [Merging and cutting proofs](../recursion/merging-cutting-proofs.md) takes up aggregation at any depth.

## 7. Numbers for a concrete format

[The end-to-end analysis](end-to-end-theorem.md) specifies a richer ledger of this kind. It proves a payment with two inputs and two outputs by one spend proof and two approvals, each of four rounds. It calls these the cell proof and the key proofs, and the aggregate the block proof. The hash $h$ is TurboSHAKE256 with $\sigma=512$. The oracles are SHA-2 and BLAKE functions, which we model as random and independent of $h$. That includes BLAKE3 calls under public keys with long outputs, which [we assume](hash-modes.md) act as a random oracle.

### How long the stubs must be

A unit of time is one permutation call, one query with its table entry or equal work, so $Q\le T$. We assume that consensus caps keep the work of the validator and the reader negligible beside $2^{\lambda}$, so $T$ is the time of the adversary and the honest parties. A parameter set has $\lambda$ bits if our bound for supply integrity and adaptive spend authority reaches $1/2$ at $T=2^{\lambda}$. This is for a classical adversary, ideal oracles and the *long aggregate*, a BCS-like proof of [0.66 MB](../../code/systems/end-to-end-theorem/long_block.py) for 1,024 payments at $\lambda=112$.

The answer depends on what we ask of $h$. Its designers, [Bertoni et al.](https://eprint.iacr.org/2023/342), claim that an attack with $n$ permutation calls succeeds with at most the probability for a random oracle plus $1-\exp(-n^2/2^{513})$. This is their Claim 1, and it covers single-stage games that make no use of the function's compact description. We read collision resistance in three ways, each stronger than the last. The *level* reading takes from the claim only a level, for Lemma 4(ii). The *success bound* reading takes the whole bound, and uses Lemma 5 with a cap of $2^{38}$ spends. The *multi-collision* reading allows $K_i\le 15$, and assumes that multi-collisions have their generic cost.

The table gives the stub bytes for all three proofs of a payment. Beside them are the bits that [we compute](../../code/systems/ledger-theorem-no-oracle/bits.py) from the parameters in Appendix C, rounded down.

| Reading | Target 100 | Target 112 | Target 120 |
| --- | --- | --- | --- |
| Level | 591 (101.2 bits) | 649 (112.2 bits) | 697 (120.1 bits) |
| Success bound | 491 (101.2 bits) | 536 (113.3 bits) | 572 (121.2 bits) |
| Multi-collision | 316 (100.0 bits) | 350 (111.8 bits) | 380 (120.4 bits) |

The 350-byte set falls just short of its target, which 352 bytes reach.

The cap in the second row counts every spend proof on the chain. It is the capacity of the format's note tree, which takes one leaf for each spend proof or mint and has 29 levels below a table of 512 roots. At one spend proof for each payment, $2^{38}$ lasts 87 years at 100 payments per second and 64 days at 50,000. Each doubling of the cap costs up to a third of a bit. A cap of $2^{46}$ lasts 45 years at the higher load and needs a deeper tree. With the same proof errors, the row [then falls](../../code/systems/ledger-theorem-no-oracle/limits.py) to 99.5, 111.1 and 119.0 bits.

The table's bits are for success probability $1/2$. The bounds of the level sets reach $2^{-20}$ at $\log_2T=86.2$, 99.6 and 104.9. Below that each halving costs a whole bit, since the terms linear in $T$, chiefly the IOPs' errors, then dominate. Longer digests cannot bring our bound for this format to 128 bits, because the terms common to all readings in Appendix C reach $1/2$ before $T=2^{126}$. [A wider variant](end-to-end-theorem.md#the-wider-variant) changes those terms.

The ledger's own hashes must be wide too. For supply integrity alone at target 112, on the level reading, the relations could truncate $h$ to 57 bytes. At the usual 32 bytes, our proof guarantees only 63 bits.

### What these numbers assume

The format differs from our definitions in small ways. For example, its queries hold 32-byte digests under $G$ of parts of $x$, which the validator computes. Section 3 of [the supplement](ledger-theorem-extractor.md) extends the theorems to this and five other differences. Its relation and rules are richer than those of Section 5, and its signers are hidden. The end of Appendix B shows that Lemma 9 applies to them, given Assumption (consensus) of the end-to-end analysis, devices that make approvals as its Theorem 7 requires, and validators that refuse a repeated triple $(\mathrm{id},x,d_1)$.

**Assumption (format).** The spend and approval IOPs have column knowledge with the errors of Appendix C, and the approvals have (Z1). The long aggregate has the error $\kappa$ of Appendix C.

Appendix E of the end-to-end analysis writes out both IOPs and the long aggregate. It proves column knowledge with these errors, and (Z1) on the challenges that the prover answers. It bounds $\kappa$ by the aggregate's round errors, given Facts 2 and 3 of [batching across provers](../recursion/cross-prover-batching.md), and lists grinding and columns that bring each of them to $2^{-128}$ for aggregates of 32 to 4,096 payments. What remains a hypothesis there is that the circuits of the spend proof and of the aggregate are correct for their relations, and that the aggregate's has, for each payment, at most 1,280 calls of $h$ and fewer than $2^{14}$ fixed constraints.

For spend authority we also assume that seeds are read only by an oracle, and that extra strings stay hidden. We take generic values for (Z2), for (Z3), and for $h$ as a pseudorandom function under 64-byte keys.

### What it costs

Take the level set for target 112, keep commitments and other wide strings at the full 64 bytes, and include a 512-byte memo. A payment then takes [2,979 bytes](../../code/systems/end-to-end-theorem/wallet_sizes.py) on chain besides its share of the aggregate, against 2,250 in the cell design. The stubs account for 649 of the 729 extra bytes. The levels differ: granted its heuristic for recursion, the cell design's bound reaches 1 at about 122 bits, and our set for target 120 takes 3,027 bytes.

In blocks of 1,024 payments the long aggregate, whose size is computed and not measured, adds 646 bytes to each, and the cell design's block proof adds 58. [The totals](../../code/systems/ledger-theorem-no-oracle/limits.py) are 3,625 and 2,308 bytes. Smaller blocks pay more, since [the aggregate](../../code/systems/end-to-end-theorem/long_block.py) for 64 payments still takes about 0.54 MB. Validators make the twelve queries of Derive for every payment, where a recursive design checks one proof for the block. [The end-to-end analysis](end-to-end-theorem.md#cost) compares the other costs.

[The short aggregate](../short-proofs/short-block-proof.md) can take the place of the long one. Its error rests on the collision resistance of $h$ and on a further assumption, about the correctness and shape of the circuit, and its reader is slow. Section 4 of the supplement shows how to charge for that reader.

## 8. Lean and prior work

**Lean.** [The Lean development](../../lean/systems/ledger-theorem-no-oracle) proves Theorem 1, with infinite tapes, and Lemmas 1 to 4, 6 and 7. It also proves the bounds of Theorem 2, Lemma 5 and Theorem 3, and of Theorem 4 for theft in the real game. Lemma 9 and the joint form of Theorem 4 are proved for the simulated game, and Lemma 8 and Proposition 1 in part, as the folder's README lists. Column knowledge, $\kappa$, (Z1) to (Z3), the number $m$ below and the work factors are hypotheses; the aggregate is an interface whose properties are assumed.

Lean's signers draw fresh randomness, with a new nonce at each first-round try. A nonce that is one string with a counter, as in the format of Section 7, rests on Section 3(f) of the supplement, on paper. The signers may refuse challenges by a test that reads only the challenges, and (Z1) is asked only of the others, as in Section 3(e) of the supplement. Lean takes (Z3) in the form that a first digest hits any given value with probability at most $\delta$. If a first-round try passes with probability at least $1/m$, and the other parties make at most $w$ queries, then $n_Am\,\delta\,(w+n_Am)$ stands in $\zeta$ for $`n'_A\gamma_1`$, whatever the cap on tries.

Because algorithms in Lean are functions and time is $T$ times a count, Lean does not check that the selection, Dec, Brk, the simulator of (Z1) and its draw of answered challenges run in the time counted. This matters most for Dec. If Dec may search without limit, a verifier that only asks whether a witness exists has column knowledge with no error. Against such a verifier, Lean has a thief with no key who wins with probability at least $2^{-31}$ in four queries. Of the hypotheses of Theorem 4, only the work factors fail for it (`thief_rest`, `work_false`). So the theorems speak of knowledge only for an efficient Dec, such as the interpolation of Appendix A.

At the level set for target 112, Lean evaluates the bounds of Theorems 3 and 4 and Lemma 9, apart from $\zeta$. There $m=64$, and the first term of $\zeta$ is at most $T^22^{-259}$ if $w\le T$, $6{,}400\,n_A\le T$, and at most eight of the uniform 32-byte nonces share a first digest (`stops_112`). For a random function on 64-byte ports and roots, nine share one with probability below $2^{1024+9\cdot256-8\cdot440}=2^{-192}$.

A supply game on TurboSHAKE256 meets the hypotheses of Theorem 3 at those parameters, with an IOP that opens its witness in the clear. In that game a payment is accepted, and value is created with probability at least $2^{-101}$, against a bound of $2^{-84}$ at $T=2^{34}$. Its prover opens each digest in one way, so it wins only through the IOP's error. Two smaller games, one with a constant digest and one with a constant $h$, show that the terms in $W_i$ and $`W^{*}`$ are needed too.

**Small cases.** [Scripts](../../code/systems/ledger-theorem-no-oracle/README.md) run both extractors against provers with planted collisions, test (CK) and (Z1) for the IOP of Appendix A over small fields, and compute the best strategies in the game of Proposition 1.

**Aggregation.** Leaving stubs for the verifier to hash is the idea of half-aggregation, with which [Chalkias, Garillot, Kondi and Nikolaenko](https://eprint.iacr.org/2021/350) compress Schnorr signatures. They also show that the verifier of aggregated Schnorr signatures must query the random oracle on every nonce (their Theorem 9), much as in our limit on linear verification. [Binyi Chen](https://eprint.iacr.org/2025/1905) and [Beullens and Seiler](https://eprint.iacr.org/2022/1341) use the same idea to keep the oracle out of the relation for a single prover. [Aardal et al.](https://eprint.iacr.org/2024/311) and [Drake, Khovratovich, Kudinov and Wagner](https://eprint.iacr.org/2025/055) aggregate the signatures of independent signers with no oracle in the relation. [Fiore and Nitulescu](https://eprint.iacr.org/2016/112) show that extraction can fail beside a signing oracle. In Theorem 4 the replays include a simulated signer. [Megan Chen, Chiesa and Spooner](https://eprint.iacr.org/2022/383), and later [Chen et al.](https://eprint.iacr.org/2023/587), take the other route, and support recursion in richer oracle models.

**Rewinding.** The closest work is that of [Chiesa, Guan, Wang and Wu](https://eprint.iacr.org/2026/2209). They have the table of first openings, its collision finder and the count of Lemma 1, and their Theorem 2 gives expected-time knowledge soundness for interactive arguments from IOPs. [Chiesa, Dall'Agnol, Guan and Spooner](https://eprint.iacr.org/2023/1737) and [Chiesa et al.](https://eprint.iacr.org/2024/1434) also analyze rewinding for Merkle-compiled proofs, and [Attema, Klooß, Lai and Yatsyna](https://eprint.iacr.org/2024/2038) extract from Kilian's protocol with a one-round form of column knowledge, which they call strong extractability (their Section 2.3).

For Fiat–Shamir proofs, [Attema, Fehr, Klooß and Resch](https://eprint.iacr.org/2023/1945) extract in expected time, with $Q+1$ times the error and a cost that multiplies over the rounds. [Chiesa, Guan, Knabenhans and Yu](https://eprint.iacr.org/2025/902) work in strict time, and [Abe et al.](https://eprint.iacr.org/2026/1679) extract from transcripts that fork only from one round on, which may be the last. [Bitansky, Kalai and Paneth](https://eprint.iacr.org/2017/488) get binding from multi-collision resistance.

**Ledgers and keys.** Lemma 6 follows Appendix D.3 of Zerocash, by [Ben-Sasson et al.](https://eprint.iacr.org/2014/349) Our key names are those of Zcash's Sapling and Orchard, and a nullifier that reads the leaf index follows Sapling. [Fuchsbauer, Orrù and Seurin](https://eprint.iacr.org/2018/1039) use forking for an aggregated ledger, at a cost quadratic in the number of proofs, and [Bernhard, Fischlin and Warinschi](https://eprint.iacr.org/2015/648) show what adaptive extraction costs.

[Rogaway and Shrimpton](https://eprint.iacr.org/2004/035) show that inverting a hash on long random inputs gives a collision, which is the idea behind our long keys. [Boschini, Dahari, Naor and Ronen](https://eprint.iacr.org/2023/1754) use it for fail-stop signatures, and [Hashimoto, Ogata and Sakai](https://eprint.iacr.org/2025/115) use several secret keys per public key against adaptive corruption. [Bellebaum](https://eprint.iacr.org/2025/1193) blinds keys with symmetric primitives, and our ports resemble the hidden common inputs of [Rosenberg, Maller and Miers](https://eprint.iacr.org/2021/1577).

## Appendix A. A Reed–Solomon IOP with (CK) and (Z1)

This IOP follows Ligero, by [Ames, Hazay, Ishai and Venkitasubramaniam](https://eprint.iacr.org/2022/1608). The prover encodes its witness in a vector $\varphi$ of *rows*, which are polynomials of degree below $k$ over a field. One message shows that the rows have low degree, another that they satisfy the constraints, and the verifier spot-checks both.

1. The oracle has the column $f(p)=\varphi(z_p)$ for each of $\ell$ distinct points $z_p$. The challenge $\rho_1$ is a vector of coefficients.
2. The prover sends the combination $m_2=\langle\rho_1,\varphi\rangle$, of degree below $k$. The challenge $\rho_2$ names a map $\Psi$, such as a random combination of the constraints, and a *target*.
3. The prover sends $m_3(z)=\Psi(z,\varphi(z))$, of degree below $k'$, where $k'\ge k$. The challenge $\rho_3$ names at most $t$ positions.

A polynomial *meets the target* if its values at $k_0$ fixed points, different from the $z_p$, sum to the target. A column *fits* at $p$ if $m_2(z_p)=\langle\rho_1,f(p)\rangle$ and $m_3(z_p)=\Psi(z_p,f(p))$. The verifier accepts if $m_3$ meets the target and all the opened columns fit.

For any rows, we require $\Psi(z,\varphi(z))$ to have degree below $k'$. It always meets the target for honest rows, and does so for at most an $\varepsilon_2$ fraction of the $\rho_2$ if $\varphi$ encodes no witness.

Fix a threshold $`a^{*}\ge k'`$. The bad set $B_1(f)$ holds those $\rho_1$ for which, on some set of at least $`a^{*}`$ positions, the combination of the oracle's rows agrees with a polynomial of degree below $k$, while some row agrees with none. Its density is the error of *mutual correlated agreement*, in Definition 4.9 of [Arnon, Chiesa, Fenzi and Yogev](https://eprint.iacr.org/2024/1586), and we take a bound $\varepsilon_1$ on it as a parameter. Dec interpolates the rows from $k$ fitting columns. Let $\mathrm{cov}(a)$ be the largest probability that $\mathrm{pos}(\rho_3)$ lies inside a set of size $a$.

**The hiding form.** For zero knowledge, let $k=k_0+t$ and $k'=k+Jk_0$, and use three sorts of row.

- The *witness rows* are uniform, given their values at the $k_0$ points.
- One uniform row hides $m_2$. It has coefficient 1 in $\rho_1$, and is absent from $\Psi$.
- Rows $`\varphi'_0,\ldots,\varphi'_J`$ hide $m_3$. They enter $\Psi$ only as an added *mask* $`\sum_jz^{jk_0}\varphi'_j`$, and are uniform given that the mask sums to 0 over the $k_0$ points.

A cheating prover's mask may have another sum, so $\varepsilon_2$ must hold over all rows, masks included. If the constraints are weighted by distinct nonconstant monomials in $\rho_2$, that sum is only a constant term, and $\varepsilon_2$ is at most their largest degree divided by the size of the field.

**Lemma 8 (the Reed–Solomon IOP).** This IOP has column knowledge with $`\varepsilon_3=\mathrm{cov}(a^{*}-1)`$, and its hiding form has (Z1).

*Proof.* Let $\rho_1\notin B_1$, and let $`A^{*}`$ be the set of positions where $m_2$ agrees with the combination. If $`|A^{*}|\ge a^{*}`$, there are unique rows $\varphi$ that agree with $f$ on $`A^{*}`$. If these exist and encode no witness, let $B_2$ hold the $\rho_2$ whose target they meet. Otherwise let $B_2$ be empty.

If $\mathrm{Acc}(c,f,A)$ has density above $\varepsilon_3$, then $m_3$ meets the target and at least $`a^{*}`$ columns of $A$ fit. They lie in $`A^{*}`$, so Dec finds $\varphi$. The polynomials $m_3$ and $\Psi(z,\varphi(z))$ agree at $k'$ points, and so are equal. Since $\rho_2\notin B_2$, the rows encode a witness.

For (Z1), the message $m_2$ is uniform given all rows but the one that hides it. Given the witness rows, $m_3$ is uniform among the polynomials that meet the target, and the witness rows are themselves uniform at $t$ opened points. Adding $z^{k_0}e$ to $`\varphi'_{j-1}`$ and $-e$ to $`\varphi'_j`$, with $`\deg e<t`$, leaves the mask unchanged. So $`\varphi'_1,\ldots,\varphi'_J`$ are uniform at those points, given the mask. The simulator draws all these values uniformly, and solves for the two remaining entries of each column so that it fits. ∎

## Appendix B. Hidden signers

In Theorem 4 the adversary names its victim, so the main line can label the forged approval. In the format of Section 7, only the spend witness says whose key an approval belongs to, and that is known only after the run. So we extract in two steps: first the spend, to learn the victim, and then the approval, from draws that leave the victim's key unrevealed. We need the following conditions.

- M is a simulated game as in Theorem 4, with empty labels. Its uniform keys are drawn first, and are read only for the $ak_j$ and for Reveal. If two of the $ak_j$ are equal, nothing is selected, and Brk or Short settles the run.
- A run selects at most $n_S$ approvals, and ties each to a selected spend, with at most $n_T$ to one spend.
- Any string offered as the spend's witness, valid or not, may give the approval a *name*, determined by that string and the run. We check that the name is a preimage of the approval's one port, and that its key field is an $ak_j$ unrevealed in that run. Otherwise there is no name.
- On open runs in Win and outside Short, any witnesses of the spends give a collision or name some approval. Any witness of that approval then gives a collision or holds the named key $sk_j$.

**Lemma 9 (hidden signers).** In this game Theorem 2 holds, for the extractor below, with $`\chi_1=(1+n_T)(\ell+1)/W^{*}`$ for spends, $`\chi_1=(\ell+3)/W^{*}`$ for approvals, and $\xi\le n_SU2^{\sigma-|sk|}$. For an event decided within the run's time $T$ as in Lemma 7, the real game costs $\zeta$ more, and $\kappa$ is paid there, as in Theorem 4.

*Proof.* *Tapes.* For approvals, give each first-round fork point $s$ and value $u$ two further tapes of draws from $s$. On the *name tape*, each draw of value $u$ is followed by Ext on its tied spend, with fresh tapes, and a failure there names nothing. Let $`\beta_{s,u}`$ be the first name on this tape, and let $j$ be its key. Build $`f_{s,u}`$ and its chain from those draws on the *table tape* that have value $u$ and leave $j$ unrevealed. If there is no name, the chain stays empty.

*Extractor.* Run Ext on the spends. For each approval that gets a name, filter its value $u$ at $s$, and then read the name tape up to its first name. If this differs from the name in $H$, we have a collision, since $u$ holds the port. Otherwise read the table tape until the positions are covered, and finish as Ext does. The candidates and their bad sets still depend on the tapes alone, so the error of Theorem 1 is unchanged.

*Cost.* Given that it goes through $s$, the run $H$ with its own name is distributed like an entry of the name tape. At most one entry is the first with a name, and at most $\ell$ draws of the table tape add a position. These tapes are read only for listed $u$. So Lemma 1, applied to each tape given the earlier ones, charges $K_1(1+\ell)\Pr[s]$ draws besides the filter and Dec.

On average at most $\Pr[s]$ entries of a name tape are read, and the cost of an entry is independent of whether it is read. So the nested calls of Ext sum to at most the mean cost of extracting the tied spend once for each approval of $H$. That is at most $n_T$ times the cost for spends. The costs add, rather than multiply, because draws on the table tape call no extractor.

*Hits.* For each selected approval and each $j$ unrevealed in $H$, make a guess at $sk_j$ by reading the table tape for $j$ and decoding, without the filter or the comparison of names. As in Theorem 4, this guess depends on $sk_j$ only through $ak_j$. Every witness that the extractor outputs for an approval is such a guess. ∎

**The format of Section 7.** We use the terms of Appendices A and B of [the end-to-end analysis](end-to-end-theorem.md), with its Assumption (consensus). We add Reveal to its game, count a revealed key as a corrupt member, and let validators refuse a repeated triple $(\mathrm{id},x,d_1)$, as Definition 5 requires. Devices meet the conditions of Theorem 7 there on the input from which an approval's randomness is derived, on the use of keys, on releasing nothing of an approval before all its queries are asked, and on salts and nonces. As in Theorem 4, the keys are drawn first and the devices' key proofs are simulated, so a key is read only for its digest and for Reveal. A note there belongs to a policy, whose tree has members' key digests and *fillers* as leaves. Win is inflation, double spending or theft. A run selects every cell proof, and those key proofs of the transaction named in the event whose triples are untouched, or nothing if two of the $ak_j$ are equal. Every cell comes with two key proofs, whose ports Tie equates with its blinded keys. We tie them to that cell, so $n_T=2$, and $n_S\le 2^{12}$ for a transaction of at most $2^{11}$ cells. A cell's witness opens the blinded key to a session secret, a scope and a key field, which is a leaf of the policy if the approval check counts. This input of $h$ is the name.

We also accept a name whose key field is a filler shown in the run's openings. If that field equals some $ak_j$, the run holds a collision, since the tags differ. Otherwise no key is at stake. The table for such a name uses all draws of value $u$, and the error and cost in Lemma 9 are unchanged. Any witness of the approval collides with the name or with the call that made the filler, so such names add no hits.

Put into Short equal keys, the collisions of 32-byte outputs among calls known without witnesses, and of first digests, and the clashes of digests under $G$ from Section 3(a) of [the supplement](ledger-theorem-extractor.md), which Appendix C charges separately. Different keys with one digest are a collision for Brk. For the last condition, take an open run in Win outside Short, and witnesses of the cells with no collision. Theorem 5 there excludes inflation and double spending. So the event is theft, and some approval check counts a filler, or an unrevealed key with no logged approval for that sighash and scope. If the triple of its key proof was programmed, the cell opens a logged blinded key to another input, or its filler equals a key digest, and either is a collision (Lemma 6 there). Otherwise that proof is selected and named. A witness for it opens the same port, so it collides with the name or holds a preimage of the key field under the tag for keys. For the field $ak_j$, that preimage is $sk_j$ or collides with it.

## Appendix C. Parameters

In the table, S is the spend proof and A is the approval, and each list runs over the four rounds. The errors $\varepsilon_i$ are those of Assumption (format), with $-\log_2\varepsilon_i$ [computed](../../code/systems/ledger-theorem-no-oracle/bits.py) from the formulas in Appendix E of the end-to-end analysis and rounded down. The last three columns give the digest lengths in bytes, under each reading.

| Set | $\ell$ | $b_i$ | $-\log_2\varepsilon_i$ | Level | Success bound | Multi-collision |
| --- | --- | --- | --- | --- | --- | --- |
| 100 S | 65,536 | 16, 16, 16, 20 | 143.64, 117.20, 115.30, 86.82 | 47, 47, 47, 46 | 42, 42, 42, 41 | 26, 25, 25, 26 |
| 100 A | 5,888 | 0, 0, 0, 8 | 122.71, 119.66, 117.43, 98.23 | 51, 51, 51, 49 | 41, 41, 41, 39 | 27, 27, 27, 26 |
| 112 S | 65,536 | 16, 16, 16, 20 | 143.64, 117.20, 115.30, 100.02 | 53, 53, 53, 52 | 46, 46, 46, 46 | 29, 28, 28, 29 |
| 112 A | 6,400 | 6, 6, 9, 10 | 145.45, 119.59, 117.37, 109.66 | 55, 55, 55, 54 | 44, 44, 44, 44 | 30, 30, 29, 29 |
| 120 S | 65,536 | 16, 16, 16, 20 | 143.64, 117.20, 115.30, 105.76 | 57, 57, 57, 56 | 49, 49, 49, 49 | 31, 31, 31, 31 |
| 120 A | 6,656 | 6, 6, 8, 10 | 134.02, 119.59, 117.37, 115.51 | 59, 59, 59, 58 | 47, 47, 47, 47 | 32, 32, 32, 32 |

The bound is that of Theorem 2 with Lemma 9, for $Q=T$, $n_T=2$ and $\mu=\sigma'=256$. Salts, seeds, extra strings and the random part of $\nu_1$ have 256 bits. With $\Omega=T^22^{-256}$, these terms are common to all three readings.

- The long aggregate has $\kappa=T2^{-128}+4\Omega$ in a game with no programming, outside the clashes charged next. Here a query takes a unit of time for each 64-byte block.
- The digests of $x$ and the order of queries cost $`2.25\,\Omega`$, by Section 3(a) of [the supplement](ledger-theorem-extractor.md). Clashes of digests take $2\Omega$, and $Q2^{-\mu}\le\Omega/4$.
- Seeds and $\zeta$ cost $\Omega+T^22^{-\sigma_1-2}$. Each key, approval, leaf and first-round try adds $T2^{-256}$, for a guessed seed, extra string, salt or nonce. Each also takes a unit of time of its own, so $`U+n_A+n_A\ell+n'_A\le T`$, and these terms sum to at most $\Omega$. A try also stops with probability $2^{-\sigma_1}$ for each triple already in the table. A try takes a call of $h$ and a query, so $n$ tries leave room for $T-2n$ other queries, and there are at most $n(T-2n)+n^2/2\le T^2/4$ such pairs. Three further terms are too small to move the figures. Since $n_A\ell\le T$, the square-root term in $\gamma$ is at most $(T2^{-256})^{1/2}$, or about $2^{-68}$ at target 120. Section 3(f) of the supplement adds two, for randomness derived by $h$ and for repeats among the tries of one approval.
- Hits cost $\xi\le 2^{-372}$, for $U\le 2^{127}$ keys of 128 bytes and a cap of $n_S\le 2^{13}$ selected approvals, twice what the format needs. Equal keys cost $U^22^{-1024}$.

Short counts collisions of $h$ truncated to five widths: $\sigma'$, and $\sigma_1$ and $\sigma_4$ of both types. The readings differ in how they charge for collisions.

- **Level.** A truncation to $n$ bits has $W=\min(2^{n/2},2^{255.5})/\sqrt{2}$, and costs $T/W$ in Short.
- **Success bound.** A truncation costs $T^2(2^{-n-1}+2^{-512})$ in Short, and $`W^{*}=2^{255.4}`$. In Lemma 5 we take $`\delta'_i=4T^2(2^{-\sigma_i-1}+2^{-513})`$. The cap $n_i$ is $2^{38}$ for spends, and $2^{13}$ for approvals, since we select only those of the one transaction that the event names.
- **Multi-collision.** Short and $`W^{*}`$ are as for the success bound. Lemma 4(i) gives $W_i$ from $\psi(n)=n^22^{-512}+n^{K_i+1}2^{-\sigma_iK_i}/(K_i+1)!$, with the best $K_i\le 15$ for each kind.
