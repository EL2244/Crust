# Closing a log of merged proofs with one succinct proof

In [Tachyon](../../01-tachyon.md), a proposed protocol for Zcash, anyone can merge the proofs of payments. [Merging with a log](../recursion/merging-cutting-proofs.md) does this with hashes, and keeps the random oracle out of every circuit. Each proof leaves a few digests in a log, from which the verifier derives all Fiat–Shamir challenges. Extraction can then be proved, where recursion [usually assumes it](../../07-recursion.md). But the log goes on chain, at about 1.4 kB per payment with the parameters used here, and it shows the tree of merges.

The natural remedy is to *close* the log: keep it off chain, and put in the block one succinct proof that a valid log exists. That proof's circuit computes the log's hash, which is the very thing that the log was built to avoid. How much of the security argument survives?

Call a ledger *open* if its blocks carry logs, and *closed* if they carry such proofs. An attack on the closed ledger gives an attack on the open one with the same real hash, provided that the block's proof has a straight-line extractor in a random oracle of its own (Theorem 1). Our main work is to bound inflation and theft in an example of an open ledger, with the log's hash as a random oracle (Theorem 2). Between the two lies one use of the random-oracle heuristic, which the open ledger also needs once it runs on a real hash. Both theorems are for classical attackers. For 4,096 payments and 64 levels of merging, with ideal oracles and the inputs of Section 5, the bound gives 115.9 bits. One of those inputs is an assumption that a short block proof with such an extractor exists.

Closing has a price. With BLAKE3 as the log's hash, a circuit of the required size takes one of our provers about 0.2 s per payment, against 14–16 ms for [a block proof that verifies every wallet's proof directly](../recursion/masked-wallet-aggregation.md). And hiding the size of the log means capping it, which gets in the way of taking merges apart.

## 1. Introduction

### Two payments and three hashes

Suppose that two wallets each prove a payment. Each proof has a short *stub*, which holds digests of the prover's messages, and a long *body*, which holds the messages themselves and the Merkle openings. Anyone can now make a merge proof with one *slot* for each payment, showing that the bodies in that slot pass their checks. The merger discards those bodies, and hands on all the stubs with the body of the new proof. If a rival block takes one payment, anyone can *cut* it out of its slot, leaving a digest, with no new proof.

In the open ledger, a validator receives all of this. It hashes the stubs to get the challenges, and checks the one body that is left. In the closed ledger, a *block prover* does the same work inside a circuit. The validator receives only the transactions and the resulting *block proof*.

Three hashes are now at work, and we keep them apart.

| Hash | Its job | Computed in the circuits of | Modeled as |
|-|-|-|-|
| $h$ | Digests, Merkle trees, notes and keys | Wallet, merge and block proofs | A fixed function |
| $G^{\circ}$ | The challenges in the log | The block proof only | First a fixed function, then a random oracle $G$ |
| $`G^{*}`$ | The block proof's own trees and challenges | No proof | A random oracle |

### Remove the block proof first

The security proof for a log rewinds the attacker, running it again with fresh answers from $G$. That makes no sense while the block proof is in the game. Its circuit has the code of $G^{\circ}$ built in, so the logs that it vouches for use the answers of $G^{\circ}$, whatever we draw for $G$. Nor can we simply let the circuit query the oracle: [Barbara, Chiesa and Guan](https://eprint.iacr.org/2024/728) prove that the random-oracle model has no succinct arguments for general computations that do so.

So the order of the steps matters.

1. **Read the logs.** Treat $G^{\circ}$ as ordinary code. The block proof's extractor, which we call the *reader*, recovers a log from the queries made to $`G^{*}`$, with no rewinding. The attacker, the honest block provers and the reader together make one attacker on the open ledger.
2. **Hand off.** In the open ledger, no circuit of the protocol computes $G^{\circ}$. Only now do we replace it by the random oracle $G$. We call this use of the heuristic the *hand-off*.
3. **Rewind.** With an oracle in place, we can extract witnesses from the logs and simulate the honest signers.

Section 2 makes the hypotheses precise. Together, the three steps give the following.

**Main theorem (Theorems 1 and 2).** Take the example ledger of Section 2. Let its block proof use a random oracle $`G^{*}`$ and have a reader with error $`\kappa^{*}`$, and let $G^{\circ}$ and $h$ be fixed functions, where $h$ has $\sigma$ output bits. Assume:

- hypotheses (L) and (N) on the wallet and merge proofs, with capped sizes and heights;
- hypotheses (Z1)–(Z3) on the signers' proofs, with simulation loss $\zeta$, keys of $2\sigma$ bits, and randomness erased after use;
- the hand-off heuristic;
- work factors for the collision finders built from the machine that the hand-off supplies.

Then any adversary that someone can exhibit, playing against the closed ledger's signers and one validator, creates value or steals with probability at most

```math
\kappa^{*}+\mathcal{E}_{\mathrm{all}}+I\,\mathcal{E}_{\mathrm{path}}+\zeta+T/W_0+2U2^{-\sigma}.
```

Here $`\mathcal{E}_{\mathrm{all}}`$ and $`\mathcal{E}_{\mathrm{path}}`$ are the errors of extraction from whole logs and from one path, collisions of $h$ included. A transaction has at most $I$ inputs, there are $U$ keys, and $W_0$ is the work needed to make two nullifiers collide. $T$ bounds the total time of finding the adversary, running all parties and readers, checking the logs outside the circuit, and one decoding.

The hand-off is close to this conclusion, since it says that the open ledger is no weaker with $G^{\circ}$ than with a random oracle. The theorem adds two things to it. Theorem 1 shows that an assumption about the open ledger is enough, although the closed one puts $G^{\circ}$ in a circuit. Theorem 2 supplies the bound.

## 2. Model

Throughout, $g$ stands for the log's hash, whether that is $G$ or $G^{\circ}$.

The hash $h$ has no key, so some program prints a collision of it. Following [Rogaway](https://eprint.iacr.org/2006/281), we build explicit collision *finders* from the adversary. A finder has *work factor* $W$ if its probability of success is at most its expected time divided by $W$. We write $W$ for the work factor of $h$, and $W_0$ for that of $h$ truncated to the *short* length of a nullifier.

### Logs

This part and the next recall what we need from [the page on merging and cutting](../recursion/merging-cutting-proofs.md), whose Definitions 1–5 have the details.

A proof has a type $id$ and a header $hd$. In round $i$, the prover shows a digest $d_i$ of its messages under $h$, and a short clear part $cl_i$. These make up the stub. The challenges come from the queries

```math
q_1=(id,1,hd,d_1,cl_1),\qquad q_i=(id,i,lk_{i-1},d_i,cl_i).
```

The answer to $q_i$ holds $b_i$ grinding bits, which must be zero, a $\mu$-bit *link* $lk_i$, which forces the queries into order, and the round's challenge. The body consists of the messages and the opened columns of the prover's Merkle tree.

Wallet proofs are the *leaves* of a tree of merges, and merge proofs are its *nodes*. A leaf's header is its statement. A node's header has a *name* for each slot, a hash that identifies the slot's children, or *content*. The node proves that it holds passing bodies for the content of each slot. Its header also declares a height, and a size for each slot.

A *log* is a forest of stubs in which each slot is live or dead, and its roots are the *tops*. Along live slots, the declared sizes must add up and the heights must fall. An *object* $w$ is a log together with the bodies of its tops. The verifier $V^g$ answers all queries by $g$ and checks those bodies, and no relation of a leaf or node calls $g$. A cut kills a slot and deletes what lies below it. It changes no remaining query, answer or body.

### Extraction from a log

Let $M$ be a program without input that runs a whole game in time $T$. It keeps a random oracle $G$ with $Q$ queries, may program the queries of leaves, and ends with a list of accepted objects. It stops at a *clash*, when a new link or name equals one seen before. Without a clash, a node's first query $q_1$ fixes the content of each of its live slots (Lemma 1 there).

A slot is *needed* if it is live in a proof whose $q_1$ was sampled rather than programmed. A leaf counts as having one slot. A *site* is a slot together with a point of the run at which one of its proof's queries awaits its challenge. A *draw* reruns $M$ from that point, and it *occupies* the site if the slot ends up needed with that query. The extractor has two procedures, and both ignore draws that do not occupy their site.

- *Read* recovers the bodies in a node's slot, using only the node's clear parts in the draws.
- *Fill* recovers a leaf's witness from the columns opened in draws at its last site. In each draw, those columns are either shown, if the leaf is a top, or obtained by one Read at the leaf's parent in that draw.

There are two hypotheses. Roughly, (L) says that a leaf's witness can be decoded from enough opened columns, even if a few are wrong. (N) says that a node is sound slot by slot, including the clear parts that Read uses. Theorem 1 there then gives an *explanation* of the run, which includes a witness for every needed leaf. It takes expected time $T+T_N+T_L$, where $T_N$ is spent on nodes and $T_L$ on leaves, and both are bounded by multiples of $QT$. With full-length digests and the bodies of the tops shown, it fails with probability at most

```math
1.5\,QT/2^{\mu}+(1+2N^{*}\bar{w})T/W+Q\max 2^{-b_i}\Lambda.
```

Here $`N^{*}\le T`$ bounds the number of needed slots. The weight $\bar{w}$ and the *charge* $\Lambda$, which is one query's share of bad challenges, wrong reads and collisions, are explicit in Section 3 there.

We use witnesses to find collisions, so we need one more finder, which runs the extractor and searches everything that it saw. We write $\mathcal{E}$ for the bound above plus this finder's $(2T+T_N+T_L)/W$. As in that section, the charges for $T_N$ and $T_L$ are added to $\Lambda$ before the maximum is taken. We use $\mathcal{E}$ in two cases.

- $`\mathcal{E}_{\mathrm{all}}`$ is for whole logs, with declared sizes up to $\bar{N}$ and heights up to $\bar{h}$.
- $`\mathcal{E}_{\mathrm{path}}`$ is for one path. It uses the variant of the theorem with no declared integers, in which at most $\Delta=\bar{h}+1$ needed node slots lie at or below any slot, and leaves keep weight 1.

### The example ledger

We adapt the ledger in Section 5 of [the ledger theorem at depth one](ledger-theorem-no-oracle.md). It is simpler than Tachyon. Validators keep every nullifier, and a signer approves a spend by proving that it knows its key.

Superscripts on $h$ are tags. A key $sk$ has $2\sigma$ bits, twice as many as its hash $ak=h^1(sk)$. A note $o=(ak,nk,v,rc,\iota)$ holds that hash, a nullifier key, a value, commitment randomness and its index in the note tree. It has

```math
cm(o)=h^2(h^3(ak,nk),v,rc),\qquad\alpha(o)=h^4(nk,cm(o),\iota),
```

```math
y(o)=h^5(ak,\alpha(o)),\qquad nf(o)=h^6(y(o)).
```

The commitment $cm(o)$ and the *wide nullifier* $y(o)$ have full length. Only the nullifier $nf(o)$ is short.

A transaction $tx$ lists nullifiers $nf_i$, new commitments, a public amount and a memo. A *payment* consists of the following leaves.

- One *spend proof*, with statement $`(tx,rt^{*})`$, where $`rt^{*}`$ is a root of the note tree. Its witness holds notes for the $nf_i$, their Merkle paths to $`rt^{*}`$ and openings of the outputs, and the values must balance.
- One *approval*, the signer's proof, for each input $i$, with statement $(tx,i,y_i)$. Its witness is a pair $(sk,\alpha)$ with $y_i=h^5(h^1(sk),\alpha)$.

We have made two changes: the root $`rt^{*}`$ is no longer part of $tx$, and the wide nullifier $y_i$ is now part of a statement. Both therefore sit in the log in the clear, which costs no on-chain bytes once the log is closed. So the proofs need no *ports*, the values that a proof shares only with its parent, and merges need no predicates on them. The type $id$ names the ledger. Approvals bind no root, and they expire only if $tx$ holds a block height.

A block's statement is a *list* $x$, which holds $n$ sorted transactions and a set of earlier roots fixed by the block height. An object $w$ *passes* for $x$, written $\mathrm{Chk}^g(x,w)=1$, if:

1. $V^g$ accepts $w$ within the caps, and $w$ fits the *room*, a bound on its size fixed by $n$;
2. each live slot holds one node, one whole payment or nothing;
3. the leaves are one payment for each $tx$;
4. each $`rt^{*}`$ is in the set of roots, and $nf_i=h^6(y_i)$ for each input.

Validators test lists as in that ledger, and in particular refuse a repeated nullifier. They also track the *pool balance*, the total value that the notes should hold according to the public amounts.

The signers first draw $U$ uniform keys and publish the $ak_j$. The adversary can then make two kinds of request. $\mathrm{Approve}(j,tx,i,o)$, for a note with $ak(o)=ak_j$, records $(tx,i,o)$ and returns an approval made with fresh randomness, which is then erased. $\mathrm{Reveal}(j)$ returns $sk_j$. The bound on theft needs this fresh and erased randomness, and does not cover signers that derive their randomness from a stored seed. The adversary ends with one accepted ledger of capped length, and wins in either of two events.

- *Sup*, a failure of supply integrity: it shows unspent notes, at distinct indices of the tree, that are worth more than the pool balance.
- *Thf*, a theft: it names $j,o,i$ and a $tx$ of the ledger with $ak(o)=ak_j$ and $nf_i=nf(o)$, although key $j$ was never revealed and $(tx,i,o)$ was never recorded.

We take two lemmas from [the ledger theorem](ledger-theorem-no-oracle.md). Its Lemma 6 says that Sup cannot occur if every $tx$ has a spend witness and there is no collision among the calls of $h$ made by the validator, the claimed notes and the witnesses.

Its Lemma 7 simulates approvals. It assumes that (Z1) the underlying interactive oracle proof (IOP) has a perfect simulator, (Z2) the salted hashes of its columns are pseudorandom, and (Z3) the first digest $d_1$ is unpredictable. Simulation then changes the probability of an event by at most $\zeta$, if the event is decided within the run's time $T$ from the other parties' views, the keys, the records and the oracle tables, without knowing which answers were programmed. To fit this lemma, our approvals salt their columns and hash a fresh nonce into $d_1$ at each grinding try. Their salts and later nonces are independent of the witness and of all other randomness, and (Z1) must cover the clear parts too.

### The block proof

The block proof is an argument $`(P^{*},V^{*})`$ over $`G^{*}`$ for the relation $\mathrm{Chk}^{G^{\circ}}$, with a reader $\mathrm{Rd}$. For any program that makes $c$ queries to $`G^{*}`$ in all, $`\kappa^{*}`$ bounds the probability that $`V^{*}`$ ever accepts a pair $(x,\pi)$ for which $\mathrm{Rd}$, given the queries so far, returns no passing object.

Hash-based proofs have such readers. Take an IOP with round-by-round knowledge error $`\varepsilon^{*}`$, whose extracted *tables* of wire values decode to passing objects. Compile it by the transform of [Ben-Sasson, Chiesa and Spooner](https://eprint.iacr.org/2016/116), with 256-bit digests and with hash inputs tagged as in [the tower](../recursion/short-proof-tower.md), our fixed stack of proofs with one ideal hash per level. We call the result a *format*. By Lemma 4(a) and Theorem 1 there, for every fixed predicate it has

```math
\kappa^{*}=c\varepsilon^{*}+c^22^{-257}.
```

Two details matter. $`V^{*}`$ must itself name the circuit files, its fixed data, against which it checks a proof. And the circuit must force the log to be a forest, because a cycle of stubs would have no top, and so no body to vouch for it. To force this, number the stubs children first, and have each one that is not a top point to a live slot of a parent with a larger number. A live slot's content is then the stubs that point to it.

Closing is worthwhile only if the block proof is short, and our figures rest on the following assumption.

**Assumption (closing format).** At the caps of Section 5, some format with short proofs and a fast verifier is admissible for $\mathrm{Chk}^{G^{\circ}}$ in the sense of Section 4 of [the tower](../recursion/short-proof-tower.md), and fits the tagged BLAKE2b calls of Section 3 there. It has $`\varepsilon^{*}\le 2^{-132}`$, with grinding counted, and its reader reads $2^{26}$ blocks in under $2^{86}$ steps.

### The two games

A classical machine $\mathcal{H}$ stands for the honest parties, such as signers and validators. It calls $g$ and talks to the adversary, and events are decided from its view. It meets the block proof only through two interfaces, and the games differ in what these do.

| | Closed game $\mathsf{C}[G^{\circ}]$ | Open game $\mathsf{O}[g]$ |
|-|-|-|
| $\mathrm{Accept}(x,\pi)$ | Runs $`V^{*}`$ | Shows $(x,\pi)$ to the adversary, who hands in an object $w$ or none. Returns $\mathrm{Chk}^g(x,w)$, or 0 for none |
| $\mathrm{Make}(x,w)$ | Runs $`P^{*}`$, if $w$ passes | Shows $(x,w)$ to the adversary, if $w$ passes. Returns the adversary's answer |

So in the open game the string $\pi$ proves nothing, and a block stands or falls with its log.

### The heuristic

As in Section 5 of [the tower](../recursion/short-proof-tower.md), we state the random-oracle heuristic only for our own games and circuits.

**Heuristic.** Take the example ledger's closed game with the block proof's real hash, or its open game with $G^{\circ}$. Let the game's circuits be fixed, and let none of them, and no test of an interactive verifier, compute that hash. Let no party, proof type or circuit interpret a program. Fix a time $t$ and one of the events Sup, Thf and "Sup or Thf". *Whoever exhibits a machine that causes the event with probability $p$ within time $t$ under the real hash can exhibit one that causes it with probability at least $p$ within time $t$ under a random oracle.*

The time counts the whole game, with grinding capped, and the work of finding the machine. A query is one step, which costs at most the least amortized cost of a call to the real hash. Each event and each $t$ gives a separate instance. The heuristic is neither a theorem nor falsifiable, though the bound on Sup or Thf that follows from it is falsifiable.

We use it twice. The *outer* use treats the block proof's real hash as the oracle $`G^{*}`$ in $\mathsf{C}[G^{\circ}]$. No circuit computes that hash, so there is a recipe for an attacker that uses it as a black box: reroute the attacker's calls to the oracle.

The hand-off passes from $\mathsf{O}[G^{\circ}]$ to $\mathsf{O}[G]$. It does not mention the block proof, but for our machine it comes with no recipe. That machine contains block provers, which work through the code of $G^{\circ}$ gate by gate, so it need never make a call that we could reroute. In both uses the heuristic supplies another machine, and we claim nothing about what the real attacker knows.

The conditions on programs, circuits and verifiers' tests shut out the counterexamples in Section 5 of [the tower](../recursion/short-proof-tower.md), which follow [Canetti, Goldreich and Halevi](https://eprint.iacr.org/1998/011) and [Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118). The latter authors attack proofs that leave some wires uncommitted, as ours do. We also take $h$, $G^{\circ}$ and the outer hash to share no code.

## 3. Theorems

### From the closed ledger to the open one

**Theorem 1 (transfer).** Fix $G^{\circ}$, $h$, $\mathcal{H}$ and an event.

(a) Each adversary $\mathcal{A}$ in $\mathsf{C}[G^{\circ}]$ yields an explicit $\mathcal{B}$ in $\mathsf{O}[G^{\circ}]$, with no oracle, such that their probabilities of causing the event satisfy $`\lvert p_{\mathcal{A}}-p_{\mathcal{B}}\rvert\le\kappa^{*}`$. The time of $\mathcal{B}$ is that of $\mathcal{A}$, the interfaces, a table for $`G^{*}`$ and one run of $\mathrm{Rd}$ for each list that $`V^{*}`$ accepts.

(b) Let $\mathcal{H}$ never call Make, and let it run Accept once on receipt of each pair $(x,\pi)$ that the adversary sends, repeated or not, and at no other time. Let $\mathcal{H}$ and the event otherwise ignore $\pi$, let $`P^{*}`$ prove every passing pair, and let $`V^{*}`$ reject the empty string, as a compiled verifier does when it parses a proof. Then each $\mathcal{B}$ yields an $\mathcal{A}$ with the same probability, whose time is greater by that of $`P^{*}`$ and of one run of $\mathrm{Chk}^{G^{\circ}}$ for each pair.

*Proof.* (a) $\mathcal{B}$ samples $`G^{*}`$ itself, runs $\mathcal{A}$, and plays the interfaces of the closed game. When $`V^{*}`$ accepts a list, $\mathcal{B}$ hands in the object that it has kept for that list, or else reads one and keeps it. When $`V^{*}`$ rejects, it hands in none. The views in the two games agree until $\mathrm{Rd}$ fails.

(b) When $\mathcal{B}$ sends a block, $\mathcal{A}$ at once asks it for the object. If the object passes, $\mathcal{A}$ proves it. Otherwise $\mathcal{A}$ sends the empty string, which $`V^{*}`$ rejects. ∎

Under the conditions of part (b), the closed ledger can therefore be secure only if the open one is, on the same real hash. The hand-off is just our way of arguing that the open one is.

### The open ledger

For supply integrity, we extract every spend witness and add up the values. Theft is harder. From a forged approval, the extractor gets a key $sk'$ with $h^1(sk')=ak_j$. Keys are twice as long as their hashes. So if the extractor has learned nothing about $sk_j$ but $ak_j$, then $sk'$ is very unlikely to equal $sk_j$, and we have a collision.

The danger lies in the reruns. An adversary that leaves key $j$ alone in the main run may ask for it in a rerun, and the extractor could then simply hand $sk_j$ back to us.

Cuts deal with this, because they need no proof. We end every run by cutting away everything but the path to its own theft. A rerun then helps to extract an approval only if it too presents that very approval as a theft. Barring a collision, it has the same victim, and so it has not revealed the key. This carries the argument for depth one to any depth within the caps.

**Theorem 2 (open ledger).** Assume (L), (N), the work factors and, for (b), (Z1)–(Z3). Let $\mathcal{H}$ be the signers and one validator. Then the following hold in $\mathsf{O}[G]$.

(a) $`\Pr[\mathrm{Sup}]\le\mathcal{E}_{\mathrm{all}}`$.

(b) With Reveal allowed at any time, $`\Pr[\mathrm{Thf}]\le I\mathcal{E}_{\mathrm{path}}+\zeta+T/W_0+2U2^{-\sigma}`$.

*Proof.* (a) Let $M$ run the game and list the objects of the accepted ledger. An explanation gives each $tx$ a spend witness at an earlier root. By Lemma 6 of [the ledger theorem](ledger-theorem-no-oracle.md), Sup then shows a collision, and $`\mathcal{E}_{\mathrm{all}}`$ includes the finder that searches for it.

(b) *Simulating the signers.* The event "Thf or a clash" is decided within the run's time $T$, so we may simulate approvals by Lemma 7 of the same page, at a cost of $\zeta$. The queries after an approval's first hold a fresh link, so without a clash they are new and can be programmed. The simulator draws its challenges and messages first. It therefore holds a passing body for each try, as Definition 4 of [the page on merging](../recursion/merging-cutting-proofs.md) requires.

*Cases that need no extraction.* Let Thf name $j,o,i,tx$, and let $u$ be the approval on $(tx,i,y_i)$ in the accepted ledger. The run itself settles three cases.

1. If $y_i\ne y(o)$, these two values collide under the short hash, which has probability at most $T/W_0$. This is why $y_i$ is in the clear: the collision is found in time $T$, without waiting for the extractor.
2. If two of the $ak$ are equal, then $h$ collides or two keys are equal. The latter has probability at most $U^22^{-2\sigma}\le U2^{-\sigma}$.
3. If the first query of $u$ was programmed, then $y_i=y(o_0)$ for a recorded $(tx,i,o_0)$, and $o_0\ne o$. Outside case 1, this gives a collision of $h$.

*Cutting down to one path.* For each input position $i$, we define a program $M_i$. On an unsettled run that names $i$, it keeps only the top at or above $u$, and cuts every slot off the path to this payment. It outputs that object, with the *label* $(ak_j,\alpha(o))$. On any other run it outputs nothing. The object passes $V^G$ without the caps and the room, and the declared heights give the bound $\Delta$.

A witness $(sk',\alpha')$ of $u$ has $h^5(h^1(sk'),\alpha')=h^5(ak_j,\alpha(o))$. So it gives a collision unless $sk'=sk_j$, which we call a *hit*. A clash, a failed extraction and all full-length collisions are paid for by $`\mathcal{E}_{\mathrm{path}}`$, once for each $i$. It remains to bound the hits.

*What the extractor can know.* What Fill returns for $u$ depends only on the main run, on draws that occupy the last site of $u$, and on draws that occupy a site of its parent in one of these runs. Higher nodes affect only whether extraction succeeds. A first query fixes the content of a live slot, and an output of $M_i$ has just one approval for position $i$. So all these draws name $u$ as their theft, and their labels hash to $y_i$.

A label that differs from the main run's is then a collision, which the finder prints. Otherwise Fill agrees with a variant that skips draws with other labels. That variant halts almost surely, and we need no bound on its time. It reads only runs that never reveal $j$, so it depends on $sk_j$ only through $ak_j$.

*Counting hits.* Fix $j$ and the other keys. Let $\Xi(ak,sk')$ be the probability, when $ak_j=ak$, that the run names $j$ and some $i$, and that the variant for $i$ returns $sk'$. For each of the $2^{\sigma}$ values of $ak$, this sums to at most 1 over $sk'$. So a hit at $j$ has probability at most

```math
2^{-2\sigma}\sum_{sk}\Xi(h^1(sk),sk)\le 2^{-\sigma}.
```

Summing over $j$ gives the second $U2^{-\sigma}$. ∎

For the main theorem, count wallets and mergers as part of $\mathcal{A}$. Apply Theorem 1(a), then the hand-off for the event "Sup or Thf", and then Theorem 2.

In this order no rerun involves the reader, which enters only through $T$. Approvals are simulated only once the block provers are gone, which is as well, since nobody could close a log with a programmed stub. So theft needs no further heuristic. The witnesses, however, are extracted from the machine that the hand-off supplies, so the argument does not cover events that read witnesses.

## 4. What the block proof hides

A block proof can also hide the log, and with it the tree of merges and the root that each payment used. Theorem 3 of [the page on unlinkable re-proofs](../zero-knowledge/unlinkable-reproofs.md) gives witness indistinguishability for any hash, and Theorem 2 of [the tower](../recursion/short-proof-tower.md) gives simulation when $`G^{*}`$ is a random oracle. Both hold for any fixed relation. So under their hypotheses they apply to $\mathrm{Chk}^{G^{\circ}}$, if every passing pair $(x,w)$ extends to a satisfying table of a format fixed by $x$. They need a block proof with *masks*, the randomness that hides the witness, and the first needs the compiler of its own page, with salts longer than the digests. The Assumption of Section 2 asks for neither. The two theorems do not need the hand-off. The simulator programs $`G^{*}`$, however, and we grant the Heuristic only for Sup and Thf, so carrying simulation over to a real hash takes a further assumption.

This privacy holds mainly against those who watch only the chain. Anyone may act as a relay, and relays see the trees, cuts, stubs, roots $`rt^{*}`$ and wide nullifiers $y_i$. A payment whose root is orphaned or too old has to be cut.

### Hiding the size means capping it

A format fixed by the list has a fixed room for the log. But a log need not shrink in proportion as its payments are cut, because every merge above a live payment leaves a stub that no cut removes. Take a balanced tree of 4,096 payments, which has about one node per payment, and keep a random share of them. [We compute](../../code/systems/closing-merged-logs/joint_parameters.py) the following averages.

| Payments still live | 50% | 10% | 1% |
|-|-:|-:|-:|
| Nodes per live payment | 1.7 | 3.6 | 6.8 |

At worst there are $\bar{h}+1$ nodes per payment. At the other extreme, every leaf may be a top, with a whole body to check. So with a tight room, cutting an object that passes can give one that does not. We see three options: pad every block to the worst case that the caps allow, let the size of the log show, or go back to the wallet proofs of a refused object and merge them again.

**Open problem.** Is there a design that uses the random-oracle heuristic at only a few levels, lets anyone cut and merge again freely, and hides the tree? Part (b) of the aggregation lemma in [the recursive design's specification](recursive-design-specification.md) describes a similar tension between bounded depth and free merging.

Closing has one more effect. An open ledger could do without declared sizes, by refusing a slot that was already live in an earlier block. Validators who no longer see logs cannot enforce that, so Theorem 2(a) relies on declared sizes.

## 5. Numbers and alternatives

### What the bound gives

We evaluate the main theorem for objects of up to 4,096 payments and 64 levels, with the six-round nodes and the parameters of [the page on merging](../recursion/merging-cutting-proofs.md). The hash $h$ is TurboSHAKE256 with $W=2^{255}$, and digests and commitments have their full 64 bytes. Nullifiers, salts and the nonce in $d_1$ have 32 bytes, for which we take $W_0=2^{127.5}$ and the generic $\zeta=T^22^{-256}$. We put $I=2$ and $c=Q=T$. The figures come from [these programs](../../code/systems/closing-merged-logs/README.md).

The figures are for ideal oracles. In a real system the outer hash would be BLAKE2b, and $G^{\circ}$ would be SHA-256 for the queries of leaves and keyed BLAKE3 for the others, where we [assume that keyed calls act as a random oracle](hash-modes.md).

The bound has two further inputs. The first is the Assumption of Section 2: a block proof with $`\varepsilon^{*}\le 2^{-132}`$ whose reader handles a chain of $2^{26}$ blocks, forks included, in under $2^{86}$ steps. The error is that of [the tower's formats](../short-proofs/tower-inner-protocols.md), and the reader's time is small beside the values of $T$ at which we evaluate the joint bound.

The second is (L) and (N) for our leaves, with the parameters and round errors in Appendix A of the page on merging. Corollary S4 and Proposition S8 of [its complete instance](../recursion/merging-cutting-proofs-instance.md) prove them for leaves with ports, and see a relation only through its sizes, ports and weights. Our approval is the key proof there, with $y_i$ moved from the port to the statement. It then enters the same glue equations as a constant term, and the slot drops its predicate on ports. For the spend proof we need Assumption P of the page on merging with our relation in place of its own: that the relation has gates and glue equations within the sizes stated there. With two inputs, two outputs and paths of 48 steps, [it takes](../../code/systems/closing-merged-logs/relation_sizes.py) 108 calls of $h$, where those sizes allow 304.

As for (Z1), Appendix E of [the end-to-end analysis](end-to-end-theorem.md) proves it for the key proof on the challenges that its prover answers. That is enough. The simulator treats any other answer as a failed try, as in Section 3(e) of [the supplement to the ledger theorem](ledger-theorem-extractor.md), and the proof of Theorem 2(b) asks only whether an approval's first query was programmed. The fresh nonce in $d_1$ is the free 32-byte string that starts the chain of digests in Part 8 of the instance, drawn again at each try of the first round.

With these inputs, [we compute](../../code/systems/closing-merged-logs/joint_bound.py) 115.9 bits: the bound reaches 1/2 at $T=2^{115.9}$. It reaches $2^{-20}$ at $2^{97.6}$. Supply integrity alone has 116.2 bits, and theft alone 117.3. Nearly all of the bound is [extraction error](../../code/systems/closing-merged-logs/joint_parameters.py), with $`\mathcal{E}_{\mathrm{all}}=0.32`$ and $`\mathcal{E}_{\mathrm{path}}=0.07`$ at $T=2^{115.9}$.

The extractor is slow, with $T_L\le 2^{20.7}T^2$ at that $T$, and our proof needs commitments to resist collisions for all of that time. This is why they are twice as long as nullifiers. With 62-byte commitments, [we compute](../../code/systems/closing-merged-logs/supply_theft_bits.py) 114.0 bits for supply integrity even if the digests keep their full length, and with 32-byte commitments 55.5.

[A supplement](closing-merged-logs-bytes.md) spends bytes in the log, which now cost proving time rather than space on chain. Each spend carries its notes' openings as an encrypted witness, under a key that the wallet knows and the extractor reads from the oracle queries. That takes 468 bytes besides the ciphertext, which relays can keep. It allows 32-byte commitments and no declared sizes, at 116.7 bits for supply integrity.

### What closing costs

To price a block proof for logs, we count its work and prove a circuit of that size. The count is for a larger spend than the example ledger's: the group proof of [the logged design](logged-design.md), which also proves absence from pruned nullifier sets, with 128 lookups in them, two for each of 64 epochs. The design's own least capacity is 128 epochs. We test its rows by polynomial multipliers, as in our leaves, where the design uses [a random modulus](../short-proofs/random-modulus-rows.md). We allow room for one node per payment.

The circuit's main job is to derive the challenges, which are long vectors, 0.40 MB per payment in all, and to fold them into native values. Suppose that they all come from keyed BLAKE3, the leaves' included, at 64 bytes of output per hash call. [We count](../../code/systems/closing-merged-logs/closing_counts.py) 6,354 calls: 4,630 for the spend, 1,659 for the node, and the rest for the approvals and the statement. There are also about 483,000 field products. SHA-256 outputs only 32 bytes per call, so keeping it for the leaves would bring the calls to about 11,000.

[A circuit with these calls and products](../../code/systems/closing-merged-logs/load/), though not the wiring of Chk, takes the wide BLAKE3 prover of [the cell design](cell-design.md) 216 ms per payment on one core of a Xeon 8488C, at a round error of $2^{-132}$ and without masks. In a circuit of calls alone, a call takes 5.4 µs, which would make 34 ms. The rest is due to the products, for which that prover has little room beside each call. With the random modulus, the count is 2,337 calls and about 588,000 products. These take 222 ms per payment, and the calls alone would take 13 ms.

The circuit timed at 216 ms holds four payments. One proof for 910 payments needs a circuit about 230 times as large, and below we take the time per payment to carry over. Each competing block needs a new block proof.

We compare two other ways to reach one proof per block with a bounded number of oracles. The first [verifies every wallet proof inside the block proof](../recursion/masked-wallet-aggregation.md), which is [the tower](../recursion/short-proof-tower.md) at depth 2. The second, [*ranked merges*](../short-proofs/short-tower-block.md), stacks recursive merge proofs up to a cap, with each rank under its own tagged hash. Its formats are in Section 2 of [the page on composing a short block proof](../recursion/terminal-proof-joins.md).

The three have different wallet proofs and ledgers, so the comparison is rough. Costs are measured on one core. The log's merging figures are [those of the prototype of merging](../../code/recursion/oracle-free-merging/tests/bench.out), whose spends make two lookups rather than 128, except that we count the log's bytes for our ledger. The middle column comes from [the runs of the masked proof's prototype](../../code/recursion/masked-wallet-aggregation/prototype/summary.out). In the last, the time for a block adds [one full batch of wallet proofs](../../code/shared/wallet-proof/batch/times.out) to [one merge proof of each rank and the block proof](../../code/short-proofs/recursive-backend-block-proof/ranked/make.out).

| | Closed log | Wallet proofs under one masked proof | Ranked merges |
|-|-|-|-|
| Hashes treated as oracles, for supply integrity | 2, one of them rewound | 2, or 3 with proofs of absence | The cap plus 4, or plus 5 with proofs of absence |
| The signing device | Proves | Signs | Signs |
| Commitment | 64 bytes | 32 bytes | 32 bytes |
| Block proof | 369 kB for 4 payments, in the run above | 152 kB at 910 payments, 171 kB at 4,096 | 62 kB |
| Merging without the wallet proofs | 52 ms, plus 0.77 ms per payment | Not possible | 0.30–0.32 s, two deep in a mempool at cap 3 |
| Handed on by a merger, besides transactions | 0.2 MB, plus 1.4 kB per payment | All wallet proofs | 107–121 kB |
| Proving for a block, per payment | 216 ms | 16 ms at 910 payments, 14 ms at 4,096 | 8 ms at cap 3 and 910 payments |

The middle column's bound on theft treats one more hash as an oracle (Section 5 of the tower). It is also the only one of the three with a quantum bound (Theorems 1 and 3 there). That bound is in an ideal model, and needs quantum RAM and caps that no rule enforces. Its account of time is proved for the top mode and sketched for the lower ones.

The log's advantage is depth: it allows 64 levels of merging on two oracles, where ranked merges need an oracle for each level. At a cap of 64, they also need 61 more merge proofs per block. At the 0.30 to 0.55 s of the measured ranks, this brings their 8 ms to 28–44 ms per payment at 910 payments, merging included. So closing a log is slower than both alternatives. It would come close to ranked merges of the same depth only with a prover in which the products cost little beside the calls.

## 6. Related work

[Drake, Khovratovich, Kudinov and Wagner](https://eprint.iacr.org/2025/055) make a transfer like that of Theorem 1 for a single proof, in their hash-based multi-signatures. They design the signatures so that no hash is both a random oracle and a circuit. The log's hash is both, which is why we need the hand-off.

[Bartusek et al.](https://eprint.iacr.org/2019/997) show obstacles to applying Fiat–Shamir to Kilian's argument with any real hash, and [Fenzi](https://eprint.iacr.org/2026/1838) extends the attack of Khovratovich, Rothblum and Soukhanov to statements generated by programs. [Abdolmaleki, Campanelli, Dao and Khoshakhlagh](https://eprint.iacr.org/2025/2037) study extraction from recursive proofs when the attacker has seen simulated ones, which is the situation that Theorem 2(b) meets for logs.

Within these notes, Theorem 1(a), the games and the heuristic follow Theorem 1 and Section 5 of [the tower](../recursion/short-proof-tower.md). The cases, labels and count of hits in Theorem 2(b) follow Theorem 4 of [the ledger theorem](ledger-theorem-no-oracle.md), which treats depth one.
