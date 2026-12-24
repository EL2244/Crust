# Feed-forward notes: shielded payments with no hash in any circuit

A spend in the style of Zerocash is mostly hashing. Inside a circuit it opens a note commitment, climbs a Merkle tree and derives a *nullifier*, the value that marks the note as spent. If the proof system is built on the same hash, then the analysis treats as a random oracle a function that the circuit spells out gate by gate. Can a shielded ledger call its hash only from outside the circuit?

It can, if the payee sends the payer a private *invoice* for every note. In the ledgers we construct, every proved statement is field arithmetic. This allows us to prove *supply integrity*, meaning that no value is created, for the entire ledger in the random-oracle model, against both classical and quantum attackers. With parameters for which the supply bound remains under 1 up to $2^{127}$ classical or $2^{62}$ quantum queries, a payment occupies roughly 14 kB, or 30 kB once hash-based signatures are included. Extending this to $2^{126}$ quantum queries brings a payment to 37 kB, or 97 kB with signatures. The larger costs lie elsewhere. Wallets must be stateful and download every note, and each spend requires some party to do work linear in the number of notes ever created.

## The idea

A hash-based proof begins with the prover committing to its witness. The verifier checks that commitment directly, outside the circuit. Now let the payee make this first move early, when it asks to be paid, and finish the proof only when it spends. The note is then the beginning of its own spending proof.

Start with notes that all have the same value, and work modulo 101. The payee picks a random number $\mu$, say 30, and commits to it under a digest $h$. It hashes $h$ to a number $X(h)$, say 50, and sends the invoice

```math
\alpha=\mu+X(h)=80.
```

We call this *feeding forward*, since $\mu$ is added to a hash that depends on $\mu$. The payer puts 80 on the ledger, as a new *row* of a public *table*. To spend, the payee shows $h$, which serves as the nullifier. Everyone computes $X(h)=50$ for themselves, and the payee proves that the committed number plus 50 is some row of the table.

That statement contains no hash. Nor does it point to a row, even for the payer, since every row is 50 more than something. And the row is hard to spend twice. A second nullifier $h'$ would have to commit to $80-X(h')$, but a digest fixes its contents before its own hash is known, so each try is a 1-in-101 guess.

Values need one more step. The payee also commits to a random mask $u$, say 7, and includes it in the invoice. A payment of 5 is posted as $c=5+7=12$. The payer removes the mask inside its proof to show that its transaction balances, and the payee later does the same. Something must force them to use the same mask, or a payer who claimed the mask 8 would pay 4 for a note worth 5.

So read the invoice as a line, $\alpha+u\chi=80+7\chi$. The payer commits to this line, derives a challenge $\chi$ from the commitment, say 10, and posts the line's value there, $Z=49$. The row is now $(\chi,Z,c)=(10,49,12)$, and the spend proves that some hidden row has

```math
Z=\mu+X(h)+u\chi.
```

A payer who commits to $79+8\chi$ instead lands on the payee's line only if $\chi$ happens to be 1. Our first ledger has a field of $2^{272}$ elements in place of 101, so that $Z$ takes 34 bytes.

One difficulty remains. A spend *opens* the commitment only in part, which shows nothing of $\mu$ or $u$, but two different openings give them away. And a transaction may fail to reach the chain and need a retry. So $h$ covers 16 independent *copies* of the commitment, and each attempt opens a fresh one. Nobody checks that the copies agree. A cheat who fills them with different numbers only gets more guesses, and the field is large enough to absorb that.

Starting the proof early and feeding forward both come from [Baum et al.](https://eprint.iacr.org/2026/109), who use them to take a hash out of the circuit of a blind signature. The pattern around them is that of [Jivanyan](https://eprint.iacr.org/2019/373)'s Lelantus, where the spend shows a serial number and the verifier, following [Groth and Kohlweiss](https://eprint.iacr.org/2014/764), subtracts it from every commitment. [Lu, Au and Zhang](https://eprint.iacr.org/2018/857)'s linkable ring signature masks each key with the hash of a one-time public key. A signature shows that public key, and its hash is removed from every key of the ring. [Wang, Chen and Ma](https://eprint.iacr.org/2019/371) do this for any ring signature whose keys are nearly uniform in a group. Our ledger model follows [Ben-Sasson et al.](https://eprint.iacr.org/2014/349)'s Zerocash.

## What it gives and costs

We build two ledgers. In the first (Sections C to E), each wallet proves its own transaction. In the second (Section F), up to 1,024 wallets run an interactive session with an untrusted *aggregator*, which makes one pass over the table for all of them. Such a batch is posted either in *clear form*, with the wallets' messages, or in *compressed form*, with a proof about them.

The figures here are for [profile P1](../../conventions.md#security-bounds), which has an error of $2^{-128}$ per round and 256-bit digests. Section I also gives profile P2, with $2^{-256}$ and 384 bits.

**Supply integrity** (Theorems 2 and 5). Take single transactions or clear batches, and let everyone be corrupt. After $Q$ classical or $q$ quantum queries, the probability that the unspent notes are worth more than issuance, less fees and public payouts, is at most

```math
Q2^{-128}+Q(Q+1)2^{-256}\qquad\text{or}\qquad 6q^2\max(2^{-128},q2^{-255}).
```

It takes $2^{62.7}$ queries for the quantum bound to reach 1, while the matching bound for our P2 sets, which keep the round error at $2^{-262}$, gets there at $2^{126.8}$. At P1, compressed batches obey the same bounds by Corollary 2, if all allowed parameters lie in the range of Lemma 7(b). The classical oracle lemma, the ledger's accounting and individual steps of these proofs are proved in Lean (Section I), whereas the quantum bounds are proved on paper.

**Privacy** (Theorems 3 and 6). A spend hides its row, even from the payer who created that row, and it hides the values paid between honest parties. For this, each copy must be opened at most once and each invoice used at most once, and the wallet must read the true table without showing which row it needs. A value stays secret only while its invoice does, and a retry shows the same nullifier as the first attempt.

**Spend authority** (Theorems 4 and 7). As long as each copy is opened only once, its opening acts as a one-time signature, and prevents theft without any signature scheme. The *signed variant* of Section H also hashes a fresh public key into $h$, much as [Ruffing, Thyagarajan, Ronge and Schröder](https://eprint.iacr.org/2018/612) use one as a serial number. Signing under this key prevents theft however often a copy is opened (Proposition 5).

The proofs of privacy and spend authority cover classical attackers, and transactions whose inputs all have one holder.

Here is the *reference payment*, with two inputs, a payee and change, against a table of $2^{26}$ rows. We [compute](../../code/systems/feed-forward-notes/totals.py) the sizes and measure the times on one core (Section I).

| Per payment | Single transaction | Clear batch of 1,024 | Compressed batch of 1,024 |
| --- | --- | --- | --- |
| Size, unsigned | 14.3 kB | 14.3–18.1 kB | 6.3–10.0 kB |
| Size, signed with SLH-DSA-128s | 30.2 kB | 33.9 kB | 25.9 kB |
| Validator's time, signed | 0.5 s | 1.5 ms | 1.0 ms |

A range's lower number applies to inputs made together that share one opening. The point of comparison is [Tachyon](../../01-tachyon.md), a curve-based protocol put forward as the next one for Zcash. For it we [estimate](../../code/shared/tachyon-sizes) 7.0 kB when a payment stands alone, and 0.77 kB on chain after its proof is merged with the rest of a full block.

The 0.5 s is one pass over a table of 5 GB, which is nearly all of that validator's work. A batch's validator avoids the pass by checking the aggregator's result against a secret linear *sketch* of the table, which adds an error of about $2^{-128}$ per check (Lemma 6). The same trick cuts the pass for a single transaction to 6 ms, if the transaction carries a hint of 1.8 kB for each of its two inputs.

Section H goes through where the construction falls short, and three of those limits stand out.

- **Every note needs an invoice.** A classical scheme needs some shared secret or public-key step to hide values well. With the oracle alone, an observer with unlimited computation needs only quadratically more queries than the honest parties make (Proposition 8). But a message from the payee for each note is our construction's own cost, and Tachyon needs none.
- **Wallets must remember.** A restored or cloned wallet can open a copy twice, which shows the row and its value and, without a signature, allows theft. Sixteen openings that never reach the chain freeze an unsigned note, and paying one invoice twice destroys a note. So no variant gives a [stateless wallet](../../goals.md#r39), one that behaves the same after its files are lost, rolled back or copied.
- **The table only grows.** At 100 payments per second, $2^{26}$ rows last four days. Every wallet downloads every row, to keep its own rows secret, and the wallet that proves a single transaction makes its own pass over all 5 GB. Section G explores a way to read only 1/253 of the table for a spend, which is still linear, has no privacy theorem and, with the one commitment that we have for it, takes a proof of 0.58 MB per input. Proofs do not merge, and pruning is open.

Our prototype runs the batch ledger at P1, in both forms and with or without signatures (Section I). [The hash-based ring signature](../keys/hash-ring-signature.md) comes with a working relative of the single transaction. That construction has eight copies, dummy inputs and several invoices per note.

## A. The oracle model and the database lemma

Our supply proofs share one plan. We look at the oracle calls made in a game, name a few coincidences without which nobody can cheat, and show that each new call is unlikely to produce one. If the coincidences are described without reference to the order of the calls, then the same counting bounds quantum attackers too.

### Oracles

Logarithms are base 2, and $`[n]=\{1,\ldots,n\}`$. Seeds have $\kappa$ bits, while digests, salts and keys have $\nu$ bits. There are three kinds of oracle.

- $H$ returns digests.
- The *challenge oracles* $X,X_1,X_c,\ldots$ return uniform elements of stated finite sets. A challenge *with $z$ zero bits* includes a small proof of work, called grinding: its input has a counter, its output has $z$ more bits, and it is *valid* only if these are zero.
- The *expanders* $P,G_0,G_1,G_m,G_s$ stretch a secret into tree nodes, streams, tags, masks and a wallet's randomness. The supply proofs fix them to arbitrary functions, and the bounds hold for each choice.

They are independent random oracles, obtained from one by domain separation. Every input names its type and has a unique encoding. Its length is fixed by the type, the table's shape and the transaction's *arity* (its numbers of inputs and outputs), and verifiers reject other lengths.

A query of any length counts once, so a real hash would need an internal state of at least $\nu$ bits. Our bounds are for the ideal oracles. Carrying them over generically to an iterated hash would add a term quadratic in the classical queries, to the privacy bounds as well. For quantum queries, [our bound for a sponge](../quantum-proofs/sponge-quantum-indifferentiability.md) of capacity $c$ (Remark 3 there) doubles the attacker's queries and adds about $22s^{3/2}2^{-c/2}$ to the square root of the supply bound, where $s$ counts the attacker's calls to the permutation once and the verifier's at most twice.

### Databases

Given a Merkle root and a list of hash calls, one can look up the root's preimage, then the preimages of the two digests inside it, and so on down to the leaves. We want to read everything that an attacker has committed to in this way.

The *class* of an $H$ input is its type together with its tweak. The tweak is the tree's name and level for a Merkle node, the step number for a hash chain, and $(\mathsf{iv},j,y)$ for the seed commitments of Section C. A *pointer* is a position in an input that holds a digest, and it names the class that the verifier expects there. Our constructions obey three rules.

1. Classes are ordered, and a pointer in an $H$ input names a lower class.
2. No input has more than two pointers of one class. Longer lists of digests enter through chains or through binary trees of fixed depth.
3. When one challenge must follow another, the earlier one is hashed in as raw data.

A *database* $\mathcal{D}$ is a finite set of input and answer pairs for $H$ and the challenge oracles. An input *links* to an entry if one of its pointers names the entry's class and holds its digest. A *collision* is two entries of one class with one digest. In a database without collisions, the *closure* of an input is the set of entries reached by following links.

An *edge* is one way to be lucky in a challenge, such as "the witness committed under this input is false, and yet the answer lets it pass". Formally, it has one or two challenge inputs as its *support*, and a predicate that reads only these inputs, their answers and their closures. It does not hold if $\mathcal{D}$ lacks one of these inputs, or a preimage that its definition needs. Its *density* is the probability that a fresh answer makes it hold.

A database is *bad* if it has a collision or some edge holds, and *good* otherwise. Let $\delta(t)$, nondecreasing, bound the probability that a new challenge input with a uniform answer makes a good database of $t$ entries bad.

**Lemma 1 (database lemma).** Take a game whose winner is decided by a classical deterministic verifier. Suppose that every database containing the verifier's pairs on a winning output is bad. Count the verifier's queries with the adversary's.

(a) A classical adversary with $Q$ queries wins with probability at most $`\sum_{t<Q}\max(\delta(t),2t2^{-\nu})`$.

(b) A quantum adversary with $q$ sequential queries wins with probability at most $6q^2\max(\delta(q),2q2^{-\nu})$.

(c) In a classical run, let $`\mathcal{E}_0`$ be the event that an answer of $H$ equals the digest of an earlier entry of its class, or the content of an earlier pointer of its class. Then $`\Pr[\mathcal{E}_0]\le Q^22^{-\nu}`$, and outside $`\mathcal{E}_0`$ the closure of a query never changes after the query.

*Proof.* Add a new input $x$ with a uniform answer to a database of $t$ entries. Suppose first that $x$ is an $H$ input. Each entry offers at most two targets in the class of $x$: its digest if it has that class, and otherwise at most two pointers. Unless the answer hits one of these $2t$ targets, no collision arises and no closure changes, so no edge changes. If instead $x$ is a challenge input, nothing links to it, so old edges and collisions stay. Hence good turns bad with probability at most $\max(\delta(t),2t2^{-\nu})$. Since collisions persist, bad turns good with probability at most $2t2^{-\nu}$.

For (a), sample the oracles lazily. The empty database is good and a winner's final database is bad, so some new query turns good to bad. For (c), sum $2t2^{-\nu}$ over $`t<Q`$.

For (b) we use [Zhandry](https://eprint.iacr.org/2018/276)'s compressed oracle, which answers quantum queries from a superposition of databases. Pad all inputs to one length and all answers to $n_0$ bits. A query to a truncated oracle is one query to the padded oracle, with the spare answer register in uniform superposition. The lifting lemma of [Chiesa, Manohar and Spooner](https://eprint.iacr.org/2019/834), in the form of Lemma K4c of [our lemmas for quantum queries](../quantum-proofs/quantum-oracle-kit.md#one-query-at-a-time), bounds the probability that the measured database is bad by $6q^2$ times the larger of the two flip probabilities above. Its term $\eta$ is zero, since the set of bad databases is fixed in advance. Let the verifier, which is classical, read all $n_0$ bits of each answer. Then by Lemma K4e of that page, the database contains the verifier's pairs except with probability $2q2^{-n_0}$. Neither the game nor the flip probabilities depend on $n_0$, so we may let it grow. ∎

Lean proves parts (a) and (c), and the two flip probabilities that part (b) uses, from the rules on classes and pointers (`database_classical`, `early_bound`, `closure_frozen`, `good_to_bad` and `bad_to_good`). The step to quantum queries is proved on paper.

Part (b) needs answers that are bit strings, so an element of a prime field, or a position in Section F, is read by reducing a long block of bits. With 128 spare bits per element and at most $2^{24}$ elements per answer, $\delta$ grows by a factor below $1+2^{-103}$, which we ignore.

## B. Feed-forward notes over any commit-and-prove scheme

The note works with any commit-and-prove scheme whose commitment is a digest, so we first analyze it apart from the proof system. We will find that someone who proves only true statements needs one of three coincidences to create value.

Let $F$ be a finite abelian group, and let $X$ and $X_1$ return elements of $F$. Let $U$ be a set of *slopes*, with a product $u\chi\in F$ such that $u0=0$ and $\chi\mapsto u\chi-u'\chi$ is a bijection of $F$ for $u\ne u'$. Any subset of a field $F$ will do. A pair $(\alpha,u)$ is the *line* $\chi\mapsto\alpha+u\chi$, and two different lines meet in at most one point. A note's life has three steps.

1. **Invoice.** The payee commits to a uniform $\mu\in F$ under a digest $h$, and gives the payer $\alpha=\mu+X(h)$.
2. **Payment.** The paying proof commits to a line $(\alpha',u')$ under a digest, draws $\chi=X_1(\xi)$ from an input $\xi$ that holds this digest, and proves $Z=\alpha'+u'\chi$. The new row is $(\chi,Z,c)$, and its value is a fixed function $\mathrm{val}(c,u')\ge 0$.
3. **Spend.** The payee shows $h$ as the nullifier, and proves that a hidden row has $Z=\mu+X(h)+u\chi$ for a hidden slope $u$. The verifier evaluates $X(h)$ itself.

In Section C the slope masks the value, and the payee commits to it under $h$ beside $\mu$, as in the small case. In Section F the slope is the value itself, and $h$ does not commit to it. In both, the table is padded to its full size with zero rows.

### Three coincidences

Since nobody checks that the copies agree, a digest binds its maker only to a list of *candidates*. Each $h$ has a set $\mathcal{C}(h)\subset F\times U$ of at most $g_L$ pairs $(\mu,u)$, among which $\mu$ takes at most $g$ values. If $h$ does not commit to the slope, then every slope is a candidate, and $g_L$ is much larger than $g$. Each $\xi$ has a set $\mathcal{C}'(\xi)$ of at most $g'$ lines. Put $\gamma=\max(g^2,g_Lg')$.

Once $X(h)$ has been queried, the *lines of $h$* are the $(\mu+X(h),u)$ for its candidates, and its *points* are the values $\mu+X(h)$. These are the coincidences.

- *Share*: two different $h$ have a common point. One row could then be spent under two nullifiers.
- *Meet*: a line of some $h$ and a different line in $\mathcal{C}'(\xi)$ agree at $X_1(\xi)$. A row could then be spent for a value other than the one paid.
- *Pad*: 0 is a point. A row of padding could then be spent.

**Lemma 2 (feed-forward).** Add a new input $X(h)$ or $X_1(\xi)$ to $t$ entries that have none of the three events. Suppose that the candidate sets of all these inputs do not depend on the new answer, and that those of the old inputs do not change. Then one of the events arises with probability at most $\gamma(t+1)/|F|$.

*Proof.* We count the answers that cause an event. Let the new input be $X(h)$. An old $X$ entry has at most $g$ points, and each of them, with each of the $g$ values of $\mu$, gives one answer that causes Share. An old $X_1$ entry has at most $g'$ lines, and each of them, with each of the $g_L$ pairs, gives at most one that causes Meet. At most $g\le\gamma$ answers cause Pad. If the new input is $X_1(\xi)$, an old $X$ entry gives at most $g_Lg'$ pairs of different lines, and each pair meets at most once. ∎

Lean proves this lemma as `feed_forward`.

Barring Share, an invoice determines $h$, but further data under $h$ can still differ from one candidate to the next. This is why the nullifier must be $h$ itself. If it were a value committed under $h$, each copy could hold the same $\mu$ beside a different nullifier.

### From coincidences to supply

The ledger keeps an integer $\mathsf{pool}$, which is issuance minus *exits*, meaning fees and public payouts. It would be too weak to ask only that $\mathsf{pool}$ stay nonnegative, since a counterfeiter could withdraw what backs other people's notes. So our game also counts notes that could still be spent.

**Supply game.** The adversary outputs a sequence of ledger operations, which is run from the empty state, and a set of *claims*. A claim is a note, computed by the honest algorithm from randomness of the adversary's choice, together with a ledger row on its line. The claimed nullifiers must be distinct and unused. The adversary wins if the claimed values sum to more than $\mathsf{pool}$. This covers forks and earlier times, since each has its own sequence of operations.

A ledger keeps $F$, $U$, $\mathrm{val}$, the commitment's parameters and one set of nullifiers for its life. It may change how it lays out the table for proofs, as long as the layout is hashed before every challenge about membership and the bounds take the largest values allowed. This is safe because $h$, $X(h)$ and $\mathcal{C}(h)$ do not depend on a row's position.

We call a ledger with claims *extracted* if the statements proved on it are true of some candidates. That means three things.

1. Every row has $\chi=X_1(\xi)$ and a *creation line* $(\alpha',u')\in\mathcal{C}'(\xi)$ through $(\chi,Z)$, which defines its value.
2. Every accepted input and every claim has a nullifier $h$, a pair $(\mu,u)\in\mathcal{C}(h)$ and a row, earlier or zero, with $Z=\mu+X(h)+u\chi$. It counts as $\mathrm{val}(c,u)$. All these $h$ differ.
3. Every operation balances over the integers.

**Lemma 3 (accounting).** In an extracted ledger without Share, Meet and Pad, every input and claim has a real row and that row's value, no row is used twice, and the claims sum to at most $\mathsf{pool}$.

*Proof.* The zero row would give $\mu+X(h)=0$, which is Pad. On a real row the spender's line and the creation line agree at $\chi$. Without Meet they are the same line, so the values agree. Two uses of one row both have the point $\alpha'$, so without Share they would have the same $h$. Hence each operation keeps $\mathsf{pool}$ equal to the total value of the unspent rows, and the claims use distinct unspent rows. ∎

**Theorem 1 (supply, for any commit-and-prove scheme).** Take a classical run of the supply game with $Q$ queries, counting those made by the ledger and in checking the claims. Let $\mathcal{C}(h)$ and $\mathcal{C}'(\xi)$ be computed, by any rule that respects the bounds $g$, $g_L$ and $g'$, from the record of queries before the first one that contains $h$, or the digest in $\xi$. If $\xi$ holds no digest, as for a mint, $\mathcal{C}'(\xi)$ is computed from $\xi$. If the output is extracted except with probability $\varepsilon_p$, the adversary wins with probability at most

```math
\varepsilon_p+\frac{\gamma Q(Q+1)}{2|F|}.
```

*Proof.* The candidate sets are frozen at or before the queries $X(h)$ and $X_1(\xi)$, so only these queries can create an event. Sum Lemma 2 over $`t<Q`$, and apply Lemma 3. ∎

Lean proves Lemma 3 as `accounting` and Theorem 1 as `supply`, where the bound $\varepsilon_p$ on a failure of extraction is a hypothesis, as it is here. With one candidate and one query, a claim on a zero row attains the bound (`pad_attack`). Theorems 2 and 5 remove that hypothesis for our two schemes. They read the candidates from closures, which makes Share, Meet and Pad into edges.

The square in the bound is why the field is so large, and a birthday attack on our ledger shows that it belongs there. In Section C, $h$ is the root of a Merkle tree over $k$ copies, and a spend shows one copy with its path.

**Proposition 1 (the square is needed).** In the ledger of Section C with $k\ge 2$ and $|F|\le 2^{2\nu}$, $O(|F|^{1/2})$ queries spend one row twice with constant probability.

*Proof.* Make two honest copies with the same $u$. For each, vary the top sibling of its path freely, which gives a new $h$ and a new point for two queries. After $|F|^{1/2}$ tries on each side, two points agree with constant probability. Pay that invoice, and open both copies. ∎

## C. The single-transaction ledger

Our first commit-and-prove scheme is the VOLE-in-the-head system of [Baum et al.](https://eprint.iacr.org/2023/996), with the single seed tree and the grinding from [a later paper by Baum et al.](https://eprint.iacr.org/2024/490) [Note 000006](../../../000006-faest/README.md) describes the same system in FAEST, and also extracts the witness from the prover's hash queries without rewinding. In this section, addition is XOR unless integers are named. $F$ is a binary field, $U$ is the set of 56-bit strings in $F$, and $\mathrm{val}(c,u)$ is the integer with bits $c+u$. The proof works over a second binary field $K$, which has 160 bits at P1.

### Committing with seeds

To commit to a bit string $w$, expand two seeds into streams $r_0$ and $r_1$, and publish the seeds' hashes with the *correction* $C=w+r_0+r_1$. Later the verifier picks a bit $\delta$ and is shown the seed that is not number $\delta$. If $\delta=0$ it learns $r_1$, and if $\delta=1$ it learns $C+r_0=r_1+w$. Either way it holds $r_1+\delta w$, which hides $w$ and yet depends on it in a way that can be checked. Both answers together would give $w$ away, and this is why a commitment is opened only once, like [a presignature in note 000006](../../../000006-faest/README.md#single-use-of-presignatures).

The real commitment uses $N=2^{\ell}$ seeds in place of two, and repeats this in $\tau$ *lanes* (FAEST's *repetitions*). At P1 there are 15 lanes of 256 seeds.

**Seed trees** (also used in Section F). The seeds $`x_{jy}`$, for $j\in[\tau]$ and $`0\le y<N`$, are the leaves of a tree with a uniform root and a uniform $`\mathsf{iv}\in\{0,1\}^{\nu}`$. A node with value $x$ has the children $P(\mathsf{iv},\mathsf{node},x)$. The top $\ell$ levels branch on $y$, and below them lies a balanced tree over the lanes. Put $`\mathsf{com}_{jy}=H(\mathsf{iv},j,y,x_{jy})`$ and $`\mathsf{hc}=H(\mathsf{iv},(\mathsf{com}_{jy}))`$.

A challenge $`\Delta=(\Delta_1,\ldots,\Delta_{\tau})`$ names one seed in each lane to stay hidden. The tree is *opened* at $\Delta$ by showing the *co-path*, the least set of nodes that covers exactly the other leaves. To keep openings short we allow only the set $\mathcal{A}$ of those $\Delta$ with at most $T$ co-path nodes, a fraction $`p_{\mathcal{A}}`$ of them all. An answer of $`X_{\Delta}`$ is valid if it has $`z_{\Delta}`$ zero bits and $\Delta\in\mathcal{A}$.

**Segments.** Before it is opened, one tree can commit to several strings at different times. This is what lets the payee pause its proof. To commit to a *segment* of bits $w$ under a label $\sigma$, take the *streams* $`r_{jy}=G_0(\mathsf{iv},j,y,x_{jy},\sigma)`$ and the corrections $`C_j=w+\sum_yr_{jy}`$. A note's first segment has the label $\mathsf{pre}$. Every other label holds the segment's type and level, the table's shape, the arity (in the final segment only) and a fresh salt, and only the salt is sent. The corrections of a segment together have at least $\nu$ bits.

**VOLE values.** Let $y_s$ be the bits of $y$. For each lane $j$ and each bit position $s$, put

```math
w_j=C_j+\sum_yr_{jy},\qquad V_{j,s}=\sum_yy_sr_{jy},\qquad\Omega_{j,s}(\delta)=\sum_{y\ne\delta}(y_s+\delta_s)r_{jy}+\delta_sC_j.
```

Here $w_j$ is the string that lane $j$ really commits to. The prover knows $`V_{j,s}`$ from the start, and the verifier can compute $`\Omega_{j,s}(\delta)`$ without seed $\delta$. As with two seeds,

```math
\Omega_{j,s}(\delta)=V_{j,s}+\delta_sw_j.\qquad(1)
```

Now fix $\ell\tau$ elements of $K$ that are independent over $`\mathbb{F}_2`$, one for each $(j,s)$, and use them as weights to add these equations. Then $\Delta$ becomes an element of $K$, and $V$ and $\Omega(\Delta)$ become vectors over $K$ with one entry for each committed bit. If all lanes hold the same $w$, we get $\Omega(\Delta)=V+\Delta w$, the correlation known as vector oblivious linear evaluation, or VOLE.

### Notes and the ledger

**Note.** The payee draws $a=(\mu,u)$ and a *credit key* $`\mathsf{ck}\in\{0,1\}^{\nu}`$. It makes $k$ seed trees, the copies. In each it commits to $a$ under $\mathsf{pre}$ and computes the digest $l=H(\mathsf{hc},C^{\mathsf{pre}})$. Then $h$ is the root of the Merkle tree of depth $\log k$ over these $k$ digests, placed in a uniform secret order. The invoice $(\alpha,u,\mathsf{ck})$ goes to one payer over a private authenticated channel.

**Ledger.** The ledger holds the table, the set of nullifiers, $\mathsf{pool}$ and the closed cycles, which we describe below. Issuance is modeled by **Mint** $(\alpha',u',v)$, for $`v<2^{56}`$. It puts $\chi=X_1(\mathsf{mint},\alpha',u',v)$, appends the row $(\chi,\alpha'+u'\chi,v+u')$ and adds $v$ to $\mathsf{pool}$.

**Expiry** (also used in Section F). A spend hides among a *prefix* of the table. A prefix ends at a block, whose height is hashed with the prefix's length, and a transaction or batch is accepted only within $w_e$ blocks of the prefix that it names. This only adds a check, so the bounds below hold with or without it.

**Credit rule.** Each new row carries a 128-bit *tag*, which an honest payer sets to $\mathsf{tg}=G_1(\mathsf{ck},\chi,Z,c)$. The ledger does not check it, and for a mint, whatever authorizes the issuance must cover it. The payee *credits* a row that has this tag and lies on its line, and among several such rows it credits one of largest value.

The tag stops a stranger from testing a guess $v$ at a row's value. The guess gives $u=c+v$ and $\alpha=Z+u\chi$, and dust paid to that pair lies on the payee's line exactly if the guess is right. Without the tag, the payee's reaction could give that away.

### Selecting a hidden row

A spend must show that the row which it computes from its note is in the table, and it cannot climb a Merkle tree to do so. Instead the whole table enters one constraint, as public coefficients. A challenge compresses each row to one element of $K$, and the prover selects its own element with *one-hot* vectors, which hold a single 1. With $D$ vectors of length $A$ it can select among $A^D$ rows, so four vectors of 91 bits cover $2^{26}$.

That constraint costs the verifier a pass over the table. Many spends can share most of this work by first *folding* the table $d$ times. Each fold halves it, replacing every pair of neighbors by a random combination of the two. Before the fold's challenge is drawn, a spender commits to the difference within its own pair, which is all that it needs to follow its entry into the smaller table. One run of these challenges is a *cycle*.

**Cycles.** A *shape* is $(d,A,D,M)$, with $D\ge 2$. It has room for $R=2^dA^D$ rows and for $M$ spent inputs, where $M$ is a power of two. A cycle pads a prefix of $R'$ rows with zero rows, giving $E^{(0)},\ldots,E^{(R-1)}$. Write an index as $`i=\sum_{l=1}^d\beta_l2^{l-1}+2^di_d`$, and put $i_l=\lfloor i/2^l\rfloor$. The folds use up the bits $\beta_l$, and one-hot vectors $e_1,\ldots,e_D$ give the base-$`A`$ digits of $i_d$.

Cut the bits of a row $E$ into $n_E$ elements $`E_1,\ldots,E_{n_E}`$ of $K$, and put $`\varphi_{\rho}(E)=\sum_s\rho^{s-1}E_s`$. Challenges $\rho_0,\ldots,\rho_d\in K$ give the folded tables

```math
F_0[i]=\varphi_{\rho_0}(E^{(i)}),\qquad F_l[x]=F_{l-1}[2x]+\rho_l\,(F_{l-1}[2x]+F_{l-1}[2x+1]).
```

Each challenge must come after the table and after the spenders' commitments for its level. Let $`\mathsf{rt}_{-1}`$ be the root of a Merkle tree of depth 64 over the digests of the prefix's rows, padded with that of the zero row. Let $`\mathsf{rt}_l`$, for $0\le l\le d$, be the root of a tree of depth $\log M$ that collects the commitments for level $l$. With $`\rho_{-1}=0`$, put

```math
\theta_{-1}=H(\mathsf{shape},R',\mathsf{rt}_{-1}),\qquad\theta_l=H(\theta_{l-1},\rho_{l-1},\mathsf{rt}_l),\qquad\rho_l=X_c(\theta_l),
```

where the last two calls have the tweak $(l,\log M)$. The operation **Close** names a prefix, a shape and the roots $`\mathsf{rt}_0,\ldots,\mathsf{rt}_d`$. The ledger computes $`\mathsf{rt}_{-1}`$ from the rows of the prefix, and then the $\theta_l$, the $\rho_l$ and $F_d$.

**Registration.** A spender enters an input into a cycle using the note's first unopened copy, at position $\mathsf{pos}$ under $h$. At level 0 it commits to $W=(\chi,c,\beta,e)$, and at each level $l\ge 1$ to the difference $`s_l=F_{l-1}[2i_l]+F_{l-1}[2i_l+1]`$. If level $l$ has the label $\sigma_l$ and the corrections $C^{(l)}$, the input's leaves are

```math
\Lambda_0=H(h,\mathsf{pos},\hat{x},\sigma_0,C^{(0)}),\qquad\Lambda_l=H(\Lambda_{l-1},\sigma_l,C^{(l)}),
```

with $\hat{x}=X(h)$ as raw data. The leaf of each level must lie under that level's root.

In a *shared* cycle, all spenders use the same roots, and consensus fixes the prefix and the schedule. In a *private* cycle, $d=0$ and Close is part of the transaction. The transaction then needs no interaction, and both sides do work linear in $R$. The single transaction priced at the top of this page is of this kind.

### What a transaction proves

A transaction has $`n_{\mathrm{in}}\ge 1`$ inputs of one holder in one cycle, $`n_{\mathrm{out}}`$ invoices with values $v_o$, an exit $`v_x<2^{56}`$ and a message. It commits to a final segment, in the first input's copy, under the label $\sigma_F$. This holds the output lines $`(\alpha'_o,u'_o)`$, the carries for adding up the values, and uniform masks $`\omega_0,\ldots,\omega_{D-2},\omega^{*}\in K`$.

The witness $`w\in\{0,1\}^{n_w}`$ is the concatenation of all the segments of all the inputs, and their streams and corrections are concatenated likewise. The constraints $`f_1,\ldots,f_{n_c}`$ are polynomials over $K$, of degree at most $D$ in the bits of $w$. An equation in $F$ is cut into blocks as a row is, and each block of $u\chi$ is bilinear in the bits.

- **Membership.** An input's note predicts the row $\hat{E}=(\chi,\mu+\hat{x}+u\chi,c)$. Follow it through the folds by $`\psi_0=\varphi_{\rho_0}(\hat{E})`$ and $`\psi_l=\psi_{l-1}+s_l(\rho_l+\beta_l)`$, and require $\psi_d=\langle F_d,e_1\otimes\cdots\otimes e_D\rangle$.
- **One-hot.** The entries of each vector $e$ satisfy $\sum_se[s]=1$ and $`e[s]\,(e[1]+\cdots+e[s-1])=0`$. The sum demands a 1, and a second 1 would violate its product.
- **Output.** $`Z_o=\alpha'_o+u'_o\chi_o`$.
- **Balance.** An adder on 56-bit strings $x$ and $x'$ has sum bits $`x_s+x'_s+\mathsf{c}_s`$. Its carries satisfy $`\mathsf{c}_0=\mathsf{c}_{56}=0`$ and $`\mathsf{c}_{s+1}=(x_s+\mathsf{c}_s)(x'_s+\mathsf{c}_s)+\mathsf{c}_s`$, which is the majority of the three bits. One chain of adders sums the inputs' values $u+c$, another sums $v_x$ and the outputs' values $`u'_o+c_o`$, and the results are equal.

No constraint evaluates an oracle.

### Proving and verifying

The prover has two things to show. The first is that its lanes hold the same witness, which it shows with a random linear hash. Cut a vector of $n_w$ bits into the block $`b^{*}`$ at the position of $`\omega^{*}`$ and further blocks $b_1,\ldots,b_B\in K$, and put $`U_{\eta}=b^{*}+\sum_s\eta^sb_s`$. The prover reveals $`U_{\eta}(w)`$, which $`\omega^{*}`$ masks, and the verifier checks the hash of equation (1) in every lane.

The second is that the constraints hold, for which we use the QuickSilver check of [Yang, Sarkar, Weng and Wang](https://eprint.iacr.org/2021/076). For a constraint $f$ with homogeneous parts $f^{(s)}$, and an indeterminate $X$, put

```math
\hat{f}(Y,X)=\sum_sf^{(s)}(Y)X^{D-s},\qquad\Phi_{\lambda}(Y,X)=\sum_i\lambda_i\hat{f}_i(Y,X)+\sum_{s\le D-2}X^s\omega_s(Y),
```

where $\omega_s(Y)$ is the linear form that reads off the mask $\omega_s$. For any $V'$, the polynomial $`\Phi_{\lambda}(V'+Xw,X)`$ has degree at most $D$, and its coefficient of $X^D$ is $\sum_i\lambda_if_i(w)$. So for an honest prover it has degree below $D$, and the verifier can test it at $X=\Delta$ using $\Omega(\Delta)=V+\Delta w$.

**Prover.**

1. *Fix the transaction.* Chain the last leaves of the inputs as $`\mathsf{in}_s=H(s,\sigma_F,\mathsf{in}_{s-1},\Lambda_d^{(s)})`$. With $`c_o=v_o+u'_o`$ and the final segment's corrections $C^F$, put $`\mathsf{ch}_1=H(\theta_d,\rho_d,\mathsf{in}_{n_{\mathrm{in}}},\sigma_F,C^F,(c_o),v_x,\mathsf{msg})`$. Derive $`\eta=X_u(\mathsf{ch}_1)`$ and $`\chi_o=X_1(\mathsf{ch}_1,o)`$, and compute each $Z_o$ and $`\mathsf{tg}_o`$.
2. *Hash the lanes.* Put $`\tilde{u}=U_{\eta}(w)`$, $`\tilde{V}_{j,s}=U_{\eta}(V_{j,s})`$ and $`\mathsf{ch}_2=H(\mathsf{ch}_1,\eta,(\chi_o,Z_o,\mathsf{tg}_o),\tilde{u},\tilde{V})`$. Derive $`\lambda=X_{\lambda}(\mathsf{ch}_2)\in K^{n_c}`$.
3. *Combine the constraints.* Compute $`\sum_{s<D}\pi_sX^s=\Phi_{\lambda}(V+Xw,X)`$, and put $`\mathsf{ch}_3=H(\mathsf{ch}_2,\lambda,\pi)`$. Derive $`\Delta=X_{\Delta}(\mathsf{ch}_3,\mathsf{ctr})`$ for the least valid counter.
4. *Open.* Stop unless the inputs are distinct, their copies are still unopened, and the invoices are distinct and unused. Mark the copies as opened and the invoices as used, for good. For each input, publish $\mathsf{iv}$, the co-path, the hidden seeds' $`\mathsf{com}_{j\Delta_j}`$, $\mathsf{pos}$, the salts, the corrections and the Merkle paths. Publish also $`(c_o,Z_o,\mathsf{tg}_o)`$, $v_x$, $\mathsf{msg}$, $\tilde{u}$, $`\pi_1,\ldots,\pi_{D-1}`$, $\Delta$ and $\mathsf{ctr}$.

**Verifier.** For each input it rebuilds $\mathsf{hc}$, the copy's digest, $h$, $\hat{x}$ and the leaves, and checks the paths. It recomputes $`\mathsf{ch}_1`$, $\eta$, the $\chi_o$ and $\Omega=\Omega(\Delta)$. The prover has sent neither $\tilde{V}$ nor $\pi_0$, so the verifier uses the only values that would pass the two checks,

```math
\tilde{V}_{j,s}=U_{\eta}(\Omega_{j,s})+\Delta_{j,s}\tilde{u},\qquad\pi_0=\Phi_{\lambda}(\Omega,\Delta)+\sum_{s\ge 1}\pi_s\Delta^s.
```

The first gives it $`\mathsf{ch}_2`$ and $\lambda$, and the second gives it $`\mathsf{ch}_3`$. It accepts if $`X_{\Delta}(\mathsf{ch}_3,\mathsf{ctr})`$ is valid and equals $\Delta$, and the nullifiers are distinct and unused. The ledger then records the nullifiers, appends the rows and subtracts $v_x$ from $\mathsf{pool}$.

**Proposition 2 (completeness).** Suppose that the inputs are distinct, credited, unused and registered in a closed, unexpired cycle, and that their values sum to the integer $`v_x+\sum_ov_o<2^{56}`$. Then all constraints hold, and the transaction is accepted once the prover has found a valid counter.

*Proof.* Crediting gives $\hat{E}=E^{(i)}$, so $\psi_0=F_0[i]$. If $`\psi_{l-1}=F_{l-1}[i_{l-1}]`$, then $`\psi_{l-1}+\beta_ls_l=F_{l-1}[2i_l]`$, and so $\psi_l=F_l[i_l]$. The true carries satisfy the adders. Hence the polynomial in step 3 has degree below $D$, and by (1) and linearity the verifier recomputes the prover's $\tilde{V}$ and $\pi_0$. ∎

## D. Supply integrity for single transactions

Section B took for granted that proved statements are true. Here we go through the proof system round by round, as [Baum et al.](https://eprint.iacr.org/2026/164) do for signatures. A false statement can survive only by luck at one of four challenges, and each gives an edge for the database lemma.

Let $M$, $D$ and $B$ be the largest values that the ledger allows. A cheat can put a different string in every lane of every copy, so let $g=k\tau$. Put

```math
\varepsilon=\max\Big(2^{-z_{\Delta}}DN^{-\tau},\ \frac{\max(\tau M\max(n_E-1,1),\ \binom{\tau}{2}B)}{|K|}\Big).
```

**Theorem 2 (supply, single transactions).** The supply game for the ledger of Section C is won with probability at most

```math
Q\varepsilon+Q(Q+1)\max\Big(2^{-\nu},\frac{g^2}{2|F|}\Big)
```

with $Q$ classical queries, and at most

```math
6q^2\max\Big(\varepsilon,\ 2q2^{-\nu},\ \frac{g^2(q+1)}{|F|}\Big)
```

with $q$ sequential quantum queries. The queries made by the ledger and in checking the claims are included.

The P1 parameters of Section I allow $M\le 2^{26}$, $B\le 2^{24}$ and $D\le 4$, and have $`z_{\Delta}=10`$. For them we [compute](../../code/systems/feed-forward-notes/parameters.py) $\varepsilon=2^{-128}$, $g=240$ and $g^2/(2|F|)=2^{-257.2}$, which gives the bounds at the top of this page.

The supply game has no honest parties, so an attacker who builds on honest payments runs them itself, and their queries count too. Making and checking a reference payment takes about $2^{17.6}$ calls to $H$ and the challenge oracles, most of them for the seed commitments of its two new notes. So with $2^{26}$ honest rows the quantum bound starts at $2^{-40}$ and the classical one at $2^{-85}$, and with $2^{32}$ rows they start at $2^{-28}$ and $2^{-79}$.

*Proof.* We read every object from closures. A seed is *known* if its $\mathsf{com}$ has a preimage there, and a lane is *full* if all its $N$ seeds are known. A full lane tells us the string that it commits to.

Let $\mathcal{C}(h)$ hold the strings $`a_j=C_j^{\mathsf{pre}}+\sum_yr_{jy}`$ of the full lanes of all copies reached from $h$, so that $g_L=g$. Next take a leaf $\Lambda_l$ or a digest $`\mathsf{ch}_1`$ that has the labels the verifier would use, and a complete chain down to the $\mathsf{hc}$ of each copy that it names. Its *candidates* are the vectors $w_j$, over all the segments below it, for the lanes $j$ that are full in every named copy. There are at most $\tau$ of them. Let $`\mathcal{C}'(\mathsf{ch}_1,o)`$ hold the candidates' pairs $`(\alpha'_o,u'_o)`$, and let the set for a mint hold its one line. So $g'=\tau$ and $\gamma=g^2$.

Share, Meet and Pad are now edges, and Lemma 2 applies to them because a new challenge input changes no closure. There are four more.

**Fold**, at $X_c(\theta_l)$, is the luck of a wrong entry becoming right. The closure gives the table, the earlier challenges and at most $M$ leaves. The edge says that a candidate of some leaf has one-hot vectors and $\psi_l=F_l[i_l]$, although $\hat{E}\ne E^{(i)}$ (for $l=0$) or $`\psi_{l-1}\ne F_{l-1}[i_{l-1}]`$ (for $l\ge 1$). For $l=0$, the polynomial $\varphi_X(\hat{E})+\varphi_X(E^{(i)})$ is nonzero and has degree below $n_E$. For $l\ge 1$, the affine maps $`\psi_{l-1}+s_l(X+\beta_l)`$ and $`F_{l-1}[2i_l]+X(F_{l-1}[2i_l]+F_{l-1}[2i_l+1])`$ differ at $X=\beta_l$, so they agree at most once. A union over $\tau M$ candidates bounds the density by $\tau M\max(n_E-1,1)/|K|$.

**Hash**, at $`X_u(\mathsf{ch}_1)`$, says that two candidates $`w_j\ne w_{j'}`$ have the same $`U_{\eta}`$. Their difference gives a nonzero polynomial of degree at most $B$ in $\eta$, so the density is at most $\binom{\tau}{2}B/|K|$.

**Batch**, at $`X_{\lambda}(\mathsf{ch}_2)`$, is the luck of violated constraints canceling. Let $S$ be the set of lanes that are full in every named copy and have $`U_{\eta}(w_j)=\tilde{u}`$. The edge says that $S$ is not empty, its lanes agree on one $w$, some $f_i(w)\ne 0$, and $\sum_i\lambda_if_i(w)=0$. The density is at most $1/|K|$.

**Open**, at $`X_{\Delta}`$, is the luck of guessing $\Delta$. Let $`\mathcal{P}_j`$ be the set of $\delta$ at which lane $j$ could be opened. That is, all its seeds $y\ne\delta$ are known in every named copy, and $`U_{\eta}(\Omega_{j,s}(\delta))+\delta_s\tilde{u}=\tilde{V}_{j,s}`$ for all $s$. A lane outside $S$ has $`|\mathcal{P}_j|\le 1`$. For if it has an unknown seed, that seed forces $\delta$. And if it is full, then (1) gives

```math
\delta_s\,(U_{\eta}(w_j)+\tilde{u})=\tilde{V}_{j,s}+U_{\eta}(V_{j,s}),
```

where the bracket on the left is nonzero, so every bit of $\delta$ is forced.

The edge says that the answer is valid, that $`\Delta\in\prod_j\mathcal{P}_j`$, and that one of two cases holds.

- $S$ is empty. This allows at most one $\Delta$.
- The lanes of $S$ agree on $w$, and $\sum_i\lambda_if_i(w)\ne 0$, but $`\Phi_{\lambda}(\Omega(\Delta),\Delta)=\sum_s\pi_s\Delta^s`$. Put $`V'_{j,s}=V_{j,s}`$ for $j\in S$, and $`V'_{j,s}=\Omega_{j,s}(\delta)+\delta_sw`$ for $j\notin S$ with $`\mathcal{P}_j=\{\delta\}`$. Then $\Omega(\Delta)=V'+\Delta w$ throughout $`\prod_j\mathcal{P}_j`$. So $\Delta$ is a root of $`\Phi_{\lambda}(V'+Xw,X)+\sum_s\pi_sX^s`$, which has degree exactly $D$.

The density is thus at most $`2^{-z_{\Delta}}DN^{-\tau}`$. Each of these four edges has its own oracle, so we may take $\delta(t)=\max(\varepsilon,g^2(t+1)/|F|)$.

It remains to show that nobody wins on a good database that contains the verifier's pairs. In such a database, every link that the verifier follows is present and unique, and challenges hashed as raw data equal the true answers. An accepted transaction has $`\Delta\in\prod_j\mathcal{P}_j`$ and $`\Phi_{\lambda}(\Omega(\Delta),\Delta)=\sum_s\pi_s\Delta^s`$. No edge holds, so we can take them in turn.

1. By Open, $S$ is not empty, and by Hash its lanes agree on one $w$.
2. By Open again, $\sum_i\lambda_if_i(w)=0$, and by Batch every constraint holds.
3. The vectors $e$ are therefore one-hot, and $\psi_d=F_d[i_d]$ for each input. That input's part of $w$, up to level $l$, is a candidate of $\Lambda_l$. By Fold for $l=d,\ldots,0$, we get $\hat{E}=E^{(i)}$.

Each input's $a$ lies in $\mathcal{C}(h)$, the output lines lie in $\mathcal{C}'$, and the adders make the transaction balance over the integers. A claim has only full lanes, so its $a$ also lies in $\mathcal{C}(h)$. The ledger is extracted, and by Lemma 3 the output does not win. Lemma 1 now gives both bounds. ∎

Besides Lemma 1(a) and (c) and Lemmas 2 and 3, Lean checks the counts for Fold at $l\ge 1$ (`binary_fold_step`) and for Batch (`hyper`), and the value of $g^2/(2|F|)$ at P1 (`single_P1`). The other edges, and the argument that joins them, are proved on paper.

## E. Privacy and spend authority for single transactions

A transaction shows a great deal of data, but each secret in it has a mask of its own. The hidden seed's stream masks the witness, $u$ masks a value, $\mu$ masks the link from invoice to nullifier, and the $\omega$ mask the proof's messages. We must check that no mask is used twice, even across retries, forks and malicious payers.

### The privacy game

The adversary directs honest wallets through two histories at once, the *worlds* $`\iota\in\{0,1\}`$. It is shown world $b$, for a uniform bit $b$, and outputs a guess $b'$. It is classical, and makes $q_w$ calls to a wallet interface that has true randomness and whose oracle queries count in $Q$. The interface keeps public *books* for both worlds, and refuses a call that is invalid in either. Four calls concern notes.

- **Note** makes a note, named $\mathsf{id}$.
- **Expose** $(\mathsf{id})$ returns an unused invoice and marks it as used. This models a corrupt payer, a mint or an overheard channel.
- **Name** $(\mathsf{id},\chi,c)$ pays an exposed note, setting its row to $(\chi,\alpha+u\chi,c)$ and its value in both worlds to $u+c$. It may be repeated, though a registration keeps the rows and values with which it began.
- **Test** $(\mathsf{id},\chi,Z,c,\mathsf{tg})$ says whether the payee of an unexposed invoice would credit this row.

Three more calls spend them.

- **Reg0** takes a table, a shape and a pair $`(\mathsf{id}_0,\mathsf{id}_1)`$. In each world $\iota$, the note $`\mathsf{id}_{\iota}`$ must have its row in the table and fewer than $k$ openings. The call starts a *registration* of $`\mathsf{id}_b`$ and returns its leaf $\Lambda_0$.
- **Reg** takes a registration and a root, extends it to a new registration and returns the next leaf. One registration may be extended many times, which models forks and malicious roots.
- **Spend** takes registrations at level $d$ of one cycle, valid paths, $v_x$, $\mathsf{msg}$ and outputs. An output is an invoice of the adversary's with one value, or a distinct unused honest invoice with a value for each world. In each world the inputs must be distinct and unopened since their Reg0, and the values must balance below $2^{56}$. Spend returns the transaction of world $b$ and updates the books.

A retry shows the same nullifier, so it must be a retry in both worlds. Spend therefore also enforces the *same-pair rule*: if $`\mathsf{id}_{\iota}`$ was opened before in world $\iota$, that was with the same pair $`(\mathsf{id}_0,\mathsf{id}_1)`$.

The game thus hides the spent row, even from its payer, and the values paid between honest parties. Its notes have no owners, so an honest invoice may belong to a different payee in each world. This hides the honest payee as well, from anyone who does not see which party credits a row. The game concedes the arity, exit, message and cycle, the spent leaves, the values paid to or by the adversary, and which transactions retry one note. Wallets stay honest throughout: no call reveals a wallet's state, or an invoice that an honest payer has used. The wallet computes challenges and folds from the whole table, which models authentic data fetched without showing an index.

**Theorem 3 (privacy, $k$ openings per note).** The advantage $|\Pr[b'=b]-\frac{1}{2}|$ is at most

```math
\varepsilon_h=Q2^{-\kappa}+(kQq_w+8k^2q_w^2)2^{-\nu}+q_w2^{-128}.
```

With the same error, Test accepts only what Spend has returned.

*Proof.* We first cut the wallet's secret queries loose from the oracle. Then we sample the adversary's view without $b$, and finally we bound the probability that it notices the change.

**Private queries.** The wallet's queries are *private* if they go to $P$, $G_0$, $X$ or $`X_{\Delta}`$, to $G_1$ for an unexposed invoice, or to $H$ for $\mathsf{com}$, $\mathsf{hc}$, $l$, a node of the tree over the copies, $\Lambda_l$, $`\mathsf{in}_s`$ or a $\mathsf{ch}$. All other queries are public. Each private query has a *role*, such as "the stream of seed $(j,y)$ in this copy, under this registration's label".

In Game 1, each role gets an independent uniform answer, which is copied into the public oracle only when the query is *published*. Expose publishes the invoice's $G_1$ queries. Spend publishes those for $`\mathsf{in}_s`$, the three $\mathsf{ch}$ and $`X_{\Delta}`$ as it makes them. For each input it also publishes $\mathsf{hc}$, $l$, the nodes on the path to $h$, $X(h)$, the spent leaves, and every query keyed by a node that the co-path determines. Test accepts exactly what Spend has returned.

Let Bad be the event that two roles have one input, that Test presents the right tag for a row that Spend has not returned for that invoice, or that a public query equals a private one that is unpublished at that time, even one made later. Without Bad, Game 1 is the real game.

**Resampling.** Private answers no longer depend on their inputs. So in place of drawing a mask and computing the masked value, we may draw the masked value and solve for the mask, which is never shown. None of these steps changes the joint distribution.

1. Draw the answers of $`X_{\Delta}`$ at the start of Spend. Then $\Delta$ is uniform on $\mathcal{A}$, and each copy has at most one $\Delta$.
2. For each copy, lane and segment, draw $C_j$ and the streams $y\ne\Delta_j$, and solve for the stream at $\Delta_j$, or at any fixed leaf if the copy is never opened. That stream is used elsewhere only in $V=\Omega(\Delta)+\Delta w$.
3. Draw $\alpha$ and solve for $\mu=\alpha-X(h)$. An unexposed invoice is used only once, so there draw $c_o$ and then $Z_o$, and solve for $u$ and $\alpha$.
4. Draw $\tilde{u}$ and solve for $`\omega^{*}`$, which is in no constraint. Then $\tilde{V}$ is given by the verifier's formula.
5. The other masks add $`\omega_{D-2}`$ to $`\pi_{D-1}`$, and $`\omega_{s-1}+\Delta\omega_s+\omega_s(\Omega)`$ to $\pi_s$ for $1\le s\le D-2$. This system is triangular, so draw $`\pi_1,\ldots,\pi_{D-1}`$ and solve it. By Proposition 2, $\pi_0$ is given by the verifier's formula.

Now Expose, Reg0 and Reg return uniform strings, and everything that Spend shows is drawn uniformly or computed from shown data. For a pair opened before, Spend reuses $h$, $X(h)$ and the tree digests already drawn, and $\mathsf{pos}$ is uniform among the unused positions. Published tags and the published streams of abandoned labels are uniform and independent of all else shown, so publishing them is lazy sampling. Refusals depend only on the books. Hence the view in Game 1 is independent of $b$.

**The probability of Bad.** Charge each $`\mathsf{in}_s`$ to its registration, which is spent once. Then a call draws at most $4k$ values among $\mathsf{iv}$, $\mathsf{hc}$, tree digests, $\mathsf{ck}$, salts, $\Lambda$, $\mathsf{in}$ and $\mathsf{ch}$. Except with probability $8k^2q_w^22^{-\nu}$ they all differ, and then so do the inputs of all roles. Guessing a tag contributes $q_w2^{-128}$.

A public query to $P$ or $G_0$, or for a $\mathsf{com}$, names one node by its $\mathsf{iv}$ and position. An unpublished node is uniform given the view and the $\mathsf{iv}$, so the query hits it with probability $2^{-\kappa}$. A query of any other type has at most $kq_w$ unpublished targets, and each contains $\nu$ uniform bits that are independent of the view so far. These lie in an $\mathsf{iv}$, $\mathsf{hc}$, $h$, $\mathsf{ck}$, $\sigma_F$ or $\mathsf{ch}$, in corrections, or in a child of a node that is off all opened paths. ∎

### Spend authority

A thief who sees a transaction on its way to the chain learns one opening of a copy, at one $\Delta$. Any other $\Delta$ would need a hidden seed. So to redirect the payment, the thief must find another transaction that hashes to the very same $\Delta$, and at P1 each try succeeds with probability $2^{-130}$. Each copy thus acts as a one-time signature.

**Authority game.** The interface is as before, with equal choices in both worlds, except that Note also returns the invoice and Test is dropped. The *effect* of a transaction is its nullifiers, rows, tags, exit and message. The adversary outputs a sequence of ledger operations, and wins if an accepted transaction shows an honest nullifier but has an effect that Spend never returned. Freezing a note by withholding its transactions is not a win.

**Theorem 4 (spend authority, one holder).** The authority game is won with probability at most

```math
\varepsilon_h+Q^22^{-\nu}+Q2^{-z_{\Delta}}N^{-\tau}.
```

*Proof.* Use Game 1, with $G_1$ public and without the second half of step 3 of the resampling. Exclude Bad, and $`\mathcal{E}_0`$ over all queries.

Given a new public query to $`X_{\Delta}`$, follow its links through both public and private entries to the first input with an honest $h$. The copy named there is the query's *mark*. Exclude also that the answer is valid and equals the $\Delta$ at which the mark is opened. If the query comes after the opening, this has probability $`2^{-z_{\Delta}}N^{-\tau}`$. If it comes first, it is valid with probability $`2^{-z_{\Delta}}p_{\mathcal{A}}`$, and the honest $\Delta$ then equals it with probability $1/|\mathcal{A}|$. The product is the same.

Now take an accepted transaction with challenge $`\Delta^{*}`$, and its first input with an honest $h$. Without collisions its path ends in an honest copy, with the same $\mathsf{iv}$ and $`\mathsf{com}_{jy}`$. The verifier makes the query for that $\mathsf{hc}$, so without Bad the copy has been opened, at some $\Delta$. If some $`\Delta_j^{*}\ne\Delta_j`$, the verifier queries a preimage of $`\mathsf{com}_{j\Delta_j}`$, which is Bad or a collision. So $`\Delta^{*}=\Delta`$.

Had the verifier's input to $`X_{\Delta}`$ first been queried publicly, this copy would have been its mark by Lemma 1(c), and we have excluded that. So the input belongs to a Spend, and its closure fixes the same effect. ∎

Together with supply integrity, this says that honest money is still there.

**Corollary 1 (backing).** In the authority game, take the honest notes that have a row on their line and are not inputs of a Spend whose effect was accepted, and take one such row for each. Except with the errors of Theorems 2 and 4, these rows are unspent and $\mathsf{pool}$ covers their values.

*Proof.* Without Bad their nullifiers are distinct. A used one would appear in the accepted effect of a Spend, which lists only its own inputs. So these notes are valid claims, and Lemma 3 applies as in Theorem 2. ∎

## F. Batches: one pass over the table for many spends

A private cycle costs a pass over the table for each transaction. A shared cycle spreads that cost, but each of its folds takes a round on chain. So let the wallets run the cycle off chain. In each round of a *session*, an aggregator collects messages from $n$ wallets and hashes them into one challenge. It can then fold the table once for everybody. A wallet's place in the session is its *slot*.

The aggregator is not trusted, and may walk away halfway. If every attempt opened a copy, 16 broken sessions would freeze a note. So the wallet no longer runs its proof in the note's seed tree. It puts the witness in a throwaway polynomial commitment and proves everything there, following Feneuil and Rivain's [Threshold Computation in the Head](https://eprint.iacr.org/2023/1573) and [SmallWood](https://eprint.iacr.org/2025/1085). Each note is tied in by one masked field element, a fingerprint of the opening to come.

This makes the session *blind*: its messages show neither the nullifiers nor the new rows (Theorem 6). Only after checking the finished session does the wallet *release* its slot, by opening the copy and unmasking its outputs.

### F.1 Construction

Let $p=2^{64}-2^{32}+1$, and let $L$ be the extension of $`\mathbb{F}_p`$ of degree $\mathsf{e}$. In the terms of Section B, we take $F=L^m$ and $`U=\{0,\ldots,2^{52}-1\}`$. The slope is now the value itself, written $v$, and there is no $c$. So a row is $(\chi,Z)\in L^{2m}$ with $Z=\alpha+v\chi$, and a whole batch shares one $\chi$. At P1 we have $\mathsf{e}=2$ and $m=3$, so $Z$ takes 48 bytes. Mint $(\alpha',v)$, for $v\in U$, and the credit rule are as in Section C. All slots of a batch have the same arity, with between 1 and $2^{10}$ inputs and at most $2^{10}$ outputs.

**Families.** A wallet makes $k$ seed trees and puts a *family* of $S\le k/2$ notes on them, so that one opening of a tree serves all the inputs from its family. In each tree the notes get distinct labels $\mathsf{lab}\in[S]$, in a uniform order.

A lane no longer holds all of $\mu$. We read $\mu$ as a polynomial with $m$ coefficients, and give lane $j$ only its value $`\mathrm{Enc}(\mu)_j=\sum_{i<m}\mu_ij^i`$. With the streams $`r_{jy}=G_0(\mathsf{iv},j,y,x_{jy},\mathsf{lab})\in L`$, put

```math
t_j=\sum_yr_{jy},\qquad V_j=-\sum_yy\,r_{jy},\qquad C_j=\mathrm{Enc}(\mu)_j-t_j.
```

The copy's digest is $l=H(\mathsf{hc},\mathsf{lab},C)$, and each note has its own root $h$ over its $k$ digests, in its own uniform order. An opening at $\Delta$ gives the verifier the counterpart of equation (1),

```math
q_j=\sum_{y\ne\Delta_j}(\Delta_j-y)r_{jy}+\Delta_jC_j=V_j+\Delta_j(t_j+C_j).
```

**Folding.** A fold now merges many neighbors at once, by passing a polynomial through them and evaluating it at the challenge. A shape $(A_1,\ldots,A_J,D_e)$ has $J$ folds. A row's index $i_0$ has low digits $`\beta_l<A_l`$ and top bits $`e\in\{0,1\}^{D_e}`$, and $i_l$ is the index without its first $l$ digits. For challenges $\rho_0=(\rho',\rho'')\in L^{2m}$ and $\rho_1,\ldots,\rho_J\in L$, put

```math
F_0[x]=\langle\rho_0,E^{(x)}\rangle,\qquad F_l[x]=p_{l,x}(\rho_l),
```

where $`p_{l,x}`$ has degree below $A_l$ and $`p_{l,x}(j)=F_{l-1}[A_lx+j]`$ for $`0\le j<A_l`$. Folds of 16, 8 and 8 take $2^{26}$ rows to $2^{16}$ entries. The wallet selects its own entry among these as $`\tilde{F}_J(e)`$, where $`\tilde{F}_J`$ is the multilinear extension of $F_J$. So its proof reads only the rows that share its top bits, and the true $F_J$, which it may take from the aggregator if it checks it by Lemma 6 before it answers step 5 below.

**Statement.** The wallet takes the first unopened tree of each family that it spends from. It draws a secret $`\sigma\in\{0,1\}^{\nu}`$, and $G_m(\sigma)$ gives a mask $`\mathsf{m}_{\iota}\in L`$ for each input $\iota$ and masks $`(\mathsf{n}_o,\mathsf{n}'_o)\in F\times\{0,1\}^{128}`$ for each output $o$. With $`\hat{x}_{\iota}=X(h_{\iota})`$, it fixes its statement under the digest $\mathsf{sd}$:

```math
\mathsf{in}_{\iota}=H(\iota,\sigma,\mathsf{in}_{\iota-1},h_{\iota},\mathsf{pos}_{\iota},\hat{x}_{\iota}),\qquad\mathsf{sd}=H(\sigma,\mathsf{in}_{n_{\mathrm{in}}},v_x,\mathsf{msg}).
```

**Witness.** The witness is a list of $n_f$ *wires*, which we read as the coefficients of a polynomial $f\in L[X]$. The verifier will see $t$ values of $f$. The wires are, in order:

- $t+1$ uniform elements, the *zone*, which hide those values;
- for each input, $V$, $\mu$, its row's challenge $\chi'$, a copy $\mathsf{m}'$ of $`\mathsf{m}_{\iota}`$, the index $(\beta,e)$, the 13 hexadecimal digits of $v$, and $\sum_l(A_l-1)$ uniform *pads*;
- for each output, the digits of $v_o$ and the masked invoice $`\alpha''=\alpha_o+\mathsf{n}_o`$;
- uniform masks $`\omega_0,\ldots,\omega_{D-2}`$, where $D=\max(16,D_e,A_1,\ldots,A_J)$ bounds the degree of the constraints.

**Commitment.** The wallet will end by showing $f+\zeta f'$ for a challenge $\zeta$, which plays the part of $V+\Delta w$ in Section C. It draws a uniform $f'\in L[X]$ of degree below $n_f$ for this, and a uniform $`f_0\in\mathbb{F}_p[X]`$ of degree below $n_f+s$ to mask a test of degrees, where $s\ge 1$. Let $`f_1,\ldots,f_{2\mathsf{e}}`$ be the coordinates of $f$ and $f'$ over $`\mathbb{F}_p`$.

It evaluates these polynomials on a set $`\mathcal{X}\subset\mathbb{F}_p`$ of $N'$ *positions*, which is divided into $t$ equal *strata*. The *column* at $x$ is $(f(x),f'(x),f_0(x))$. Its leaf is $`H(x,\mathsf{sd},\mathsf{salt}_x,f(x),f'(x),f_0(x))`$, with $\mathsf{sd}$ as raw data and a uniform salt of $\kappa'$ bits. At P1 and $2^{26}$ rows, the reference payment has $n_f=242$ and $s=37$, and shows $t=20$ of its 16,380 columns.

**Rounds.** Shared challenges come from a chain of states. Each state $\mathsf{st}$ hashes the previous state, the previous challenges and counters, and the root of a binary tree over the digests of the slots' messages. A state's tweak is its step number, and each tree has a name of its own and is padded to a power of two with a fixed string. Every pointer must name one class. So a state also holds the depths of the trees whose roots it hashes, a node of the tree over the positions in step 1 holds the depth of the trees over the slots, and $\mathsf{sd}$ holds $`n_{\mathrm{in}}`$. We leave these out of the notation. The wallet in slot $i$ answers each round once and in order, and sends $J+6$ messages in all.

1. *Commit.* The wallet sends $\mathsf{sd}$ and its $N'$ leaves. The aggregator builds a tree over the slots at each position, and a tree over the positions with root $R_0$, so that all slots share the same $t$ paths. The state $`\mathsf{st}_1`$ hashes the parameters, the shape, $R'$, $`\mathsf{rt}_{-1}`$, the aggregator's payee for fees, the root over the $`\mathsf{sd}_i`$, and $R_0$. Its challenge is a list of *multipliers* $`c_1,\ldots,c_{2\mathsf{e}}\in\mathbb{F}_p[X]`$, of degree at most $s$.

2. *Test degrees.* The wallet sends $\mathsf{z}=f_0+\sum_lc_lf_l$. The challenges are $`\chi=X_1(\mathsf{st}_2)`$, and $\rho_0$ with $z_0$ zero bits.

3. *Link the notes.* The wallet computes $Z_o=\alpha_o+v_o\chi$, and masks its outputs as $`\tilde{Z}_o=Z_o+\mathsf{n}_o`$ and $`\tilde{t}_o=\mathsf{tg}_o\oplus\mathsf{n}'_o`$. It draws $`r\in\{0,1\}^{\nu}`$ and puts $`\mathsf{ed}=H(\mathsf{st}_2,i,\mathsf{sd},\chi,\rho_0,r,\tilde{Z},\tilde{t})`$. The least valid counter gives it a challenge of its own, $`(\Delta,\vartheta)=X_{\Delta}(\mathsf{ed},\mathsf{ctr})`$ with $\vartheta\in L$. It sends $r$, $\mathsf{ctr}$, $\tilde{Z}$, $\tilde{t}$ and each input's fingerprint,

   ```math
   Y_{\iota}=\mathsf{m}_{\iota}+\sum_j\vartheta^jq_{\iota j}+\langle\rho'',\hat{x}_{\iota}\rangle+[\iota=1]\,\vartheta^{\tau+1}v_x,
   ```

   where the bracket gives the last term to the first input alone. The next state also hashes a root over the slots' $H(\mathsf{ed},\mathsf{ctr},\Delta,\vartheta,Y)$. After the release, the verifier will recompute $`Y_{\iota}`$ from the opening. Meanwhile the proof subtracts what the wires predict for it. With $`\mathsf{net}=\sum_{\iota}v_{\iota}-\sum_ov_o`$, define

   ```math
   \phi_{0,\iota}=Y_{\iota}-\mathsf{m}'-\sum_j\vartheta^j(V_j+\Delta_j\mathrm{Enc}(\mu)_j)-[\iota=1]\,\vartheta^{\tau+1}\mathsf{net}+\langle\rho_0,(\chi',\mu+v\chi')\rangle.
   ```

   If the wires match the note and $\mathsf{net}=v_x$, what remains is $\langle\rho_0,(\chi',\mu+\hat{x}+v\chi')\rangle$. This is $F_0[i_0]$, the entry of the note's row.

4. *Fold.* For $l=1,\ldots,J$ and each input, the wallet sends the coefficients of the quotient $`(p_{l,i_l}-p_{l,i_l}(\beta_l))/(X-\beta_l)`$, plus their pads. The first such message travels with step 3, and each is followed by the challenge $\rho_l$, with $z_l$ zero bits. If $`\mathsf{q}_l`$ is the message minus the pads, the proof follows its entry by $`\phi_l=\phi_{l-1}+(\rho_l-\beta_l)\mathsf{q}_l(\rho_l)`$.

5. *Combine the constraints.* They say that $`\phi_{J,\iota}=\tilde{F}_J(e)`$ for each input, that $`\tilde{Z}_o=\alpha''+v_o\chi`$ for each output, and that each digit or bit is a root of the vanishing polynomial of its range. A challenge $\lambda\in L^{n_c}$, hashed after $\rho_J$ and with $`z_{\lambda}`$ zero bits, combines them into one polynomial $\Gamma$ in the wires. With $`\omega'_j`$ the coefficient of $f'$ that matches $\omega_j$, the wallet sends $`\Pi(X)=\Gamma(f+Xf')/X+\sum_jX^j(\omega_j+X\omega'_j)`$. This is a polynomial of degree below $D$ if $\Gamma(f)=0$.

6. *Show the masked wires.* On a challenge $\zeta\ne 0$ with $`z_{\zeta}`$ zero bits, the wallet sends $\bar{f}=f+\zeta f'$.

7. *Show columns.* A challenge with $z_x$ zero bits picks one position in each stratum. The wallet sends these $t$ columns with their salts.

8. *Check and release.* The aggregator sends its payee, all counters, and the sibling digests of slot $i$ in every state's trees and under $R_0$. From these and its own messages the wallet recomputes all the states, and checks that:

   - $`\mathsf{st}_1`$ names allowed parameters, and the shape and prefix that the wallet folded;
   - $`\mathsf{st}_2`$ and $i$ are those in its $\mathsf{ed}$, and $i$ is one of the $n$ slots;
   - every challenge that it answered is the valid answer at its state;
   - its $t$ leaves lie under $R_0$, and half of the expiry window $w_e$ is left.

   Another session may have used the same tree or invoice in the meantime. So the wallet also stops unless its inputs are distinct, its trees are still unopened, and its invoices are distinct and unused. Only then does it mark its trees as opened and its invoices as used. It sends $\sigma$, $v_x$ and $\mathsf{msg}$; for each tree, $\mathsf{iv}$, the co-path and the hidden seeds' $\mathsf{com}$; and for each input, $\mathsf{lab}$, $\mathsf{pos}$, $C$ and the path to $h$.

**Verifier (clear form).** A batch may post any set of its slots, with their messages and releases and the sibling digests that stand for the others. The others have no effect and leave no state. For each posted slot the verifier rebuilds $h$, $\hat{x}$, $\mathsf{sd}$, the masks, $q$, $\mathsf{ed}$ and $Y$, and it rebuilds all the states. It accepts only allowed parameters and shapes, and takes $R'$ and $`\mathsf{rt}_{-1}`$ from its own record of the named prefix. It checks the lengths, $`v_x<2^{52}`$, the validity of every challenge, and the leaves under $R_0$. It also checks that $`X_{\Delta}(\mathsf{ed},\mathsf{ctr})`$ returns the $\Delta$ at which the slot's trees were opened.

Three algebraic checks remain. With the true $F_J$ of the named prefix, and $`\bar{\omega}_j`$ read from $\bar{f}$, the *check at $\zeta$* is

```math
\Gamma(\bar{f})=\zeta\Big(\Pi(\zeta)-\sum_j\zeta^j\bar{\omega}_j\Big).
```

The two *column checks* are that $\bar{f}=f+\zeta f'$ and $\mathsf{z}=f_0+\sum_lc_lf_l$ hold at each of the $t$ positions. If the nullifiers are also distinct and unused, the ledger proceeds as in Section C, with the new rows $`(\chi,\tilde{Z}_o-\mathsf{n}_o)`$.

Any set of honest slots passes these checks. We saw that $\phi_0=F_0[i_0]$, and each fold then gives $`\phi_l=p_{l,i_l}(\rho_l)=F_l[i_l]`$. So $\Gamma(f)=0$, and the check at $\zeta$ is the definition of $\Pi$.

### F.2 Supply integrity, sketches and compression

#### Reading a witness from the columns

A cheat's leaves can hold arbitrary *words*, that is, lists of field elements indexed by position. We need to find a polynomial in them. So step 2 asks for a random combination of the words, which the verifier spot-checks, and we take a union bound over the sets of $n_f+2s+1$ positions on which a cheat's answer might fit. With the P1 values above, there are about $2^{2252}$ ways to choose these 317 positions out of 16,380. We can afford that many because the multipliers are polynomials. They make the answer only $s$ coefficients longer, and bring the error for each set down to $p^{-(s+1)}$, here $2^{-2432}$.

The price is that a word need only be a ratio of polynomials, whose denominator may vanish at $s$ positions. This is a form of the polynomial-multiplier test, Theorem 1 of [testing Reed–Solomon words with polynomial multipliers](../short-proofs/reed-solomon-polynomial-multipliers.md).

**Lemma 4 (polynomial multipliers).** Fix words $`\mathsf{w}_0,\ldots,\mathsf{w}_{2\mathsf{e}}`$ over $`\mathbb{F}_p`$ on a subset of $\mathcal{X}$. Except with probability

```math
\varepsilon_{\mathrm{pin}}=\binom{N'}{n_f+2s+1}p^{-(s+1)}
```

over the multipliers $c$, the following holds for every $\mathsf{z}$ of degree below $n_f+s$ whose set $`E=\{x:\mathsf{z}=\mathsf{w}_0+\sum_lc_l\mathsf{w}_l\}`$ has more than $n_f+2s$ points. For every combination $`\mathsf{w}=\sum_{l\ge 1}a_l\mathsf{w}_l`$ with $a_l\in L$, a polynomial $\bar{f}$ of degree below $n_f$ that equals $\mathsf{w}$ on $n_f+s$ points of $E$ equals it on all but $s$ points of $E$.

*Proof.* For a set $S'$ of positions, let $\mathcal{V}(S')$ be the space of multipliers $c'$ for which $`\sum_lc'_l\mathsf{w}_l`$ is a polynomial of degree below $n_f+s$ on $S'$. The $c$ that admit some $\mathsf{z}$ on $S'$ form a coset of this space, if there are any. So except with probability $`\varepsilon_{\mathrm{pin}}`$, no set of $n_f+2s+1$ points whose space has codimension above $s$ admits a $\mathsf{z}$.

Suppose that $\mathcal{V}(E)$ has codimension above $s$. We find such a set inside $E$. Start with any $n_f+s$ points, where the codimension is 0. While it is at most $s$, some $c'\in\mathcal{V}(S')$ lies outside $\mathcal{V}(E)$. Its polynomial is fixed by the first points and fails at some point of $E$, and adding that point raises the codimension. After at most $s+1$ steps, fill $S'$ up to $n_f+2s+1$ points.

So the codimension is at most $s$, and it remains so over $L$. The polynomials $\mathsf{a}$ of degree at most $s$ form a space of dimension $s+1$, so some nonzero $\mathsf{a}$ has $`(a_l\mathsf{a})_l\in\mathcal{V}(E)`$. That is, $\mathsf{aw}=\mathsf{b}$ on $E$, with $`\deg\mathsf{b}<n_f+s`$. Then $\mathsf{a}\bar{f}-\mathsf{b}$ has $n_f+s$ roots and is zero, so $\bar{f}=\mathsf{w}$ on $E$ except at the roots of $\mathsf{a}$. ∎

Lean checks the steps of this proof as separate theorems, in [the folder for shared-challenge batch proofs](../../lean/recursion/shared-challenge-batch-proofs): `pin_probability`, `pin_denominator_over_extension` and `pin_agreement`. The first is stated for groups of wallets, which costs a factor of 2 for one slot.

The verifier sees only one combination $f+\zeta f'$. But a prover who could answer two values of $\zeta$ is committed to both polynomials, as two points fix a line.

**Lemma 5 (line).** Let $\Psi$ and $\Psi'$ be words over $L$ on a set $E$ with $|E|\ge n_f+3s$. Call $\zeta$ *near* if some $\bar{f}$ of degree below $n_f$ equals $\Psi+\zeta\Psi'$ on all but $s$ points. If two values are near, there is a unique pair of polynomials $`(f^{*},f^{\prime*})`$ such that the only such $\bar{f}$, for every near $\zeta$, is $`f^{*}+\zeta f^{\prime*}`$.

*Proof.* Solve the two equations for $`(f^{*},f^{\prime*})`$, which then equals $(\Psi,\Psi')$ on all but $2s$ points. The $\bar{f}$ of any near $\zeta$ equals $`f^{*}+\zeta f^{\prime*}`$ on $|E|-3s\ge n_f$ points, and so everywhere. Two values of $\zeta$ fix the pair. ∎

Lean proves this lemma as `two_good` and `pair_unique`.

#### The supply theorem

Any $m$ lanes of a copy now determine a candidate for $\mu$, and any value can go with it. So put $g=k\binom{\tau}{m}$ and $`\gamma=\max(g^2,2^{52}g\,n\,n_{\mathrm{out}})`$, with the largest $n$ and $`n_{\mathrm{out}}`$ that the ledger allows. A false statement has seven ways to be lucky. Let $\varepsilon_B$ be the largest of their bounds, over all allowed parameters, shapes and arities.

| Edge | Challenge | The luck | Density at most |
| --- | --- | --- | --- |
| 1 | $c$ | Lemma 4 fails | $`n\varepsilon_{\mathrm{pin}}`$ |
| 2 | $\rho_0$ | A wrong row gives the right entry | $2^{-z_0}n/\vert L\vert$ |
| 3 | $\Delta,\vartheta$ | Wrong wires match the fingerprint | $`2^{-z_{\Delta}}(N^{m-1-\tau}+p_{\mathcal{A}}(\tau+1)/\vert L\vert)`$ |
| 4 | $\rho_l$ | A wrong entry folds to the right one | $2^{-z_l}n(A_l-1)/\vert L\vert$ |
| 5 | $\lambda$ | Violated constraints cancel | $`2^{-z_{\lambda}}n/\vert L\vert`$ |
| 6 | $\zeta$ | A wrong $\bar{f}$ or $\Pi$ passes at this one point | $`2^{-z_{\zeta}}nD/(\vert L\vert-1)`$ |
| 7 | positions | Every spot check misses | $2^{-z_x}n((n_f+3s)/N')^t$ |

**Theorem 5 (supply, clear form).** For the ledger of mints and clear batches, with all wallets and aggregators corrupt, the classical and quantum bounds of Theorem 2 hold with $\varepsilon_B$ in place of $\varepsilon$ and $\gamma$ in place of $g^2$.

For the P1 parameters of Section I, with the arities allowed there, we [compute](../../code/systems/feed-forward-notes/parameters.py) $\varepsilon_B\le 2^{-128}$ and $`\gamma/(2|F|)<2^{-299}`$. Honest payments count as they do for Theorem 2. One in a clear batch of 1,024 takes about $2^{20.7}$ calls, mostly for grinding, so with $2^{26}$ honest rows the quantum bound starts at $2^{-34}$ and the classical one at $2^{-82}$, and with $2^{32}$ rows they start at $2^{-22}$ and $2^{-76}$.

*Proof.* Again we read every object from closures. Say that a digest $l$ *contains* $\mu$ if $`\mathrm{Enc}(\mu)_j=t_j+C_j`$ on some $m$ full lanes. Let $\mathcal{C}(h)$ pair every $\mu$ contained in one of its $k$ digests with all of $U$, so that $g_L=2^{52}g$.

The closure of $`\mathsf{st}_1`$ gives slot $i$ its words, on the positions whose leaf has a preimage that holds $`\mathsf{sd}_i`$. Let $\Psi$ and $\Psi'$ be the words that stand for $f$ and $f'$. The closure of $`\mathsf{st}_2`$ adds $\mathsf{z}$, and so the set $E_i$ of Lemma 4. If $|E_i|\ge n_f+3s$ and two values are near, Lemma 5 gives $`f^{*}`$ and $`f^{\prime*}`$, whose wires we mark with a star.

Call a slot *formed* if $`f^{*}`$ exists, all its digits and bits are in range, and $`\mathsf{sd}_i`$ has a complete chain. Each input of a formed slot has an index $`i_{\iota}^{*}`$, a value in $U$, a claimed row and a *defect*,

```math
E_{\iota}^{*}=(\chi^{\prime*},\mu^{*}+\hat{x}+v^{*}\chi^{\prime*}),\qquad\mathsf{k}_{\iota}=\mathsf{m}_{\iota}-\mathsf{m}^{\prime*}+\langle\rho_0,E_{\iota}^{*}-E^{(i^{*})}\rangle.
```

We drop $\iota$ when one input is meant. Let $`\mathcal{C}'(\mathsf{st}_2)`$ hold the lines $`((\alpha'')^{*}-\mathsf{n}_o,v_o^{*})`$ of the formed slots, and let the set for a mint hold its one line. Besides Share, Meet and Pad we have the seven edges of the table, none of which holds for an invalid challenge.

1. The conclusion of Lemma 4 fails for some slot.
2. In some formed slot, the first input with $`E^{*}\ne E^{(i^{*})}`$ has $\mathsf{k}=0$. This is a nonconstant affine equation in $\rho_0$.
3. The query to $`X_{\Delta}`$ names one slot, whose $\mathsf{sd}$ must match. Call that slot *false* if it is formed and has one of three faults: some $`\mathsf{k}_{\iota}\ne 0`$, or $`\mathsf{net}^{*}\ne v_x`$, or some input names a digest $l$ that does not contain its $`\mu^{*}`$. The edge says that the slot is false, that all seeds off $\Delta$ are known, and that with the verifier's $Y$ every input has $`\phi_{0,\iota}=F_0[i_{\iota}^{*}]`$. The difference between these two sides is

   ```math
   \mathsf{k}_{\iota}+\sum_j\vartheta^j\mathsf{err}_{\iota j}+[\iota=1]\,\vartheta^{\tau+1}(v_x-\mathsf{net}^{*}),\qquad\mathsf{err}_j=q_j-V_j^{*}-\Delta_j\mathrm{Enc}(\mu^{*})_j.
   ```

   Fix $\Delta\in\mathcal{A}$. If one of these polynomials in $\vartheta$ is nonzero, at most $\tau+1$ values of $\vartheta$ pass. If all vanish, the fault is of the third kind, so take the first input that has it. A lane with an unknown seed allows one $\Delta_j$. On a full lane, $`\mathsf{err}_j`$ is affine in $\Delta_j$ with slope $`t_j+C_j-\mathrm{Enc}(\mu^{*})_j`$, and this slope is zero on fewer than $m$ lanes. So all vanish for at most $N^{m-1}$ choices of $\Delta$.
4. In some formed slot, an input has $`\phi_{l-1}\ne F_{l-1}[i_{l-1}^{*}]`$ and yet all have $`\phi_l=F_l[i_l^{*}]`$, with $\Delta$, $\vartheta$ and $Y$ read from the closure. For the first such input, $`\phi_{l-1}+(X-\beta_l)\mathsf{q}_l`$ and $`p_{l,i_l}`$ have degree below $A_l$ and differ at $\beta_l$, but agree at $\rho_l$.
5. Some $`f^{*}`$ violates a constraint, and $`\Gamma(f^{*})=0`$.
6. One of two things happens in some slot. Either $|E_i|\ge n_f+3s$ and $\zeta$ is near although $`f^{*}`$ does not exist, which allows one $\zeta$. Or $`\Gamma(f^{*})\ne 0`$ and the check at $\zeta$ holds for $`f^{*}+\zeta f^{\prime*}`$. Then $\zeta$ is a root of $`\Gamma(f^{*}+Xf^{\prime*})-X(\Pi-\sum_jX^j(\omega_j^{*}+X\omega_j^{\prime*}))`$, which has degree at most $D$ and is nonzero at 0.
7. In some slot, the set $S_i$ of points of $E_i$ with $\bar{f}=\Psi+\zeta\Psi'$ has fewer than $n_f+3s$ points and yet holds all $t$ positions. By the inequality of means, the product of its densities in the strata is at most $(|S_i|/N')^t$.

Now take a good database that contains the verifier's pairs, and work backwards through a posted slot. All $t$ positions lie in $S_i$, so $|S_i|\ge n_f+3s$ by edge 7. By edge 1, $\bar{f}$ makes $\zeta$ near. By edge 6, $`f^{*}`$ exists, $`\bar{f}=f^{*}+\zeta f^{\prime*}`$ and $`\Gamma(f^{*})=0`$. By edge 5 all constraints hold, so the slot is formed and $`\phi_J=F_J[i_J^{*}]`$. By edge 4 every input has $`\phi_0=F_0[i^{*}]`$. By edge 3 the slot is not false, and so by edge 2 every input has $`E^{*}=E^{(i^{*})}`$. The new rows lie on lines of $`\mathcal{C}'(\mathsf{st}_2)`$. Both sides of $`\sum v_{\iota}^{*}=v_x+\sum v_o^{*}`$ are below $`2^{63}<p`$, so it holds over the integers. A claim has only full lanes and a value in $U$, so its pair lies in $\mathcal{C}(h)$. The ledger is thus extracted, and Lemmas 3, 2 and 1 give the bounds. ∎

Lean checks the counts behind edges 2 and 5 (`hyper`, `lin_form`), edge 3 (`edge_three`), edge 4 (`fold_step`), edge 6 (`alpha_round`) and edge 7 (`strat_equal`), each for one slot. It joins edges 6 and 7 with the conclusion of Lemma 4 as a hypothesis (`slot_assembly`), and checks the value of $\gamma/(2|F|)$ at P1 (`batch_P1`). The reading of slots from closures, and the argument that joins all the edges, are proved on paper.

Six of the seven bounds have a factor $n$, since the aggregator can see a shared challenge and then keep whichever slot was lucky. In general this loss is real.

**Proposition 3 (shared grinding does not amortize).** Let each cheating slot pass a shared challenge on a set of density at most $\epsilon$ that is fixed before the challenge, and let the verifier accept if all slots pass after at most $b'$ are dropped. Then some cheating slot survives with probability at most $(b'+1)\epsilon$, and $b'+1$ slots with disjoint sets of density $\epsilon$ attain this.

*Proof.* Fix $b'+1$ cheating slots, or all of them if there are fewer. If a cheating slot survives, one of these is kept and must pass. With disjoint sets, keep the one that passes. ∎

Lean proves both parts (`cheat_upper`, `cheat_tight`). Making up the factor takes $\log n$ more zero bits, or as much work as if every slot had ground alone. This is why each wallet grinds its own $\Delta$.

#### Checking a fold without the table

The verifier above needs the true $F_J$, which seems to mean repeating the aggregator's pass. But with folds of 16, 8 and 8, every entry of $F_J$ is one and the same linear function of a block of 1,024 rows. A wallet or validator can keep a secret random combination of the $2^{16}$ blocks, which takes 98 kB at P1, beside 1 MB for the secret coefficients. A validator that also checks hints uses longer blocks, and keeps a sketch of 12.6 MB with 8 kB of coefficients. Folding this one block must give the same combination of the entries of $F_J$. This is Freivalds' check for a matrix product, with one random vector that serves again and again because it stays secret.

**Lemma 6 (private sketch).** Arrange the table as a matrix $\mathsf{T}$ over a field $L$. A validator draws a secret uniform vector $\mathsf{s}$ and keeps the *sketch* $\mathsf{s}^T\mathsf{T}$, which it updates as the table grows. It accepts a claim $\mathsf{v}=\mathsf{Tr}$ if $\mathsf{s}^T\mathsf{v}=(\mathsf{s}^T\mathsf{T})\mathsf{r}$. True claims pass. Over $q_v$ adaptive claims, for which it shows only its verdicts, some false one passes with probability at most $q_v/|L|$.

*Proof.* Until a false claim passes, the verdicts are the true ones and do not depend on $\mathsf{s}$. In that run each false claim has a fixed $\mathsf{v}-\mathsf{Tr}\ne 0$, which is orthogonal to $\mathsf{s}$ with probability $1/|L|$. ∎

Lean proves this lemma as `true_passes` and `freivalds`, and the update of the sketch as `stream`. So a validator or wallet that has streamed every row once can check a posted $F_J$, or the $F_d$ of Section C, without the table. This adds $q_v/|L|$ to each of our bounds, and a wallet's verdict does not depend on its index. Someone must still make the linear pass.

The secret matters: whoever learns a validator's sketch can pass false table data, and so excess value, by that validator unseen. A sketch also needs expiry, since it serves only the recent prefixes. And its blocks have a fixed length. One sketch keeps up as the table grows, and it checks $F_J$ for any shape in which $A_1\cdots A_J$ divides that length, by one claim for each entry that a block folds to. But moving to longer blocks means streaming all the rows again.

**Hints.** For a single transaction or a few slots, the prover can post much less than the folded table, because our verifiers read it only at public points. In a batch, $\Gamma(\bar{f})$ reads $`\tilde{F}_J(\bar{e})`$ for each input, with $\bar{e}$ taken from $\bar{f}$. In a private cycle, an input's term for the table in $`\Phi_{\lambda}(\Omega,\Delta)`$ is a public weight times $\langle F_0,\Omega(e_1)\otimes\cdots\otimes\Omega(e_D)\rangle$, since that term is homogeneous of degree $D$.

Either is a weighted sum over the table. A *contraction* does the sum over the low part of the index and leaves a short vector. Its weights come from $\rho_0$ and any folding challenges, together with the low entries of $\bar{e}$ or with $`\Omega(e_1),\ldots,\Omega(e_{D-1})`$. So it has the form $\mathsf{Tr}$ for a public $\mathsf{r}$. The prover can post one for each input as a *hint*, and the validator checks it by Lemma 6 and finishes the sum. A true hint is a function of the table and of shown data, so privacy and spend authority are unchanged. Without hints, an invalid single transaction costs its sender nothing and each validator a full pass.

#### The compressed form

The messages $\mathsf{z}$, $\Pi$, $\bar{f}$ and those of the folds take 7.3 kB of the reference payment's slot, at P1 and $2^{26}$ rows. Apart from being hashed into the states, they enter only the three algebraic checks, which use no oracle. So the aggregator can replace them by digests, and prove these checks for all slots by one argument $\Sigma$. This argument has oracle types of its own, and its verifier may read a contraction of the true $F_J$.

To fit our proof, $\Sigma$ must fix the replaced messages round by round, at least up to a short list. Call it *$`(\ell_{\Sigma},\varepsilon_{\Sigma})`$-sound* if it obeys the rules of Section A and meets two conditions.

1. The closure of each state defines a list of at most $`\ell_{\Sigma}`$ histories of messages.
2. There are edges of density at most $`\varepsilon_{\Sigma}`$, each supported on one challenge input of a type of $\Sigma$'s own, with this property. In a database that contains an accepting verifier's pairs and has neither collisions nor these edges, some history passes all checks, and its part up to each state is in that state's list.

**Corollary 2.** With such a $\Sigma$, Theorem 5 holds for compressed batches, with $`\max(\ell_{\Sigma}\varepsilon_B,\varepsilon_{\Sigma})`$ in place of $\varepsilon_B$ and $`\ell_{\Sigma}\gamma`$ in place of $\gamma$.

*Proof.* Let each edge, and $\mathcal{C}'$, range over the list of its state. Then run the last paragraph of Theorem 5's proof on the passing history. ∎

Section E of [the gray-box pool](gray-box-pool-supply.md), a ledger with a similar session, builds such an argument over any finite fields. Each round's messages from all slots are committed together as Reed–Solomon codewords. Two evaluations at random points, called *out-of-domain samples*, single out one history, and sumchecks prove the checks. Finally a random combination of the codewords is sent, or committed again under a second code, and spot-checked. The argument needs the checks to have the form called (∗) there. They must be the same polynomial equations for every slot, of degree at most $D$ in its messages and its clear data. One of them may also read $`\tilde{F}_J`$ at points that are linear in the messages, within the same total degree.

We apply it over $`\mathbb{F}_p\subset L`$, with $n$ a power of two, and hash its parameters into $`\mathsf{st}_1`$. Each challenge of our session comes from the state that hashes the preceding commitment's two evaluations, or the messages themselves if $\Sigma$ leaves that round in clear. For $\mathsf{z}$ this state is $`\mathsf{st}_2`$, and $\lambda$ follows $\rho_J$ as before. The extra root of step 3 is hashed with the first fold's commitment. Step 8 sends the commitments, evaluations and clear rounds in place of the siblings of the replaced messages. The verifier makes all but the three algebraic checks itself.

**Lemma 7 (compressed batch).** (a) The algebraic checks of a posted slot have the form (∗). So this $\Sigma$ accepts honest sessions and is $`(1,\varepsilon_{\Sigma})`$-sound, for the $`\varepsilon_{\Sigma}`$ defined in Section E of the gray-box pool.

(b) Let $\mathsf{e}=2$ and $n\le 2^{10}$, and let a slot's replaced messages have at most $2^{12}$ entries. Let $\Sigma$ use one code or two. Let the first have rate $\varrho_1\ge 2^{-8}$ and length at most $2^{23}$, and the second, if there is one, rate $\varrho_2\ge 2^{-10}$. Let each code $i$ be queried at $t_i$ points with $z_q$ zero bits, where $t_i(\frac{1}{2}\log(1/\varrho_i)-\log 1.05)\ge 128-z_q$. Then $`\varepsilon_{\Sigma}\le 2^{-128}`$, if the other challenges on which it grinds have $`z_{\Sigma}=12`$ zero bits for $D=16$, or 13 for $D=32$.

*Proof.* (a) Let a slot's clear data be $`Y_{\iota}`$, $`\tilde{Z}_o`$, the powers $\vartheta^j$ for $j\le\tau+1$, the $m$ sums $\sum_j\vartheta^j\Delta_jj^i$, and the coordinates of its $t$ columns. The other challenges and the arity are common to all slots. Values and $\mathsf{net}$ are linear in the digits, so $`\phi_{0,\iota}`$ has degree 2 in the coefficients of $\bar{f}$ and the clear data, and each fold adds a term of degree 2. The vanishing polynomials have degree 16, $A_l$ or 2. The rest of the check at $\zeta$ is linear, except for $`\sum_{\iota}\lambda_{\iota}\tilde{F}_J(\bar{e}_{\iota})`$, which has degree $D_e\le D$. The column checks are linear, and the messages' lengths enforce their degree bounds.

Closures give the table from $`\mathsf{rt}_{-1}`$, and the clear data from the root of step 3, from $\mathsf{ed}$ and from $R_0$. Without collisions these are the verifier's values. A state links to one earlier state and to roots of distinct classes, and trees are binary, so the rules of Section A hold. The proof of the gray-box pool's compression lemma uses nothing else about its session, so it applies. Its failure events are our edges, each taken to be false for an invalid challenge.

(b) Of the five terms of $`\varepsilon_{\Sigma}`$, the first, second and fourth are below $2^{56}/|L|^2$ as in that proof, and the condition on $t_i$ bounds the fifth. The codes' decoding lists have at most 164 and 328 members. The numerator of the third term is the largest of $D+1$ times the first, twice the second and $1+\log_2n$, so the term is at most $`164(D+1)2^{-z_{\Sigma}}/|L|`$. This suffices, since $|L|>0.99\cdot 2^{128}$. The terms range over the codes in use, so with one code those of the second drop out. ∎

At P1 the reference payment's replaced messages have 595 entries for $2^{26}$ rows and 955 for $2^{32}$, well inside this range. If all allowed parameters are inside it, Corollary 2 and Theorem 7 hold with $`\ell_{\Sigma}=1`$ and $`\varepsilon_{\Sigma}=2^{-128}`$. The challenges of $\Sigma$ are long. Its row challenges have at most $2^{23}$ elements of $L$, and with at most $2^{20}$ queries per code and no more than $2^{23}$ linear forms in its step 4, every challenge stays within the allowance at the end of Section A.

The prototype of Section I runs this argument with one code, of rate $2^{-6}$ and length at most $2^{19}$, with $t_1=35$, $z_q=26$ and the $`z_{\Sigma}`$ of Lemma 7(b). Its queries give $35(3-\log 1.05)>102=128-z_q$, so the lemma applies. Our sizes and times for the compressed form are measured on it.

### F.3 Blindness and spend authority

An aggregator has more power than a reader of the ledger. It chooses the challenges that a wallet hears, and it can abort a session and watch the wallet try again. Yet if the wallet works from the true table, its messages in steps 1 to 7 show only the prefix, the shape and the arity, because fresh randomness masks everything else. This blindness is the reason that a session aborted before the release uses up no copy.

**Privacy game for batches.** The game is that of Section E. Expose and Test are unchanged, Name takes $(\chi,v)$, and the other calls are as follows.

- **Family** makes a family of $S$ notes.
- **Start** takes a table, a shape, a pair of notes $`(\mathsf{id}_0,\mathsf{id}_1)`$ for each input, outputs as in Spend, $v_x$ and $\mathsf{msg}$. In each world the inputs must be distinct, their rows must be in the table, the values must balance, and every family used must have an unopened tree. The two worlds must partition the inputs into families in the same way.
- **Next** takes any challenges, $`\mathsf{st}_2`$ and $i$, with $\zeta\ne 0$ and at most $t$ positions, and returns the session's next message. The wallet folds the whole table itself.
- **Release** requires, in both worlds, that the trees of its Start are still unopened, that its invoices are unused, and that the same-pair rule of Spend holds.

Sessions interleave freely, and any number of them may use one tree or invoice before a release. The check of step 8 makes public queries on shown data only, so the adversary can compute its verdict. The game therefore omits the check, and counts its queries in $Q$.

**Theorem 6 (blindness and privacy).** The advantage in this game is at most

```math
\varepsilon'_h=Q\max\Big(2^{-\kappa},\frac{2^{-\kappa'}}{|L|}\Big)+(kSQq_w+8k^2S^2q_w^2)2^{-\nu}+q_w2^{-128}.
```

With the same error, the messages of steps 1 to 7 can be sampled knowing only the table, the shape, the arity and what the adversary passes to Next.

With the P1 parameters of Section I, $`\varepsilon'_h\le Q2^{-255.9}+(2^7Qq_w+2^{17}q_w^2)2^{-256}+q_w2^{-128}`$.

*Proof.* We follow the proof of Theorem 3. The new step is a bijection between a session's randomness and its messages, which makes the messages uniform whatever the witness is.

**Private queries.** These now include the queries for $G_m(\sigma)$, $`\mathsf{in}_{\iota}`$ and $\mathsf{sd}$, which are published at the release. Also private are the queries for $\mathsf{ed}$, those to $`X_{\Delta}`$ and the digest over them, published at step 3, and those for the leaves, each published when its column is shown.

**The copies.** The hidden seeds of a tree are named by the $\Delta$ of the one session that releases it. Steps 2 and 3 of the resampling apply to each tree and label. We draw $C_j$ and solve for the hidden stream, so that $`V_j=q_j-\Delta_j\mathrm{Enc}(\mu)_j`$. We draw $\alpha$, or for an unexposed invoice we draw $Z$ at the release, and solve for $\mu$.

**The session.** Fix all this, and fix one session's challenges, completed arbitrarily after an abort. The session's own randomness is

```math
(\mathsf{m},\ \mathsf{n},\ \mathsf{n}',\ \text{pads},\ \omega,\ \text{zone},\ f',\ f_0).
```

For any $t+1$ distinct points, we claim that it maps bijectively to

```math
(Y,\ \tilde{Z},\ \tilde{t},\ \text{fold messages},\ \Pi,\ \bar{f}\text{ without }\bar{\omega}_0,\ f\text{ at those points},\ \mathsf{z}).
```

The two sides have the same size, so it is enough to recover the randomness from the messages.

1. The first four items give the masks and the pads.
2. The check at $\zeta$ gives $`\bar{\omega}_0`$, since $\Gamma$ does not read it and $\zeta\ne 0$.
3. All the constrained wires of $f$ are now known, and so are those of $f'=(\bar{f}-f)/\zeta$. They give $\Gamma(f+Xf')$. The rest of $\Pi$ is $`(1-X/\zeta)\sum_j\omega_jX^j+(X/\zeta)\sum_j\bar{\omega}_jX^j`$, which gives $\omega$.
4. The $t+1$ values of $f$ give the zone, through a Vandermonde matrix. This completes $f$ and $f'$, and then $\mathsf{z}$ gives $f_0$.

The adversary chooses its challenges adaptively, but each message depends only on earlier challenges. So a list of target messages fixes the challenges in turn, and then fixes one preimage. The game may therefore draw each item uniformly when it is shown, compute $`\bar{\omega}_0`$ and the columns of $f'$ and $f_0$ from the checks, and solve for the randomness afterwards. This is the claimed sampler. It needs the table only for $F_J$, which the check at $\zeta$ reads.

**The release.** It draws $\sigma$, $\mathsf{iv}$, the nodes, the digests and $C$ uniformly. It draws labels that are uniform and distinct within a tree, $\mathsf{pos}$ as before, and $Z_o$ and $`\mathsf{tg}_o`$ for honest invoices. It then publishes the masks $\mathsf{m},\mathsf{n},\mathsf{n}'$, solved from shown data. Nothing depends on $b$.

**The probability of Bad.** A call draws at most $4kS$ values among $\mathsf{iv}$, $\mathsf{hc}$, tree digests, $\mathsf{ck}$, $\sigma$, $\mathsf{sd}$, $r$ and $\mathsf{ed}$. Once $\mathsf{sd}$ is drawn, a leaf query names one leaf by $(x,\mathsf{sd})$. If that leaf is unopened, take $x$ as the spare one of the $t+1$ points, so that $f(x)$ and the salt are uniform given the view so far. An unpublished digest $l$ on an opened tree has a uniform $C$ in its input. The other new types contain $\sigma$, $\mathsf{sd}$, $r$ or $\mathsf{ed}$ before it is shown, and there are at most $kSq_w$ targets per type. ∎

Lean checks the bijection (`free_bij`) and its consequence that a session's messages have the same law for any two witnesses, for fixed challenges (`blind_fixed`). For adaptive ones (`blind_adaptive`) it assumes that each message depends only on earlier challenges, and that on every list of challenges the messages are read from the view for that list. It checks this for a wallet that is sent $\zeta$ after its first messages (`blind_wallet`). The steps that involve the oracle are proved on paper.

Theorem 6 takes a session's randomness to be true. At P1 that includes a 16-byte salt for each of the $N'$ leaves, so a wallet would rather expand it from a fresh $\nu$-bit seed. If one more expander does this, by a private query that is never published, the bound is unchanged: the seed is one more drawn value and one more target, and the counts for Bad have room for both. The theorem also takes elements of $`\mathbb{F}_p`$ to be exactly uniform. Reducing 192 bits, as at the end of Section A, moves each by a distance below $2^{-192}$, since $2^{192}\equiv 1$ modulo $p$. Apart from challenges, a call draws fewer than $2^{22}$ of them in the sets of Section I, which adds less than $q_w2^{-170}$.

Spend authority needs one more idea. A thief who reuses an honest opening must hit the same $\Delta$, and in Theorem 4 each copy offered one $\Delta$ to aim for. Now every session on a tree shows its $\Delta$ in step 3, and the aggregator can choose which session goes on to a release. To avoid a union bound over the sessions, we use a second obstacle. A slot that the thief prepares before the release must also predict the VOLE values $q_j$, which only the release shows.

The *effect* of a slot is its nullifiers, rows, tags, exit and message, together with $`\mathsf{st}_2`$, which fixes who receives the fee.

**Theorem 7 (spend authority, one holder).** Take the authority game of Section E with the calls above, so that there may be any number of sessions but only one release per tree. The probability that an accepted slot of the clear form shows an honest nullifier, with an effect that was not released, is at most

```math
\varepsilon'_h+Q^22^{-\nu}+Q\varepsilon_B+Q2^{-z_{\Delta}}\max(N^{-\tau},2p_{\mathcal{A}}/|L|).
```

Corollary 1 holds likewise. For the compressed form with an $`(\ell_{\Sigma},\varepsilon_{\Sigma})`$-sound $\Sigma$, replace $\varepsilon_B$ by $`\max(\ell_{\Sigma}\varepsilon_B,\varepsilon_{\Sigma})`$ and $`2p_{\mathcal{A}}`$ by $`2\ell_{\Sigma}p_{\mathcal{A}}`$.

At P1 the bound for the clear form is at most $`\varepsilon'_h+Q^22^{-256}+Q2^{-127.9}`$.

*Proof.* In the real game, exclude $`\mathcal{E}_0`$ over all queries. Closures are then fixed, so each of the edges 1, 4, 5, 6 and 7 of Theorem 5 can begin to hold only at its own query. Excluding them costs $Q\varepsilon_B$. Now pass to Game 1 as in Theorem 4. Extend Bad to any public query of the type of $\mathsf{sd}$ that holds the $\sigma$ of an unreleased or later session. The bound on Bad has already counted exactly this guess.

The *mark* of a public $`X_{\Delta}`$ query is the tree of the first input that has an honest $h$, below the $\mathsf{sd}$ in the query's $\mathsf{ed}$. For each new public query with a mark we exclude one event, chosen by the state at that time.

1. *The mark is released.* Exclude a valid answer with the released $\Delta$, which has probability $`2^{-z_{\Delta}}N^{-\tau}`$.
2. *The mark is unreleased, and* $\mathsf{sd}$ *belongs to an honest session.* Exclude a valid answer with the $\Delta$ of that session. As in Theorem 4, this has probability $`2^{-z_{\Delta}}N^{-\tau}`$ whichever of the two is drawn first.
3. *The mark is unreleased, and* $\mathsf{sd}$ *has a public preimage.* Honest leaves hold other values of $\mathsf{sd}$, so $`f^{*}`$ is read from public entries. Let $\iota$ be the marked input. By the extended Bad, $`\mathsf{m}_{\iota}`$ was published earlier or is a plain lazy sample. So in the difference $`\phi_{0,\iota}-F_0[i_{\iota}^{*}]`$ of edge 3, every term except $`\sum_j\vartheta^jq_{\iota j}`$ is independent of what the mark's later release draws. If that release shows the note, it draws $C$ and the shown streams afresh. Then $`q_{\iota}`$ is uniform in $L^{\tau}$, through $C_j$ if $\Delta_j\ne 0$ and through a stream otherwise. Exclude a valid answer that has $\vartheta=0$, or a zero difference at this $`q_{\iota}`$. That has probability at most $`2^{-z_{\Delta}}p_{\mathcal{A}}\cdot 2/|L|`$.

Take an accepted slot, and its first input with an honest $h$. As in Theorem 4, its path ends in an honest digest $l$, which the release of its tree published, and its challenge $`\Delta^{*}`$ is the released $\Delta$.

Suppose that the verifier's query to $`X_{\Delta}`$ was first made publicly. In case 1, its answer is the excluded one. In case 2, the verifier queries the preimage of $\mathsf{sd}$, so that session was released and is the one that opened the mark, which is again excluded. In case 3, the end of the proof of Theorem 5 gives a formed slot with $`\phi_{0,\iota}=F_0[i_{\iota}^{*}]`$, from edges 7, 1, 6, 5 and 4 alone, and this too is excluded.

So the verifier's query to $`X_{\Delta}`$ is an honest session's. That session was released, again because the verifier queries the preimage of $\mathsf{sd}$, and its $\mathsf{ed}$ and $\mathsf{sd}$ fix the effect. For the compressed form, take a union over the list of $`\mathsf{st}_2`$ in case 3. ∎

## G. Membership from a static store

In both ledgers, someone must go through the whole table for every new set of challenges. Can the table instead be encoded once, so that a spend reads only a small part of it, and that part says nothing about its row?

Cut the table into *tiles* of consecutive rows, and suppose at first that a row is one field element. Interpolate tile $b$ by a polynomial $`\mathsf{f}_b`$, so that its rows are the values $`\mathsf{f}_b(\zeta)`$. Then $W$ is the row at $\zeta$ exactly if

```math
\mathsf{f}_b=W+(X-\zeta)\,\mathsf{q}
```

for some polynomial $\mathsf{q}$. The spender commits to $b$, $\zeta$, $W$ and $\mathsf{q}$, and this identity is tested at a few random points $x$.

The test needs $`\mathsf{f}_b(x)`$ for a hidden $b$, and folding already lets us select a hidden entry from a public list. But this list has only one entry for each tile, where the table has one for each row. So we store it ahead of time for every possible $x$, and call it a *file*. A spend reads a few random files, whichever row it spends.

### The store and the protocol

So far an entry of a file is as long as a row. To make it two bytes, we work over a small field, $\mathbb{k}=\mathrm{GF}(2^{16})\subset K$. (At P2, we enlarge $K$ to 304 bits so that it has this subfield.) A row then becomes a polynomial of degree below $n_W$ over $\mathbb{k}$, and $X^{n_W}-\zeta$ takes the place of $X-\zeta$. A row's blocks in $K$ are formed with a $\mathbb{k}$-basis.

A tile has $n_t$ rows $`E_{b,\zeta}`$, where $\zeta$ ranges over an $`\mathbb{F}_2`$-subspace of $\mathbb{k}$ that has $n_t$ elements and a fixed basis. There are $2^{d'}$ tiles, padded with zero rows. The moduli $X^{n_W}-\zeta$ differ by constants, so they are coprime, and a unique $`\mathsf{f}_b`$ of degree below $n_Wn_t$ has $`\mathsf{f}_b\equiv E_{b,\zeta}`$ modulo each of them. For each $x$ in a set of $N_f$ elements of $\mathbb{k}$, file $x$ lists $`\mathsf{f}_b(x)`$ for every $b$. A tile is encoded once, when it closes.

The following steps replace the cycles of Section C, with challenges drawn afresh for each spend. They have a commitment of their own, which step 3 ties to the spend's proof.

0. *Commit.* For each input, commit to the row $W$, the bits of $b$, the $\log n_t$ coordinates of $\zeta$ in that basis, exactly $n_W(n_t-1)$ coefficients of $`\mathsf{q}=(\mathsf{f}_b-W)/(X^{n_W}-\zeta)`$, and uniform pads $`P_0,\ldots,P_{d'},P^{*}\in K`$.
1. *Sample.* The challenge is a uniform set of $t'$ files $x_j$, with uniform weights $`\mathsf{g}_j\in K`$. These give the list $`F_0[b]=\sum_j\mathsf{g}_j\mathsf{f}_b(x_j)`$. Send $`\epsilon_0=P_0+\sum_j\mathsf{g}_j\mathsf{q}(x_j)`$.
2. *Fold.* For $l=1,\ldots,d'$, send $\epsilon_l=P_l+s_l$ and draw $\rho_l$, with $s_l$ and $F_l$ as in Section C. The single entry of $`F_{d'}`$ is the *public claim*.
3. *Link.* The spend's proof commits to its predicted row $\hat{E}$ and to a copy of $`P^{*}`$. Then draw $`\rho^{*}`$, and send $`\epsilon^{*}=P^{*}+\rho^{*}\varphi_{\rho^{*}}(W)`$. The spend proves this equation with $\hat{E}$ for $W$.
4. *Prove* that the bits and coordinates are bits, so that $(b,\zeta)$ names a row, that the equations for $\epsilon_0$ and $`\epsilon^{*}`$ hold, and that

```math
\sum_j\mathsf{g}_j\big(W(x_j)+x_j^{n_W}\mathsf{q}(x_j)\big)+\zeta(\epsilon_0+P_0)+\sum_l(\epsilon_l+P_l)(\rho_l+b_l)=F_{d'}.
```

**Theorem 8 (membership from a static store).**

(a) An honest prover passes for every row of the table.

(b) Fix a committed vector over $K$ that names a row $(b,\zeta)$, and a candidate of the spend with $`\hat{E}\ne E_{b,\zeta}`$. Let the public claim be the true one. Then a statement of step 3 or step 4 is false, except with a round error of

```math
\binom{n_Wn_t-1}{t'}\Big/\binom{N_f}{t'}+\frac{1}{|K|}
```

in step 1, of $1/|K|$ in each fold, and of $n_E/|K|$ in step 3.

(c) For any challenges that depend only on earlier messages, the messages $\epsilon$ are uniform, and the files read do not depend on the row's index.

*Proof.* Put $\mathsf{h}=W+(X^{n_W}-\zeta)\mathsf{q}$. The committed lengths are fixed, so its degree is below $n_Wn_t$. Given the equation for $\epsilon_0$, the first two terms in step 4 add up to $`\psi_0=\sum_j\mathsf{g}_j\mathsf{h}(x_j)`$.

(a) Here $`\mathsf{h}=\mathsf{f}_b`$, so $\psi_0=F_0[b]$, and we continue as in Proposition 2.

(b) If $`W\ne E_{b,\zeta}`$, then $\mathsf{h}$ and $`\mathsf{f}_b`$ differ modulo $X^{n_W}-\zeta$, so they agree on fewer than $n_Wn_t$ points. Unless every $x_j$ is such a point, $\psi_0+F_0[b]$ is a nonzero linear form in $\mathsf{g}$. Each $s_l=\epsilon_l+P_l$ is fixed before $\rho_l$, so the argument for Fold in Theorem 2 carries this difference through the folds. If instead $`W=E_{b,\zeta}\ne\hat{E}`$, then the two equations for $`\epsilon^{*}`$ differ by a nonzero polynomial in $`\rho^{*}`$, of degree at most $n_E$.

(c) Each message has its own pad. ∎

Lean checks that tiles and quotients exist (`tile_crt`, `quot_exists`), and part (b) up to its last case, the link: the errors of step 1 and of one fold (`qc_sample_sound`, `binary_fold_step`), and their sum over the rounds (`qc_sound`).

The restriction on $\zeta$ is necessary. For any other $\zeta\in\mathbb{k}$, the remainder of $`\mathsf{f}_b`$ modulo $X^{n_W}-\zeta$ passes the equations of steps 1, 2 and 4. This remainder is a combination of the tile's rows with fixed nonzero coefficients in $\mathbb{k}$. So let a cheat fill a tile with rows of value zero. At P1, where $c$ fills three and a half coefficients, one row with $u'$ in the first three gives the remainder any $`c<2^{48}`$. A last row with $u'=0$ has $Z=\alpha'$ whatever its $\chi$ is, and so can make the remainder's $Z$ equal to the $\alpha$ of a note with $u=0$. That note then spends the remainder for the value $c$.

Theorem 8 concerns a single committed vector, so a ledger also needs a commitment for step 0, with a proof of step 4. Assume that these have lists of size $\ell_O$ and edges, in the sense defined for $\Sigma$ in Section F.2. Derive the challenges from a chain of states, as in Section F. The first state hashes the commitment, the prefix with its root $`\mathsf{rt}_{-1}`$, $n_t$, $d'$, $t'$ and the $N_f$ points. Each later one hashes the previous state, its challenge and the messages sent since, and the state for $`\rho^{*}`$ also hashes the spend's commitment of step 3. The last state, $`\rho^{*}`$ and each input's $`\epsilon^{*}`$ enter $`\mathsf{ch}_1`$ in place of $\theta_d$ and $\rho_d$, and they also enter the first challenge of the proof of step 4. The closure of each state then holds the list, and the rounds become edges, which take the place of Fold in Theorem 2. Their errors are multiplied by $`n_{\mathrm{in}}\ell_O`$ for spends with at most $`n_{\mathrm{in}}`$ inputs, or by $`n_{\mathrm{in}}\tau\ell_O`$ at the link. Section C's segments give one such commitment, with $\ell_O=\tau$. The vector is then a segment of the copy that the input opens anyway, and step 4 joins the transaction's constraints, where Hash, Batch and Open cover it.

### Costs and limits of the store

At P1 a row of 75 bytes has $n_W=38$ coefficients. Take tiles of $n_t=512$ rows and all $N_f=2^{16}$ files, so that the store is 3.4 times as large as the table. With $t'=76$, we [compute](../../code/systems/feed-forward-notes/parameters.py) an error of $2^{-133.3}$ in step 1, or $2^{-128.4}$ with the factor $2\tau$ for two inputs.

Each wallet stores its tile, 38 kB in size, and a spend accesses 152 bytes per tile. This amounts to 1/253 of the table: 20 MB instead of 5 GB for $2^{26}$ rows, and 1.3 GB instead of 322 GB for $2^{32}$. The cost remains linear, and a batch of more than 253 spends accesses less by sharing a single pass over the table. The gain is mainly the prover's, since a validator that takes hints already reads only its sketch, of 60 MB or 1.3 GB (Section I).

The proof is long. The quotient is roughly the length of a tile, and in each of the $\tau$ lanes a segment sends a correction for it, for a total of 0.58 MB per input. Each correction sums $N=256$ streams of its length, so each side also expands about 149 MB per input, more than a spend reads from the files at $2^{26}$ rows. A short proof requires a succinct commitment that is zero knowledge and has lists and edges, possibly along the lines of [Ames, Hazay, Ishai and Venkitasubramaniam](https://eprint.iacr.org/2022/1608)'s Ligero. Constructing one is an open problem, as is a privacy theorem for this ledger.

Privacy raises several issues. Before step 3, the wallet has to authenticate everything it folds. Should it fold a false list, the public claim at which its last equation holds can depend on the index, and a release can then reveal the tile. A possible fix is for block headers to commit to a running hash of each file, and for the wallet to download each of its $t'$ files entirely. Because the choice of files is a challenge of the spend, the fix lets the file server link the requester to that spend. A note also has to wait until its tile closes, and the wallet has to retrieve that tile without revealing which one. Downloading every row does this, and a cheaper way is open. Validators either keep the files or verify a posted $F_l$ with Lemma 6.

## H. State, signatures and other limits

Our theorems on privacy and spend authority let each copy be opened once and each invoice be used once. A wallet restored from a backup can break both rules by accident. We first see what is then lost. We then add a signature and a nonce, which protect the funds as long as payers keep one rule. They do not protect privacy.

### Opening twice and reusing an invoice

**Proposition 4 (a second opening or payment).** The following hold in our two ledgers.

(a) Two openings of one tree at $\Delta\ne\Delta'$ reveal $\mu$, the row and the value of every note shown on it. For Section F, suppose that the two challenges differ in at least $m$ lanes. In Section C the openings also reveal every segment of that tree that either of them shows.

(b) Two rows on one invoice with $\chi\ne\chi'$ reveal both values, and anyone can find such rows with one test per pair. For Section F, suppose that $\chi$ and $\chi'$ are independent over $`\mathbb{F}_p`$.

(c) The invoice's $\alpha$ is a viewing key for its row.

(d) Let the two challenges in (a) differ in every lane. Then the payer of any other note of the family can link that note's row to a spend that shows, as a sibling, the note's digest $l$ on this tree.

*Proof.* (a) In a lane with $`\Delta_j\ne\Delta'_j`$, all the seeds are known, so anyone can compute $`C_j+\sum_yr_{jy}`$. One such lane gives the segments of Section C, and $m$ of them give $\mu$ in Section F. Now use (c), with $\alpha=\mu+X(h)$.

(b) Solve $u=(Z+Z')/(\chi+\chi')$ in Section C, or $Z-Z'=v\chi-v'\chi'$ in Section F. The test is whether the solutions lie in $U$.

(c) On the note's row, $Z-\alpha$ is a product $u\chi$ with $u\in U$, and $u$ gives the value. On a row that an honest payer made for another invoice, it is such a product with probability at most $|U|/|F|$.

(d) All the seeds and $\mathsf{hc}$ are known. For a shown nullifier $h'$, the payer puts $\mu=\alpha-X(h')$, computes $C$ for each label, and compares $H(\mathsf{hc},\mathsf{lab},C)$ with the sibling. ∎

After (a), an observer can also steal. It still lacks the nodes that both openings hid, but it can open the tree at any challenge that hides those nodes again. Over 60 sampled pairs of openings, we [compute](../../code/systems/feed-forward-notes/reopen.py) that finding such a challenge takes a median of about $2^9$ times the usual grinding in Section C, and $2^{12}$ times in Section F. These figures leave the limit on co-path nodes out of the observer's search.

So an unsigned wallet must remember which trees it has opened, and must stop when they run out. Each release that fails to reach the chain costs a tree and the invoices that it paid, and the retry is linked to it by $h$. After $k$ such failures, the notes on these trees are frozen for good. A family has less room than a lone note. Spending eight notes one at a time takes 8 successes in 16 releases, which we miss with probability 0.15% if each release fails independently one time in five, and 40% if half the time.

### The signed variant

A signature can take over the job of spend authority, and it too stays outside the circuit. The payee hashes a fresh public key into $h$, and the spend shows that key with a signature under it. Since the invoice hides $h$, even the payer does not recognize the key.

Take any signature scheme whose oracles, if it has any, are independent of ours. The key can go in either of two places.

- *Per note:* $h=H(\mathsf{root},\mathsf{pk})$, where $\mathsf{root}$ is the root over the $k$ digests $l$ and $\mathsf{pk}$ is a fresh public key. The verifier checks one signature per input.
- *Per tree:* $\mathsf{hc}$ also hashes a fresh $\mathsf{pk}$. The verifier checks one signature per opened tree.

The signed digest is $`\mathsf{ch}_3`$ in a single transaction and $\mathsf{ed}$ in a batch. Keys and signatures are sent with the opening.

**Proposition 5 (signed variant).** Theorems 2 and 5 hold unchanged. Theorems 3 and 6 hold with $S^2q_w^22^{-\nu}$ added, where $S=1$ in Section C.

Now give the adversary a signing oracle and all of the wallet's secrets except the signing keys and any coins or state of signing. The probability that an accepted spend shows an honest nullifier, under a digest that its key did not sign, is at most $`Q^22^{-\nu}+\varepsilon_{\mathrm{sig}}`$, where $`\varepsilon_{\mathrm{sig}}`$ is the multi-key forging advantage. This holds for any number of openings and needs no soundness of $\Sigma$. Outside $`\mathcal{E}_0`$, a signed digest fixes the effect.

*Proof.* The supply proofs gain only further checks and one more link.

For privacy, make the call for $h$ private in Game 1 until the first opening. Its input holds the unshown $\mathsf{root}$, and the added term pays for the at most $Sq_w$ values of $h$ to differ. A key pair enters only the input of $h$ or $\mathsf{hc}$. So in both worlds it can be drawn at the first opening, it signs shown data, and it is reused exactly when the pair of notes is retried.

Finally, without collisions an honest $h$ leads to an honest key, so an accepted digest that this key did not sign is a forgery. The closure of $`\mathsf{ch}_3`$, or of $\mathsf{ed}$ with its $\mathsf{sd}$, holds the effect. ∎

### The seeded variant

A signature alone does not keep funds safe after a loss of state, because an invoice is a one-time address. Two rows on one invoice share one nullifier, so spending either destroys the other. A malicious aggregator can bring this about in our batch ledger. It withholds a release, waits until the restored wallet pays change from other notes to the same invoice, and then posts the first batch.

The remedy is to derive each note from a random nonce, so that a payee who has forgotten everything still never issues an invoice twice. The nonce goes on the ledger, where the payee can find it again.

This *seeded variant* has $S=1$ and is signed per note. A wallet has a seed $`\mathsf{sk}\in\{0,1\}^{\nu}`$.

- **Issuing.** For each invoice, change included, the wallet draws a fresh uniform *nonce* $`\mathsf{nc}\in\{0,1\}^{\nu}`$ at that moment. The nonce is never a counter and never comes from a stored supply. Each random value of the note, including $\mathsf{ck}$ and the signing key, is $G_s(\mathsf{sk},\mathsf{nc},\mathsf{name})$ for its own name. The invoice carries $\mathsf{nc}$.
- **Paying.** The payer posts $\mathsf{nc}$ beside the tag, and it is part of the effect. A single transaction hashes it into $`\mathsf{ch}_2`$. A slot masks it with $\nu$ more bits of $G_m(\sigma)$, and hashes the result into $\mathsf{ed}$.
- **Receiving.** For each row of the ledger, the payee derives $\mathsf{ck}$ from the row's nonce and checks the tag. On a match it rebuilds the note.
- **Payer rule.** A release, which in Section C is the publication of a transaction, pays distinct invoices. A payer releases a payment to an invoice only if each earlier release to that invoice shares a nullifier with the new one, or has expired, on a chain that is final past its window, without being accepted.
- **Mints.** A mint counts as a release with no nullifier and no expiry. Whatever authorizes the issuance covers its nonce and is accepted once.

**Proposition 6 (funds after loss of state).**

(a) In the seeded variant, Theorems 2 and 5 hold unchanged. Theorems 3 and 6 hold with $2q_w^22^{-\nu}$ added, where Test now names a wallet and any nonce that this wallet has not exposed.

(b) Let the signature scheme be stateless. Let payees keep only $\mathsf{sk}$, open any copy any number of times, and leak all their randomness except $\mathsf{sk}$, the signing keys and any coins of signing. Let honest payers keep the payer rule, and let each invoice be paid by at most one of them. Then the following hold, except with the errors of supply integrity and of Proposition 5, plus $(Qq_w+q_w^2)2^{-\nu}$. Accepted honest payments go to distinct notes. Those of these notes that have no accepted signed digest have unspent rows, and $\mathsf{pool}$ covers their values. The payee finds them with two calls per row of the ledger, and can spend each of them from any copy.

*Proof.* (a) The supply proofs fix $G_s$ and ignore $\mathsf{nc}$. In Game 1, the calls to $G_s$ are private and never published. A public query of this type has at most $q_w$ targets, each with an unshown seed, which the bound on Bad already counts. Except with probability $q_w^22^{-\nu}$, the seeds differ and each drawn nonce differs from all those drawn or tested before. Proposition 5 adds the same term. All the notes' randomness is then independent and uniform.

An output uses the same invoice in both worlds, so its nonce is the same uniform string. The bijection of Theorem 6 gains the nonce's mask on one side and the masked nonce on the other. A Test on a foreign nonce draws one $\mathsf{ck}$ and must present an unshown tag.

(b) Except with probability $Qq_w2^{-\nu}$, the adversary queries no seed, so the signing keys are independent of everything leaked. Whatever a wallet forgets, the nonces differ, and so do the notes' $\mathsf{iv}$ at the first position, except with probability $q_w^22^{-\nu}$. Without collisions, the issued notes then have distinct nullifiers.

Suppose that two honest releases to one invoice, which come from one payer, were both accepted. A signed digest fixes the prefix, and a final chain is not replaced, so the earlier one did not expire unaccepted. By the payer rule they share a nullifier, and the ledger would have refused the second.

A stateless signer acts as the signing oracle of Proposition 5 whatever it forgets, so a used nullifier has an accepted signed digest. The other notes are therefore valid claims, and Lemma 3 applies as in Corollary 1. An honest row has the true nonce and tag, and completeness does not depend on earlier openings. ∎

With a stateless signature scheme such as SLH-DSA, a payee thus needs to keep only its seed in order to spend. Part (b) does not protect a payment to a note that its payee has already spent from another row, and whoever reads an invoice can post such a row. Two kinds of state remain.

The first is the payer's. For change the rule asks nothing, since each attempt draws a new invoice. But a payer must remember a release to someone else's invoice until it expires and the chain is final. A payer that has lost this record can wait for $w_e$ blocks and finality, and then look for the tagged row, but two devices that hold one invoice must coordinate. A retry on the same invoice shows the values, by Proposition 4(b). A retry on a new invoice must also reuse an input, or the payee may be paid twice. The ledger could remove this state by refusing repeated nonces, but then anyone who read a release could block it by posting its nonce first.

The second is the record of opened copies. Privacy needs it in every variant, and lasts for $k$ openings. After that, a signed note can still be spent, at the price of showing its row and value.

Proposition 6 does not extend to families with $S>1$. Their notes share randomness, so a wallet that is rolled back can issue an invoice again.

### Posting a slot alone

A release uses up a copy, so we do not want it to depend on the aggregator's goodwill. Without the check of step 8, an aggregator could burn all the copies of a note with no table and no grinding. It would send $\rho_0=0$, which folds every table to zero, and collect releases that can never be accepted. With the check, a wallet in a clear batch releases only when it holds everything that it needs to post its slot by itself. A small change gives the same to a wallet in a compressed batch.

**Proposition 7 (a released slot can post itself).**

(a) After the check of step 8, the set $`\{i\}`$, with the wallet's messages, the siblings, the release and $F_J$ or hints, is accepted in clear form as long as the prefix is on the chain and unexpired, and the nullifiers are unused. It has the released effect. If the wallet checked $F_J$ by a sketch, this holds except with the error of Lemma 6.

(b) Let each state hash both the root over the clear messages and the digests of $\Sigma$. Let the ledger accept either form, with the other form's digests as opaque data, which step 8 also sends. Then (a), Theorem 6 and Proposition 5 hold, and Corollary 2 and Theorem 7 hold with $`\ell_{\Sigma}+1`$ in place of $`\ell_{\Sigma}`$.

*Proof.* (a) The verifier recomputes the states, challenges and leaves that the wallet has checked, and so its $\mathsf{ed}$. The other checks hold by completeness, since the wallet folded the true table with these challenges.

(b) The wallet's messages do not change. Add the clear history to the list of each state. A posting in either form then has a passing history with each prefix in its list. Each slot balances by itself, and a second posting of it repeats a nullifier. ∎

So a release of unspent notes fails only if it is kept off the chain until it expires, or the chain is reorganized. The fee still goes to the party named in $`\mathsf{st}_1`$, and how to pay a miner for a lone slot is open.

Under P1, with $2^{26}$ rows and 1,024 slots, the check [downloads](../../code/systems/feed-forward-notes/batch/sizes.out) 15 kB. Posted alone, a slot of the seeded variant signed with SLH-DSA-128s occupies 48 kB, compared with 34 kB inside a clear batch. It also requires two hints, each of 8 kB when validators hold a 12.6 MB sketch, which makes 65 kB in all. When $`\ell_{\Sigma}=1`$, part (b) adds at most one zero bit to each ground challenge of steps 2 to 7, and six digests to each compressed batch. The term of Lemma 4 gets no grinding, though it retains a surplus of at least 19 bits in every one of the four batch sets of Section I.

### Hiding values with a hash alone

Could a payer hide a value using only a hash and public messages from the payee? Not very well, because sending a hidden value is a form of key agreement.

**Proposition 8 (the oracle alone gives at most a quadratic gap).** Take a classical payment scheme in the random-oracle model, in which the payee shares no secret with anyone, all messages are public and have known senders, and the payee learns the value except with probability $\gamma_0$. Let $n_A$ bound the queries of the payer's side, the ledger included, and let $n_B$ bound those of the payee. Let the value be uniform on two choices. Then for every $\delta_0>0$, an observer with unlimited computation and $400n_An_B/\delta_0^2$ queries finds the value with probability at least $1-2\gamma_0-\delta_0$.

*Proof.* The scheme is a key agreement whose parties agree with probability at least $1-\gamma_0$. By Theorem 3.1 of [Barak and Mahmoody](https://eprint.iacr.org/2008/032), such an observer agrees with the payee with probability at least $1-\gamma_0-\delta_0$. The payee is wrong with probability at most $\gamma_0$. ∎

To do better, a classical scheme needs a shared secret or a public-key step, such as ML-KEM. The proposition does not ask for a message from the payee for each note.

Our shared secret is the invoice. By Proposition 4(c), the privacy of the value and of the payee rests on the channel that carried it, even after the payment. Supply integrity, spend authority and the secrecy of the spent row do not, since their games give the invoices to the adversary.

### The remaining limits, in outline

**Invoices.** Every note needs a new invoice, change included, and so does every retry after a release. A list of invoices given out in advance must be encrypted and belong to one payer. Anyone who reads an invoice can pay dust to it with a valid tag, and a payee who spends that row burns the real payment. So we give up three of our goals: [no contact with the payee for each note](../../goals.md#r16), [finding payments without trying every row](../../goals.md#r28), and [no raw secret sent out of band](../../goals.md#r38).

**Hardware wallets.** Our wallet is a single trusted party. Splitting it directly, into a device that approves payments and an untrusted host that proves them, is insecure. The host could choose $\mu$ for an $h$ of its own, have a dust row on the same invoice spent, collude with the payee to show a false value, or freeze a note with a junk $h$. A secure split is open, and so are transactions with several holders.

**Concurrent sessions.** Two sessions of one family take the same tree, so one must abort when the other releases. Our game simply refuses the second release. In a real wallet that abort is a leak, unless more state prevents it. And a live session that is cloned or rolled back can answer step 6 for two values of $\zeta$, which shows $f$, and with it the rows and values.

**Reading the table.** A wallet needs the rows that fold into the same entry as its own, and an authentic $F_J$ or $F_d$. If it does not check the folded table, a false entry makes its proof fail or pass depending on its index. Downloading every row meets both needs, while fetching only its neighbors shows which entry is its own. Consensus must also fix the prefix, since a party who could choose it would find the wallet's row by bisection.

**Spam.** A slot needs no witness until its release. For 0.5 MB of upload, a stranger can occupy a slot, stall each round, and leave up to $t+2$ sibling digests in the compressed form. Admission control is open, as it is for registrations, private cycles and file servers.

**The ledger.** Nullifiers are never pruned, a new validator replays every proof, and proofs neither merge nor unmerge. A transaction shows its arity, and whether its inputs share a tree. Adding dummy inputs is open, as is [raising a fee without a new proof](../recursion/subset-closed-stamps.md). There is no compact viewing key for a whole wallet. Spending from windows of recent rows would bound the table, but it would show the age of notes and split the batches.

## I. Parameters, costs and the prototype

The reference payment at both profiles and for two sizes of table, in kB, is as follows. Apart from the prototype's own, the sizes in this section are produced by [one script for the parameters and the unsigned forms](../../code/systems/feed-forward-notes/parameters.py) and [a second one for the totals](../../code/systems/feed-forward-notes/totals.py). These figures assume co-paths of the greatest allowed length. Every timing is measured on a single core of an Intel Xeon Platinum 8488C.

| Form | Rows | P1, unsigned | P1, signed | P2, unsigned | P2, signed |
| --- | --- | --- | --- | --- | --- |
| Single, private cycle | $2^{26}$ | 14.3 | 30.2 | 36.8 | 96.6 |
| Single, private cycle | $2^{32}$ | 16.8 | 32.6 | 42.1 | 101.9 |
| Clear batch of 1,024 | $2^{26}$ | 14.3–18.1 | 33.9 | 36.5–44.8 | 104.6 |
| Clear batch of 1,024 | $2^{32}$ | 22.2–26.0 | 41.8 | 54.8–63.2 | 123.0 |
| Compressed batch of 1,024 | $2^{26}$ | 6.3–10.0 | 25.9 | | |
| Compressed batch of 1,024 | $2^{32}$ | 6.5–10.3 | 26.1 | | |

A range runs from one opened tree to two. The signed sizes, here and at the top of this page, are for the seeded variant, which has two trees, two nonces, and two keys with their signatures. A key and signature take 7,888 bytes with SLH-DSA-128s at P1, and 29,856 with SLH-DSA-256s at P2 (FIPS 205). Any standard stateless scheme fits Propositions 5 and 6, and changes the total by twice its difference from these.

### Single transactions

Both sets have $k=16$ copies, seeds of $\kappa=256$ bits and $\ell=8$. They allow $M\le 2^{26}$, $B\le 2^{24}$ and $D\le 4$. The fractions $`p_{\mathcal{A}}`$, here and for batches, are counted exactly.

| Parameter | P1 | P2 |
| --- | --- | --- |
| Digest bits $\nu$ | 256 | 384 |
| Lanes $\tau$; zero bits $`z_{\Delta}`$ | 15; 10 | 32; 8 |
| Co-path limit $T$; $`\log p_{\mathcal{A}}`$ | 96; −5.9 | 208; −7.6 |
| Bits of $F$; of $K$ | 272; 160 | 408; 296 |
| Blocks per row $n_E$ | 4 | 3 |
| Log of the bound on Open; Fold; Hash | −128; −128.5; −129.3 | −262; −264; −263 |
| Candidates $g$; $\log(g^2/(2\vert F\vert))$ | 240; −257.2 | 512; −391 |
| Bytes of a row; of an invoice, unsigned | 75; 73 | 109; 106 |
| Quantum supply bound reaches 1 at | $2^{62.7}$ queries | $2^{126.8}$ queries |

At P2, one more byte of digest ($\nu=392$) would bring the quantum bound at $2^{128}$ queries down to 0.094.

The rest of our figures for single transactions are at P1. A private cycle has $(A,D)=(91,4)$ at $2^{26}$ rows and $(256,4)$ at $2^{32}$. At $2^{26}$, each input takes 5,665 of the unsigned transaction's 14,331 bytes, and each output only 672.

Making a note costs $3k\tau N$ short hash calls, or about 184,000. Its SLH-DSA-128s key costs another 287,743, and a signature 2,185,944, as counted by [Saarinen](https://eprint.iacr.org/2024/367). A spend grinds through $2^{16}$ calls, and each side makes about 19,000 per input.

The table is more expensive than the hashing. In a private cycle, a verifier of the reference payment computes $5R$ products in $K$, and the prover computes more. Each row takes three products to compress it, and one more for each of the two inputs. [Our implementation of this pass](../../code/systems/feed-forward-notes/table_pass.c) runs at [1.5 ns per product for $A=91$ and 1.3 ns for $A=256$](../../code/systems/feed-forward-notes/table_pass_times.out). The validator costs listed next are derived from its timings. The pass over $2^{32}$ rows is timed with $A=256$ on $2^{26}$ rows, where it takes 0.44 s, and multiplied by 64.

| Rows | Pass over the table | With hints | Hint per input | Sketch |
| --- | --- | --- | --- | --- |
| $2^{26}$ | 0.52 s, over 5 GB | 6 ms | 1.8 kB | 60 MB |
| $2^{32}$ | 28 s, over 322 GB | 0.12 s | 5.1 kB | 1.3 GB |

A shared cycle needs only one pass for all its spends, at a price in bytes and delay. At $2^{32}$ rows, take $(d,A,D)=(14,64,3)$. The folds then need $4R$ products for the whole cycle, at a measured 2.35 ns each, or 40 core-seconds when scaled in the same way, either from each validator or, by Lemma 6, from one party who posts 5.2 MB. An unsigned payment grows from 16.8 kB to 23.7 kB if all the leaves are listed on chain, or to 43.8 kB with Merkle paths at $M=2^{22}$. It also waits for $d+1=15$ rounds on chain, which is 45 blocks at three blocks each, and then for finality.

### Batches

These four sets have $k=16$, $\kappa=256$, $\ell=7$ and $z_x=28$, and allow $n\le 2^{10}$ and $S\le 8$. They are made for the arity of the reference payment, and allow any arity with no more wires. More wires need their own $t$, $s$ and $N'$: with those of the first set, a third output (16 wires) raises the bound on edge 1 to about $2^{-80}$, and a third input (87 wires) raises it above 1.

| Parameter | P1, $2^{26}$ rows | P1, $2^{32}$ rows | P2, $2^{26}$ rows | P2, $2^{32}$ rows |
| --- | --- | --- | --- | --- |
| Field degree $\mathsf{e}$; length $m$ | 2; 3 | 2; 3 | 5; 2 | 5; 2 |
| Lanes $\tau$; zero bits $`z_{\Delta}`$ | 19; 10 | 19; 10 | 37; 11 | 37; 11 |
| Co-path limit $T$; $`\log p_{\mathcal{A}}`$ | 98; −10.3 | 98; −10.3 | 205; −9.2 | 205; −9.2 |
| Folds $A_l$; degree $D$ | 16, 8, 8; 16 | 32, 32, 16; 32 | 16, 8, 8; 16 | 32, 32, 16; 32 |
| Wires $n_f$; multiplier degree $s$ | 242; 37 | 360; 49 | 299; 45 | 419; 57 |
| Leaves $N'$; positions $t$ | 16,380; 20 | 16,368; 22 | 16,356; 47 | 16,371; 51 |
| Salt bits $\kappa'$ | 128 | 128 | 0 | 0 |
| Zero bits $z_0$; $z_l$; $`z_{\lambda}`$; $`z_{\zeta}`$ | 11; 14, 13, 13; 11; 15 | 11; 15, 15, 14; 11; 16 | all 0 | all 0 |
| Bytes of a slot with one tree; two | 5,983; 9,759 | 6,095; 9,871 | 16,199; 24,583 | 16,551; 24,935 |
| Bytes of its clear messages | 7,288 | 12,008 | 17,672 | 28,008 |

At P2 they give $\varepsilon_B\le 2^{-262}$ and $`\gamma/(2|F|)<2^{-555}`$. At both profiles, the quantum supply bound reaches 1 where it does for single transactions. Tags have 128 bits in both ledgers, so the privacy bounds keep their term $q_w2^{-128}$ for online guesses even at P2. Tags of 256 bits would cost 32 bytes more per payment.

A wallet at P1 grinds through $`2^{z_{\Delta}}/p_{\mathcal{A}}=2^{20.3}`$ calls in each session. A single note on its own needs 117,000 calls (404,000 including its key), while an unsigned note in a family of eight needs 49,000.

In addition to the slots, the clear form posts their messages and one $F_J$, whose size at P1 is 1.05 MB at $2^{26}$ rows and 4.2 MB at $2^{32}$. The compressed form instead posts the argument $\Sigma$, along with a contraction of $F_J$. This occupies 0.29 MB at $2^{26}$ rows and 0.40 MB at $2^{32}$ when there are 1,024 slots. Each form also carries 6 to 7 kB of position paths and counters per batch, which our sizes include. Whichever form is used, the per-payment cost rises as the batch gets smaller. In the following table, sizes are in kB, for P1, unsigned and with one tree.

| Slots | 1,024 | 256 | 64 |
| --- | --- | --- | --- |
| Clear, $2^{26}$ rows | 14.3 | 17.4 | 29.8 |
| Clear, $2^{32}$ rows | 22.2 | 34.5 | 83.7 |
| Compressed, $2^{26}$ rows | 6.3 | 6.7 | 8.0 |
| Compressed, $2^{32}$ rows | 6.5 | 7.2 | 9.3 |

Signing that single tree adds 7.9 kB. The seeded variant, which has two signed trees, needs 19.6 kB more.

### Scale

To fill a batch of 1,024 every 15 seconds, one aggregator needs 68 payments per second of one arity. But a ledger that busy soon has a large table. At 100 payments per second, it reaches $2^{26}$ rows in 3.9 days and $2^{32}$ in 249.

On the batch ledger, a seeded wallet downloads 96 bytes for each row. With the same rate of 100 payments per second, that amounts to 1.7 GB a day, and restoring at $2^{32}$ rows needs 412 GB. By that point the wallet stores 786 kB of neighboring rows per note, compared with 49 kB at $2^{26}$. The aggregator's pass sits in the middle of every session. Extrapolated from $2^{26}$ rows, it then runs for around 80 core-seconds over 206 GB held in memory.

The nullifiers grow too. After 33 days at this rate they take more than the 18 GB that [we estimate](../sets/healing-exposed-nullifiers.md) for a ledger that keeps 0.3 kB per payment and prunes it after about a week. How to bound all this growth is open.

### The prototype

The batch ledger of Section F, with the two P1 sets above, is built in [a Rust prototype](../../code/systems/feed-forward-notes/batch). It supports families, steps 1 to 8, the clear form with $F_J$ or with hints, the compressed form, sessions that allow either form as in Proposition 7(b), the seeded variant, sketches, and a ledger that parses postings from bytes. Every oracle is BLAKE3, using the types, classes and trees of Section A, and a challenge and its zero bits come out of one call. Seed trees, the digests of rows and leaves, Merkle nodes and challenges use [keyed modes](hash-modes.md#the-assumption), which we assume to act as a random oracle. For the argument $\Sigma$ there is one code, of rate $2^{-6}$, with 35 queries and $z_q=26$. Signatures are SLH-DSA-SHA2-128s, from OpenSSL. The wallet runs as one party. The code does not run in constant time, and our privacy games do not see the response times that an aggregator can measure. Slots always have two inputs and two outputs, no wallet pays an invoice twice, and seeded test values are used where true randomness would be.

Over $2^{26}$ synthetic rows and 1,024 slots, the reference payment [is 14,250 bytes long](../../code/systems/feed-forward-notes/batch/sizes.out) in the clear form and 6,218 compressed with one tree, and 33,816 and 25,781 in the seeded variant. Per tree, the measured sizes fall approximately 50 bytes short of the computed ones, because an allowed co-path averages 96.4 nodes. A wallet uploads 0.53 MB ahead of its release. It also downloads $F_J$ and checks it against a 98 kB sketch. On the validator's side the sketch is 12.6 MB, or 101 MB for the second shape.

Network time is excluded from [the times](../../code/systems/feed-forward-notes/batch/batch_times.out) in the table, which are for batches of 1,024. In the second shape the table still contains $2^{26}$ rows, with padding making up the rest, and this padding changes nothing but the aggregator's pass.

| Time | Shape for $2^{26}$ rows | Shape for $2^{32}$ rows |
| --- | --- | --- |
| Wallet, unsigned | 18 ms | 32 ms |
| Validator per payment, clear: one tree; two; seeded | 0.81; 0.91; 1.5 ms | 2.1; 2.2; 2.8 ms |
| The same, compressed | 0.23; 0.35; 0.97 ms | 0.25; 0.37; 0.99 ms |
| Validator, lone slot with hints, seeded | 3.8 ms | 23 ms |

Step 3 accounts for about 12 ms of the wallet's time, of which 9 ms are the $2^{20.3}$ calls, at 7 ns each, that grind $\Delta$. A family of one, two or eight notes is made in 2.7, 3.4 or 8.0 ms. In the seeded variant a note is 42 ms slower because of its key, and the two signatures make a release 0.63 s slower and its verification 0.62 ms slower.

A compressed batch over $2^{26}$ rows costs the aggregator about 7.5 core-seconds: 1.2 for the pass over the table, 0.4 for the trees over the wallets' leaves, 2.7 for $\Sigma$, 0.8 for checking the slots and their releases, and on average 2.4 for grinding. Clear batches skip the work on $\Sigma$. In a session that allows either form, the wallets' grinding doubles, as does most of the aggregator's.

[Tests](../../code/systems/feed-forward-notes/batch/tests.out) put a small ledger through aborts, expiry, retries, lone postings and a restore from the seed. They flip individual bits of postings and attempt attacks on supply, on the three algebraic checks, on each step of $\Sigma$, on spend authority and on step 8. Many attacks are repeated with one check disabled, and then they succeed. A tree's second opening locates the row and its value, as in Proposition 4(a), and the bijection of Theorem 6 is checked by computing ranks.

### Lean and code

The bounds in [the Lean files](../../lean/systems/feed-forward-notes) are classical: an attacker is modeled there as a decision tree querying a random function. The files contain proofs of Lemma 1(a) and (c), Lemmas 2, 3, 5 and 6, Proposition 3, and Theorem 1, the last with extraction taken as a hypothesis. Of Theorems 2, 5, 6 and 8, Lean checks the steps listed after each proof, and the steps of Lemma 4 are checked in [the folder for shared-challenge batch proofs](../../lean/recursion/shared-challenge-batch-proofs). Everything else is proved on paper. This includes the quantum bounds, the privacy and spend-authority games, and the arguments that connect the steps. The scripts and the prototype are in [the code folder](../../code/systems/feed-forward-notes).

## Related work

[Scafuro and Zhang](https://eprint.iacr.org/2021/1054) show that an anonymous signature needs no hash circuit. Their one-time traceable ring signature uses a random oracle only as a black box, and as with our copies, a signer who uses a key twice is exposed. Its size is linear in the ring. [Scafuro](https://doi.org/10.1007/978-3-031-14791-3_26)'s black-box anonymous commit-and-prove is in the same spirit.

[Chiang et al.](https://eprint.iacr.org/2025/113) build an anonymous ledger from symmetric primitives in their Section 7, with VOLE-in-the-head and the same one-hot selectors as ours. They evaluate AES in the circuit, and the proof for two inputs and two outputs takes 35 kB with a ring of $2^4$. [Goel, Green, Hall-Andersen and Kaptchuk](https://eprint.iacr.org/2021/1656) also build ring transactions from symmetric primitives, with membership proofs of logarithmic size.

Our [shared-challenge batch proof](../recursion/shared-challenge-batch-proofs.md) also uses the test of Lemma 4 and one Merkle tree for all wallets, but it keeps the hash in the circuit. It takes 19 to 22 kB per wallet in a batch of 128 with no drop-outs, for a demonstration circuit of about 2,000 hash calls. Our shortest clear form with SLH-DSA takes 22.2 kB in a batch of 1,024, with both inputs on one signed tree.

Among the tools, [Bouillaguet et al.](https://eprint.iacr.org/2025/895) study commitments that can be extended before proving, as our segments are. [Hazay et al.](https://eprint.iacr.org/2024/1427) prove disjunctions from VOLE with communication logarithmic in the number of branches. [Feneuil, Rivain, Vergnaud and Warmé-Janville](https://eprint.iacr.org/2026/1125) hash Merkle leaves across parties, for threshold signatures. Close to Section G, [Campanelli et al.](https://eprint.iacr.org/2025/238) preprocess a table to get a hash-based lookup with a sublinear prover, which does not hide the index.
