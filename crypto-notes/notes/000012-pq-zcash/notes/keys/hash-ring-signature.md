# A hash-based ring signature and a one-message shielded transaction

A shielded spend says "one of these notes is mine" without saying which, and shows a *nullifier* that would give away a second spend of the same note. A linkable ring signature says the same of a list of public keys, and calls its nullifier a *linking tag*. [Tachyon](../../01-tachyon.md), the proposed next protocol for Zcash, hides a spend inside a recursive proof. What can we do if we have only a hash function, and never evaluate it inside a proof?

Here a wallet proves a spend in one message, and all that it proves is field arithmetic, so the whole ledger can be analyzed in the random-oracle model. A signature on a ring of $2^{26}$ keys takes 4.9 kB, and a transaction that spends two of $2^{26}$ notes takes 10.4 kB. The price is that a key has only eight uses, that its owner must remember every use, and that someone reads the whole list for every spend.

## The idea

To make a key, draw a random string $\mu$, commit to it under a digest $h$, and publish

```math
\alpha=\mu+X(h),
```

where $X$ is a hash function and addition is XOR.

Suppose that the ring is $\alpha_1,\alpha_2,\alpha_3$ and the second key is ours. We show $h$. The verifier computes $X(h)$ itself and adds it to every key, which gives three random-looking strings: $\alpha_1+X(h)$, then $\mu$, then $\alpha_3+X(h)$. We prove that the string committed under $h$ is one of the three, without saying which. Our secret key is the randomness behind that commitment, since anyone can now list the three strings.

To sign for $\alpha_1$, we would need a digest $h'$ that commits to $\alpha_1+X(h')$, and we learn that string only after $h'$ is fixed. For the same reason, giving our own key two digests is about as hard as finding a collision. So $h$ serves as the linking tag.

The commitment is made of hashes too, yet it also stays out of the relation. It is the first message of a *VOLE-in-the-head* proof ([Baum et al.](https://eprint.iacr.org/2023/996)), made early. Such a proof starts from a tree of random seeds. It ends by *opening* the tree, which reveals all but a few of the seeds, and the verifier hashes these itself.

Two different openings of one tree reveal the string that it holds, and with it which key is ours. So $h$ commits to $\mu$ in eight trees, its *copies*, and each signature uses up one. Nobody checks that the copies agree. A cheater who fills them with different strings gains only a short list of candidates, and each must still hit a random target.

[Lu, Au and Zhang](https://eprint.iacr.org/2018/857) mask a ring key with the hash of its tag in this way, and [Wang, Chen and Ma](https://eprint.iacr.org/2019/371) make that a general compiler. From the blind signatures of [Baum et al.](https://eprint.iacr.org/2026/109) we take the step of adding a committed string to the hash of its own commitment. Our page on [feed-forward notes](../systems/feed-forward-notes.md) builds two more ledgers on that step.

**From keys to notes.** A note must also carry a hidden value. The payee applies the same recipe to a longer string, reads the result as a pair $(\alpha,u)$, and sends it privately to the payer as an *invoice*. Think of the pair as the line $\chi\mapsto\alpha+\chi u$. To pay $v$, the payer commits to the line and receives a random challenge $\chi$. It publishes one point of the line, $Z=\alpha+\chi u$, and the masked value $c=v+u$. The triple $(\chi,Z,c)$ becomes a *row* of the public *table*.

One point of a random line says nothing about its slope $u$, so the value is hidden. But nobody can steer a different line through that point, because the point moves randomly with $\chi$ and a spender's line moves randomly with $X(h)$. To spend, the payee shows $h$ as its nullifier. It proves that its line passes through some row, and that this row's value $c+u$ goes into the balance.

## What it gives and costs

Our strongest results hold even if every party is corrupt, and against quantum attackers. The unspent notes are worth no more than the ledger's public balance, which we call *supply integrity* (Theorem 2). Signatures show no more distinct tags than their rings have keys (Theorem 3).

Against classical attackers, we also prove privacy and *spend authority*. A spend keeps its row hidden, even from the payer who created that row (Theorem 4), and no other party can sign under an honest tag, spend an honest note or redirect a payment (Theorem 5). Both results assume four things: that each copy is opened at most once, that each invoice is sent privately and used at most once, that every note has a single holder, and that wallets see the authentic table. No proof is given that a new row hides its payee. These proofs are on paper, in the random-oracle model. Part of the algebra they rely on is [proved in Lean](#code-and-lean), namely the completeness and soundness of the relation (Lemma 2) and the check of a pass (Lemma 5).

The construction has three *forms*: the ring signature, and two transactions with two inputs and two outputs. In the *direct* form the wallet reads the whole table for each spend, which we call a *pass*. In the *split* form the wallet still streams each row once as it arrives, but an untrusted server makes the pass. The server learns which transaction is its client's, but not which rows are spent. A validator can hand off its pass too. It keeps a small secret *sketch* in place of the table, and uses it to check a *hint* from anyone who holds the table.

Here are the costs for $2^{26}$ rows, with [times](../../code/keys/hash-ring-signature/prototype/times.out) of our [prototype](../../code/keys/hash-ring-signature) on one core of a Xeon Platinum 8488C. They are for our *small* parameter set at [profile P1](../../conventions.md#security-bounds), which asks for an error of $2^{-128}$ per round and 256-bit digests and seeds. Section I adds a *fast* set, and profile P2, with $2^{-256}$ and 384-bit digests.

| | Ring | Direct | Split |
|-|-|-|-|
| Size in bytes | 4,931 | 10,398 | 10,834 |
| The same with 128-bit seeds, below P1 | 3,347 | 7,230 | 7,666 |
| Table | 2.1 GB | 5.4 GB | 5.4 GB |
| Proving | 0.9 s | 1.3 s | wallet 0.18 s, server 1.1 s |
| Verifying with the table, once it is hashed | 0.8 s | 1.1 s | 1.1 s |
| Verifying with a hint | 35 ms | 65 ms | 72 ms |
| Size with the hint | 21.5 kB | 43.5 kB | 44.0 kB |

Making a key or note takes 0.2 s. The server's answer is 4.1 MB, and the wallet's stream of rows is 4.9 GB. A validator's sketch of the ledger is 5.2 MB, plus 47 MB per year to serve its earlier states, and every validator also keeps all the nullifiers. For ring signatures, hints serve only rings that are prefixes of one fixed list.

Two limits matter most. The first is state. A wallet that is rolled back or cloned can open a copy again. That exposes the signer and lets an observer forge, which on our prototype typically takes seconds. The chain does not record a transaction that was sent and never landed, so this cannot be a [stateless wallet](../../goals.md#r39), whose files are only a cache. Adding a standard signature prevents the forgery but not the exposure. If that signature is post-quantum and the wallet uses true randomness, theft is bounded against quantum attackers too (Section H).

The other limitation is growth. With no merging and no pruning, each transaction's 10.4 kB remains on chain. A Tachyon payment with the same shape [is 7.0 kB](../../code/shared/tachyon-sizes) unmerged and 0.77 kB after merging. A pass, too, grows with the ledger's history, which at 100 transactions per second reaches $2^{26}$ rows in four days (Section I).

## A. The oracles and the database lemma

Addition is XOR unless we speak of integers, and $`[n]=\{1,\ldots,n\}`$. Seeds and other tree nodes have $\kappa$ bits. Digests, salts, nonces, keys and the trees' $\mathsf{iv}$ have $\nu$ bits. We use three kinds of independent random oracles, obtained from one by domain separation.

- $H$ returns digests.
- The *challenge oracles* $X,X_1,X_B,X_A$ return uniform elements of stated sets. Each takes a 32-bit counter and returns $z$ more bits in the same answer, which is *valid* only if these bits are zero. Honest parties *grind* for the least valid counter. In all our parameter sets the probability that there is none is below $e^{-4000}$, and we ignore it.
- The *expanders* $P,G_1,G_2,G_3$ return tree nodes, streams of bits, credit tags and seeded randomness. The soundness proofs let them be arbitrary fixed functions.

Every input has a type and a unique encoding, with lengths fixed by the type, the form and the table's shape, and verifiers reject other lengths. Every type holds the *context*: whether this is a ring or a ledger, whether it is the signed variant of Section H, the parameters $\kappa,\nu,\tau,\ell,k,z_X,m,K_0$ (Section B), the tree layout and the encoding. A key or note keeps its context for life, a ledger has one context, and a statement is about one context unless it says otherwise.

A query of any length counts once. All bounds are for these ideal oracles, and we do not prove that they carry over to an iterated hash.

### Cheating leaves a trace

Our soundness proofs look only at the list of queries and answers. They read the adversary's commitments by following digests back to their preimages, and show that a successful cheat leaves a collision or a lucky challenge in the list. It then suffices to bound the probability that one more query creates such a trace.

The *class* of an input to $H$ is its type together with its tweak, which is the level for a Merkle node, the step for a chain, and $(\mathsf{iv},j,y)$ for a seed commitment. A *pointer* is a position in an input that holds a digest and names the class that the verifier expects there. The construction obeys three rules.

1. Classes are ordered, and a pointer in an input to $H$ names a lower class.
2. No input has more than two pointers to one class.
3. When a challenge must follow an earlier one, the earlier one is hashed as raw data. So nothing points to a challenge.

A *database* $\mathcal{D}$ is a finite set of *entries*, pairs of an input and its answer, for $H$ and the challenge oracles. An input *links* to an entry if one of its pointers names that entry's class and holds its digest. A *collision* is two entries of one class with one digest. In a database without collisions, the *closure* of an input is the set of entries reached from it by links. It is everything that the input is known to commit to.

An *edge* is one way to be lucky. It has one or two challenge inputs as its *support*, and a predicate that reads only these inputs, their answers and their closures. It does not hold if an input of its support is missing or invalid, or if a preimage that its definition needs is missing. A database is *bad* if it has a collision or some edge holds, and *good* otherwise. Let $\delta(t)$ be a nondecreasing bound on the probability that a new challenge input with a uniform answer makes a good database of $t$ entries bad.

**Lemma 1 (database lemma).** Take a game whose winner is decided by a classical deterministic verifier, and count the verifier's queries with the adversary's. Suppose that every database containing the verifier's pairs on a winning output is bad.

- (a) A classical adversary with $Q$ queries wins with probability at most $`\sum_{t<Q}\max(\delta(t),2t2^{-\nu})`$. This also bounds the probability that the record of all queries is bad.
- (b) A quantum adversary with $q$ sequential queries wins with probability at most $6q^2\max(\delta(q),2q2^{-\nu})$.
- (c) In a classical run, let $`\mathcal{E}_0`$ be the event that an answer of $H$ equals the digest of an earlier entry of its class, or the content of an earlier pointer to its class. Then $`\Pr[\mathcal{E}_0]\le Q^22^{-\nu}`$, and outside $`\mathcal{E}_0`$ the closure of a query never changes after the query.

*Proof.* Add a new input $x$ with a uniform answer to a database of $t$ entries. If $x$ is an input to $H$, each entry offers at most two values to the class of $x$: its digest if it has that class, and otherwise at most two pointers. Unless the answer is one of these $2t$ values, no collision arises and no closure changes, so no edge changes. If $x$ is a challenge input, nothing links to it, so old edges and collisions stay. This bounds the two *flip probabilities*: good turns bad with probability at most $\max(\delta(t),2t2^{-\nu})$, and, since collisions persist, bad turns good with probability at most $2t2^{-\nu}$.

For (a), sample the oracles lazily. The empty database is good, so a bad final one needs a step from good to bad. For (c), sum $2t2^{-\nu}$.

For (b) we use [Zhandry's](https://eprint.iacr.org/2018/276) compressed oracle, which records quantum queries in a superposition of databases, as analyzed by [Chiesa, Manohar and Spooner](https://eprint.iacr.org/2019/834). Pad all inputs to one length and all answers to $n_0$ bits. A query to a truncated oracle is one query to the padded oracle, with the spare answer register in uniform superposition. Let the adversary run the verifier and output its at most $q$ pairs, with full answers. By their Lemma 4.9, the square root of the winning probability is at most $\sqrt{q/2^{n_0}}$ plus the square root of the probability that the measured database contains these pairs, and is therefore bad. Their Lemmas 5.9 and 5.10 bound that probability by $6q^2$ times the larger flip probability. Now let $n_0$ grow. ∎

The bound $\delta$ is a maximum over databases, including those in which any separate proof of work is already done. That is why our zero bits come in the same answer as the challenge that they protect.

## B. Trees, notes and the table

Let $K$ be a binary field, $K_0\subseteq K$ a subfield, and $F=K_0^m$. At P1 both fields have $2^{128}$ elements and $m=2$. Values lie in $`U=\{0,1\}^{52}`$, which we embed linearly in $K_0$ and also read as the integers below $2^{52}$.

A *line* $(\alpha,u)\in F\times U$ is the map $\chi\mapsto\alpha+\chi u$ on $F$, coordinate by coordinate. Two different lines agree at no more than one $\chi$: at none if their slopes are equal, and otherwise where every coordinate is $`\chi_e=(\alpha_e+\alpha'_e)/(u+u')`$.

### Committing with a tree of seeds

The smallest case has two seeds, which expand to streams $r_0$ and $r_1$. To commit to bits $w$, the prover publishes the seeds' hashes and the *correction* $C=w+r_0+r_1$. Put $V=r_1$. A challenge bit $\delta$ says which seed stays hidden. If $\delta=0$ the verifier learns $r_1=V$, and if $\delta=1$ it learns $r_0+C=V+w$. So it holds $V+\delta w$, which hides $w$ but depends on it linearly. This is a *vector oblivious linear evaluation*, or VOLE. Both openings together would give $w$ away.

For a larger challenge we hide one seed out of $N=2^{\ell}$, and repeat this in $\tau$ *lanes*. This is the small-field VOLE of [Roy's](https://eprint.iacr.org/2022/192) SoftSpokenOT, on which VOLE-in-the-head is built, and the check in Section D that the lanes agree descends from the same work. The small set has $N=2^{12}$ and $\tau=10$. Following [Baum et al.](https://eprint.iacr.org/2024/490), all the seeds grow from one tree, and the prover grinds for a challenge whose opening is short.

**Seed trees.** Fix a binary tree whose leaves are the pairs $(j,y)$ with $j\in[\tau]$ and $`0\le y<N`$. The prototype uses a heap with leaf order $y\tau+j$. A *tree* has a uniform $\mathsf{iv}$ and a uniform root, and a node with value $x$ has the children $P(\mathsf{iv},\mathsf{node},x)$. Its leaves are the seeds $`x_{jy}`$, and it is committed by

```math
\mathsf{com}_{jy}=H(\mathsf{iv},j,y,x_{jy}),\qquad \mathsf{hc}=H(\mathsf{iv},(\mathsf{com}_{jy})).
```

A challenge $`\Delta=(\Delta_1,\ldots,\Delta_{\tau})`$ hides the leaves $(j,\Delta_j)$. Its *co-path* is the least set of nodes that covers exactly the other leaves. Let $\mathcal{A}$ be the set of $\Delta$ with at most $T$ co-path nodes, and $`p_{\mathcal{A}}`$ its density. An answer of $X_A$ or $X_B$ is valid if it has $`z_{\Delta}`$ zero bits and lies in $\mathcal{A}$. An *opening* consists of $\mathsf{iv}$, the co-path padded with zeros to $T$ nodes, and the $`\mathsf{com}_{j\Delta_j}`$.

**Segments.** One tree can commit to several strings at different times, each as a *segment* under its own label. To commit to bits $w$ under the label $\sigma$, take the streams $`r_{jy}=G_1(\mathsf{iv},j,y,x_{jy},\sigma)`$ and the corrections $`C_j=w+\sum_yr_{jy}`$. Some positions are *masks*, which need only be random. There $w$ is defined as $`\sum_yr_{1y}`$, so $C_1$ is zero and is not sent. A *forest* is a set of trees that are opened at one $\Delta$. Its witness, streams and corrections concatenate those of its segments.

Write $y_s$ for bit $s$ of $y$. For each lane $j$ and bit $s$, put

```math
w_j=C_j+\sum_yr_{jy},\qquad V_{j,s}=\sum_yy_sr_{jy},\qquad \Omega_{j,s}(\delta)=\sum_{y\ne\delta}(y_s+\delta_s)r_{jy}+\delta_sC_j.
```

The first is what the lane really holds. The prover knows the second before any challenge, and the verifier can compute the third without seed $\delta$. As in the smallest case,

```math
\Omega_{j,s}(\delta)=V_{j,s}+\delta_sw_j.\qquad(1)
```

Fix $\ell\tau\le\log_2|K|$ elements of $K$ that are independent over $`\mathbb{F}_2`$, one for each $(j,s)$, and sum with these as coefficients. Then $\Delta$ becomes an element of $K$, and $V$ and $\Omega(\Delta)$ become vectors over $K$ with one entry per bit of $w$. If every lane holds the same $w$, then $\Omega(\Delta)=V+\Delta w$.

### Notes, invoices and keys

**Note.** Draw $\mathsf{p}=(\mu,u_0)\in F\times U$. Make $k$ fresh trees, the copies; all our sets have $k=8$. In each, commit to $\mathsf{p}$ under the fixed label $\mathsf{pre}$, as its *precommitted segment*, and put $l=H(\mathsf{hc},C^{\mathsf{pre}})$. Then $h$ is the root of the Merkle tree of depth $\log_2k$ over the $k$ digests $l$, in a uniform secret order. Notes never share trees.

**Invoice.** Draw a nonce $\mathsf{nc}$ and a *credit key* $\mathsf{ck}$. Put $\hat{x}=X(h,\mathsf{nc},\mathsf{ctr})\in F\times U$, with $z_X$ zero bits, and $(\alpha,u)=\mathsf{p}+\hat{x}$. The invoice $(\alpha,u,\mathsf{ck})$ goes to one payer over a private authenticated channel. The payee, and only the payee, can make *spare* invoices for the same note with other nonces. At most one invoice of a note should be paid on the ledger, since they share a nullifier.

**Ring key.** A key is made in the same way, with $\mathsf{p}=\mu\in F$ and without $\mathsf{nc}$ and $\mathsf{ck}$. The public key is $\alpha=\mu+X(h,\mathsf{ctr})$.

### Selecting a row

A ledger row is $E=(\chi,Z,c)\in F\times F\times U$, read as $2m+1$ elements of $K$, and a ring row is a key $Z\in F$. A proof names its table of $R$ rows by a digest, the *anchor*. For a ring this is the hash of its list. For a ledger it is the chain $`\mathsf{an}_R=H(R,\mathsf{an}_{R-1},E^{(R-1)},\mathsf{tg}^{(R-1)})`$ over the first $R$ rows and their credit tags (Section D). Consensus fixes a *grid* of allowed lengths $R$, and allows a length only once the first $R$ rows are *final*, so that no reorganization of the chain can change them.

Like the ring signatures of [Feneuil and Rivain](https://eprint.iacr.org/2023/1573) and of [Chiang et al.](https://eprint.iacr.org/2025/113), we pick a row with committed *selector* bits, whose products are 1 at that row and 0 elsewhere. Each of their selectors has one bit set. Ours may have a fixed larger number, following an idea of [Chou](https://eprint.iacr.org/2025/1336) that [Gao et al.](https://eprint.iacr.org/2026/1722) develop. For example, four bits have six products of two. If exactly two of the bits are set, exactly one product is 1, so four bits select among six rows.

We use two selectors: $\mathsf{x}$ picks a *tile* of consecutive rows, and $\mathsf{y}$ a *cell* within it. The *shape* fixes their lengths $m_t,m_b$ and their weights $d_t,d_b\ge 1$. A tile has $n_b=\binom{m_b}{d_b}$ cells, and we require $R\le n_b\binom{m_t}{d_t}$. Choosing 3 bits of 75 and 2 of 46 covers $2^{26}$ rows, in tiles of 1,035.

Write $`E_{a,b}`$ for cell $b$ of tile $a$, the row with index $`a\,n_b+b`$. Let $`\mathsf{x}_{[a]}`$ be the product of the entries of $\mathsf{x}$ over the $a$-th subset of size $d_t$, and define $`\mathsf{y}_{[b]}`$ likewise. Subsets are listed in colexicographic order, which does not depend on the selector's length. For a function $\varphi$ on rows, put

```math
\langle\varphi\rangle=\sum_{a\,n_b+b<R}\mathsf{x}_{[a]}\,\mathsf{y}_{[b]}\,\varphi(E_{a,b}),\qquad I=\langle 1\rangle.
```

If the selectors name one row, then $\langle\varphi\rangle$ is $\varphi$ of that row and $I=1$. If they name none, both are zero.

## C. The relation

A transaction must show that each input selects at most one row, that the row lies on the input's line, and that the values balance. An input that selects no row is a *dummy*, and must be worth zero. We write each condition as a polynomial of low degree in the committed bits.

A transaction has two inputs $\iota$, two outputs $o$, a message digest $\mathsf{msg}$ and a public integer $\mathsf{net}$. This is the fee plus any public payout, and is negative for issuance. We require $`-2^{52}\le\mathsf{net}+1<2^{52}`$, and write $\mathsf{net}+1=f-2^{52}(\phi-1)$ with $`0\le f<2^{52}`$ and $`\phi\in\{1,2\}`$.

The variables are the bits of $`\mathsf{p}_{\iota},\mathsf{x}_{\iota},\mathsf{y}_{\iota}`$, of the first input's value $v_1\in U$, of the output values $`v'_1,v'_2\in U`$, and of some carries. An input's line is $`(\alpha,u)_{\iota}=\mathsf{p}_{\iota}+\hat{x}_{\iota}`$, where $`\hat{x}_{\iota}`$ is a public constant. The challenges are $r_2,\ldots,r_m,r'\in K$ (with $r_1=1$), a vector $\rho\in K^{\max(m_t,m_b)}$, and $\lambda$, which has one element of $K$ per constraint.

**Weight.** A selector with too many ones could pass off a sum of rows as a row. So each input has the constraints $`e_{d_t+1}(\rho_1\mathsf{x}_1,\rho_2\mathsf{x}_2,\ldots)`$ and $`e_{d_b+1}(\rho_1\mathsf{y}_1,\rho_2\mathsf{y}_2,\ldots)`$ on the entries of its selectors, where $e_d$ is the elementary symmetric polynomial of degree $d$.

**Membership.** Put $\varphi_1(E)=\sum_er_eZ_e+r'c$ and $\varphi_2(E)=\sum_er_e\chi_e$. Each input has the constraint

```math
\langle\varphi_1\rangle+\langle\varphi_2\rangle u+I\cdot\Big(\sum_er_e\alpha_e+r'u\Big)+r'v_{\iota}.
```

With one row selected, this is a random combination of the equations $Z=\alpha+\chi u$ and $`v_{\iota}=c+u`$. With none, only $`r'v_{\iota}`$ is left.

**Balance.** We must add integers inside a binary field, and the tool is that, over $`\mathbb{F}_2`$, the coefficient of $\xi^{2^s}$ in $(1+\xi)^S$ is bit $s$ of $S$. For example, $(1+\xi)^3=1+\xi+\xi^2+\xi^3$ has the coefficients 1, 1, 0 at $\xi,\xi^2,\xi^4$. We add $`v'_1`$, $`v'_2`$, $f$ and the complement of $v_1$, and let the result *define* the second input's value $v_2$.

Cut the 52 bits into chunks of $`w_c\in\{1,2\}`$ bits. Chunk $i$ takes its bits of the four summands, with weights $1,\ldots,2^{w_c-1}$. Every chunk but the first also takes two carry bits, with weights 1 and 2. Let $`\Pi_i(\xi)=\prod(1+\mathsf{b}\,\xi^{\mathrm{weight}})`$ over these bits $\mathsf{b}$, and let $`\Pi_{i,s}`$ be its coefficient of $\xi^{2^s}$. Those with $`s<w_c`$ are the bits of $v_2$. The next two, $`\Pi_{i,w_c}`$ and $`\Pi_{i,w_c+1}`$, should equal the carry bits of chunk $i+1$, or the bits of $\phi$ for the last chunk, and we call the differences *defects*. The constraint is the sum of the at most 104 defects, multiplied by elements of $K$ that are independent over $`\mathbb{F}_2`$.

A ring signature has one input, the weight constraints and the membership constraint $\langle\sum_er_eZ_e\rangle+\sum_er_e\alpha_e+r'(I+1)$, whose last term rules out a dummy. In both cases, $\Gamma$ is the combination of the constraints with coefficients $\lambda$. It calls no oracle.

A bit vector is *true* for a ring if $\alpha$ is one of the $R$ keys. It is *true* for a transaction if $`v'_1+v'_2+\mathsf{net}=v_1+v_2`$ over the integers, and each input is either a dummy, with $`v_{\iota}=0`$, or *real*: one of the $R$ rows has $Z=\alpha+\chi u$ and $`v_{\iota}=c+u`$. An *honest* vector belongs to such a choice of lines, rows and balanced values in $U$. It has the selectors of each real input's row, zero selectors for a dummy, and the true carries.

**Lemma 2 (relation).**

- (a) On an honest vector, $\Gamma=0$ for all challenges.
- (b) If a bit vector is not true, then $\Gamma=0$ with probability at most $`d^{*}/|K|`$ over the challenges, where $`d^{*}=\max(d_t,d_b)+2`$.
- (c) In the bits, $\Gamma$ has degree at most $d_t+d_b$ for a ring, and $\max(d_t+d_b+1,6)$ for a transaction with $w_c=2$. With $w_c=1$ and $d_t\ge 3$, it has degree at most $d_b+1$ in $`(\mathsf{y}_1,\mathsf{y}_2,\mathsf{p}_2)`$ and at most $d_t+1$ in the other bits.

*Proof.* We start with the adder. For a bit $\mathsf{b}$ we have $1+\mathsf{b}\xi^{2^s}=(1+\xi)^{\mathsf{b}2^s}$ over $`\mathbb{F}_2`$, so $\Pi_i=(1+\xi)^{S_i}$, where $S_i$ is the integer sum of the chunk. This is the product of $1+\xi^{2^s}$ over the set bits $s$ of $S_i$, so $`\Pi_{i,s}`$ is bit $s$ of $S_i$. Also $`S_i\le 4(2^{w_c}-1)+3<2^{w_c+2}`$. Hence all defects vanish exactly if each chunk passes on the carry $\lfloor S_i/2^{w_c}\rfloor$ and the last carry is $\phi$. Summing the chunks then gives

```math
v'_1+v'_2+f+(2^{52}-1-v_1)=v_2+2^{52}\phi,
```

which is the balance. Conversely, balanced values satisfy this equation, and division by $2^{52}$ has a unique quotient and remainder.

(a) The selectors have weights at most $d_t$ and $d_b$, so the weight constraints vanish. Exactly one product $`\mathsf{x}_{[a]}\mathsf{y}_{[b]}`$ is 1 for a real input, and none for a dummy, so membership vanishes too.

(b) Suppose that $\Gamma$ is the zero polynomial in the challenges. It is linear in $\lambda$, so each constraint is zero. The defects are bits with independent coefficients, so they vanish. A selector of too great a weight would leave a sum of distinct monomials in $\rho$, so at most one product per input is 1. If it names a row below $R$, then $I=1$ and membership is $`\sum_er_e(Z_e+\chi_eu+\alpha_e)+r'(c+u+v_{\iota})`$, or $\sum_er_e(Z_e+\alpha_e)$ for a ring, and all these coefficients vanish. Otherwise all brackets are zero. Membership is then $`r'v_{\iota}`$, so $`v_{\iota}=0`$; for a ring it contains $r'$, a contradiction. So the vector is true. A nonzero $\Gamma$ has degree at most $`d^{*}`$ in the challenges, and Schwartz–Zippel applies.

(c) A monomial of $`\Pi_{i,s}`$ picks bits of total weight at most $2^s$, and at most four variables have weight 1, since the bits of $f$ are constants. This gives degrees 1, 2, 4, 6 for $w_c=2$, and 1, 2, 4 for $w_c=1$. Membership has degree $d_b$ in $`(\mathsf{y}_1,\mathsf{y}_2,\mathsf{p}_2)`$ and $d_t+1$ in the other bits for input 1, and degrees $d_b+1$ and $d_t$ for input 2. For a ring it has degree $d_t+d_b$. The weight constraints have degree $d_t+1$ in $\mathsf{x}$ and $d_b+1$ in $\mathsf{y}$, which fits every bound since $d_t,d_b\ge 1$. ∎

## D. The three forms

The verifier will hold $\Omega=V+\Delta w$, and we must convince it that $\Gamma(w)=0$. We use the QuickSilver check of [Yang, Sarkar, Weng and Wang](https://eprint.iacr.org/2021/076). Suppose that the claim is $ab=0$ for two committed bits. The verifier computes

```math
(V_a+\Delta a)(V_b+\Delta b)=V_aV_b+(aV_b+bV_a)\Delta+ab\,\Delta^2.
```

If the claim is true, this is linear in $\Delta$, and the prover can send its two coefficients before $\Delta$ is drawn. If it is false, whatever the prover sends is right for at most two values of $\Delta$.

In general, for a polynomial $g$ of degree at most $D$ with homogeneous parts $g^{(s)}$, put $\hat{g}(Y,\xi)=\sum_sg^{(s)}(Y)\xi^{D-s}$. For any $V'$, the polynomial $\hat{g}(V'+\xi w,\xi)$ has degree at most $D$ in $\xi$, and its coefficient of $\xi^D$ is $g(w)$. The prover sends the other coefficients, hidden by committed masks. The ring and direct forms do this once, with one forest $A$.

That costs the prover a pass, because masked selectors no longer vanish at the other rows. The split form uses its two trees, one from each input, to draw two challenges at different times. It puts the cell selectors in a forest $B$, whose challenge comes first. Their masked values are uniform whichever cells are meant, so a server can be given them and asked to sum each tile. The check for $B$ uses the true tile selectors, and so reads only the prover's own tiles. Its coefficients could give those tiles away, so they are sent under one-time *pads*, and forest $A$ then proves that the padded check holds.

Neither tree is opened until the transaction is sent, so a server that stalls costs the wallet no copy. We write $\Gamma^B(Y_A;Y_B,\xi)$ for $\Gamma$ homogenized to degree $D_B$ in the variables of $B$ alone.

| Form | Forest $A$ | Forest $B$ | Degrees and chunk width |
|-|-|-|-|
| Ring | one copy of the key | none | $D_A=d_t+d_b$ |
| Direct | one copy of each input | none | $D_A=\max(d_t+d_b+1,6)$, $w_c=2$ |
| Split | a copy of input 1 | a copy of input 2 | $D_A=d_t+1\ge 4$, $D_B=d_b+1$, $w_c=1$ |

A form also fixes $`K,T,z_1,z_{\Delta}`$, where $z_1$ counts the zero bits of $X_1$. Within one context, the forms of this table share all four. Section H adds *double* forms, which keep $T$ and may change the rest.

### What is committed

A forest holds the precommitted segments of its copies, and one *stage segment*, which is added to its first tree at proving time.

- The stage of $B$ holds a mask $`\omega_B^{*}\in K`$ and the cell selectors $`\mathsf{y}_1,\mathsf{y}_2`$.
- The stage of $A$ holds the masks $`\omega_A^{*},\omega_0,\ldots,\omega_{D_A-2}`$ and, in the split form, the further masks $`\varpi_0,\ldots,\varpi_{D_B-1}`$ that serve as pads. Then come the outputs' $`\alpha'_1,\alpha'_2\in F`$, for a transaction, and all other variables.

A stage's label holds the form, the shape and the name of the forest. In the split form it also holds a salt $\sigma$, drawn fresh for each run. A mask is an element of $K$, and its name also denotes the linear form $\omega(Y)=\sum_i\theta_iY_i$ that assembles it from its bits, for a basis $\theta$ of $K$.

Nothing so far makes the lanes hold the same witness. So the prover reveals a random linear hash of it, which the verifier checks in every lane by (1). Cut a forest's witness into $`\omega^{*}`$ and blocks $b_1,b_2,\ldots\in K$, and for challenges $\eta_i\in K$ put

```math
\mathcal{L}^0=\omega^{*}+\sum_i\eta_ib_i,\qquad \mathcal{L}_B=\mathcal{L}^0,\qquad \mathcal{L}_A=\big(\mathcal{L}^0,(\alpha'_o+\chi_ov'_o)_o\big).
```

These maps are $`\mathbb{F}_2`$-linear on bit vectors. The extra entries of $`\mathcal{L}_A`$ give the points of the new rows, so the same check ties those rows to the witness without another round.

### The prover

For each input the prover takes an unopened copy, at position $`\mathsf{pos}_{\iota}`$ under $`h_{\iota}`$. For each output invoice $`(\alpha'_o,u'_o,\mathsf{ck}_o)`$ it puts $`c_o=v'_o+u'_o`$. Items that a form lacks are left out. The form and shape are also raw data in the inputs of $`\mathsf{ch}_2,\mathsf{ch}_3,X_1,X_B,X_A`$, though our notation omits them.

1. *Commit.* Put $`\mathsf{ch}_1=H(\mathsf{form},\mathsf{shape},R,\mathsf{an}_R,\mathsf{net},\mathsf{msg},(h,\mathsf{pos},\mathsf{nc},\mathsf{ctr},\hat{x})_{\iota},(c_o),\sigma,C^{\mathsf{stage}})`$. One answer $`X_1(\mathsf{ch}_1,\mathsf{ctr}_1)`$ holds $z_1$ zero bits and the challenges $\chi_o\in F$ and $\eta,r,r',\rho,\lambda$.
2. *Hash the lanes and make the rows.* For each forest put $\tilde{u}=\mathcal{L}(w)$ and $`\tilde{V}_{j,s}=\mathcal{L}(V_{j,s})`$. With $`Z'_o`$ the output entries of $`\tilde{u}_A`$, put $`Z_o=Z'_o+\chi_oc_o`$, and compute the 128-bit *credit tag* $`\mathsf{tg}_o=G_2(\mathsf{ck}_o,\chi_o,Z_o,c_o)`$. In the split form, write $`\Gamma^B(w_A;V_B+\xi w_B,\xi)=\sum_{s<D_B}p_s\xi^s`$, which reads only the rows below $R$ in the prover's own tiles, and pad it as $d_s=p_s+\varpi_s$. Put $`\mathsf{ch}_2=H(\mathsf{ch}_1,\mathsf{ctr}_1,(\chi_o),\eta,r,r',\rho,\lambda,\tilde{u},\tilde{V},\mathsf{tg},d)`$.
3. *Ask the server* (split form only). Put $`\Delta_B=X_B(\mathsf{ch}_2,\mathsf{ctr}_B)`$ and $\Omega_B=V_B+\Delta_Bw_B$. The *query* is $R,r,r'$ and the entries $`\Omega(\mathsf{y}_{\iota})`$ of $\Omega_B$. Its answer is the *fold*, $`\mathsf{F}_{\iota,i}[a]=\sum_b\Omega(\mathsf{y}_{\iota})_{[b]}\varphi_i(E_{a,b})`$ for $i=1,2$ and all tiles $a$, with rows of index $R$ or more left out. The prover computes the fold, or gets it from any server and checks all of it by Lemma 5 before use. It sends only one query per salt.
4. *Prove the relation.* Put $g=\Gamma$. In the split form put instead $g(Y_A)=\Gamma^B(Y_A;\Omega_B,\Delta_B)+\sum_s\Delta_B^s(d_s+\varpi_s(Y_A))$, which reads the table only through the fold. With $D=D_A$, put $`\Phi(Y,\xi)=\hat{g}(Y,\xi)+\sum_{s\le D_A-2}\xi^s\omega_s(Y)`$, and write $`\Phi(V_A+\xi w_A,\xi)=\sum_{s<D_A}\pi_s\xi^s`$. Put $`\mathsf{ch}_3=H(\mathsf{ch}_2,\mathsf{ctr}_B,\Delta_B,\pi)`$ and $`\Delta_A=X_A(\mathsf{ch}_3,\mathsf{ctr}_A)`$.
5. *Release.* Mark the copies as opened and the invoices as used, for good. Send $R,\mathsf{net},\sigma$. For each input send $\mathsf{nc},\mathsf{ctr},\mathsf{pos}$, the Merkle path, $C^{\mathsf{pre}}$ and the opening. Send also $`(c_o,\mathsf{tg}_o)`$, $C^{\mathsf{stage}},\tilde{u},d,\pi$, each $\Delta$ and the counters. A ring signature omits $R$.

### The verifier and the ledger

The verifier first rejects a form or shape that is not allowed, an $R$ above $n_b\binom{m_t}{d_t}$, and a $\mathsf{net}$ outside its range. What is allowed must bound the weights $d_t,d_b$ in advance, since the error of Section E grows with the degrees.

From the openings the verifier rebuilds $\mathsf{hc},l,h$ and $\hat{x}$, and then $`\mathsf{ch}_1`$ and its challenges. For each forest it computes $\Omega=\Omega(\Delta)$ and $`\tilde{V}_{j,s}=\mathcal{L}(\Omega_{j,s})+\Delta_{j,s}\tilde{u}`$, which lets it rebuild $`\mathsf{ch}_2`$ and $`\mathsf{ch}_3`$. All challenge answers must be valid, and those of $X_B$ and $X_A$ must equal the $\Delta$ that were sent. The *last check* uses the true table of the anchor:

```math
\Phi(\Omega_A,\Delta_A)=\sum_s\pi_s\Delta_A^s.
```

The linking tag of a ring signature is $h$, and two signatures link if their tags are equal.

The ledger starts empty and has one operation, which applies an accepted transaction. It requires that $R$ is on the grid and that $h_1$ and $h_2$ are distinct and unused. It tests this before reading the table, or else a replay would force a pass. It then records both as nullifiers, appends each row $(\chi_o,Z_o,c_o)$ with its $`\mathsf{tg}_o`$, and subtracts $\mathsf{net}$ from the integer $\mathsf{pool}$. It does not check credit tags. Anchors may be made to expire, which only adds a check.

### Wallet rules

- The payee credits a row if $Z=\alpha+\chi u$ and the credit tag is right, at the value $c+u$. Without the tag, an observer could test a guess $v$ at a row's value. It would compute $u=c+v$ and $\alpha=Z+\chi u$ and pay a tiny amount to that line, and the payee would credit it exactly if the guess was right.
- A note shows the same nonce in all its openings.
- A dummy is a complete note whose invoice is never handed out, and a retry of the payment keeps the same dummy.
- When $`\mathsf{net}<0`$, whatever authorizes the issuance must cover $`\mathsf{ch}_2`$, or an observer could replace the new rows.

**Proposition 1 (completeness).** For an honest vector, over the true table and with the true fold, steps 2 and 4 are well defined and the verifier accepts.

*Proof.* By Lemma 2(a), $\Gamma(w)=0$, so the top coefficient in step 2 vanishes. In $w_A$ at most one $`\mathsf{x}_{[a]}`$ per input is 1, so only that tile is read. Then $g(w_A)=\sum_s\Delta_B^s(p_s+d_s+\varpi_s)=0$ in the split form, and $g(w_A)=\Gamma(w)=0$ in the others, so the top coefficient in step 4 vanishes. By (1) and linearity the verifier recomputes $\tilde{V}$, and the last check is step 4 at $\xi=\Delta_A$. Each new row lies on its invoice, since $`Z_o=\alpha'_o+\chi_o(v'_o+c_o)=\alpha'_o+\chi_ou'_o`$. ∎

## E. Extraction, supply integrity and linkability

A cheating prover need not commit to any one witness. It can put a different string in every lane of every copy, or leave some seeds undefined. So the database gives us lists: at most $\tau$ witnesses per forest, and at most $k\tau$ strings under one $h$, which is 80 in the small set. The lists are fixed before the challenges that test them, and they are short enough that grinding can pay for a union bound over them.

### What the database shows

We read everything from closures, parsed as the verifier would parse them. An entry whose form or shape differs from the support's counts as missing.

A seed is *known* if its $\mathsf{com}$ has a preimage. A lane of a tree is *full* if its $N$ seeds are known, and a lane of a forest is full if it is full in each tree. The *candidates* $\mathcal{C}(h)$ are the strings $`C_j^{\mathsf{pre}}+\sum_yr_{jy}`$ in the full lanes of all copies reached from $h$. There are at most $g_k=k\tau$. A *line of $h$* is $\mathsf{p}+\hat{x}$ for some $\mathsf{p}\in\mathcal{C}(h)$ and a valid entry $\hat{x}=X(h,\cdot)$. For rings it is a *point* in $F$.

A digest $`\mathsf{ch}_1`$ is *complete* if its closure holds the whole table, and the path of each input down to the preimage of $\mathsf{hc}$. Its *contents* are the vectors $w_j$ of the full lanes, at most $\tau$ per forest. Its *creation lines* are the lines $`(\alpha'_o,v'_o+c_o)`$ that the contents of $A$ would pay, at most $2\tau$ in all.

Now take a $`\mathsf{ch}_2`$ over a complete $`\mathsf{ch}_1`$, with the raw challenges in its input. For each forest, let $S$ be the set of full lanes with $\mathcal{L}(w_j)=\tilde{u}$. The forest *agrees on $w$* if $S\ne\emptyset$ and $w_j=w$ on $S$. Let $`\mathcal{P}_j`$ hold the challenges that lane $j$ can answer: those $\delta$ such that all its seeds $y\ne\delta$ are known in each tree, and $`\mathcal{L}(\Omega_{j,s}(\delta))+\delta_s\tilde{u}=\tilde{V}_{j,s}`$ for all $s$. Put $`\mathcal{P}=\prod_j\mathcal{P}_j`$.

### Five ways to be lucky

The first two edges would let a note be spent twice, or at the wrong value.

- *Share.* Two $X$ entries with different $h$ give the same line, or the same point.
- *Meet.* A line of an $X$ entry and a different creation line of an $X_1$ entry agree at that output's $\chi_o$.

The other three would let a false proof through.

- *Coin,* at $X_1$. Two different contents of one forest have equal $\mathcal{L}^0$, or some choice of one content per forest is not true and has $\Gamma=0$.
- *First,* at $X_B$. We have $`\Delta_B\in\mathcal{P}_B`$, and one of two things holds. Either $S_B=\emptyset$; or each forest agrees on a vector, $\Gamma(w_A,w_B)\ne 0$, and yet $g(w_A)=0$.
- *Last,* at $X_A$. We have $`\Delta_A\in\mathcal{P}_A`$, and one of two things holds. Either $S_A=\emptyset$; or $A$ agrees on $w_A$, the raw $\Delta_B$ of a split form lies in $`\mathcal{P}_B`$, $g(w_A)\ne 0$, and yet the last check holds.

Let $`d^{*}`$ and $D$ be the largest allowed values of $`d^{*}`$ and of $D_A,D_B$. The last three edges give each query an error of

```math
\varepsilon=\max\Big(\frac{2\binom{\tau}{2}+d^{*}\tau^2}{2^{z_1}|K|},\ \frac{D}{2^{z_{\Delta}}N^{\tau}}\Big).
```

Share and Meet give an error for each pair of queries, $\gamma_T$ for transactions and $\gamma_R$ for rings:

```math
\gamma_T=\frac{1}{|F|}\max\Big(\frac{2\tau g_k}{2^{\min(z_X,z_1)}},\ \frac{g_k^2}{2^{z_X+52}}\Big),\qquad\gamma_R=\frac{g_k^2}{2^{z_X}|F|}.
```

**Lemma 3 (edge densities).** In Lemma 1 we may take $\delta(t)=\varepsilon+t\gamma$, with $\gamma=\gamma_T$ for the ledger and $\gamma=\gamma_R$ for rings.

*Proof.* A new challenge input changes no closure, so all the sets above are fixed before its answer is drawn. Its $z$ zero bits contribute a factor $2^{-z}$, independently of the rest of the answer.

At $X$, an old $X$ entry has at most $g_k$ lines. Each of them, with each $\mathsf{p}\in\mathcal{C}(h)$, gives Share for one answer in $F\times U$, or in $F$ for rings. An old $X_1$ entry has at most $2\tau$ points $(\chi_o,Z)$ on its creation lines. For each point, each $\mathsf{p}$ and each $U$ part of the answer, one $F$ part puts the new line through the point.

At $X_1$, an old $X$ entry gives at most $2\tau g_k$ pairs of different lines, and each pair meets at no more than one $\chi_o$. For Coin, two contents that differ in some block $b_i$ give a nonconstant affine equation in $\eta$, and two that differ only in $`\omega^{*}`$ never collide. Its other case is Lemma 2(b), for at most $\tau^2$ choices.

At $X_B$ and $X_A$, the point is that a lane $j\notin S$ can answer at most one challenge. An unknown seed forces $\delta$. On a full lane, (1) turns the condition into $`\delta_s(\mathcal{L}(w_j)+\tilde{u})=\tilde{V}_{j,s}+\mathcal{L}(V_{j,s})`$, where $\delta_s$ multiplies a nonzero vector, and this fixes every bit of $\delta$. So $S=\emptyset$ allows at most one $\Delta$.

Now let the forest agree on $w$, with $\mathcal{P}\ne\emptyset$. We may pretend that the other lanes hold $w$ too: put $`V'_{j,s}=V_{j,s}`$ on $S$, and $`V'_{j,s}=\Omega_{j,s}(\delta)+\delta_sw`$ for $j\notin S$ with $`\mathcal{P}_j=\{\delta\}`$. Then $\Omega(\Delta)=V'+\Delta w$ on all of $\mathcal{P}$. For First, $\Delta_B$ must be a root of $`\Gamma^B(w_A;V'_B+\xi w_B,\xi)+\sum_s\xi^s(d_s+\varpi_s(w_A))`$, which has degree exactly $D_B$; here $w_A$, the pads and $d$ are read from the closure of $`\mathsf{ch}_2`$. For Last, $\Delta_A$ must be a root of $`\Phi(V'_A+\xi w_A,\xi)+\sum_s\pi_s\xi^s`$, which has degree exactly $D_A$. ∎

### Without luck, the books balance

We count among the verifier's pairs those that compute the anchor from its table.

**Theorem 1 (extraction).** Let a good database contain the verifier's pairs on an accepted signature or transaction. Then $`\mathsf{ch}_1`$ is complete, with the verifier's table, and has a true choice of contents. In that choice each $`(\alpha,u)_{\iota}`$ is a line (or point) of $`h_{\iota}`$, and each new row lies on a creation line $`(\alpha'_o,u'_o)`$ with $`c_o+u'_o=v'_o`$.

*Proof.* Every link that the verifier follows is present and unique, and the raw challenges equal the true valid answers. The verifier has hashed all seeds off $\Delta$ and computed $\tilde{V}$, so $\Delta\in\mathcal{P}$ for each forest. Since First and Last fail, $S\ne\emptyset$, and since Coin fails, each forest agrees on a vector.

Now walk back through the rounds. Last fails, so $g(w_A)=0$. First fails, so $\Gamma(w)=0$. Coin fails, so $w$ is true. A full lane of a forest is full in the copy of each of its inputs, so $`\mathsf{p}_{\iota}\in\mathcal{C}(h_{\iota})`$. Finally, $`\mathcal{L}_A(w_A)=\tilde{u}_A`$ gives $`Z'_o=\alpha'_o+\chi_ov'_o`$. ∎

**The supply game.** The adversary plays everyone. It outputs a sequence of transactions that the ledger accepts, in any allowed forms and shapes, and a set of *claims* to unspent notes. A claim is a note and an invoice, computed by the honest algorithms from randomness of the adversary's choice, together with a ledger row on the invoice's line. Its value is $c+u$. The claimed nullifiers must be distinct and unused. The adversary wins if the claims sum to more than $\mathsf{pool}$. The empty set of claims covers a negative pool, and prefixes cover earlier times and forks.

**Lemma 4 (accounting).** Let a good database contain the pairs of the ledger and of checking the claims, and give each row the value $`v'_o`$ of Theorem 1. Then every real input and every claim counts with the value of its row, no row is used twice, and the claims sum to at most $\mathsf{pool}$.

*Proof.* Every row comes from an accepted transaction. A claim has only full lanes, so its invoice is a line of its $h$. The line of a real input or claim agrees with the creation line of its row at $\chi$. Since Meet fails, the two lines are equal, so $`c+u=v'_o`$. Two uses of one row therefore have the same line. Since Share fails, they have the same $h$, which the ledger and the game refuse. Dummies carry 0. By the integer balance, $\mathsf{pool}$ stays equal to the sum over unspent rows, and the claims use distinct unspent rows. ∎

**Theorem 2 (supply integrity).** Put $`\gamma^{*}=\max(\gamma_T,2^{1-\nu})`$. An adversary wins the supply game with probability at most $`Q\varepsilon+Q^2\gamma^{*}/2`$ with $Q$ classical queries, and at most $`6q^2(\varepsilon+q\gamma^{*})`$ with $q$ sequential quantum queries. Both counts include the queries that verify the ledger and check the claims.

**Theorem 3 (linkability).** Let an adversary choose all keys, and win if it outputs accepted ring signatures with more distinct tags than there are keys in the union of their rings. The same bounds hold, with $\gamma_R$ in place of $\gamma_T$.

*Proof of both.* By Lemma 4, a database with the verifier's pairs on a winning ledger is bad. For rings, in a good database Theorem 1 gives each signature a ring key that is a point of its tag. With more tags than keys, two different tags get one key, which is Share. Apply Lemmas 1 and 3, with $`\max(\delta(t),2t2^{-\nu})\le\varepsilon+t\gamma^{*}`$. ∎

At P1, [both theorems give](../../code/keys/hash-ring-signature/parameters.py) $Q2^{-128.4}+Q^22^{-256}$ for classical queries and $6q^2(2^{-128.4}+q2^{-255})$ for quantum ones. The quantum bound reaches 1 at $2^{62.9}$ queries, and at $2^{126.8}$ for P2. The profiles aim at $2^{64}$ and $2^{128}$ before constants, so the constants cost about a bit. The classical bound at P1 [reaches 1](../../code/keys/hash-ring-signature/sizes.py) at $2^{127.5}$ queries.

Only queries to $H$ and the challenge oracles count. Since the adversary plays everyone, they include the honest parties' work. In the small set this is about $2^{20}$ queries per direct transaction: $2k\tau N$ seed commitments for two new notes, $2\tau N$ to verify, and $2^{18.4}$ for the grinds.

Proposition 6 shows how to strengthen the bound on supply integrity for notes that already exist, by requiring every later transaction to open two copies of each input.

## F. Checking the table without holding it

Once the challenges are fixed, a pass computes a linear function of the table. So someone else can compute it, and we can use Freivalds' check: keep one secret random combination of the table's tiles, or of its cells, and see whether the claimed result is consistent with that.

**Lemma 5 (private sketch).** A checker draws a secret uniform vector $\mathsf{s}$ over $K$. For a matrix $\mathsf{T}$ and a public vector $\mathsf{r}$, it accepts $\mathsf{v}$ as the value of $\mathsf{Tr}$ if $\mathsf{s}^T\mathsf{v}=(\mathsf{s}^T\mathsf{T})\mathsf{r}$. True vectors pass. Over $q_v$ checks on adaptively chosen vectors and matrices, of which only the verdicts are shown, the probability that any false vector passes is at most $q_v/|K|$.

*Proof.* Until a false vector passes, the verdicts are the true ones and do not depend on $\mathsf{s}$. In that run each false vector has a fixed $\mathsf{v}+\mathsf{Tr}\ne 0$, which is orthogonal to $\mathsf{s}$ with probability $1/|K|$. ∎

**The wallet sums over tiles.** Its sketch has one entry per cell $b$, namely $`\sum_a\mathsf{s}_aE_{a,b}`$ over the table of its current anchor. Each of the fold's four vectors has the form $\mathsf{Tr}$, where the rows of $\mathsf{T}$ are indexed by tiles, and its columns by a cell and one of that cell's $2m+1$ field elements. The wallet must still stream every row once, to build its sketch, its own tiles and the anchor. It only moves its anchor forward.

**The validator sums over cells.** A validator must serve old anchors as well as the newest, so it sums the other way, and then a full tile never has to be touched again. It keeps $`\mathsf{S}_a=\sum_b\mathsf{s}_bE_{a,b}`$ for each full tile. For each length $R$ on the grid it also keeps the anchor, and the partial sum over the last tile's cells below $R$.

In the last check, the table enters once per input, as

```math
\sum_{a,b}\Omega(\mathsf{x})_{[a]}\,\Omega(\mathsf{y})_{[b]}\,\psi(E_{a,b}).
```

Here $\psi$ is a public $K$-linear form in the elements of a row. It combines $\varphi_1$ and $\varphi_2$, using powers of the challenges $\Delta$ and the verifier's masked value of $u$. The term $I$ needs only $R$. The *hint* is the inner sum $`\mathsf{v}_b=\sum_a\Omega(\mathsf{x})_{[a]}\psi(E_{a,b})`$ for each cell $b$, over the first $R$ rows. The validator checks that

```math
\sum_b\mathsf{s}_b\mathsf{v}_b=\sum_a\Omega(\mathsf{x})_{[a]}\,\psi(\mathsf{S}_a),
```

with the partial sum for the last tile, and then uses $`\sum_b\Omega(\mathsf{y})_{[b]}\mathsf{v}_b`$ in place of the table's term.

**Proposition 2 (validators agree on old anchors).** Take shapes with the tile width of the sketch. For every anchor on the grid and at every later time, a validator with this state and the true hint gives the same verdict as a validator with the table. Over $q_v$ hints it uses a false one with probability at most $q_v/|K|$, which adds to the bounds of Theorems 2, 3 and 5 for that validator.

*Proof.* The stored sums are $\mathsf{s}^T\mathsf{T}$ for the matrix of the prefix, with rows indexed by cells and columns by tile and field element. They do not change when later rows arrive. Apply Lemma 5. ∎

The same holds for rings that are prefixes of one fixed list, with a grid of lengths for which the validator keeps the anchor and the partial sum, but not for rings chosen freely. A true hint is a function of released data and the table, so it costs no privacy.

The pass has moved, but someone who holds the table must still make it, after $\Delta_A$ is known. Without a true hint the validator has no verdict, so it depends on table holders, and nothing in our design pays them. It must also keep $\mathsf{s}$ secret, since whoever learns it can pass false hints, and so inflation, at that validator unseen. Both sketches serve one tile width $n_b$, and a new width needs a new stream of all the rows.

## G. Privacy and spend authority

A release keeps back one seed in each lane, and that seed's stream masks the lane's corrections. This is why even a payer cannot recognize the spend of its own payment. It knows the invoice and sees $\hat{x}$, so it can work out what $\mathsf{p}$ would have to be, but it cannot test whether $h$ commits to that string. The same seeds stop a thief, who would have to reveal one of them to open the copy at any other challenge.

Both arguments need each copy to be opened at most once. The games below build in that rule, and let the adversary play the payers and the servers.

### The privacy games

A classical adversary drives honest wallets through an interface, which uses true randomness. It names two ways to make each *release* (a signature or transaction sent out), one in each of two *worlds* $`\mathsf{w}\in\{0,1\}`$. The interface acts in world $\mathsf{b}$, for a uniform bit $\mathsf{b}$, and the adversary outputs a guess $\mathsf{b}'$. The interface keeps public records for both worlds, and refuses any call that is invalid in either. We write $q_w$ for the number of calls to it, and $Q$ counts all oracle queries, including those of the interface and of verifiers.

Two releases of one key show the same $h$, by design. So both worlds must repeat keys and notes in the same pattern, which the *same-pair rule* enforces.

**The ring interface** has three calls.

- *Key* makes a key $\mathsf{id}$ and returns $\alpha$.
- *Sign* takes a ring, a shape, a message and a pair $`(\mathsf{id}_0,\mathsf{id}_1)`$. The ring may be any list that holds both keys. In each world $\mathsf{w}$, the key $`\mathsf{id}_{\mathsf{w}}`$ must be uncorrupted and have fewer than $k$ openings. The same-pair rule says that if it was opened before in that world, then it was with the same pair. Sign uses the key's first unopened copy and its first index in the ring.
- *Corrupt* returns all the randomness of a key, provided that each Sign that named it had $`\mathsf{id}_0=\mathsf{id}_1`$.

The linkable anonymity game of [Beullens, Katsumata and Pintore](https://eprint.iacr.org/2020/646), who follow [Backes et al.](https://eprint.iacr.org/2019/196), is the case of two keys, named as $`(\mathsf{id}_0,\mathsf{id}_1)`$ and as $`(\mathsf{id}_1,\mathsf{id}_0)`$, with all other keys corrupted. Our game allows many pairs, chosen as it goes, but it stops at $k$ signatures per key, where theirs has no limit. Theorem 3 is their linkability. Theorem 5(a) gives their non-frameability under the same limit, which the signed variant of Section H removes.

**The ledger interface** makes a spend in two calls, a *session*, so that the adversary can answer the server's query in between.

- *Note* makes a note $\mathsf{id}$, and *Invoice* makes an invoice $i$ on a given note. Both return only these names.
- *Expose* returns an invoice and marks it used. The invoice must be unused, or paid by a release with the same value in both worlds. This models a corrupt payer or an overheard channel, before or after the payment.
- *Name* lets the adversary pay an exposed invoice. It takes $\chi$ and $c$, and sets the invoice's row to $(\chi,\alpha+\chi u,c)$ and its value in both worlds to $c+u$. It may be repeated, but a session keeps the rows and values with which it started.
- *Test* takes an unexposed invoice and $(\chi,Z,c,\mathsf{tg})$, and says whether the payee would credit this row.
- *Start* takes a table, a form, a shape, $\mathsf{net}$ and $\mathsf{msg}$. Each input is a pair of invoices $(i_0,i_1)$, each marked real or dummy. Each output is either an invoice of the adversary's with one value, or a distinct unused honest invoice with values $(v^0,v^1)$. In each world the two input notes must differ and have fewer than $k$ openings, the row of a real input must be in the table, and the values must balance. Start takes the first unopened copies. In the split form it runs steps 1 to 3 and returns the query. In the direct form, Start and Release are one call.
- *Release* takes a session and a fold. In each world the copies must still be unopened and the honest output invoices still unused. The same-pair rule says that a note opened before in that world was opened with the same $(i_0,i_1)$. If the fold passes the wallet's sketch, Release returns the transaction and records the openings, the used invoices and the new rows and values.

Sessions interleave freely and may be abandoned. Two sessions on one note take the same copy, so one must stop when the other releases.

The ledger game hides the spent rows, from their payers and from servers too. It hides the number of dummies, and the values paid between honest parties whose invoice stays private. It concedes the form, shape, anchor, $\mathsf{net}$ and message, the values paid to or by the adversary, which releases retry one note, and which query belongs to which transaction. It also concedes which invoice a new row pays, so it says nothing about hiding payees.

The ledger has no Corrupt, so we do not model the exposure of a wallet. Handing over the whole table models a wallet that checks its rows and credit tags against the anchor, and fetches them without showing which are its own.

**Theorem 4 (anonymity and privacy, $k$ openings).** Let $2(\tau-1)\log_2|K|\ge\nu$, as in all our sets. In either game, $|\Pr[\mathsf{b}'=\mathsf{b}]-\frac{1}{2}|$ is at most

```math
\varepsilon_h=Q2^{-\kappa}+(kQq_w+8k^2q_w^2)2^{-\nu}+q_w(2^{-128}+1/|K|).
```

For rings the last term is absent.

The three terms are for guessing a seed, for guessing or repeating a digest, salt or nonce, and for guessing a credit tag or fooling the wallet's sketch. At P1, $\varepsilon_h=Q2^{-256}+(8Qq_w+2^9q_w^2)2^{-256}+q_w2^{-127}$.

*Proof.* We give the wallets an oracle of their own, and reorder its sampling so that everything shown is drawn first, without looking at $\mathsf{b}$. Then we bound the probability that the adversary notices. To begin, replace the wallet's sketch by the true verdict, at a cost of $q_w/|K|$ by Lemma 5. That verdict depends only on the table, the query and the fold.

**Private entries.** Call the interface's oracle entries *private*, except those for anchors and for the credit tags of invoices that are exposed or are the adversary's. Each private entry has a *role*, such as "the stream of leaf $(j,y)$ of this copy, under the label of this session". The role of a credit tag is its invoice and row, whichever call computes it. In Game 1, each role gets an independent uniform answer, kept apart from the public oracle. A release, by Sign or Release, *publishes* some private entries by copying them into the public oracle:

- those for $`\mathsf{ch}_1,\mathsf{ch}_2,\mathsf{ch}_3`$ and the session's challenges;
- for each input, those for $\mathsf{hc}$, $l$ and the nodes on the path to $h$, and the $X$ entries with the nonce that is shown;
- for the tree nodes that the co-path determines, the entries for $P$ and $\mathsf{com}$, and the streams under $\mathsf{pre}$ and under this session's label.

Expose publishes the $G_2$ entries of its invoice, and Corrupt all the entries of its key. Test accepts exactly what Release has returned for that invoice. The event Bad is that two roles have one input, that Test presents a right credit tag which was never shown, or that a public query is the input of a private entry which is unpublished at that time, even one made later. Without Bad, Game 1 is the real game.

**Resampling.** Private answers do not depend on their inputs, so the following changes of variables keep the joint distribution. Each solves for values that are never shown, except by Corrupt or by an Expose after payment.

- (i) *Challenges.* All challenge answers, valid or not, are independent of everything else, and each valid $\Delta$ is uniform on $\mathcal{A}$. A copy is released at most once, so it has at most one $\Delta$ at which it opens.
- (ii) *Corrections.* For each segment and lane, draw the sent part of $C_j$, the masks and the streams $y\ne\Delta_j$, and solve for the stream at $\Delta_j$. For a stage segment, $\Delta$ is its session's own. For a precommitted segment it is that of the session which releases the copy, and if there is none we take any fixed leaf. The solved stream is used elsewhere only in $V=\Omega(\Delta)+\Delta w$, and $\Omega(\Delta)$ is a function of the drawn corrections and streams.
- (iii) *The server's query.* Take a bit of $`\mathsf{y}_{\iota}`$ in the split form, and a lane $j$. The map from the streams $y\ne\Delta_j$ to $`(\Omega_{j,s})_s`$ is affine, and it is onto, since the leaf that differs from $\Delta_j$ in bit $s$ alone changes only $`\Omega_{j,s}`$. So each entry of $`\Omega(\mathsf{y}_{\iota})`$ is uniform on the span of the $\ell\tau$ coefficients, and independent of $(\Delta_B,C)$. Draw it at Start. At Release, draw $\Delta_B$ and $C$, and then streams consistent with it.
- (iv) *Invoices.* Draw all keys and invoices uniformly and independently. Given them, $\mathsf{p}$ is uniform. At the first opening, draw the $\hat{x}$ that is shown, and solve for $\mathsf{p}$ and the other valid answers of $X$. After (ii), $\mathsf{p}$ enters only solved values. An unexposed invoice is paid by at most one release. There, draw $c_o$ and then $`Z'_o`$, and solve for $`u'_o`$ and $`\alpha'_o`$.
- (v) *The proof.* Pads and masks are not variables of $\Gamma$. Draw $d$ and solve for the pads. The masks add $`\omega_{D-2}`$ to $`\pi_{D-1}`$, and $`\omega_{s-1}+\Delta\omega_s+\omega_s(\Omega)`$ to $\pi_s$ for $1\le s\le D-2$. This system is triangular, so draw $`\pi_1,\ldots,\pi_{D-1}`$ and solve for the masks. Then draw the $\mathcal{L}^0$ entry of each $\tilde{u}$ and solve for $`\omega^{*}`$. By Proposition 1, $\tilde{V}$ and $\pi_0$ are given by the verifier's equations.

**The view.** Now Key, Start, and Expose of an unused invoice return uniform strings. A release draws everything that it shows or publishes from fixed distributions, or computes it from shown data. For a pair that was opened before, it reuses $h,\mathsf{nc},\hat{x}$ and the Merkle digests already drawn, and $\mathsf{pos}$ is uniform among the unused positions. An abandoned session shows only $r,r'$ and $\Omega(\mathsf{y})$, and its streams stay private.

Expose of a paid invoice returns a uniform $\mathsf{ck}$ and the pair solved in (iv) from the shown $`c_o,Z'_o,\chi_o`$ and a value that is equal in both worlds. It publishes the shown credit tag as the entry of the shown row. The other tags that it publishes are uniform and independent of all else shown, so publishing them is lazy sampling. Corrupt solves from shown data, fresh draws and a witness that is the same in both worlds. Refusals depend only on the public records. So the view in Game 1 is independent of $\mathsf{b}$.

**The probability of Bad.** A call draws at most $4k$ values among $\mathsf{iv}$, $\mathsf{hc}$, Merkle digests, $\mathsf{nc},\mathsf{ck},\sigma$ and $`\mathsf{ch}_1,\mathsf{ch}_2,\mathsf{ch}_3`$. These all differ, except with probability $8k^2q_w^22^{-\nu}$. Then all roles have different inputs. For $`\mathsf{ch}_1`$ and the stage streams of a form without a salt, this is because the session releases its copies at once. Guessing an unshown credit tag gives $q_w2^{-128}$.

A public query for $P$, $\mathsf{com}$ or $G_1$ names one node, by its $\mathsf{iv}$ and position. An unpublished node is uniform given the view and all the $\mathsf{iv}$, which gives $2^{-\kappa}$ per query. At a published node, the only private entries left are streams under at most $q_w$ unshown salts. This is how the salt keeps an abandoned query harmless after its copy is opened.

A query of any other type has at most $kq_w$ unpublished targets. Each contains $\nu$ uniform bits that are independent of the view so far: an $\mathsf{iv}$, an $\mathsf{hc}$, a child of a Merkle node off all opened paths, a nonce (for rings, $h$), a credit key, the stage corrections, or an earlier $\mathsf{ch}$. For the stage corrections, the masks alone give $2(\tau-1)\log_2|K|$ bits, which the theorem assumes to be enough. So each query adds at most $kq_w2^{-\nu}$, for these targets or for the salts. ∎

### Spend authority

For spend authority we use the same interfaces, with equal choices in both worlds. The adversary can always repeat what a wallet has released, so we ask whether it can bring about anything else. The *effect* of a transaction is its anchor, nullifiers, new rows, credit tags, $\mathsf{net}$ and message. That of a signature is its linking tag, ring and message. An accepted output of the adversary is *new* if no release had its effect. A note or key is *honest* if the interface made it and did not corrupt it.

**Theorem 5 (spend authority, one holder).** Put $`\varepsilon_a=\varepsilon_h+Q^22^{-\nu}+Q2^{-z_{\Delta}}N^{-\tau}`$.

- (a) The probability that a new transaction or signature shows an honest $h$, even as a dummy, is at most $\varepsilon_a$, for any number of abandoned sessions.
- (b) Except with probability $\varepsilon_a$ plus the classical bound of Theorem 3, each new signature can be matched with a key of its ring that is not honest, so that different tags get different keys. Hence there is no new signature on a ring of honest keys, and the new signatures show no more distinct tags than their rings have keys that are not honest.
- (c) On a ledger that the adversary outputs, take the honest notes that have a row on one of their invoices and are not inputs of a release whose effect was accepted. Pick one such row per note. Except with probability $\varepsilon_a$ plus the classical bound of Theorem 2, these rows are unspent and $\mathsf{pool}$ covers their values.

At P1, each of the three bounds is at most $\varepsilon_h+Q2^{-128}+Q^22^{-255}$. Here $\varepsilon$ is the larger of its two terms, $6\cdot 2^{-131}$, and $`2^{-z_{\Delta}}N^{-\tau}=2^{-131}`$, so the two add up to $7\cdot 2^{-131}$ per query. The theorem protects effects. It does not rule out a second proof for a released effect, as strong unforgeability would, or an adversary that blocks a spend by withholding data.

*Proof.* (a) A thief cannot open an honest copy at a new challenge, so it must make the old challenge come up again for its own transaction. We first bound that luck.

Work in Game 1, and exclude Bad and the event $`\mathcal{E}_0`$ over all queries. Take a fresh public query to $X_A$ or $X_B$, and follow its links, through public and private entries, to $`\mathsf{ch}_1`$. Among the inputs of that forest, take the first whose $h$ the interface made. The copy that it names is the query's *mark*, which depends only on the view, digests and positions.

We exclude that the answer is valid and equals the $\Delta$ at which the mark is released. If the query comes after the release, this has probability $`2^{-z_{\Delta}}N^{-\tau}`$. If it comes first, it is valid with probability $`2^{-z_{\Delta}}p_{\mathcal{A}}`$. The honest $\Delta$ is drawn at the release, by (i) and (iii), and equals it with probability $1/|\mathcal{A}|$. The product is the same.

Now take an accepted output with an honest $h$, a forest that holds such an input, the first such input in it, and the forest's challenge $`\Delta^{*}`$. Without collisions, the input's path ends in an honest copy, with the same $\mathsf{iv}$ and seed commitments. The verifier makes the query for that copy's $\mathsf{hc}$, so without Bad the copy was released, at some $\Delta$. If $`\Delta_j^{*}\ne\Delta_j`$, the verifier queries a preimage of $`\mathsf{com}_{j\Delta_j}`$, which is Bad or a collision. So $`\Delta^{*}=\Delta`$.

If the verifier's input for $`\Delta^{*}`$ was first queried publicly, then this copy was its mark by Lemma 1(c), and we have excluded that. So it is a private entry that a release published. Its closure holds $`\mathsf{ch}_2`$, $`\mathsf{ch}_1`$ and the anchor, which fix the effect of that release. The output is not new.

(b) Suppose that the record of all queries in the real game is good. By Theorem 1, a new signature has a ring key that is a point of its tag, and we match it with that key. An honest key is a point of its own $h$, so without Share it would force an honest tag, against (a). Without Share, different tags also have different keys.

(c) Outside $`\mathcal{E}_0`$ and Bad, the nullifiers of these notes are distinct. By (a), a used one would be in the accepted effect of a release, which lists only its own inputs. So the notes are valid claims, and Lemma 4 applies. ∎

## H. Eight uses, three variants and further limits

### What reuse costs

Like other proofs of knowledge, ours gives up its witness if one commitment answers two challenges. Usually a prover avoids this by committing afresh each time. Our commitment is part of the key, so each copy is in effect a one-time signature, under the same rule as [a presignature in note 000006](../../../000006-faest/README.md#single-use-of-presignatures). Here is what goes wrong in our construction when a copy, an invoice, a note or a salt is used again, and what a dummy allows.

**Proposition 3 (what reuse costs).**

- (a) Two releases of one copy at $\Delta\ne\Delta'$ reveal $\mathsf{p}$ and every released stage segment in that tree. So they reveal the signer, or the note's row and its value.
- (b) If $\Delta$ and $\Delta'$ differ in every lane, then anyone can open the copy at each challenge whose co-path avoids the nodes that were hidden both times, and so sign, or spend the note while its nullifier is unused.
- (c) Two rows on one invoice with $\chi\ne\chi'$ reveal both values.
- (d) Of two rows on invoices of one note, at most one is ever spent, except with the error of Theorem 2.
- (e) Two queries to a server from one copy, with the same salt, shape and witness and with $`\Delta_B\ne\Delta'_B`$, reveal $`\mathsf{y}_1`$ and $`\mathsf{y}_2`$.
- (f) Whoever can release a copy can show a paid note as a dummy, which destroys it.

*Proof.* (a) In a lane with $`\Delta_j\ne\Delta'_j`$ all the seeds are known, so $w_j$ can be computed. Adding $\hat{x}$ gives the key or the line. (b) All the seeds are known, and the path and nonce are public, so only the co-path can be missing. (c) Two points give the slope: $Z+Z'=(\chi+\chi')u$. (d) As in Lemma 4, a spend of either row shows the same $h$. (e) The queries differ by $`(\Delta_B+\Delta'_B)\mathsf{y}`$, which is nonzero exactly at the set bits. (f) The relation does not read a dummy's $\mathsf{p}$, and the ledger records its $h$. ∎

The forger in (b) grinds for a challenge that it can answer. Across [60 sampled pairs of openings](../../code/keys/hash-ring-signature/parameters.py) in the small set, such challenges make up a median of roughly $2^{-6}$ of the allowed ones. On a ring of 1,001 keys, after a single copy was reused, [attacks on our prototype](../../code/keys/hash-ring-signature/prototype/reopen.out) forged a signature under the victim's tag in 77 of 100 trials within $2^{28}$ queries, and in 70 within 10 s. The median across all trials was $2^{24.7}$ queries, which is about 3 s.

So a key or note has $k=8$ releases, where a stateless signature such as SLH-DSA allows $2^{64}$. We can raise $k$, but the work of making a key grows in proportion. After $k$ releases that do not land, the owner must either give up the note or expose it.

### The wallet's state

A [stateless wallet](../../goals.md#r39) can be rebuilt from its seed and the chain. But the record that matters here lists ring signatures, issued invoices and releases that did not land, and none of these is on the chain. The wallet takes the first unopened copy, so if a rollback, a restore or a clone makes it forget a key's last release, that key's next release repeats a copy with certainty. Picking a copy at random is little better: there is a repeat within 2, 3 and 4 releases with probability 0.125, 0.34 and 0.59. And with true randomness, losing a note's randomness or its nonce loses the funds.

Two variants soften this. The signed variant stops theft after a repeat, and seeded randomness lets a wallet recover its notes. Neither makes the record unnecessary.

### The signed variant

We let the tag commit to a signing key as well. Take a signature scheme whose oracles, if it has any, are independent of ours. Each note or ring key gets a fresh public key $\mathsf{pk}$, and $h=H(\mathsf{root},\mathsf{pk})$, where $\mathsf{root}$ is the Merkle root over the $k$ digests $l$. For each input, dummies included, a release also sends $\mathsf{pk}$ and a signature on $`\mathsf{ch}_2`$. The verifier checks the signature itself, so the relation does not change.

**Proposition 4 (signed variant).** Theorems 1 to 4 hold unchanged. Let the interfaces for spend authority open any copy any number of times. Then Theorem 5 holds with $\varepsilon_a$ replaced by $`(Q^2+q_w^2)2^{-\nu}+\varepsilon_{\mathrm{sig}}`$. Here $`\varepsilon_{\mathrm{sig}}`$ is the scheme's multi-key forging advantage, which for rings must allow adaptive corruption of the keys' randomness. It is taken for up to $q_w$ keys and $2q_w$ signatures, against a forger that runs the adversary and samples our oracles lazily.

*Proof.* Soundness only gains checks and one more link. In Game 1 the entry for $h$ is private until the first opening, its input holds the unshown root, and a note still draws at most $4k$ values. The key pair enters only that input. So it can be drawn at the first opening, it signs shown data, and it is reused exactly when the pair is retried.

For Theorem 5(a), only releases show signatures. Outside $`\mathcal{E}_0`$, an honest $h$ leads to the honest $\mathsf{pk}$. So a $`\mathsf{ch}_2`$ that no release signed gives a forgery, and a signed one fixes the effect through its closure. The proof of 5(b) uses only (a), Theorem 1 and Share. That of 5(c) uses (a), Lemma 4 and distinct nullifiers. Outside $`\mathcal{E}_0`$, two notes with one $h$ have the same $\mathsf{iv}$ at the first position, which has probability at most $q_w^22^{-\nu}$. ∎

Guessing the key reduces $`\varepsilon_{\mathrm{sig}}`$ to the usual game with one key, at a loss of the number of keys. There is one key per note, so this generic step costs 26 bits at $2^{26}$ notes.

**Quantum queries.** With true randomness, the claim on Theorem 5 also holds against $q$ sequential quantum queries to our oracles and classical calls to the interface. Replace $Q^22^{-\nu}$ by $12q^32^{-\nu}$, use the quantum bounds of Theorems 2 and 3, and take $`\varepsilon_{\mathrm{sig}}`$ against quantum forgers. At P1 the new term [reaches 1](../../code/keys/hash-ring-signature/sizes.py) at $q=2^{84.1}$, while (b) and (c) stop at $2^{62.9}$ with those theorems.

To see this, treat the adversary and the interface as one algorithm, and let a verifier recompute the accepted outputs, the honest notes and the releases. All these queries count in $q$. If an output is new, shows an honest $h$ and holds no forgery, then these pairs contain a collision, and Lemma 1(b) with no edges bounds that by $6q^2\cdot 2q2^{-\nu}$. Read (c) as saying that the notes' nullifiers are unused and that $\mathsf{pool}$ covers the values, and exclude two notes with one $\mathsf{iv}$ as above. Then the remaining failures of (b) and (c) can be checked from the outputs and the interface's records, and they make every database with these pairs bad. The forger supplies our oracles by a $2q$-wise independent function, at about $4q^2$ multiplications in a field that holds the longest input ([K6 of our lemmas for quantum queries](../quantum-proofs/quantum-oracle-kit.md#k6-reductions)). For the unsigned forms, and for seeded randomness, we have no quantum bound on theft.

**What remains.** The signed variant lifts the limit on uses for theft only. Privacy still lasts for one release per copy, and still needs the record. Funds can still be lost too: by Proposition 3(d), a note that receives two payments loses one of them, as when a restored wallet reissues a note or a payer pays again. Section I gives the sizes.

### Seeded randomness

A wallet can grow all its notes and keys from one seed, even in several contexts. To model this, let the interfaces serve any set of contexts, with each Sign or Start inside one public context.

- A new call *Seed* draws a seed $\mathsf{sd}$ of $\nu_s$ bits, with $\nu_s=256$ at P1.
- Key and Note name a seed, a context and an index $\mathsf{id}$, and take all their randomness from one answer $G_3(\mathsf{sd},\mathsf{id})$. Invoice takes $(\mathsf{nc},\mathsf{ck})=G_3(\mathsf{sd},\mathsf{id},i)$ for an index $i$. A call that repeats a seed, context and indices is refused.
- Corrupt returns a seed and ends its use. The seed must have only ring keys, and every Sign that named one of them must have had $`\mathsf{id}_0=\mathsf{id}_1`$.
- Salts and sketch secrets stay fresh.

**Proposition 5 (seeded randomness).** Theorems 1 to 3 hold unchanged. Theorem 4 holds over all contexts together, with the largest $k$ and the smallest $\kappa,\nu,|K|$. Theorem 5 and Proposition 4 hold in each context. The bounds for privacy and spend authority each gain the term $(Q+q_w)q_w2^{-\nu_s}$.

*Proof.* Soundness does not depend on how randomness is chosen, and verifiers never query $G_3$. We simulate $G_3$ beside an interface with true randomness. Public queries are answered lazily, and at Corrupt we draw the seed, corrupt its keys and program their randomness. The oracle's type holds the context and indices never repeat, so this is exact unless two seeds are equal or a public query holds an uncorrupted seed. Seeds are independent of the view until Corrupt, which gives the extra term. The added Corrupt calls draw none of the values counted in $\varepsilon_h$.

With true randomness, different contexts have independent oracles and randomness. For Theorem 5 the adversary simulates the other contexts. For Theorem 4 we run Game 1 in all contexts at once. Roles in different contexts have different inputs, and each query has one context, so the bound on Bad stands. ∎

The context really is needed in the oracle's input. Without it, one seed and index used in two contexts can give the same $\mu$. After a single release in each, an observer looks for the two keys with $\alpha+\alpha'=\hat{x}+\hat{x}'$ and finds both signers. For a key and a note it finds the signer, the row and the value. [Our prototype shows both attacks](../../code/keys/hash-ring-signature/prototype/context.out) when we remove the context.

A restored wallet can now regrow its notes and find the rows that landed. But keeping indices from repeating is again state: a wallet that has forgotten them reissues notes and invoices, and parts (c) and (d) of Proposition 3 apply. Part (e) is why salts stay fresh. A derived salt would have to hash every input of steps 1 to 3, the tiles included, with the prover always taking the least counters, and our proof does not cover that.

### The double form

Can a ledger strengthen its proofs later, for notes that already exist? A note's trees fix the number of challenges, $N^{\tau}=2^{120}$ at P1, and this is what stops the quantum bound of Theorem 2 at $2^{62.9}$ queries. More grinding helps only slowly, since each further zero bit doubles the prover's search and buys half a bit. But a note has several trees. If every input opens two copies under one challenge, there are twice as many lanes and $2^{240}$ challenges.

The *double* direct and split forms do this for transactions. They use a field $K\supseteq K_0$ with $\log_2|K|\ge 2\ell\tau$.

- Each input gives two unopened copies, with two paths and two openings. Both positions go into $`\mathsf{ch}_1`$, and the verifier checks that $\mathsf{pos}^1\ne\mathsf{pos}^2$.
- A forest has $2\tau$ lanes $(c,j)$, with $`c\in\{1,2\}`$. Lane $(c,j)$ takes lane $j$ of the precommitted segment in copy $c$ of each of the forest's inputs. It also takes lane $j$ of a stage segment in copy $c$ of the first input, whose label holds $c$. Masks are defined from lane $(1,1)$.
- One challenge answer gives $(\Delta^1,\Delta^2)$. It is valid if it has $`z_{\Delta}`$ zero bits and lies in $\mathcal{A}\times\mathcal{A}$, and copy $c$ opens at $\Delta^c$.
- Sketch secrets stay over $K_0$.

We call the forms of Section D *single*. Let $\varepsilon'$ and $`\gamma'_T`$ be $\varepsilon$ and $\gamma_T$ with the double form's parameters and with $2\tau$ for $\tau$, but with the same $g_k=k\tau$. Assume that $\varepsilon'\le\varepsilon$, and put $`\gamma'=\max(\gamma_T,\gamma'_T,2^{1-\nu})`$. The point of part (b) below is that only the queries made before the switch get the old error $\varepsilon$.

**Proposition 6 (raising the parameters).**

- (a) Proposition 1, Theorem 1 and Lemma 4 hold for ledgers that mix single and double forms, and Proposition 2 holds with $K_0$ for $K$.
- (b) In the supply game, let the adversary fix a prefix of the ledger after $Q_1$ classical or $q_1$ quantum queries, counting those that verify the prefix, and let all later transactions be double. A classical adversary wins with probability at most $Q_1\varepsilon+Q\varepsilon'+Q^2\gamma'/2$, and a quantum one with probability at most $6\big(q_1\sqrt{\varepsilon+q_1\gamma'}+q\sqrt{\varepsilon'+q\gamma'}\big)^2$.
- (c) Let a double session need and mark two unopened copies per input. Then Theorems 4 and 5 hold for such ledgers, with $K_0$ for $K$ in $\varepsilon_h$, and with the classical bound of (b) for that of Theorem 2. In the last term of $\varepsilon_a$, a query in a double form adds only $`2^{-z'_{\Delta}}N^{-2\tau}`$, for that form's number $`z'_{\Delta}`$ of zero bits. On a ledger as in (b), the term is $`Q_12^{-z_{\Delta}}N^{-\tau}+Q2^{-z'_{\Delta}}N^{-2\tau}`$.

*Proof.* (a) The input of $`\mathsf{ch}_1`$ gains no pointer, and we call it complete if both paths of each input are in its closure. Equation (1) and the proofs of Lemma 3 and Theorem 1 treat each lane alone. So they hold with $2\tau$ lanes, $N^{2\tau}$ challenges, at most $2\tau$ contents per forest and $4\tau$ creation lines, even if two copies are equal. A full lane still lies in a copy reached from $h$, so $\mathsf{p}\in\mathcal{C}(h)$. In Lemma 5 the matrix is over $K_0$, and a nonzero vector over $K$ has a nonzero coordinate vector over $K_0$.

(b) After the switch, a lucky proof in a single form is useless unless it lies in the prefix. To say so, wrap the adversary so that it runs the verifier on the prefix at the end of the first phase. It copies these pairs, one per input and with full padded answers, to a classical register $W$, which afterwards is only read and is part of the final output. Call a database *$`W`$-bad* if it has a collision, if Share or Meet holds, or if Coin, First or Last holds at a support that is of a double form or is a pair of $W$ with its full answer.

A $W$-bad database is bad, and by (a) the flip probabilities for bad are at most $\varepsilon+t\gamma'$. Theorem 1 uses Coin, First and Last only at the verifier's pairs, so a database with all the pairs of a winning output is $W$-bad. A new challenge input of a single form makes a database $W$-bad only by Meet or by hitting an answer in $W$. So both flip probabilities for $W$-bad are at most $\varepsilon'+t\gamma'+2^{-n_0}$.

Classically, sum the steps to bad up to query $Q_1$, and the steps to $W$-bad afterwards. In the quantum case, let $\Lambda$ project onto bad databases up to query $q_1$, and afterwards onto $W$-bad ones, controlled by $W$. The switch does not increase the norm of the projected state, and the adversary's operations commute with $\Lambda$. By Lemma 5.10 of [Chiesa, Manohar and Spooner](https://eprint.iacr.org/2019/834), a query adds to this norm at most the square root of six times the larger flip probability. Finish as in Lemma 1(b).

(c) A valid pair is uniform on $\mathcal{A}\times\mathcal{A}$, each copy is released once at its own uniform half, and the positions are uniform among the unused ones. Steps (ii) and (iii) of the resampling act on each lane alone, while (iv), (v) and the bound on Bad do not change. In Theorem 5(a), the mark of a double query is the pair of copies. The two paths end in different honest copies, both were released, and each half of $`\Delta^{*}`$ equals the challenge of its copy. These two values are independent, and each half contributes $N^{-\tau}$, whether its release comes before or after the query. A new transaction in a single form lies in the prefix, so its challenges were queried before the switch. ∎

For the small set, take $|K|=2^{256}$, $z_1=13$ and $`z_{\Delta}=5`$, so that a valid $\Delta$ costs $2^{19.7}$ queries. [We compute](../../code/keys/hash-ring-signature/sizes.py) $\varepsilon'=2^{-242.4}$ and $`\gamma'_T=2^{-257.4}`$, and the quantum bound becomes

```math
6\Big(q_1\sqrt{2^{-128.4}+q_12^{-255}}+q\sqrt{2^{-242.4}+q2^{-255}}\Big)^2.
```

At $q=2^{64}$, where the single form's bound is vacuous, this is $2^{-45.8}$ if the switch comes after $q_1=2^{40}$ queries. But $q_1$ includes the honest work behind the prefix, about $2^{20}$ queries per transaction (Section E). So this prefix has at most about a million transactions, or three hours at 100 per second. With no attack before the switch, a prefix of $2^{26}$ rows has $q_1\approx 2^{45}$ and a bound of $2^{-35.7}$, and one of $2^{32}$ rows has $q_1\approx 2^{51}$ and a bound of $2^{-23.7}$. For a ledger that is double from its first block the bound is $2^{-60.4}$, and it reaches 1 only at $q=2^{84.1}$. That limit comes from the 256-bit digests, which a note keeps for life.

The price is a direct transaction of 22.5 kB in place of 10.4 kB, hints and folds of twice the size, and four releases per note. A note with seven opened copies is stuck. The prefix must also be final, so validators that join after a switch need it as a checkpoint.

### A nullifier that holds the row's position

Parts (d) and (f) of Proposition 3 have one cause: the nullifier names the note, while the money is in the row. Here is an idea for a repair, which we have not proved secure. Let a spend also show its row's position under a secret mask committed in the note, and hash this into the nullifier. Two rows on one note then have different nullifiers, and a dummy has neither.

We know of two traps. First, copies are unchecked, so an owner could put different masks in two copies and spend one row twice. So the mask must also enter the invoice, multiplied by a further output of $X$, and then another mask gives a line that misses the row.

Second, a position is a tile and a cell, so the same row can get another nullifier under another tile width, and a spent note can be spent again. So $n_b$ must be fixed for the life of the ledger and hashed into $X$. The plain nullifier $h$ does not depend on the shape, which is why Theorem 2 lets shapes change. [A second prototype of ours](../../code/keys/hash-ring-signature/positional/attacks.out), at parameters below P1, shows the repair at work, and each double spend when we remove its safeguard.

### Further limits

**One holder.** The same party proves and approves. We do not split the work between a signing device and an untrusted host. Even in the signed variant, a host that gets a release signed can destroy a paid note, by Proposition 3(f).

**Invoices.** There are no reusable addresses or viewing keys, and a payee finds its payments by trying each open invoice on each row. Whoever reads an invoice, even after the payment, can find its row and value, and can pay a tiny amount to it with a valid credit tag.

**Retries.** Changing the fee takes a new release. It must share a nullifier with the earlier one, or both can land, and by Proposition 3(c) it needs fresh invoices. A spare invoice costs $2^{z_X}$ queries and no new tree, but only the payee can make one. So the payer either keeps count of several sent in advance, or asks again.

**What stays visible.** The form, shape and anchor are public. To keep [transactions alike](../../goals.md#r45), a ledger would allow one form and one shape per anchor. A note can be spent only once its row lies under an anchor on the grid, and our timings leave out this wait.

**Ring tags.** A key has one linking tag across its whole context, rather than one per event, and there is no tracing algorithm. Anonymity does not survive the exposure of the key.

**Spam.** In our design a sender can cause much more work than it does. A verifier rebuilds the trees before it can test any challenge, so junk that costs nothing to make, such as a transaction with one bit changed, [takes a relay](../../code/keys/hash-ring-signature/prototype/times.out) about 60 ms, or 65 ms in the split form. Since $\pi_0$ is sent, the challenges can at least be tested before the table is read. So forcing a pass takes a fresh grind, but that is $2^{18.3}$ queries, far less work than a pass over $2^{26}$ rows.

Even a valid transaction needs no new pass from a spammer. Copies are unchecked, so the spammer can put one tree under new Merkle siblings and get a fresh nullifier each time. With two dummies the selectors are zero, so their masked values can be the same in every transaction. The spammer then keeps five running sums over the table per input, one for each field element of a row, and never rereads it. [We estimate](../../code/keys/hash-ring-signature/sizes.py) $2^{18.4}$ queries, nearly all for the grind, for a valid transaction with two dummies, which forces a pass and adds two rows and two nullifiers. A server's query is bound to nothing, and our ledger has no minimum fee. How to price all this is open.

**Lasting privacy.** Our hiding is computational, so to say that a recorded transaction stays private from a later quantum attacker we would need a quantum version of Theorem 4. One possible route is the adaptive reprogramming of [Grilo, Hövelmanns, Hülsing and Majenz](https://eprint.iacr.org/2020/1361) for the challenges. Seeds and nonces would take a one-way-to-hiding lemma, which says that an attacker notices a changed oracle answer only if it can find that answer's input.

## I. Parameters, costs and the prototype

### Parameter sets

Lanes cost bytes and seeds cost time. The small set has few lanes with many seeds in each. The fast set gets the same $2^{120}$ challenges from more lanes with fewer seeds, and makes a key with about a tenth of the work. All sets have $k=8$, $`d^{*}\le 5`$, $D\le 6$ and 128-bit credit tags. [A script](../../code/keys/hash-ring-signature/parameters.py) computes the errors and samples $`p_{\mathcal{A}}`$.

| | P1, small | P1, fast | P2 |
|-|-|-|-|
| Lanes $\tau$, bits per lane $\ell$, co-path nodes $T$ | 10, 12, 99 | 15, 8, 93 | 21, 12, 216 |
| $`\log_2p_{\mathcal{A}}`$ | −7.3 | −7.4 | −7.7 |
| $\log_2\vert K\vert$, $\log_2\vert K_0\vert$, $m$ | 128, 128, 2 | 128, 128, 2 | 256, 128, 3 |
| Seed bits $\kappa$, digest bits $\nu$ | 256, 256 | 256, 256 | 256, 384 |
| Zero bits $`z_X,z_1,z_{\Delta}`$ | 13, 12, 11 | 13, 12, 11 | 20, 20, 12 |
| $\log_2$ of the two terms whose maximum is $\varepsilon$ | −130.8, −128.4 | −129.6, −128.4 | −264.6, −261.4 |
| $\log_2\gamma_T$, $\log_2\gamma_R$ | −257.4, −256.4 | −256.2, −255.2 | −391.2, −389.2 |
| $`\log_2(2^{-z_{\Delta}}N^{-\tau})`$ | −131 | −131 | −264 |
| Queries at which the quantum bound reaches 1 | $2^{62.9}$ | $2^{62.9}$ | $2^{126.8}$ |
| Queries for the trees of a key or note, $3k\tau N$ | 983,000 | 92,000 | 2.1 million |

The zero bits push Share and Meet below the collision term, so $`\gamma^{*}=2^{1-\nu}`$ in every set. At P2 that term is the limit. With 392-bit digests, for at most 53 more bytes, the bound at $2^{128}$ quantum queries is 0.19 for the ledger and 0.30 for rings.

### Ring signatures

Most of a signature is its opening, which has $\nu+T\kappa+\tau\nu$ bits, or 3,520 bytes in the small set. Each committed bit adds only $\tau$ bits, so the size grows slowly with the ring. [Our size script](../../code/keys/hash-ring-signature/sizes.py) has the full count, without messages, memos and hints, and it matches [every size that the prototype measures](../../code/keys/hash-ring-signature/prototype/sizes.out). The sizes for P2, for the signed variant and the double form, and for $2^{32}$ rows come from the script alone.

| Keys in the ring | $2^4$ | $2^{10}$ | $2^{16}$ | $2^{20}$ | $2^{26}$ |
|-|-|-|-|-|-|
| Shape $m_b,d_b,m_t,d_t$ | 4, 1, 4, 1 | 32, 1, 32, 1 | 52, 2, 52, 1 | 46, 2, 46, 2 | 46, 2, 75, 3 |
| Bytes, small set | 4,310 | 4,380 | 4,590 | 4,735 | 4,931 |
| Bytes, fast set | 4,603 | 4,708 | 5,023 | 5,240 | 5,535 |
| Bytes, P2 | 10,561 | 10,708 | 11,485 | 12,126 | 12,874 |
| Sign; verify in ms, small set | 64; 30 | 63; 29 | 74; 32 | 81; 46 | 905; 834 |
| Sign; verify in ms, fast set | 41; 3 | 42; 3 | 47; 4 | 56; 15 | 909; 807 |

Keys are 32 bytes in size, or 48 at P2. The [times](../../code/keys/hash-ring-signature/prototype/times.out) do not include hashing the ring. That step happens once for each ring and costs 6 ms for $2^{20}$ keys and about 0.4 s for $2^{26}$.

How does this compare with other ring signatures? The published sizes below are at the 128-bit level, so we give ours with 128-bit seeds. That is below P1, and the first term of Theorem 4 becomes $Q2^{-128}$, which Theorem 5 inherits. Digests keep 256 bits. Sizes are in kB.

| Scheme | Built from | Linkable | Signatures per key | $2^{10}$ keys | $2^{20}$ keys |
|-|-|-|-|-|-|
| Ours, small set | a hash | yes | 8 | 2.80 | 3.15 |
| Ours, fast set | a hash | yes | 8 | 3.22 | 3.75 |
| Ours, small set, signed with SLH-DSA-128s | a hash | yes | 8, or more without anonymity | 10.68 | 11.04 |
| [Scafuro and Zhang](https://eprint.iacr.org/2021/1054) | a hash | traceable | 1 | about 2,000 | |
| [Chiang et al.](https://eprint.iacr.org/2025/113) | AES | yes | many | 10.09 | 10.53 |
| Chiang et al. | AES in Even–Mansour form | no | many | 4.59 | 5.03 |
| [Feneuil and Rivain](https://eprint.iacr.org/2023/1573) | AES | no | many | 8.02 | 9.39 |
| Feneuil and Rivain | multivariate quadratic equations | no | many | 4.45 | 5.62 |
| [Gao et al.](https://eprint.iacr.org/2026/1722) | codes | no | many | 3.56 | 3.67 |

The closest comparison is the linkable signature of Chiang et al., which proves AES inside its relation and can scope its tags to an event. Our small set is under a third of its size. We pay for that with the eight uses and the record of them, 0.2 s per key, and $2^{18.3}$ queries of grinding per signature. Once we add SLH-DSA to guard against forgery after a repeat, theirs is smaller, and it has no limit on anonymous uses either. [Note 000013](../../../000013-pq-vrf/designs/d-ring/README.md) proves Ascon rather than AES and obtains scoped tags for many uses in 4.4 kB at $2^{10}$ keys. Without linking, Gao et al. come close to our size with no such limit. They report about 6 ms each for signing and verifying at $2^{10}$ keys, and at $2^{20}$ about 200 ms, or 23 and 14 ms after preprocessing the ring.

### Transactions

A transaction has two openings, and it too hardly grows with the table. The pass is what grows. Here are the costs for two inputs and two outputs.

| Rows | $2^{20}$ | $2^{26}$ | just under $2^{32}$ |
|-|-|-|-|
| Shape $m_b,d_b,m_t,d_t$ | 22, 2, 32, 3 | 46, 2, 75, 3 | 103, 2, 171, 3 |
| Direct; split in bytes, small set | 10,230; 10,666 | 10,398; 10,834 | 10,780; 11,216 |
| The same, fast set | 11,547; 12,176 | 11,799; 12,427 | 12,372; 13,001 |
| The same, small set in the double form | 22,176; 23,652 | 22,511; 23,987 | 23,276; 24,752 |
| The same, P2 | 25,717; 27,281 | 26,069; 27,633 | 26,872; 28,436 |
| Table in memory, at 80 bytes per row | 84 MB | 5.4 GB | 344 GB |
| One pass | 0.02 s | 1.1 s | an estimated 71 s |
| Hint; validator's sketch | 7.4 kB; 0.36 MB | 33 kB; 5.2 MB | 168 kB; 65 MB |
| Fold; wallet's sketch | 0.29 MB; 18 kB | 4.1 MB; 83 kB | 52 MB; 420 kB |
| Tile that a wallet keeps per note | 13 kB | 59 kB | 299 kB |

The bottom five rows are for single forms at P1. With P2, hints and folds double in size, and [the pass by itself](../../code/keys/hash-ring-signature/prototype/times.out) takes 2.1 times as long. Tile widths differ between the columns, so moving from one to the next means streaming every row again. A ledger that keeps tiles of 1,035 up to $2^{32}$ rows escapes this and holds on to its 33 kB hint, though its fold swells to 266 MB and a validator's sketch to 332 MB.

At P1 an invoice has $256+52+256$ bits, or 70.5 bytes. A wallet streams 72.5 bytes per row, credit tag included, because $\chi$ can be recomputed from $`\mathsf{ch}_1`$ and $`\mathsf{ctr}_1`$. A validator keeps 112 bytes per anchor on the grid, which is 47 MB per year at one anchor per 75 s block.

A transaction pays two new notes and consumes another for each dummy. Producing a note [costs](../../code/keys/hash-ring-signature/prototype/times.out) 0.2 s, or 0.02 s in the fast set. In a table of $2^{26}$ rows, the server's query is 1.5 kB, and answering it takes 1.1 s. The wallet's part of the work averages 0.18 s, or 0.12 s with the fast set. Building a hint takes 0.9 s. With the hint in hand, a validator spends 65 ms on a direct transaction and 72 ms on a split one, or around 15 ms with the fast set.

### Signed sizes

Any standard stateless signature fits Proposition 4, provided that its oracles are independent of ours. Each input then carries a public key and a signature. These are the sizes in bytes for the small set at $2^{26}$ rows, with the schemes of FIPS 204 and FIPS 205.

| Signature | Added per input | Ring | Direct | Split |
|-|-|-|-|-|
| None | 0 | 4,931 | 10,398 | 10,834 |
| ML-DSA-44 | 3,732 | 8,663 | 17,862 | 18,298 |
| ML-DSA-65 | 5,261 | 10,192 | 20,920 | 21,356 |
| ML-DSA-87 | 7,219 | 12,150 | 24,836 | 25,272 |
| SLH-DSA-128s | 7,888 | 12,819 | 26,174 | 26,610 |
| SLH-DSA-256s | 29,856 | 34,787 | 70,110 | 70,546 |

SLH-DSA keeps the construction on hashes alone. By [Saarinen's](https://eprint.iacr.org/2024/367) counts, these two sets add about 0.3 million hash evaluations per note, and 2.2 or 3.3 million per signature.

### Growth

A pass reads the whole history, so the ledger's total work is quadratic in its age. Here is [what we project](../../code/keys/hash-ring-signature/sizes.py) from the figures above, for the direct form at 100 transactions per second.

- *The chain* grows by 78 MB with each 75 s block, compared with 5.7 MB for [Tachyon's merged payments](../../code/shared/tachyon-sizes). Over a year this adds up to 33 TB, and each day a wallet streams 1.25 GB of rows.
- *Nullifiers* grow by 0.55 GB per day. In 33 days they pass 18 GB, which is [our estimate for a validator that prunes](../sets/healing-exposed-nullifiers.md), keeping about 0.3 kB per transaction for two epochs, or about a week.
- *Passes.* Each transaction needs two, one to prove it and a slightly faster one for its hint. The table has $2^{26}$ rows after four days, when these keep about 200 cores busy. It has $2^{32}$ rows on day 249, when they would need about 13,000.
- *A validator with a sketch* needs about 7 cores at $2^{26}$ rows (2 in the fast set), and receives 3.3 MB of hints per second.
- *A new validator* replays the first $2^{26}$ rows in about 225 core-days, or in about 25 if it is given 1.1 TB of hints.

Tachyon aims at [tens of thousands of transactions per second](../../goals.md#r32). At 50,000 per second our table would have $2^{32}$ rows in 12 hours, so that scale is out of this design's reach.

### Code and Lean

[The prototype](../../code/keys/hash-ring-signature) is a Rust implementation of the three single forms on BLAKE3, at P1 and also with 128-bit seeds. Its randomness is seeded the way Proposition 5 describes. Sizes and times were measured on full-size tables of synthetic rows, using one core of a Xeon Platinum 8488C. Proving times include regrowing the tree that each input opens, grinding and the pass. We report these as means, because grinds vary widely in length, and the other times as medians. The largest tables got 41 runs and the others about 200. The wallet's side of the split form was timed in the shape for $2^{26}$ rows, without a table.

We did not time the wallet's stream, which is 4.9 GB for $2^{26}$ rows, or the work of building its sketch and anchor and finding its rows. The wallet keeps each note's $k$ digests $l$, and regrowing them from the seed costs about as much as making the note, 0.2 s in the small set.

The prototype is built for measurement: it is not constant time and keeps no record of opened copies. It also differs from this page in expanding sketch secrets from a key, in chaining anchors per batch of rows (for rings too), in storing ring keys as 80-byte rows, in testing nullifiers last and in needing $m_t\le 128$.

At a toy size we can watch Lemma 3 at work. With $\tau=2$, $N=8$ and no zero bits, it allows a false direct proof to survive the last challenge with probability $6/64\approx 0.094$. A prover that aims for this [succeeds at rates of 0.0863 and 0.0917](../../code/keys/hash-ring-signature/prototype/test.out), in two runs of 6,000 trials.

Parts (a) and (b) of Lemma 2 are [proved in Lean](../../lean/keys/hash-ring-signature), for rings (`ring_complete`, `ring_sound`) and for transactions (`tx_complete`, `tx_sound`), in all shapes and with both chunk widths. Lemma 5, with adaptively chosen tables, is proved as `freivalds` in [the Lean development for feed-forward notes](../../lean/systems/feed-forward-notes). Lemma 2(c) and the results about oracles and trees have paper proofs, on this page.

## Related work

Showing a serial number and removing it from every row, outside the proof, is the template of [Groth and Kohlweiss](https://eprint.iacr.org/2014/764) and of [Jivanyan's](https://eprint.iacr.org/2019/373) Lelantus. [Ruffing, Thyagarajan, Ronge and Schröder](https://eprint.iacr.org/2018/612) tie the serial number to a fresh signing key, as our signed variant does. That variant also has the shape of the linkable ring signatures of [Lu, Au and Zhang](https://eprint.iacr.org/2019/567), who sign under the key that they show as the tag. From lattices, the one-time linkable ring signature of [Baum, Lin and Oechsner](https://eprint.iacr.org/2018/107) gets its tag, as ours does, without proving the evaluation of a pseudorandom function.

[Bouillaguet et al.](https://eprint.iacr.org/2025/895) extend a commitment before proving things about it, as our stage segments do, and [Baum et al.](https://eprint.iacr.org/2026/164) analyze VOLE-in-the-head round by round. The classical proof for FAEST version 3 in [note 000006](../../../000006-faest/faest-v3-security/README.md) likewise extracts from a forger's hash queries, without rewinding. Against quantum queries, [Don, Fehr, Majenz and Schaffner](https://eprint.iacr.org/2022/270) do so for the Fiat–Shamir transform of three-round proofs that commit by hashes or Merkle trees and then open. Their bound has the same shape as the quantum one in Theorems 2 and 3. Scafuro's black-box anonymous commit-and-prove (2022) is a related primitive. Theorem 5(b), which counts tags against keys that are not honest, is in the spirit of [Liu's](https://eprint.iacr.org/2025/1807) definitions.

[Katz, Kolesnikov and Wang](https://eprint.iacr.org/2018/475) build ring signatures from symmetric primitives by proving a Merkle path inside the circuit, at 388 kB for $2^{10}$ keys. [Goel, Green, Hall-Andersen and Kaptchuk](https://eprint.iacr.org/2021/1656) build ring signatures and confidential transactions from symmetric primitives, with membership outside the circuit. Their signature on $2^{10}$ keys takes 56 kB, at 128 bits of post-quantum security. Our nearest match is P2, at 10.7 kB, but with only eight uses, and with a quantum bound for linkability alone. [Chiang et al.](https://eprint.iacr.org/2025/113) build transactions too. For two inputs and two outputs on a ring of $2^4$ they report 35 kB, beside 29 kB for the lattice-based MatRiCT+ of [Esgin, Steinfeld and Zhao](https://eprint.iacr.org/2021/545).

Other ring signatures with no limit on uses include the logarithmic linkable one of [Beullens, Katsumata and Pintore](https://eprint.iacr.org/2020/646), from lattices, and [Zhang et al.'s DualRing-PRF](https://eprint.iacr.org/2024/985) and [PegaRing](https://eprint.iacr.org/2025/1841), from Legendre and power-residue PRFs. Our verifier is linear in the ring. With the hash inside the proof, [Xue, Lu, Au and Zhang](https://eprint.iacr.org/2024/553) (2024) verify in polylogarithmic time after preprocessing the ring, and [Balla and Chaidos](https://eprint.iacr.org/2025/1375) compare schemes with fast verifiers.

Our [feed-forward notes](../systems/feed-forward-notes.md) are simpler, and we compute their single transaction at 14.3 kB, with 16 copies. The transaction here adds the split form, dummy inputs, spare invoices under secret nonces, outputs checked lane by lane to save a round, and the sketch that serves old anchors.
