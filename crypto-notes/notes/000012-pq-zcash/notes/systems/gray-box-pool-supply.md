# A gray-box pool, whose supply does not depend on the cipher in its circuit

A shielded pool hides its amounts, so nobody can audit it by adding them up. Its *supply integrity*, the promise that no value is created, rests on a circuit. Much of that circuit is a hash or a cipher, which ties each note (a shielded coin) to one value and to one *nullifier*, the tag that is published when the note is spent. A wrong gate there may let a note open to two values, or be spent under two nullifiers. Can supply be made independent of that part of the circuit?

It can, in the random-oracle model. We build a ledger in the style of [Zerocash](https://eprint.iacr.org/2014/349) whose circuit runs AES-256 through an untrusted program. The program is a *gray box*: we check its form, and never what it computes. Every program that passes the check gives supply integrity, even one that the attacker wrote. Privacy and *spend authority*, the promise that only approved spends pass, still need the honest program. The price is that short proofs come only from an interactive session among many wallets, and that every session reads the whole table of notes.

## Binding by counting

A circuit for a cipher can be wrong in two ways. It can be *under-constrained*, so that one input admits several outputs; [Pailoor et al.](https://eprint.iacr.org/2023/512) study such bugs and build a tool that finds them. We rule them out by grammar. Each gate defines one new value from earlier ones, so a program that passes a syntax check computes some function $G$. The other way is for $G$ to be the wrong function, and this we make harmless to supply.

[Naor](https://doi.org/10.1007/bf00196774)'s bit commitment (1991) shows how. Let $G$ be any function from 256-bit keys to 768-bit strings. Once $G$ is fixed, draw a public random string $r$ of 768 bits. To commit to 0, publish $G(k)$ for a secret key $k$, and to commit to 1, publish $G(k)\oplus r$. Opening a commitment both ways takes two keys with $G(k)\oplus G(k')=r$. There are only $2^{512}$ pairs of keys, against $2^{768}$ choices of $r$, so except with probability $2^{-256}$ no such pair exists.

That argument used nothing about $G$. If a bug makes $G$ identically zero, the commitment is either 0 or $r$. It hides nothing, and it still binds. Our pool is made of three pieces in the same spirit.

- An **address** is a mask from $G$, plus a public random matrix applied to the owner's keys. It is long enough that, almost surely, no two sets of keys give the same address. In particular it fixes the *nullifier key* $nk$.
- A **note commitment** is a mask from $G$, plus a short polynomial that holds the value and the address. The payer fixes the mask and the polynomial first, and only then learns the random point $\chi$ at which to evaluate it. Each opening to another value or address fits at most two points $\chi$, and there are far more points than openings.
- The **nullifier** of the note at position $i$ of the table is $G(nk,i)+i\eta$, where $\eta$ is a part of that note's $\chi$. The note fixes the address, the address fixes $nk$, and $G$ is a function, so a note has one nullifier. The random term $i\eta$ keeps the nullifiers of different notes apart, even if $G$ is constant.

A spend must also show that its note is in the table. A Merkle path would bring a trusted hash back into the circuit, so we use linear algebra instead: random challenges fold the whole table down to one that is small enough for a constraint to read. Folding takes a pass over every note ever made. To share that cost, a *batch* of wallets answer the same challenges, in a session run by an untrusted *aggregator*. The random oracle is called only outside the circuit.

## What we prove

Two theorems apply to any *well-formed* program (one that passes the syntax check). The attacker chooses the program, and its only limit is the number of oracle queries it makes, which may be quantum. Theorem 2 shows that the total value of the unspent notes never exceeds the pool's public balance. Theorem 3 states that notes that can be opened have distinct nullifiers, and that such a nullifier can be shown only by spending the note it belongs to, under that note's keys.

Two more hold for the AES program, against classical attackers, with no limit on aborts and retries. Payments among secret addresses are private, though the aggregator can tell when two sessions spend the same note (Theorem 4). Nobody can steal or redirect a note, even with its viewing keys, and this takes no signature (Theorem 5). Both need wallets never to copy a running batch session. Privacy also needs addresses to travel privately, and wallets to read authentic table data and to spend only notes that are final on chain.

Here are the bounds at our [profile P1](../../conventions.md#security-bounds), which has 256-bit digests and an error of $2^{-128}$ per round, with [computed](../../code/systems/gray-box-pool-supply/parameters.py) exponents rounded up to a tenth. There are $Q$ classical or $q$ quantum queries, $q_w$ calls to wallets, $U$ accounts and at most $R$ notes. The multi-key advantage against AES-256 is $`\varepsilon_{aes}`$, and $\varepsilon_0=(Qq_w+3q_w^2)2^{-256}$.

| Guarantee | Classical attacker | Quantum attacker |
|-|-|-|
| Supply integrity | $Q2^{-128}+Q^22^{-256}$ | $6q^2\max(2^{-128},q2^{-255})$ |
| Nullifiers, added to the above | $Q^22^{-246.9}+Q2^{-220.9}$ | $6q^2(q+1)2^{-219.9}$ |
| Privacy | $`2\varepsilon_{aes}+\varepsilon_0+q_w2^{-121.9}+R^22^{-127}`$ | |
| Spend authority | $`2.01U\varepsilon_{aes}+\varepsilon_0+Q2^{-126.9}+Q^22^{-246.8}`$ | |

For supply, the quantum bound reaches 1 at $2^{62.7}$ queries. Under profile P2, with 384-bit digests and an error of $2^{-256}$, that point moves to $2^{126.7}$. The nullifier term is so much smaller at both points that including it changes neither figure. The final term of the privacy bound does not increase with the attacker's work. With $2^{32}$ notes it equals $2^{-63}$.

The proofs are on paper. The counting lemmas are also proved in Lean. Given the extracted witnesses, so is the part of Theorems 2 and 3 that concerns the ledger, for classical attackers. Each statement that Lean covers names its theorem, and Section I collects them.

So the gain is for bugs that lose binding and keep secrecy, such as a wrong gate that would give an ordinary commitment a second opening. Under a program that leaks its keys, a thief can take every note, though it cannot create value. Everything around the program is still trusted: the few fixed constraints, the syntax check, the code that turns gates into constraints, the proof system with its check of the table, and the hash. A validator that does not store the table makes that check against a *sketch*, a random linear summary of every note that it has seen. It must keep the sketch secret, since a leak would let excess value past it. And while a program cannot call a random oracle, a malicious one could compute a real hash. That is the setting in which [Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118) attack Fiat–Shamir, and our theorems do not cover it.

## What it costs

Our setting is a table of $2^{32}$ notes and a batch of 1,024 payments under P1, each payment having two inputs and two outputs. In the *clear form*, the aggregator posts the wallets' messages unchanged. Each payment then occupies 50 kB by our [calculation](../../code/systems/gray-box-pool-supply/parameters.py), and validators hold a sketch of 7.9 MB. In the *compressed form*, the aggregator swaps the long messages for a single proof about them and posts a smaller part of the folded table. A payment is then an estimated 2.6 kB, while the sketch grows to 252 MB. Our theorems are proved for the clear form, and Section E shows that they transfer. In our prototype, a variant of the design with $2^{26}$ notes, a payment takes [2.64 kB](../../code/systems/gray-box-pool-supply/prototype/sizes.out) and [16 ms](../../code/systems/gray-box-pool-supply/prototype/bench_times.out) of a wallet's time.

A wallet that makes the pass over the table itself can prove alone, in the *lone form*. That takes 317 kB, with the same table and the larger sketch. For comparison, [Tachyon](../../01-tachyon.md), the proposed next protocol for Zcash, needs no session, and we [estimate](../../code/shared/tachyon-sizes) its payments at 0.77 kB merged and 7.0 kB unmerged.

The heavier costs are elsewhere. A wallet sends eight messages per session, uploading 1.1 MB and downloading 4.2 MB. The aggregator reads the whole table, up to 515 GB, in the middle of every session. At 100 payments per second a wallet streams 3 GB per day, and the table fills in 249 days, after which value can only leave in public. Proofs do not merge, and nullifiers are never pruned. A pool that is content to trust a hash in its circuit can prove a Merkle path instead, and then needs no AES, no pass over the table and no such cap.

The design also asks much of its users. An address is a 160-byte secret, and each payer needs its own. The prover holds the spending key, and that one key owns both inputs; the theorems cover neither a separate signing device nor several linked transactions. And a wallet is not quite [stateless](../../goals.md#r39): it numbers its addresses with a counter, and a batch session that is cloned gives the spending key away (Proposition 3). Section H goes through these limits, and Section I has the figures in full.

## A. Oracles and the database lemma

Our soundness proofs all have one shape. We look at the list of oracle queries that have been made, and read out of it whatever the adversary has committed to. We then show that cheating needs a lucky answer somewhere in that list, either a collision or a challenge that falls in a small set. Lemma 1 turns a bound on the luck of one query into a bound on the whole attack. This lemma and Lemmas 6 and 8 have counterparts in [the ledger of feed-forward notes](feed-forward-notes.md).

Logarithms are to base 2, and $`[n]=\{1,\ldots,n\}`$. Digests have $\nu$ bits, 256 at P1 and 384 at P2. Keys, seeds and salts have 256 bits. We use independent random oracles of three kinds, obtained from one by domain separation.

- $H$ returns digests.
- The *challenge oracles* $`X_{crs},X_c,X_{\chi},X_{\rho},X_{\beta},X_{\alpha},X_x`$ return uniform elements of stated finite sets. A challenge with $z$ *grinding bits* has a counter in its input and $z$ more bits in its output, and is *valid* only if those bits are zero. So a valid challenge costs about $2^z$ queries.
- The *wallet oracles* $X_w,X_r,X_s,X_k,X_v$ return keys, randomness and pads. No verifier calls them.

Every input has a type tag and a unique encoding of fixed length, and verifiers reject other lengths. A query of any length counts once, and $Q$ counts all queries, including those of wallets and verifiers.

To read a commitment out of the queries, we follow digests back to their preimages, as one walks down a Merkle tree. A few rules keep that walk well behaved. The *class* of an input to $H$ is its type together with its tweak, which is a tree's name and level or a step number. A *link field* is a place in an input that holds a digest and names the class that the verifier expects there. Classes are ordered, and a link field in an input to $H$ names a lower class, so the walk ends. No input has more than two link fields of one class, so lists of digests enter through binary trees of fixed depth. When one challenge must follow another, the earlier one is hashed as raw data, and nothing links to it.

A *database* $\mathcal{D}$ is a finite set of *entries*, each an input to $H$ or to a challenge oracle, paired with its answer. An input *links* to an entry if one of its link fields names the entry's class and holds its digest. A *collision* is two entries of one class with one digest. In a database without collisions, the *closure* of an input is the set of entries that can be reached from it by links. It is everything that the input commits to.

A *failure event* describes a lucky challenge. It has one or two challenge inputs as its *support*, and is a predicate that reads only these inputs, their answers and their closures. It is false if an input of the support is missing or has an invalid answer, or if a preimage that its definition needs is missing. The database is *bad* if it has a collision or a true failure event, and *good* otherwise. Let $\delta(r)$ be a nondecreasing bound on the probability that a new challenge input, with a uniform answer, makes a good database of $r$ entries bad.

**Lemma 1 (database lemma).** Take a game whose winner is decided by a classical deterministic verifier. Suppose that every database that contains the verifier's pairs of query and answer on a winning output is bad.

(a) A classical adversary wins with probability at most $`\sum_{r<Q}\max(\delta(r),2r2^{-\nu})`$.

(b) A quantum adversary with $q$ sequential queries, the verifier's included, wins with probability at most $6q^2\max(\delta(q),2q2^{-\nu})$.

(c) In a classical run, let $`\mathcal{E}_0`$ be the event that an answer of $H$ equals the digest of an earlier entry of its class, or the content of an earlier link field of its class. Then $`\Pr[\mathcal{E}_0]\le Q^22^{-\nu}`$, and outside $`\mathcal{E}_0`$ the closure of a query never changes after the query is made.

*Proof.* Add a new input with a uniform answer to a database of $r$ entries. Suppose first that it is an input to $H$. Each entry gives the answer at most two values to hit: its digest if it has the same class, and otherwise at most two link fields. Unless the answer is one of these $2r$ values, no collision arises and no closure changes, so no failure event changes. Suppose next that it is a challenge input. Nothing links to it, so the old collisions and true events stay. Hence a good database turns bad with probability at most $\max(\delta(r),2r2^{-\nu})$, and a bad one turns good with probability at most $2r2^{-\nu}$.

For (a), sample the oracles lazily, without repeated queries. The database starts empty and good, and after a win it is bad. For (c), sum $2r2^{-\nu}$ over $`r<Q`$.

For (b) we use [Zhandry](https://eprint.iacr.org/2018/276)'s compressed oracle, which keeps a database of quantum queries in superposition. Pad all inputs to one length and all answers to $n_0$ bits. The lifting lemma of [Chiesa, Manohar and Spooner](https://eprint.iacr.org/2019/834), in the form of Lemma K4c of [our lemmas for quantum queries](../quantum-proofs/quantum-oracle-kit.md#one-query-at-a-time), bounds the probability that the measured database is bad by $6q^2$ times the larger of the two probabilities of turning. That lemma's further term, for a set of bad databases that changes during the run, is zero, since ours is fixed in advance. Let the verifier, which is classical, read all $n_0$ bits of each answer. By Lemma K4e of that page, the database then contains the verifier's pairs except with probability $2q2^{-n_0}$. Neither the game nor the probabilities of turning depend on $n_0$, so we may let it grow. ∎

[The Lean for feed-forward notes](../../lean/systems/feed-forward-notes) contains proofs of parts (a) and (c), in the setting where the oracles share a single set of answers (`database_classical`, `early_bound`, `closure_frozen`). This page's Lean is based on that same query model.

Every challenge is a bit string, with the exception of the query points of Section C, which are obtained by reducing blocks that carry 128 extra bits. With fewer than $2^7$ points in an answer, the effect on $\delta$ is a factor of less than $1+2^{-120}$, and we neglect it.

## B. Programs, addresses, records and nullifiers

We work in a tower of binary fields, so addition is XOR and subtraction is the same as addition:

```math
B=\mathrm{GF}(2^8)\subset F=\mathrm{GF}(2^{16})\subset K=\mathrm{GF}(2^{64})\subset L.
```

A *byte* is an element of $B$, a *cell* is an element of $F$, and a *word* is a 64-bit element of $K$. The witness is made of cells. The field $L$ supplies the proof's challenges, and has $2^{128}$ elements at P1 and $2^{256}$ at P2. The point $\chi$ needs a much larger field $E$, the extension of $K$ of degree $w_e$, which we write as $K^{w_e}$. An address has $w_a$ words and a nullifier has $w_n$. The counts $(w_a,w_e,w_n)$ are $(16,14,4)$ at P1 and $(16,16,7)$ at P2.

To pack cells into words, fix a basis $`\mathsf{b}_1,\ldots,\mathsf{b}_8`$ of $K$ over $B$ and put $`\mathrm{wd}(c)=\sum_jc_j\mathsf{b}_j`$. This maps $F^8$ to $K$, and acts on longer vectors in blocks of eight. It is $F$-linear, and a bijection on $B^8$. A position $`i<2^{40}`$ in the table is read as five bytes, and also as the word $\mathrm{wd}(i,0,0,0)$. Both readings are injective and additive in the bits.

Binary fields have no carries, so amounts go in the exponent. We fix a generator $\gamma$ of $K^{\times}$, of order $2^{64}-1$, and represent the amount $v$ by $V=\gamma^v$. Adding amounts is then multiplying words.

### The syntax check

A *straight-line program* is a list of cells, some of which are named as outputs. Each cell is a declared input, or a *P-gate* $y:=p$, or a *V-gate* $y:=p^{-1}$ with $0^{-1}=0$. Here $p$ is a polynomial over $F$ in earlier cells of the same list. A trusted *emitter* turns a P-gate into the constraint $y=p$, and a V-gate into the two constraints $p^2y=p$ and $py^2=y$.

A *program* $\Pi$ has four such lists. Evaluating their gates in order defines four total functions, which together are the function $G$ above.

| Function | What it derives | AES blocks at P1 |
|-|-|-|
| $G_1:B^{32}\to F^{8w_a}\times F^{32}$ | an address's mask $a_0$ and nullifier key $nk$, from a seed $s$ | 10 |
| $G_2:B^{32}\to F^{8w_e+8}$ | a note commitment's mask, from a key $k$ | 8 |
| $G_3:F^{32}\times B^5\to F^{8w_n}$ | a nullifier's mask, from $nk$ and a position | 2 |
| $G_4:B^{32}\to F^{32}$ | the authorization key $ak$, from the spending key $sk$ | 2 |

A transaction runs lists 1 to 3 once for each of its two inputs, and list 4 once, which makes seven copies. Its witness is laid out in *rows* of cells, and $\Pi$ also says where each cell of the seven copies goes. The program *passes the syntax check*, or is well-formed, if the following hold.

1. It has this form, with the input and output lengths of the table. Each $p$ is given as a list of monomials, and $\Pi$ fits an encoding of fixed length.
2. All cells of the seven copies have distinct places in the *program rectangle*. This is a fixed set of rows and of places in them, the same for all allowed parameters, and it holds no other cell.
3. In each copy, every monomial of a P-gate reads cells of one row, and all cells of a V-gate, $y$ included, lie in one row.
4. The emitted constraints have degree at most 17.

The last two conditions serve the proof system of Section C, which needs each constraint to be a sum of low-degree polynomials that read one row each.

**Lemma 2 (determinism).** In every assignment over $F$ that satisfies the emitted constraints of list $j$, the outputs are $G_j$ of the inputs. The constraints $x'=x^{16}$ and $(x')^{16}=x$, which we call the *byte check*, hold for some $x'$ exactly if $x\in B$.

*Proof.* At a V-gate, if $p\ne 0$ then $p^2y=p$ gives $py=1$, and if $p=0$ then $py^2=y$ gives $y=0$. So every gate fixes its cell, and we induct along the list. The byte check says that $x^{256}=x$. ∎

We prove this lemma in [Lean](../../lean/systems/gray-box-pool-supply) for one list of gates, leaving out the placement in rows (`determinism`, `byte_check`). The same files show that evaluating the gates satisfies the constraints (`run_sat`).

So a wrong constant, S-box, round count or wire inside a well-formed $\Pi$ gives another function, and never a choice of outputs. The outputs need not even be bytes. What we will count are the keys $s$, $k$ and $ak$, and the byte check holds each to $2^{256}$ values.

The honest choice is *the AES program*. There $G_1$, $G_2$ and $G_4$ are AES-256 in counter mode, keyed by their input and cut to length, and $G_3(nk,i)$ encrypts the blocks $(i,0),(i,1),\ldots$ under $nk$. All outputs are bytes. An S-box has two cells, $y=x^{-1}$ and $y^{16}$. Every conjugate $y^{2^j}$ has degree at most 8 in these two, and so has the input $x$ of a later S-box. Its constraint $x^2y=x$ therefore has degree 17.

### Addresses

A label $lb$ names the network, the instance of the ledger, the profile and the fixed code, but not the batch sizes or shapes of Section C. Two ledgers must have different labels. The ledger starts from a well-formed program $\Pi$, and derives from it a matrix and a digest of the setup:

```math
\mathsf{R}=X_{crs}(lb,\Pi)\in B^{8w_a\times 64},\qquad\theta_0=H(lb,\Pi,\mathsf{R}).
```

Like Naor's string $r$, the matrix comes after the program. Outside $`\mathcal{E}_0`$, different setups have different $\theta_0$. For $(s,ak)\in B^{32}\times B^{32}$ and $(a_0,nk)=G_1(s)$, put

```math
a(s,ak)=\mathrm{wd}\big(a_0+\mathsf{R}\,(nk,ak)\big)\in K^{w_a}.
```

Apart from $ak$, this is Naor's commitment in the form that [Baum et al.](https://eprint.iacr.org/2026/164) use for the leaves of FAEST's trees, and prove binding in their Lemma 26. The string $a$ has 1,024 bits, and there are only about $2^{767}$ ways to try for a collision.

**Lemma 3 (address).** Fix $lb$ and $\Pi$. Except with probability $\varepsilon_A=2^{767.1-64w_a}$ over $\mathsf{R}$, any two pairs $(s,ak)$ with the same $a$ have the same $(nk,ak)$.

*Proof.* Fix the set $`\{s,s'\}`$ and the sum $ak+ak'\in B^{32}$, in one of at most $(2^{511}+2^{255})2^{256}$ ways. Suppose that $\Delta=(nk+nk',ak+ak')\in F^{64}$ has $\Delta_j\ne 0$. Then $\mathrm{wd}(\mathsf{R}\Delta)$ is $\Delta_j$ times the uniform vector $\mathrm{wd}(\text{column }j)$, plus terms in the other columns. It equals $`\mathrm{wd}(a_0+a'_0)`$ with probability $|K|^{-w_a}$. ∎

Lean proves this lemma as `bad_a_density`, with each column of $\mathsf{R}$ packed into words.

Account number $acc$ of a seed has $(sk,vs,rk)=X_w(seed,\theta_0,acc)$. These are a spending key, a viewing seed and a key for randomness, and the authorization key is $ak=G_4(sk)$. An account with $ak\notin B^{32}$ is not used. Address number $j$ has $(s,ck)=X_s(\theta_0,vs,ak,j)$, so whoever holds $(vs,ak)$ can make addresses. The full address is the 160-byte pair $(a,ck)$, where $ck$ is a key that payer and payee share. It is a secret. It goes once to one payer over a private authenticated channel, and is then reused without limit.

Both $\theta_0$ and $ak$ enter these derivations for a reason. One pair $(s,ak)$ used under two matrices would give $a+a'=\mathrm{wd}((\mathsf{R}+\mathsf{R}')(nk,ak))$, a linear system that a payer can solve for the keys. One $s$ used under two values of $ak$ would give a sum $a+a'$ that is common to all the addresses, and so links them. A wallet refuses any $\theta_0$ that it has not been set up to use.

### Records

For a value $V\in K$ and an address $a\in K^{w_a}$, pack both into two elements of $E$. Let $`m_1=(V,a_1,\ldots,a_{w_e-1})`$, and let $m_2$ hold the remaining words of $a$, followed by zeros. For a mask $`M=(M_0,M_{+})\in K\times E`$ and a challenge $\chi\in E$, the *note commitment* is

```math
y(M,V,a,\chi)=(M_0+V,\ M_{+}+\chi m_1+\chi^2m_2).
```

It has 120 bytes at P1. Its second part is a masked one-time MAC whose key $\chi$ is drawn after the message is committed, as in the work of [Frigo and shelat](https://eprint.iacr.org/2024/2010). One $\chi$ serves a whole batch, and the table's *record* of a note holds $\chi$ and $y$. An *opening* of $(\chi,y)$ is a tuple $(s,ak,k,V)$ with $s,ak,k\in B^{32}$, $V\in K$ and

```math
y=y(\mathrm{wd}\,G_2(k),V,a(s,ak),\chi).
```

In the next lemma, and throughout, double primes mark what a payer commits to.

**Lemma 4 (note commitment).** Fix $\Pi$, $\mathsf{R}$ and any $(M'',V'',a'')$. Except with probability $2^{769}/|E|$ over $\chi$, every opening of $(\chi,y(M'',V'',a'',\chi))$ has $V=V''$ and $a(s,ak)=a''$.

*Proof.* Fix one of the $2^{768}$ triples $(s,ak,k)$. The first word of $y$ does not depend on $\chi$, so it fixes $V$. If $(V,a)\ne(V'',a'')$, then the packed pairs differ, and $\chi$ is a root of a nonconstant polynomial of degree at most 2 over $E$. ∎

Lean proves this lemma as `bad_r_density`.

The payer's mask $M''$ is arbitrary here, so nothing about $G$ has to be proved when a note is created. A payer that commits to junk only burns its own value.

An honest payer makes output $o$ of a transaction with salt $\sigma$ as follows. For an amount $`v<2^{52}`$ it puts

```math
ct=v\oplus X_v(ck,\sigma,o),\qquad k=X_k(ck,\sigma,o,v),\qquad M=\mathrm{wd}\,G_2(k),\qquad V=\gamma^v,
```

where the ciphertext $ct$ has 7 bytes. The payee *credits* $(\sigma,o,ct,\chi,y)$ if $\chi\ne 0$, the decrypted $v$ is below $2^{52}$, and $y$ is the commitment computed from it. The amount must enter $k$. Otherwise an attacker could test a guess of $V$, by altering $ct$, adding the matching $(\Delta,\chi\Delta)$ to $y$ and seeing whether the payee credits the result.

A wallet computes $ak$, its addresses, its nullifiers and the final check before crediting by evaluating $\Pi$, and not by calling its own AES. Otherwise a payer could search for a key on which the two differ, and pay with a record that is credited but has no opening.

### Nullifiers

Let $\eta(\chi)\in K^{w_n}$ be the first $w_n$ words of $\chi$. The record at position $i\ge 1$ has the nullifier

```math
\mathrm{wd}\,G_3(nk,i)+i\,\eta(\chi).
```

Making a nullifier depend on its note's position follows Zcash's Sapling. The second term is needed here because $G_3$ is untrusted: a wrong $G_3$ might give two notes one nullifier, and spending either would make the other worthless.

When a transaction has fewer than two notes to spend, it is padded with *dummy* inputs, and these show nullifiers as well. To prevent a dummy from being aimed at another party's note, its nullifier carries an extra term $\eta'$, a challenge of the session that shows it. Thus, until these challenges are drawn, any nullifier that could arise is a constant plus a random term. Such a nullifier is termed an *item*. The items are counted in Theorem 3.

**Lemma 5 (nullifier items).** Let $(\eta,\eta')$ be uniform in $K^{w_n}\times K^{w_n}$. A *record item* has the value $c+i\eta$, with fixed $c$ and $i\ne 0$, and a *dummy item* has the value $c+\eta'$. An item equals a fixed value with probability $|K|^{-w_n}$. Two record items with $i\ne i'$ are equal with that same probability, and so are a record item and a dummy item.

*Proof.* Each equation either has the form $\lambda\eta=c'$ with $\lambda\in K^{\times}$, or fixes $\eta'$. ∎

Lean proves this lemma as `nf_unif` and `nf_same`.

## C. The ledger, the relation and the session

### Looking a note up by folding

The ledger appends records at positions $1,2,\ldots$ below $2^{40}$. The record at $i$ is $T_i=(1,\chi,y)\in K^{2w_e+2}$, where the leading 1 tells it apart from padding. A session works against a *prefix* of the table, and spends only notes that lie in it. A prefix ends with a block, and is given by that block's height $ht$, its last position $R'$, and the root $rt$ of a tree of depth 40 over its records. The session pads it to a length $R>R'$, with $T_0=0$ and $T_i=0$ for $i>R'$.

A spender has committed to an index $i$ and a record $\hat{T}$, and must show that $\hat{T}=T_i$ while hiding both. A first challenge $\rho_0\in L^{2w_e+2}$ reduces each record to one element, $F_0[i]=\langle\rho_0,T_i\rangle$. The claim becomes $\phi_0=F_0[i]$, where $\phi_0=\langle\rho_0,\hat{T}\rangle$.

Now picture the elements in pairs, with a line drawn through each pair. Evaluating every line at a random point gives a table of half the length. Before that point is drawn, the spender sends the slope of its own line, under a one-time pad to which it has committed. From $\phi_0$ and the slope, the constraints compute what the spender's element of the shorter table should be. If $\phi_0$ was wrong, the spender has described a different line, which meets the true one at one point at most. So a false claim almost surely stays false as the table shrinks.

The real folds use larger groups, and polynomials in place of lines. A *shape* is a tuple $(A_1,\ldots,A_J,D_e)$, with powers of two $A_l$ and $R=2^{D_e}\prod_lA_l\le 2^{40}$. For $2^{32}$ notes we fold by 32, 32 and 16, which leaves $2^{18}$ elements. The bits of an index are cut, from below, into groups of $\log_2A_l$ bits and top bits $`e\in\{0,1\}^{D_e}`$. A fixed $`\mathbb{F}_2`$-linear bijection maps group $l$ to a *digit* $j_l$ in a subspace $U_l\subset F$, and $i_l$ is the index with its first $l$ groups dropped. Let $`p_{l,x}`$ be the polynomial of degree below $A_l$ that takes, at $j\in U_l$, the value of $`F_{l-1}`$ at the index with low digit $j$ and rest $x$. A challenge $\rho_l\in L$ gives the next table, $`F_l[x]=p_{l,x}(\rho_l)`$.

In place of the slope the spender sends a padded quotient $`\mathsf{q}_l`$, and the constraints carry its claim forward:

```math
\mathsf{q}_l=\frac{p_{l,i_l}+p_{l,i_l}(j_l)}{X+j_l},\qquad\phi_l=\phi_{l-1}+(\rho_l+j_l)\,\mathsf{q}_l(\rho_l).
```

The last claim is $`\phi_J=\tilde{F}_J(e)`$, where $`\tilde{F}_J`$ is the multilinear extension of the last table. That is a single constraint of degree $D_e$ in the top bits, with public coefficients. But someone has to compute $F_J$ once the challenges are known, and this is the pass over the whole table.

### Parameters and statement

Consensus fixes a finite list of allowed parameter sets, and verifiers and wallets refuse all others. A set gives the batch size $n$ (as the depth of the trees over the batch), the shape, the proof's dimensions $m,\ell,\tau,t,N$ defined below, the numbers of grinding bits, and a flag *exit*. An *exit set* creates no notes, and lets value out when the table is full. Section I gives the rule that each set obeys. We write $`R_{\mathrm{max}}`$ for the largest allowed $R$, and it must be allowed with $n=1$, both with and without the flag. Consensus also fixes a positive minimum fee, and two windows after which a prefix expires, of $R_w$ records and of $H_w$ blocks.

A transaction fills one *slot* of a batch, and we call it by that name. It has two inputs, two outputs and *one holder*, meaning that one spending key owns both inputs. The batch has a digest $\theta$, and the slot's statement has a digest $d$:

```math
\theta=H(\theta_0,\text{parameters},\text{shape},ht,R',rt,\text{payee of fees}),\qquad d=H(\sigma,\theta,net,ct_1,ct_2,msg).
```

Here $\sigma$ is a salt. The integer $net$, with $`|net|<2^{53}`$, is the value that leaves the pool: the public exit plus the fee, less the public deposit. The string $msg$ holds these three amounts and the destinations.

### The relation

A word is held in four cells and an element of $L$ in $[L:F]$ cells, through fixed bases over $F$ whose first element is 1. The witness of a slot holds the following.

- Once: $sk$, and a copy of list 4 on it, whose output cells are $ak$.
- For each input: $s$ and $k$; the words of $\hat{\chi}$ and $V$; exactly $\log_2R$ index bits; a bit $\mathsf{d}$ that marks a dummy; $\sum_l(A_l-1)$ pads in $L$; and copies of lists 1, 2 and 3 on $s$, $k$ and $(nk,i)$.
- For each output: free words $M''$ and $a''$, 52 bits $b_j$ for the amount, and four partial products, the last of which is $V''$.

The bytes of $i$ are linear forms in the index bits, and the bits of $i$ above $\log_2R$ are the constant 0. This matters, since a bit that the nullifier reads and the lookup does not would allow a double spend (Proposition 2). The input cells of list 3 are copies of these bytes and of the cells of $nk$.

The constraints depend on the challenges $\chi,\eta',\rho_l$ and on the wallet's messages, which are its nullifiers $nf$, its note commitments $y_o$ and its fold messages. For each input, put $\hat{T}=(1,\hat{\chi},y(M,V,a,\hat{\chi}))$, where $M$ and $a$ are the linear expressions of Section B in the outputs of the lists. Let $`\mathsf{q}_l`$ be the polynomial of degree below $A_l-1$ whose coefficients are the fold message plus the pads, and define $\phi_0,\ldots,\phi_J$ from these as above. There are four groups of constraints.

1. *The program.* The emitted constraints of the seven copies, the byte checks on $s$, $k$, $sk$ and $ak$, and $x^2=x$ for every bit.
2. *Each input.* It is in the table or is a dummy, $`(1+\mathsf{d})(\phi_J+\tilde{F}_J(e))=0`$. A dummy is worth nothing, $\mathsf{d}(V+1)=0$. And $`nf=\mathrm{wd}\,G_3+i\,\eta(\hat{\chi})+\mathsf{d}\,\eta'`$, where $G_3$ stands for the output cells of list 3.
3. *Each output.* Its amount is in range, $`V''=\prod_{j<52}(1+b_j(\gamma^{2^j}+1))`$, in four steps of 13 factors. And $y_o=y(M'',V'',a'',\chi)$.
4. *Balance.* $`V_1V_2=V''_1V''_2\gamma^{net}`$. In an exit set also $`V''_1=V''_2=1`$, and the wallet sets $M''$, $a''$, the bits and $ct$ to zero.

Only $\Pi$ is untrusted. Groups 2 to 4, the checks on bytes and bits, the copying of cells and the emitter are the *fixed code*. For a dummy input a wallet takes any $s$, $k$ and $i\ne 0$, a uniform $\hat{\chi}$, and $V=1$, so the dummy's nullifier is uniform for every program.

### Encoding the witness

The proof follows Ligero, by [Ames, Hazay, Ishai and Venkitasubramaniam](https://eprint.iacr.org/2022/1608), and the arguments of [Feneuil and Rivain](https://eprint.iacr.org/2023/1573), including [SmallWood](https://eprint.iacr.org/2025/1085). The wallet encodes each row of its witness as a Reed–Solomon codeword and commits to the columns. It then threads one polynomial $W(Z)$, whose values are rows, through all its rows. The constraints become one polynomial identity in $Z$, which is tested at a random point $\alpha$, and a few opened columns tie $W(\alpha)$ to the commitment.

The cells are placed in $m$ rows. Each constraint $c$ is written as $`\sum_{l\in[m]}\Gamma_{c,l}(\text{row }l)=0`$, with polynomials $`\Gamma_{c,l}`$ over $L$ of degree at most $D=\max(17,D_e+1)$. For this, equations in $E$ are cut into words, and a cell that two rows need is copied under a linear constraint.

Fix a basis of $F[X]$ with one polynomial of each degree. Row $l$ is the coefficient vector of a polynomial $f_l\in F[X]$ of degree below $\ell$. First come $t+1$ uniform *blinding coefficients*, then the cells, and then $D+1$ *masks* in $L$. The linear form $\omega_j$, for $0\le j\le D$, assembles mask $j$ from its cells. No $`\Gamma_{c,l}`$ reads a blinding coefficient or one of these masks, and unused cells are set by a fixed rule.

The wallet draws two more polynomials, to hide the combinations of rows that it will send. One is a uniform $g\in L[X]$ of degree below $\ell$, whose coordinates over $K$ we call $`f_{m+1},\ldots,f_r`$, with $r=m+[L:K]$. The other is a uniform $f_0\in K[X]$ of degree below $\ell+\tau$, where $\tau\ge 1$.

Fix distinct *interpolation points* $\xi_0,\ldots,\xi_m\in F$. Let $\Lambda_0,\ldots,\Lambda_m$ be the Lagrange basis on all of them, and $\lambda_1,\ldots,\lambda_m$ the Lagrange basis on $\xi_1,\ldots,\xi_m$. Put

```math
W(Z)=\Lambda_0(Z)g+\sum_{l=1}^m\Lambda_l(Z)f_l,\quad\Phi(Y,Z)=\sum_l\lambda_l(Z)\sum_c\beta_c\Gamma_{c,l}(Y),\quad\Omega(Y,Z)=\sum_{j=0}^DZ^{jm}\omega_j(Y).
```

The weights $\beta_c$ are distinct monomials of degree 1 or 2 in independent challenges from $L$. Since $W(\xi_l)=f_l$ for $l\ge 1$, summing $\Phi(W(Z),Z)$ over $\xi_1,\ldots,\xi_m$ gives a random combination of all the constraints, which should be zero. The term $\Omega$ will hide this polynomial without changing that sum, since the masks are uniform subject to $`\sum_{l\ge 1}\Omega(f_l,\xi_l)=0`$.

The codewords are evaluations on a domain $\mathcal{X}\subset F$ of $N$ points, which is divided into $t$ equal *strata*. The *column* at $x$ is $(f_1(x),\ldots,f_m(x),g(x),f_0(x))$, and its *leaf* is $H(x,d,\text{column})$, with $d$ as raw data. A leaf has no salt. The column's own randomness serves, and for that we require $16m\ge 272$.

### The session

A session has $n$ slots. In each round the aggregator collects the wallets' messages and derives one challenge for all of them from a *state*. Each state hashes the previous state, the previous challenges and counters, and the root of a tree over the digests of the slots' messages. Every link field must name one class, so a state also holds the depths of the trees whose roots it hashes, and a node of the tree over the points in step 1 holds $\log_2n$.

A wallet answers each round once, in order, and does not check where its challenges came from. It checks only their types and lengths, that $\chi\ne 0$, that $\alpha$ is not an interpolation point, and that at most $t$ points of $\mathcal{X}$ are asked for.

1. *Commit.* The wallet sends its statement and its $N$ leaf digests. The root $R_0$ is that of a tree over the points of $\mathcal{X}$, with a tree over the slots at each point, so that the slots share their paths. The first state $st_1$ hashes $\theta$, the root over the slots' digests $d$, and $R_0$. The challenge is a list of *multipliers* $c_1,\ldots,c_r\in K[X]$, of degree at most $\tau$.
2. *Combine the rows.* The wallet sends $`\mathsf{z}=f_0+\sum_{l=1}^rc_lf_l`$, which will single out one witness. Only now comes the *record challenge* $`(\chi,\eta',\rho_0)=X_{\chi}(st_2,ctr)`$. It has $`z_{\chi}`$ grinding bits, and is invalid if $\chi=0$.
3. *Publish and fold.* The wallet sends $nf_1,nf_2,y_1,y_2$, together with the first of its $J$ fold messages. Message $l$ holds, for each input, the pads plus the coefficients of the quotient $`\mathsf{q}_l`$, or the pads alone for a dummy. It is followed by the challenge $\rho_l$, with $z_l$ grinding bits.
4. *Combine the constraints.* The challenge $\beta$ is hashed after $\rho_J$, with $`z_{\beta}`$ grinding bits. The wallet obtains the authentic $F_J$ and sends $P(Z)=\Phi(W(Z),Z)+\Omega(W(Z),Z)$, of degree at most $(D+1)m$.
5. *Evaluate.* The challenge $\alpha\in L$ has $`z_{\alpha}`$ grinding bits, and is invalid at an interpolation point. The wallet sends $u=W(\alpha)$.
6. *Open.* The challenge is one *query point* in each stratum, with $z_x$ grinding bits. The wallet *opens*, by sending those $t$ columns.

That makes $J+5$ messages. All the randomness of a session (the salt, dummies, pads, blinding coefficients, masks, $g$ and $f_0$) is read from $X_r(rk,view,\mathsf{n})$. Here $\mathsf{n}$ is a fresh 256-bit nonce, and $view$ lists the preimage of $\theta$, then $net$ and $msg$, each input (a dummy, or $j,i,k,v$) and each output $(a,ck,v)$.

What a wallet holds during a running session is as sensitive as the spending key, because two answers to step 2 can reveal a row of the witness (Proposition 3). It lives in memory only, and is never copied or resumed. After an abort the wallet starts again with a new nonce.

In the lone form $n=1$. The wallet computes all the challenges itself, with the least valid counters, and the transaction is non-interactive.

### The verifier in the clear form

A *posting* names any set of a batch's slots, and gives their messages with the sibling digests of the others. The verifier rebuilds $\theta$ from the ledger's $\theta_0$ and a prefix of the ledger, and then each $d$, every state and every challenge. It checks lengths, ranges, the validity of the challenges, and the leaves under $R_0$. It needs the true $F_J$, and Lemma 8 will show how a validator can check a posted one without holding the table, by a secret sketch of it, at an added error of $2^{-128}$ per check at P1. Then it makes four algebraic checks on each slot, of which the last two are the *column equations*:

- the *zero-sum check*, $`\sum_{l\ge 1}P(\xi_l)=0`$;
- the *check at* $\alpha$, $P(\alpha)=\Phi(u,\alpha)+\Omega(u,\alpha)$;
- on each opened column, the *multiplier equation* $\mathsf{z}=f_0+\sum_lc_lf_l$;
- on each opened column, the *interpolation equation* $u=W(\alpha)$.

The ledger adds rules of its own. Nullifiers must be distinct and unused. By the rule of *expiry*, all new positions must be at most $R'+R_w$, and the height at most $ht+H_w$. By the *cap*, all new positions must be below $`R_{\mathrm{max}}`$, and an exit set is accepted only if $`R'+R_w\ge R_{\mathrm{max}}`$. The exit, fee and deposit parsed from $msg$ must be nonnegative and give $net$, and the fee must reach the minimum.

On accepting, the verifier stores the nullifiers. Unless the set is an exit set, it appends each record $(1,\chi,y_o)$, with the side data $(\sigma,o,ct_o)$. Nothing else appends records. It subtracts $net$ from the integer $pool$, which starts at 0, and moves exactly the stated amounts in the chain's transparent pool, whose public coins are issued by coinbase. A deposit needs an authorization for those coins that covers $(d,\chi,nf,y)$ and is accepted once, which our games do not model.

**Proposition 1 (completeness, every program).** Let $\Pi$ be well-formed and $G_4(sk)\in B^{32}$. Let each real input be a record of the prefix that an address of the account credits, and each dummy be made as above. Let each output be made as in Section B, with an amount below $2^{52}$, except in an exit set, where both are set to zero. And let the amounts of the real inputs sum to those of the outputs plus $net$. Then all constraints hold for any challenges, and the four algebraic checks pass.

*Proof.* Evaluating the gates satisfies the emitted constraints. Crediting gives $\hat{T}=T_i$, so $\phi_0=F_0[i]$. Then $`\phi_l=p_{l,i_l}(\rho_l)=F_l[i_l]`$ for each $l$ in turn, and $`F_J[i_J]=\tilde{F}_J(e)`$. In the range product, the factor for $b_j$ is $\gamma^{b_j2^j}$. Since $W(\xi_l)=f_l$, the sum of the $P(\xi_l)$ is $\sum_c\beta_c\cdot 0$ plus the sum of the masks' terms, which is zero. The other three checks hold by construction. ∎

## D. Extraction

A cheating wallet may commit to anything. Its columns give us only arbitrary functions $`\mathsf{w}_0,\ldots,\mathsf{w}_r`$ on a part of $\mathcal{X}$, which in the language of codes are *received words*. We need to turn them into a witness. It should be a single witness, and it should be fixed before the record challenge, because Lemmas 4 and 5 speak only of values that were chosen before $\chi$.

That is the job of step 2. The answer $\mathsf{z}$ picks out the points at which it agrees with the columns, and we decode on those points alone. Ligero would use scalar multipliers. With polynomials of degree $\tau$, a set of points on which the rows are not fractions of low degree passes with probability at most $|K|^{-(\tau+1)}$. The proof finds, inside any large set of this kind, just $\ell+2\tau+1$ points that are as unlikely to pass, and sets of that size are few enough for a union bound. So very little agreement suffices: $\ell+3\tau$ points, which is 1,799 of 32,751 at P1 for $2^{32}$ notes. The price is the denominators. The next lemma is the form that we need of Theorem 1 of [testing Reed–Solomon rows with polynomial multipliers](../short-proofs/reed-solomon-polynomial-multipliers.md).

**Lemma 6 (polynomial-multiplier test).** Fix functions $`\mathsf{w}_0,\ldots,\mathsf{w}_r`$ from a subset of $\mathcal{X}$ to $K$. Except with probability

```math
\varepsilon_{pin}=\binom{N}{\ell+2\tau+1}|K|^{-(\tau+1)}
```

over the multipliers $c$, the following holds for every $\mathsf{z}$ of degree below $\ell+\tau$ whose *fit set* $`S=\{x:\mathsf{z}=\mathsf{w}_0+\sum_lc_l\mathsf{w}_l\text{ at }x\}`$ has more than $\ell+2\tau$ points. For every $\mu\in L^r$, put $`\mathsf{w}_{\mu}=\sum_l\mu_l\mathsf{w}_l`$. Then there are polynomials over $L$, $\mathsf{a}\ne 0$ of degree at most $\tau$ and $\mathsf{h}$ of degree below $\ell+\tau$, with $`\mathsf{a}\cdot\mathsf{w}_{\mu}=\mathsf{h}`$ on $S$.

*Proof.* For a set of points $S'$, let $\mathcal{V}(S')$ be the space of multipliers $c'$ for which $`\sum_lc'_l\mathsf{w}_l`$ is a polynomial of degree below $\ell+\tau$ on $S'$. We show that a large codimension of $\mathcal{V}(S)$ is unlikely, and that a small one gives the fractions.

Suppose that $\mathcal{V}(S)$ has codimension above $\tau$. Start with a set $S'$ of $\ell+\tau$ points of $S$, where the codimension is 0. While it is at most $\tau$, some $c'\in\mathcal{V}(S')$ lies outside $\mathcal{V}(S)$. The polynomial of this $c'$ is fixed by the first points and fails at some point of $S$, and adding that point raises the codimension. After at most $\tau+1$ steps it exceeds $\tau$, and we pad $S'$ inside $S$ to $\ell+2\tau+1$ points. The $c$ that admit any $\mathsf{z}$ on $S'$, if there are some, form a coset of $\mathcal{V}(S')$, which has probability at most $|K|^{-(\tau+1)}$. A union bound over $S'$ gives $`\varepsilon_{pin}`$.

Now let the codimension be at most $\tau$, which remains so over $L$. The map $`\mathsf{a}\mapsto(\mu_l\mathsf{a})_l`$ modulo $\mathcal{V}(S)$ starts from a space of dimension $\tau+1$, so its kernel has a nonzero element. ∎

The Lean proof obtains this lemma as the case of `basic_uniform_direct`, in [the proofs for that page](../../lean/short-proofs/reed-solomon-polynomial-multipliers), where the rows take values in $K$ and the threshold is $\ell+2\tau+1$.

Step 5 removes the denominators. If the fraction for some row is not a polynomial of degree below $\ell$, then the fraction for $W(\alpha)$ is such a polynomial for at most $m$ values of $\alpha$. At all the others the wallet has no good $u$ to send.

Let $`\mathsf{w}_1,\ldots,\mathsf{w}_m`$ take values in $F$. For $l\in[m]$ let $`\mathsf{e}_l\in L^r`$ be the unit vector, and let $`\mathsf{e}_0\in L^r`$ be the vector that assembles the received word of $g$ from its coordinates over $K$. Then $`\mu(\alpha)=\sum_{l=0}^m\Lambda_l(\alpha)\mathsf{e}_l`$ is the combination that should give $W(\alpha)$. Say that a polynomial $u$ of degree below $\ell$ *fits* $\mu$ if $`u=\mathsf{w}_{\mu}`$ on at least $\ell+\tau$ points of $S$.

**Lemma 7 (interpolation).** Let $|S|\ge\ell+3\tau$, and let the conclusion of Lemma 6 hold for $S$. Either at most $m$ values of $\alpha$ have a $u$ that fits $\mu(\alpha)$, or there are $`g^{*}\in L[X]`$ and $`f_1^{*},\ldots,f_m^{*}\in F[X]`$ of degree below $\ell$, fixed by the received words and $S$, with two properties. Every $u$ that fits $\mu(\alpha)$ equals $`W^{*}(\alpha)`$, where $`W^{*}`$ is built from these polynomials as $W$ is. And all $m+1$ of them equal their received words on one subset $S'$ that misses at most $\tau$ points of $S$.

*Proof.* Put $\psi(\mu)=\mathsf{h}/\mathsf{a}$, for a pair given by Lemma 6. Let $\mu''=\mu+\kappa\mu'$, and choose any pairs for the three vectors. Then $`\mathsf{a}'\mathsf{a}''\mathsf{h}+\kappa\,\mathsf{a}\mathsf{a}''\mathsf{h}'+\mathsf{a}\mathsf{a}'\mathsf{h}''`$ has degree below $\ell+3\tau$ and vanishes on $S$, so it is zero. Hence $\psi$ is well defined (take $\kappa=0$) and $L$-linear, and

```math
\mathcal{G}=\{\mu:\psi(\mu)\text{ is a polynomial of degree below }\ell\}
```

is a subspace. If $u$ fits $\mu$, then $\mathsf{a}u+\mathsf{h}$ has $\ell+\tau$ roots and so is zero, which gives $u=\psi(\mu)$ and $\mu\in\mathcal{G}$.

If some $`\mathsf{e}_l`$ lies outside $\mathcal{G}$, take a linear form that vanishes on $\mathcal{G}$ but not at $`\mathsf{e}_l`$. On $\mu(Z)$ it is a nonzero polynomial of degree at most $m$. So $\mu(\alpha)\in\mathcal{G}$ for at most $m$ values of $\alpha$, which is the first case. Otherwise put $`f_l^{*}=\psi(\mathsf{e}_l)`$ and $`g^{*}=\psi(\mathsf{e}_0)`$, and the first property follows by linearity.

For the second, let $\epsilon(x)\in L^{m+1}$ list the differences at $x$ between the received words and these polynomials. Since $`|S|<|L|`$, some $\kappa\in L^{m+1}$ has $\langle\kappa,\epsilon(x)\rangle\ne 0$ at every $x\in S$ where $\epsilon(x)\ne 0$. The pair for $`\mu=\sum_l\kappa_l\mathsf{e}_l`$ gives $\mathsf{a}(x)\langle\kappa,\epsilon(x)\rangle=0$ on $S$, so $\epsilon$ is nonzero only at the at most $\tau$ roots of $\mathsf{a}$. Finally, each $`f_l^{*}`$ takes values in $F$ at $\ell$ points of $F$, so it lies in $F[X]$. ∎

The Lean proof of this lemma comes in three parts: the two cases together with the first property (`alpha_step`), the common set $S'$ (`common_set`), and the coefficients in $F$ (`rational`).

### From the database to a witness

The closure of $st_1$ gives $\Pi$, $\mathsf{R}$ and the table. It also gives the received words of each slot $h$, on those points $x$ whose leaf has a preimage with this $x$ and the slot's digest $d_h$. The closure of $st_2$ gives the slot's fit set $S_h$. We say that its witness $`f^{*}`$ *exists* if $|S_h|\ge\ell+3\tau$, the conclusion of Lemma 6 holds for $S_h$, and every $`\mathsf{e}_l`$ lies in the subspace $\mathcal{G}$ of the last proof. So the closure of $st_2$ defines at most one witness per slot, and starred symbols are read from it.

The slot is *formed* if $`f^{*}`$ exists and satisfies constraint group 1, the constraints that copy cells, and the steps of the range products. None of these reads a challenge.

Each kind of challenge now gets a failure event, which says how that challenge could let a cheat through.

0. At $`X_{crs}`$: the conclusion of Lemma 3 fails.
1. At $X_c$: the conclusion of Lemma 6 fails for some slot.
2. At $`X_{\chi}`$: in a formed slot, the conclusion of Lemma 4 fails for an output, or the first input with $`\mathsf{d}^{*}=0`$ and $`\hat{T}^{*}\ne T_{i^{*}}`$ has $`\langle\rho_0,\hat{T}^{*}+T_{i^{*}}\rangle=0`$.
3. At $`X_{\rho}`$, for fold $l$: in a formed slot, the first input with $`\mathsf{d}^{*}=0`$ and $`\phi_{l-1}\ne F_{l-1}[i_{l-1}^{*}]`$ has $`\phi_l=F_l[i_l^{*}]`$. The polynomials $`\phi_{l-1}+(X+j_l)\mathsf{q}_l`$ and $`p_{l,i_l}`$ have degree below $A_l$ and differ at $j_l$, so this happens for at most $A_l-1$ values of $\rho_l$.
4. At $`X_{\beta}`$: some $`f^{*}`$ violates a constraint, and yet $`\sum_{l\ge 1}(\Phi+\Omega)(f_l^{*},\xi_l)=0`$. This sum has degree at most 2 in the challenges. The violated constraint gives it a nonconstant monomial, and the masks affect only its constant term.
5. At $`X_{\alpha}`$: some slot has $|S_h|\ge\ell+3\tau$ and the conclusion of Lemma 6, and one of two things happens. Either $`f^{*}`$ does not exist and $\mu(\alpha)\in\mathcal{G}$, which holds for at most $m$ values. Or $P$ differs from $`(\Phi+\Omega)(W^{*}(Z),Z)`$ and agrees with it at $\alpha$, which holds for at most $(D+1)m$ values.
6. At $X_x$: in some slot, fewer than $\ell+3\tau$ points of $S_h$ satisfy the interpolation equation, and all the query points fall among them. The probability of that is the product of their shares of the $t$ strata, which is at most $((\ell+3\tau)/N)^t$ by the inequality of arithmetic and geometric means.

Each event has one input as its support. The event is false unless that input or its closure shows a label of our profile, a well-formed $\Pi$ and, from event 1 on, an allowed parameter set with the shape and the tree depths that the set fixes. The verifier's own queries always show these. The same rule holds for each input of every later event and exclusion.

An event's *density* is the probability that a fresh answer to that input makes it true. A union over the batch costs a factor $n$, and $z$ grinding bits gain a factor $2^z$. So every density is at most $\varepsilon$, the largest of the following terms over all allowed parameters:

```math
\varepsilon_A,\quad n\varepsilon_{pin},\quad\frac{n}{2^{z_{\chi}}}\Big(\frac{2^{770}}{|E|}+\frac{1}{|L|}\Big),\quad\frac{n(A_l-1)}{2^{z_l}|L|},\quad\frac{2n}{2^{z_{\beta}}|L|},\quad\frac{n(D+1)m}{2^{z_{\alpha}}|L|},
```

```math
\frac{n}{2^{z_x}}\Big(\frac{\ell+3\tau+t}{N}\Big)^t,\quad n\binom{N}{\ell+2\tau}|L|^{1-\tau}.
```

The first seven terms bound events 0 to 6 in order. The first summand of the third, $`n2^{770-z_{\chi}}/|E|`$, is the *record term*. The summand $t$ in the seventh and the whole of the last are for spend authority, in Section G. The parameters of Section I keep $\varepsilon$ to $2^{-128}$ at P1 and $2^{-256}$ at P2.

The density of every event, for one slot and before grinding, is proved in Lean. For events 0 and 1 and the first part of event 2, these are Lemmas 3, 6 and 4. The theorem `lin_dens` covers the second part of event 2, while `beta_event` and `alpha_event` cover events 4 and 5, the latter with the bound $(D+1)m$ on the degree as a hypothesis. Events 3 and 6 are `fold_step` and `strat_equal`, in the Lean for feed-forward notes. Theorem 1 combines these results over the closures of a session, and is proved on paper only.

**Theorem 1 (extraction).** In a good database that contains the verifier's pairs, every accepted slot is formed, has $`u=W^{*}(\alpha)`$, and has a witness $`f^{*}`$ that satisfies all constraints. Each of its inputs with $`\mathsf{d}^{*}=0`$ has $`1\le i^{*}\le R'`$ and $`\hat{T}^{*}=T_{i^{*}}`$.

*Proof.* Every link that the verifier follows is present and unique, and the challenges that are hashed as raw data equal the true answers. We go through the session backwards, and use at each step that a failure event is false.

All query points satisfy both column equations. By event 6, at least $\ell+3\tau$ points of $S_h$ satisfy them, so $u$ fits $\mu(\alpha)$. By events 1 and 5, $`f^{*}`$ exists, $`u=W^{*}(\alpha)`$ and $`P=(\Phi+\Omega)(W^{*}(Z),Z)`$. The zero-sum check and event 4 then give all the constraints, so the slot is formed, and $`\phi_J=F_J[i_J^{*}]`$ for every real input. By event 3 for $l=J,\ldots,1$, every real input has $`\phi_0=F_0[i^{*}]`$, and by event 2 it has $`\hat{T}^{*}=T_{i^{*}}`$. The first word of $`\hat{T}^{*}`$ is 1, so this record is not padding. ∎

## E. Supply, nullifiers and compression

Theorem 1 gives every accepted slot a witness that was fixed before its record challenge. Together with the counting lemmas of Section B, that yields the two guarantees that hold for every program. We prove them for the clear form, and then relieve the validator of two burdens: holding the table, and reading the wallets' long messages.

### Supply

In the *supply game* the adversary writes the program and the whole history of the ledger, and then shows which notes it can open. It is unbounded apart from its oracle queries. It outputs a label $lb$, a well-formed $\Pi$, a sequence of postings that the verifier accepts, and a set of *claims*. A claim is a tuple $(i,s,ak,k,v)$ with $`0\le v<2^{64}-1`$, such that $(s,ak,k,\gamma^v)$ opens the record at position $i$. The nullifiers of the claims must be distinct and unused.

The adversary wins if the claimed values sum to more than $pool$. With no claims, this means that $pool$ is negative. Forks and earlier times are covered, since each is a sequence of postings.

**Theorem 2 (supply).** The adversary wins with probability at most $Q\varepsilon+Q^22^{-\nu}$ classically, and at most $6q^2\max(\varepsilon,2q2^{-\nu})$ with $q$ sequential quantum queries. In a good database that contains the verifier's pairs, every real input and every claim carries the value that was created with its record, and no record is used twice.

*Proof.* Take such a database. By Theorem 1, each record was created by a formed slot, and its note commitment is $`y((M'')^{*},(V'')^{*},(a'')^{*},\chi)`$. Here $`(V'')^{*}=\gamma^{\mathrm{val}}`$, with an amount $`\mathrm{val}<2^{52}`$ that we read from the slot's bits.

By Lemma 2 and Theorem 1, a real input on record $i$ is an opening of that record under the ledger's $\Pi$ and $\mathsf{R}$. Event 2 is false at the challenge that created the record, so $`V^{*}=\gamma^{\mathrm{val}}`$ and $`a^{*}=(a'')^{*}`$. The same holds for a claim, which therefore has $v=\mathrm{val}$.

The input shows the nullifier $`\mathrm{wd}\,G_3(nk^{*},i)+i\,\eta(\chi)`$, because the same index bits fix both the position that is looked up and all 40 bits of $i$. Two uses of the record, as inputs or claims, have one address. By event 0 they have one $nk$, and so one nullifier, and the second use is refused.

A dummy has $`V^{*}=1`$, and in an exit set both outputs have $\mathrm{val}=0$ and no record. The balance constraint says that $\gamma^x=1$, where the integer $x$ is the slot's inputs less its outputs and $net$. Since $`|x|<2^{55}`$ is below the order of $\gamma$, we have $x=0$. So every slot keeps $pool$ equal to the sum of $\mathrm{val}$ over the unspent records. The claims use distinct unspent records, so the adversary loses, and Lemma 1 with $\delta=\varepsilon$ gives the bounds. ∎

The ledger's part has a Lean proof that covers every program. The statement `supply` assumes the witnesses of Theorem 1 and that events 0 and 2 are false, and concludes that the claimed values total at most $pool$. The classical bound is `supply_rom`, which takes the conclusion of Theorem 1 as a hypothesis: outside an event of some probability, a winning run has such witnesses, whose outputs were fixed before their record challenge. It bounds the chance of winning by that probability plus $Q$ times the term for addresses and the largest record term. Lean also shows that the order of the two challenges is needed. A payer that knows $\chi$ before it commits can claim any amount (`early_chi_inflates`), and a program written after $\mathsf{R}$ can let a note be spent twice (`late_program_inflates`).

### Nullifiers

Supply integrity protects the pool, but nullifiers open two ways for an owner to lose value without any theft. Someone without the keys might show a note's nullifier, and so *burn* it. Or a payer might create two notes with one nullifier, so that one of the payments is *worthless*.

Lemma 5 makes any one such coincidence unlikely. But a record's position is not yet known when $\chi$ is drawn, and an attacker who has seen $\chi$ can steer the position by choosing when to post. Expiry leaves it only $R_w$ positions to choose from, so we list the nullifiers for all of them in advance.

For a vector $a''$, let $nk(a'')$ be the nullifier key of the first pair $(s,ak)$ with that address, in a fixed order, if there is one. A record challenge has the following items for each formed slot.

- An output for which $`nk((a''_o)^{*})`$ exists has a record item $`\mathrm{wd}\,G_3(nk((a''_o)^{*}),i)+i\,\eta(\chi)`$ for every $i$ with $`R'<i\le R'+R_w`$. Exit sets have no record items.
- An input has the dummy item $`\mathrm{wd}\,G_3(nk^{*},i^{*})+i^{*}\eta(\hat{\chi}^{*})+\eta'`$.

That makes at most $C=2n(R_w+1)$ items. Since a challenge must be ground, a query yields on average at most $`\bar{C}=C2^{-z_{\chi}}`$ of them. We take $C$ and $\bar{C}$ to be the largest over the allowed parameters, which in Section I are about $2^{31}$ and $2^5$.

*Failure event 7* is that two items have the same value, in one of three ways: they belong to two different record challenges, or they are record items of one challenge with $i\ne i'$, or they are a record item and a dummy item of one challenge. The other coincidences harm no note, since only one record gets position $i$, and dummies are worth nothing.

**Theorem 3 (no burn, no worthless payment, key binding).** Classically, the probability that event 7 arises outside $`\mathcal{E}_0`$ is at most

```math
\varepsilon_{nb}=\frac{Q^2\bar{C}^2+QC\bar{C}}{2|K|^{w_n}}.
```

With $q$ sequential quantum queries, the bound of Theorem 2 covers event 7 as well, once $\varepsilon$ is replaced by $\varepsilon+(q+1)C\bar{C}/|K|^{w_n}$.

Take a database that contains the verifier's pairs, and has no collision and none of the events 0 to 7. Let the record at position $i$ have an opening with keys $(nk,ak)$ and nullifier $nf$. Then no other record that can be opened has the nullifier $nf$. And every accepted input that shows $nf$, at any time, has $`\mathsf{d}^{*}=0`$, $`i^{*}=i`$ and $`(nk^{*},ak^{*})=(nk,ak)`$.

*Proof.* The constants of the items are read from the closure of the challenge's input. Take two queries to $`X_{\chi}`$, and mark the parameters of the later one with primes. The earlier is valid with probability at most $`2^{-z_{\chi}}`$. By Lemma 5, the later is then valid and meets one of its items with probability at most $`2^{-z'_{\chi}}CC'|K|^{-w_n}`$. Summing over the pairs of queries gives the first term, and the at most $C^2/2$ pairs of items inside one challenge give the second. For Lemma 1(b), a new challenge meets at most $q$ old ones.

For the last part, events 2 and 0 give $`nk=nk((a'')^{*})`$, and expiry puts $i$ in the window, so $nf$ is a record item. The nullifier of another record that can be opened is a record item with $i'\ne i$, and so is that of a real input on it. A dummy input shows a dummy item. By event 7, all of these differ from $nf$. So an input that shows $nf$ is real and on record $i$. It has $`a^{*}=(a'')^{*}`$, and Lemma 3 gives the keys. ∎

In Lean, the classical bound is established for any list of parameter sets, each with its own grinding bits, and for any lists of items fixed before their challenge that keep to $C$ and $\bar{C}$ (`nullifier_bound`, `items_card`). The last part is derived from the witnesses of Theorem 1 (`no_burn`), and the theorem `no_burn_rom` combines the two results. Assuming the conclusion of Theorem 1, as is done for supply, the probability that a note is burned or made worthless does not exceed the bound of `supply_rom` plus $`\varepsilon_{nb}`$. Were $\eta'$ known in advance, a dummy input could burn a note (`early_eta_burns`).

Both theorems lean on the program's being a function. And binding by counting has its usual price, which is that hiding can only be computational.

**Proposition 2 (determinism is needed, hiding is computational).** (a) If the constraints allowed two values of $`\mathrm{wd}\,G_3+i\,\eta`$ for one record, through a free cell or an index bit that the lookup does not read, then the record could be spent twice.

(b) In a good database that contains the verifier's pairs, an unbounded observer learns the value, the address, the keys $(nk,ak)$ and the nullifier of every record that can be opened.

*Proof.* (a) Both assignments satisfy all constraints, and they show different nullifiers. (b) Search for any opening. By Lemmas 4 and 3 all openings agree on these data, and $nk$ gives the nullifier. ∎

### Checking the folded table without holding it

A validator needs the true $F_J$. Fortunately $F_J$ is linear in the table. Lay the table out as a matrix $\mathsf{T}$, with one row for each value of the top bits $e$, holding the words of all the records with those top bits. Then $F_J=\mathsf{T}\mathsf{r}$, for a vector $\mathsf{r}$ that depends only on the challenges $\rho_0,\ldots,\rho_J$.

Freivalds' way to check such a product is to multiply it from the left by a random vector $\mathsf{s}$. The *sketch* $\mathsf{s}^T\mathsf{T}$ does not depend on $\mathsf{r}$. So it can be built up as the records stream past, and it serves every batch for as long as it stays secret.

**Lemma 8 (private sketch).** Arrange the table as a matrix $\mathsf{T}$ over $L$. A checker draws a secret uniform vector $\mathsf{s}$, keeps $\mathsf{s}^T\mathsf{T}$ up to date as records are appended, and accepts a claim that $\mathsf{v}=\mathsf{T}\mathsf{r}$ if $\mathsf{s}^T\mathsf{v}=(\mathsf{s}^T\mathsf{T})\mathsf{r}$. True claims pass. Over $q_v$ adaptive claims, of which only the verdicts are shown, a false one passes with probability at most $q_v/|L|$.

*Proof.* Until a false claim passes, the verdicts are the true ones and do not depend on $\mathsf{s}$. In the run with true verdicts, each false claim has a fixed $\mathsf{v}+\mathsf{T}\mathsf{r}\ne 0$, which is orthogonal to $\mathsf{s}$ with probability $1/|L|$. ∎

Lean proves this lemma as `freivalds` and `stream`, in the Lean for feed-forward notes.

So a validator or wallet that has streamed every record once can check a posted $F_J$, which adds $q_v/|L|$ to the bound of each theorem, where $q_v$ counts the checks of all holders. At P1 and $2^{32}$ notes the sketch has 7.9 MB, against 515 GB for the table. Someone must still make the pass that computes $F_J$.

A verifier that needs $`\tilde{F}_J`$ at only one point can make do with a *contraction* of $F_J$. This is the shorter table that is left when the lowest few variables are fixed at that point's coordinates. It too has the form $\mathsf{T}\mathsf{r}$, for a matrix with fewer and longer rows, so each fixed variable halves the posted vector and doubles the sketch. Fixing five variables takes the vector from $2^{18}$ elements to $2^{13}$, and the sketch from 7.9 to 252 MB.

The sketch follows the tip of the chain. For an older prefix, its holder keeps the later records and subtracts them, or keeps one copy of the sketch per allowed prefix. The folds of a shape combine $\prod_lA_l$ records into each element of $F_J$. A sketch serves every shape that combines at most as many records as a row of $\mathsf{T}$ holds, by one claim per group of columns, and cannot check one that combines more.

The holder also needs $\mathsf{s}$, which has one element of $L$ per row of $\mathsf{T}$. Beside the sketch of 7.9 MB that is another 4.2 MB, which our sizes for sketches do not count. The vector can instead be expanded from a secret key by a further oracle, as in the prototype. A key of $\nu$ bits adds $Q2^{-\nu}$ per holder, or $(4q^2+1)2^{-\nu}$ for quantum queries by [Lemma K5](../quantum-proofs/quantum-oracle-kit.md#k5-a-quadratic-bound-for-static-keys). At P2, a key of only 256 bits would add about as much as the bound on supply itself. The vector or its key must come from fresh randomness, and never from the viewing seed $vs$. A leaked sketch lets false table data, and with it excess value, pass its holder unseen.

### The compressed form

Of the 50 kB that a payment takes in the clear form, 43 kB are the messages $\mathsf{z}$, $P$ and $u$ and the fold messages. In the compressed form the aggregator replaces these by digests, and proves the algebraic checks by an argument $\Sigma$. The statements, nullifiers, note commitments, columns and leaves stay in the clear. The argument has oracle types of its own, and its verifier may read a contraction of the true $F_J$.

It is not enough for $\Sigma$ to show that passing messages exist. Section D needs each message to be fixed before the challenge that follows it, at least up to a short list. So we call $\Sigma$ $`(\ell_{\Sigma},\varepsilon_{\Sigma})`$-*sound* if it obeys the rules of Section A, and two conditions hold.

- Each state of the session, in steps 2 to 6, has a list of at most $`\ell_{\Sigma}`$ histories of messages. The list is efficiently computable from the state's preimage and the entries below it, without the leaves of wallets.
- There are further failure events, each with one input as its support and with density at most $`\varepsilon_{\Sigma}`$, that account for all cheating. That is, in a database that contains an accepting verifier's pairs, and has no collision and none of these events, some history passes all the checks and has each of its initial segments in the list of that segment's state.

**Corollary 1.** With such a $\Sigma$, Theorems 2, 3 and 5 hold with $`\max(\ell_{\Sigma}\varepsilon,\varepsilon_{\Sigma})`$, $`\ell_{\Sigma}C`$ and $`\ell_{\Sigma}\bar{C}`$ in place of $\varepsilon$, $C$ and $\bar{C}$. Theorem 4 holds unchanged.

*Proof.* Quantify each failure event, item and excluded event over the list of its state, and run the proofs on the passing history. The lists read no entry that is private to a wallet, so the reduction of Theorem 5 can compute them and decode each history. The wallet's messages do not change. ∎

A list of several histories would cost $`\log_2\ell_{\Sigma}`$ more grinding bits per challenge, and the parameters of Section I leave no slack for that. We now build an argument with $`\ell_{\Sigma}=1`$.

### One argument for the whole batch

All slots answer the same challenges, so the same equations are checked on each. That suits the *sumcheck* protocol of [Lund, Fortnow, Karloff and Nisan](https://doi.org/10.1145/146585.146605), which reduces a claim about the sum of a polynomial over bit strings to a claim about its value at one random point. Run over the slots, it replaces them by one random mixture. With two slots, the messages $`\mathsf{m}_0`$ and $`\mathsf{m}_1`$ become $`(1-r)\mathsf{m}_0+r\,\mathsf{m}_1`$, and the verifier is left with a claim about what the equations evaluate to there. So it reads about one slot's worth of messages, together with a proof in the manner of Ligero that the mixture comes from what was committed.

To keep its queries few, that proof works close to the *Johnson radius*: it only forces agreement with a codeword on a fraction of the points a little above the square root of the code's rate. A commitment then fixes a short list of candidates, and not a single one. So after each commitment the aggregator evaluates what it has committed to at two random points, and the answers pick out one of them. This is the out-of-domain sampling of [Ben-Sasson, Goldberg, Kopparty and Saraf](https://eprint.iacr.org/2019/336).

The argument works over any finite fields $K\subset L$, in any characteristic, for any session whose checks have the form (∗) below. Symbols introduced from here to the end of Section E are local. An *array* is a function on bit strings, a tilde denotes its multilinear extension, and $\mathrm{eq}(\zeta,h)=\prod_i(\zeta_ih_i+(1-\zeta_i)(1-h_i))$.

**The checks.** The $n=2^{\kappa_1}$ slots are named by $`h\in\{0,1\}^{\kappa_1}`$, and $I$ is the set of those that are posted. The index $o$ runs over the replaced messages in the order of the session: $\mathsf{z}$, the $J$ fold messages, $P$ and $u$. Message $o$ of slot $h$ is a vector of coefficients $`\mathsf{m}_{o,h}\in L^{w_o}`$, which for $\mathsf{z}$ lie in $K$. We call the coefficients *wires*, and write $`\mathsf{m}_h`$ for all the wires of the slot. For $h\in I$, a vector $`\mathsf{s}_h`$ over $L$ holds the clear data: $\gamma^{net}$, the words of $nf$ and $y$, and the columns, with $g(x)$ given by its coordinates over $K$. For the other slots $`\mathsf{s}_h=0`$. The algebraic checks of a slot $h\in I$ must read

```math
C_1(\mathsf{m}_h,\mathsf{s}_h)=\sum_{\iota}a_{\iota}(\mathsf{m}_h)\,\tilde{F}_J(e_{\iota}(\mathsf{m}_h)),\qquad C_c(\mathsf{m}_h,\mathsf{s}_h)=0\quad(2\le c\le c_0).\qquad(*)
```

Here $D\ge 1$, $\deg C_c\le D$, $`\deg a_{\iota}+D_e\le D`$, and the $`e_{\iota}`$ are linear maps to $L^{D_e}$. All of these are fixed by the program, the parameters and the challenges, and are the same for every slot.

In Section C, the first equation is the check at $\alpha$. Its table term for input $\iota$ is a constant times $`(1+\mathsf{d})\tilde{F}_J(e)`$, evaluated on coefficients of $u$, and the terms that hold $P$, fold messages or clear data have total degree at most 3. The other equations are the zero-sum check and the $2t$ column equations, which are linear.

**Commitments.** Fix polynomials $\psi_i\in K[X]$ of degree $2^{i-1}$, for $i\ge 1$. An array $\mathsf{f}$ over $`\{0,1\}^k`$ is encoded as $\hat{\mathsf{f}}=\sum_j\mathsf{f}(j)\prod_i\psi_i^{j_i}$, which is a linear bijection onto the polynomials of degree below $2^k$. There are up to two *levels* of commitment. Level $i$ has $R_i$ *rows* in all, each an array over $k_i\ge 1$ bits. Its domain $`\mathcal{D}_i\subset K`$ has $N_i$ points, a power of two, its rate is $\varrho_i=2^{k_i}/N_i\le 1/2$, and it gets $t_i$ queries. Here $k_1=\kappa_1+\kappa_2$ for a packing parameter $\kappa_2\ge 0$, and $k_2\le k_1$. To *commit* to rows $`\mathsf{f}_r`$ is to send the root of a tree whose leaf at $`x\in\mathcal{D}_i`$ hashes the column $`(\hat{\mathsf{f}}_r(x))_r`$.

**Challenges.** In a *sumcheck round* on a claim $\mathsf{c}$, the aggregator sends a polynomial $\mathsf{q}\in L[X]$ of at most the stated degree, with $\mathsf{q}(0)+\mathsf{q}(1)=\mathsf{c}$. A challenge $r\in L$ then gives the next claim, $\mathsf{q}(r)$.

Every challenge is one query to a challenge oracle, on a state. The state hashes the previous state, the previous challenges and counters as raw data, and whatever was sent since, apart from opened columns and paths. The $nf$ and $y$ enter by the tree over the slots, as in Section C, and $I$ enters as $n$ bits. The parameters of $\Sigma$ belong to the allowed sets, and so enter $\theta$. The session's challenges keep their grinding bits. Among those of $\Sigma$, the query challenges have $z_q$ grinding bits, the out-of-domain points and the row challenges have none, and all others have $`z_{\Sigma}`$.

**The steps.** From here to the end of Section E, step numbers refer to this list.

1. *Messages.* At its place in the session, message $o$ is padded to a multiple of $2^{\kappa_2}$ wires. It is cut into rows $`\mathsf{f}_r(h,j)`$, with $`j\in\{0,1\}^{\kappa_2}`$, each of which holds $2^{\kappa_2}$ wires of every slot. The aggregator commits to these at level 1, with columns over $K$ for $\mathsf{z}$. A challenge gives two out-of-domain points $(\zeta,\varkappa)\in L^{\kappa_1}\times L$. For each, the aggregator sends the *answer* $`\sum_h\mathrm{eq}(\zeta,h)\langle\varkappa^{\bullet},\mathsf{m}_{o,h}\rangle`$, where $\varkappa^{\bullet}=(\varkappa,\varkappa^2,\ldots,\varkappa^{w_o})$. The session's own challenge follows. The parameters may instead have a message sent in the clear, with no rows and no answers. We number all the points $(\zeta_l,\varkappa_l)$, for $l\ge 1$, with message $o_l$ and answer $`\mathsf{a}_l`$.
2. *Batch.* After the session's query points, the aggregator sends $I$. A challenge gives $\upsilon\in L^{\kappa_1}$ and $`\vartheta_2,\ldots,\vartheta_{c_0}\in L`$. Weight the slots by $\epsilon_h=\mathrm{eq}(\upsilon,h)$ on $I$ and 0 elsewhere, and put $`C=C_1+\sum_{c\ge 2}\vartheta_cC_c`$. Collect the table's coefficients in $`b(\mathsf{m},x)=\sum_{\iota}a_{\iota}(\mathsf{m})\,\mathrm{eq}(e_{\iota}(\mathsf{m}),x)`$ and $`\mathcal{W}(x)=\sum_h\epsilon_hb(\mathsf{m}_h,x)`$. All the checks have now become one: the *slot sum* $`\sum_h\epsilon_hC(\mathsf{m}_h,\mathsf{s}_h)`$ should equal the *table sum* $`\sum_x\tilde{F}_J(x)\mathcal{W}(x)`$, taken over $`x\in\{0,1\}^{D_e}`$.
3. *Table.* The aggregator sends a value $\mathsf{T}$ for the table sum, and runs $D_e$ rounds of degree 2, to a point $r_0$. It sends $\mathsf{W}$ for $\mathcal{W}(r_0)$. The last claim must be $`\tilde{F}_J(r_0)\mathsf{W}`$, which the verifier computes from a contraction of the true $F_J$. So the whole batch reads the table at one point.
4. *Slots.* A challenge gives $\varsigma_0,\varsigma_1,\ldots\in L$, which add up the claims on the slot sum, on $\mathcal{W}(r_0)$ and on the answers. The result is the claim $`\mathsf{T}+\varsigma_0\mathsf{W}+\sum_l\varsigma_l\mathsf{a}_l`$ for $\sum_h\mathsf{g}(h)$, where $`\mathsf{g}=\tilde{\epsilon}\,\big(C(\tilde{\mathsf{m}},\tilde{\mathsf{s}})+\varsigma_0b(\tilde{\mathsf{m}},r_0)\big)+\sum_l\varsigma_l\,\mathrm{eq}(\zeta_l,\cdot)\langle\varkappa_l^{\bullet},\tilde{\mathsf{m}}_{o_l}\rangle`$. There follow $\kappa_1$ rounds of degree $D+1$, to a point $r_1$, and $\tilde{\mathsf{m}}(r_1)$ is the mixture. Let $\varphi_1,\varphi_2,\ldots$ be linear forms, fixed by earlier challenges, through which alone $\mathsf{g}$ reads $\tilde{\mathsf{m}}$. The aggregator sends $`\mathsf{v}_i`$ for $\varphi_i(\tilde{\mathsf{m}}(r_1))$. The last claim must be $\mathsf{g}(r_1)$, as computed from the $`\mathsf{v}_i`$, $\tilde{\epsilon}(r_1)$ and $\tilde{\mathsf{s}}(r_1)$. If all messages are clear, the verifier computes the $`\mathsf{v}_i`$ itself and stops here.
5. *Wires.* This step reduces the $`\mathsf{v}_i`$ to one value per row. A challenge gives $`\varsigma'_i\in L`$. Let $Y_r(j)$ be the coefficient of $`\sum_i\varsigma'_i\varphi_i`$ at wire $j$ of row $r$, and 0 on padding. Then $`\sum_i\varsigma'_i\mathsf{v}_i`$, less the share of the clear messages, is a claim for $`\sum_j\sum_r\tilde{Y}_r(j)\tilde{\mathsf{f}}_r(r_1,j)`$. There follow $\kappa_2$ rounds of degree 2, to a point $r_2$. The aggregator sends $`\mathsf{y}_r`$ for $`\tilde{\mathsf{f}}_r(r_1,r_2)`$, and the last claim must be $`\sum_r\tilde{Y}_r(r_2)\mathsf{y}_r`$.
6. *Rows.* The *row challenge* gives $`c_{r,0},c_{r,1}\in L`$ for each row. The aggregator forms a *pair* of arrays, meant to be $`\mathsf{u}_{\mathsf{b}}=\sum_rc_{r,\mathsf{b}}\mathsf{f}_r`$ for $\mathsf{b}=0,1$. It has the *evaluation claims* $`\tilde{\mathsf{u}}_{\mathsf{b}}(r_1,r_2)=\sum_rc_{r,\mathsf{b}}\mathsf{y}_r`$ and, at an opened column $`(\mathsf{w}_r(x))_r`$, the *column claims* $`\hat{\mathsf{u}}_{\mathsf{b}}(x)=\sum_rc_{r,\mathsf{b}}\mathsf{w}_r(x)`$. With one level, the pair is sent in the clear. A *query challenge* gives $t_1$ independent points of $`\mathcal{D}_1`$, the columns of all committed messages are opened there, and the verifier checks all the claims.
7. *Second level.* With two levels, the pair is committed instead. It is read as one array $\mathsf{u}$ over $k_1+1$ bits, and cut into the $R_2=2^{k_1+1-k_2}$ rows $`\mathsf{f}'_r`$ of level 2, over its first $k_2$ bits. A challenge gives two out-of-domain points $\zeta'\in L^{k_1+1}$, answered by $\tilde{\mathsf{u}}(\zeta')$. The query challenge and the openings of step 6 follow. An *adding challenge* then sums all the claims on $\mathsf{u}$: the evaluation claims with weights $1-\varsigma''$ and $\varsigma''$, each answer with a weight of its own, and the column claims at $x$ with weights $`\varsigma''_x`$ and $`\varsigma''_x\varsigma'''`$. The result is a claim for $`\sum_j\sum_r\tilde{Y}'_r(j)\tilde{\mathsf{f}}'_r(j)`$, with known weights $Y'$, each summand of which is a product over the bits. The argument finishes as in steps 5 and 6, with $k_2$ rounds of degree 2, one value per row, a row challenge, a pair in the clear and $t_2$ points of $`\mathcal{D}_2`$.

### Soundness of the argument

We need two facts about Reed–Solomon codes near the Johnson radius, and both are proved in [our page on mutual correlated agreement](../short-proofs/johnson-correlated-agreement.md). At level $i$ we ask for agreement on a fraction $1.05\sqrt{\varrho_i}$ of the points. A commitment then has at most $`\mathcal{L}_i`$ candidates. And a random combination hides no errors: for received words $\mathsf{w}$ and $\mathsf{w}'$, fewer than $`\mathcal{E}_i`$ values $c$ make $`\mathsf{w}+c\,\mathsf{w}'`$ match a codeword on a set at least that large on which $\mathsf{w}'$ does not. That bound is due to [Dao, Kominers and Thaler](https://eprint.iacr.org/2026/2056). The two numbers are

```math
\mathcal{L}_i=\Big\lfloor\frac{10.25}{\sqrt{\varrho_i}}\Big\rfloor,\qquad\mathcal{E}_i=\frac{8}{3}\,10.5^3\frac{N_i^2}{2^{k_i}-1},
```

with $`\mathcal{L}_1=1`$ if all messages are clear. Let $`\varepsilon_{\Sigma}`$ be the largest of the following five terms, over all allowed parameters and the levels in use:

```math
\binom{\mathcal{L}_1}{2}\Big(\frac{\kappa_1+w_o}{|L|}\Big)^2,\qquad\binom{\mathcal{L}_2}{2}\Big(\frac{k_1+1}{|L|}\Big)^2,\qquad\frac{\max(\kappa_1+1,\,(D+1)\mathcal{L}_1,\,2\mathcal{L}_2)}{2^{z_{\Sigma}}|L|},
```

```math
\frac{R_i\mathcal{E}_i+\mathcal{L}_i}{|L|^2},\qquad 2^{-z_q}(1.05\sqrt{\varrho_i})^{t_i}.
```

The first two are for the out-of-domain points, the third for the sumchecks and the weights, the fourth for the row challenges, and the last for the queries. Taking two points, and a pair of row combinations, is what puts $|L|^2$ under the large numerators. A query gains $\frac{1}{2}\log_2(1/\varrho_i)-0.07$ bits.

**Lemma (compression).** If the messages of the slots in $I$ pass (∗), the honest aggregator is accepted. The argument $\Sigma$ is $`(1,\varepsilon_{\Sigma})`$-sound.

Suppose also that $|L|\ge 2^{128}$, and that every allowed set has $n\le 2^{10}$, $D\le 19$, $\sum_ow_o\le 2^{12}$, $N_1\le 2^{23}$, $\varrho_1\ge 2^{-8}$, $\varrho_2\ge 2^{-10}$, $`z_{\Sigma}=12`$ and

```math
t_i\Big(\frac{1}{2}\log_2(1/\varrho_i)-\log_2 1.05\Big)\ge\log_2|L|-z_q.
```

Then $`\varepsilon_{\Sigma}\le 1/|L|`$, which is $2^{-128}$ at P1 and $2^{-256}$ at P2.

*Proof.* For any messages the table sum equals $`\sum_h\epsilon_h\sum_{\iota}a_{\iota}\tilde{F}_J(e_{\iota})`$. So under (∗) every claim of the honest aggregator is true, and the degrees are as stated. A state links to one earlier state and to roots of distinct classes, so the rules of Section A are obeyed.

*Members.* The closure of a root gives each row a received word $`\mathsf{w}_r`$ on $`\mathcal{D}_i`$. It is read from the column wherever the path and the leaf have preimages, and is 0 elsewhere. Without collisions, an opened column equals the received words. Put $`\mathsf{A}_i=\lceil 1.05\sqrt{\varrho_i}N_i\rceil`$, so that $`2^{k_i}\le\mathsf{A}_i\le N_i`$. A *member* of a set of rows is a tuple of arrays whose polynomials equal the received words on $`\mathsf{A}_i`$ common points. These are the candidates spoken of above. By interpolation, each array of a member has its entries in the field of its received word, even if we look for it over an extension.

By the Johnson list bound (Lemma 11 of the page just cited), there are at most $`N_i\mathsf{A}_i/(\mathsf{A}_i^2-N_i2^{k_i})\le 1.05/(0.1025\sqrt{\varrho_i})`$ members, and so at most $`\mathcal{L}_i`$. They can be found in polynomial time. Decode each row by the Guruswami–Sudan algorithm, add the rows one at a time, and keep the tuples that still agree on $`\mathsf{A}_i`$ points.

Let $`\mathsf{m}_o^{\circ}`$ be message $o$ if it is clear, and otherwise the unpadded wires of the first member of its rows, in a fixed order, that gives both answers. The list of a state holds the one history of the $`\mathsf{m}_o^{\circ}`$ so far, and is empty if one of them is missing. It reads clear messages, raw challenges, answers and the entries below the aggregator's roots for the messages, and no leaf of a wallet. Likewise, let $\mathsf{u}^{\circ}$ be the first member at level 2 that gives both answers. A *joint member* is a member of all the rows of level 1, completed by the clear messages.

*Failure events.* Each has one challenge as its support, and reads earlier challenges, $I$, $\mathsf{s}$, the ledger's table and the received words from its closure. We use throughout that a nonzero polynomial vanishes at a uniform point with probability at most its total degree over $|L|$.

(a) At out-of-domain points: two members with different unpadded wires give equal answers at both points. The difference of their answers is a nonzero polynomial of degree at most $\kappa_1+w_o$ in $(\zeta,\varkappa)$. At the points $\zeta'$ the same holds for two members of level 2, with degree $k_1+1$.

(b) At step 2: $\mathsf{m}^{\circ}$ fails a check of a slot in $I$, and yet its defects sum to 0, when weighted by the $\epsilon_h$ and by $1,\vartheta_2,\ldots$. These weights are linearly independent polynomials of degree at most $\kappa_1+1$.

(c) Claims are true or false relative to a *reference*, which is $\mathsf{m}^{\circ}$ in step 3, any joint member in steps 4 and 5, and any member of level 2 in step 7. At a sumcheck round: $\mathsf{q}$ differs from the true round polynomial of a reference, and agrees with it at $r$. At the first challenge of steps 4 and 5, and at the adding challenge of step 7: one of the added claims is false for a reference, and their sum is true. The weights are linearly independent, and have degree at most 1, 1 and 2.

(d) At a row challenge. Let $L'=L[\varpi]$ have degree 2 over $L$, so that the $`c_r=c_{r,0}+\varpi c_{r,1}`$ are uniform in $L'$. The event has two cases. In the first, $`\sum_rc_r\mathsf{w}_r`$ is a polynomial of degree below $2^{k_i}$ on a set of $`\mathsf{A}_i`$ or more points on which some $`\mathsf{w}_{r^{*}}`$ is not. Fix the other coefficients. Then $`c_{r^{*}}`$ is a bad value for the line through $`\sum_{r\ne r^{*}}c_r\mathsf{w}_r`$ with direction $`\mathsf{w}_{r^{*}}`$, and parts 1 and 2 of the cited page's theorem, over $L'$ with multiplicity 10, leave fewer than $`\mathcal{E}_i`$ such values. Summing over $`r^{*}`$ gives $`R_i\mathcal{E}_i/|L|^2`$. In the second case, a member of all the rows of the level has row values that differ from those sent, and agree with them after combination by $c$. This has density at most $`\mathcal{L}_i/|L|^2`$.

(e) At a query challenge: the pair, whether sent in the clear or equal to $\mathsf{u}^{\circ}$, meets both column claims for the received words on fewer than $`\mathsf{A}_i`$ points, and all the queries fall there. Each does so with probability at most $`(\mathsf{A}_i-1)/N_i<1.05\sqrt{\varrho_i}`$.

So every density is at most $`\varepsilon_{\Sigma}`$.

*Soundness.* Take a database that contains an accepting verifier's pairs, and has no collision and none of these events. The challenges that are hashed as raw data equal the true answers. If $\mathsf{m}^{\circ}$ exists and passes (∗), then it is the required history, since the closures of the states are nested. Suppose not. We follow a false claim through the steps, until the verifier meets it.

First, every joint member has a false claim among those that are added in step 4. If it misses an answer, this is clear. If it gives all the answers, it restricts to a member for each message, so by (a) its messages are $\mathsf{m}^{\circ}$. By (b), their slot sum differs from their table sum, so $\mathsf{T}$ differs from one of the two. In step 4, $\mathsf{T}$ is the claim for the slot sum. If it differs from the table sum instead, then (c) keeps that claim false through step 3, because a false claim forces $\mathsf{q}$ to differ from the true polynomial. The last check of step 3 then gives $\mathsf{W}\ne\mathcal{W}(r_0)$.

By (c) and the last checks of steps 4 and 5, each joint member has a false $`\mathsf{v}_i`$, and then a false $`\mathsf{y}_r`$. If all messages are clear, the first is already a contradiction.

Next, let a pair meet the column claims on a set $S$ of $`\mathsf{A}_1`$ or more points, and put $`\mathsf{u}'=\mathsf{u}_0+\varpi\mathsf{u}_1`$. By the first case of (d), every received word is a polynomial on $S$, and these form a joint member with $`\mathsf{u}'=\sum_rc_r\mathsf{f}_r`$. By the second case, an evaluation claim fails. So by (e), the pair in the clear, or $\mathsf{u}^{\circ}$, fails either an evaluation claim or a column claim at a query. With one level, the verifier rejects. With two, each member of level 2 either misses an answer or, by (a), equals $\mathsf{u}^{\circ}$. So it has a false claim, and the argument for steps 5 and 6 repeats at level 2.

*The numbers.* We have $`\mathcal{L}_1\le 164`$ and $`\mathcal{L}_2\le 328`$. So the first two terms are below $2^{38}/|L|^2$, and the numerator of the third is at most $`3280<2^{12}`$. From $2^{k_i}-1\ge 2^{k_i-1}$, $R_1\le 2^{12}$ and $k_1\le 22$, both values of $R_iN_i^2/(2^{k_i}-1)$ are at most $2^{44}$, so the fourth term is below $2^{56}/|L|^2$. The condition on $t_i$ bounds the last. ∎

Section I allows a compressed set only in the range of the lemma, and its estimates count the bytes of these steps. It also gives the bytes for unique decoding, which makes more queries at each rate, and so meets the lemma too.

Our [prototype](../../code/systems/gray-box-pool-supply/prototype) runs these steps, on checks of the form (∗) with $D=17$ and constant $`a_{\iota}`$, and its measured sets lie in the range of the lemma. Its verifier computes for itself the terms of step 4 that read no message, which changes nothing in the proof. So with the hashing of Section A, its argument would be $(1,2^{-128})$-sound. The code hashes differently, in ways that Section I lists, and the lemma does not cover it as it stands.

## F. Privacy

A wallet answers whatever challenges it is sent, and may be made to abort and retry without end. So we let the attacker be the aggregator, and choose the challenges. The proof has two parts. First, a session reveals nothing beyond its statement, its nullifiers and its note commitments. Second, if the program is pseudorandom, these reveal little in turn.

### What a session shows

The first part is a count of dimensions. The wallet draws exactly as much randomness as its messages and $t+1$ columns can reveal, and for every honest witness, the map from one to the other is a bijection. Only $t$ columns are opened. The spare one keeps each unopened column unguessable, which is why a leaf needs no salt.

**Lemma 9 (view of a session).** Fix all cells other than the pads to those of an honest witness under the hypotheses of Proposition 1, so that the constraints hold for any challenges. Let the challenges be any functions of the earlier messages, with $\alpha$ not an interpolation point. Leave the leaf digests out of the messages.

(a) The messages have the following distribution. The polynomial $\mathsf{z}$ and the fold messages are uniform, and $P$ is uniform subject to the zero-sum check. The polynomial $u$ is uniform, except for its coefficient at the first place that $\omega_0$ reads, which the check at $\alpha$ fixes. The vectors $`(f_l(x))_{l\in[m]}`$ at any $t+1$ points are uniform in $F^m$, and independent of each other and of these messages. The values $g(x)$ and $f_0(x)$ follow from the column equations.

(b) Given the messages up to $P$, every set $\mathcal{S}$ of polynomials contains $g$ with probability at most $`|\mathcal{S}|\,|L|^{1-\ell}`$.

*Proof.* (a) First fix the challenges, completing them arbitrarily after an abort. The randomness consists of the pads, the masks, the blinding coefficients, $g$ and $f_0$. It maps into the set of tuples described, and the two sets have the same size. The pads match the fold messages, the blinding coefficients match the $t+1$ vectors, and $f_0$ matches $\mathsf{z}$. The masks and $g$ make $(D+1)m-1+\ell$ elements of $L$, and so do $P$ and $u$. It remains to recover the randomness from a tuple.

The fold messages give the pads, so all cells are known. Since $\Lambda_0(\alpha)\ne 0$, $u$ gives the coefficients of $g$ at the places of cells. That gives $\Phi(W(Z),Z)$, and with $P$ it gives $\Omega(W(Z),Z)$. Write $`\omega_j(W(Z))=\omega_j(u)+(Z+\alpha)\mathsf{r}_j`$, with $`\deg\mathsf{r}_j<m`$. Then $`\sum_jZ^{jm}\mathsf{r}_j`$ is known, and its terms do not overlap, so we get each $`\mathsf{r}_j`$ and all the masks. The values at $t+1$ points now give the blinding coefficients, $u$ gives the rest of $g$, and $\mathsf{z}$ gives $f_0$.

Adaptive challenges change nothing. Each message depends only on earlier challenges, so a tuple of messages fixes the challenges in turn, and then has exactly one preimage.

(b) Fix the messages, and so the challenges and the pads. Since $W(\xi_0)=g$, we can repeat the recovery of the masks with $\xi_0$ for $\alpha$ and $g$ for $u$. If $P(\xi_0)=(\Phi+\Omega)(g,\xi_0)$ there is one choice of masks, which has sum zero as required, and otherwise there is none. The blinding coefficients are free, and $f_0$ follows. So $g$ is uniform on the solutions of one equation. That equation has coefficient 1 at a place that nothing else in it reads, so it has $|L|^{\ell-1}$ solutions. Before $P$ is sent, $g$ is uniform. ∎

So the messages can be *sampled* without a witness, from the statement, $nf$, $y$, the challenges and the table. Part (b) is for spend authority, in Section G.

### The privacy game

The attacker describes two histories of payments, called *worlds* 0 and 1. The game plays out world $b$, for a uniform bit $b$, and the attacker outputs a guess $b'$. The program $\Pi$ has byte outputs. The attacker is classical, and makes $q_w$ of the following calls. The game keeps public books for both worlds, and refuses a call that is invalid in either.

- **Wallet** makes an account, from a new seed or from one that is already in the game.
- **Other** names a seed of the game, and returns $`X_w(seed,\theta'_0,acc')`$ for any pair $`(\theta'_0,acc')`$ that is never an account of that seed in the game. So the seed's other accounts and setups, under any program, are treated as fully revealed.
- **Address** takes an account and a number $j$. The first call for them fixes whether $(a,ck)$ is returned. If it is, the address is *exposed*, as by a corrupt payer or channel. Start and Test refuse an address of an account before this call.
- **Append** adds any record $(1,\chi,y)$, with side data, to a single table that only grows. This models spending only records that are final.
- **Start** begins a session. It takes $\theta$ with a prefix, $net$ and $msg$. For each world it also takes an account, two inputs and two outputs, with values below $2^{52}$ that balance, under the rules below.
- **Next** takes challenges, and returns a session's next message in world $b$. The wallet folds the whole table itself, which models authentic data that is fetched without showing the index.
- **Restore** drops the running sessions.
- **Test** takes an unexposed address and a tuple $(\sigma,o,ct,\chi,y)$ that no session has shown, and says whether the address credits it.

An input is either a dummy or a *note* of the account, meaning an address and a position in the prefix. In each world a position is a note of at most one address, as on a valid ledger by Lemma 4. If the address is exposed, it must credit the record. If not, the record and its side data must be the tuple that a session has shown for one of its outputs. The books name such a record by that session and output, and in each world it is a note of the address and value that the output has in that world. The notes of one session differ.

A note that is used again shows the same nullifier, so the two worlds must repeat their notes in step. An input's *partner* is the input with the same number in the other world. By the *partner rule*, a note that an earlier Start has named in its world must have the same partner as then, and that partner must be a note.

An output either goes to a *known* address, which is exposed or the attacker's own, with the same address and value in both worlds, or has in each world an unexposed address and a value. An exit set has no outputs.

So the game hides which record is spent, even from the payer that made it. It hides values and payees among unexposed addresses, and whether an input is a dummy when it is first shown. Sessions, aborts and retries are unlimited. It concedes the statement, the timing, payments to known addresses, and which sessions share a note. By that last leak, one forced abort and the retry show the aggregator which inputs were dummies.

This is weaker than the ledger indistinguishability that [Ben-Sasson et al.](https://eprint.iacr.org/2014/349) define for Zerocash, where every address is public. Our pool does not meet their definition, since whoever holds $(a,ck)$ can read all payments to it. Exposure is also static: the game does not model a later leak of $(a,ck)$ or of $vs$.

### The bound

This is the first place where we need the program to be a good cipher. Let $\varepsilon_G$ be the sum of two advantages, for adversaries that run in about the game's time. One is for telling $G_1$, on one key per address, and $G_2$, on two keys per session, from uniform bytes. The other is for telling $G_3(nk,\cdot)$, on one key per address, from random functions. Let $`\varepsilon_{aes}`$ be the multi-key advantage in telling AES-256 from random permutations. Let $\varrho_a$ be the number of distinct notes of address $a$ that are used in a world, and let $\varrho^2$ bound $\sum_a\varrho_a^2$ in every run and world.

**Theorem 4 (privacy).** In the privacy game,

```math
\Big|\Pr[b'=b]-\frac{1}{2}\Big|\le\varepsilon_G+(Qq_w+3q_w^2)2^{-256}+q_w|K|^{1-w_e}.
```

The same expression bounds the probability that Test ever accepts. For the AES program, $`\varepsilon_G\le 2\varepsilon_{aes}+q_w2^{-122}+\varrho^22^{-127}`$ at P1, and $`\varepsilon_G\le 2\varepsilon_{aes}+q_w2^{-121}+\varrho^22^{-125}`$ at P2.

*Proof.* We remove the secrets from the attacker's view in four steps.

*Game 1 makes the wallets' queries private.* The game's own queries for leaves, to $X_w$, $X_r$ and $X_s$, and to $X_k$ and $X_v$ under an unexposed $ck$, are now *private*: they are answered from a separate list. All others are *public*, and a leaf is copied to the public list when it is opened. Let $\mathsf{Bad}$ be the event that one of the following happens.

- A public query equals a private input that is unpublished at that time, or is made later.
- A public query holds a salt that is drawn later.
- Two drawn values of one kind (seed, $vs$, $rk$, $ck$, $\mathsf{n}$ or $\sigma$) are equal, or a drawn salt has been tested before.
- Two sessions have a leaf input in common.

Without $\mathsf{Bad}$, Game 1 is the real game. The keys of the accounts, the answers of Other and the randomness of the sessions are then independent and uniform, and Restore only forbids later calls. The leaf digests are now independent of the columns, so by Lemma 9 the game can sample each session.

A public query has at most $q_w$ targets. Each holds a seed, $vs$, $rk$, $ck$ or $\sigma$ that has not been shown, or else a vector $`(f_l(x))_{l\in[m]}`$ that is uniform in $F^m$ given the view, as we see by taking $x$ among the $t+1$ points of Lemma 9. This gives $Qq_w2^{-256}$. A call draws at most three values, each of a different kind, and only values of one kind are compared, so equal values give at most $2q_w^22^{-256}$. Common leaves give $q_w^2N2^{-16m}$, which is at most $q_w^22^{-256}$ because $N\le 2^{16}$ and $16m\ge 272$. From now on, we give each address its own independent $s$ and $ck$, and each output to an unexposed address its own pad for $ct$ and its own $k$.

*Game 2 hides the addresses.* The keys $s$ of addresses, and the keys $k$ of outputs to unexposed addresses, are uniform and enter only $G_1$ and $G_2$. Replace the outputs of these by uniform bytes. Since $\mathrm{wd}$ is a bijection on bytes, $a$ is now uniform and independent of $(nk,ak)$. So we draw $a$, and solve for $a_0$.

*Game 3 hides the notes.* Each $nk$ now enters only $G_3$, which we replace by a random function. A note shows a uniform nullifier at its first use and the same one later, and a dummy shows a uniform one. For an output to an unexposed address, we draw $ct$ and $y$ uniformly, and solve for the pad and $M$.

*Game 4 makes Test always reject.* By the partner rule, the view is now independent of $b$. It is also independent of every unexposed $a$. It remains to show that each Test would have accepted with probability at most $|K|^{1-w_e}$. Take one Test, on $`(\sigma,o,ct^{*},\chi^{*},y^{*})`$ with $`\chi^{*}\ne 0`$.

If its input to $X_k$ is not that of a session's output, then $M$ and $V$ are independent of $a$. Crediting needs $`m_1+\chi^{*}m_2`$ to equal a fixed value, which fixes $w_e-1$ words of $a$ given the rest.

If it is, then $`ct^{*}=ct`$ and the value is the same. Before step 3 of that session, $`M_{+}`$ is uniform given the view, and would have to be guessed. After it, $`\chi^{*}=\chi`$ forces the tuple that was shown, which may not be tested. And $`\chi^{*}\ne\chi`$ forces $`m_1+(\chi+\chi^{*})m_2=(y_{+}+y_{+}^{*})/(\chi+\chi^{*})`$, where $`y_{+}`$ is the second part of $y$. This again fixes $w_e-1$ words of $a$.

*The AES program.* Each key serves just one of the functions, and none is added to its own output, so $`\varepsilon_{aes}`$ is all that we need of AES. Replacing a random permutation by a random function then costs $\binom{j}{2}2^{-128}$ for a key that is used on $j$ blocks. In units of $2^{-128}$, an address costs 45, and a session costs $2\cdot 28$ at P1 and $2\cdot 36$ at P2. A key $nk$ meets $2\varrho_a$ blocks at P1 and $4\varrho_a$ at P2. ∎

So a wallet has no budget of key uses to keep track of. Apart from the terms over $2^{256}$, the only one at P1 that is not linear in the calls is $\varrho^22^{-127}$, the birthday bound of AES's 128-bit block. It counts distinct notes and not retries, and the table caps it. With $R$ records we have $\sum_a\varrho_a\le R$, so we may take $\varrho=R$, which gives $2^{-63}$ at $R=2^{32}$ and $2^{-47}$ at $2^{40}$. That worst case has one address spend the whole table, and the term touches only privacy.

## G. Spend authority without a signature

A spend carries no signature. Its proof shows knowledge of $sk$, and each of its leaves hashes the statement's digest $d$, so we would like the proof itself to serve as one.

A thief cannot move a wallet's leaves to another statement. But $d$ does not fix the nullifiers or the note commitments, so another witness under the same $d$ could send the money elsewhere. And the aggregator is well placed to try. It can keep the wallet's leaves at some points and put its own at the others, and it can send the wallet challenges that differ from those of the posting. We show that this gains it nothing. An accepted slot has either exactly the wallet's witness, or one that can be decoded from the thief's own queries, spending key and all.

### The authority game

The program $\Pi$ is any well-formed one with $G_4(B^{32})\subset B^{32}$. The attacker is classical, and has the calls of the privacy game, in one world with $U$ accounts. Wallet now returns $vs$ and $ak$, so only the seed, $sk$ and $rk$ are secret. Address numbers may repeat freely. Start takes any table, which covers forks, and a note may be any of its records that the account credits. Next also takes the table data, true or false: $F_J$, and for each note the records whose index has the same top bits. At the end the attacker outputs a sequence of postings.

Lemma 9 holds for such data with two changes. The check at $\alpha$ reads the $F_J$ that was supplied, and the $P(\xi_l)$ sum to the weighted defect of the lookup constraints in place of zero. That defect does not read $sk$, so the reduction of Theorem 5 can compute it.

An *honest record* is a record of the resulting ledger that an address of one of the accounts credits. A slot *carries the effect* of a session if three things hold.

- It has the session's statement, which fixes the prefix, the expiry, the public amounts, their destinations and the payee of fees.
- It shows the nullifiers of all the session's notes, and of no other honest record.
- Its records, if any, hold $`y(M_o,\gamma^{v_o},a_o,\chi^{*})`$ for the session's outputs and the slot's own challenge $`\chi^{*}`$, so that the payees credit them.

The attacker wins if an accepted slot shows the nullifier of an honest record, and does not carry the effect of a session that has opened its columns in step 6.

### Mixing leaves

We work in Game 1 of Theorem 4, with only the leaves, $X_w$ and $X_r$ private, and read closures from the private and the public queries together. Fix a slot, with fit set $S$. If its $d$ belongs to a session, call a point of $\mathcal{X}$ *honest* if the slot's leaf digest there, under $R_0$, is the session's digest at that point. All other points whose leaves have preimages are the attacker's *own*, and $S^{own}$ is the set of own points in $S$. The slot is *decodable* if unique decoding of its rows on $S^{own}$, to degree below $\ell$, returns $`f^{*}`$. That decoding reads only public queries. Starred symbols belong to the slot, and plain ones to the session.

What stands in the way of a mixture is the wallet's random polynomial $g$. By Lemma 7, an accepted slot's witness agrees with its leaves on at least $\ell+2\tau$ points. If $\ell$ of these are honest, they force the wallet's polynomials. If fewer than $\tau$ are, the own points suffice to decode. In between, the attacker's values must lie on one polynomial with at least $\tau$ values of a $g$ that it has not seen. Step 5 reveals a combination of $g$ and the rows, so the proof must also show that the attacker had committed by then.

**Lemma 10 (non-malleability).** Exclude $\mathsf{Bad}$, $`\mathcal{E}_0`$, failure events 1 to 6, and two more events of total probability at most $Q\varepsilon$. Then every accepted slot is decodable, or its $d$ belongs to a session that has opened and $`f^{*}=f`$.

*Proof.* Different sessions have different $d$, and a session exists before any query whose closure holds its $d$. So own leaves are public queries, and at each query the attacker's view fixes the split into honest and own points. We make two exclusions, for each slot whose $d$ belongs to a session.

*At a new query to* $`X_{\alpha}`$. If the session has already received its $\alpha$, exclude a valid answer that equals it, which has probability $`2^{-z_{\alpha}}/|L|`$. If it has not, exclude that the received word of $g$ is a polynomial of degree below $\ell$ on some set of $\ell+2\tau$ points, of which $h$ are honest, with $`\tau\le h<\ell`$, and the rest are own.

For one such set, the polynomials through the own values, if there are any, form an affine space of dimension $\max(0,h-2\tau)$. A uniform $g$ is uniform on $h$ points, so it agrees there with one of them with probability $|L|^{-\min(h,2\tau)}\le|L|^{-\tau}$. The attacker may have seen the messages up to $P$, which by Lemma 9(b) costs a factor $|L|$. The union over sets and slots gives the last term of $\varepsilon$.

*At a new query to* $X_x$, if its closure has $`|S^{own}|<\ell+3\tau`$ and an $`\alpha^{*}`$ that is not an interpolation point. Call a point *usable* if it lies in $S^{own}$, or if the session opens it at some time, with $`\alpha\ne\alpha^{*}`$, and the honest column has $`u^{*}(x)=W(\alpha^{*})(x)`$. Exclude a valid answer in which every query point is usable. If the session has already opened, fewer than $\ell+3\tau+t$ points are usable, which gives the seventh term of $\varepsilon$.

If it has not, the values $f_l(x)$ are drawn afresh when it opens. Use $u(x)=W(\alpha)(x)$ to eliminate $g(x)$ from $`W(\alpha^{*})(x)`$. The coefficient of $f_1(x)$ becomes $`\Lambda_0(\alpha^{*})(\varphi(\alpha^{*})+\varphi(\alpha))`$, where $\varphi=\Lambda_1/\Lambda_0$ is a constant times $(Z+\xi_0)/(Z+\xi_1)$. This map is injective, so the coefficient is nonzero. Each query point outside $S^{own}$ is therefore usable with probability at most $1/|F|\le 1/N$, independently, and the total is at most $2^{-z_x}((\ell+3\tau+1)/N)^t$.

*An accepted slot.* Let $S'\subset S$ be the set of Lemma 7, on which the witness equals the received words. If $|S^{own}|\ge\ell+3\tau$, as it is whenever $d$ belongs to no session, then decoding corrects the at most $\tau$ errors.

Otherwise, each query point outside $S^{own}$ is honest. The verifier queries its leaf, so outside $\mathsf{Bad}$ the session has opened it. By the second exclusion there is such a point, and $`\alpha^{*}=\alpha`$. By the first, the query that gave $`\alpha^{*}`$ came before the session received $\alpha$. Now let $h$ count the honest points of $S'$.

- If $h\ge\ell$, then $`f^{*}=f`$.
- If $`\tau\le h<\ell`$, these points and $\ell+2\tau-h$ own points of $S'$ form an excluded set.
- If $`h<\tau`$, let $h'$ honest and $e'$ own points of $S$ lie outside $S'$, so that $h'+e'\le\tau$. Then $|S^{own}|-2e'\ge\ell+3\tau-h-h'-2e'>\ell$, and decoding succeeds. ∎

We leave open whether $`f^{*}=f`$ also forces all the posting's challenges to be those that the wallet answered. The effect of a slot with one holder does not depend on that.

### Theft, backing and liveness

So a thief must invert $G_4$. Let $`\varepsilon_{ow}`$ be the probability of finding a preimage under $G_4$ of one of the $U$ values $ak$, in about the game's time plus one decoding per accepted slot. The compressed form adds the list decoding of Section E for each posting, on up to $2^{12}$ rows of up to $2^{23}$ points. The advantages against AES in this section are for the same time.

**Theorem 5 (spend authority, one holder).** For any number of sessions, aborts and calls of Restore, the attacker wins the authority game with probability at most

```math
Q^22^{-\nu}+2Q\varepsilon+\varepsilon_{nb}+(Qq_w+3q_w^2)2^{-256}+\varepsilon_{ow}.
```

For the AES program $`\varepsilon_{ow}\le U(2.01\,\varepsilon_1+2^{-254})`$, where $`\varepsilon_1\le\varepsilon_{aes}`$ is the single-key advantage.

*Proof.* In the real game, exclude $`\mathcal{E}_0`$ and events 0 to 7. Closures are then fixed, so an event can turn true only at its own query. Pass to Game 1, and apply Lemma 10 to a slot that shows the nullifier of an honest record. That record has an opening under its account's keys, so Theorem 3 gives $`ak^{*}=ak`$, and Lemma 2 gives $`G_4(sk^{*})=ak`$.

If $`f^{*}=f`$ for a session that has opened, then the constraints, Theorem 3 and the preimage of $d$ give that session's effect. Otherwise the slot is decodable, and we can invert $G_4$. A reduction that is given the values $ak$ draws $vs$ and the answers of Other, computes all statements, nullifiers and note commitments, and samples the sessions by Lemma 9. It then decodes every accepted slot, and outputs $`sk^{*}`$.

For AES, guess the account, at a factor $U$. Let the inverter find a preimage of a pair of blocks $y$ with probability $p(y)$, and put $\bar{p}=2^{-256}\sum_yp(y)$. A random permutation gives each pair probability at most $2^{-256}(1+2^{-127})$, so the inverter succeeds on $G_4(sk)$ with probability at most $(1+2^{-127})\bar{p}+\varepsilon_1$. Given $y$, the key is uniform among its preimages, so $\bar{p}$ is also the probability that the inverter returns $sk$ itself. Testing its output on two more blocks tells AES from a random permutation, which gives $\bar{p}\le\varepsilon_1+2^{-255}$. ∎

The attacker may also corrupt accounts as it goes. Let a further call reveal a seed at any time, after which the records of its accounts are no longer honest. The bound stands, with $U$ times the probability for a single $ak$ in place of $`\varepsilon_{ow}`$, and so unchanged for AES. In Game 1, the call copies the private entries of the seed, its accounts and their sessions to the public list, and the game's later queries for them are public. Lemma 10 then treats the digests $d$ of those sessions as belonging to no session. So $\mathsf{Bad}$ and the two exclusions concern only what is still private, and keep their bounds. The reduction guesses the account, and plays all others with their true keys.

It follows from these theorems that honest money stays backed, and that its owner needs no aggregator to spend it.

**Corollary 2 (backing and liveness).** Take the honest records that are not inputs of an opened session whose effect was accepted. Except with the error of Theorem 5, they have distinct unused nullifiers, and $pool$ covers their values.

Let $R''$ be the last position of the table. Each of these records can then be spent in the lone form, under any prefix that holds it, is within $H_w$ blocks and has $R'+R_w\ge R''+2$, provided that the inputs and the deposit cover the fee. An abort, a withheld batch or a Restore consumes nothing.

*Proof.* Theorem 3 makes the nullifiers distinct, and a used one would belong to a note of an accepted effect. So the records are valid claims in Theorem 2.

By the cap $`R'<R_{\mathrm{max}}`$, so the prefix fits the largest shape. If $`R''+2<R_{\mathrm{max}}`$, two new records pass both expiry and the cap. Otherwise $`R'+R_w\ge R_{\mathrm{max}}`$, so the exit set is allowed, and $net$ is at most the sum of two values, which is below $2^{53}$. Proposition 1 does not depend on earlier sessions. At most $Q$ nullifiers are stored, so a dummy's uniform nullifier is fresh except with probability $(Q+1)|K|^{-w_n}$, and a retry draws a new one. ∎

### A cloned session gives the key away

A Schnorr signer that answers two challenges under one nonce reveals its key. Our session has the same weakness, since the one-time mask $f_0$ can hide only one answer to step 2. The lone form, on authentic table data, escapes it as deterministic signatures do: nobody else has a say in its challenges.

**Proposition 3 (session state).** (a) If one commitment of step 1 answers step 2 twice, the aggregator can learn a row $f_l$ of its choice, and so learns $sk$ under the AES program.

(b) Theorems 4 and 5 hold if the attacker chooses the nonces $\mathsf{n}$ that enter $X_r$, as long as no triple $(\text{account},view,\mathsf{n})$ occurs twice in a world.

(c) Let a lone session use authentic table data, and release only its challenges and its posting. Then a copy of its memory at any time, or a second start with the same triple, releases the same strings. So Theorems 4 and 5 hold with a call that clones running lone sessions.

*Proof.* (a) Send the multipliers $c$, and then the same with 1 added to $c_l$. The two answers sum to $f_l$, and in the AES program one row holds $sk$.

(b) The proofs use the nonce only to make the inputs of $X_r$ distinct, and $rk$ keeps these from being guessed.

(c) Each message is a function of the keys, the triple, the prefix and the earlier challenges. Each challenge is a function of the earlier messages, since its counter is the least valid one. And $view$ fixes the prefix: through $R'$ in the privacy game, and through $rt$, outside $`\mathcal{E}_0`$, in the authority game. Now induct over the steps. An attacker in the original game can therefore play the honest aggregator, whose queries count in $Q$, and answer for a clone by repeating its strings. ∎

So in a batch session, a snapshot, a forked process, a resumed backup, a second answer to other challenges, or a repeated nonce with the same $view$ can each lose the account. We know no remedy. It does not help for the wallet to check its challenges, since the aggregator can fork a valid transcript through the other slots or the counters. Two openings then show up to $2t$ columns, where Lemma 9 hides only $t+1$.

## H. Limits

Here we sketch what a working pool would still have to face.

**Signing devices.** Because the prover holds $sk$, proving cannot be [handed to an untrusted machine](../../goals.md#r4), a payment cannot be [signed before it is proved](../../goals.md#r6), and there is no [threshold custody](../../goals.md#r12). A device can still be accommodated, however, because Theorem 3 binds $ak$ for every program, and Theorems 2 and 3 rely only on the byte check on $ak$, not on list 4. So $ak$ can be a device's public key. That key has to remain hidden, since otherwise it would link every spend of a reused address.

[Hidden-key authorization](../signing/hidden-key-authorization.md) achieves this with a proof of an AES key and a handful of changes to the pool. For the clear and the compressed form, Theorem 3 and Corollary 1 on that page prove that notes move only as the user approved on the device. They cover classical attackers and payments whose inputs share one key, and assume honest firmware and one-wayness of AES. When accounts with a device and accounts without one share a pool, $ak$ must include the *class byte* defined on that page, which indicates which rule applies. Without it, every note can be spent under either rule.

**Several slots.** A payment with more inputs or outputs needs its own kind of batch, which is visible, as are the batch's size, its shape and its exit flag. Could it instead use several slots, and pass hidden value between them? The natural link is a tag $\mathsf{m}+\epsilon S$ that both ends publish, for hidden data $S$, a challenge $\epsilon$ and a shared mask $\mathsf{m}$. In our session that is unsafe. The aggregator gives the two ends different challenges, solves for $S$, and can then replace one end.

**Paying twice.** A session that has opened can be posted until it expires. So a retry must share a real input with every such attempt, or spend the same public coin if it has only a deposit. Otherwise both may be posted, and the payee is paid twice. A payer that has lost its files waits $H_w$ blocks, by when every old attempt has been posted or has expired. It then scans with the payee's address to see whether it has paid. For attempts to expire on time, wallets must refuse a height above their own tip, since a table that does not grow has the same $R'$ and $rt$ at later heights. The window of $R_w$ records would be a poor clock by itself: it lasts 6 days at one payment per second, and 10 seconds at 50,000.

**Addresses.** Everyone who holds an address sees all payments to it, which is why each payer needs its own. Address and account numbers are counters, so that a restore from the seed can enumerate them. A wallet that forgets its counter may give one address to two payers, which costs privacy between those two, and no funds. To remember whom it has paid, a wallet needs a log.

Scanning takes one hash for each record and address. For one record in 16, decryption gives an amount in range, and such a record then requires a second hash and a block of $G_2$. At 100 payments per second, a payee with $10^4$ payers therefore computes $1.8\cdot 10^{11}$ hashes each day. As a result, the pool fails to meet two goals: [finding payments without a scan](../../goals.md#r28), and [sending no raw secret out of band](../../goals.md#r38). We leave open whether $a$ could be public, with $ck$ obtained from a KEM.

**Aborts.** From step 3 on, the aggregator sees the nullifiers, so it can link a wallet's retries and censor them. Our only answer is the lone form, which is long and needs a pass over the table. A server could make that pass, but it would see the challenges, and so link the wallet to the posting.

Wallets, for their part, can be a nuisance too. Joining a batch requires 1.1 MB of upload but no witness, and a slot that is never completed can stall every round. Such a slot also leaves digests in the posting and stops sharing the cost of the rest. In [the prototype](../../code/systems/gray-box-pool-supply/prototype/sizes.out), it leaves 993 bytes. When half of the slots drop out, each remaining one costs 3.9 kB rather than 2.64. Controlling admission is left as an open problem.

**Reorganizations.** Consider the case where a reorganization replaces the record at position $i$ with another record for the same address, and both records are spent. The masks of the two nullifiers cancel, leaving the sum $i(\eta_1+\eta_2)$, which identifies both records. Funds are not affected. This, however, is the reason privacy needs final notes. Both sides of a chain split retain $\theta_0$, so the leak remains across the two chains. A note created before the split shows the same nullifier on each.

**Reading the table.** To fold, a wallet needs its note's *neighbors*, the records whose index has the same top bits. Fetching just those would reveal the bits. It also needs the authentic $F_J$, since a false element would make its proof fail or not, depending on the index. Streaming every record meets both needs, as long as the neighbors and the sketch are sized for $`R_{\mathrm{max}}`$ from genesis. And consensus must fix which prefix a session uses, since whoever could choose it would find a note's position by bisection.

**A full table.** Anyone who pays the fees can fill the table. It then allows only exits, which show the sum of their inputs. A second table needs its own label and addresses, and value moves between tables only in public. The theorems are also for one program per pool. Meanwhile nullifiers are never pruned, even those of dummies, and archives keep every proof, since new validators replay them all.

**Beyond P2.** With P2, the quantum bounds of Theorems 2 and 3 reach 1 at $2^{126.7}$ sequential queries. Pushing this to $2^{128}$ requires an extra byte of digest (392 bits), $w_a=17$ and $\varepsilon\le 2^{-258.6}$. P2 also does not help with the terms of Theorem 4 that arise from AES's block length, $q_w2^{-121}$ and $\varrho^22^{-125}$, though these do not increase with the attacker's work. The square might be removed by a mode that goes beyond the birthday bound, for instance CENC in the analysis of [Iwata, Mennink and Vizár](https://eprint.iacr.org/2016/1087).

## I. Parameters, prototype and Lean

### Parameters

A parameter set is allowed only if $n\le 2^{10}$, $`z_{\chi}=\log_2n+16`$, $16m\ge 272$, and every term of $\varepsilon$ is at most $2^{-128}$ at P1, or $2^{-256}$ at P2. A set for the compressed form must also lie in the range of Lemma (compression). We take $`R_{\mathrm{max}}=2^{32}`$ and $R_w=2^{20}$, which is 87 minutes at 100 payments per second. The counts of items are then $C\approx 2^{31}$ and $\bar{C}\approx 2^5$, and each wallet's session adds about $2^{15}$ to $Q$.

A row has 1,128 cells. The program rectangle is the first 1,096 cells of the first 21 rows (25 at P2), which gives each row room for an AES key, its schedule and two blocks. The other 32 cells of these rows hold the 192 cells of the byte checks, and the remaining rows hold all other fixed cells. The top bits $e$ of both inputs are copied into $2D_e$ further cells of every row, so that on those cells $W$ moves along a line. Hence $\ell=1128+2D_e+(D+1)[L:F]+t+1$.

Here are the sets that we [compute](../../code/systems/gray-box-pool-supply/parameters.py) for $2^{32}$ notes and $n=2^{10}$. Both have $D=19$, $`z_{\chi}=z_x=26`$ and $`z_{\beta}=11`$, and their three folds have 15, 15 and 14 grinding bits.

| | P1 | P2 |
|-|-|-|
| Rows, $m$ | 23 | 29 |
| Coefficients per row, $\ell$ | 1,352 | 1,546 |
| Degree of the multipliers, $\tau$ | 149 | 166 |
| Query points, $t$ of $N$ | 27 of 32,751 | 61 of 32,757 |
| Grinding bits $`z_{\alpha}`$ | 19 | 20 |
| Term for addresses, $\varepsilon_A$ | $2^{-256.9}$ | $2^{-256.9}$ |
| Term for multipliers, $`n\varepsilon_{pin}`$ | $2^{-159.7}$ | $2^{-304.6}$ |
| Record term | $2^{-142}$ | $2^{-270}$ |
| Term for query points | $2^{-128.4}$ | $2^{-257.5}$ |
| Classical queries at which the bound on event 7 reaches 1 | $2^{123.5}$ | $2^{219.5}$ |
| Quantum queries at which the term for event 7 reaches 1 | $2^{72.5}$ | $2^{136.5}$ |
| Quantum queries at which the bound on supply reaches 1 | $2^{62.7}$ | $2^{126.7}$ |

It is the record term that makes a note commitment so long. If $E$ had one word fewer, the record term would be $2^{-78}$ at P1. The classical bound on event 7 stops a little below $2^{128}$ at P1, for an attacker that holds the viewing keys and whose only limit is on its queries. Adding five bits to $`z_{\chi}`$ would shift it to $2^{128.5}$, for $2^{31}$ hashes per batch. The order is reversed for quantum queries. Theorem 3 adds the term for event 7 to $\varepsilon$, and $6q^2\varepsilon$ reaches 1 about ten bits sooner, so the quantum bound of Theorem 3 also ends at the figure in the last row.

### Bytes

Every form posts the data that wallets read: two note commitments, two nullifiers, the salt, 14 bytes of $ct$, and 12 for $net$ and flags. A note commitment and a nullifier have 120 and 32 bytes at P1, which makes 362 in all. At P2 they have 136 and 56, which makes 442. Let an element of $L$ have $\bar{L}$ bytes. The opened columns add $t(2m+\bar{L}+8)$, which brings a slot to 2,252 bytes at P1 and 6,420 at P2. Its long messages take

```math
8(\ell+\tau)+\bar{L}\Big(\ell+(D+1)m+1+2\sum_l(A_l-1)\Big),
```

or 43,480 and 86,688 bytes. The clear form posts all of these, and the slots share $F_J$ and the paths to the query points. We do not count memos, destinations, logs, or the signature that authorizes a deposit in the middle of a session.

The compressed form replaces the long messages by $\Sigma$, and $F_J$ by a contraction. At $2^{32}$ notes that has $2^{13}$ elements, and a validator needs a sketch of 252 MB at P1 to check it. We estimate these sizes from [a byte model of the prototype](../../code/systems/gray-box-pool-supply/prototype_bytes.py), with $z_q=24$. At the prototype's parameters, the model is up to 5% above [the six sizes that we measure](../../code/systems/gray-box-pool-supply/prototype/sizes.out) for its batches.

Here are the computed and estimated kB per payment, with the queries of $\Sigma$ counted at the Johnson radius, and in parentheses at the unique-decoding radius.

| Notes | Batch | P1, clear | P1, compressed | P2, clear | P2, compressed |
|-|-|-|-|-|-|
| $2^{32}$ | 1,024 | 49.8 | 2.6 (3.0) | 101.3 | 7.5 (8.6) |
| $2^{32}$ | 256 | 62.2 | 3.5 (4.7) | 126.0 | 9.8 (13.6) |
| $2^{32}$ | 64 | 111.3 | 6.8 (10.3) | 224.5 | 18.3 (29.0) |
| $2^{26}$, folded by 16, 8 and 8 | 1,024 | 44.0 | 2.5 (2.9) | 87.4 | 7.0 (8.1) |

In a full batch, most of a compressed payment is its columns. A domain of about $2^{16}$ points needs fewer of them, which saves 0.35 kB at P1 and doubles the upload. The shape for $2^{32}$ notes can serve from genesis. Since $F_J$ is zero beyond the prefix, its share of the bytes grows to these values as the table fills.

A lone wallet shares with no one and grinds for itself, using $z_x=20$. Its posting is 55 kB at P1 and $2^{32}$ notes when no data about the table is counted, and 4,249 kB with $F_J$. That said, the check at $\alpha$ uses the value of $`\tilde{F}_J`$ at only one point per input, which means two such contractions are enough. The posting then shrinks to 317 kB, or to 646 kB at P2.

### At scale

Take P1 and 100 payments per second, and store the 112 bytes of $\chi$ once per posting. We compute the following.

- **The table** reaches $2^{26}$ records in 3.9 days, and $2^{32}$ records, or 515 GB, in 249 days.
- **A posting** of 2.7 MB compressed, or 51 MB clear, comes every 10 seconds, so archives grow by 23 or 431 GB per day. At one payment per second, a batch would take 17 minutes to fill.
- **A wallet** streams 143 bytes per record: the note commitment, 7 bytes of $ct$ and half of the slot's salt. With one nullifier per record, that is 3.0 GB per day. It holds a sketch of 7.9 MB, and 2.0 MB of neighbors per note. To restore from the seed against a full table, it reads 614 GB of records with their side data, and computes about $2^{32}$ hashes per address. It also reads all 137 GB of nullifiers, since looking one up would identify the later spend.
- **A validator** stores 0.55 GB of nullifiers per day. Its sketch has 7.9 MB if it checks $F_J$ whole, and 252 MB if it checks contractions. Like every holder of a sketch, it also keeps up to $R_w$ recent records, which take 126 MB.
- **The aggregator** receives 1.1 GB per batch and sends up to 4.3 GB. It holds the table, and reads all of it in the middle of every session. We know no way around this pass.

Our parameters do not serve 50,000 payments per second. At that rate the table would last 12 hours, and one of $2^{40}$ records, or 132 TB, would last 127 days. A prefix ends with a block, so a session and the wait for the next block must fit in the window of $R_w$ records, which is then 10 seconds. Keeping the window at 87 minutes needs $R_w=2^{29}$, which leaves up to 64 GB of recent records with every holder of a sketch. It also takes nine more bits in $`z_{\chi}`$, or else the classical bound on event 7 reaches 1 at $2^{114.5}$ queries.

### The prototype

The [prototype](../../code/systems/gray-box-pool-supply) implements the syntax check, the session, the compressed form, the sketches, and a ledger that verifies postings from their bytes. It has AES-256 in the circuit and BLAKE3 outside it. The runs use no network, with $z_x=26$, a prefix at the tip, and a table of $2^{26}$ synthetic records sampled from a buffer of $2^{22}$. [Timings](../../code/systems/gray-box-pool-supply/prototype/bench_times.out) are CPU times measured on four cores of an Intel Xeon Platinum 8488C, and each is the median over three batches.

A compressed payment [occupies](../../code/systems/gray-box-pool-supply/prototype/sizes.out) 2.64, 3.09 and 4.95 kB in batches of 1,024, 256 and 64, or 2.97, 4.15 and 7.5 kB with unique decoding. In a batch of 1,024, a wallet spends 16 ms, and a validator holding a 67 MB sketch spends 0.021 ms per payment. Checking the slots directly, which the clear form cannot avoid, costs 0.15 core-seconds per batch. The aggregator uses 8.1 core-seconds, with 4.2 spent committing to the messages, about 1 on grinding and 1.2 on the pass over the table.

For $2^{32}$ notes the pass is 64 times as long, which we estimate at 77 core-seconds, provided the table is held in memory. A validator reads its whole sketch once per posting, in 8 to 9 ms at 67 MB and an estimated 30 to 35 ms at 252 MB, which makes about 0.05 ms per payment in a full batch. A wallet's $F_J$ is 4 times as long, its sketch 15 times, and its neighbors 16 times as many.

In the lone form the prototype posts all messages in the clear, but keeps the sumcheck over the folded table (step 3 of $\Sigma$). It then needs one contraction, of $2^9$ elements at this size of table, where the 317 kB above hold two of $2^{13}$. A payment is 65 kB, needs 1.7 core-seconds of proving, and verifies in 10 ms. The prototype can additionally attach the device's proof of Section H, in the smaller AES-128 variant and with simplified rules for the device. Doing so adds 7,871 bytes, generated in 0.5 ms on the same processor. With it, a payment in a batch of 1,024 grows to 10.5 kB and verifies in 0.54 ms.

[The tests](../../code/systems/gray-box-pool-supply/prototype/tests.out) execute well-formed programs that are incorrect or malicious, including AES reduced to two rounds and a constant function. Many of them are attacks on our pool that fail, yet succeed as soon as one defense is turned off. Among them are the double spends of Proposition 2(a).

The theorems do not cover the prototype as it stands, since it differs from the design in these ways.

- *Relation.* Note commitments have 128 bytes, and $m=22$ with $\ell=1538$. An output has a 24-byte nonce and no $ct$, and its key $k$ does not depend on the amount. A dummy looks up a record of the table and takes its $\chi$, and slack cells make up the difference in $y$. The digits $j_l$, and the factor $i$ in a nullifier, are the words with the same bits. Slots may pass value by the tag of Section H, which each end releases only after a keyed check that both hold the same challenges. That stops the attack of Section H in the tests, and we have no proof for it.
- *Proof.* The masks $\omega_j$ are weighted by powers of the polynomial that vanishes at $\xi_1,\ldots,\xi_m$, in place of $Z^{jm}$. The public terms of the constraints enter the zero-sum check, and not $P$. Nobody checks that $\chi\ne 0$.
- *Programs.* A program is one template for a row, with wiring between the rows. The times rely on this, since a general $\Pi$ costs up to one evaluation of its gates per row.
- *Hashing.* The multipliers are structured, and not uniform. A challenge and its grinding bits come from two hashes, $\beta$ comes from the same hash as $\rho_J$, and $\mathsf{R}$ is expanded from $\theta_0$. The digest $d$ omits the parameters, $rt$ and the payee of fees. The slots' digests are hashed as a flat list, so $2r$ becomes $nr$ in Lemma 1. The root $rt$ is a hash chain, and a leaf is a chain of raw compressions keyed by $d$.
- *Keys.* Seeds are 64-bit test values, $s$ is derived from $vs$ and $j$ alone, $ck$ is hashed from $s$, and the class byte is a separate entry after $ak$, with its own column of $\mathsf{R}$. The leading word of a record is a class word of the setup.
- *Ledger.* Prefixes expire after three blocks. The prototype runs P1 with shapes up to $2^{27}$, and without the cap, exit sets or $X_r$.

### Lean

[The Lean files](../../lean/systems/gray-box-pool-supply) check the counting that is central to the design, for classical queries. They cover Lemma 2, without the placement in rows, Lemmas 3 to 5 and 7, the range and balance equations (`range_gadget`, `exp_balance`), and the densities of failure events 2, 4 and 5. Lemmas 1(a), 1(c), 6 and 8 and the densities of events 3 and 6 come from the Lean of the pages cited alongside them. There, Lemma 1 is proved for oracles that share one set of answers. All densities are for one slot, before grinding.

The ledger results take the witnesses of Theorem 1 as their starting point. Assuming those witnesses, `supply` is the ledger portion of Theorem 2, and `no_burn` is the final part of Theorem 3. The probability bounds are in `supply_rom` and `no_burn_rom`, both for an arbitrary list of parameter sets. Each has the conclusion of Theorem 1, together with its error, as a hypothesis.

The hypotheses can be met at the sizes of P1. For those sizes, Lean computes the terms of both bounds (`P1.terms`) and constructs the fixed code and the challenges (`P1.fixed_code`, `P1.answers`), for batches of $2^k$ slots with $k+16$ grinding bits and all $k$ from 0 to 10 simultaneously. This gives the bound of Theorem 3 at P1 for a ledger that mixes these sets (`P1.no_burn_bound`). For every program and every pair of amounts in range, Lean also gives a ledger with a deposit, an exit and a claim on which events 0, 2 and 7 are false (`P1.ledger`). Alongside it, Lean gives a three-query run that produces a ledger with the same exit and the same value in the pool, with its two slots under any two of the sets and the data of each slot fixed before its record challenge (`P1.run`).

Theorem 1, compression, privacy, spend authority and the quantum bounds are proved on paper only.

## Related work

The closest design is our [ledger of feed-forward notes](feed-forward-notes.md). It shares the batch session, the folds and the sketches, and so the pass over the table, but has no cipher in its circuit at all. In exchange, its nullifier is a digest that must be opened, each note needs an invoice, privacy lasts for 16 openings, and keeping funds safe after a loss of state costs two standard signatures. With SLH-DSA-128s, a payment in a batch of 1,024 over $2^{26}$ notes takes 33.9 kB in the clear form, and 25.9 kB in the compressed form, against 44.0 and 2.5 kB here. Our pool opens nothing that is long-lived, so a payer can reuse an address, and retries are unlimited. The price at P1 is 42 AES blocks in the circuit, note commitments of 120 bytes in place of 48, longer messages, and privacy and spend authority that rest on AES-256.

Our ledger follows the model that [Ben-Sasson et al.](https://eprint.iacr.org/2014/349) give for Zerocash. [Chiang et al.](https://eprint.iacr.org/2025/113) also build an anonymous ledger from AES, over the VOLE-in-the-head proofs of [Baum et al.](https://eprint.iacr.org/2023/996), and prove in the ideal-cipher model that its keys bind. [Ruffing and Malavolta](https://eprint.iacr.org/2017/237) protect the supply of a confidential currency with commitments that can be switched to statistical binding, and [Hrubiian, Redko and Ruffing](https://eprint.iacr.org/2026/2173) carry that idea further.

Among the tools, [Frigo and shelat](https://eprint.iacr.org/2024/2010) use a MAC whose key follows the commitment to tie together proofs over two fields (their Protocol 3.8), and [Orrù, Kadianakis, Maller and Zaverucha](https://eprint.iacr.org/2024/265) also tie a circuit's witness to a proof outside it. Our Lemma 4 covers openings that are chosen after the MAC's key. [Bloemen et al.](https://eprint.iacr.org/2026/2141) prove claims about integers in the exponent of a binary field, as our balance does.

The fold in pairs of Section C is one round of the fold lookup in [our page on private witness upkeep](../wallets/private-witness-upkeep.md#g-the-fold-lookup). [Groth and Kohlweiss](https://eprint.iacr.org/2014/764) give one-out-of-many proofs of logarithmic size, and with them prove that a committed value lies in a public list. [Goel, Green, Hall-Andersen and Kaptchuk](https://eprint.iacr.org/2021/1656) add set membership proofs of logarithmic size to MPC-in-the-head, and build confidential ring transactions from symmetric primitives.

Several provers share one Merkle tree in the threshold signatures of [Feneuil, Rivain, Vergnaud and Warmé-Janville](https://eprint.iacr.org/2026/1125), and in the distributed commitments of [Wang and Zhang](https://eprint.iacr.org/2026/266). [Chiesa and Fenzi](https://eprint.iacr.org/2024/724) show that the standard compilers for hash-based zkSNARKs give universally composable proofs, which are in particular non-malleable. Lemma 10 asks for non-malleability of a live session, with chosen challenges and mixed leaves.

The other way to trust a circuit less is to verify it. [Pailoor et al.](https://eprint.iacr.org/2023/512) detect under-constrained circuits, [Liu et al.](https://eprint.iacr.org/2023/547) certify circuits with refinement types, [Ozdemir, Wahby, Brown and Barrett](https://eprint.iacr.org/2023/778) verify part of a circuit compiler, and [Stephens, Pailoor and Dillig](https://eprint.iacr.org/2025/916) check that a circuit agrees with its witness generator. The two approaches complement each other, since a gray box still leaves the fixed code to be checked. Testing goes part of the way too: a well-formed program is a function, so running it against AES on random inputs finds any error that shows on a large share of them. For supply, counting also covers an error that shows on few inputs, as a planted one may, and a break of AES itself.
