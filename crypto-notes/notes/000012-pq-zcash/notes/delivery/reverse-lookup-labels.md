# Showing that a note is unspent, by reverse lookup or by labels released on inclusion

To spend a *note*, a hidden coin, its owner publishes a *nullifier* that marks it as spent. In [Tachyon](../../01-tachyon.md), following [Bowe and Miers](https://eprint.iacr.org/2025/2031), a note has a different nullifier in each *epoch*, a fixed run of blocks, and an observer cannot link them. Validators then keep only two epochs of nullifiers, and can *prune*, or discard, the rest of the history. Changing nullifiers also helps when a spend is broadcast and then *dropped*, never reaching the chain. Its nullifiers have been seen, but a late enough retry shows fresh ones. We say that the spend *heals*.

The price is that a note has to be *cleared*, or shown to be unspent, in every epoch of its life. A *sync service* does this on behalf of wallets ([Chapter 5](../../05-sets.md)), and for $u$ notes over $L$ epochs it makes $uL$ checks. Our [Conjecture 6](../../13-open-problems.md) says roughly that if spends must heal after any number of drops, then either a third party works for every unspent note or somebody stores the history. This page explores the second branch. If the history is stored, and a dropped spend must heal in two epochs, how much of the work can go?

We try two ideas. In both, a spend carries something extra, built from lattices, that lets the right search find it later.

**Reverse lookup.** Owners hand search keys to a sync service, which we then call a *helper*, and the helper sorts the keys into a table. Instead of looking for each key among the spends, it lets each spend look for its own key in the table. The spend carries an encrypted search, written before the table existed, and a lock that opens only if the search finds the key. To anyone without that key, the search and the lock say nothing.

With $n$ spends per epoch, the helper's work falls from $uL$ to $u^{1+\epsilon}+nL$, for any constant $\epsilon>0$ and up to a factor that is polynomial in the security parameter and the logarithm of the ledger's size. Asymptotically, that is a gain when the notes are old enough and far outnumber an epoch's spends. Section 2 builds the primitive, and shows that any non-adaptive form of it implies a secret-key form of doubly efficient private information retrieval. Section 3 puts it in a ledger, and proves that no note is spent twice, that no note can be falsely marked as spent, and that dropped spends still heal. The helper can, however, recognize any spend of a note, dropped or not, that falls in the range for which it was given keys.

**Labels released on inclusion.** A note's *label* at a point in the chain's history is a rounded LWE product of the note's secret with a public digest of that history. A spend carries a *release key*. On a branch that includes the spend's nullifier, anyone can use this key to list candidates for the note's later labels, over a span of epochs fixed in advance, and the true ones are always among them. On a branch that includes none of the note's nullifiers, its labels stay pseudorandom, provided that keys are released only before inclusion. So a public table could list the labels of spent notes, and one absent label would vouch for many epochs at once.

Section 4 proves these properties for two schemes, from LWE and random oracles. Their use in a ledger, in Section 5, is a sketch with an open gap. A wallet that may be shown a false fork has to check every epoch's digest, and that cancels the saving.

Both are feasibility results. A release key takes 0.76 to 25 GB per input at our main parameters. For reverse lookup, we estimate more than 10 petabytes per input, by scaling a published implementation of a weaker kind of lock. By a rough extrapolation, even with free locks it would save work over plain hashing only for notes more than $10^9$ epochs old. Section 6 has the figures. Both constructions store the history, so nothing is pruned and Conjecture 6 stays open.

## 1. Notation and tools

Logarithms are binary. The security parameter is $\lambda$, and digests, keys and nullifiers have $\ell$ bits (256 or 384 in Section 6). The advantage of a distinguisher is a difference of probabilities.

$F_k(x)$ is a keyed hash with $\ell$-bit output, extended with a counter when we need more. We assume that it is a PRF, with advantage $`\varepsilon_{prf}`$, and that it is collision resistant jointly in $(k,x)$. $H$ is a collision-resistant hash, and $`\varepsilon_{cr}`$ bounds the probability that a collision of $F$ or $H$ appears. The string $pp$ names the network, the shape of the tree, the parameter set and the samplers.

Let $N$ bound the sizes of all tables and of the ledger, and fix a constant $\epsilon>0$. *Polylog* means bounded by a fixed polynomial $p(\lambda,\log N)$. Its degree grows like $1/\epsilon$, and a bound in $\log N$ alone would need subexponential hardness.

### Four tools

Reverse lookup uses the following tools, and we assume each in the form stated here.

**Leveled RAM-FHE.** Ordinary fully homomorphic encryption evaluates circuits, so an encrypted search has to touch the whole table. [Lin, Mook and Wichs](https://eprint.iacr.org/2022/1703) show how to preprocess a table once, so that a program with random access to it runs on an encrypted input in about its usual number of steps (their Definition 7.2 and Theorem 8.3). Setup, the preprocessing Prep and the evaluation Eval are deterministic and use no secret. For every program $\Pi$ within a step bound fixed at key generation, and every table $y$ of at most $N$ bits,

```math
\mathrm{Dec}_{sk}(\mathrm{Eval}(pk,\Pi,\mathrm{Enc}(pk,x),\mathrm{Prep}(y)))=\Pi(x,y)
```

with probability 1. Prep takes time $`|y|^{1+\epsilon}\,\mathrm{polylog}`$. The other algorithms are polylog, for polylog programs and a polylog step bound. The scheme is IND-CPA secure, with advantage $`\varepsilon_{cpa}`$. It is built on Ring-LWE with a quasi-polynomial approximation factor, and since it is leveled it needs no circular security. Against quantum attackers we take that premise [only below quasi-polynomial time](../../conventions.md#block-sizes).

**Unkeyed DEPIR.** In private information retrieval (PIR), a client reads an entry of a table without telling the server which. The scheme is *doubly efficient* if the server, after preprocessing, also reads only a little of its memory for each query. In the scheme of the same paper (Definition 4.1 and Theorem 4.4), preprocessing needs no key, and the costs are as for RAM-FHE. A query depends only on the table's size and the index, and it hides the index, with advantage $`\varepsilon_{pir}`$. The addresses that the server reads are a function of the query. Decoding is correct with probability 1.

**Locks.** A *lock* is a lockable obfuscation, due to [Goyal, Koppula and Waters](https://eprint.iacr.org/2017/274) (Definitions 3.3 and 3.4) and to [Wichs and Zirdelis](https://eprint.iacr.org/2017/276). The lock $\mathrm{Obf}(P,msg,\alpha)$ hides a program $P$, an $\ell$-bit message and a target $\alpha$. On an input $x$ with $P(x)=\alpha$, it always outputs $msg$. If $\alpha$ is uniform, the lock is within $`\varepsilon_{lock}`$ of a simulated one that depends only on sizes, even for a distinguisher that keeps any state from choosing $(P,msg)$. Locks are built on LWE with a subexponential ratio of modulus to noise.

**Arguments.** We assume succinct non-interactive zero-knowledge arguments of knowledge for RAM computations, with a quasi-linear prover and no trusted setup. [Ben-Sasson, Chiesa, Genkin and Tromer](https://eprint.iacr.org/2012/071) give the reduction from RAM. We write $`\varepsilon_{ext}`$ for a bound on the probability of failing to extract witnesses for all the accepted statements on a chain, nested ones included.

A spender chooses their own randomness, and might look for a string on which one of these tools fails. So we take all samplers to be truncated and to read a fixed number of uniform bits, and "correct with probability 1" then means correct for every string. For the lock, we assume a trapdoor sampler whose outputs meet the preimage equation and the norm bound for every string.

### Quantum attackers

Our proofs are written for classical attackers. But the reductions in Theorems 1, 2 and 3(a) to (c) run the attacker once and use no random oracle of their own. So by the one-run lift of [Chapter 12](../../12-quantum-proofs.md), their bounds also hold for a quantum attacker whose calls to the games are classical, with the extractor counted as part of the attacker. This has four conditions:

- Every error term is taken against quantum programs, with access to any oracle that the arguments use.
- The lock is secure when the distinguisher's state is quantum.
- The extractor returns its witnesses with the output of that one run, and leaves the distribution of that output unchanged.
- If the arguments use an oracle, the extractor and the simulator neither read nor program its queries.

The last condition excludes the usual analysis of arguments from Merkle trees and Fiat–Shamir, whose extractor reads the queries and whose simulator programs the oracle. Under that analysis, Theorem 3 covers classical attackers only.

The lift does not cover the cited constructions of the tools from LWE, or the cited separation in Theorem 2(a). The proofs of pseudorandomness in Section 4 program an oracle and count its queries, so they cover classical queries only.

## 2. Reverse-lookup tags

Set the ledger aside for now. The holder of a key $s$ publishes *tags*, each under a public string $\nu$ that we call its *context*. Without $s$, tags for different contexts should look unrelated. Later somebody collects a set $S$ of $u$ keys, and wants to know which of them, if any, made a given tag.

The obvious tag is $F_s(\nu)$, and the obvious way to recognize it is to try all $u$ keys. We want to recognize a tag in polylog time. The tag cannot be encrypted to the collector, because the collector is not known yet, and is to have no secret beyond the keys that it is handed.

### The idea

Give each key an identifier $id=F_s(0)$, and let the collector sort its keys by identifier. If a tag showed $id$, a binary search would find the key at once, but all the tags of a key would be linked. So the tag holds $id$ encrypted, under a fresh RAM-FHE key that is then thrown away. The collector can still run the binary search, under the encryption. For a million keys that is twenty comparisons. But it ends with an encrypted answer, which it cannot read.

A lock lets it read just enough. Let $a=F_s(1,\nu)$, a value that takes the key $s$ to compute. The tag includes a lock that decrypts its input, and gives up $id$ if the result is $a$. The collector's search, on finding a row with a key $s'$, computes $`F_{s'}(1,\nu)`$, still under the encryption. If the table holds $s$, the result is an encryption of $a$, and the lock opens. Someone who does not know $s$ can run any program that they like, but they have nothing from which to compute $a$, so the lock stays shut.

This is why the tag encrypts an identifier and not the key itself. From an encryption of $s$, anybody could compute an encryption of $a$. As it is, the tag says where to look, and only the table supplies what opens the lock.

### Definition and construction

**Definition 1 (reverse lookup).** Keys $s$ are $\ell$-bit strings, and contexts $\nu$ are public strings. A *reverse-lookup scheme* has three deterministic algorithms. $\mathrm{Tag}(s,\nu)$ makes a tag $t$. $\mathrm{Prep}(S)$ takes a set $S$ of at most $`u_{max}`$ keys, and outputs a table $D$ or refuses with $\bot$. The recognizer $\mathrm{Rec}^D(t,\nu)$ has random access to $D$, and outputs a key of $S$ or nothing. There is also an NP relation $\mathrm{Form}(t,\nu;s,w)$, satisfied by honest tags, which says that $t$ is well formed for the key $s$. We ask for three properties.

- *(C) Completeness.* If $D=\mathrm{Prep}(S)\ne\bot$, $s\in S$ and $t$ has a Form witness for $(s,\nu)$, then $\mathrm{Rec}^D(t,\nu)=s$.
- *(N) Liveness and no false naming.* No efficient party finds a set $S$ with $\mathrm{Prep}(S)=\bot$. Nor does it find $S$, $t$, $\nu$ and a Form witness for a key $s$ such that $\mathrm{Rec}^D(t,\nu)=s'\ne s$.
- *(U) Unlinkability.* There is a fixed distribution $\mathrm{Sim}(pp)$, which can be sampled efficiently, with the following property. For a uniform hidden $s$, the three oracles $\mathrm{Tag}(s,\cdot)$, $F_s(4,\cdot)$ and $F_s(5,\cdot)$ are together within $\varepsilon_U$ of ideal ones. The first ideal oracle returns one independent sample of Sim per context, and the other two return uniform strings.

In the ledger, (C) will stop a spender from hiding a spend, and (N) will stop them from pinning it on someone else. The two extra oracles in (U) are there for the helper, which will use them to publish its verdict on a key. Prep and Rec are public, so (U) covers any table that an attacker builds for itself.

**Construction 1.** For a key $s$ and a context $\nu$, put

```math
id=F_s(0),\qquad a=F_s(1,\nu),\qquad chk=F_s(2,\nu),
```

and take all randomness from $F_s(3,\nu)$.

- *Tag.* Generate a RAM-FHE key pair $(pk,sk)$. Compute $ct=\mathrm{Enc}(pk,id)$ and the lock $`O=\mathrm{Obf}(\mathrm{Dec}_{sk},id,a)`$. Output $t=(chk,pk,ct,O)$. Form holds if some string of randomness gives $t$ from $(s,\nu)$.
- *Prep.* Make a row $(F_s(0),s)$ for each $s\in S$, and sort the rows by identifier. Output $\bot$ if two identifiers are equal. Otherwise $D$ consists of the rows and their RAM-FHE preprocessing.
- *Rec.* Let $`\Pi_{\nu}(id,\text{rows})`$ be the program that looks for $id$ by binary search, padded to a fixed number of steps. It outputs $`F_{s'}(1,\nu)`$ if it finds a row $(id,s')$, and $0^{\ell}$ otherwise. Compute $`ct'=\mathrm{Eval}(pk,\Pi_{\nu},ct,D)`$. If $O(ct')$ outputs some $id'$, look $id'$ up in the clear, and output its key $s'$ if and only if $`chk=F_{s'}(2,\nu)`$.

The check value $chk$ means that we need not trust what a lock says. Form ties $chk$ to the key for which the tag was made. So if the lock in a well-formed tag opens to the identifier of another key, that key fails the check.

Form does not enforce that the randomness is $F_s(3,\nu)$. Our privacy claims take honest wallets to derive it so, and to run the samplers that $pp$ names bit for bit. This gives one tag for each key and context, and a change of sampler needs a new $pp$.

**Theorem 1 (reverse lookup).** Construction 1 has (C) unconditionally, and (N) with error $`\varepsilon_{cr}`$. For $Q$ contexts it has (U) with

```math
\varepsilon_U\le\varepsilon_{prf}+Q(\varepsilon_{lock}+\varepsilon_{cpa}).
```

The times of Tag and Rec and the size of a tag are polylog, and Prep takes time $`u^{1+\epsilon}\,\mathrm{polylog}`$ for $u$ keys. So $M$ tags are matched against $u$ keys in time $`(u^{1+\epsilon}+M)\,\mathrm{polylog}`$.

*Proof.* (C) The encryption is correct for the randomness in the Form witness, so $`\mathrm{Dec}_{sk}(ct')=\Pi_{\nu}(id,\text{rows})`$. The identifiers in the table strictly increase and one row is $(id,s)$, so binary search finds that row and $`\Pi_{\nu}`$ outputs $a$. Then $O$ outputs $id$, the lookup in the clear gives $s$, and $chk$ verifies.

(N) If Prep refuses, then $`F_s(0)=F_{s'}(0)`$ for two different keys. If Rec outputs $s'\ne s$, then $`F_{s'}(2,\nu)=chk=F_s(2,\nu)`$. Both are collisions, whatever $O$ outputs.

(U) Replace $F_s$ by a random function. Then $id$, every $a$, every $chk$, all the randomness and the answers of the two extra oracles are independent and uniform. Now take the contexts in order of first query, and change each tag in two steps.

First, the target $a$ and the randomness of Obf occur only in this tag's lock. So a reduction can sample $id$, $(pk,sk)$, $ct$ and all the other tags itself, submit $`(\mathrm{Dec}_{sk},id)`$ with that state, and use the answer as $O$. This replaces $O$ by a simulated lock, at a cost of $`\varepsilon_{lock}`$. Second, $sk$ is now unused, so $ct$ can become $\mathrm{Enc}(pk,0^{\ell})$, at a cost of $`\varepsilon_{cpa}`$. At the end each tag is an independent sample of a uniform $chk$, a fresh $pk$, an encryption of zero and a simulated lock. This defines Sim.

For the costs, $`\Pi_{\nu}`$ reads $`O(\ell\log u_{max})`$ bits and evaluates $F$ once, which fixes the step bound. $`\mathrm{Dec}_{sk}`$ is a polylog circuit on ciphertexts of fixed length. The rows have $2\ell u$ bits in all. ∎

The set of keys can also grow. Keep tables whose sizes are powers of two, and merge two tables whenever their sizes are equal. A tag is run against each table, and each key is preprocessed at most $\log u+1$ times.

### Are such heavy tools needed?

For a natural class of schemes, some form of DEPIR is unavoidable. Think of the set $S$ as a database, with a key present for each 1 and absent for each 0. Recognizing a tag then reads one bit of the database while touching little of the table. And the places touched cannot betray which bit it was, if they depend only on a tag that hides its key. That is doubly efficient PIR.

**Definition 2 (non-adaptive schemes; secret-key DEPIR).** A reverse-lookup scheme is *non-adaptive with locality $r$* if two things hold. The length of $D$ depends only on $|S|$. And for an honest tag $t=\mathrm{Tag}(s,\nu)$, the bit "$`s\in S`$" can be computed from $(s,\nu,|S|)$ and $r$ bits of $D$. An efficient algorithm computes their addresses from $(t,\nu,|S|)$ alone, and gives $r$ addresses for every string $t$. We write $\eta$ for the larger of its errors in two cases: $S$ consists of independent uniform keys and $s$ is one of them, or $s$ is one more independent uniform key. The context $\nu$ is uniform in $`\{0,1\}^{\ell}`$, and a refusal by Prep, or two equal keys among those drawn, counts as an error.

In a *two-round passive secret-key DEPIR*, the client has a key. The server stores a preprocessed database, receives a set of addresses, and returns the bits at those addresses. The stored string and any $Q$ sets of addresses must hide the indices being read, from an attacker that chooses the database and the indices.

**Theorem 2 (non-adaptive lookup and DEPIR).**

(a) A non-adaptive scheme with locality $r$ and a PRF give, in a black-box way, a two-round passive secret-key DEPIR for databases of $`N\le u_{max}`$ bits, whose tables hold $u=N$ keys. It has locality $r$ and error $`\eta+\varepsilon_{prf}`$, and the server's view is within $`2\varepsilon_{prf}+N\varepsilon_U+Q^22^{-\ell}`$ of one that is sampled efficiently from $N$ and $Q$ alone.

The PRF can be $`F_K(4,\cdot)`$, since by (U) its advantage is at most $\varepsilon_U$, against the same attackers as (U). So Corollary 5.2 of [Lin, Mook and Wichs](https://eprint.iacr.org/2025/552) applies. Relative to any oracle in that paper's class, no non-adaptive scheme has $r=o(u)+\mathrm{poly}(\lambda)$, error $`\eta+\varepsilon_U\le 1/20`$, and negligible $\varepsilon_U$ against attackers with polynomially many queries and unlimited computation.

(b) Unkeyed DEPIR, locks and $F$ give a non-adaptive scheme with the costs of Theorem 1.

That class of oracles is broad: it includes random oracles, generic multilinear groups and virtual black-box obfuscation. In particular, a hash used as a black box cannot give such a scheme.

*Proof of (a).* The client's key is $(K,K')$. For a database $x$, put $s_i=F_K(i)$ for $i\le 2N$, and

```math
S=\{s_i:x_i=1\}\cup\{s_{N+i}:x_i=0\}.
```

The second half is padding, which makes $|S|=N$ for every database. Let $D=\mathrm{Prep}(S)$, or a string of zeros of the same length if Prep refuses or two of these $N$ keys coincide. The server stores $D$, with bit $j$ masked by the first bit of $`F_{K'}(j)`$. To read $x_i$, the client draws $\nu$ uniformly from $`\{0,1\}^{\ell}`$ and sends the addresses for $\mathrm{Tag}(s_i,\nu)$. It unmasks the answers and computes the bit "$`s_i\in S`$", which is $x_i$.

For privacy, replace $`F_{K'}`$ by a random function, so that the stored string is uniform and of fixed length. Then replace $F_K$, so that the $s_i$ are independent and are used only in their tags. Apply (U) to $s_1,\ldots,s_N$ in turn. Unless a context repeats, every set of addresses is now computed from an independent sample of Sim and a uniform context. ∎

For (b), the tag has to name in advance the few cells of the table in which its row might lie, and query each by DEPIR. Plain hash buckets will not do. The query is written before the table, so an attacker can choose keys whose identifiers crowd one bucket. [Lin, Mook and Wichs](https://eprint.iacr.org/2022/1703) note the same obstacle when they sketch such buckets, in place of binary search, for updatable DEPIR. [Yeo's](https://eprint.iacr.org/2022/1455) robust cuckoo hashing addresses it with hashed cells. We use an expander, which has room for every set of rows.

[Guruswami, Umans and Vadhan](https://eccc.weizmann.ac.il/report/2006/134/) construct such *lossless expanders*. For every constant $\alpha>0$ and every $u$, they give an explicit bipartite graph whose left vertices are $`\{0,1\}^{\ell}`$. Each left vertex has $\theta=O(\ell\log u)^{1+1/\alpha}$ edges, and there are at most $\theta^2u^{1+\alpha}$ right vertices. Every set $X$ of at most $u$ left vertices has at least $\frac{3}{4}\theta|X|$ neighbors. For us the left vertices are identifiers, and the right vertices are cells.

*Proof of (b).* The tag does not know how large the table will be, so it prepares for every power of two. For each $`j\le\lceil\log u_{max}\rceil`$, take the expander for $u=2^j$, and write $`h_1(id),\ldots,h_{\theta}(id)`$ for the neighbors of $id$.

- *Prep* takes the least $j$ with $|S|\le 2^j$, and refuses if two identifiers are equal. It places each row in one of its neighboring cells, and flags the empty cells. It preprocesses each column of bits in this array for DEPIR, and appends the sorted rows.
- *Tag* outputs $chk$ and, for each $j$, the $\theta$ queries for the cells $`h_1(id),\ldots,h_{\theta}(id)`$ and a lock $O_j=\mathrm{Obf}(P_j,id,F_s(1,\nu,j))$. The program $P_j$ holds $id$, $\nu$ and the keys that decode the answers. It outputs $`F_{s'}(1,\nu,j)`$ for the first decoded row of the form $(id,s')$, or $0^{\ell}$ if there is none.
- *Rec* answers each query for its $j$ on every column, runs $O_j$ on the answers, and ends as in Construction 1.

The rows can always be placed. Let $X$ be the set of rows not yet placed. It sends $\theta|X|$ edges to at least $\frac{3}{4}\theta|X|$ cells. If $y$ of these cells receive exactly one edge, then $y+2(\frac{3}{4}\theta|X|-y)\le\theta|X|$, so $y\ge\theta|X|/2$. Hence at least half of the rows have a cell to themselves, and we place them there. Those cells are not neighbors of the remaining rows, so the step can be repeated. There are at most $j+1$ steps, each done by sorting the edges. The array has at most $\theta^2u^{1+\alpha}$ cells, so we choose $\alpha$ and the DEPIR's exponent $\epsilon'$ with $(1+\alpha)(1+\epsilon')\le 1+\epsilon$.

(C) holds because decoding is exact, the row $(id,s)$ lies in a queried cell, and no other row has that identifier. (N) is as in Theorem 1. For (U), replace the PRF and then simulate each $O_j$, whose target is fresh. The decoding keys are now unused, so each query can be switched to index 0. With $\theta$ the largest degree, this gives

```math
\varepsilon_U\le\varepsilon_{prf}+Q(\log u_{max}+2)(\varepsilon_{lock}+\theta\varepsilon_{pir}).
```

Finally, the scheme is non-adaptive. The addresses read in answering the queries depend on the queries alone, and a holder of $(s,\nu)$ can recompute the decoding keys and look for the row $(id,s)$ in the answers. The error $\eta$ is the probability that Prep refuses or a key repeats. ∎

Part (a) does not cover recognizers whose later reads depend on earlier ones, or algorithms that process a whole batch of tags offline. Construction 1 is itself adaptive, and whether a multi-round form of (a) holds for it is open.

### Related work

The pieces of Construction 1 come from two places. [Lin, Mook and Wichs](https://eprint.iacr.org/2022/1703) run binary search under RAM-FHE to make their DEPIR updatable in two rounds. [Bitansky, Khurana and Paneth](https://eprint.iacr.org/2018/895), in their work on weak zero knowledge, put FHE decryption inside a lock, so that anyone can recognize an encryption of one random string.

The problem is also familiar from RFID, where a reader must identify a device that is not to be tracked. [Damgård and Østergaard](https://eprint.iacr.org/2006/234) show that with independent keys and only symmetric cryptography, strong privacy makes the reader access virtually all of its keys. [Burmester, de Medeiros and Motta](https://eprint.iacr.org/2007/402) get lookup in constant time from a trapdoor function. In our setting the reader has no trapdoor.

It appears again in checking an anonymous signature against a list of revoked keys. [Bringer and Patey](https://eprint.iacr.org/2011/376) keep the cost per revoked key low, [Lueks, Alpár, Hoepman and Vullers](https://eprint.iacr.org/2015/237) trade a limited amount of anonymity for a fast check, and [Emura and Hayashi](https://eprint.iacr.org/2019/064) give a revocable group signature whose cost of verification does not grow with the group. Reverse lookup suggests another route, which we only sketch. A signature would be a fresh context that binds the message, a tag, and a simulation-extractable proof that the tag's key is certified. A verifier that holds or authenticates the table $D$ of revoked keys could then check revocation locally, in polylog time.

## 3. Reverse lookup in a ledger

We start from a simple ledger with a nullifier for each epoch, in which a spender clears a note one epoch at a time. Then we add tags, so that a helper can clear a long range at once.

### 3.1 The base ledger

The epochs are $0,\ldots,T-1$, with $T=2^h$, and about $n$ inputs are spent in each. A chain has a *frontier* $U$, such that the epochs below $U$ are over and final. It never exceeds the current epoch.

A note has a commitment $cm$ at position $pos$, created in its *birth epoch* $s_0$. Through $H$, the commitment binds a spend key, a string $\psi$ and the hash $`F_{nk}(\mathrm{addr})`$. Here $nk$ is the owner's nullifier key, which is used only as a key of $F$. The *note key* $k$ and the note's nullifier for epoch $y$, on the network $net$, are

```math
k=F_{nk}(\psi,cm,pos),\qquad\tau_y=F_k(\mathrm{tag},net,y).
```

Upright words such as $\mathrm{addr}$ and $\mathrm{tag}$ separate domains. A dummy input has value zero, a fresh $k$, and different domain separators throughout. Its proof shows the zero value, and that its nullifiers are derived from its $k$ under those separators.

**Spending.** A *version* is one signed and proved instance of a spend. It names an *anchor*, the recent block against which it is proved, and we write $f$ for that block's frontier. It also names an *expiry* $x$, with $`f\le x<f+\mu`$ and $`x<T`$. We take $\mu=2$, so its *window* $[f,x]$ is one or two epochs. The version shows the nullifiers $\tau_f,\ldots,\tau_x$, and can be included after its anchor in any epoch $t$ of its window.

**Recent epochs.** Validators keep a set $`\mathrm{Set}_y`$ of nullifiers for each epoch $y$, for as long as $y+\mu$ exceeds the current epoch $t$. They process inputs in order. They reject an input if $`\tau_y\in\mathrm{Set}_y`$ for some $y\in[f,t]$, and otherwise insert $\tau_t$ into $`\mathrm{Set}_t`$.

**Older epochs.** When the frontier passes $y$, the ledger registers the root of the *epoch tree* of $y$. This is $`\mathrm{Set}_y`$ as a sorted Merkle tree, with $y$ in the hash of each leaf. A value is shown to be absent by a *gap*, a pair of adjacent leaves on either side of it.

The proof for a real input shows that the note is under the anchor, and that $k$ and the nullifiers are derived as above. It also moves a *pointer* $z$, whose meaning is that the note was not spent in any epoch below $z$. The pointer starts at $s_0$ and must end with $z\ge f$. In the base ledger it moves only by *read steps*. A read step takes an epoch $y\le z$ whose tree was registered at or before the anchor, shows a gap for $\tau_y$ in that tree, and sets $z=y+1$.

Two error terms belong to the base ledger. The first, $`\varepsilon_{auth}`$, bounds the probability that a valid version of an honest note appears, on any fork, whose signed data the owner did not sign. The second, $`\varepsilon_{zk}`$, bounds the advantage in noticing that the proofs, signatures, value commitments and ciphertexts of honest versions have been simulated without the note. Those are everything in a version except its nullifiers and the tags that we are about to add. We put

```math
\delta=\varepsilon_{ext}+\varepsilon_{cr}+\varepsilon_{auth}.
```

**The linear-work claim.** Each note here needs its own read step for each epoch. It is tempting to guess that healing forces this much work even when the history is stored, and even for a helper that is given keys. We call this guess the *linear-work claim*, and Theorem 3(d) will refute it.

> Suppose that a ledger has no third-party secret, versions of polylog size, and unlimited two-epoch healing: two epochs after any drop, a fresh version can be included, unlinked. Then a helper that is given the keys of $u$ notes in the clear needs work $uL/p'$ to clear them against the $nL$ entries of $L$ epochs, for some fixed polynomial $p'(\lambda,\log N)$.

The statement counts only the helper's work, lets the helper see which keys it finds, and says nothing about requests made after a spend is included. Without the clause on healing, hashes would already refute it. With [one static nullifier per note](../sets/static-nullifier-exclusion.md), the helper sorts the entries and looks up one value for each note.

### 3.2 Adding tags

If a note had just one key for its tags, a helper that was given the key would recognize all its future spends. The owner needs to hand over the past and keep the future. A key for each epoch would allow that, but would bring back $uL$ keys. So we arrange the epochs in a binary tree, and give the note a key for each node.

Take eight epochs. A version that expires in epoch 5 carries four tags, under the keys of the four nodes above that epoch: $[5,6)$, $[4,6)$, $[4,8)$ and $[0,8)$. An owner who wants the range $[1,6)$ searched hands over three keys, for $[1,2)$, $[2,4)$ and $[4,6)$. Any version that expired in this range has a tag under one of them, in our case $[4,6)$. A version that expires in epoch 6 or 7 uses none of them.

In general, a *node* $B=(l,a)$ at level $0\le l\le h$ is the interval of epochs $[a2^l,(a+1)2^l)$, and its key is

```math
s_B=F_k(\mathrm{node},pp,B).
```

**Lemma 1 (covering a range).** Let $h\ge 1$. The maximal nodes inside a range $[c_0,c)$ partition it, and there are at most $2h$ of them.

*Proof.* Each epoch of the range is a node of level 0 inside it, and the nodes over an epoch are nested, so it lies in exactly one maximal node. If the range is everything, the root alone is maximal. Otherwise a maximal node at level $`l<h`$ has a parent that meets the range and is not inside it, so the parent contains $c_0-1$ or $c$. There are at most two such parents at level $l+1$, and each has at most one child inside the range. ∎

The ledger gains four things. Tag and Rec are those of either scheme of Section 2.

**Blobs.** Every input, even a dummy, carries a *blob*: the tags $\mathrm{Tag}(s_B,x)$ for the $h+1$ nodes $B$ that contain its expiry $x$, with $x$ as the context. The version's proof shows Form for each tag, under the keys derived from $k$, so a spender cannot substitute junk. The blob is signed, and on inclusion it is archived under $x$. When the frontier passes $x$, consensus registers a root of all the blobs archived under $x$.

**Requests.** An owner sends a helper the keys of some nodes that end at or below $U$. Keys must not be handed over ahead of time, since they would identify every later version that expires in their nodes.

**Facts.** The helper puts the keys that it has received for a node $B=(l,a)$ into one table, and runs Rec on the level-$`l`$ tag of every blob in $B$. A key that Rec outputs is *hit*. The helper then proves a *fact*, which gives a verdict on each key in a form that only a holder of that key can read.

A fact is a zero-knowledge argument. Its statement consists of $pp$, the node $B$, the registered blob roots of all the epochs $x\in B$ that have the parameters $pp$, a fresh $\ell$-bit nonce $\rho$ and a root $R$. It shows that there are a set of keys $S$ and bits $b_s$ such that:

- $S$ has at most $`u_{max}`$ keys, and $D=\mathrm{Prep}(S)\ne\bot$.
- $b_s=1$ exactly if $\mathrm{Rec}^D$ outputs $s$ on the level-$`l`$ tag of some blob under these roots, when run with the epoch $x$ of that blob's root as the context.
- $R$ is the root of the sorted leaves $F_s(4+b_s,pp,B,\rho)$, for $s\in S$.

The bound on $S$, which we take to be a power of two, matters because the search has a fixed number of steps, and could miss a row of a larger table. A helper with more keys for a node splits them over several facts. Validators accept a fact only once the frontier has passed every epoch of $B$, so that no root is missing. They check it, and append $H(pp,B,\rho,R)$ to a tree of facts. Since $B$ is public, honest helpers register all the nodes of a batch on a fixed schedule, and pad their tables to a power of two with random keys.

**Fact steps.** A spender's proof can now move its pointer in a second way. A *fact step* takes some $c_0\le z$, and any nodes that together cover $[c_0,c)$. For each of them it recomputes from $k$ the leaf $`F_{s_B}(4,pp,B,\rho)`$, which means "not hit", and shows that leaf under a fact registered before the anchor. Then it sets $z=c-\mu+1$. The pointer stops short of $c$ because blobs are archived by expiry: a version included in epoch $c-1$ might expire in epoch $c$, outside the range that was searched.

The parameters may change over time. They are a consensus function of the expiry epoch, announced $\mu$ epochs ahead and the same on all forks. A node's key and its fact both name $pp$, and cover only those of its epochs that have these parameters. So a fact step must show each epoch $e$ of its range inside a node whose key and fact name the parameters of $e$. It may mix nodes from several batches and parameter sets. Steps are padded to a single shape, with $2h$ leaves for each batch or parameter set that is allowed.

### 3.3 Security, wallets and scheduling

For privacy, we ask that a new version not reveal which of two notes it spends, even to an attacker who has served as helper to both and has seen any number of their dropped versions.

In the game, the attacker runs all miners, helpers, payers and other owners. Two honest notes, numbered 0 and 1 and of the same value, are fixed at the start; letting the attacker choose them later costs a factor for guessing its choice. It has three oracles for each honest note $i$, whether one of these two or another:

- $\mathrm{Req}(i,B)$ returns the node key $s_B$.
- $\mathrm{Show}(i,y)$ returns the nullifier $\tau_y$.
- $\mathrm{Ver}(i,\text{chain},x,\text{effects},\text{steps})$ runs the given steps on a valid chain. It returns a version with expiry $x$, for a transaction with the given effects, or $\bot$ if a step fails. The effects fix every output, change included.

Fact steps use nodes that have been requested, and Merkle paths that the attacker supplies. The challenger answers read steps from the chain itself, which models a private read. A read that leaks its nullifier is modeled by a call to Show.

For the challenge, the attacker gives one chain, one expiry, one set of effects, and a list of steps for each of the two notes. If both lists succeed, it receives the version of note $b$, for a random bit $b$. From then on, Ver returns $\bot$ for both notes on any chain that includes this version, where versions are identified by their signed data. The attacker outputs a guess $b'$, and its advantage is $|\Pr[b'=b]-\frac{1}{2}|$.

One restriction rules out the trivial wins. Let $[f,x]$ be the window of the challenge. At no time, for either note, may the attacker call Req on a node that contains $x$, Show on an epoch in $[f,x]$, or Ver with a window that meets $[f,x]$. It can check this for itself, so we take the restriction to hold whatever the oracles answer.

**Theorem 3 (the ledger with reverse lookup).** Assume the tools of Section 1.

(a) *No double spend.* Even if all helpers are malicious, the probability that two versions of one note are included on one chain is at most $`\varepsilon_{ext}+\varepsilon_{cr}`$.

(b) *No blocking.* Suppose that no version signed by an honest note's owner is included. Then except with probability $\delta$, no validator's set and no epoch tree holds a nullifier of the note, and no fact marks one of its node keys as hit. So the note can be spent given one honest copy of the epoch trees, or one honest helper that has the blobs and the latest epoch trees.

(c) *Privacy and healing.* The advantage in the game is at most

```math
\delta+\varepsilon_{zk}+4\varepsilon_{prf}+2T(h+1)\varepsilon_U,
```

where $\varepsilon_U$ is taken for $Q\le T$ contexts per key. With the bound of Theorem 1, the last term multiplies $`\varepsilon_{lock}+\varepsilon_{cpa}`$ by $2T^2(h+1)$. A direct argument does better for Construction 1: if $`n_{pp}`$ parameter sets are in use, that term can be replaced by

```math
2T(h+1)\varepsilon_{prf}+n_{pp}(h+1)(\varepsilon_{lock}+\varepsilon_{cpa}).
```

(d) *Work.* A helper searches $`u\le u_{max}`$ ranges, inside $L$ epochs that hold $M=nL$ blobs, which clears each range but its last $\mu-1$ epochs, in time $`(u^{1+\epsilon}+M)\,p`$, for a fixed polynomial $p(\lambda,\log N)$. This includes its proofs. Versions and requests have polylog size. Searching $\mu-1$ more epochs clears all $L$ and at most doubles $M$. For every $p'$, the time is still below $uL/p'$ once $u>4np'p$ and $L>2u^{\epsilon}p'p$. So the linear-work claim is false.

*Proof of (a).* Extract all the witnesses, and suppose that there is no collision. Then a note determines $nk$ and $\psi$, and hence $k$ and $s_0$. We claim that the pointer means what it should: if a proof reaches $z$, then any version of the note included on this chain is included in an epoch $t\ge z$. A version is included after its anchor, and the anchor holds the note, so $t\ge s_0$. That starts the induction.

For a read step, $t\ge z\ge y$ by induction. The tree of epoch $y$ was registered after that epoch, so it holds every nullifier inserted during it. The gap then gives $t\ne y$, and so $t\ge y+1$.

For a fact step, suppose that $`z\le t<c-\mu+1`$, and let $x$ be the included version's expiry. Then $`c_0\le t\le x\le t+\mu-1<c`$, so $x$ lies in one of the step's nodes $B$, shown with the parameters of $x$. The blob root of $x$ was registered after epoch $x\ge t$, so it holds this version's blob, whose tag for $B$ has a Form witness for $(s_B,x)$. The leaf that the step shows equals some leaf $`F_{s'}(4+b_{s'},pp,B,\rho)`$ of the fact, so $s'=s_B\in S$ and $`b_{s_B}=0`$. But by (C), Rec outputs $s_B$ on that tag, so $`b_{s_B}=1`$. This contradiction proves the claim.

Now let two versions of a note be included, the first in epoch $t_1$ and the second in $t_2\ge t_1$. Applied to the second version's proof, the claim gives

```math
t_1\ge z_2\ge f_2>x_2-\mu\ge t_2-\mu.
```

So the second version shows $`\tau_{t_1}`$, while validators still keep $`\mathrm{Set}_{t_1}`$, which holds it. They reject the second version. ∎

*Proof of (b).* Again extract, and suppose that there is no collision. If $`\mathrm{Set}_y`$ holds the note's $\tau_y$, then an included input showed it. That input's extracted key $k'$ equals $k$, and the input is real.

A hit on $s_B$ needs a tag with $`chk=F_{s_B}(2,x)`$ in an archived blob. That tag's Form witness gives $`chk=F_{s'}(2,x)`$, with $s'$ derived from its input's key $k'$. So $s'=s_B$, and again $k'=k$, with the domain separator of a real input.

In both cases $k'=k$ determines $(nk,\psi,cm,pos)$, so a valid version of this very note is included. Except with probability $`\varepsilon_{auth}`$, the owner signed it.

Nor can malicious requests stop an honest helper. It keeps one copy of a key that arrives twice and computes each row from the row's key, Prep refuses only on a collision, and the bound on binary search holds in the worst case. ∎

*Proof of (c).* We first make Ver's refusals independent of the notes' secrets, and then make the challenge independent of $b$.

In Game 1, a read step at $y$ that meets the public conditions fails exactly if the chain includes, in epoch $y$, a version that Ver output for this note. This costs at most $\delta$, by the argument of (b) applied, with real proofs, to the chain of the first call on which the games differ. Fact steps are already decided by keys that the attacker has seen and paths that it supplied.

In Game 2, everything in the versions except nullifiers and blobs is simulated, which costs $`\varepsilon_{zk}`$.

In Game 3, random functions replace $`F_{nk}`$ for the one or two owners, and then $`F_{k_0}`$ and $`F_{k_1}`$, which costs $`4\varepsilon_{prf}`$. The notes have different positions, so $k_0$ and $k_1$ are independent. All the nullifiers and node keys of both notes are now independent and uniform.

To apply (U) we need keys that stay hidden, and which keys those are depends on the expiry $X$ of the challenge. So we treat each possible expiry $x$ separately. Let the experiment $A_x$ run Game 3. If $X=x$, it outputs 1 exactly when $b'=b$, and otherwise it outputs a random bit. It stops early, with a random bit, if a node containing $x$ is requested for either note, since then $X\ne x$ by the restriction. We have

```math
\Pr[b'=b]-\tfrac{1}{2}=\sum_x\left(\Pr[A_x=1]-\tfrac{1}{2}\right).
```

Since $x$ determines $pp$ on all forks, the two notes have $2(h+1)$ keys for nodes that contain $x$. The experiment $A_x$ uses these only through $\mathrm{Tag}(s_B,\cdot)$, so we can apply (U) to each. The challenge then consists of uniform nullifiers and samples of Sim, which by the restriction occur nowhere else, and every refusal is decided without $b$. So $\Pr[A_x=1]=\frac{1}{2}$ in this last game, and summing over the $T$ values of $x$ gives the bound.

For the sharper bound, let Game 4 be Game 3 with fresh uniform targets, check values and randomness in the $h+1$ tags of the challenge. To compare the two games, fix $x$ as above, replace $F$ under the $h+1$ keys of note $b$ by random functions, make the change, and put $F$ back. If $X=x$, no other tag of the note has the context $x$, so the change itself is free, and the total cost is $`2T(h+1)\varepsilon_{prf}`$. In Game 4 a reduction can hold all the keys, and needs no guess of $x$. For each parameter set in turn, the two steps in the proof of Theorem 1 make each tag of a challenge with those parameters a sample of Sim. The challenge is then independent of $b$, as before. ∎

*Proof of (d).* Let $u_B\le u$ be the number of keys for node $B$. By Lemma 1, $\sum_Bu_B\le 2hu$, so $\sum_Bu_B^{1+\epsilon}\le 2hu^{1+\epsilon}$, which bounds the preprocessing. A blob lies in $h+1$ nodes, so Rec runs at most $(h+1)M$ times. Proving is quasi-linear in this RAM time. A version has $h+1$ tags and a succinct proof, of polylog size however many steps it makes. Under the two conditions, $2Mp$ and $u^{1+\epsilon}p$ are each below $uL/(2p')$.

The ledger meets the hypotheses of the linear-work claim. No third party holds a secret other than the keys handed to it, and parts (a) to (c), with Lemma 2 below, give its security and its healing. ∎

#### Keeping to the restriction

Theorem 3(c) protects a version as long as the wallet never hands over a key that covers its expiry, or shows a nullifier of its window anywhere else. For the requests and reads that come before signing, a fixed rule ensures this, with nothing to remember.

**Lemma 2 (earlier requests and reads need no memory).** Suppose that the value of $U$ that a wallet uses is never above the current epoch, which it checks against a clock. Let wallets request only nodes that end at or below $U$, and reveal $\tau_y$ outside a version only for $y\le U-\mu$. Then for any version that can still be included in the current epoch or a later one, no node requested earlier contains its expiry, and no nullifier so revealed belongs to its window. Also, two versions whose anchors have frontiers at least $\mu$ apart share no nullifier and no context.

*Proof.* If a version can be included now, its expiry $x$ is at least the current epoch, which is at least every value of $U$ used so far. A requested node holds only epochs below $U$. For the nullifiers, $f>x-\mu\ge U-\mu$. And if $f'\ge f+\mu$, then $`x<f'`$, so the windows $[f,x]$ and $[f',x']$ are disjoint. ∎

So a spend anchored at the current frontier must make its last $\mu-1$ reads privately, by downloading the epoch's $n$ nullifiers or by PIR. Theorem 3(d) does not count that cost. With $\mu=2$, a spend anchored one frontier back needs no private read, but lives only to the end of epoch $U$. That choice is visible unless all wallets make it.

The rule leaves three things out, which we state for $\mu=2$. A restored or cloned wallet that signs within two epochs of a dropped version can be linked to it. A later request can expose a version that has since expired, as Lemma 4 will show. And a later read may show a nullifier from the window of an expired version, which ties the reader to that version. A retry anchored two frontiers after a drop does this for the first epoch of the dropped window, unless it reads that epoch privately.

#### What a helper's facts reveal

The helper itself sees keys and hits. Its facts keep the hits on honest keys from everyone else.

**Lemma 3 (what outsiders see of an honest helper).** Let an honest helper hold $Q_k$ keys that the attacker never receives, each a node key of an honest note or a padding key, and $Q_a$ keys sent by the attacker. Let it prove $Q_f$ facts, whose arguments have total zero-knowledge error $`\varepsilon'_{zk}`$, and let $Q_n$ count the honest owners and notes. Then its statements, its arguments and all its leaves are within

```math
\varepsilon_{ext}+\varepsilon_{cr}+\varepsilon'_{zk}+\varepsilon_{zk}+Q_n\varepsilon_{prf}+Q_k\varepsilon_U+(Q_f^2+Q_k^2+Q_kQ_a)2^{-\ell}
```

of a view computed efficiently from the nodes $B$, the sizes of the tables, the chain and the attacker's own keys. This holds jointly with the replacement of the $Q_k$ hidden keys' tags by simulated ones.

*Proof.* First compute $b_s$ by testing whether some tag has $chk=F_s(2,x)$. Given extraction and no collision, this is the same bit. A hit implies the test, and the test forces the tag's Form witness to be for $s$, so that (C) gives a hit. Likewise, detect a repeated key by comparing the values $F_s(4,0)$.

Next, simulate the facts' arguments and the versions, and make the node keys independent. The bit for one of the attacker's keys now depends on no honest row. For a hidden key, the test is a comparison with the first field of $\mathrm{Tag}(s,x)$, so the key is used only through the oracles of (U). Apply (U) to each hidden key. The total probability that one is then taken for another key is at most $(Q_k^2+Q_kQ_a)2^{-\ell}$. Unless a nonce $\rho$ repeats, each hidden key's leaf is a fresh uniform string, whatever its bit. The leaves are sorted by value, so their order adds nothing. ∎

The lemma covers the helper's output. What owners do next, such as when they spend, is another matter.

#### A wallet restored from its seed

We would like wallets to be *stateless*, with [files that are only a cache](../../goals.md#r39) and may be lost or copied. Here a wallet that loses its files keeps its funds, but it can lose privacy. It no longer knows which of its notes are spent. If it asks a helper to clear one that is, it hands over the very key that finds the spend.

**Lemma 4 (requests from a restored wallet).**

(a) A helper that holds a note's keys for nodes covering $[c_0,c)$ always recognizes every version of the note with expiry in $[c_0,c)$, whether dropped or included.

(b) Let a wallet that has only its seed decide, after any interaction, whether to send such a request. Suppose that it sends it with probability at least $1-\varepsilon$ when no version is included, and at most $\eta$ when one is. Then its decision is a test of whether the note is spent, with errors $(\varepsilon,\eta)$. If it sends the request with probability $\eta$ when a version with expiry in the range is included, then with probability $\eta$ the helper links that version to all the dropped ones in the range.

(c) Let every version carry a memo that names the note to its owner. Let a wallet take $U$ no larger than the chain's frontier, request only nodes that end at or below $U$, scan all the memos of the epochs below $U$, checking against the chain that none is missing, and send no request for a note that they name. Then no request by any restored or cloned copy of the wallet covers a version that is or will be included.

*Proof.* (a) The helper tests whether $`chk=F_{s_B}(2,x)`$, for its node $B$ that contains $x$. (b) The test outputs "unspent" if the request is sent. The last claim follows from (a). (c) A covered version has $`x<U`$. So it was included, if at all, in an epoch below $U$, and the wallet saw its memo. ∎

So before it can safely ask for help, a restored wallet has to learn privately whether the note is spent. We know two ways. It can make one private read for each epoch of the note's age, which brings the work outside the circuit back to $uL$. Or it can scan $n$ memos per epoch. Whether this ledger admits a cheaper test is open.

Three more limits apply to any wallet. Requests for overlapping ranges can share keys, and the helper then links them. A helper that recognizes a dropped version can single out that note and refuse to serve it. And one lost blob blocks the facts of all the nodes above it, for everyone. In the last two cases the wallet falls back on read steps, so the epoch trees have to be stored as well as the blobs.

#### A schedule for helpers

The saving comes from searching a range once for many notes, so a helper has to collect requests into batches, and owners have to wait. A natural schedule searches long ranges rarely and short ranges often. An old note first joins a long batch. That leaves it behind only by the time that the batch took, which a shorter batch can cover, and so on.

**Proposition 1 (a steady schedule).** Let $K\ge 4$ be a power of two, measure time by the frontier $U$, and let each epoch have at most $n$ blobs. Suppose that at time $t$ a note's keys have been searched for in the epochs below $z$, and that its *lag* $t-z$ exceeds $2K$. Its wallet sets

```math
i=\lceil\log(t-z)\rceil,\qquad P=2^i/K,\qquad c=P\lfloor t/P\rfloor,
```

and requests the range $[\max(0,c-2^i),c)$ in the batch $(i,c)$. That batch's table closes at time $c+P$, and its search is finished by $c+2P$. The wallet repeats such rounds until the lag is at most $2K$.

Then the total wait is below $`4\,\mathrm{age}/(K-2)`$, where the age is the initial lag. At most $2K+\mu-1$ read steps remain. If no batch has more than $`u_{max}`$ notes, each helper runs Rec at most $Khn$ times per epoch.

*Proof.* We have $c-2^i\le t-(t-z)=z$, so the ranges join without a hole. One fact step uses their union, so the pointer is set back only once. A round waits at most $2P$ and leaves a lag of $2P$. This is a power of two, so the next round has $2P/K$ in place of $P$. The waits therefore sum to less than $2P/(1-2/K)=2^{i+1}/(K-2)$, and $`2^i<2\,\mathrm{age}`$.

All the notes of a batch share one range, which its nodes partition. So a batch runs Rec on at most $2^in$ tags in $P$ epochs, which is $Kn$ per epoch. There are at most $h$ values of $i$. ∎

For example, take $K=16$ and a note that is 100 epochs old, or about a year. Then $i=7$ and $P=8$. One round is enough, and the owner waits at most 16 epochs, or about two months, to be left with 17 read steps. Batches end at public multiples of $P$, so a spend made as soon as its batch ends hints at the note's age.

If healing may be slower, hashes alone can avoid a read per epoch, and much more cheaply. [Routed nullifiers](../sets/routed-nullifiers.md) heal in 129 epochs and, if their trees are built on time, need at most 7 lookups for notes up to 252 epochs old. Or, as a sketch, let a note of age about $2^i$ be spendable in only one epoch of every $2^i/K$, chosen by a PRF. We expect it to wait $O(\mathrm{age}/K)$ epochs, as in Proposition 1, and to make $O(K\log T)$ reads. What reverse lookup adds, for all its cost, is that a dropped spend can be retried promptly and stay unlinked.

## 4. Labels released on inclusion

Our second idea aims at an ordinary lookup. Suppose that a note had one *label* for a whole span of epochs, and that a public table listed the labels of the notes spent in that span. One absent label would then clear the note for all those epochs.

The difficulty is to fill the table. If a spend simply showed its label, then a dropped spend and its retry would show the same one. So the spend has to hand over its label in a form that opens only on inclusion, with no third party holding a secret. The way out is to let the label depend on the history. Someone who holds a dropped spend can always imagine a fork that includes it, and compute the label there. But that is the label for that fork, and it will say nothing about the label on the real chain.

Lattices can do this. Write $[M]$ for an LWE sample $s^TM+\text{noise}$ under the note's secret $s$. Samples can be added, and multiplied by short matrices, and rounding usually removes the noise. Start with one epoch. Its nullifiers can be hashed to a matrix $L$, in such a way that a spend's *release key* lets anyone compute

```math
[L]\quad\text{if its nullifier is included},\qquad[L-V]\quad\text{if it is not},
```

where $V$ is a fresh random matrix. The label is essentially $s^TL$, rounded. An included spend gives it away, while a dropped one falls short by $[V]$, a sample that nobody has seen.

Now take two epochs, with matrices $L_0$ and $L_1$. Let $G^{-1}(X)$ be the short matrix of the digits of $X$, and $G$ the gadget matrix that recombines them. Our *chain scheme* takes $P=L_0G^{-1}(L_1)$ as the digest of both epochs, by the rule of the tree PRF of [Banerjee and Peikert](https://eprint.iacr.org/2014/074). A spend included in the first yields $[L_0]$, and so $[P]$. A spend included in the second yields only $[L_1]$, so its key also carries $[L_0-G]$, which the wallet can compute because the first epoch is over:

```math
[L_0-G]\,G^{-1}(L_1)+[L_1]=[P].
```

There is a trap here. Together, $[L_0]$ and $[L_0-G]$ give $[G]$, from which $s$ can be read off. So in this scheme a wallet must never release a key after its own spend has been included.

Each further epoch multiplies the noise, so keys grow with the span. Our second scheme, the *ratchet*, rounds after every epoch and derives the next secret from the result. Its keys have the same size for any span, but a wallet has to step through every epoch.

A release key is a kind of key for a *constrained PRF*: it evaluates the labels only on histories that include its nullifier. [Brakerski and Vaikuntanathan](https://eprint.iacr.org/2015/032) build such PRFs from lattices for general circuits and one constrained key, and [Banerjee et al.](https://eprint.iacr.org/2015/180) for prefixes. [Abram, Malavolta and Roy](https://eprint.iacr.org/2026/741) make the owner's evaluation depend only on the constraint's depth, under a variant of LWE, and [Cheng and Goyal](https://eprint.iacr.org/2026/1874) allow many keys for compute-and-compare constraints. We too need many keys, one for each dropped spend.

### 4.1 Definition

Sections 4 and 5 give most letters new meanings. Fix a number $g$ of epochs, and call their indices $0,\ldots,g-1$ *places*. A *node* $n$ of depth $i+1\le g$ is now a history $(S_0,aux_0,\ldots,S_i,aux_i)$, where $S_j$ is the set of $\ell$-bit nullifiers included at place $j$, and $aux_j$ is any other public data. Histories can fork, so the nodes form a tree. Its root is the empty history $\emptyset$, and $n^{-}$ is the parent of $n$.

Each node has a public deterministic digest $\mathrm{Dig}(n)$. A note key $k$ determines nullifiers $`\tau_0,\ldots,\tau_{g-1}`$, and from digests it computes two more things. Each node but the root has a label $\mathrm{Lab}(k,n)$. Each node of depth $`i<g`$ has a release key $rk=\mathrm{Rel}(k,n)$, for a spend in the next epoch, which is place $i$. An NP relation Form says that a release key is well formed for $(k,n)$, and a public algorithm $\mathrm{Der}(rk,n')$ derives a list of candidate labels.

A node is *clean* if $\tau_j\notin S_j$ at all its places. Otherwise it is *first unclean at* the least $i$ with $\tau_i\in S_i$. We ask for two properties.

- *(R) Release.* Let $rk$ have a Form witness for $(k,n)$, with $n$ of depth $i$. If $n'$ properly extends $n$ and has $\tau_i\in S_i$, then $\mathrm{Lab}(k,n')\in\mathrm{Der}(rk,n')$.
- *(PR) Pseudorandomness.* An attacker adaptively asks for nullifiers, and for Lab and Rel at any nodes, where Rel answers $\bot$ at unclean nodes. It has advantage at most $`\varepsilon_{PR}`$ in telling the real answers from those of the following ideal world.

The ideal world has independent random tapes $`z_0,\ldots,z_{g-1}`$, which are also independent of the public oracles. The nullifier $\tau_i$ is uniform. It, all the release keys of place $i$, and the labels of the nodes first unclean at $i$ are efficient functions of $z_i$ and public data. The labels of clean nodes are uniform and independent. So keys of different places and clean labels cannot be linked, on any number of forks.

### 4.2 Hashing an epoch to a matrix

Let $q=p\Delta$ be a power of two, $d$ the LWE dimension, and $\chi$ a noise distribution bounded by $B$. For a secret $`s\in\mathbb{Z}_q^d`$, we write $`[M]_b`$ for a vector $s^TM+e$ with integer noise $`\Vert e\Vert_{\infty}\le b`$. Then $`[M]_b+[M']_{b'}=[M+M']_{b+b'}`$, and $`[M]_bZ=[MZ]_{b\gamma}`$ if the integer matrix $Z$ has columns of $\ell_1$ norm at most $\gamma$.

We use two gadget matrices, $`G\in\mathbb{Z}_q^{d\times m}`$ and $`\tilde{G}\in\mathbb{Z}_q^{d\times\tilde{m}}`$, whose bases are powers of two. They have fixed, canonical digit maps, with $`G\,G^{-1}(X)=X`$ and $`\tilde{G}\,\tilde{G}^{-1}(X)=X`$, and column norms at most $\gamma\ge 2$ and $\delta_0$ respectively. The second has $\theta\ge 3$ digits.

A node is named by the running hash $\omega(n)=H(\omega(n^{-}),aux,\text{hash root of }S)$, with $\omega(\emptyset)=H(pp)$. Here $S$ and $aux$ are the node's last. The root is that of a Merkle tree under $H$ with separate domains for leaves and inner vertices, so that two nodes with one $\omega$ give a collision of $H$.

There are three random oracles, always evaluated outside any circuit. The first gives matrices $`A_{i,1},\ldots,A_{i,\ell}\in\mathbb{Z}_q^{d\times\tilde{m}}`$ from $(pp,i)$, and the second gives a matrix $V(n)$ from $(pp,\omega(n))$. The third, RO, gives a shift $`r(n)\in\mathbb{Z}_q^w`$ that is added before rounding, and $Q_r$ counts all queries to it.

Let $`\varepsilon_{lwe}`$ be the advantage against LWE with parameters $(d,q,\chi)$, a uniform secret, and one sample for each column of the $`A_{i,j}`$ and of each queried $V$. The schemes also have a *ring form*, in which all matrices are block-negacyclic and the digit maps act on coefficients. Every step is then the same, and the assumption is Ring-LWE.

To turn the last set $S_i$ of a node $n$ into a matrix, we build a second tree, using the matrix-read gate of [Dong et al.](https://eprint.iacr.org/2024/897) (Theorem 4.8 and Appendix A). [Döttling et al.](https://eprint.iacr.org/2023/404) earlier used a different lattice tree to build laconic encryption.

Take the binary tree on all $\ell$ bits of a nullifier. A leaf in $S_i$ has value 0, and an empty subtree has value $\tilde{G}$. Any other vertex, which branches on bit $j$ to children with values $X_0$ and $X_1$, has value

```math
X_0+A_{i,j}D,\qquad D=\tilde{G}^{-1}(X_1-X_0).
```

Let $\mathrm{Rt}(n)$ be the value at the top, and put $W(n)=\tilde{G}^{-1}(V(n))$ and $L(n)=\mathrm{Rt}(n)W(n)$.

The release key for a nullifier $\tau$ holds one sample for each bit $\tau^{(j)}$, namely $`c_j=[A_{i,j}-\tau^{(j)}\tilde{G}]_B`$. These do not depend on $S_i$. Once the tree is built, anyone can compute $\eta(n)=\sum_jc_jD_j$, over the non-empty inner vertices on the path to $\tau$. Put $\beta=\ell B\delta_0^2+B$.

**Lemma 5 (reading the tree).** $\eta(n)W(n)$ is $`[L(n)]_{\beta-B}`$ if $\tau\in S_i$, and $`[L(n)-V(n)]_{\beta-B}`$ otherwise.

*Proof.* Since $\tilde{G}D=X_1-X_0$, a vertex has value $`X_b+(A_{i,j}-b\tilde{G})D`$ for both $b=0$ and $b=1$. So the sum along the path telescopes:

```math
\sum_j(A_{i,j}-\tau^{(j)}\tilde{G})D_j=\mathrm{Rt}-X_{\tau},
```

where $`X_{\tau}`$ is 0 if $\tau\in S_i$, and $\tilde{G}$ otherwise. Hence $`\eta=[\mathrm{Rt}-X_{\tau}]_{\ell B\delta_0}`$. Multiply by $W$, and use $\tilde{G}W=V$. ∎

We can do without the multiplication by $W$, which we call the $W$ *layer*, by giving empty subtrees the value $V(n)$ and putting $L=\mathrm{Rt}$. This is not circular, since $\omega$ and $V$ do not depend on this tree's values. Lemma 5 then holds for $\eta$ itself, with the smaller $\beta=\ell B\delta_0+B$. So do the proofs below, with $\theta\ge 2$, since they use the tree only through that lemma. The price is that the tree's values are as wide as $V$, and can be computed only after $S_i$ is closed.

Finally, write $`\lfloor v\rfloor_{\Delta}\in\mathbb{Z}_p^w`$ for $\lfloor v/\Delta\rfloor\bmod p$ in each coordinate. Noise changes this only near a multiple of $\Delta$, and there Der will list both possibilities.

**Lemma 6 (rounding).** Let $v=x+e$, for integers $x$ and $e$ with $|e|\le E$ and $2E\le\Delta$.

(a) $\lfloor x/\Delta\rfloor$ is $\lfloor(v-E)/\Delta\rfloor$ or $\lfloor(v+E)/\Delta\rfloor$.

(b) These two differ only if $x\in[b\Delta-2E,b\Delta+2E)$ for some integer $b$.

(c) $\lfloor v/\Delta\rfloor\ne\lfloor x/\Delta\rfloor$ only if $x\in[b\Delta-E,b\Delta+E)$ for some integer $b$.

*Proof.* (a) $x$ lies between $v-E$ and $v+E$, which are at most $\Delta$ apart. (b) They differ only if $`v-E<b\Delta\le v+E`$. (c) Either $`v<b\Delta\le x`$ or $`x<b\Delta\le v`$. ∎

### 4.3 The chain scheme

Let $V$ have $m+w$ columns. The first $m$, which we call *left*, carry the product forward, and the last $w$, called *right*, are set aside for the label. Put

```math
P(\emptyset)=G,\qquad Z(n)=G^{-1}(L(n)),\qquad(P(n)\mid\Lambda(n))=P(n^{-})Z(n).
```

The digest is $(\omega,P,\Lambda)$, and the shift is $r(n)=\mathrm{RO}(pp,\omega(n),\Lambda(n))$.

The sample of $P-G$ in a key is *flooded*: its noise is roughly $\Phi$ times larger than the terms that the proof will need to hide in it. At place $i$ its bound $\phi_i$ is the largest power of two with $\phi_i\le\Phi\beta\gamma^{i-1}$. All the noise in Der will stay within $E=(\Phi+1)\beta\gamma^{g-1}$, and we leave a margin of $\kappa\ge 3$ bits by taking $\Delta\ge 2^{\kappa}wE$.

- *Secrets.* The nullifier $\tau_i$, the secret $s$ and the noise in the $c_j$ of place $i$ come from $F_k$, on the inputs $(\mathrm{tag},i)$, $(1,pp)$ and $(2,pp,i)$.
- *Lab.* The label is $`\mathrm{Lab}(k,n)=\lfloor s^T\Lambda(n)+r(n)\rfloor_{\Delta}`$.
- *Rel.* At a node $n$ of depth $i$, output $`(\tau_i,c_1,\ldots,c_{\ell},y)`$, with $y=s^T(P(n)-G)+f$. The noise $f$ is uniform in $[-\phi_i,\phi_i)^m$, and comes from $F_k(3,pp,\omega(n),H(P(n)))$. For $i=0$, put $y=0$.
- *Form.* It holds if $\tau_i$ and $s$ are derived from $k$, and the noise bounds $B$ and $\phi_i$ hold exactly, against this $P(n)$.
- *Der.* Let $`n_{i+1},\ldots,n_J=n'`$ be the nodes on the way to $n'$, indexed by depth. Put $`a_{i+1}=yZ(n_{i+1})+\eta(n_{i+1})W(n_{i+1})`$, and then $`a_{j+1}=\mathrm{left}(a_j)Z(n_{j+1})`$. With $v=\mathrm{right}(a_J)+r(n')$, list all the vectors whose coordinates are $`\lfloor v_x-E\rfloor_{\Delta}`$ or $`\lfloor v_x+E\rfloor_{\Delta}`$.

**Theorem 4 (the chain scheme).**

(a) (R) holds unconditionally, for any noise that Form allows.

(b) In the setting of (R), let $s$ be fixed before $r(n')$ is first queried. For a node $n'$ fixed in advance, the list has $2^j$ or more entries with probability at most $2^{(2-\kappa)j}/j!$. For a node chosen after $Q_r$ queries, the bound is $Q_r$ times as large.

(c) Against an attacker that asks for $`Q_{rel}`$ release keys,

```math
\varepsilon_{PR}\le\varepsilon_{prf}+\varepsilon_{cr}+\varepsilon_{lwe}+\frac{2mQ_{rel}}{\Phi}+\frac{4Q_r}{2^{\kappa}\Phi}.
```

(d) We can take $\log q=O(\kappa+\log\Phi+g\log(d\log q)+\log(pw\ell B))$. A release key has $(\ell\tilde{m}+m)\log q$ bits besides its nullifier, and a label takes one product with $dw$ entries of the digest.

(e) A release key made at an unclean node reveals $s$ to anyone who holds the release key of the included spend.

*Proof of (a).* We have $`y=[P(n)-G]_{\phi_i}`$ and $GZ=L$. So Lemma 5 gives $`a_{i+1}=[P(n)Z-L+L]=[(P\mid\Lambda)(n_{i+1})]`$, with noise at most $\Phi\beta\gamma^i+\beta\le(\Phi+1)\beta\gamma^i$. Each later step gives a sample of the next digest, and multiplies the bound by $\gamma$. So $a_J$ has noise at most $(\Phi+1)\beta\gamma^{J-1}\le E$, and Lemma 6(a) applies. ∎

*Proof of (b).* The shift is uniform and independent of $(s,\Lambda)$, since $\Lambda$ is part of the query. By Lemma 6(b), the coordinates have two candidates only on independent events of probability $4E/\Delta\le 4/(2^{\kappa}w)$. And $\binom{w}{j}(4/(2^{\kappa}w))^j\le 2^{(2-\kappa)j}/j!$. A union bound over the queries covers a chosen node. ∎

*Proof of (c).* We will compute every answer from LWE samples, without $s$. At a clean node, Lemma 5 leaves us short by $[V]$. If we hide the gadget inside $V$, then one more sample turns this into a shortfall of $[G]$, which is just what a release key has. There are five hybrids.

*H1.* Replace $F_k$ by a random function, and draw all the $\tau_i$ at the start. Call a node *visited* if it or a descendant is asked about, and stop with output 0 if two visited nodes share $\omega$. Stopping only lowers the probability of output 1, in the real and in the ideal world, so it costs $`\varepsilon_{cr}`$ once.

*H2.* Set $`A_{i,j}=A'_{i,j}+\tau_i^{(j)}\tilde{G}`$, and answer each query for $V$ with $V'+(G\mid 0)$, where $A'$ and $V'$ are uniform. The view is unchanged, and now $`c_j=s^TA'_{i,j}+e_j`$. For each $V'$, draw a hidden sample $u=s^TV'+e$, with $e$ from $\chi$. Put $\hat{y}(\emptyset)=0$, and for other clean nodes

```math
\hat{y}(n)=\mathrm{left}(\hat{y}(n^{-}))Z(n)+\eta(n)W(n)+u(n).
```

By Lemma 5, $`\eta W+u=[L-(G\mid 0)]_{\beta}`$, and by induction the first term is $[P(n^{-})Z-L]$. So at depth $i+1$ we have $`\hat{y}(n)=[(P\mid\Lambda)(n)-(G\mid 0)]_{N_i}`$, with $N_0=\beta$ and $`N_i=\gamma N_{i-1}+\beta\le(2\gamma^i-1)\beta`$.

*H3.* Answer Rel at a clean node of depth $i\ge 1$ with $y=\mathrm{left}(\hat{y}(n))+f$. This shifts $f$, which is fresh for each node and used nowhere else, by less than $2\beta\gamma^{i-1}$ in each coordinate. Its range has width $2\phi_i>\Phi\beta\gamma^{i-1}$, so the cost is $2m/\Phi$ per node.

*H4.* Answer Lab at a clean node with $`\lfloor\mathrm{right}(\hat{y}(n))+r\rfloor_{\Delta}`$. At a node first unclean at $i$, run the recursion of Der with $\mathrm{left}(\hat{y})$ of the depth-$`i`$ ancestor in place of $y$, and answer $`\lfloor v\rfloor_{\Delta}`$. Its first step has noise at most $N_i$, so in both cases the noise is at most $E'=2\beta\gamma^{g-1}$. By Lemma 6(c), no label changes unless the answer to some query $(\omega,\Lambda)$ puts a coordinate of $s^T\Lambda+r$ in a set of density $2E'/\Delta$. The answer is fresh, so this costs $2wE'/\Delta\le 4/(2^{\kappa}\Phi)$ per query.

*H5.* Now $s$ occurs only in the samples $(A',c)$ and $(V',u)$, so we make them uniform. Compute each $\hat{y}$ when it is first needed, parents first. No two visited nodes share $\omega$, so $u(n)$ is read only in $\hat{y}(n)$, and after the other terms are fixed. Hence the $\hat{y}(n)$ are independent and uniform.

This is the ideal world. The tape $z_i$ holds $\tau_i$, the $c_j$ of place $i$, and $\mathrm{left}(\hat{y}(n))$ and $f$ for the nodes of depth $i$. Clean labels use only $\mathrm{right}(\hat{y}(n))$, and are uniform because $q=p\Delta$. The matrices $A$ and $V$ are uniform and independent of all these. ∎

*Proof of (d).* With base 2 for $G$, we have $m=d\log q$ and $\gamma\le m$. With $`\delta_0\le\theta d\,q^{1/\theta}`$ and a constant $\theta$, the condition $q\ge 2^{\kappa}pwE$ reads $(1-2/\theta)\log q\ge\kappa+\log(pw(\Phi+1))+O(\log(\ell Bd))+(g-1)\log\gamma$. ∎

*Proof of (e).* Let the unclean node have depth $`J<g`$, and let $y'$ be the sample in its key. Run Der to this node on the included key. Then $\mathrm{left}(a_J)-y'=[G]$, with noise at most $`2(\Phi+1)\beta\gamma^{J-1}\le 2E/\gamma<q/(4\gamma)`$. The base $b$ of $G$ is at most $2\gamma$, so this is below $q/(2b)$. The column with the largest power $b^j\ge q/b$ therefore gives a coordinate of $s$ modulo $q/b^j$. After the known part is subtracted, each lower column gives one more digit. ∎

If LWE is assumed at $d=O(\lambda\log q)$, then keys have $`g^3\,\mathrm{poly}(\lambda,\log g)`$ bits. If it is assumed only at a ratio $2^{d^{\epsilon}}$ of modulus to noise, they still have $\mathrm{poly}(g,\lambda)$ bits.

### 4.4 The ratchet

The ratchet needs no $P$, no $y$ and no flooding. Let $V$ have $w$ columns, with $p^w=2^{\ell}$, so that a rounded product can serve as a key of $F$. Take $\Delta\ge 2^{\kappa}w\beta$, and chain the shifts by $r(\emptyset)=0$ and $r(n)=\mathrm{RO}(pp,\omega(n),L(n),r(n^{-}))$.

Each node has a secret state $`\sigma(n)\in\{0,1\}^{\ell}`$. From $`F_{\sigma(n)}(\omega(n),\cdot)`$ come its label $\mathrm{Lab}(k,n)$, its own LWE secret $s(n)$, and the noise of the samples $`c(n)=(c_1,\ldots,c_{\ell})`$ under that secret. The states are

```math
\sigma(\emptyset)=F_k(1,pp),\qquad\sigma(n)=\lfloor s(n^{-})^TL(n)+r(n)\rfloor_{\Delta}.
```

The release key at a node of depth $i$ is $(\tau_i,c(n))$. Form holds if $\tau_i$ and $s(n)$ are derived from $k$ along $n$, and the noise is bounded by $B$. Der lists the candidates for the next state $`\sigma(n_{i+1})`$ from $v=\eta W+r$, with $E=\beta$, and then follows each one forward exactly.

**Theorem 5 (the ratchet).** (R) holds unconditionally. For $Q_n$ visited nodes,

```math
\varepsilon_{PR}\le\varepsilon_{prf}+\varepsilon_{cr}+Q_n(\varepsilon_{prf}+\varepsilon_{lwe})+2Q_r2^{-\kappa}+2Q_r^2q^{-w}.
```

This holds even if Rel answers at unclean nodes. In the ideal world, a key of place $j$ after a first inclusion at $i$ is then a function of $z_i$, $\tau_j$ and public data. The size of a key does not depend on $g$, but Lab, Form and Der take one step per place.

*Proof.* (R) Lemmas 5 and 6(a) put the true $`\sigma(n_{i+1})`$ among the candidates, and later states are functions of it and public data.

(PR) Start with H1 as above. For each child $n$ of a clean node, draw a hidden sample $u(n)=s(n^{-})^TV(n)+e$. Compute $\sigma(n)$ by rounding $\eta W+u+r$ if $n$ is clean, and $\eta W+r$ otherwise. By Lemma 5, in both cases we round $`[L(n)]_{\beta}+r`$.

To bound this change, we need $s(n^{-})$ to be fixed before $r(n)$ is drawn. Exclude the event that an answer of RO equals 0, an earlier answer, or the last field of a query made so far, which costs $2Q_r^2q^{-w}$. Then when the query of a visited node is first made, its last field leads back through earlier queries to a single sequence of ancestors $(\omega,L,r)$, and these fix $s(n^{-})$ in H1. The answer is fresh, so by Lemma 6(c) the change costs $2w\beta/\Delta\le 2^{1-\kappa}$ per query.

Next, order the visited clean nodes by first visit, parents first, and make them ideal one at a time. An ideal node has a uniform label and a uniform $c$, and its clean children have independent uniform states. The next node $n$ is the root or has an ideal parent, so $\sigma(n)$ is uniform and is used only as a key of $F$. Replace its outputs by truly random ones, at a cost of $`\varepsilon_{prf}`$.

Now embed an LWE instance in all the $`A'_{i,j}=A_{i,j}-\tau_i^{(j)}\tilde{G}`$ and all the answers for $V$, and use its samples as $c(n)$ and as the $u$ of the children of $n$. Every other node is ideal or is computed from a known state. So at a cost of $`\varepsilon_{lwe}`$ these samples become uniform, and each clean child has its own uniform $u$, hence a uniform state.

In the last game, let $z_i$ hold $\tau_i$, and $c(n)$ for the clean nodes of depth $i$. The state of an unclean child is computed from $c(n^{-})$, $\tau_i$ and public data, and so are the states below it. ∎

The lists are bounded as in Theorem 4(b), if the secret is fixed before the shift is first queried. A note need not step through the epochs before its birth: it can start at a fixed depth $i_0$, with $\sigma(n)=F_k(1,pp,\omega(n))$ for the nodes of that depth. These states are independent after H1, so the proof is unchanged.

## 5. Labels in a ledger: a sketch and an open gap

Here is how a ledger might use labels. We have no counterpart of Theorem 3 for it.

### The sketch

The even and the odd epochs form two separate histories, and each is cut into *spans* of $g$ places. For the ratchet, a span runs until we choose to restart it. A version lives for one epoch $e$. It shows $\tau_e$ and $`\tau_{e-1}`$, and carries the release key for its span's history through epoch $e-2$. As in Section 3, $k$ binds the note's position.

For each node, a *builder* runs Der on all the keys included so far in the span, and sorts the candidates into a table. A *certificate* proves that the node's digest is correct, that every nullifier in the span came with a well-formed key, and that the table holds all the lists. A wallet *probes* a table by sending its label to a server, which returns a gap if the label is absent.

A spend must cover every epoch of the note's life, by a gap for its label in a certified table or a gap for its nullifier in an epoch tree. Certificates go through consensus, and if one is late or censored, wallets fall back on the epoch trees. By (R), a table that covers a note's spend has no gap for its label. By (PR), probes at different clean nodes, and dropped versions at least two epochs apart, cannot be linked to one another.

Each span needs its own parameter string, which extends $pp$ by the parity and the first epoch, while nullifiers are indexed by the absolute epoch. Otherwise $s$, $A$ and the noise repeat at a place. Two dropped keys whose nullifiers differ in bit $j$ then give $`c_j-c'_j=\pm s^T\tilde{G}`$, and hence $s$. In the ratchet they give $s(\emptyset)$, and all later states.

With separate strings, each span has its own $s$, $A$, $V$ and $r$. The ideal world programs no oracle, so we can draw the nullifiers once and run the hybrids for each string in turn. This multiplies $`\varepsilon_{lwe}`$ by the number of spans, about $T/g$ over $T$ epochs, with $`Q_{rel}`$, $Q_r$ and $Q_n$ counting totals. For the same reason, the bounds for several notes add up.

A note now needs about $\mathrm{age}/g$ probes, or with the ratchet just two, plus one for each restart. So that the number of gaps does not show the note's age, a spend's proof must be padded to about $T/g$ of them, or use recursion. To compute its labels, the wallet still fetches $dw$ entries of a digest for each span, or for each epoch with the ratchet. These *public reads* do not depend on its key, but they remain linear in the note's age.

### The gap

(PR) assumes that digests are correct, and Theorem 4(e) forbids a release at an unclean node. But a wallet gets its digests from a server, which might show it a false fork.

For example, let $w\le\min(d,\tilde{m})$, and let a server hold a dropped key of our chain scheme, for place $i$. It serves as $\Lambda$ the first $w$ columns of $`A_{i,1}-\tau_i^{(1)}\tilde{G}`$. The first $w$ coordinates of $c_1$ are then $`[\Lambda]_B`$, so by Lemma 6(c) it predicts the probe for that note with probability at least $1-2wB/\Delta$. If $\Lambda$ has rank $w$ modulo 2, a probe under an independent secret is uniform, and matches with probability $p^{-w}$. So the server recognizes the owner of the dropped spend.

A wallet that may be shown a false fork must therefore verify a certificate for every node that it relies on. Our proofs program the oracles for $A$ and $V$, so these matrices cannot be computed inside the certificate's circuit. They are its public inputs, and the verifier has to expand them itself. In the ring form, the $`A_{i,j}`$ have as many ring elements as the $c_j$, and $V$ has one more than $y$. So the wallet expands about one release key's worth of data for each epoch of the note's age, which cancels the saving in probes.

The public reads are thus enough only on a chain that honest validators have checked. For these schemes, it is open whether a wallet can be safe on false forks while fetching and expanding little more than the public reads. A partial remedy would be to index $A$ by epoch and commit to it once. The ratchet would then expand only $V$, but the chain scheme would still expand the size of $y$ per epoch.

[Oblivious sync with logarithmic reads](../sets/oblivious-sync-reads.md) takes labels further, and in theory clears a note with polylog reads. Its sizes are vastly larger, and its main scheme also assumes *decomposed LWE*, a variant due to [Abram, Malavolta and Roy](https://eprint.iacr.org/2025/339).

### Other limits

Everything that a wallet outputs is a function of its seed and the node, so losing its files would not lose its funds. But a probe is also how it learns whether a note is spent, so a restored wallet shows the server its included spend. In the chain scheme, a wallet that probes again repeats the labels of closed spans, which links its sessions. A wallet could hand $s$, or a ratchet state, to a helper that probes for it. But $s$ links the span's dropped versions, and a ratchet state yields all later states.

On the builder's side, Theorem 4(b) bounds a table's size only for keys that were fixed before the shift was drawn. And a ratchet that never restarts has to move every past spend forward in every epoch.

## 6. What it costs

Both constructions are far from practical. We take 100 transactions per second with two inputs each, which makes $n=6.1\cdot 10^7$ inputs per epoch. A year has 103 epochs.

### Reverse lookup

With $T=4096$, an input carries 13 tags beside its 64 bytes of nullifiers. We price only the lock in each tag, by a proxy. [Cousins et al.](https://eprint.iacr.org/2017/844) implement an obfuscator for conjunctions from entropic Ring-LWE. Like a lock, it is a chain of lattice encodings with a level for each word of the input, but it carries only one ring element from level to level. It takes 5.85 GB for 32 input bits at 53-bit security, and 750 GB for 64 input bits at 73-bit security.

The input of our lock is a ciphertext of a 256-bit string and cannot be shorter than 256 bits. The paper gives formulas for the modulus and the size that match those two figures to within 3%. [We evaluate them](../../code/delivery/reverse-lookup-labels/lock_size.py) for 128-bit security, capping the modulus as we do for labels below. For 256 input bits they predict 1.2 petabytes, and for the 13 locks in a blob, 16 petabytes. If the input is as long as an ML-KEM-512 ciphertext and the caps are extended in proportion to the degree, the figure per lock is around $10^{22}$ bytes.

For the helper's work, [we run the schedule](../../code/delivery/reverse-lookup-labels/schedule.py) of Proposition 1 over all ages and starting times at $T=4096$. A *scan* is one run of Rec. Shorter waits cost more scans.

| | $K=4$ | $K=16$ | $K=64$ |
|-|-|-|-|
| Longest wait, as a multiple of the note's age | 2.0 | 0.29 | 0.06 |
| Most rounds | 9 | 3 | 1 |
| Average scans per blob, for each helper | 31 | 91 | 241 |

To price a scan we use the DEPIR of [Xiao et al.](https://eprint.iacr.org/2026/243), which answers one client's batch of 5,461 queries into $2^{23}$ two-byte items in 112 s. Every tag is a different client, so we charge a whole batch for each scan. We charge nothing for locks or proofs, nor for a larger table: this one holds 262,144 of our 64-byte rows, while a gain needs more rows than the $n$ inputs of an epoch.

If each note is cleared once, when it is spent, then lookup breaks even at an age of $\text{scans}\times 112$ s, divided by the time to clear one note for one epoch with hashes. [A small program](../../code/delivery/reverse-lookup-labels/clear.c) measures that time outside the circuit, on one core, against an epoch tree of $n$ nullifiers in memory. It [takes](../../code/delivery/reverse-lookup-labels/clear-times.out) 27 ns to compute a nullifier and look it up in a batch, and 2.1 µs to do so for one note and copy out its gap. The age then comes to between $2\cdot 10^9$ and $10^{12}$ epochs. This is only a rough extrapolation, since it keeps the scan counts of a ledger of 4,096 epochs.

### Labels

We size the ring form of degree $d$, with $p=2$ and $w=\ell=256$, for worst-case noise. The noise is centered binomial, with $B=21$ and standard deviation 3.24. With balanced digits and base $2^a$ for $G$,

```math
m=d\lceil\log q/a\rceil,\qquad\gamma=m2^{a-1},\qquad\tilde{m}=\theta d,\qquad\delta_0=\theta d\,2^{\lceil\log q/\theta\rceil-1}.
```

For the chain scheme, $\kappa=16$ and $\Phi$ is a power of two with $2m/\Phi\le 2^{-128}$. The last term of Theorem 4(c) is then at most $Q_r2^{-163}$, and Theorem 4(b) bounds the probability of a list of $2^{12}$ or more entries by $Q_r2^{-196}$. For the ratchet, $\kappa=129$, $m=0$ and $E=\beta$.

[We minimize](../../code/delivery/reverse-lookup-labels/sizes.py) the size of a key over $d$, $a$ and $\theta$, subject to $q\ge 2^{\kappa+1}wE$ and to the caps on $\log q$ that [Bossuat et al.](https://eprint.iacr.org/2024/463) give for 128-bit security in a classical cost model (their Table 5.2). Those caps are for a ternary secret, and our uniform one is at least as hard. They are also for Gaussian noise of deviation 3.19, for which that paper accepts our binomial as a substitute. The caps price a single LWE instance, and we add nothing for the factor on $`\varepsilon_{lwe}`$ in our bounds. For one note over $T=4096$ epochs, that factor is the number of spans, $T/g$, for the chain scheme, and $Q_n$, about $2^{12}$ without forks, for the ratchet.

| | Chain, $g=2$ | Chain, $g=8$ | Chain, $g=32$ | Ratchet |
|-|-|-|-|-|
| $\log d$, $\log q$ | 14, 410 | 15, 832 | 16, 1697 | 14, 363 |
| Release key, MB | 1,109 | 3,895 | 25,287 | 761 |
| Key without the $W$ layer, MB | 563 | 1,700 | 14,071 | 271 |
| Key at 256-bit security, with $\ell=384$, MB | 8,213 | 15,682 | 88,933 | 4,844 |
| Download of $P$ per spend, MB | 34 | 406 | 3,934 | 0 |
| Public reads per epoch of age, kB | 420 | 426 | 434 | 743 |
| Keys written per epoch, petabytes | 68 | 239 | 1,554 | 47 |
| Builder's state for open spans, $2ng\vert y\vert$, petabytes | 8 | 400 | 15,000 | – |
| Equations modulo $q$ in Form, millions | 22 | 37 | 119 | 17 |
| Word multiplications for an epoch's tree | $3\cdot 10^{17}$ | $9\cdot 10^{17}$ | $9\cdot 10^{18}$ | $2\cdot 10^{17}$ |

The last six rows price the sketch of Section 5, with the parameters of the first row and no certificate checks. A public read is one ring element, of $d\log q$ bits. For comparison, a gap in an epoch tree takes 1.7 kB at this load. So although a wallet makes fewer probes, its public reads alone are 240 to 430 times larger, and no column breaks even.

Form has one equation, with a range check on its noise, for each coordinate of the key. The ratchet's Form also steps through every ancestor, and takes their $L$ and $r$ as public inputs, since $r$ is computed outside the circuit. An epoch's tree has about $n(\ell-\log n)=1.4\cdot 10^{10}$ inner vertices. Each multiplies a row of $\theta$ ring elements by a $\theta\times\theta$ matrix of digits, and the last row counts a transform and a pointwise product for each entry, with $q$ split into 60-bit limbs.

## 7. Lean and code

Lean checks deterministic parts of both constructions, with no probabilities or reductions.

- [NoDoubleSpend.lean](../../lean/delivery/reverse-lookup-labels/NoDoubleSpend.lean) proves Theorem 3(a) given witnesses (`pointer_sound`, `no_double_spend`). Its ledger has the validators' rule for recent epochs, epoch trees and facts. It assumes (C), that every blob is well formed, and that a version is included only within its window and not before the note's birth. It reads a gap as absence from the tree and a leaf as the fact's verdict on the key, which is where the proof on this page excludes collisions. For Theorem 3(b), it proves that read steps and an honest helper's facts move the pointer of a note whose nullifiers and keys no included version has, given (N) on the archived blobs (`read_complete`, `fact_complete`). One instance at $\mu=2$ and $h=12$, whose tags show their keys, meets the hypotheses, and another spends a note twice when the pointer is not set back (`honest_proved`, `set_back_needed`).
- [DyadicCover.lean](../../lean/sets/oblivious-sync-reads/DyadicCover.lean) proves that the cover of Lemma 1 holds exactly the epochs of its range, each in one node, and that binary search finds its row in logarithmically many steps (`cover_covers`, `cover_inside`, `cover_unique`, `bs_finds`, `bs_probes_le`). [CoverSize.lean](../../lean/delivery/reverse-lookup-labels/CoverSize.lean) shows that the nodes of the cover are maximal, and bounds their number (`cover_maximal`, `cover_length`).
- [TagTreeLabels.lean](../../lean/sets/oblivious-sync-reads/TagTreeLabels.lean) proves the path identity of Lemma 5 (`tree_enc`), Lemma 6(a) (`list_filing`), the recursion of hybrid H2 (`sim_enc`) and Theorem 4(a) (`filed`), in the matrix form with the $W$ layer. [Release.lean](../../lean/delivery/reverse-lookup-labels/Release.lean) defines the gadget matrices, their digit maps and the tree of a set of nullifiers. It proves Theorem 4(a) with Lemma 6(b) at the parameters of the table's first column, again in the matrix form, and checks the margin $\kappa=16$ (`release`, `margin`).

Two toy models in [the code folder](../../code/delivery/reverse-lookup-labels/) test the rules. [The model for lookup](../../code/delivery/reverse-lookup-labels/lookup.py) treats encryption and locks as ideal. It finds no double spend under the rules of Section 3, and finds many if, for example, a fact step does not set the pointer back, or a table is larger than the search allows. [The model for labels](../../code/delivery/reverse-lookup-labels/label_tests.py) uses tiny LWE parameters, and runs attacks on our two schemes, each with and without the rule that stops it.
