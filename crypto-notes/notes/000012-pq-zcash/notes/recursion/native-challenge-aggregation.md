# Aggregating hash-based proofs with challenges computed outside the circuit

In [Tachyon](../../01-tachyon.md), the proposed next protocol of Zcash, [anyone can aggregate](../../goals.md#r26): they can replace the proofs that wallets attach to their transactions by a single proof for the whole block. The usual way to do this with hashes is [recursion](../../07-recursion.md), in which the block proof's circuit runs the verifier of each wallet proof. But that verifier hashes to get its Fiat–Shamir challenges. So one hash has to be a random oracle in the analysis of the wallet proofs, and a concrete circuit inside the block proof. [Barbara, Chiesa and Guan](https://eprint.iacr.org/2024/728) show that the random-oracle model has no succinct arguments for computations that query the oracle, and [Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118) use circuits that compute the challenge hash to make a practical proof system accept false statements.

Can we aggregate hash-based proofs with no oracle in any circuit? We can, if each transaction leaves a few hundred bytes on chain. Theorem 1 then extracts a witness for every transaction in a block, given a random oracle, collision-resistant hashes and round-by-round knowledge soundness of the underlying protocols, which Theorem 11 proves for our wallet and merge proofs, given correct circuits. The price is a slower aggregator, a larger block proof, and a bound that keeps only about half the bits of each hash's collision resistance. All proofs here are for classical attackers.

## The idea

Take a wallet proof with just one round. The wallet encodes its witness as a long string, commits to the string with a Merkle tree, and hashes the root to a digest $d$. It asks the oracle $G$ for a challenge $\rho=G(x,d)$, where $x$ is the statement, and opens the positions that $\rho$ selects.

The verifier has two jobs. The first is to compute $\rho$, which needs the oracle but reads only $x$ and $d$. The second is to check the openings, which reads the whole proof but needs no oracle, provided that the tree and the digest use ordinary collision-resistant hashes.

We give the two jobs to different parties. The digest stays on chain, and every validator computes $\rho$ for itself. Challenges computed in this way, outside any circuit, are called *native*. The aggregator proves the rest: "for each of these public triples $(x,d,\rho)$, I know openings that pass". To its circuit, $\rho$ is just a string of bits. A proof with more rounds leaves one digest and one nonce per round on chain. We call these its *stub*, and the part that the aggregator removes its *body*.

This division of labor has good precedents. [Chalkias, Garillot, Kondi and Nikolaenko](https://eprint.iacr.org/2021/350) half-aggregate Schnorr signatures by keeping each signature's first message. [Aardal et al.](https://eprint.iacr.org/2024/311) keep the oracle out of the statement when they aggregate Falcon signatures, as do [Belling, Soleimanian and Bégassat](https://eprint.iacr.org/2022/1072) when they verify a one-round public-coin proof inside a SNARK, and [Chen](https://eprint.iacr.org/2025/1905) in turning lattice folding into a SNARK. We ask what it takes to extract witnesses when the proofs are made of Merkle trees, have many rounds, and come from many provers.

### Extraction has to rewind

An extractor for a hash-based proof normally reads the committed string out of the prover's oracle queries. Our trees use a concrete hash, so there are no queries to read, and one proof opens only a few dozen positions. Instead the extractor goes back to the query $G(x,d)$, answers it with a fresh challenge, and runs the attacker again. If the attacker finishes a proof with the same digest, more positions are opened. After some number $M$ of such successes, proportional to the length of the string, the extractor can expect to decode a witness. If two runs disagree about a position, it has a hash collision.

This looks expensive, since a block holds hundreds of proofs and the attacker may abandon any of them when rerun. But the extractor rewinds only to queries that the first run used. Suppose that a query leads to a finished proof with probability $P$. Then the extractor works on it with probability $P$, and needs $M/P$ reruns on average when it does. The expected cost is $M$ reruns per query, whatever $P$ is. For an attacker with time $T$ and $Q$ queries, that comes to about $MQT$, however many proofs the block holds.

*Grinding* can cancel the factor $M$. If an answer of $G$ counts as a challenge only when it starts with $b$ zero bits, then only one query in $2^b$ is worth rewinding to. The first string of our prototype needs $M=2^{19.6}$, and its wallets grind 20 bits in that round.

The factor $Q$ stays. The main term in the bound of Theorem 1 is $cQT/W$, where $W$ is the work of finding a collision and $c$ is a constant of the protocol. At $Q=T$, this term reaches 1/2 when $T$ is about $\sqrt{W/c}$, which is how half the bits are lost.

### Wide trees, short digests

To win the bits back we can double the width of the hashes. For Merkle nodes that costs nothing in the stub. The digests, which are in the stub, hardly need to grow, because they need not be collision resistant. An attacker who can open a digest in $K$ ways gets $K$ tries at each challenge, which multiplies the soundness error and the number of reruns by only $K$. So it is enough that $K+1$ inputs with one digest are hard to find. For a random function, finding 16 inputs with the same 34-byte digest is about as hard as finding two with the same 64-byte digest. A real hash needs a wide internal state to match this (Section J).

## What it costs and what it guarantees

Our [prototype](../../code/recursion/native-challenge-aggregation/) has a wallet proof of ten messages and 256-bit hashes. Here it is beside *ordinary recursion*, as built for [our BLAKE3 wallet proof](../short-proofs/blake3-leaf-proof.md) and timed in Section 6.1 of [the page on its hiding protocol](../zero-knowledge/hiding-binary-iop.md). Both prove a demonstration statement of about 2,000 hash calls, where a hash call is one BLAKE3 compression in a circuit. They use different code, so the comparison is approximate.

| | Native challenges | Ordinary recursion |
|-|-|-|
| Stub on chain, per transaction | 348 bytes | none |
| Wallet proof | 120 kB, made in 0.44 s | 89 kB, made in 0.18 s |
| Aggregator, per transaction | 1,760 hash calls, 0.26 s | 1,466 hash calls, 0.07 s |
| Validator | 0.22 ms per transaction, plus 6 ms per block | 15 ms per block |
| Block proof | 161–198 kB for 16–128 transactions | 52 kB |

For a full block of 910 transactions we compute a block proof of 237 kB, and estimate that making it takes 56 GB of memory and 270 core-seconds (Section J). At that size ordinary recursion is cheaper in every row. What native challenges buy is a proof of security in a single model.

We say that a bound gives $\lambda$ *bits* if it reaches 1/2 at $Q=T=2^{\lambda}$. To evaluate Theorem 1 we need the protocols' *round errors*, the probabilities that a single challenge lets a cheating prover through. Theorem 11 bounds them for our wallet proof, at $2^{-130}$ or less in every round, grinding included.

At the prototype's parameters, Theorem 1 then gives only 57 bits. With 512-bit Merkle nodes and 34-byte digests it gives 119. The stub grows from 348 to 368 bytes. With TurboSHAKE256, by [Bertoni et al.](https://eprint.iacr.org/2023/342), as the wide hash, we compute that the aggregator's work grows from 1,760 hash calls to the equivalent of 2,839. Both bit counts use the chained queries of Section G, and the generic hash strengths and estimated decoding times of Section J. They are for the scheme as specified, from which the prototype departs in the ways listed in Section L.

The loss also reaches the *application hashes*, the ones that the statement itself uses, for instance to commit to notes (coins). An argument that uses the witnesses extracts them and finds a collision among them. That is a contradiction only if collisions are out of reach even for the extractor, whose time bound at 119 bits is about $2^{243}$. For any event that yields a collision in this way, application hashes of 32, 48 and 64 bytes leave 61, 93 and 119 of the 119 bits (Corollary 6). In a transaction that publishes nine such hash values, the two wider choices add 144 and 288 bytes.

Ordinary recursion has a much tighter argument, if we accept more heuristics. Give each level its own hash, and let a level's circuit contain only the hashes of the levels below. Then we can idealize the top hash alone, extract without rewinding, and repeat one level down (Theorem 2, in Section I). With 256-bit hashes, round errors of $2^{-128}$ and five levels above the wallets, this gives 119 to 124 bits, provided that six separate uses of the random-oracle heuristic lose nothing. The recursion in the table is not of this form: among other differences, it uses one circuit on two levels (Section J).

The scheme with native challenges is zero knowledge if its Merkle leaves hide and the wallets' protocol is honest-verifier zero knowledge (Section H), as ours is (Proposition 12). Its depth is fixed, and its block proofs cannot be merged with each other. Only the wallet can move its proof to a newer state of the chain, and it cannot hide other proofs inside its own. Rewinding also resets honest parties, so Theorem 1 does not cover signers that keep state or have a signature budget. As for any Fiat–Shamir proof, replacing $G$ by a real hash remains a heuristic. Section K discusses these limits.

## A. Model and assumptions

### Two kinds of hash

$G$ is a random oracle. Wallets, aggregators and validators evaluate it on bytes that they hold, and no proved statement evaluates it. Its inputs carry a tag, and different tags give independent oracles.

The *tree hash* $h_w$, with $\sigma_w$ output bits, and the *digest hash* $H_s$, with $\sigma_s$ output bits, are fixed concrete functions that circuits may contain. We need it to be hard to find a collision of $h_w$, or a *$`k`$-collision* of $H_s$, which is $k$ distinct inputs with one output. Throughout, $K=k-1\ge 1$.

A rewinding reduction has a bound only on its expected time, so we measure hardness against expected time, a notion that [Jaeger and Tessaro](https://eprint.iacr.org/2020/1213) study. A search problem has *work factor* $W$ if an algorithm of expected time $t$ solves it with probability at most $t/W$. For a fixed function this cannot hold of all algorithms, since one of them has a solution wired in. Following [Rogaway](https://eprint.iacr.org/2006/281), we assume it only of the explicit algorithms that we build from the given attacker.

Let $W_w$ and $W_s$ be the work factors of our two problems, and let $1/W=1/W_w+1/W_s$. An algorithm of expected time $t$ then solves one of the two with probability at most $t/W$. A work factor follows from the more familiar kind of hardness, against algorithms with a strict time limit.

**Lemma 1 (strict time to expected time).** Take a problem with no input, such as finding a collision of a fixed function. Suppose that solutions can be checked, and count checking its answer as part of an algorithm's time. Suppose that no algorithm of strict time $W'$ solves the problem with probability at least $1/2$. Then the problem has work factor $W'/2$.

*Proof.* Take an algorithm with expected time $t$, checking included, and success probability $a>0$. Repeat it with fresh randomness until it succeeds. Attempt $j$ is made with probability $(1-a)^{j-1}$, independently of its own cost, so the expected total time is $t/a$. By Markov's inequality, the repetition finishes within time $2t/a$ with probability at least $1/2$. Hence $2t/a>W'$, that is, $`a<t/(W'/2)`$. ∎

The proof needs independent attempts. A random function provides them, if each attempt puts a prefix of its own on its inputs. A problem whose instance is drawn once, such as finding a given key, need not. If two instances in five are solved in one step and the rest are out of reach, then no algorithm reaches $1/2$, yet one step succeeds with probability $2/5$. The work factor of such a problem has to be assumed or bounded directly.

### The underlying protocols

Each proof starts as a public-coin, perfectly complete *interactive oracle proof* (IOP) for a relation $R$: the prover sends long strings, of which the verifier reads only a few symbols. In round $i=1,\ldots,r$ the prover sends a string $\Pi_i$ of $\ell_i$ symbols, and the verifier answers with a challenge $\rho_i$, uniform in a set $`\mathcal{C}_i`$. The prover may then send a last message $m$. The verifier reads a nonempty set $J_i$ of positions of each $\Pi_i$, determined by $(x,\rho_1,\ldots,\rho_r)$. It decides from $x$, the challenges, the symbols read and $m$. A message that is read in full counts as one symbol, so that $\ell_i=1$.

The statement $x$ includes an identifier of the circuit. Each level of aggregation has a finite family of circuits, which share $r$, the sets $`\mathcal{C}_i`$ and the numbers $b_i$ of grinding bits. Lengths, errors and extraction times are maxima over the family.

Round-by-round soundness, a notion of [Canetti et al.](https://eprint.iacr.org/2018/1004), says that a cheating prover starts out doomed, and can escape only through a lucky challenge in some one round. We use two versions, which differ in what the extractor gets to read. Rewinding will recover only the first message, so in the first version that message has to hold the witness.

**The first-message property.** An IOP has *first-message round-by-round knowledge soundness* with errors $\varepsilon_1,\ldots,\varepsilon_r$ if it has a labeling and a decoder as follows. The labeling, which need not be efficient, calls each partial transcript $(x;\Pi_1,\rho_1,\ldots,\Pi_i,\rho_i)$ *doomed* or *alive*. The *decoder* $E(x,\Pi_1)$ is a deterministic algorithm of time $t_E$ that returns a witness for $x$ or $\bot$. They satisfy three conditions.

1. The empty transcript is doomed.
2. On a doomed full transcript, the verifier rejects for every $m$.
3. Suppose that $E(x,\Pi_1)=\bot$. Then for every $i$, every doomed prefix of $i-1$ rounds and every $\Pi_i$, the first string being $\Pi_1$, the extended transcript is alive with probability at most $\varepsilon_i$ over $\rho_i$.

One IOP can have this property with several decoders, since decoding from a smaller radius gives a faster $E$ and larger $\varepsilon_i$. Every statement below holds for each decoder, with its own errors.

**The transcript property.** In the second version, which may be compared with the definition of [Bünz, Chiesa, Fenzi and Wang](https://eprint.iacr.org/2025/753), the extractor reads everything. An IOP has *transcript round-by-round knowledge soundness* with errors $\varepsilon_1,\ldots,\varepsilon_r$ if the following holds. Every prefix $(x;\Pi_1,\rho_1,\ldots,\Pi_i)$ has an *exceptional set* in $`\mathcal{C}_i`$ of density at most $\varepsilon_i$, which need not be efficiently computable. A deterministic algorithm $E'$ of time $`t_{E'}`$ reads a full transcript and $m$, and returns a witness for $x$ or $\bot$. It returns a witness whenever the verifier accepts and no $\rho_i$ lies in the exceptional set of its prefix.

The first-message property implies the transcript property, with $E'=E$. If $E(x,\Pi_1)=\bot$ and the first $i-1$ rounds are doomed, take as exceptional the challenges that make the extension alive, and otherwise take none. An accepted transcript starts doomed and ends alive, so some round turns doomed into alive. That round's challenge is exceptional unless $E$ returns a witness.

Proofs with native challenges need the first-message property. The block proof and the levels of Theorem 2 need only the transcript property.

**Special honest-verifier zero knowledge.** An IOP has this property with error $\zeta$ if a simulator $S(x,\rho_1,\ldots,\rho_r)$ outputs the symbols read and $m$ within statistical distance $\zeta$ of their honest distribution, for every $(x,w)\in R$ and every vector of challenges.

The theorems of Sections D to I take these properties as hypotheses. Section J proves the first two for our wallet and merge proofs, and the third for the wallet proof.

### Merkle trees

Each round with $\ell_i>1$ has a tree of fixed shape and any arity. Every node has an *address* $\alpha$, which names the level of aggregation, the round, the shape and the node. If position $p$ holds the symbol $a$, its leaf has the value $`h_w(\alpha_p,a,\mathrm{salt}_p)`$. Each leaf has a uniform salt of its own, of $s'$ bits, which is used nowhere else. An inner node has the value $h_w(\alpha,\text{values of its children})$, and $`\mathrm{rt}_i`$ is the value of the root. An opening of $p$ gives $a$, the salt and the siblings along the path. If $\ell_i=1$, there is no tree and $`\mathrm{rt}_i`$ is $\Pi_i$ itself.

**Lemma 2 (position binding).** Two valid openings of one root at one position to different symbols contain a collision of $h_w$.

*Proof.* Walk down both paths from the root, where the two values are equal. At a node with equal values, either the two hash inputs differ, which is a collision, or they are equal, and then so are the values of the next node on the path. At the leaf the inputs differ, because the symbols do. ∎

## B. The construction

Fix the wallets' relation $R_0$, which may evaluate $h_w$ and $H_s$ freely, and a depth $D\ge 1$. Wallet proofs are at level 0 and the block proof is at level $D$. The simplest case is $D=1$, where the block proof covers the wallet proofs directly. For larger $D$, the levels between hold *merge proofs*, which cover lower proofs and are themselves split into a stub and a body. Every level $`l<D`$ uses the same three algorithms.

**Prove** takes $(x,w)$ and draws an $s$-bit salt. In round $i=1,\ldots,r$ it computes the message $\Pi_i$, its root $`\mathrm{rt}_i`$ and a digest of all the roots so far, $`d_i=H_s(l,i,\mathrm{rt}_1,\ldots,\mathrm{rt}_i)`$. With a nonce $\nu_i$, the round's query and its answer are

```math
q_i=(l,\,x,\,(d_1,\nu_1),\ldots,(d_i,\nu_i)),\qquad G(q_i)=(g_i,\rho_i)\in\{0,1\}^{b_i}\times\mathcal{C}_i.
```

So one query returns both the grinding bits $g_i$ and the challenge $\rho_i$. The prover counts $\nu_i$ up until $g_i=0$, and returns $\bot$ if the nonce's range is exhausted. The first nonce $\nu_1$ is the salt followed by a counter. The *stub* is $`(d_i,\nu_i)_{i\le r}`$. The *body* consists of all the roots $`\mathrm{rt}_i`$, the openings at $J_1,\ldots,J_r$, and $m$. The prototype's 348-byte stub has a 16-byte salt, and a 32-byte salt makes it 364 bytes.

**Derive** is the validator's half of verification. It takes $(l,x,\mathrm{stub})$, makes the $r$ queries, and rejects unless every $g_i=0$. It returns the *record* $\mathrm{rec}=(l,x,\mathrm{stub},\rho_1,\ldots,\rho_r)$. A record determines its first query $q_1$.

**Check** is the half that goes into a circuit. It takes $(\mathrm{rec},\mathrm{body})$, and accepts if every $d_i$ is the stated hash, every opening is valid and the IOP verifier accepts. It never calls $G$.

### Aggregating

For $l\ge 1$, a statement of the relation $R_l$ is a circuit identifier and a list of at most $m_l$ records from levels below $l$. We call $m_l$ the *fan-in*. A witness is one body for each record, accepted by Check. A merge proof is the output of Prove for $R_l$, where $l\le D-1$, so its first query contains the full record of every child.

The *block proof* proves $R_D$ and is published whole. No circuit will verify it, so it can use the oracle for everything. It is made by Prove, with $h_w$, $H_s$ and the challenge oracle replaced by $G$ under three further tags, and with $\sigma$-bit Merkle nodes and digests. This is the transform of [Ben-Sasson, Chiesa and Spooner](https://eprint.iacr.org/2016/116) with one extra digest per round. The code calls the block proof the *seal*, and its quantities carry the subscript $S$.

What a validator receives is a *forest*. At its top is either a block proof or a single lower proof together with its body. Each child of a proof occupies a *slot*, which is active or inactive. An *active* slot holds a wallet proof's statement and stub, or a merge proof's level, circuit identifier, stub and child slots. An *inactive* slot holds an arbitrary record.

**Verify** runs Derive on every active node of the forest, from the bottom up, so that the records of the children make up the statement of their parent. It then verifies the block proof on the top list of records, or runs Check on the single proof at the top. A transaction is *covered* only if its wallet proof is active.

Nobody checks the challenges in an inactive record, so such a record vouches for nothing. Its use is that a transaction can be dropped from a finished aggregate.

**Lemma 3 (completeness, stripping and subset closure).** Honest forests verify unless a nonce range was exhausted. The stub of a wallet proof depends on that proof's prover alone. Replacing an active slot by its record keeps Verify accepting, and needs no proving.

*Proof.* The first claim is completeness of the IOPs, applied level by level. The second holds by construction. For the third, the parent's statement is the same list of records, so every remaining query and check is unchanged. ∎

## C. Security games

An argument about a ledger needs the witnesses of all its transactions, and needs them for one and the same run of the attacker. So we ask for all of them at once. [Bernhard, Pereira and Warinschi](https://eprint.iacr.org/2016/771) have a related notion in their Definition 4.

**Simultaneous knowledge soundness.** An attacker $A^G$, which includes all honest parties and any other oracles, outputs any number of forests. An extractor that can rewind $A$ outputs one run of $A$, distributed exactly as a real run, and a list of witnesses. It *fails* if some active wallet proof of some accepted forest is left without a witness for its statement. The scheme has error $\kappa$ and extraction time $`t_{\mathrm{Ext}}`$ if the extractor fails with probability at most $\kappa$ and takes expected time at most $`t_{\mathrm{Ext}}`$.

The *main line* is $A$ followed by Verify on every output, with $G$ sampled lazily. $T$ is a strict bound on its time and $Q$ bounds its queries, so both include verification and the work of the honest parties. That work counts the whole range of each nonce that they may try, unless it is capped as in Section H.

We *normalize* the main line so that the rounds of a proof are asked in order. Repeated queries are answered from the log, and before a query $q_i$ the main line asks its prefixes $`q_1,\ldots,q_{i-1}`$. Each original query leads to at most one query per round, so there are at most $Q$ queries of each round. $T$ includes this work, and the bookkeeping of Section E for one run: indexing the log, finding the designated stubs, updating the tables and testing them for collisions.

Section H uses two more games.

**Zero knowledge.** A distinguisher with access to $G$ adaptively submits $n_s$ pairs $(x,w)\in R_0$. It receives either real stubs and bodies, or the output of a simulator that sees only $x$ and may define $G$ at points where it is still undefined.

**The simulation game.** This is the soundness game, except that $A$ may also call the simulator on any statement of level 0, true or false. A witness is required for every active wallet proof whose first query $q_1$ was not defined by the simulator. That includes every wallet proof whose statement was never simulated.

## D. Extraction without rewinding, when all three hashes are ideal

The block proof is the easy part. Its trees and digests come from the oracle, so by the time the prover asks for a challenge, whatever it will be able to open is already in the log of its queries. The extractor reads it from there.

**Lemma 4 (straight-line extraction).** Let the algorithms of Section B use one random oracle $O$ for trees, digests and challenges, with node and digest values of at least $\sigma$ bits. Suppose that the relation does not depend on $O$ and that the IOP has the transcript property. Let any algorithm make $Q$ queries, including those of all verifications, and normalize it as in Section C. There is an extractor that reads only the proof and the log of queries up to the verification, in their order, and returns a witness for every accepted proof, except with probability

```math
\kappa^{\mathrm{id}}(Q)=Q\sum_i\varepsilon_i2^{-b_i}+Q^2/2^{\sigma+1}.
```

Its time per proof is $`t_{E'}`$, plus one lookup for each Merkle node in an index of the log, which all proofs share. If $O$ is programmed at some challenge queries where it was still undefined, the bound remains true for the proofs none of whose challenge queries is programmed.

*Proof.* We exclude two events: that the log is ambiguous about a committed string, and that a challenge is lucky.

Give each digest query of round $i$ the address $(\mathrm{dig},i)$. The value at an address $\alpha$ is meant to reappear in a particular field of other queries, which we call *field $\alpha$*. For a Merkle node other than a root, this is the matching child value in a query with the parent's address. For the root of round $i$, it is the last component of a digest query of round $i$. For $(\mathrm{dig},i)$, it is $d_i$ in a challenge query of round $i$ or later.

Let Bad be the event that the answer to a fresh query with address $\alpha$ equals the answer to an earlier query with that address, or the value in field $\alpha$ of an earlier query. Each earlier original query supplies at most one such value, and the queries added by normalization supply no new ones. So $`\Pr[\mathrm{Bad}]\le\sum_{j\le Q}(j-1)2^{-\sigma}\le Q^2/2^{\sigma+1}`$.

When $q_i$ is first asked, define a string $\Pi(q_i)$ from the log as it then stands. Take the first digest query of round $i$ with answer $d_i$, and read the root from its last component. Descend from there, at each address following the first logged query with the required answer. Positions that are not reached, or only through a malformed query, get the symbol $0$. The prefix $(x;\Pi(q_1),\rho_1,\ldots,\Pi(q_i))$ is thus fixed before $q_i$ is answered.

Let Flip be the event that, for some unprogrammed $q_i$, we have $g_i=0$ and $\rho_i$ lies in the exceptional set of this prefix. Given the past, each query does this with probability at most $2^{-b_i}\varepsilon_i$. So $\Pr[\mathrm{Flip}]\le Q\sum_i\varepsilon_i2^{-b_i}$.

Now take an accepted proof, and suppose that neither event occurs. Verification puts all of the proof's hash queries in the log. The digest query with answer $d_i$ precedes $q_i$, since otherwise its answer would have hit a field of $q_i$, and it is the only query of its address with that answer. The same holds for each query on a Merkle path, relative to the query above it. So $\Pi(q_i)$ agrees with every opened symbol, and the IOP verifier accepts the transcript of the strings $\Pi(q_i)$ with $m$. All $g_i$ are zero and Flip has not occurred, so no challenge is exceptional. The extractor runs $E'$ on this transcript and obtains a witness. ∎

The lemma applies to the block proof, because records are only bit strings and so $R_D$ does not depend on $G$. For the block proof we write $\varepsilon_S=\sum_i\varepsilon_i2^{-b_i}$ and $\kappa_S=\kappa^{\mathrm{id}}$, and $t_S$ for the time to extract from one proof.

## E. Rewinding extraction at one level

Lemma 4 gives us the bodies beneath a block proof. We now go from bodies to witnesses, for all the proofs of one level at once. Fix such a level, with an IOP that has the first-message property.

The extractor is the one sketched at the start. It reruns the attacker from a proof's first query, and collects opened symbols of the first message until $E$ decodes them. The heart of the analysis is that reruns keep bringing new symbols. If they mostly reopened known ones, the attacker would in effect be proving with a fixed string from which $E$ finds no witness, and the first-message property says that this rarely works.

Later rounds complicate that argument, because the property speaks of whole strings $\Pi_2,\ldots,\Pi_r$ that are fixed before their challenges, and the attacker has shown only digests. We therefore define those strings by further reruns. The extractor never makes these reruns. They belong to the analysis, and to one of the two collision finders.

### The setting

A *history* of the main line is the sequence of its random choices and oracle answers, in order, with each $g_i$ drawn before its $\rho_i$. Answers under the tags of other levels count as the main line's own randomness.

We keep the source of the bodies abstract, so that one argument serves every level. The final history $\eta$ *designates*, by an efficient rule, at most one stub for each first query $q$. Derive accepts a designated stub, and its $r$ queries occur in $\eta$. A randomized procedure Out then assigns to each designated $q$ either $\bot$ or a body that Check accepts. Out reads $\eta$, uses fresh randomness, and does not extend $\eta$. At depth 1, for example, the designated stubs come from the covered transactions, and Out extracts their bodies from the block proof.

Given $\eta$, a single value $\mathrm{Out}(q)$ can be sampled by itself, with the same distribution as when Out is evaluated on all $q$, at an expected cost that we call $c(\eta,q)$. Let $C=\mathbb{E}\sum_qc(\eta,q)$, and assume that evaluating Out on all $q$ together also has expected cost at most $C$. Let $n$ be the expected number of designated queries, and $Q_i$ the expected number of fresh queries of round $i$.

### Forks and tables

The points to which we rewind lie just before a challenge is drawn. A *fork state* $s$ of round $i$ is a prefix of a history that ends at a fresh query of round $i$, whose grinding bits have just been drawn as zero. Let $V(s)$ be the event that the run passes through $s$. Given $V(s)$, the challenge is uniform. Each fresh query has zero grinding bits with probability $2^{-b_i}$, whatever came before, so

```math
\sum_{s\text{ of round }i}\Pr[V(s)]=Q_i2^{-b_i}.
```

A *run from $s$* draws the rest of the history afresh. Let $q_1$ be the first-round prefix of the query at $s$. If the stub designated for $q_1$ contains the query at $s$, the run then samples $\mathrm{Out}(q_1)$, and it is *useful* for $s$ if that returns a body. In short, a useful run is one in which the attacker finished the proof that was under way at $s$. We write $U(s)$ for this event, and put $P(s)=\Pr[U(s)\mid V(s)]$. To draw a *useful sample* is to make runs from $s$ until one is useful. The result is distributed as a run conditioned on $U(s)$.

A useful run $\omega$ opens the digest $d_i$ at $s$ to a *tuple* of roots, $`\tau(\omega)=(\mathrm{rt}_1,\ldots,\mathrm{rt}_i)`$. Under the last of these roots it opens one symbol for each *pair* $(\tau(\omega),p)$ with $p\in J_i$. A *table* $A$ at $s$ is a list of useful runs. It gives each tuple $\tau$ a string $`\Pi_{\tau}^A`$, whose symbol at $p$ comes from the first run that contains the pair $(\tau,p)$, and is $0$ if no run does. Three things can be said of a table.

- $\mathrm{Coll}(A)$ holds if $A$ has more than $K$ tuples, or if two of its runs open one pair to different symbols. All the tuples hash to the same $d_i$, so $\mathrm{Coll}(A)$ yields a $k$-collision of $H_s$ or, by Lemma 2, a collision of $h_w$. A table without Coll has at most $K\ell_i$ pairs.
- A useful run $\omega$ is *stale* for $A$ if it brings nothing new: $\mathrm{Coll}(A\cup\omega)$ fails, and all the pairs of $\omega$ already occur in $A$.
- A table of round 1 is *undecoded* if $`E(x,\Pi_{\tau}^A)=\bot`$ for each of its tuples $\tau$.

### The extractor and two collision finders

All three algorithms begin by running the main line and Out once. Call a state $s$ of round 1 *used* if $U(s)$ holds in that run.

- **The extractor Ext** runs a loop at each used $s$. It starts with an empty table and adds up to $M_1$ useful samples. It stops on Coll, or as soon as $E$ returns a witness from the string of the newest sample's tuple.
- **The finder $B_1$** looks for collisions in the first round. It draws $M_1$ useful samples at each used $s$, and wins on Coll. It never calls $E$.
- **The finder $B_2$** looks in the later rounds. It draws one useful sample $\omega$ at each used $s$. For $i=2,\ldots,r$ it goes to the round-$`i`$ fork state of $\omega$'s stub, draws a table $F$ of $M_i$ useful samples there, and wins on $\mathrm{Coll}(F\cup\omega)$.

**Proposition 5 (extraction at one level).** In this setting, let $M_1\ge 4K\ell_1$, and $M_i+1\ge 8(r-1)K\ell_i$ for $i\ge 2$. Let $a_1$ and $a_2$ be the probabilities that $B_1$ and $B_2$ win. Then Ext returns a witness at every used state, except with probability

```math
4K\sum_i\varepsilon_iQ_i2^{-b_i}+ne^{-M_1/8}+a_1+8a_2.
```

The expected times $t_1$, $t_2$ and $t_3$ of $B_1$, $B_2$ and Ext satisfy

```math
t_1\le T+C+M_1(Q_12^{-b_1}T+C),
```

```math
t_2\le T+2C+Q_12^{-b_1}T+\sum_{i\ge 2}M_i(Q_i2^{-b_i}T+C),
```

```math
t_3\le T+C+M_1(Q_12^{-b_1}T+nt_E+C).
```

The output of the loop at $s$ depends only on $s$ and fresh randomness.

The first term of the failure probability is for lucky challenges, the second for a loop that runs out of samples, and the last two for collisions. The proof sets two claims against each other. The first says that a large table leaves a further run little to reveal.

**Claim 1 (large tables saturate).** Let $`\omega_1,\ldots,\omega_{M+1}`$ be independent useful samples at a state of round $i$. The probability that Coll fails for all $M+1$ together, and that $`\omega_{M+1}`$ has a pair absent from the first $M$, is at most $K\ell_i/(M+1)$.

*Proof.* Let $X_j$ be the event that Coll fails for all $M+1$ samples and $\omega_j$ has a pair absent from all the others. Coll does not depend on the order of the samples, so by symmetry all the $X_j$ have the same probability. Each $X_j$ that holds has a pair of its own, so at most $K\ell_i$ of them hold at once. Take expectations. ∎

The second says that a run rarely succeeds on known symbols alone, as long as those symbols do not decode. Fix a state $s$ of round 1, with query $q_1$. Write $s'\succeq s$ if $s'$ has $s$ as a prefix and its query extends $q_1$, which includes the case $s'=s$. Let $i(s')$ be the round of $s'$. The attacker's chances of a lucky challenge from $s$ onward add up to

```math
\gamma(s)=K\sum_{s'\succeq s}\varepsilon_{i(s')}\Pr[V(s')\mid V(s)].
```

**Claim 2 (runs are rarely stale in every round).** Fix any tables $`A_{s'}`$ for all $s'\succeq s$, with $A_s$ undecoded. Given $V(s)$, the probability that the run is useful, and stale at all $r$ fork states of its stub, is at most $\gamma(s)$.

*Proof.* Consider a state $s'\succeq s$ of round $i$ whose prefix queries all had zero grinding bits. By normalization these queries define fork states $s_1=s,\ldots,s_i=s'$, and $s'$ contains the challenges $`\rho_1,\ldots,\rho_{i-1}`$. If $`A_{s'}`$ has at most $K$ tuples, let each tuple $\tau$ give a *candidate* $(\Pi_1,\rho_1,\ldots,\Pi_i)$, in which $\Pi_j$ is the string that $`A_{s_j}`$ gives to the first $j$ components of $\tau$. (Because $d_i$ hashes all the roots so far, there are at most $K$ candidates, rather than $K^i$.) Keep the candidates for which $E(x,\Pi_1)=\bot$ and the first $i-1$ rounds are doomed. They depend only on $s'$ and the fixed tables. So by condition 3, given $V(s')$, the challenge makes one of them alive with probability at most $K\varepsilon_i$. Summed over $s'$, this comes to at most $\gamma(s)$.

Now let the run be useful and stale in every round. Since $J_j$ is nonempty, the run's round-$`j`$ tuple occurs in $`A_{s_j}`$, which has at most $K$ tuples. Staleness makes $\Pi_j$ agree with every symbol that the run opens. So the verifier accepts the full transcript with the run's $m$, and some round $i$ turns doomed into alive. Also $E(x,\Pi_1)=\bot$, because $A_s$ is undecoded. The prefix at that round is therefore a kept candidate at $s_i$ that became alive. ∎

### Proof of Proposition 5

**One step of the loop.** For the analysis, give every state $s'$ of round $i\ge 2$ a table $`F_{s'}`$ of $M_i$ useful samples, empty if $P(s')=0$. These tables are independent of each other and of the run. Let $\beta(s)$ be the probability, given $V(s)$, that the run $\omega$ is useful and that $`\mathrm{Coll}(F_{s_i}\cup\omega)`$ holds at one of its states $s_i$ with $i\ge 2$.

Take an undecoded table $A$ at $s$, and a useful run that is stale for $A$. One of three things happens in the later rounds, and we bound the probability of each given $V(s)$.

- The run is stale in all of them. By Claim 2, averaged over the tables, this has probability at most $\gamma(s)$.
- It causes Coll in one of them. This has probability at most $\beta(s)$.
- In some round $i\ge 2$ it has a new pair without Coll. For each $i$, the event $U(s)$ is the disjoint union of the $U(s')$ over the states $s'\succeq s$ of round $i$, and given $U(s')$ the run is a useful sample at $s'$. So Claim 1 bounds this case by $`P(s)\sum_{i\ge 2}K\ell_i/(M_i+1)\le P(s)/8`$.

Dividing by $P(s)$, a useful sample is stale for $A$ with probability at most $(\gamma(s)+\beta(s))/P(s)+1/8$. Call $s$ *strong* if $\gamma(s)\le P(s)/4$ and $\beta(s)\le P(s)/8$. At a strong state this probability is at most $1/2$.

**The loop at a strong state.** Each sample now makes progress with probability at least $1/2$, and a table without Coll has room for only $M_1/4$ pairs, so the loop should stop in time. To be exact, note that its table is undecoded for as long as it runs, because a sample changes only the string on which $E$ is then rerun. Let $N_j$ be the number of pairs after $j$ samples. Let $Y_j=3^{-N_j}$ if the loop has not stopped by then, and $Y_j=0$ otherwise. A sample that is not stale either stops the loop or adds a pair, so $`\mathbb{E}[Y_{j+1}\mid\text{past}]\le(1/2+1/6)Y_j`$. A loop that has not stopped has $N_j\le K\ell_1\le M_1/4$. By Markov's inequality it survives $M_1$ samples with probability at most $(3^{1/4}\cdot 2/3)^{M_1}\le e^{-M_1/8}$, since $`0.8774<0.8824`$. The loop's randomness is independent of the first run, and $\sum_s\Pr[U(s)]\le n$. This gives the term $ne^{-M_1/8}$.

**States that are not strong are rarely used.** A state $s$ is used with probability $\Pr[V(s)]P(s)$. So the probability that some used state has $`P(s)<4\gamma(s)`$ is at most $`\sum_s\Pr[V(s)]\,4\gamma(s)`$. Each state $s'$ has $s'\succeq s$ for at most one $s$ of round 1, so this sum is at most $4K\sum_i\varepsilon_iQ_i2^{-b_i}$. If instead some used state has $\beta(s)>P(s)/8$, then $B_2$ wins at that state with conditional probability $\beta(s)/P(s)>1/8$. So this second event has probability at most $8a_2$.

**Collisions in the loop.** Run Ext and $B_1$ on the same samples. Adding runs to a table preserves Coll, so some loop stops on Coll with probability at most $a_1$. A loop can end only with a witness, with Coll, or by using up its samples, and this proves the bound on failure.

**Time.** Collecting $M$ useful samples at $s$ takes $M/P(s)$ runs in expectation. Whether run $j$ is made depends only on the earlier runs, so the expected cost is at most $(M/P(s))(T+\mathbb{E}[c_s\mid V(s)])$. Here $c_s$ is the cost of Out: it is $c(\eta,q_1)$ if the designated stub contains the query at $s$, and $0$ otherwise.

Suppose that this collection is started with probability $\Pr[U(s)]=\Pr[V(s)]P(s)$. Then $P(s)$ cancels. Since each designated stub has one query of round $i$, the sum over the states of that round is at most $M(Q_i2^{-b_i}T+C)$. In round 1, collections start with this probability by the definition of a used state. At a later state $s'\succeq s$, the finder $B_2$ starts one with probability $\Pr[U(s)]\Pr[U(s')\mid U(s)]=\Pr[U(s')]$, as required. Finally, Ext draws no more samples than $B_1$, and calls $E$ at most $M_1$ times at each used state. Adding $T+C$ for the first run gives the three bounds. ∎

## F. Extraction from a whole block

We now work down from the top. Lemma 4 opens the block proof and yields the bodies of its children. Proposition 5 turns those bodies into witnesses. The witness of a merge proof is again a list of bodies, so the extractor for one level serves as Out for the levels below.

At each level $`l<D`$, fix $K\ge 1$ and put

```math
\varepsilon=\sum_i\varepsilon_i2^{-b_i},\qquad M_1=4K\ell_1,\qquad M_i=8(r-1)K\ell_i\quad(i\ge 2).
```

Let $n$ be the expected number of distinct first queries among the active nodes of that level in accepted forests. When there are several levels, a subscript or superscript $l$ says which is meant.

**Theorem 1 (simultaneous knowledge soundness).** Suppose that the IOPs of levels $0,\ldots,D-1$ have the first-message property, and that the block proof's IOP has the transcript property. Take an attacker whose main line has time $T$ and $Q$ queries. Assume that at each level the two finders $B_1$ and $B_2$ built from it obey a work factor $W$, which like $K$ may depend on the level: a finder of expected time $t$ finds a collision of $h_w$ or a $(K+1)$-collision of $H_s$ with probability at most $t/W$. Then the construction has simultaneous knowledge soundness, with the following error and extraction time.

*(a) Depth 1.* Put $`c=(M_1+17)2^{-b_1}+8\sum_{i\ge 2}M_i2^{-b_i}`$. Then

```math
\kappa\le Q\varepsilon_S+\frac{Q^2}{2^{\sigma+1}}+4KQ\varepsilon+ne^{-M_1/8}+\frac{9T+cQ(T+t_S)}{W},
```

```math
t_{\mathrm{Ext}}\le T+(M_1+1)2^{-b_1}Q(T+t_E+t_S).
```

*(b) General form.* With the parameters of level $l$, put $`\bar{c}_l=(M_1+8)2^{-b_1}+8\sum_{i\ge 2}M_i2^{-b_i}`$ and $`c'_l=17+M_1+8\sum_{i\ge 2}M_i`$. Working down from $l=D-1$, define the cost $C_l$ of that level's bodies and the cost $e_l$ of its witnesses by

```math
C_l=n_lt_S+\sum_{l<j<D}m_je_j,\qquad e_l=C_l+M_1^{(l)}\big(Q2^{-b_1^{(l)}}T+n_lt_E^{(l)}+C_l\big).
```

Then $`t_{\mathrm{Ext}}\le T+\sum_le_l`$, and

```math
\kappa\le\kappa_S(Q)+\sum_{l<D}\Big(4K_lQ\varepsilon^{(l)}+n_le^{-M_1^{(l)}/8}+\frac{9T+\bar{c}_lQT+c'_lC_l}{W_l}\Big).
```

*Proof.* Order the active nodes of all accepted forests in some fixed way. For each first query $q$ that occurs, designate the stub of its first occurrence. That occurrence fixes a record $\mathrm{rec}(q)$ and a *parent*. The parent is either nothing, if the body was published, or a block proof, or the first query $q'$ of an active node at a higher level. In the last case $q'$ is itself designated, perhaps through another occurrence. Either way $q'$ contains the parent's statement, and so has $\mathrm{rec}(q)$ in some slot.

Define a body $\mathrm{Out}(q)$ and a witness $\mathrm{Wit}(q)$ from the top level down. According to the kind of parent, $\mathrm{Out}(q)$ is the published body, or the body in $q$'s slot of the witness from Lemma 4, or the body in $q$'s slot of $\mathrm{Wit}(q')$, where $q$'s slot is the first one that holds $\mathrm{rec}(q)$. It is $\bot$ if that witness is $\bot$. In turn, $\mathrm{Wit}(q)$ is $\bot$ if $\mathrm{Out}(q)=\bot$, and otherwise is the result of Ext's loop at the fork state of $q$.

This Out fits the setting of Section E at every level. The record $\mathrm{rec}(q)$ is the output of Derive, and a witness for the parent's statement contains a body that Check accepts for it. Loops answer the queries of their reruns from their own randomness, so they do not extend the history.

Next we bound the cost of Out. The extractor evaluates each $\mathrm{Wit}(q)$ once, from the top, and shares the results. Given the history, the distribution of $\mathrm{Out}(q)$ depends only on the chain of ancestors of $q$, so it is the same when $\mathrm{Out}(q)$ is sampled by itself. The shared evaluation computes each ancestor that it needs once, and the separate evaluations compute it at least once, so the assumption on the joint cost holds. By the time bound of Proposition 5, the costs of computing each $\mathrm{Wit}(q')$ of level $j$ by itself have an expected sum of at most $e_j$. A record determines its first query, so at most $m_j$ designated queries have the parent $q'$. A query directly under a block proof costs $t_S$. Hence $C_l$ bounds the quantity $C$ at level $l$.

Suppose now that Lemma 4 succeeds on all accepted block proofs, and that at each level every used state gets a witness. By induction from the top, every designated $q$ has a body and a witness. Every active wallet proof has the same statement as its designated first query, so the extractor succeeds. A union bound, with $Q_i\le Q$ and $a_1+8a_2\le(t_1+8t_2)/W_l$, gives (b).

For (a), we have $C_0=nt_S$. Distinct designated stubs have distinct fork states in each round, so $n\le Q2^{-b_i}$ for every $i$. Then $`c'_0n\le(17+M_1)Q2^{-b_1}+8\sum_{i\ge 2}M_iQ2^{-b_i}=cQ`$, and also $`\bar{c}_0\le c`$, which gives the error. The time follows from $e_0=nt_S+M_1(Q2^{-b_1}T+nt_E+nt_S)$ and $n\le Q2^{-b_1}$. ∎

One might fear that rewinding inside rewinding costs a factor $Q$ at every level. In fact $Q$ enters the running times only once. Each further level multiplies the extractor's time by about $`m_{l+1}M_1^{(l)}`$, and the collision term of level $l$ takes the cost of the level above times $`m_{l+1}c'_l`$. With the wallet and merge proofs of Section J, which grind 20 and 30 bits in their first round, we compute that one merge level of fan-in $2^{11}$ costs 12 to 13 bits, and two levels of fan-in $2^6$ cost 22 to 26 together.

The count in the last step of the proof also gives $n_l\le Q2^{-b_i^{(l)}}$ at every level, so decoding never dominates the time as long as $t_E^{(l)}$ and $t_S$ are at most $T$.

The theorem promises no witness for an inactive record, but the parent's first query must still contain that record in full. Otherwise a prover could choose it after seeing the parent's challenges, and condition 3 of the first-message property would have no fixed statement to apply to.

### Using the witnesses

The extractor delivers its witnesses after the run is over. So the way to use them is to show that, in a run where something went wrong, they solve a hard problem such as finding a collision of an application hash.

**Corollary 6 (application hashes).** Under the hypotheses of Theorem 1, let Viol be an event of the main line, and let $B_3$ be an algorithm of time at most $T$ that reads the extractor's output. Suppose that $B_3$ solves a search problem whenever Viol holds and the extractor has not failed. If that problem has work factor $W_a$ for the extractor followed by $B_3$, then $`\Pr[\mathrm{Viol}]\le\kappa+(t_{\mathrm{Ext}}+T)/W_a`$.

*Proof.* The extractor's run is distributed as a real run. So $B_3$ succeeds with probability at least $\Pr[\mathrm{Viol}]-\kappa$, in an expected total time of at most $`t_{\mathrm{Ext}}+T`$. ∎

For an example, let an honest party in the main line publish a commitment $h_a(v,\mathrm{rnd})$ to an amount $v$, and let $R_0$ ask for an opening of a given commitment to a given amount. Let Viol be the event that an active wallet proof of an accepted forest has a statement that opens this commitment to another amount. Then $B_3$ outputs the honest opening and the extracted one, which collide under $h_a$.

Since $`t_{\mathrm{Ext}}`$ grows at least with $QT$, the application hash loses about half its bits at depth 1, just as the proof's hashes do, and more at greater depth.

What a ledger needs is *supply integrity*, that no value is created, and *spend authority*, that only approved spends pass. For these events, $B_3$ is the ledger's accounting given witnesses, which depends on its rules and on $R_0$. This page fixes no ledger, so its application bits are those of Corollary 6, and they carry over to a ledger that has such a $B_3$. Theorem 5 of [the end-to-end theorem](../systems/end-to-end-theorem.md) is an accounting of this kind for one ledger.

## G. Chained queries and short records

So far every query repeats the statement and all the earlier digests. An implementation would rather keep a short running hash. That adds one collision term to our bounds, but it also improves them. Normalization had to allow the attacker $Q$ queries in each round. A chain forces the rounds into order by itself, so the attacker must divide its $Q$ queries among them.

The chain starts from a *chain value* $u_0=G(l,0,x)$ of $\sigma_c$ bits. The *chained query* of round $i$ takes the last chain value and returns the next:

```math
\hat{q}_i=(l,i,u_{i-1},d_i,\nu_i),\qquad G(\hat{q}_i)=(g_i,\rho_i,u_i).
```

A record need not carry the statement either. The *short record* is $(l,\text{identifier},u_0,\mathrm{stub},\rho_1,\ldots,\rho_r,y)$, where $y$ is a function of $(x,\rho_1,\ldots,\rho_r)$ that tells the circuit what it needs to know about $x$. For the wallet proof of Section J, $y$ is the right side of (V1), a random linear combination of the statement's 64-bit words, and the verifier reads nothing else of $x$. We replace Check by any predicate on a short record and a body that does not call $G$. Whenever the short record is derived from $(x,\mathrm{stub})$, acceptance by this predicate must imply acceptance by Check. A parent's statement lists the short records of its children in full.

**Lemma 7 (chained queries).** With chained queries and short records, Lemma 4, Theorem 1 and Theorem 4 below hold with $Q^2/2^{\sigma_c+1}$ added to the error, where for Theorem 4 $Q$ also counts the simulator's queries. Theorem 3 below holds with twice that added, where $Q$ counts all parties' queries up to the last proof. Moreover $\sum_iQ_i\le Q$, so the sums over rounds in $\varepsilon^{(l)}$, $\varepsilon_S$, $`\bar{c}_l`$ and $c$ may be replaced by maxima.

*Proof.* We simulate $G$ by a wrapper around an oracle $G'$ for the full queries of Section B. The wrapper tries to *interpret* each chained query as a full one. Say that a query has *type* $(l,i)$ if those are its first two components. A query of type $(l,0)$ is interpreted as its statement. A fresh $`\hat{q}_i`$ is interpreted if some earlier interpreted query of type $(l,i-1)$ returned the chain value $`u_{i-1}`$. In that case we take the first such query, and extend its interpretation by $(d_i,\nu_i)$.

The wrapper takes $(g_i,\rho_i)$ from $G'$ for interpreted queries, and draws all chain values and all other answers afresh. No two queries have the same interpretation, since by induction on $i$ an interpretation determines the preceding query, hence $`u_{i-1}`$, and hence $`\hat{q}_i`$. So the simulation is perfect. It is also normalized, and it makes at most one query to $G'$ for each original query, which gives $\sum_iQ_i\le Q$.

Let Bad be the event that a fresh chain value of type $(l,i)$ equals an earlier chain value of that type, or the chain input of an earlier query of type $(l,i+1)$. As in Lemma 4, it has probability at most $Q^2/2^{\sigma_c+1}$. Without Bad, the chained queries of every verified or honestly made proof are interpreted as that proof's full queries.

For extraction, Bad can be seen in the history, so we designate nothing in histories where it occurs. A short record determines $`\hat{q}_1`$, and hence its interpretation, so the count of children per parent in Theorem 1 is unchanged. The simulator defines $G'$ at full queries, and then issues the chained queries through the wrapper. For zero knowledge, the wrapper becomes part of the distinguisher, and we exclude Bad, up to the last proof, once in the real game and once in the simulated one.

Finally, the maxima follow from $\sum_iQ_i\le Q$, because Proposition 5, the bound $n\le Q_i2^{-b_i}$ and the bound on Flip all charge each round only for its own queries. ∎

## H. Zero knowledge and simulation

The simulator works in the usual way. It picks the challenges first, so that it knows which positions will be opened, and then programs $G$ to return them. The salt in the first nonce makes it unlikely that anyone has already asked those queries. What needs care is that our Merkle trees use a concrete hash, and collision resistance alone does not hide the unopened symbols.

We say that the Merkle leaves are *hiding with error $\delta$* if, for any address and any symbol $a$ that a distinguisher chooses, it tells the leaf value for $a$ from the leaf value for $0$, under a fresh salt, with advantage at most $\delta$. For the plain salted leaves of Section A, this is a computational assumption on $h_w$.

A commitment in the style of [Halevi and Micali](https://doi.org/10.1007/3-540-68697-5_16) avoids that assumption. Take a salt $R$ more than twice as long as a hash value. Whatever $h_w$ is, $h_w(R)$ is too short to reveal all of $R$, and enough randomness remains to make a one-time pad for $h_w(a)$.

**Lemma 8 (statistically hiding leaves).** Let $X_g$ be a universal family of hash functions with $\sigma_w$ output bits, and let its key $g$ be a public uniform string, drawn after $h_w$ is fixed. Let the value of a leaf be $h_w(\alpha,h_w(R),X_g(R)\oplus h_w(a))$, where $R$ is a uniform string of $2\sigma_w+2j$ bits. Then the statistical hiding error, maximized over $a$, has mean at most $2^{-j}$ over $g$. Lemma 2 still holds for these leaves.

*Proof.* Let $N=2^{2\sigma_w+2j}$, and let $N_z$ be the number of $R$ with $h_w(R)=z$. For two independent such $R$, let $\pi_g$ be the probability that their values $X_g(R)$ agree. Its mean over $g$ is at most $1/N_z+2^{-\sigma_w}$. By the Cauchy–Schwarz inequality, the distance of $X_g(R)$ from uniform, given $z$, is at most $\frac{1}{2}\sqrt{2^{\sigma_w}\pi_g-1}$. By Jensen's inequality, the mean of that distance is at most $\frac{1}{2}\sqrt{2^{\sigma_w}/N_z}$.

Now average over $z$ with weights $N_z/N$, and use $\sum_z\sqrt{N_z}\le\sqrt{2^{\sigma_w}N}$. The mean distance of $(h_w(R),X_g(R))$ from $(h_w(R),\text{uniform})$ is then at most $\frac{1}{2}2^{\sigma_w}/\sqrt{N}=2^{-j-1}$. For each $g$, adding a constant to the second component leaves this distance unchanged. So the triangle inequality gives $2^{-j}$, for all $a$ at once.

For binding, two equal leaf values have equal $h_w(R)$, hence equal $R$, hence equal $h_w(a)$, and hence equal $a$, unless one of these steps gives a collision. ∎

**The simulator**, on input $x$, takes four steps.

1. It draws the $s$-bit salt, and returns $\bot$ if $G$ is already defined at some point with this statement and salt. We call this the *salt rule*.
2. It draws $\rho_1,\ldots,\rho_r$, and runs the IOP's simulator $S$ on them.
3. It builds the trees with the simulated symbols at the positions $J_i$, and with $0$ elsewhere.
4. It imitates the grinding. In round $i$ it draws $b_i$-bit strings, one for each nonce, until one is zero. At each failed nonce it defines $G$ as the nonzero string and a uniform challenge, and it defines $G(q_i)=(0,\rho_i)$. Like the prover, it returns $\bot$ if the nonces run out.

**Theorem 3 (zero knowledge).** Suppose that the wallets' IOP is special honest-verifier zero knowledge with error $\zeta$, and that the Merkle leaves are hiding with error $\delta$ against algorithms that can run the whole game. Let a distinguisher receive $n_s$ proofs, at most $n_x$ of them for any one statement. Let $`Q_{\mathrm{pre}}`$ count the queries and proofs made before the last proof, and put $`\ell=\sum_{i:\ell_i>1}\ell_i`$. Then the distinguisher's advantage is at most

```math
n_xQ_{\mathrm{pre}}2^{-s}+n_s(\zeta+\ell\delta).
```

If $\delta$ is statistical, its time and its later queries may be unbounded. For the leaves of Lemma 8, the bound with $\delta=2^{-j}$ holds on average over the key $g$.

*Proof.* We turn the real prover into the simulator. First make it obey the salt rule. For one proof, the rule applies with probability at most $2^{-s}$ times the number of earlier queries and proofs with that statement. Each of those is counted for at most $n_x$ proofs, which gives the first term. When the rule does not apply, the prover's queries are all new and distinct, so their answers are independent and uniform. We may then draw them first, as the simulator does, without changing the distribution.

The strings $\Pi_i$ and the sets $J_i$ are now fixed before any leaf's salt is drawn. Replace the unread leaves by leaves for $0$, one at a time. Their salts are used nowhere else, so each replacement costs $\delta$.

The output and the values of $G$ now depend on the witness only through the symbols read and $m$. Replace these by the output of $S$, one proof at a time, at a cost of $\zeta$ each. ∎

The theorem covers aggregates too, since the distinguisher can compute them from the wallet proofs and $G$. A round needs no salts in its leaves if $S$ can output its whole string, jointly with the rest and within the same $\zeta$. The simulator then builds that tree from the whole string, the second step of the proof skips it, and the last step replaces it too, so $\ell$ counts only the salted rounds. The statistical form needs true randomness for the salts and for the IOP's prover, and expanding them from a seed adds the advantage against the generator.

Simulated proofs do not help an attacker to make proofs of its own. Every query of a proof contains that proof's first query, so an accepted proof whose first query was not simulated never meets a programmed point.

**Theorem 4 (extraction beside simulated proofs).** Theorem 1 holds unchanged in the simulation game, with the simulator's work counted in $T$. That bound is strict. So it counts the whole range of each nonce, and a strict bound on the time that $S$ takes on true statements, at which $S$ is stopped on false ones.

*Proof.* Put the simulator in the main line, and treat the values that it defines as the main line's own randomness. It defines only points that were undefined, and these are of two kinds: failed attempts in round 1, which have $g_1\ne 0$, and points that equal or extend a simulated $q_1$. At level 0, designate only first queries that were not simulated. Such a query has $g_1=0$, so it is not a failed attempt. A later query extends just one first query, so its extensions are of neither kind. All of them therefore get fresh answers. Take fork states only at freshly answered queries. Proposition 5 needs nothing more, and the higher levels, at which nothing is simulated, are unaffected. ∎

**Capping the grinding.** The 348-byte stub has three 4-byte counters. So each honest or simulated proof adds $2^{33.6}$ to $T$ and $Q$, and $2^{25}$ proofs would exceed the $2^{57.9}$ of Section J. A cap on the total avoids this. For $n_s$ such proofs, apply Theorem 1 or 4 to a main line that stops, with no output, once their searches in some round $i$ have together tried $(2n_s+512)2^{b_i}$ nonces. If the extractor's run reaches that point, it finishes the run and fails. On fresh answers, a Chernoff bound puts the probability of reaching it at $e^{-256}$ or less for each round. The simulator's strings are always fresh, and an honest prover's answers are fresh except with the probability $n_xQ2^{-s}$ of Theorem 3, plus the term of Lemma 7 if queries are chained. The sum of these terms is added to $\kappa$, and its product with the uncapped $T$ to $`t_{\mathrm{Ext}}`$. With three rounds of 20 bits, the grinding of $2^{30}$ wallet proofs then counts as $2^{52.6}$.

**From a real run to the simulation game.** Replace the honest wallets' proofs by simulated ones. If an event Viol depends on their provers only through the proofs and $G$, this changes $\Pr[\mathrm{Viol}]$ by at most the bound of Theorem 3, with $`Q_{\mathrm{pre}}\le Q`$. With plain leaves, Viol must also be decided efficiently, and $\delta$ is taken against algorithms that run the game and decide it. Corollary 6 then applies in the simulation game, with Theorem 4 in place of Theorem 1, and $B_3$ gets no witness for a proof whose first query was simulated.

**Binding to a transaction.** If $x$ includes the transaction's *sighash*, the digest that its signatures cover, then a proof for one transaction is no help with another. But Theorem 4 says nothing about a proof that keeps the first query of a simulated one. So it does not stop an attacker from altering a proof's body, or the later rounds of its stub, and a transaction's identifier should depend on neither.

## I. Ordinary recursion with one hash per level

The trouble with ordinary recursion was that one hash had to be an oracle and a circuit at the same time. With two hashes, the roles can be played one after the other. Let the wallet proofs be made with $H_0$ and the block proof with $H_1$. The block proof's circuit contains $H_0$, and otherwise we keep both hashes out of all circuits.

First treat $H_1$ as a random oracle, and $H_0$ as just a piece of code. Lemma 4 extracts the wallet proofs from every block proof. This turns an attacker on our ledger into an attacker on a ledger without aggregation. But in that ledger no circuit contains $H_0$. So we now treat $H_0$ as a random oracle and extract the witnesses, which leaves an attacker on a ledger with no proofs at all. Neither step rewinds.

This descent is folklore, and we write it out to count what it loses. In the same spirit, [Chiesa, Guan, Samocha and Yogev](https://eprint.iacr.org/2023/1646) show that recursion loses essentially no security when circuits may call the oracle and the underlying argument has a straight-line extractor.

### The scheme and its games

A proof of level $l$, for $0\le l\le D$, is made by Prove with one function $H_l$ for its trees, digests and challenges, and is published whole. Its Merkle nodes and digests have $\sigma$ bits. Level 0 uses plain Merkle leaves with $s'$-bit salts, and $R_0$ evaluates none of the $H_j$.

A *statement tree* is either a wallet's statement, or a level $l\ge 1$ with a circuit identifier and a list of statement trees of lower levels. A witness for $R_l$ is one proof for each child, accepted by that child's verifier. So $R_l$ contains the code of $`H_0,\ldots,H_{l-1}`$ only.

*Game $l$* is the ledger in which proofs go up only to level $l$. In place of a higher proof, the attacker hands over the proofs beneath it, and in Game $-1$ it hands over witnesses. The same *challenger* plays in all the games. It models the ledger, the honest wallets and the validators, and at the end it outputs a bit. It calls no $H_j$, since the game makes and verifies proofs on its behalf, and it meets proofs only in two ways.

- It may *issue* a pair $(x,w)\in R_0$, at most $n_s$ times. In Game $l\ge 0$ the attacker then receives $x$ and an honest proof of level 0. In Game $-1$ it receives only $x$.
- The attacker may *submit* a statement tree $y$, an opaque string and *evidence* $e$. The challenger receives $y$, the string, and a bit $`\mathrm{Ev}_l(y,e)`$ that says whether the evidence is accepted. Once the submitted trees have more than $`N_{\mathrm{max}}`$ nodes in total, it ignores all submissions, including the one that crossed the cap.

The evidence that $`\mathrm{Ev}_l`$ accepts depends on the level of $y$.

| The tree $y$ | Accepted evidence |
|-|-|
| has level at most $l$ | an accepted proof of $y$ |
| has level above $\max(l,0)$ | accepted evidence for each child |
| is a wallet's statement, and $l=-1$ | a witness, or a fixed token if $y$ was issued |

A real ledger reduces to Game $D$ under three hypotheses. Its validators process at most $`N_{\mathrm{max}}`$ nodes. Its honest aggregators use only data that the attacker sees, so that the attacker can run them. And its headers, proof of work, identifiers and size limits treat the bytes of a proof as the opaque string.

By *Game $l$ with $O$* we mean Game $l$ with $H_l$ replaced by a random oracle $O$, while $`H_0,\ldots,H_{l-1}`$ stay fixed functions.

**Theorem 2 (removing one level).** Suppose that the IOP of level $l$ has the transcript property and, if $l=0$, that it is special honest-verifier zero knowledge with error $\zeta$. Fix any $`H_0,\ldots,H_{l-1}`$. Let $A$ be an attacker of time $T$ in Game $l$ with $O$, in which all parties together make $Q$ queries and no statement is issued more than $n_x$ times. Then there is an attacker $B$ in Game $l-1$ such that the challenger's probabilities of output 1 in the two games differ by at most $\kappa_l(Q)$, where

```math
\kappa_l=Q\varepsilon^{(l)}+Q^2/2^{\sigma+1}\quad(l\ge 1),
```

```math
\kappa_0=Q\varepsilon^{(0)}+Q^2/2^{\sigma+1}+n_xQ2^{-s}+n_sQ2^{-s'}+n_s\zeta.
```

$B$ runs $A$ once, and takes time at most $`T+\theta Q+N_{\mathrm{max}}v_l`$, plus $n_s$ simulations if $l=0$. Here $\theta$ is the extra cost of normalizing, answering, logging and indexing one query by lazy sampling, and $v_l$ is the time for one verification and one extraction by Lemma 4.

*Proof.* Let $l\ge 1$. $B$ samples $O$ lazily, and relays everything between $A$ and the challenger. In submitted evidence, it verifies each proof of level $l$ that $`\mathrm{Ev}_l`$ would verify. There is at most one for each node, and $B$ stops at the cap of $`N_{\mathrm{max}}`$ nodes. It replaces a rejected proof by $\bot$, and an accepted one by the output of Lemma 4, which applies because $R_l$ does not depend on $O$. A witness for $R_l$ is exactly a list that $`\mathrm{Ev}_{l-1}`$ accepts. So the challenger sees the same bits in both games until an extraction fails, and Lemma 4 bounds the probability of that over the whole run.

Let $l=0$. Now $B$ must also supply the honest proofs, without their witnesses, so we first turn the honest prover into a simulator. Apply the salt rule and draw the answers to the challenge queries first, as in Theorem 3, at a cost of $n_xQ2^{-s}$. Next give the unread Merkle leaves uniform values, without querying $O$. This changes nothing until an omitted query equals another query, made or omitted. The omitted salts are now independent of the run, and a query shares its address with at most one leaf of each proof, so this step costs $n_sQ2^{-s'}$. Last, take the symbols read and $m$ from $S$, at a cost of $n_s\zeta$.

$B$ runs this simulator. It replaces a rejected proof by $\bot$, an accepted proof of an issued statement by the token, and any other accepted proof by its extracted witness. Programmed points carry only issued statements, so Lemma 4 applies to proofs of the last kind. ∎

With chained queries, the wrapper of Lemma 7 applies to each step of this proof. The sum in $\varepsilon^{(l)}$ becomes a maximum, and $Q^2/2^{\sigma_c+1}$ is added to $\kappa_l$, once for extraction and at $l=0$ twice more for simulation.

Because the theorem compares probabilities of an output, it serves for distinguishing games, such as privacy, as well as for games that the attacker tries to win. But $B$ plays against the concrete $`H_{l-1}`$, and the next step needs an attacker against an oracle. That gap is where the random-oracle heuristic comes in, once for each level.

**Corollary 9 (the whole descent).** Under the hypotheses of Theorem 2 at every level, let $A_D$ be an attacker in Game $D$ with concrete hashes. For $l=D,\ldots,0$, assume the random-oracle heuristic in this form: some attacker $A_l^O$ in Game $l$ with $O$ has the same time as $A_l$, and a probability of output 1 within $\eta_l$ of that of $A_l$. Let $Q_l$ be the number of queries in that game, and let $`A_{l-1}`$ be the attacker that Theorem 2 builds from $A_l^O$. Then the probabilities of output 1 for $A_D$ in Game $D$ and for $`A_{-1}`$ in Game $-1$ differ by at most $\sum_l(\kappa_l(Q_l)+\eta_l)$.

The times $T_l$ of the $A_l$ satisfy $`T_{l-1}\le T_l+\theta Q_l+N_{\mathrm{max}}v_l`$, and $`Q_l\le T_l+N_{\mathrm{max}}v_l`$. At $l=0$, add $n_s$ simulations to the first bound, and the queries of $n_s$ honest proofs to the second.

*Proof.* Alternate the assumption and Theorem 2, and use the triangle inequality. The challenger is the same in all the games, and so is the cap $`N_{\mathrm{max}}`$. Every query is made by $A_l^O$, by one of at most $`N_{\mathrm{max}}`$ verifications, or by an honest prover. ∎

Each of these $D+1$ uses of the heuristic is of the familiar kind, with an efficient challenger and a relation that does not depend on the idealized hash. Together they do not form one model. They also say nothing if $`H_l=H_{l-1}`$, or if the depth can grow. If the $H_l$ are tweaks of one primitive, then treating them as independent is a further heuristic.

A proof may also name its list of children by a digest under a fixed function, and keep the list in its witness. If an extracted list then differs from the one in the submitted tree, the two collide. $B$ finds this collision without rewinding, and its probability is added to $\kappa_l$.

### The same descent with native challenges

Our own construction at depth 1 allows the same argument, since no circuit contains the hash of its block proof.

**Proposition 10 (a second argument at depth 1).** Take the construction of Section B with $D=1$ and plain salted Merkle leaves, and with IOPs as in Theorem 2. Let the ledger meet the three hypotheses above, and read only the active statements of a forest. Suppose that $R_0$ and the challenger never evaluate $G$, and never evaluate $h_w$ or $H_s$ on inputs of the forms that the trees and digests of wallet proofs use. Then, for every fixed $h_w$ and $H_s$, the ledger game is within $\kappa_S(Q)$ of Game 0, where $H_0$ is $(h_w,H_s)$ with $G$ under the tags of level 0, and the attacker's time grows by $`\theta Q+N_{\mathrm{max}}v_1`$. One use of the random-oracle heuristic, for $(h_w,H_s)$ on those inputs, then leads to Game $-1$ with the loss $\eta_0+\kappa_0(Q_0)$, where $\eta_0$ and $Q_0$ are as in Corollary 9 and $\sigma=\min(\sigma_w,\sigma_s)$.

*Proof.* A submission is now the list of active wallet statements, with a forest as its evidence. $B$ simulates $G$ under the block proof's tags, and extracts from each accepted block proof by Lemma 4. It submits the stub and body of each active wallet proof, or $\bot$ if the forest is rejected. A single wallet proof at the top comes with its body. Derive followed by Check is the verifier of level 0, so Theorem 2 at $l=0$ gives the rest. ∎

If $R_0$ uses the same functions on other inputs, the heuristic treats the two ranges of inputs as independent, as for tweaks of one primitive above.

We thus have two arguments for one scheme. Both idealize $G$, but they prove different things. Theorem 1 asks only that collisions and multicollisions be hard to find in time about $cQT$. It delivers witnesses after the run, reaches a ledger only through Corollary 6, and does not cover signers with state or a budget. Proposition 10 idealizes the other two hashes as well, and in return reduces any ledger game to Game $-1$. It does not cover merge levels, or the Merkle leaves of Lemma 8.

## J. Protocols, parameters and costs

To put numbers into Theorem 1, we need the strengths of the hashes, and the lengths, errors and decoding times of the IOPs. We specify the wallet and merge IOPs, prove their round errors, and then count bits and costs.

### Generic work factors

We assume that the concrete hashes resist collisions and multicollisions as well as random functions do. For a random function with $\sigma$ output bits, $t$ queries contain a $k$-collision with probability at most

```math
\binom{t}{k}2^{-\sigma(k-1)}\le(t/W_k)^k,\qquad\text{where }W_k=(k/e)2^{\sigma(1-1/k)}.
```

Lemma 1 turns this into the work factor $W_k/2^{1+1/k}$. For plain collisions, the birthday bound gives the work factor $2^{\sigma/2-1}$. As $k$ grows, the exponent moves from half the digest's length toward all of it: $W_k$ is $2^{251.6}$ for 32-collisions on 256 bits, and $2^{257.6}$ for 16-collisions on 272 bits.

For $k>2$ the hash needs a wide internal state, because in an iterated hash successive collisions of the state multiply into multicollisions. This is [Joux](https://doi.org/10.1007/978-3-540-28628-8_19)'s attack, which [Nandi and Stinson](https://eprint.iacr.org/2004/330) describe and extend. We take a sponge of capacity 512, or a 512-bit chaining value, and so cap $W_s$ at $2^{255}$.

### The wallet proof

The prototype's wallet proof is an IOP of ten messages. It shares its fields, its code and the form of its relation with [our hiding binary-field IOP](../zero-knowledge/hiding-binary-iop.md), whose Section 2 names the sources of the method. Since each round costs a digest in the stub, it replaces that protocol's many sumcheck rounds of degree 2 by a few rounds of high degree, in the manner of [Gruen](https://eprint.iacr.org/2024/108)'s univariate skip.

**Notation.** The letters introduced here hold for this subsection and the next three. $\mathbb{K}=\mathrm{GF}(2^{64})$ holds the 64-bit words, in the basis $X^0,\ldots,X^{63}$, and $\mathbb{F}=\mathbb{K}[y]/(y^3+y+1)$. The points $w_x\in\mathbb{K}$, the tables $\mathrm{eq}$ and $\mathrm{ten}$, and the polynomial $\hat{f}$ of a vector $f$ are those of Section 3.1 of that page. Each challenge in $\mathbb{F}$ is uniform in a set $\mathcal{C}\subset\mathbb{F}\setminus\mathbb{K}$ of $2^{191}$ elements. Let $`\mathcal{H}_k=\{w_x:x<2^k\}`$, and let $`L^k_x`$ be its Lagrange polynomials. A table indexed by $`x<2^k`$ is *interpolated* in a variable by giving index $x$ the node $w_x$. For $`v\in\mathbb{F}^{64}`$ put $`\phi(v)=\sum_{t<64}v_t^{2^t}`$.

**The matrix.** The witness is a matrix $W$ of words, with $m=53$ rows and $2^{13}$ positions. It holds $2^{11}$ *blocks* of 200 words: word $j$ of block $b$ is in row $\lfloor j/4\rfloor$, at position $4b+(j\bmod 4)$. Rows 50 to 52 are random, and so are the first 32 blocks, which form the *zone* of positions $`p<128`$. In the zone, positions below 64 mask the opened columns, and positions 64 to 72 mask the seventh message. From position 73 on lie the *pads* $`\pi_n=\sum_{i<3}y^iW[3(n\bmod 16)+i,\,73+\lfloor n/16\rfloor]`$.

**The relation.** Let $`\mathbf{z}_b`$ be the bits of block $b$. The matrix is *valid* for the statement $`\mathsf{x}=(1,\mathsf{x}_1,\ldots,\mathsf{x}_7)`$ if four conditions hold.

- **(bits)** $`\mathsf{A}\mathbf{z}_b\circ\mathsf{B}\mathbf{z}_b=\mathsf{C}\mathbf{z}_b`$ for every $b\ge 32$, with fixed binary matrices. Their rows have indices $(i,j,q)$ with $`i,j<64`$ and $`q<3`$.
- **(mul)** $a_l\circ b_l=c_l$ in each *lane* $l=1,\ldots,\mathrm{Ln}$, and **(lin)** $`\mathsf{e}_l=0`$. These tables have entries in $\mathbb{F}$ and indices $(q,b)$ with $`q<3`$ and $b\ge 32$, and are fixed matrices times $W$.
- **(pub)** $`\langle W,\mathbf{P}_i\rangle=\mathsf{x}_i`$ for $`i<N`$. Here $N=8$, and $`\mathbf{P}_i`$ selects one word.

The constraints read neither the zone nor the random rows. The prototype has $\mathrm{Ln}=1$, and a block computes one BLAKE3 compression, one 64-bit addition and one 64-bit AND.

Write $b=16b''+b'$ with $`b'<16`$ and $`b''<128`$, so that the zone is $b''\le 1$. Let $a_0,b_0,c_0$ be the tables $\mathsf{A}\mathbf{z},\mathsf{B}\mathbf{z},\mathsf{C}\mathbf{z}$, with indices $(i,j,q,b',b'')$. All tables are zero on the zone and at $q=3$. We interpolate them over $`\mathcal{H}_6`$ in $i$ and in $j$, over $w_0,w_1,w_2$ in $q$, over $`\mathcal{H}_4`$ in $b'$ and over $`\mathcal{H}_7`$ in $b''$. Put $`\mathsf{s}=\sum_{j<64}X^j`$.

**The messages.** A polynomial is sent as its values on the stated nodes. Messages 2 to 5 are *padded*: they have 608 entries in all, and entry $n$ is sent as $`\mathsf{m}_n+\pi_n`$. For a given $W$, we write $h_1,\ldots,h_4$ for the interpolants of the unpadded values $\mathsf{m}$. The honest prover draws the random words uniformly, subject to $\dot{c}=0$ and $\Psi=0$, which steps 5 and 6 define.

1. The prover sends the oracle $U_0$, whose symbol at $`x<n_0`$ is the column $`(\widehat{W[r,\cdot]}(w_x))_{r<m}`$. $\to\rho$. Put $r_u=\rho^{2^u}$ for $`u<13`$ and $\mu_l=\rho^{l2^{13}}$. The weight of $(q,b)$ is $\mathrm{eq}(r,q+4b)$, which is $`\mathrm{eq}(r',q+4b')\,\mathrm{eq}(r'',b'')`$ for the first six and the last seven $r_u$.
2. $`P_1(Z)=\sum_{q,b}\mathrm{eq}(r,q+4b)\sum_jX^j(a_0b_0+c_0)(Z,j,q,b)`$, on $`\mathcal{H}_7\setminus\mathcal{H}_6`$. The interpolant $h_1$ takes the value 0 on $`\mathcal{H}_6`$. $\to z_1$.
3. $`P_2(Z)=\sum_{q,b}\mathrm{eq}(r,q+4b)(a_0b_0+c_0)(z_1,Z,q,b)`$, on $`\mathcal{H}_7`$. $\to z_2$. From here on, $a_0,b_0,c_0$ are taken at $(z_1,z_2)$.
4. $`P_3(Z',Z)=\sum_{l\ge 0}\mu_l\sum_{b''}\mathrm{eq}(r'',b'')(a_lb_l+c_l)(Z',Z,b'')`$, on $`\{w_0,\ldots,w_4\}\times\mathcal{H}_5`$. $\to(z',z_3)$. From here on, all tables are taken at $(z',z_3)$, and have the one index $b''$.
5. $`P_4(Z)=\sum_{l\ge 0}\mu_l(a_l^{+}b_l^{+}+c_l)(Z)`$, on $`\mathcal{H}_8`$. Here $a_l^{+}$ is $a_l$ with a mask $`\dot{a}_l`$ at $b''=0$, and $b_l^{+}$ is $b_l$ with a mask $`\dot{b}_l`$ at $b''=1$, so that the products at these two nodes stay zero. With $`\pi'_n=\pi_{608+n}`$, the masks $`\dot{a}_0,\dot{b}_0`$ and a further value $\dot{c}$ are $\phi$ of $`\pi'_0,\ldots,\pi'_{63}`$, of the next 64 pads and of the 64 after those, and $`\dot{a}_l=\pi'_{190+2l}`$, $`\dot{b}_l=\pi'_{191+2l}`$ for $l\ge 1$. $\to(z_4,\beta,\tau,\upsilon)$.
6. The vector $\mathsf{y}\in\mathbb{F}^{192+2\mathrm{Ln}}$, defined below. $\to(\sigma,\varpi,\kappa)$. Let $\gamma$ have the entries $\varpi\sigma^t$, then $\varpi^2\sigma^t$, then $\sigma^t$, each for $`t<64`$, and then $\varpi^3,\ldots,\varpi^{2+2\mathrm{Ln}}$. Each true $`\mathsf{y}_n`$ is an $\mathbb{F}$-linear form in $W$. Let $\mathbf{A}$ be the matrix with 64 rows that holds the coefficients of $`\sum_n\gamma_n\mathsf{y}_n`$, and also $`\kappa y^iw_r^{s_k}`$ in row $r$ at position $64+3k+i$, for $`i,k<3`$ and $(s_0,s_1,s_2)=(0,m-3,63)$. Then $`\langle W,\mathbf{A}\rangle=\sum_n\gamma_n\mathsf{y}_n+\kappa\Psi`$, which defines $\Psi$.
7. $`P_5(Y)=\sum_p\mathbf{A}(Y,p)W(Y,p)`$, with the rows interpolated over $`\mathcal{H}_6`$ and $W$ zero from row $m$ on. It is sent on $`\mathcal{H}_7`$ less the nodes $`w_m,\ldots,w_{63}`$, where the interpolant $h_5$ takes the value 0. $\to\varrho_0$. Put $f_1=W(\varrho_0,\cdot)$, the *folded row*, and $`\bar{U}_0=\sum_rL^6_r(\varrho_0)U_0[r,\cdot]`$.
8. The prover cuts $f_1$ into 16 rows of 512 consecutive entries, and sends the oracle $U_1$ of their encodings at length $n_1$. $\to\gamma_0$ and positions $`x_1,\ldots,x_{t_0}`$, one uniform in each of $t_0$ equal strata of $[0,n_0)$. Put $`\mathbf{a}_1=\mathbf{A}(\varrho_0,\cdot)+\sum_j\gamma_0^j\,\mathrm{ten}(w_{x_j})`$ and $`\mathsf{c}_1=h_5(\varrho_0)+\sum_j\gamma_0^j\bar{U}_0[x_j]`$.
9. $`P_6(Y)=\sum_{p<512}\mathbf{a}_1(Y,p)f_1(Y,p)`$ on $`\mathcal{H}_5`$, with the 16 rows interpolated over $`\mathcal{H}_4`$. The interpolant is $h_6$. $\to\varrho_1$. Put $f_2=f_1(\varrho_1,\cdot)$ and $`\bar{U}_1=\sum_iL^4_i(\varrho_1)U_1[i,\cdot]`$.
10. The prover sends $f_2$ in full. $\to\gamma_1$ and positions $`x'_1,\ldots,x'_{t_1}`$, in $t_1$ strata of $[0,n_1)$. Define $`\mathbf{a}_2`$ and $`\mathsf{c}_2`$ from $`\mathbf{a}_1(\varrho_1,\cdot)`$, $h_6(\varrho_1)$ and $`\bar{U}_1`$ as in step 8.

**The sixth message.** Steps 2 to 5 are a *zerocheck*. Each message must be consistent with the one before, which gives the errors

```math
\delta_1=h_1(z_1)+\sum_{j<64}X^jh_2(w_j),\quad\delta_2=h_2(z_2)+\sum_{q<3,\,b'}\mathrm{eq}(r',q+4b')h_3(w_q,w_{b'}),\quad\delta_3=h_3(z',z_3)+\sum_{b''}\mathrm{eq}(r'',b'')h_4(w_{b''}).
```

Let $\mathbf{w}$ be the public vector with $\langle\mathbf{w},\mathsf{m}\rangle=\beta^3\delta_1+\beta^2\delta_2+\beta\delta_3+h_4(z_4)$. What remains is to compare $h_4(z_4)$ with $P_4(z_4)$, which depends on the bits of $W$, while the commitment is to words. A *ring switch*, after [Diamond and Posen](https://eprint.iacr.org/2024/504), bridges this. For $`k<3`$, the value of $a_0$, $b_0$ or $c_0$ at $z_4$ is $`\sum_{b,j,u}e_bD_k[u,j]\,\mathbf{z}_b[u,j]`$, where $`\mathbf{z}_b[u,j]`$ is bit $u$ of word $j$, $`e_b=L^7_{b''}(z_4)L^4_{b'}(z_3)`$ off the zone, and $D_k$ is public. Let $`X^{*}_u`$ be the basis of $\mathbb{K}$ dual to $X^u$ under the trace to $`\mathbb{F}_2`$. With $W[b,j]$ for word $j$ of block $b$, and the power $2^{-t}$ for the inverse of the power $2^t$ on $\mathbb{F}$, put

```math
\mathsf{y}^{\circ}_{64k+t}=\sum_{b,j}e_b^{2^{-t}}\Big(\sum_uD_k[u,j]^{2^{-t}}X^{*}_u\Big)W[b,j].
```

Raising to the power $2^t$ is additive and fixes bits, and $`\sum_t(X^{*}_uX^v)^{2^t}`$ is the trace. So $\phi$ of the $k$-th group of 64 entries is the value that we want. Let $`\mathsf{y}^{\circ}_{190+2l}`$ and $`\mathsf{y}^{\circ}_{191+2l}`$ be $a_l(z_4)$ and $b_l(z_4)$. The true message is $`\mathsf{y}_n=\mathsf{y}^{\circ}_n+\lambda_n\pi'_n`$, where $\lambda$ lists $L^7_0(z_4)^{2^{-t}}$, then $L^7_1(z_4)^{2^{-t}}$, then $\upsilon^{2^{-t}}$, and then $L^7_0(z_4),L^7_1(z_4)$ for each lane. Its entry 128 also carries the linear terms

```math
\langle\mathbf{w},\pi\rangle+\sum_{i<N}\tau^{i+1}\langle W,\mathbf{P}_i\rangle+\sum_{l\ge 1}\big(\mu_lc_l(z_4)+\tau^{N+l}\mathsf{e}_l(z_4)\big).
```

**The verifier** accepts if four equations hold, where $\mathsf{y}^{(k)}$ is the $k$-th group of 64 entries and $\mathsf{m}+\pi$ is what was sent:

```math
\langle\mathbf{w},\mathsf{m}+\pi\rangle+\phi(\mathsf{y}^{(0)})\phi(\mathsf{y}^{(1)})+\phi(\mathsf{y}^{(2)})+\sum_{l\ge 1}\mu_l\mathsf{y}_{190+2l}\mathsf{y}_{191+2l}=\sum_{i<N}\tau^{i+1}\mathsf{x}_i,\tag{V1}
```

```math
\sum_{r<m}h_5(w_r)=\langle\gamma,\mathsf{y}\rangle,\tag{V2}
```

```math
\sum_{i<16}h_6(w_i)=\mathsf{c}_1,\tag{V3}
```

```math
\langle\mathbf{a}_2,f_2\rangle=\mathsf{c}_2.\tag{V4}
```

With 256-bit nodes, $n_0=50\cdot 2^{12}$ and $t_0=50$, so the first matrix has rate 1/25 and $\ell_1=2^{17.6}$. The second has $n_1=30\cdot 2^{12}$, $t_1=30$, rate 1/240 and $\ell_8=2^{16.9}$. With wider nodes we take $t_0=52$ and $n_0=52\cdot 2^{12}$, or $\ell_1=2^{17.7}$. All other messages are read in full. The prover grinds 20 bits in rounds 1, 8 and 10. A [program written from these formulas](../../code/recursion/native-challenge-aggregation/prover/src/bin/spec_check.rs) tests that the prototype's proofs satisfy them, and that its verifier uses the same weights.

### The merge proof

Merge proofs need an IOP of their own, because the block proof's has over 100 rounds, and would leave a stub of several kB. We use the same protocol with five changes.

- It is *plain*: there is no zone, no random row, pad or mask, and no $\upsilon$ or $\kappa$.
- There are $2^{\mathrm{nb}}$ blocks, and the rows of $W$ are indexed by the top $k_0$ bits of the 8-bit index of a word, so that a row has $2^{\mathrm{nb}+8-k_0}$ positions. Step 1 has $\mathrm{nb}+2$ in place of 13, $\mathbf{A}$ has $2^{k_0}$ rows, and step 7 uses $`\mathcal{H}_{k_0}`$ and $`\mathcal{H}_{k_0+1}`$. The wallet proof has $\mathrm{nb}=11$ and $k_0=6$.
- The index of a block is cut into $s$ pieces of $`\mathrm{nb}_1,\ldots,\mathrm{nb}_s`$ bits, and the weights $\mathrm{eq}(r,\cdot)$ factor accordingly. Step 4 treats the first piece and step 5 the last. Each piece between them has a message of its own, the sum over the later pieces as a polynomial on $`\mathcal{H}_{\mathrm{nb}_u+1}`$, with one more error $\delta$ and one more power of $\beta$.
- Steps 8 and 9 are repeated for $J$ matrices, the $l$-th with $2^{k_l}$ rows and $t_l$ equal strata, with one equation like (V3) for each.
- In (pub), the weights $`\mathbf{P}_i`$ and targets $`\mathsf{x}_i\in\mathbb{F}`$ are any functions of the statement.

There are $6+s+2J$ messages. The last change is what lets the protocol prove $R_l$. The hash calls, squarings and products of a child's Check go into (bits), (mul) and (lin). For (V4), the body carries a copy of the last weight vector, which is $`\mathbf{a}_2`$ for a wallet proof. What is left is linear in the words of the body: the verifier's equations, and the equalities that fix that copy, the digests and the bits of the positions. One more equality sets to 1 the word from which the child's blocks read their constant. These make fewer than $2^{13}$ equations of type (pub) for each child. For a wallet proof their coefficients depend only on the challenges and on the value $y$ of the short record. The last weight vector of a merge proof also depends on its statement, through the $`\mathbf{P}_i`$, so its $y$ consists of the right side of (V1) and that vector, which Derive computes. As always, we take the circuit to be correct, which here means that a valid $W$ holds bodies that Check accepts.

The shapes that we use are estimates, from [a search](../../code/recursion/native-challenge-aggregation/round_errors.py) that minimizes the hash calls of their Check. They have $k_0=8$, 200 rows, $s=3$, full-width digests, and a first matrix of rate 1/3.9 with 124 queries. They grind 30 bits in the first round and 20 in each round that draws positions.

| Merge of | Blocks | Messages | $\log_2$ of the long messages' lengths | Hash calls of Check, 512-bit nodes |
|-|-|-|-|-|
| $2^{11}$ wallet proofs | $2^{23}$ | 15 | 25.0, 24.2, 20.1, 16.0 | 11,838 |
| $2^{6}$ wallet proofs | $2^{18}$ | 13 | 20.0, 19.2, 16.0 | 8,548 |
| $2^{6}$ of those merges | $2^{20}$ | 13 | 22.0, 21.2, 17.0 | 9,679 |

The estimate covers lengths, errors and hash calls. It leaves out the validators' work on the coefficients of (pub) and on $y$.

### Round errors

A cheating prover's oracle need not be a codeword, so we follow all the codewords near it. For each matrix $U_l$, of length $n_l$ and degree $D_l$ (one less than the length of a row), fix a *threshold* $A_l\le n_l$ with $A_l^2>n_lD_l$. The *list* $\Lambda(U)$ of an oracle at level $l$ is the set of tuples of rows whose encodings all agree with $U$ on a common set of at least $A_l$ positions. We take two facts from [our page on mutual correlated agreement](../short-proofs/johnson-correlated-agreement.md). A list has at most $L_l=\lfloor n_l(A_l-D_l)/(A_l^2-n_lD_l)\rfloor$ elements (its Lemma 11). And for a curve of degree $2^{k_l}-1$, at most $`\mathsf{E}_l`$ challenges are bad, where $`\mathsf{E}_l`$ is the bound of part 1 of its theorem at $A_l$ or at any lower threshold. (Lean checks that theorem for lines, and curves have the written proof.)

The *decoder* $E$ computes $\Lambda(U_0)$, and returns a valid element if there is one.

**Theorem 11 (round errors).** The wallet and merge IOPs are perfectly complete, the first for $\mathrm{Ln}\le 40$, when its pads fit in the zone. They have the first-message property with the errors below, where $`L_{J+1}=1`$. They also have the transcript property with the same errors, and with an extractor that encodes and interpolates each row of each matrix once, and then tests the relation.

| Challenge | Error times $\lvert\mathcal{C}\rvert$ |
|-|-|
| $\rho$ | $(\mathrm{Ln}+1)2^{\mathrm{nb}+2}L_0$ |
| $z_1$, $z_2$ | $127L_0$ each |
| $(z',z_3)$ | $`(2^{\mathrm{nb}_1+1}+3)L_0`$ |
| A middle piece $u$ | $`(2^{\mathrm{nb}_u+1}-1)L_0`$ |
| $(z_4,\beta,\tau,\upsilon)$ | $`\max(2^{\mathrm{nb}_s+1}-1,\,2^{\mathrm{nb}_s}-1+N+\mathrm{Ln},\,s+1)\,L_0`$ |
| $(\sigma,\varpi,\kappa)$ | $`\max(65,\,2+2\mathrm{Ln})\,L_0`$ |
| $\varrho_l$ | $`\mathsf{E}_l+(2^{k_l+1}-1)L_l`$ |
| $\gamma_l$ and positions in $U_l$ | $`L_{l+1}\big(\lvert\mathcal{C}\rvert((A_l-1)/n_l)^{t_l}+t_l\big)`$ |

*Proof.* We write out the wallet proof, and then say what changes. After each challenge we name a set of *candidates*, and say which are *live*. Each candidate has at most one *parent* among the candidates of the round before. A challenge is exceptional if it leaves a live candidate without a live parent. We show that the table bounds the density of these challenges, that live means valid before $\rho$, and that the verifier accepts only if the one last candidate is live.

*Rounds 1 to 6.* The candidates are the matrices $W\in\Lambda(U_0)$, and each is its own parent. Its entries lie in $\mathbb{K}$, since each row interpolates more than $D_0$ values in $\mathbb{K}$ at points in $\mathbb{K}$. It fixes the pads and masks, and hence $\mathsf{m}$ and the $P_u$. We count the challenges that make one candidate live that was not, and multiply by $L_0$. A nonzero polynomial of total degree $d$ vanishes on at most a fraction $d/\lvert\mathcal{C}\rvert$ of $\mathcal{C}^k$. Put $`\Gamma=\sum_{l\ge 1}\mu_l\sum_{q,b}\mathrm{eq}(r,q+4b)(a_lb_l+c_l)(q,b)`$. Each item begins with what live means. Up to $z_2$ it also includes (lin) and (pub), and after $(z',z_3)$ it includes (pub). No challenge changes these.

- *After $\rho$:* $P_1(w_i)+\mathsf{s}\Gamma=0$ for all $`i<64`$. Suppose that (bits) or (mul) fails. At $w_i$, the inner sum of $P_1$ packs 64 one-bit errors into a word, which is zero only if they all are. A nonzero table has a nonzero multilinear extension, and $r_u=\rho^{2^u}$ sends its monomials to distinct powers of $\rho$ below $2^{13}$. The factors $\mu_l$ put the lanes in disjoint ranges above that, and $\mathsf{s}\ne 0$. So for some $i$ we have a nonzero polynomial in $\rho$ of degree below $(\mathrm{Ln}+1)2^{13}$.
- *After $z_1$:* $h_1(z_1)=P_1(z_1)+\mathsf{s}\Gamma$. The difference has degree at most 127, and on $`\mathcal{H}_6`$ it equals $P_1+\mathsf{s}\Gamma$.
- *After $z_2$:* $\delta_1=0$ and $h_2(z_2)=P_2(z_2)+\Gamma$. We have $`\sum_jX^j(P_2(w_j)+\Gamma)=P_1(z_1)+\mathsf{s}\Gamma`$. So if the previous equation fails and $\delta_1=0$, then $h_2\ne P_2+\Gamma$, and both have degree at most 127.
- *After $(z',z_3)$:* $\delta_1=\delta_2=0$, $h_3(z',z_3)=P_3(z',z_3)$, and $`\mathsf{e}_l(z',z_3,b'')=0`$ for all $l$ and $b''$. The sum of $P_3$ under the weights of $\delta_2$ is $P_2(z_2)+\Gamma$. So if the previous equation fails and $\delta_2=0$, then $h_3+P_3$ is nonzero, of total degree at most $4+31$. If (lin) fails, some $`\mathsf{e}_l(\cdot,\cdot,b'')`$ is nonzero, of total degree at most $2+15$.
- *After $(z_4,\beta,\tau,\upsilon)$:* (V1) holds for the true $\mathsf{y}$ of $W$. For that $\mathsf{y}$, the ring switch gives $\phi(\mathsf{y}^{(0)})=a_0^{+}(z_4)$ and $\phi(\mathsf{y}^{(1)})=b_0^{+}(z_4)$, and $\phi(\mathsf{y}^{(2)})$ is $c_0(z_4)+\upsilon\dot{c}$ plus the linear terms. So the error of (V1) is

  ```math
  \beta^3\delta_1+\beta^2\delta_2+\beta\delta_3+(h_4+P_4)(z_4)+\upsilon\dot{c}+\sum_{i<N}\tau^{i+1}(\langle W,\mathbf{P}_i\rangle+\mathsf{x}_i)+\sum_{l\ge 1}\tau^{N+l}\mathsf{e}_l(z_4).
  ```

  The terms have no monomial in common, and their coefficients are fixed before the challenge. The sum of $P_4$ under the weights of $\delta_3$ is $P_3(z',z_3)$, because the masks leave the values at the nodes unchanged. So if $W$ was not live, one of $\delta_1$, $\delta_2$, $\delta_3$, $h_4+P_4$, the errors of (pub) and the polynomials $`\mathsf{e}_l`$ is nonzero. The total degree is at most $\max(255,127+N+\mathrm{Ln})$.
- *After $(\sigma,\varpi,\kappa)$:* (V1) holds for the $\mathsf{y}$ that was sent, and $\langle\gamma,\mathsf{y}\rangle=\langle W,\mathbf{A}\rangle$. If $W$ was not live and (V1) holds, then $\mathsf{y}$ differs from the true vector, by $\Delta\ne 0$. The error of the second equation is $\langle\gamma,\Delta\rangle+\kappa\Psi$, whose monomials are distinct and have degree at most $\max(65,2+2\mathrm{Ln})$.

*Round 7.* After $\varrho_0$, the candidates are the $`f\in\Lambda(\bar{U}_0)`$, and $f$ is live if (V1) and (V2) hold and $h_5(\varrho_0)=\langle\mathbf{A}(\varrho_0,\cdot),f\rangle$. Write $`\sum_rL^6_r(Z)U_0[r,\cdot]=\sum_{e<64}Z^eV_e`$. The $L^6_r$ are linearly independent, so each row of $U_0$ is a $\mathbb{K}$-linear combination of the words $V_e$. Let $\varrho_0$ not be bad for this curve, and let $S$ be the set on which $\hat{f}$ agrees with $`\bar{U}_0`$. Then every $V_e$, and hence every row of $U_0$, is a codeword on $S$. Interpolating the rows on $S$ gives a $W\in\Lambda(U_0)$ with $f=W(\varrho_0,\cdot)$, since the two encodings agree on more than $D_0$ points. This $W$ is the parent. For a bad $\varrho_0$ there is none. If $W$ is not live and (V1) and (V2) hold, then $`\sum_{r<m}h_5(w_r)\ne\langle W,\mathbf{A}\rangle=\sum_{r<m}P_5(w_r)`$. So $h_5\ne P_5$, both of degree at most 127, and $P_5(\varrho_0)=\langle\mathbf{A}(\varrho_0,\cdot),f\rangle$. That leaves at most 127 challenges for each $W$.

*Round 8.* The candidates are the elements of $\Lambda(U_1)$, read as vectors $f$ of length $2^{13}$. Such an $f$ is live if (V1) and (V2) hold and $`\langle\mathbf{a}_1,f\rangle=\mathsf{c}_1`$. Its parent is $f$ itself if $`f\in\Lambda(\bar{U}_0)`$, and otherwise it has none. The error of the last equation is a polynomial in $\gamma_0$ of degree at most $t_0$. Its constant term is $h_5(\varrho_0)+\langle\mathbf{A}(\varrho_0,\cdot),f\rangle$, and its other coefficients are $`\hat{f}(w_{x_j})+\bar{U}_0[x_j]`$. If the parent exists and is not live, the constant term is nonzero. If there is none, $\hat{f}$ agrees with $`\bar{U}_0`$ on at most $A_0-1$ positions. All the $x_j$ then fall among these with probability at most $((A_0-1)/n_0)^{t_0}$, since a product of densities is at most the power of their mean, and otherwise some coefficient is nonzero. The list $\Lambda(U_1)$ is fixed before the challenge, so we multiply by $L_1$.

*Rounds 9 and 10.* Round 9 is like round 7, with the candidates $`\Lambda(\bar{U}_1)`$, with (V3) added to the equations that must hold, and with degrees 15 for the curve and 31 for $h_6+P_6$. Round 10 is like round 8, with the single candidate $f_2$, which is live exactly if the verifier accepts.

*The two properties.* Call a nonempty partial transcript alive if it has a live candidate. If $E$ returns $\bot$, no candidate is live before $\rho$. So if also the prefix is doomed, no candidate of the round before is live, and a challenge that makes the extension alive is exceptional. This is condition 3, and conditions 1 and 2 hold by definition. For the transcript property, an accepted transcript with no exceptional challenge has a chain of live parents from $f_2$ back to a valid $W$. The extractor follows it, by encoding the candidate, reading off $S$ and interpolating. It returns $\bot$ if some $S$ is too small or the matrix at the end is not valid.

*Merge proofs.* Terms with pads, masks, $\upsilon$ or $\kappa$ vanish. After the challenge $z$ of a middle piece, live means that the errors $\delta$ so far are zero, that $h(z)=P(z)$ for this piece's message, that the tables $`\mathsf{e}_l`$ vanish at the challenges so far, and that (pub) holds. The argument is that of $(z',z_3)$ in one variable, with degrees $`2^{\mathrm{nb}_u+1}-1`$ and $`2^{\mathrm{nb}_u}-1`$. The powers of $\beta$ go up to $s+1$, and rounds 8 and 9 repeat.

*Completeness.* For a valid $W$ with $\dot{c}=\Psi=0$ and the true messages, $\Gamma=0$, $P_1$ vanishes on $`\mathcal{H}_6`$, each $h_u$ is $P_u$, and every error above is zero. ∎

At rate $\bar{\rho}$, unique decoding needs an agreement of $(1+\bar{\rho})/2$. [List decoding](../../06-short-proofs.md) gets close to the Johnson bound, which is only $\sqrt{\bar{\rho}}$. The Guruswami–Sudan algorithm has a parameter $\mu$, its *multiplicity*, and works at the threshold $`A=\lceil(1+1/(2\mu))\sqrt{nD}\,\rceil`$, so a larger $\mu$ comes closer to that bound but takes more time. We sized the proofs for $\mu=300$ and 3 in the two matrices of the prototype, 300 and 5 with wider nodes, and 100 in the first matrix of a merge proof. [We compute](../../code/recursion/native-challenge-aggregation/round_errors.py) the errors $\varepsilon_i2^{-b_i}$, checking each certificate for $`\mathsf{E}_l`$ in exact arithmetic.

| Round | 1 | 2, 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|-|-|-|-|-|-|-|-|-|-|
| Bits, 256-bit nodes | 186.7 | 173.7 | 175.6 | 172.7 | 174.7 | 137.3 | 130.4 | 156.5 | 131.9 |
| Bits, wider nodes | 186.7 | 173.7 | 175.6 | 172.7 | 174.7 | 137.2 | 135.8 | 154.5 | 134.5 |

With $\varepsilon$ the maximum over the rounds, as Lemma 7 allows, $4K\varepsilon$ is $2^{-128.4}$ for the prototype at $k=2$, and $2^{-128.6}$ for wider nodes at $k=16$. The three merge proofs have $\varepsilon\le 2^{-130.1}$.

The threshold $A_0$ belongs to the analysis, and we may raise it to get a faster decoder. This matters because list decoding is slow at high multiplicity. The decoder lists the codewords near each row, and then joins the lists row by row, keeping the tuples that agree on $A_0$ common positions. We estimate its time by the first step, in which Kötter's interpolation takes about $(B+1)c^2$ field operations for $c=n\mu(\mu+1)/2$ conditions and degree $B=\lfloor(\mu A-1)/D\rfloor$. For the prototype, $\mu=300$, 30 and 3 give $t_E\approx 2^{83}$, $2^{66}$ and $2^{50}$, and lose 0, 1 and 11 bits of $\varepsilon$. For the largest merge proof, unique decoding takes about $2^{42}$ and loses 37 bits.

### Zero knowledge of the wallet proof

**Proposition 12 (zero knowledge of the wallet IOP).** Let $t_0\le 64$, and let $\mathrm{Ln}\le 40$, so that the pads fit in the zone. The wallet IOP is special honest-verifier zero knowledge with $\zeta=0$, and its simulator outputs the whole string $U_1$.

*Proof.* Fix a valid witness and the challenges. We show that $\mathsf{m}+\pi$, $\mathsf{y}$, $f_1$, $P_5$ and the opened columns of $U_0$ have a distribution that the simulator can sample. The rest of the view, and all of $U_1$, is a function of $f_1$ and the challenges.

Let $`v=\prod_{m\le r<64}(Y+w_r)`$. A column of $W$ is a polynomial $W(Y,p)=v(Y)u_p(Y)$, and this is a bijection between $\mathbb{K}^m$ and the $u_p\in\mathbb{K}[Y]$ of degree below $m$. Let $\chi\in\mathbb{K}[Y]$ be the minimal polynomial of $\varrho_0$. It has degree 3, because $\varrho_0\notin\mathbb{K}$, and three distinct roots in $\mathbb{F}$, none of them a root of $v$. Write $`u_p=\bar{u}_p+\chi u'_p`$ with $`\deg\bar{u}_p<3`$. Then $f_1[p]$ and $`\bar{u}_p`$ determine each other.

*Messages 2 to 6.* The pads are uniform and independent, except that $\dot{c}=0$ fixes $`\pi'_{128}`$. Every $\lambda_n$ is nonzero, since $z_4,\upsilon\notin\mathbb{K}$. So the entries $`\mathsf{y}_n`$ with $n\ne 128$ are uniform. Given the $`\pi'_n`$, the vector $\mathsf{m}$ is fixed, and so $\mathsf{m}+\pi$ is uniform. By completeness, (V1) then determines $`\mathsf{y}_{128}`$.

*The folded row.* Fix all the pads, which lie in rows below 48. Outside positions 64 to 72, $f_1[p]$ contains $`\sum_{r=50}^{52}L^6_r(\varrho_0)W[r,p]`$ with three free uniform words. Each $L^6_r(\varrho_0)$ is a common nonzero factor times $1/(\varrho_0+w_r)$. A relation over $\mathbb{K}$ among three of these would give a nonzero polynomial of degree at most 2 with the root $\varrho_0$, so they form a basis of $\mathbb{F}$, and $f_1[p]$ is uniform. At positions 64 to 72, put $`\omega_k=\sum_iy^iu'_{64+3k+i}`$, which ranges over the polynomials over $\mathbb{F}$ of degree at most $m-4$, and $`\omega=\sum_kY^{s_k}\omega_k`$. Since $m-3\le 63\le 2m-6$, the map to $\omega$ is onto the polynomials of degree at most $m+59$. These columns add $\kappa v\chi\omega$ to $P_5$, and the sum of $v\chi\omega$ over $`\mathcal{H}_6`$ to $\Psi$. That sum is an $\mathbb{F}$-linear function of $\omega$. It is 1 at $\omega=Y^{m-4}$, because the polynomial $s_6$ with the roots $`\mathcal{H}_6`$ has derivative 1, and so the sum over $`\mathcal{H}_6`$ of a polynomial of degree at most 63 is its coefficient of $Y^{63}$. So the condition $\Psi=0$ leaves the $`\bar{u}_p`$ uniform, and $f_1$ is uniform and independent of messages 2 to 6.

*The seventh message.* Fix everything but the $`u'_p`$ for $`p<73`$. The weights $\mathbf{A}$ vanish at $`p<64`$. So $P_5$ is a fixed polynomial plus $\kappa v\chi\omega$, with $\kappa\ne 0$ and $\omega$ uniform subject to $\Psi=0$, which is (V2). The polynomials $v\chi\omega$ are all the multiples of $v\chi$ of degree at most 126. Hence $P_5$ is uniform among the multiples of $v$ of degree at most 126 that satisfy (V2) and have given values at the roots of $\chi$. These roots are $\varrho_0^{e}$ for $e=1,2^{64},2^{128}$, and the values are $`\sum_p\mathbf{A}(\varrho_0^e,p)f_1[p]^e`$, because $W(Y,p)$ has coefficients in $\mathbb{K}$. They depend only on $f_1$.

*The columns.* The column at $x_j$ is the polynomial $`\sum_p\mathrm{ten}(w_{x_j})[p]\,u_p`$. Its residue modulo $\chi$ is fixed by $`\hat{f}_1(w_{x_j})`$. Its quotient contains $`\sum_{p<64}\mathrm{ten}(w_{x_j})[p]\,u'_p`$. The first 64 entries of $\mathrm{ten}$ are a basis of the polynomials of degree below 64, and the $t_0\le 64$ points are distinct, so these sums are uniform and independent. Each column is thus uniform subject to $`\bar{U}_0[x_j]=\hat{f}_1(w_{x_j})`$, independently of $P_5$. ∎

So only the first tree needs salts, and $\ell=\ell_1$ in Theorem 3. Two programs test the masks: [one](../../code/recursion/native-challenge-aggregation/prover/src/bin/view_rank.rs) measures the rank of the prototype's view under fixed challenges, and [the other](../../code/recursion/native-challenge-aggregation/mask_rank.py) shows over a toy field that six masking positions in place of nine would not suffice.

### The block proof

The block proof uses [our hiding binary-field IOP](../zero-knowledge/hiding-binary-iop.md) without its masks, at rate 1/5.5 with 88 queries to the first matrix and 20 grinding bits. Theorem 1 there gives the transcript property, with an extractor that only interpolates and so takes quasi-linear time. Charging about 192 interpolations at the length of the first matrix, [we estimate](../../code/recursion/native-challenge-aggregation/extraction_bits.py) $t_S\approx 2^{42}$ for 910 wallet proofs, and $2^{36}$ for a block proof of $2^{15}$ hash calls over one or two merge proofs.

We add some rounds, to impose the linear equations of all the children, which are those listed for merge proofs above. After the block proof's first commitment, a challenge batches them into one equation. It takes the equalities for each weight vector through the multilinear extension at a random point, a child's equations under the powers of one element, and the children under the powers of another. The result joins the equations of step 4 of that IOP, where it raises the degree in $\alpha$ by one. Some public terms of its target are costly to evaluate. The aggregator states their sum over all the wallet proofs, before the IOP's next challenge, and proves it by 46 rounds of sumcheck, which need no commitment and take 2.2 kB.

The transcript property extends to these rounds. The candidates of Theorem 1 there are the codewords near the first matrix, which are fixed before the batching challenge. Call that challenge exceptional if the batched equation, with its true target, holds for a candidate that violates one of the linear equations. Call a sumcheck challenge exceptional if it turns a false claim into a true one, and let live also mean that the batched equation holds with the stated target. In an accepted transcript with no exceptional challenge, the stated sum is true, and the extracted candidate is valid and satisfies the batched equation. So it satisfies every linear equation, and holds bodies that Check accepts.

The added challenges come from a set of $2^{191}$ values. A sumcheck round has degree 2 and a public claim, and hence error $2^{-190}$. The batched equation has degree below 1,700 plus the number of wallet proofs, and there are fewer than 6,000 candidates. So for up to 1,024 wallet proofs, a union bound puts its error below $2^{-167}$. Over one or two merge proofs the degree is below $2^{13}+2$, and the error below $2^{-165}$. With these included, [we compute](../../code/recursion/native-challenge-aggregation/seal_shape.py) that every round of the block proof has error at most $2^{-128}$ after grinding.

### Bits by rewinding

*Extraction bits* are the largest $\log_2T$ for which the error in Theorem 1 is at most 1/2 at $Q=T$. *Application bits* are the same for the bound of Corollary 6, where an application hash of 32, 48 or 64 bytes has the work factor $2^{127}$, $2^{191}$ or $2^{255}$.

The prototype's figure can be found by hand. With the maxima of Lemma 7, its constant comes from the rounds without grinding, and is $c=8M_i=576$, or $2^{9.2}$. Two 256-bit hashes give $W=2^{126}$. So $cT^2/W$ reaches 1/2 at $\log_2T=(126-1-9.2)/2=57.9$.

[We compute](../../code/recursion/native-challenge-aggregation/extraction_bits.py) the table with chained queries, the round errors of Theorem 11, and $\sigma=256$ and $\varepsilon_S=2^{-128}$ for the block proof. The term for chaining is negligible at the prototype's $\sigma_c=512$. Each entry uses its best decoders, and is rounded down. Depth 2 has the merge proof of fan-in $2^{11}$, and depth 3 has the two of fan-in $2^6$. All stubs have a 16-byte salt.

| Node bits | Digest bits, $k$ | Stub, bytes | $\log_2c$ | Extraction bits at depth 1 / 2 / 3 | Application bits at depth 1, for 32 / 48 / 64 bytes |
|-|-|-|-|-|-|
| 256 (the prototype) | 256, 2 | 348 | 9.2 | 57.9 / 45.4 / 32.2 | 57.9 / 57.9 / 57.9 |
| 384 | 384, 2 | 508 | 9.2 | 89.9 / 77.4 / 67.4 | 63.1 / 89.9 / 89.9 |
| 512 | 272, 16 | 368 | 13.1 | 119.9 / 107.5 / 97.5 | 61.1 / 93.1 / 119.9 |

So 512-bit nodes and short digests give 30 more extraction bits than 384-bit hashes throughout, and a stub that is 140 bytes shorter. But an application gains little unless its own hashes widen too. With 32-byte application hashes, no row reaches 64 application bits.

The stubs in the table are the wallets'. A merge proof leaves one of its own, which with 64-byte digests takes 981 bytes at fan-in $2^{11}$ and 849 at $2^6$, plus the salt.

$T$ and $Q$ include the work of the honest parties, and this matters in the first row. Grinding alone takes $2^{21.6}$ queries for a wallet proof and $2^{30}$ for a merge proof, on average. Even at these averages, five merge proofs exceed the 32.2 bits at depth 3, and about 6,000 merges, each with its $2^{11}$ wallet proofs, use up the 45.4 bits at depth 2. At depth 1, the cap of Section H fits the grinding of $2^{30}$ wallet proofs within the 57.9 bits.

Secrets are subject to the same loss as application hashes. The last row gives 119.9 extraction bits at depth 1, and against an attacker with that much time the extractor has a time bound of $2^{243.5}$. Guessing a single 256-bit secret has the work factor $2^{255}$, so relying on one such secret loses less than 0.1 bit, as with a 64-byte application hash. That work factor needs a main line that does not hold the secret. So the honest proofs that use it are simulated, as in Section H, and the bound of Theorem 3 is added. With a 16-byte salt, its first term is $n_x2^{-8.1}$ at this $Q$. If its second term is negligible, the loss stays below 0.1 bit up to $n_x=16$, and is about 3 bits at $n_x=2^{10}$. A 32-byte salt removes this limit. There is also little room for many targets: for one 256-bit key among $2^{30}$ users, the work factor is $2^{225}$, and Corollary 6 gives 110 bits.

### Bits by one hash per level

For Corollary 9, take $Q=T$, $\sigma=256$, $\varepsilon^{(l)}=2^{-128}$, $\zeta=0$ and 32-byte salts, and add $Q^2/2^{257}$ at each level for chained queries. Suppose that $`N_{\mathrm{max}}v_l`$ and the work of the honest provers are small beside $T$, and that the random-oracle heuristic loses nothing, so that every $\eta_l=0$. The same script then gives these bits.

| Depth $D$ | 1 | 2 | 3 | 5 |
|-|-|-|-|-|
| Logging queries is free ($\theta=0$) | 125.7 | 125.2 | 124.8 | 124.3 |
| With a 32-byte application hash | 124.9 | 124.5 | 124.3 | 123.9 |
| With that hash, if logging doubles the time at each level ($\theta=1$) | 123.5 | 122.4 | 121.4 | 119.3 |

The two further terms for chaining at $l=0$ would lower these figures by at most 0.1.

Under its hypotheses, and with 32-byte salts in the stub and the leaves, Proposition 10 gives at least the first column for our own scheme. Theorem 11 and Proposition 12 supply the round errors, a quasi-linear extractor and $\zeta=0$. So with the same 256-bit hashes and a 364-byte stub, idealizing the tree and digest hashes raises the bound from 57 bits to 125.

### Costs

**The prototype.** Its statement has 2,015 hash calls, together with some additions and products. The [times](../../code/recursion/native-challenge-aggregation/prover/timing.out) are medians of three runs on one core of an Intel Xeon 8488C. A wallet proof takes 0.44 s on average, grinding included, and 49 MB of memory. Whoever relays it can verify it in 3 ms. Check makes 1,760 hash calls and 703 field multiplications, and is given room for 2,048 hash calls in the block proof's circuit. The aggregator needs about 55 MB for each wallet proof.

| Wallet proofs | Block proof | Proving | Verifying |
|-|-|-|-|
| 16 | 161.4 kB | 3.7 s | 10 ms |
| 64 | 187.1 kB | 16.2 s | 20 ms |
| 128 | 197.7 kB | 33.2 s | 34 ms |

Our [size model](../../code/recursion/native-challenge-aggregation/seal_shape.py) matches these sizes within 0.8 kB. For 910 wallet proofs it gives 237 kB, or 214 kB at rate 1/8.8, where the first matrix alone takes 29 GB. At the prototype's rate, scaling the last row by eight, to a circuit for 1,024 wallet proofs, gives an estimate of 56 GB and 270 core-seconds, for a block that comes every 75 s. Several small block proofs would need less memory but multiply the bytes, and wrapping them in one proof needs a merge level.

**Wide nodes.** For 512-bit nodes we take TurboSHAKE256, whose permutation is twelve-round Keccak, and assume the work factor $2^{255}$. Counting AND gates, we compute that Check then costs the equivalent of [2,839 hash calls](../../code/recursion/native-challenge-aggregation/ten_message_shape.py). That doubles its room in the circuit, which brings the full block's proof to 250 kB and an estimated 110 GB of memory. The wallet proof grows from 120 to 146 kB.

SHAKE256 would double the cost of Check, to 5,679. The prototype's $G$ is itself SHAKE256, so either choice puts the permutation family of $G$ into a circuit, against the last precaution in Section K. BLAKE2b-512 nodes avoid that, at 5,510 by the same script.

These counts keep the statement's 32-byte BLAKE3 calls, and so go with 61 application bits. Suppose that each of its 2,015 calls becomes a call of TurboSHAKE256, worth 1.8 hash calls in AND gates. Then the wallet's matrix needs $2^{12}$ blocks. With TurboSHAKE256 nodes the proof has 165 kB, and Check costs 3,152 hash calls, within the same doubled room.

**Hiding leaves.** At $\sigma_w=512$ and $j=128$, each Merkle leaf of Lemma 8 needs $2\sigma_w+2j$ bits of randomness, or 160 bytes. Over $2^{30}$ proofs with $\ell=2^{17.7}$, the term $n_s\ell\delta$ of Theorem 3 is then about $2^{-80}$. With $j=176$, or 172 bytes, it is about $2^{-128}$. Statistical hiding thus takes 34 or 37 MB of true randomness for each proof. The count of 2,839 is for plain leaves with 32-byte salts. With a linear $X_g$, the leaves of Lemma 8 add three permutations to each of the 52 openings, which brings it to 3,118, and they add 7 kB to the wallet proof.

Plain leaves pay the same factor $n_s\ell=2^{47.7}$. Guessing a leaf's salt gives $\delta\approx t2^{-s'}$ in time $t$. So the term reaches 1/2 by $t\approx 2^{79}$ with 16-byte salts in the leaves, and by $2^{207}$ with the prototype's 32 bytes.

### Two comparisons

The ordinary recursion in the opening table proves a statement of 1,983 hash calls. It merges 16 proofs into one, then 8 into one twice, and finally wraps the result twice to shrink it, so that $D=5$ for 1,024 transactions. Each job [needs](../../code/zero-knowledge/hiding-binary-iop/merge.out) 1.1 GB, and the wraps take 3.3 s per block. Its validators also hash the statements. Its circuits are built differently from ours, so its 1,466 hash calls and our 1,760 are not like for like. Nor is it an instance of Section I. It uses one circuit on two levels, and hides witnesses in a different way. It also postpones claims about its circuits' fixed constraint matrices, and combines them under challenges computed inside the circuits.

Could a block be as small as Tachyon's? By [our count](../../code/shared/tachyon-sizes/), a merged Tachyon payment with two inputs and three new notes (payee, change and fee) takes 0.97 kB on chain. Of that, 608 bytes are keys, signatures and other curve data, and 20 bytes are its share of the proof. The rest, mostly nullifiers and note commitments, stays on chain in either design. Suppose that all the curve data could move inside the wallet proof, which this construction does not provide. At 910 payments, about 570 kB would be freed for the stubs and the block proof. Stubs of 348 bytes leave about 254 kB of that, so our 237 kB proof fits with 17 kB to spare. With 512-bit nodes and a 32-byte salt, stubs of 384 bytes leave about 222 kB for a proof of 250 kB. Widening nine application hashes to 64 bytes adds 288 bytes per payment, or about 260 kB per block, and then nothing is left.

## K. Limits and related work

**What an aggregator cannot do.** Verifying a block proof calls $G$, so no circuit can do it, and merging two aggregates needs the bodies of their children and a new block proof. A statement's *anchor*, the state of the chain to which it refers, is hashed into $q_1$, so only the wallet can move a proof to a newer one. A transaction can be dropped, but in the prototype its inactive record still costs the validators' work on it and 404 bytes on chain: the stub, a 32-byte digest of the statement and the 24 bytes of $y$. The shape of a forest is public, and a validator that discards the stubs after finality can no longer run Verify.

**Hidden children.** Section B publishes the record of every child, and Section I lets honest parties hold secret witnesses only at level 0. So neither covers the recursion in Tachyon's wallets, which takes in proofs that a note is still unspent from a *sync service*, a server that follows the chain for them.

**Witnesses come after the run.** Theorem 1 does not serve a reduction that needs a witness in order to continue the game. [Bernhard, Fischlin and Warinschi](https://eprint.iacr.org/2015/648) show the limits of such adaptive extraction for Fiat–Shamir proofs.

**Reruns reset honest signers.** Honest parties are part of the main line, so a fork state includes their secrets. A signer with a one-time key may then sign a different message in each rerun. Theorem 1 therefore excludes signatures with state or a budget, including hash-based ones of that kind, wherever an untrusted prover sees them. [Fiore and Nitulescu](https://eprint.iacr.org/2016/112) study the related problem of extracting from a prover that has a signing oracle. For stateless signatures that a circuit checks, parts (b) and (c) of Proposition 42 in [the page on merging other people's proofs](release-then-absorb.md) sketch two ways to stay within the budget.

**Replacing the oracle by a hash.** This step remains a heuristic even with $G$ out of the circuits. [Bartusek et al.](https://eprint.iacr.org/2019/997) construct a contrived IOP that defeats every choice of tree hash and challenge hash. Under strong assumptions, they also construct a contrived collision-resistant hash that defeats every challenge hash for a large class of proofs. With the attacks of [Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118) and of [Fenzi](https://eprint.iacr.org/2026/1838) in mind, we would take these heuristic precautions, for $G$ or for the $H_l$:

- Allow only a finite family of circuits, with no interpreter among them, and hash the circuit's identifier first.
- Commit to every nonlinear wire in the first message.
- Wire the level's tag into every hash that a circuit computes.
- Build $G$ from a primitive that no circuit contains.

**Quantum attackers.** The short digests would limit any quantum version of Theorem 1. By the bounds of [Liu and Zhandry](https://eprint.iacr.org/2018/1096), a 16-collision of a 272-bit digest takes about $2^{136}$ quantum queries. So a quantum bound of the form $cQT/W$ could give at most $(136-1)/2$ bits with these digests, and about 61 at the $c=2^{13.1}$ of Section J. Straight-line extraction, on which Theorem 2 rests, has quantum counterparts in the work of [Chiesa, Manohar and Spooner](https://eprint.iacr.org/2019/834), of [Don, Fehr, Majenz and Schaffner](https://eprint.iacr.org/2021/280), and of [Chiesa, Di, Hu and Zheng](https://eprint.iacr.org/2025/2166). [Our flat proof over many blocks](flat-block-seal.md) has a quantum bound for extracting the wallet proofs, under its Hypothesis 1, and [Chapter 12](../../12-quantum-proofs.md) surveys our other quantum results.

**Tightness.** We have no lower bound to show that this scheme needs the loss of $QT$, or its wide nodes. For Kilian's interactive protocol, which also opens a committed string at a few positions, there are barriers. [Chiesa et al.](https://eprint.iacr.org/2024/1434) show that much tighter bounds than theirs would also improve the known analysis of Schnorr's protocol. [Chiesa, Guan, Wang and Wu](https://eprint.iacr.org/2026/2209) show, under a complexity assumption, that an extractor which treats the commitment as a black box can need a number of reruns nearly linear in the string's length. [Our page on Kilian's protocol](kilian-rewinds.md) takes up the question of how many reruns a reduction needs.

### Related work

Closest to Section E are two rewinding analyses of arguments with many rounds. Chiesa, Guan, Wang and Wu, in the paper just cited, treat the interactive case in expected time. [Chiesa, Guan, Knabenhans and Yu](https://eprint.iacr.org/2025/902) treat the Fiat–Shamir case, with a number of reruns fixed in advance. Before them, [Chiesa, Dall'Agnol, Guan and Spooner](https://eprint.iacr.org/2023/1737) gave the first bounds for interactive arguments from IOPs and vector commitments, in strict time. For one interactive round, [Attema, Klooß, Lai and Yatsyna](https://eprint.iacr.org/2024/2038), in their Section 2.3, pool openings into a partial string in expected time until binding breaks or the string decodes, as Section E does. They need a deterministic decoder for that string, which is the one-round case of our first-message property. For special-sound protocols, [Attema, Fehr and Klooß](https://eprint.iacr.org/2021/1377) show that the loss is linear in $Q$ for any number of rounds. The generalized forking lemma of [Bagherzandi, Cheon and Jarecki](https://doi.org/10.1145/1455770.1455827), restated by [Drijvers et al.](https://eprint.iacr.org/2018/417), extracts from many Fiat–Shamir proofs in one run.

Multicollision resistance replaces collision resistance in the identification scheme of [Girault and Stern](https://doi.org/10.1007/3-540-48658-5_21) and the signatures of [Brickell, Pointcheval, Vaudenay and Yung](https://doi.org/10.1007/978-3-540-46588-1_19), on which [Granboulan](https://eprint.iacr.org/2002/172) builds. [Komargodski, Naor and Yogev](https://eprint.iacr.org/2017/486), and [Bitansky, Kalai and Paneth](https://eprint.iacr.org/2017/488), construct succinct arguments from it. [Herold et al.](https://eprint.iacr.org/2026/016) analyze grinding in which one query also gives the challenge. [Drake, Khovratovich, Kudinov and Wagner](https://eprint.iacr.org/2025/055) design hash-based signatures for aggregation, and likewise ask only for standard-model properties of the hashes that a circuit contains.

## L. Lean and code

[The Lean development](../../lean/recursion/native-challenge-aggregation/) proves the probability bound of Proposition 5, for any number of rounds and proofs, as `Model.extraction_prob'`. Its model is a finite weighted set of runs. The hypotheses are that challenges are fresh, that a proof's fork states are consistent, that the verifier reads only opened positions, at least one in each message, and that the three conditions of the first-message property hold. In place of $a_1$ it has the probability that a loop of Ext stops on Coll, and in place of $a_2$ the probability of Coll in a later round (`Model.late_pair_mass`). For binary trees, a table with Coll holds $K+1$ inputs with one digest, or a collision among the hash calls of two of its runs (`Model.coll_collision`). The instance is a toy IOP of two rounds, at the length of the prototype's first message and a round error of $2^{-130}$ (`SpotCheck.bound_at_parameters`), and a cheating prover for it comes within a factor of 4 of the first term (`SpotCheck.half_true`). Building the model from an oracle machine, sampling by reruns, trees of other arities and adding up the running times are argued on paper, as are the other results of this page.

[The prototype](../../code/recursion/native-challenge-aggregation/) implements the provers and verifiers of the ten-message wallet proof and its block proof, at depth 1 with 256-bit nodes. It departs from the scheme of the theorems in these ways.

- It puts data in BLAKE3's chaining value: a third child in every tree, the salt in a leaf, and the running state in the chain of digests. So it needs the compression function to be collision resistant in chaining value and message together. All our counts of hash calls with 256-bit nodes assume such trees.
- Its Merkle leaves hide only computationally, and the prover's randomness is expanded from a seed.
- Its chain of queries starts from a 256-bit digest of the statement and from the salt, and a round's challenge comes from a second call of $G$, on the new chain value.
- The wallets' statement and their trees use tweaks of that one compression function, and the block proof's IOP uses further tweaks of it in place of $G$. So for the block proof, only a tweak separates the oracle from a function in the circuit, and we assume that [such keyed calls](../systems/hash-modes.md) act as a random oracle. The wallets' challenges, the batched equation and the added sumcheck rounds use $G$ itself.
- The block proof hashes each child's final chain value and $y$, where Lemma 7 asks for the whole short record.

A [toy version of the extractor](../../code/recursion/native-challenge-aggregation/toy_extractor.py) shows the rewinding at work on a string of 32 symbols. Against a prover that nests up to 32 proofs, each statement depending on the challenges before it, it needs 3.2 to 3.7 reruns per proof, with no growth in the depth. Provers that start 4 to 48 proofs and finish only one cost more per proof, with averages of 29 to 152 runs. When we cut the digests to 3 bits, so that a prover can open them in many ways, the extractor returns a 4-collision.
