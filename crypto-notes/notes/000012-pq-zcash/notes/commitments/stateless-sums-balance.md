# Stateless sums and balance among strangers

Several *strangers*, people who share no secret, want to build one shielded transaction. Each knows their own net value. Together they must convince the chain that these values add up to the public balance, without revealing them to one another. [Tachyon](../../01-tachyon.md), Zcash's proposed next protocol, checks balance with 32-byte Pedersen commitments, which add even when different provers made them, and a 64-byte signature that *closes* the sum ([Chapter 2](../../02-commitments.md)). What would the job take with hashes and lattices?

We ask for two things. Each party should commit to its value and prove that commitment *early*, before it knows who its partners are. And the close should be *stateless*: a party derives everything that it sends from its seed and the request, so a wallet that has been restored, rolled back or cloned just gives the same answer again.

Parties that spend can have both. From Module-LWE we get a close with one message from each party, sent in any order, and when there are two parties that message is 76 kB. Smaller parameters give 42 kB, but there our proof that it hides the values guarantees little. With one more round, hashes and a KEM are enough against classical attackers, and the message falls to 11 to 20 kB with Keccak and 128-bit keys. Both schemes treat the early proof as ideal, which means zero-knowledge and exactly extractable. We also identify the primitive that a one-message sum amounts to, and show that a KEM used as a black box cannot supply it.

## Splitting values over pairs

Suppose that Alice, Bob and Carol hold 3, 5 and 9, and work modulo 100. Each splits their value into random shares, one for each partner. Then each pair announces the sum of the two shares that its members chose for each other.

| Pair | Alice's share | Bob's share | Carol's share | Announced |
| --- | --- | --- | --- | --- |
| Alice and Bob | 41 | 17 | | 58 |
| Alice and Carol | 62 | | 70 | 32 |
| Bob and Carol | | 88 | 39 | 27 |
| Total modulo 100 | 3 | 5 | 9 | 17 |

Anyone can add the last column and get 17. Carol can also work out the 62 and the 88. But she cannot tell how 58 splits, so she learns only that Alice and Bob hold 8 between them, which the total told her anyway.

So all we need is a way for two parties to announce the sum of two numbers. We call this an *edge*. Each of its two *ends* sends one message. The two messages together reveal the sum, and either one alone tells an outsider nothing.

With a shared key, an edge is easy: one end adds a pseudorandom *pad* to its number, and the other subtracts it. Strangers can get such a key from each other's public keys by non-interactive key exchange (NIKE). [Swoosh](https://eprint.iacr.org/2023/271), by Gajland et al., does this with lattices. Its keys take 221 kB for each of the exchange's two roles, and come with a proof when a partner may be dishonest. But a pad only has to cancel approximately, and that lets us try something smaller.

## A fresh key that is never sent

Recall how lattice key agreement works. There is a public matrix $M$. Party $i$ picks a short secret $s_i$ and sends $b_i\approx Ms_i$, and party $j$ sends $b_j\approx M^Ts_j$, where $\approx$ hides a little noise. Each multiplies the other's key by its own secret, and both get roughly $s_j^TMs_i$. That would make a fine pad.

We want a fresh secret in every session, because a dishonest partner can probe a long-lived one ([Langrehr](https://eprint.iacr.org/2023/1401)). But there is no round in which to send a fresh key.

Construction 1 lets a hash stand in for it. Party $i$ has a long-term public matrix $B_i$ with a trapdoor, as in a hash-and-sign signature. Both parties hash the session and their two public keys to a vector $u_i$. Party $i$ picks a fresh $s_i$, and uses its trapdoor to find a short $w_i$ with

```math
u_i\approx Ms_i+B_iw_i.
```

Party $j$ does not wait. It treats $u_i$ as if it were the fresh key of $i$, and takes as its pad

```math
u_i^Ts_j\approx s_j^TMs_i+w_i^T(B_i^Ts_j).
```

The first term is the one that we wanted. The second is an error, but anyone can remove it afterwards, if $i$ publishes $w_i$ and $j$ publishes $d_j\approx B_i^Ts_j$. Party $i$ makes its pad in the same way, from a second hash $u_j$. So each end sends three things, its $w$, its $d$ and its padded input, and none of them depends on the other end's message.

The keys need no proofs. A malformed $B_i$ may well make $d_j$ reveal $s_j$. But $s_j$ is used once, and it protects only the share that the owner of $B_i$ would learn anyway. Theorem 1 shows that the edge reveals nothing more to a quantum attacker, in the random-oracle model. It assumes Module-LWE, a PRF and collision resistance.

## Checking the sum in one message

An edge keeps inputs private, but a party can feed it any number it likes. Construction 2 ties the inputs to the early commitments.

At the close, each party makes a fresh lattice commitment to each of its shares, and proves by Fiat–Shamir that the shares add up to the value that it committed to early. It feeds each edge a share together with the randomness of that share's commitment. Lattice commitments add, so what the edge announces is an opening of the sum of two commitments. The verifier checks these openings and adds them up. It never reads the bulky edge messages.

For a uniform setup the commitments are statistically binding, so balance needs no lattice assumption (Theorem 2). For at most 16 parties, our bound on the probability of passing a wrong total reaches 1 at about $2^{261}$ classical or $2^{129}$ quantum queries to the random oracle in our larger parameter set, and at $2^{132}$ or $2^{64.6}$ in the smaller. These figures take the size of the challenge set from samples (D.2), and count the error of the early proof as zero. A real proof caps them. One with [round error](../../conventions.md#profiles-p1-and-p2) $2^{-128}$ can fall to about $2^{64}$ quantum queries, so the larger set needs an error near $2^{-256}$, which D.5 takes. Under the assumptions of the edge, the values also stay hidden, and nobody can close without every honest party's answer. What those two bounds guarantee depends on the parameters, as [the costs](#what-it-costs) explain.

## Two flows, from hashes and a KEM

Call a round of messages a *flow*. With a second flow, strangers can send each other pads under a KEM. What remains is to prove that the two ends used the same pad, and Construction 3 does so without putting the KEM in a circuit.

Take two parties, with values $v_A$ and $v_B$. Alice's early commitment holds a seed as well as her value, and the seed fixes her pad $p_A$ for any list of partners. Bob's fixes $p_B$. They swap pads under the KEM, and publish $s=p_A\oplus p_B$. Alice announces $v_A+p_A$, Bob announces $v_B-(p_B\oplus s)$, and the pads cancel. Each proves their own number correct from their own commitment, with a VOLE-in-the-head proof, the kind that FAEST uses ([Baum et al.](https://eprint.iacr.org/2023/996)).

The two could still create value by agreeing on a false $s$. So each seed also fixes a mask $\nu$, which gives each party a line $\nu+xp$ over $\mathrm{GF}(2^{128})$. They publish the line that they claim is the sum of theirs, with slope $s$. A hash of that claim picks a point $x$, each proves the value of their own line there, and the verifier checks the sum. Two different lines meet in at most one point, so a false $s$ passes with probability $2^{-128}$ per try.

One more step makes it safe to keep no state. A stateless party answers any request, even one in which its partner's pad was forged, and $s$ would then hand its own pad to the forger. So each answer is encrypted, under a key that the partners release only by answering the same request.

Against classical attackers, Theorem 4 bounds the probability of a wrong total. The bound reaches 1 at about $2^{126}$ queries to the random oracle. Hiding, and the need for every honest answer, rest on PRFs and the KEM. With $2^{20}$ honest adverts and ML-KEM-1024, those two bounds reach 1 at about $2^{125}$ operations if the generator that expands the seeds is modeled as a random function, and at $2^{107}$ if it is not. ML-KEM-512 leaves no guarantee at $2^{64}$ answers (F.3).

## What a one-message sum needs

Could a KEM do the job in one message too? To see what that would take, let one end of an edge input a message, and let the other input zero. The first end has then *sealed* its message, and anyone can open it once the second end publishes its *release*. We call this primitive a *lock*. Theorem 3 shows that locks also give sums back, by garbling the algorithm that opens a seal, as long as that algorithm is an ordinary circuit with no oracle. No black-box construction can replace the garbling.

Locks lie between familiar primitives. Identity-based encryption (IBE) gives a lock, and so does NIKE that is secure against dishonest keys. A lock gives CCA2 encryption, and this has no black-box converse. So a KEM used as a black box gives no lock with freely reusable keys. It gives no one-message sum either, even for keys that are used once. These separations, like the one on replacing the garbling, are classical and asymptotic, and take the setup string to be uniform, while the implications between these primitives also hold against quantum attackers whose calls to honest parties are classical, if the PRFs, garbling schemes and one-time signatures that they use resist such attackers too (Section E).

## What it costs

The table gives kB per party, for $k=2$ and $k=16$ parties. An *advert* is what a party publishes early, and its early proof is not counted. The two-flow schemes also need a KEM key for each party, and an ML-KEM ciphertext of 0.8 to 1.6 kB for each partner.

| Scheme | Flows | Advert | Sent, $k=2$ | Sent, $k=16$ | Verifier reads, $k=2$ | Verifier reads, $k=16$ |
| --- | --- | --- | --- | --- | --- | --- |
| Construction 1, larger set | 1 | 13 | 21.1 | 316 | no verifier | no verifier |
| Construction 1, smaller set | 1 | 7.8 | 19.8 | 297 | no verifier | no verifier |
| Construction 2, larger set | 1 | 40 | 75.8 | 1,087 | 23.7 | 184 |
| Construction 2, smaller set | 1 | 21 | 41.9 | 587 | 16.2 | 124 |
| Construction 3, seeds expanded by Keccak | 2 | 0.128 | 11–20 | 18–35 | 11–20 | 17–35 |
| Construction 3, seeds expanded by Xoofff | 2 | 0.128 | 7.3 | 9.8 | 7.3 | 9.2 |
| Committed pads, as a separate late proof | 2 | 0.032 | 31 | 38 | 31 | 38 |

We compute the sizes of Construction 1 in Section C.5, and those of Construction 2 in D.5. The rest come from prototypes of [Construction 3](../../code/commitments/stateless-sums-balance/README.md) and of [the late proof](../../code/commitments/stateless-sums-balance/committed-pads/README.md). The Keccak ranges run from TurboSHAKE128 up to SHAKE128, and Xoofff is a keyed function on the Xoodoo permutation. With two parties and Keccak, an answer of Construction 3 [takes](../../code/commitments/stateless-sums-balance/close_times.out) 12 to 36 ms.

**The lattice schemes.** Our smaller parameter sets aim at the block size of ML-DSA-65 by the core-SVP estimate, and our larger ones at that of ML-DSA-87. The table shows the edges of rank 1, over rings of degree 2,048 or, for the larger set of Construction 2, 4,096. Edges over the ring of degree 256 have keys 8 to 13 times as long (C.5).

Take $2^{20}$ honest keys and $2^{64}$ edge messages, and count the loss and the running time of the reductions, which include all the honest parties' work. In the larger rows of the table, with precise enough samplers and before oracle queries are counted, the statistical terms of the bounds on hiding are below $2^{-97}$, and the terms for Module-LWE leave a concrete guarantee, taking an attacker's advantage to be its running time divided by the core-SVP cost (C.5). For Construction 2, with the terms for the PRFs, the digests and the early proof counted as zero, the bound reaches 1 at about $2^{140}$ oracle queries if the reduction is given a second random oracle, and at $2^{70}$ if it is not (D.4). The first figure needs longer digests than the 256 bits that our sizes count, which cap it at about $2^{84}$. In the smaller rows the statistical terms are already near $2^{-40}$, and a guarantee is left only with the second oracle. The smaller sets of degree 256 have none.

**Committed pads.** If the proofs can wait until the partners are known, and wallets may keep state, there is a much cheaper way. Each pair shares a pad through a KEM, and each party opens hashes of its pads inside the proof that it makes anyway. If one more exchange gathers the hashes under one digest, these [committed pads](masked-sum-balance.md) add only 40 to 152 bytes to a transaction of 2 to 16 parties. The kilobytes in the table are what we pay for proving early, and its last line shows what the same pads cost in a *late proof* of their own, made at the close.

For up to 8 parties, Construction 3 with Keccak sends a third to two thirds of what that late proof does. Much of the gain comes from its proof system, under which committed pads would tie with it at two parties. That system is also a poor fit for recursion: with Keccak a proof takes 139,000 or more permutations to verify, against 672 to 779 *hash calls* (BLAKE3 compressions) for the pads.

**Swoosh.** With NIKE in place of the KEM, committed pads also close in one flow, and a bare sum needs little more than the keys. To compare uploads per party, take the rows of the table and let each public key serve a single session. Construction 1 uploads less than one Swoosh key with its proof for up to 15 parties in the larger set and 16 in the smaller. Construction 2 uploads less than one Swoosh key and the pads' late proof for up to 3 and 6 parties. Swoosh's instance has a smaller block size than ours by the core-SVP estimate, while reusing keys favors it (G.4).

## Where it stops

**Once every honest party has answered, their total is revealed,** even if the close is never finished. So a sole partner can take a party's answer, learn its value and walk away. And a stateless party cannot remember whom it has answered, so answers to two overlapping sets of partners reveal the difference of their totals.

**Statelessness rests on exact repetition.** Every copy of a wallet must compute the same bits, so the Gaussian samplers must be bit-exact. So must the provers, unless that of Construction 3 draws fresh randomness for its root and a 256-bit nonce $iv$ (Lemma F3). Our lattice prototypes use floating point, and do not meet that condition. A party that declines, crashes or times out must send nothing, or else a retry can open its encrypted answer in Construction 3 (F.3).

**Each advert needs a nonce that consensus makes unique.** A spend supplies one. How a party that only receives can be stateless is an open problem (G.1).

**Construction 3 has 128-bit keys and challenges.** Grover's search finds a key in about $2^{64}$ quantum queries, and with it the party's value, even from a transaction recorded long before. The same search finds a false $s$ whose claim passes the challenge, so no quantum bound on balance can go beyond about $2^{64}$ queries either. We estimate that 256-bit keys alone would add about 2 kB per party, and that a version with error $2^{-256}$ would take 33 to 51 kB for each of two parties (F.4). Proofs for those versions, and any bound against quantum attackers, remain open.

**A failed close names no culprit,** and two honest parties in Construction 2 fail with an estimated probability of $2^{-29}$. There is no forward secrecy, since a party's secret key opens every share or pad sent to it. The chain sees how many parties there are, and which spends and outputs belong together. The schemes cover one asset, and their total traffic is quadratic in the number of parties.

## Related work

Closing value commitments with a binding signature is the design of Zcash's Sapling and Orchard. Pairwise pads among strangers are at the heart of DiceMix, by [Ruffing, Moreno-Sanchez and Kate](https://eprint.iacr.org/2016/824), and [Ruffing and Moreno-Sanchez](https://eprint.iacr.org/2017/238) carry them over to confidential amounts in ValueShuffle.

The closest work to our sums is that of [Chotard et al.](https://eprint.iacr.org/2020/197), who define decentralized one-message sums and build them from NIKE. Their all-or-nothing encapsulation is a close relative of our lock (Theorem 3, item 5). As they note, private stream aggregation also sums in one message, but with keys from a trusted dealer. [Bonawitz et al.](https://eprint.iacr.org/2017/281) aggregate with pairwise masks, over several rounds. [Ding et al.](https://eprint.iacr.org/2020/1023) use canceling Ring-LWE pads, with one-use keys, for anonymous vetoes. Committing early and then computing any function in one message is reusable two-round multiparty computation, which [Benhamouda, Jain, Komargodski and Lin](https://eprint.iacr.org/2021/378) and [Ananth, Jain, Jin and Malavolta](https://eprint.iacr.org/2021/431) obtain from LWE.

Elsewhere in these notes, [a two-flow close with a lattice proof](field-challenge-stateless-balance.md) reuses the check on pads and the encrypted answers of Construction 3, and [Smaller ideas](../../smaller-ideas.md) sketches two more one-message variants.

## Definitions and proofs

### A. Models and games

Corruption is static, the setup string is uniform, and queries to honest parties are classical. We write $h$ for the number of honest keys or adverts, and $q_H$ for the number of oracle queries. The advantage against a PRF under a single key is $`\varepsilon_{prf}`$, and the advantage in finding a collision is $`\varepsilon_{cr}`$. Both are taken against quantum adversaries wherever the oracle is quantum. All inputs to hashes and PRFs have bounded length, carry domain tags and are encoded canonically. Letters that this section does not define are local to the section that uses them.

#### A.1 One-message sums

A *sum* over a finite abelian group $\mathbb{G}$ runs in a *context* $ctx$, which is a list of $k\ge 2$ distinct public keys together with a label. It has three algorithms:

- $\mathrm{Gen}\to(pk,sk)$ makes a party's keys.
- $\mathrm{Resp}(sk_i,ctx,x_i)\to y_i$ is deterministic, and gives the *answer* of party $i$ on input $x_i$.
- $\mathrm{Fin}(ctx,(y_i))$ is public, and returns $\sum_ix_i$.

The *failure rate* bounds the probability that Fin returns anything else, for honestly generated keys and for contexts and inputs that the adversary chooses.

Security says that the answers reveal only the *honest sum*, the sum of the honest parties' inputs, and reveal nothing until all honest parties have answered.

The adversary receives the setup string and $h$ honest keys. Every other key is an arbitrary string of its choice, which may depend on the honest keys, need not be well formed and carries no proof. It adaptively asks for answers $(i,ctx,x_i)$, where $i$ is an honest member of $ctx$, with one input $x_i$ for each pair $(i,ctx)$. In the ideal game a straight-line simulator makes the setup string, the keys, the oracle and the answers. It sees $(i,ctx)$ at each query, and it sees the honest sum of $ctx$ only at the last honest answer to $ctx$. The adversary's advantage is its gap in distinguishing the two games.

An *edge* is a sum with $k=2$. In the session named $id$, end $i$ sends $m_i=\mathrm{Edge}(sk_i,pk_j,id,r_i)$, where $pk_j\ne pk_i$, and anyone recovers $\mathrm{Rec}(m_i,m_j)=r_i+r_j$. If $pk_j$ is not honest, the honest sum is $r_i$ itself, so the simulator gets it. Between two honest keys, the simulator must make the first message from nothing and the second from $r_i+r_j$.

A *half* is an honest end in one session, that is, a triple $(id,i,pk_j)$ with $i$ honest. We call $i$ its *owner*. The number $E$ counts the halves that the adversary asks for, together with the opposite half of every edge that it touches between two honest ends.

The rule of one input per session matters, because a second input in the same session reveals the difference of the two. A party can keep the rule without state exactly when its input is a function of its secret key and the session. In both of our balance schemes, every input is such a function.

**Lemma A1 (edges give sums).** Let party $i$ split its input into uniform shares, $`x_i=\sum_{j\ne i}r_{ij}`$, with randomness $\mathrm{PRF}(k_i;ctx)$ under a separate key, and send $`\mathrm{Edge}(sk_i,pk_j,(ctx,\{i,j\}),r_{ij})`$ for each $j$. Let Fin add the outputs of Rec over all pairs. This is a sum. For $Q$ answers on contexts of size at most $K$, its advantage is at most $`h\varepsilon_{prf}`$ plus the advantage against the edge at $E\le 2(K-1)Q$. Its failure rate is at most $K(K-1)/2$ times that of the edge.

*Proof.* Every $`r_{ij}`$ occurs in exactly one pair, so Fin is correct when every Rec is. For security, replace the PRF outputs by true randomness. The keys in $ctx$ are distinct and $id$ names $ctx$, so each half has one input, and we may apply the edge's simulator.

When $i$ answers, that simulator needs $`r_{ic}`$ for each corrupt $c$, and $`r_{ij}+r_{ji}`$ for each honest $j$ that has already answered. Call these the exposed values. Condition on the whole past, hidden shares included. The shares of $i$ are fresh, and there are two cases.

If some honest member is still silent, the exposed values are a fixed shift of a proper subset of the shares of $i$, so they are uniform.

If $i$ is last, they are a shift of all $k-1$ shares. So they are uniform subject to their total, $`x_i+\sum_jr_{ji}`$, where $j$ runs over the other honest members. Summing $`x_j=\sum_lr_{jl}`$ over those $j$ shows that $`\sum_jr_{ji}`$ is $\sum_jx_j$ minus all the values exposed earlier in $ctx$. The total is therefore the honest sum minus those values.

At each step, then, the conditional distribution depends only on the view and, at the last step, on the honest sum. By induction over the queries, the real and simulated distributions are equal. $\square$

#### A.2 Two-party locks

In a *lock*, party $j$ seals a message $\mu$ under an identifier $id$, and anyone can open it once party $i$ releases that identifier to $j$. Messages come from a set of at least two strings of one length, and identifiers have prefix-free encodings. A lock has four algorithms:

- $\mathrm{Gen}\to(pk,sk)$ makes a party's keys.
- $\mathrm{Seal}(sk_j,pk_i,id,\mu)\to c$ makes a seal.
- $\mathrm{Rel}(sk_i,pk_j,id)\to\kappa$ is deterministic, and makes a release.
- $\mathrm{Open}(c,\kappa)$ is public, and returns $\mu$.

In the security game there are $h$ honest keys. The adversary has oracles $\mathrm{Rel}(a,pk',id)$ and $\mathrm{Seal}(a,pk',id,\cdot)$ for every honest party $a$ and every $pk'\ne pk_a$, and may ask for one seal per triple. Its challenge is one left-or-right seal from an honest $j$ to another honest $i$, on a pair, an identifier and two messages that it chooses adaptively. The challenge counts as the one seal of the triple $(j,pk_i,id)$, and the adversary never asks $\mathrm{Rel}(i,pk_j,id)$. Its advantage $`\varepsilon_{lock}`$ is its gap in distinguishing left from right.

The *failure rate* $\delta$ is taken in the same game, without the challenge. It bounds the probability that some seal from an honest $j$ to an honest $i$, opened with $\mathrm{Rel}(sk_i,pk_j,id)$, gives anything but its message. So it covers identifiers that are chosen after seeing seals and releases, and like $`\varepsilon_{lock}`$ it may grow with the number of queries.

#### A.3 Balance schemes

A *balance scheme* is a sum whose inputs are committed early and whose result can be verified. Party $i$ holds an integer $v_i$ in $[-2^{51},2^{51})$, its net value in one asset.

- $\mathrm{Adv}(v;\rho)\to cv$ makes an *advert* from randomness $\rho$. A party runs it early and alone.
- $\mathrm{Resp}(\rho,ctx)\to y$ is deterministic, and gives the party's late answer. The context holds a *roster*, which is a list of $k$ distinct adverts with $2\le k\le K$, and a message $m$, the digest of the transaction.
- $\mathrm{Fin}(ctx,(y_i))\to\sigma$ makes the *closing proof*. Anyone can run it, and whoever does is the *finisher*.
- $\mathrm{Ver}(\text{roster},V,m,\sigma)$ checks that the values add up to the public balance $V$.

In the *one-message model*, adverts and answers are the only messages, and the channel is public. The *two-flow model* adds one flow before the answers. Its messages, the *posts*, do not depend on the values. The context then also holds that flow and $V$, and the adversary may ask for honest posts on any roster and chooses which flow is presented.

**The early proof.** Each advert carries a labeled proof of its opening. We idealize this proof. It is zero-knowledge, with error $`\varepsilon_{zk}`$ in total, and it is simulation-extractable, straight-line and with no slack in the witness, with error $`\varepsilon_{ext}`$ per proof. Our bounds for adversaries of unlimited time hold relative to $`\varepsilon_{ext}`$. Early proofs are not part of $ctx$, and a member of a roster counts as honest if its advert, without the proof, is an honest one.

A party with one *action*, a single spend or output, can make the early proof part of that action's proof. But a party is one advert, and $v_i$ is its net value. So a party with several actions, such as a spend and its change, needs one early proof over all of them. The alternative is one advert per action, and then $k$ counts actions.

**The layout rule.** The verifier must derive every count and shape itself. Otherwise the finisher in our Construction 2 can append an untested summand and create value (G.2). Ver, and the refusals in D.2 and F.3, therefore enforce the following.

- Every advert, post, answer and closing proof has exactly the layout fixed by the public parameters $pp$, the number $k$ and the party's position in the roster. Here $pp$ is the verifier's own.
- There is one term for each listed party and each pair, and nothing is left over.
- Sums run over the positions and pairs computed from $k$.
- All integers are range-checked before norms are taken, and norms are taken over $\mathbb{Z}$.

Outside the games, the chain must also put each action in one advert, and must compute $m$ from the *bundle*, the shielded part of the transaction.

**The games.** A balance scheme has three security properties.

- *Balance.* All parties are corrupt. The adversary wins if Ver accepts and the extracted values have $\sum v_i\ne V$.
- *Hiding.* The adversary adaptively requests honest adverts for values of its choice. It picks all rosters, plays the finisher and all other parties, and gets $Q$ answers. A simulator sees only the honest sum of a context, at its last honest answer. A left-or-right version follows, with twice the advantage. In it, the two vectors of values must agree in the honest sum of every context that all its honest members answer.
- *Non-malleability.* In the same game, the adversary wins if Ver accepts on a context that some honest member has not answered.

### B. Tools

The lattice proofs use five lemmas. The first three are standard facts about distances, Gaussians and ideals, with the constants that we need.

**Rings.** Let $R=\mathbb{Z}[X]/(X^d+1)$, with $d\ge 4$ a power of 2, and let $R_q=R/qR$. We identify vectors over $R$ with their integer coefficient vectors, and write $v^Tw=\sum_kv_kw_k\in R$.

**Gaussians.** Put $\rho_s(x)=\exp(-|x|^2/2s^2)$, and $\rho_S(x)=\exp(-x^TS^{-1}x/2)$ for a positive definite $S$. The distribution on $\mathbb{Z}^N$ proportional to $\rho_S(x-c)$ is $D(S,c)$, and $D_s=D(s^2I,0)$. So our *widths* are standard deviations. We also use $`\theta(s)=\sum_{k\in\mathbb{Z}}\exp(-2\pi^2s^2k^2)`$, which falls quickly to 1 as $s$ grows.

**Module-LWE.** Let $A\in R_q^{\text{rows}\times\kappa}$ be uniform and $`(s^{*},e^{*})\gets D_s`$. Then $\mathrm{MLWE}(\kappa,\text{rows},q,s)$ is the advantage of a quantum distinguisher between $`(A,As^{*}+e^{*})`$ and uniform. This is decision Module-LWE in normal form with discrete Gaussian noise, as in [Kim, Lee, Seo and Song](https://eprint.iacr.org/2023/623).

**Distances.** SD is statistical distance. The *fidelity* of two distributions is $F=\sum\sqrt{PP'}$, and their Hellinger distance is given by $\mathrm{Hel}^2(P,P')=1-F$. It equals $\Vert\sqrt{P}-\sqrt{P'}\Vert/\sqrt{2}$, so it is a metric. We use it because errors add in squares: a small error repeated in $E$ sessions grows by a factor of $\sqrt{E}$, where statistical distance would give $E$.

**Lemma B1 (Hellinger distance).**

- (a) $`\mathrm{SD}\le\sqrt{2}\,\mathrm{Hel}`$.
- (b) Suppose that two processes differ in steps whose conditional distributions are within $y_1,y_2,\ldots$ in Hel, for every history. Then their transcripts have $\mathrm{Hel}^2\le\sum y_t^2$.
- (c) If $P'\propto Pw$, with $w\in[1-\varepsilon,1+\varepsilon]$ and $\varepsilon\le 0.1$, then $\mathrm{Hel}\le\varepsilon/2$.
- (d) Conditioning on an event of mass $1-\delta$ gives $\mathrm{Hel}^2\le\delta$.
- (e) If $P'=Pw$, then $`\mathrm{Hel}^2\le\mathrm{Var}_P(w)/2`$.

*Proof.* (a) Write $|P-P'|=|\sqrt{P}-\sqrt{P'}|(\sqrt{P}+\sqrt{P'})$. The Cauchy–Schwarz inequality gives $\mathrm{SD}\le\sqrt{1-F^2}\le\sqrt{2(1-F)}$.

(b) Sum the fidelity of the transcripts over the last step first. Each history contributes a factor of at least $1-y_t^2$, so by induction $F\ge\prod(1-y_t^2)\ge 1-\sum y_t^2$.

(c) We have $1-F^2=\mathrm{Var}(\sqrt{w})/\mathbb{E}w$. The range of $\sqrt{w}$ has length at most $1.002\varepsilon$, so $1-F^2\le 0.251\varepsilon^2/0.9$, and $1-F=(1-F^2)/(1+F)\le\varepsilon^2/4$.

(d) Here $F\ge\sqrt{1-\delta}\ge 1-\delta$.

(e) Since $\mathbb{E}w=1$, we have $1-F=\mathbb{E}(\sqrt{w}-1)^2/2$, and $|\sqrt{w}-1|=|w-1|/(\sqrt{w}+1)\le|w-1|$. $\square$

Part (b) also serves against a quantum adversary whose queries to the parties are classical. For each fixed oracle, such an adversary is just a randomized interactive machine, so (b) applies whenever its bounds hold for every oracle.

The next lemma says that the total mass of a wide Gaussian hardly depends on its center, and that discrete Gaussians obey the usual tail bound.

**Lemma B2 (Gaussians).** Let $`\varepsilon(S)=\sum_{z\ne 0}\exp(-2\pi^2z^TSz)`$, with $z$ running over $\mathbb{Z}^N$.

- (a) The mass $\rho_S(\mathbb{Z}^N-c)$ lies in $\det(2\pi S)^{1/2}[1-\varepsilon(S),1+\varepsilon(S)]$, and attains the upper end at $c=0$.
- (b) If $v\gets D_s$ and $\Pi$ is an orthogonal projector of rank $y$, then $\Pr[|\Pi v|^2>s^2(y+2\sqrt{yz}+2z)]\le e^{-z}$ for every real $z\ge 0$.

*Proof.* Part (a) is Poisson summation. For (b), completing the square and using (a) gives $\mathbb{E}e^{\langle a,v\rangle}\le e^{s^2|a|^2/2}$. Let $\xi$ be a standard normal vector in the range of $\Pi$. For $`0\le\beta<1/2`$ we get the moment bound

```math
\mathbb{E}\exp(\beta|\Pi v|^2/s^2)=\mathbb{E}\exp(\sqrt{2\beta}\langle\xi,v\rangle/s)\le(1-2\beta)^{-y/2}\le\exp(\beta y+y\beta^2/(1-2\beta)).
```

Markov's inequality at $\beta=\sqrt{z}/(\sqrt{y}+2\sqrt{z})$ gives an exponent of exactly $-z$. $\square$

The ring $R_q$ is not a field, so a uniform matrix times a nonzero vector need not be uniform. Our moduli make the proper ideals so sparse that a random vector almost never lies in one.

**Lemma B3 (ideals).** Let every prime $p\mid q$ be $\pm 3\bmod 8$. Then $pR$ is a product of two distinct primes of norm $p^{d/2}$. For an ideal $J$ with $qR\subseteq J\subsetneq R$, let $`k_p\in\{0,d/2,d\}`$ be the total degree of the primes over $p$ that divide $J$, and let $k(J)=\max_pk_p\ge d/2$.

- (a) The index of $J$ satisfies $N(J)\le q^{k(J)}$.
- (b) Let $v\in R$ have independent coefficients, each taking every residue modulo $p$ with mass at most $\mu_p$. Then $\Pr[v\in v_0+J]\le\mu_p^{k_p}$ for every $v_0$.
- (c) Let the entries of $v\in R_q^m$ generate the ideal $J$ (or all of $R_q$), and let $C$ be a uniform matrix with $m$ columns. Then the entries of $Cv$ are independent and uniform in $J$ (or in $R_q$).

*Proof.* Such a $p$ has order $d/2$ modulo $2d$ and is unramified, which gives the factorization.

(a) Let $p^{e_p}$ be the power of $p$ in $q$. As $J$ divides $qR$, a prime over $p$ occurs in it at most $e_p$ times. So $N(J)\le\prod_pp^{e_pk_p}\le q^{k(J)}$.

(b) We have $J\subseteq(p,F)$ for a monic polynomial $F$ of degree $k_p$. Fix all but the $k_p$ lowest coefficients of $v$. The condition modulo $(p,F)$ then fixes the residues of those.

(c) The rows $c$ of $C$ are independent and uniform, and $c\mapsto c^Tv$ is a homomorphism of finite groups from $R_q^m$ onto the ideal. It takes the uniform distribution to the uniform distribution. $\square$

A quantum adversary can query every entry of an oracle in superposition, so we cannot change entries one by one as they are asked. But if every entry moves only a little, we can change them all. [Beckmann and Majenz](https://eprint.iacr.org/2026/293) study such switches. The form that we need is in Hellinger distance, lets the distributions depend on the entry, and has a short proof.

**Lemma B4 (quantum oracle switch).** Let two oracles have finitely many independent entries, with distributions $P_x$ in one and $`P'_x`$ in the other, and let $`\mathrm{Hel}(P_x,P'_x)\le y`$ for all $x$. An algorithm whose $Q$ quantum queries each read a function of one entry distinguishes the two with advantage at most $`2\sqrt{2}\,Qy`$. Classical reads of entries with $`P_x=P'_x`$ are free.

*Proof.* Purify entry $x$ as $|P_x\rangle=\sum_o\sqrt{P_x(o)}|o\rangle$. Let $V_x$ rotate $|P_x\rangle$ to $`|P'_x\rangle`$ in the plane that they span, so that $`\Vert V_x-I\Vert=\Vert|P'_x\rangle-|P_x\rangle\Vert\le\sqrt{2}y`$. Where $`P_x=P'_x`$, put $V_x=I$. A query is $O=\sum_x|x\rangle\langle x|\otimes O_x$, where $O_x$ touches only entry $x$ of the oracle.

The operator $V=\otimes_xV_x$ commutes with the algorithm's own unitaries, and with its reads of entries where $V_x=I$. So the second experiment is the first with $O$ replaced by $V^{\dagger}OV$, followed by $V$ on the oracle register, which the output does not see. Now

```math
\Vert V^{\dagger}OV-O\Vert=\max_x\Vert V_x^{\dagger}O_xV_x-O_x\Vert\le 2\sqrt{2}y.
```

Euclidean distances add over the queries, and they bound the trace distance. $\square$

A *hint* is a noisy linear function of a Gaussian secret. Given a few hints the secret is still Gaussian, only narrower and off center. So it is nearly the sum of a part that can be sampled from the hints and a fresh, narrower Gaussian, and that fresh part can be the secret of a Module-LWE challenge. The lemma follows Lemma 7 and Theorem 1 of [Kim, Lee, Seo and Song](https://eprint.iacr.org/2023/623).

**Lemma B5 (hints).** Fix integer matrices $G_t$. Let $`r\gets D_{\tau}`$ on $\mathbb{Z}^N$ and the noises $`g_t\gets D_{\gamma_t}`$ be independent, and let the hints be $h_t=G_tr+g_t$. For a parameter $\eta$, put

```math
S_0^{-1}=I/\tau^2+\sum_tG_t^TG_t/\gamma_t^2,\qquad\tau_0=2\eta,\qquad\tau_{*}=\sqrt{2}\eta,\qquad\beta=\exp(-2\pi^2\eta^2).
```

Assume that the *precision* $S_0^{-1}$ is at most $I/\tau_0^2$, that its diagonal entries are at most $\mu\le 1/\tau_0^2$, and that $2N\beta\le 0.2$. The *convolution form* computes the hints from an independent dummy copy $(\tilde{r},\tilde{g})$ of the secret and noise, and then sets

```math
r=r^{*}+r',\qquad r^{*}\gets D_{\tau_{*}},\qquad r'\gets D(S_0-\tau_{*}^2I,c),\qquad c=S_0\sum_tG_t^Th_t/\gamma_t^2.
```

Let

```math
\varepsilon_2=2N\exp(-2\pi^2\tau_{*}^2(1-\tau_{*}^2\mu))+(2N\beta)^2.
```

- (a) Given the hints, the density of $r$ in convolution form against its true distribution is proportional to a function with values in $1\pm\varepsilon_2$. The joint density of $r$ and the hints is proportional to one with values in $1\pm 2\varepsilon_2$.
- (b) Let $A$ be uniform, and let an algorithm draw the $G_t$ from $A$ and its own randomness, always within these bounds. Let $r=(s,e)$ and the noises be independent of $A$ and the $G_t$, and be used only through $As+e$ and the hints. In convolution form, replacing $As+e$ by a uniform vector costs one $`\mathrm{MLWE}(\cdot,\cdot,q,\tau_{*})`$, by a reduction that runs that algorithm once. This also holds if $A$ is any subset of the rows of a larger challenge.

*Proof.* (a) The hints have the same distribution in both forms. Completing the square shows that the true distribution of $r$ given the hints is $D(S_0,c)$. Put $`S'=S_0-\tau_{*}^2I\ge 2\eta^2I`$. In convolution form, the mass at $r$ is proportional to

```math
\sum_{r^{*}}\rho_{\tau_{*}}(r^{*})\rho_{S'}(r-r^{*}-c)=\rho_{S_0}(r-c)\,\rho_{S_1}(\mathbb{Z}^N-c'),
```

for some $c'$ that depends on $r$. Here $`S_1^{-1}=I/\tau_{*}^2+S^{\prime-1}`$, that is, $`S_1=\tau_{*}^2(I-\tau_{*}^2S_0^{-1})\ge\eta^2I`$. By Lemma B2(a), the second factor is within $1\pm\varepsilon(S_1)$ of a constant.

In the sum $\varepsilon(S_1)$, the $2N$ signed unit vectors meet only the diagonal of $S_1$, and give the first term of $\varepsilon_2$. The rest is at most $\theta(\eta)^N-1-2N\beta$, which is at most $(2N\beta)^2$ because $2N\beta\le 0.2$. Note that $\varepsilon_2$ and $\theta(\eta)^N-1$ are both at most $0.24$.

After normalizing for each value of the hints, the ratio of densities lies between $\frac{1-\varepsilon_2}{1+\varepsilon_2}$ and its inverse. That interval is proportional to one inside $1\pm 2\varepsilon_2$.

(b) On the challenge $(A,z)$, draw the $G_t$, compute the hints and $r'=(s',e')$, and output $z+As'+e'$ on the rows in use. To draw $r'$, repeat the sampler of Lemma C2 below on $\mathbb{Z}^N$. Its widths are at least $\sqrt{2}\eta$, so by Lemma B2(a) it accepts with probability at least $0.76/1.24$. $\square$

### C. Construction 1: the lattice edge

Each end hides a fresh key inside a trapdoor preimage of the session's hash, and makes its pad from the other end's hash.

#### C.1 Specification

**Parameters.** The module has rank $\kappa$, and $n=d\kappa$. The modulus $q$ has $c_q$ distinct prime factors, all of them $\pm 3\bmod 8$. The setup holds $t\ge 1$ uniform matrices $M_1,\ldots,M_t\in R_q^{\kappa\times\kappa}$. More matrices carry a longer input, or *payload*. We write everything for $t=1$ and $M=M_1$, and give the changes for $t>1$ at the end of each part.

A pad has $L$ coordinates, for a power of two $2\le L\le d$. The projection $\pi:R\to\mathbb{Z}^L$ keeps the coefficients at multiples of $d/L$, and $\pi[v^T]$ is the integer matrix of the map $x\mapsto\pi(v^Tx)$.

**Encoding.** Pads cancel only up to noise, so inputs pass through a homomorphism $\mathrm{enc}:\mathbb{G}\to(\mathbb{R}/q\mathbb{Z})^L$ that comes with a decoder. For $`\mathbb{G}=\mathbb{Z}_{2^{64}}`$ and $L\ge 64$, the encoding of $r$ lists the numbers $`q\,r2^j/2^{64}`$ for $`j<64`$, each $L/64$ times. At $j=63$ the number is $0$ or $q/2$, which gives the lowest bit of $r$. Once that bit is known, $j=62$ gives the next, and so on down.

The *parameter digest* $par$ covers every parameter: the network, the protocol version, the ring, $q$, $\kappa$, $t$, the setup string, all widths, bounds and roundings, $\pi$, enc, $\mathbb{G}$ and the identity of the sampler.

**The trapdoor.** Let $a$ be a uniform block of the setup, independent of $M$. Key generation $\mathrm{TGen}(a)\to(B,T)$ returns a trapdoor $T$ and a matrix $B=[a\mid B']\in R_q^{\kappa\times m}$, where $B'$ has at least one column. The sampler $\mathrm{Pre}(T,y)$ either aborts or returns a preimage $(e,w)$ with $e+Bw=y$.

A preimage will multiply the partner's secret, so it must be short in every direction. The test Acc accepts if the matrix $\pi[e^T\mid w^T]$ has spectral norm at most $B_G$, and each of its columns has norm at most $B_G/\sqrt{6}$. We need three properties, which the trapdoor of C.2 provides.

- (T1) *Keys look uniform.* For the distribution of keys in use, $(a,B')$ is $`\varepsilon_{key}`$-indistinguishable from uniform.
- (T2) *Preimages reveal nothing about the trapdoor.* For every key and a uniform $y$, the triple $(y,e,w)$ given no abort is distributed as $(e,w)\gets\chi$, $y=e+Bw$. Here $\chi$ is public, can be sampled, and does not depend on the key.
- (T3) *Acceptance is likely enough.* Outside an efficiently testable set of keys of mass $\delta_K$, we have $\bar{a}=\Pr_y[\text{no abort and Acc}]\ge 1/\bar{M}$. We call the keys outside that set *good*. Honest parties never test for this.

**Keys.** Party $i$ derives its trapdoor and a PRF key as $(T_i,k_i)=\mathrm{PRF}(seed;par,nonce)$. Its public key is $pk_i=B_i$. We write $\hat{B}=\mathrm{dig}(B)$ for a collision-resistant digest of a key, which does not call the oracle $H$ below.

**The message.** $\mathrm{Edge}(sk_i,B_j,id,r)$ refuses if $B_j=B_i$ or if $B_j$ is not canonically encoded. Otherwise, one end of the edge takes the sign $+$ and the other takes $-$. The sign $\pm$ of end $i$ is any public function of $`(id,\hat{B}_i,\hat{B}_j)`$ that flips when the digests are swapped and does not call $H$. Put $M^{+}=M$ and $M^{-}=M^T$. The two session hashes, in $R_q^{\kappa}$, are

```math
u_i=H(par,id,\hat{B}_i,\hat{B}_j),\qquad u_j=H(par,id,\hat{B}_j,\hat{B}_i).
```

All the randomness of end $i$ comes from $`\mathrm{PRF}(k_i;par,id,\hat{B}_i,\hat{B}_j)`$, and never depends on the input $r$. It takes three steps.

1. In one *pass*, draw $`(s_i,e_{0i})\gets D_{\tau}`$, form the *fresh key* $`b_i=M^{\pm}s_i+e_{0i}`$, and call $(e_i,w_i)=\mathrm{Pre}(T_i,u_i-b_i)$ once. Repeat the whole pass until there is no abort and Acc holds.
2. Draw $`f_i\gets D_{\tau}`$, $`g_i\gets D_{\gamma_{\pm}}`$ and $`\Delta_i\gets D(16I,\mathrm{enc}\,r)`$. The last is a randomized rounding of the encoded input.
3. Send $(w_i,d_i,y_i)$, dropping the low bits of $d_i$ and $y_i$ by a public rounding, where

```math
d_i=B_j^Ts_i+f_i,\qquad\mathrm{pad}_i=\pm\pi(u_j^Ts_i)+g_i,\qquad y_i=\mathrm{pad}_i+\Delta_i\bmod q.
```

**Recovery.** From here on, $i$ is the $+$ end and $j$ is the $-$ end. Rec computes the correction $cor=\pi(w_j^Td_i-w_i^Td_j)$, and decodes $y_i+y_j-cor$. This is the sum of the encoded inputs plus terms that are all short.

**Lemma C1 (correctness identity).** Before rounding,

```math
y_i+y_j-cor=\Delta_i+\Delta_j+g_i+g_j+\pi\big((e_j+e_{0j})^Ts_i-w_j^Tf_i-(e_i+e_{0i})^Ts_j+w_i^Tf_j\big)\bmod q.
```

*Proof.* From $`u_j=M^Ts_j+e_{0j}+e_j+B_jw_j`$ and $B_j^Ts_i=d_i-f_i$ we get

```math
u_j^Ts_i=s_j^TMs_i+(e_j+e_{0j})^Ts_i+w_j^T(d_i-f_i).
```

We expand $u_i^Ts_j$ in the same way. The two terms with $M$ are equal, and they cancel because the pads have opposite signs. $\square$

**Several matrices.** For $t>1$, each session hash consists of $t$ vectors $u^1,\ldots,u^t$, and enc maps to $(\mathbb{R}/q\mathbb{Z})^{tL}$. A pass draws one secret $s$, sets $`b^k=M_k^{\pm}s+e_0^k`$ for each $k$, and calls Pre on each $u^k-b^k$. It fails if any call aborts, and Acc tests the matrix that stacks the blocks $\pi[e^{kT}\mid w^{kT}]$. In (T3), $\bar{a}$ is the probability that $t$ calls on independent uniform targets pass in this way. End $i$ sends all the $w_i^k$, a single $d_i$, and $y_i$ with the $t$ blocks $`\pm\pi(u_j^{kT}s_i)+g_i^k+\Delta_i^k`$. Rec corrects block $k$ by $`\pi(w_j^{kT}d_i-w_i^{kT}d_j)`$, and Lemma C1 holds for each block.

**Failures.** Decoding fails when the noise is too large, and Section C.5 estimates how often. The edge alone verifies nothing, so a failure is silent, and anyone can shift the decoded sum.

#### C.2 An exact sampler

Property (T2) asks for preimages with exactly the right distribution. Klein's sampler, which draws a lattice point one coordinate at a time, is slightly biased when its Gaussians are narrow. A rejection step removes the bias, as in the signatures of [Zhang et al.](https://eprint.iacr.org/2025/1940). [Yan and Zhao](https://eprint.iacr.org/2026/2226) scale up its acceptance probability to save trials, at the cost of a small, bounded deviation.

**Lemma C2 (Klein sampling with rejection).** Take a coset of a lattice with basis $v_1,\ldots,v_N$, a positive definite form $\Pi$ and a center $c$. Let $`\tilde{v}_i`$ be the Gram–Schmidt vectors under $\Pi$, and let $`s_i=1/|\tilde{v}_i|_{\Pi}`$. Klein's sampler draws coordinate $k_i$ of its output $z$ from $D(s_i^2,c_i)$, where $c_i$ is fixed by the coordinates drawn earlier. Accept with probability $`\prod_i\rho_{s_i}(\mathbb{Z}-c_i)/\rho_{s_i}(\mathbb{Z})`$. Then

```math
\Pr[z,\text{accept}]=\exp(-|z-c|_{\Pi}^2/2)\Big/\prod_i\rho_{s_i}(\mathbb{Z}).
```

*Proof.* We have $`z-c=\sum_i(k_i-c_i)\tilde{v}_i`$, so $`\Pr[z]=\exp(-|z-c|_{\Pi}^2/2)/\prod\rho_{s_i}(\mathbb{Z}-c_i)`$. Multiply by the acceptance factor, which is at most 1 by Lemma B2(a). $\square$

We combine this with the compact gadget of [Yu, Jia and Wang](https://eprint.iacr.org/2023/729), which inverts only the high part of a target and leaves the remainder modulo $P$ in the error.

**The keys.** Let $q=Pb^l$ with $P$ odd, and let $a\in R_q^{\kappa\times\kappa}$ be uniform. Put $A=[I\mid a]$ and $G=I\otimes(1,b,\ldots,b^{l-1})$. TGen draws $`T\gets D_{s_T}`$ in $R^{2\kappa\times l\kappa}$ and sets $B=[a\mid PG-AT]$, so that $m=(l+1)\kappa$. We also read $T$ as an integer $2n\times ln$ matrix.

**The sampler.** For two widths $s_1$ and $s_2$, $\mathrm{Pre}(T,y)$ does the following.

1. Draw a perturbation $p\gets D(\Sigma,0)$, where $\Sigma=s_1^2I+s_2^2TT^T$, by repeating the sampler of Lemma C2 until it accepts.
2. Write $y-Ap=\epsilon+Pv$, with $\epsilon$ centered modulo $P$.
3. Draw $z$ from the coset $`\{Gz\equiv v\bmod b^l\}`$ by one run of that sampler, with $\Pi=T^TT/s_1^2+I/s_2^2$ and $c=-\Pi^{-1}T^Tp/s_1^2$. Abort if it rejects. In each block of the gadget, the basis consists of $`b\,\mathbf{1}_l`$ and then $`b\,\mathbf{1}_k-\mathbf{1}_{k+1}`$ for $k=l-1,\ldots,1$, in the order of the Gram–Schmidt process, where the $`\mathbf{1}_k`$ are unit vectors. We write $`\tilde{s}_i`$ for the widths of this run.
4. Put $x=(x_1,x_2)=p+Tz$, and return $e=x_1+\epsilon$ and $w=(x_2,z)$.

**Lemma C3 (gadget trapdoor with rejection).** This sampler returns preimages, and it has the following properties.

1. (T2) holds, where $\chi$ draws $`x\gets D_{s_1}`$, $`z\gets D_{s_2}`$ and a uniform $\epsilon$, and forms $(e,w)$ as in step 4. For a uniform target, $\Pr[\text{no abort}]\ge 1/M_r(T)$, where $`M_r(T)=\prod_i\theta(\tilde{s}_i)`$.
2. (T1) holds with $`\varepsilon_{key}\le l\kappa\,\mathrm{MLWE}(\kappa,\kappa,q,s_T)`$. An implemented key sampler adds its statistical distance, both here and to $\delta_K$.
3. For any $\gamma>0$, take $`s_1=0.65\,b\,s_T\sqrt{2n(1+1/\gamma)}`$ and $`s_2=0.65\,b\sqrt{1+\gamma}`$. Put $\omega(z)=1+2\sqrt{z/2n}+z/n$, $f(z)=d\ln\theta\big(0.65\sqrt{(1+\gamma)/(1+\gamma\omega(z))}\big)$ and $z_K=\ln(2l\kappa/\delta_K)$. Let $Z$ be exponential, with $\Pr[Z>z]=e^{-z}$. For every $\lambda>0$, outside a set of keys of mass $\delta_K$,

   ```math
   \ln M_r\le\frac{1}{\lambda}\Big(l\kappa\ln\mathbb{E}\,e^{\lambda f(\min(Z,z_K))}+\ln\frac{2}{\delta_K}\Big).
   ```

   So (T3) holds, with $\bar{M}$ equal to the $t$-th power of this bound on $M_r$ divided by $\chi(\mathrm{Acc})$, the probability that $t$ independent draws from $\chi$ pass Acc.

*Proof.* The output is a preimage, since $e+Bw=A(p+Tz)+\epsilon+PGz-ATz=Ap+\epsilon+Pv=y$.

(1) The form $\Pi$ and the center $c$ are chosen so that $T$ drops out of the joint mass. Expanding,

```math
|p+Tz|^2/s_1^2+|z|^2/s_2^2=|z-c|_{\Pi}^2+p^T(I/s_1^2-T\Pi^{-1}T^T/s_1^4)p,
```

and the matrix in parentheses is $\Sigma^{-1}$ by the Woodbury identity. The map $(p,y,z)\mapsto(x,\epsilon,z)$ is a bijection, with inverse $p=x-Tz$, $y=Ap+\epsilon+PGz$. The widths $`\tilde{s}_i`$ depend only on $T$. So

```math
\Pr[x,\epsilon,z,\text{accept}]=\rho_{s_1}(x)\rho_{s_2}(z)/Y,\qquad Y=q^n\rho_{\Sigma}(\mathbb{Z}^{2n})\prod\rho_{\tilde{s}_i}(\mathbb{Z}),
```

which is (T2).

To find the probability of no abort, sum this over $(x,\epsilon,z)$, and bound each Gaussian mass by Lemma B2(a), using $\Sigma\ge s_1^2I$. We have $\det\Sigma=s_1^{4n}s_2^{2ln}\det\Pi$. The gadget lattice has determinant $b^{ln}$, so $`\prod\tilde{s}_i=b^{-ln}\det\Pi^{-1/2}`$. All the factors cancel except $1/M_r$ and $\theta(s_2)^{ln}\ge 1$.

(2) Each ring column of $AT$ is a Module-LWE sample for the matrix $a$. Use a hybrid over the $l\kappa$ columns.

(3) In the order of step 3, the vectors of a block that precede $`b\,\mathbf{1}_k-\mathbf{1}_{k+1}`$ span $`\mathbf{1}_{k+1}`$. So the Gram–Schmidt vector is also that of $`b\,\mathbf{1}_k`$, and is no longer than it. Let $t_1,\ldots,t_{l\kappa}$ be the ring columns of $T$. Multiplication by $X$ preserves norms, so the $d$ widths that belong to column $c$ satisfy $`\tilde{s}_i^{-2}\le b^2(|t_c|^2/s_1^2+1/s_2^2)`$.

Let $z_c$ be the least $z\ge 0$ with $`|t_c|^2\le 2n\,s_T^2\,\omega(z)`$. As $\theta$ is decreasing, $\ln M_r\le\sum_cf(z_c)$, and $f$ is increasing. The $z_c$ are independent, and $\Pr[z_c>z]\le e^{-z}$ by Lemma B2(b). So outside mass $\delta_K/2$ all of them are at most $z_K$, and each $e^{\lambda f(\min(z_c,z_K))}$ has mean at most that of $e^{\lambda f(\min(Z,z_K))}$. Markov's inequality, applied to the product of these $l\kappa$ factors, gives the bound outside another $\delta_K/2$. The good keys are those whose $M_r$ meets the bound, which can be tested given $T$. $\square$

#### C.3 Two programming lemmas

The simulator has no trapdoors. As in the proof of a hash-and-sign signature, it picks the preimage first and programs the hash to match. So we think of the oracle as holding, for each half with an honest owner, a whole *entry* $(u,s,e_0,e,w)$, of which a query reads only $u$. An entry has two distributions.

- In the *real* one, $u$ is uniform, and the rest comes from running the passes of Edge with exact samplers.
- In the *ideal* one, we draw $`(s,e_0)\gets D_{\tau}`$ conditioned on $\Vert\pi[e_0^T\mid s^T]\Vert\le B_s$, an event of mass at least $1-\delta_s$. We draw $(e,w)\gets\chi$ conditioned on Acc, and set $u=M^{\pm}s+e_0+e+Bw$. This uses no trapdoor.

For $t>1$ an entry holds $s$ and $t$ tuples $(u^k,e_0^k,e^k,w^k)$, and $B_s$ bounds the norm of the map $`(s',e^{\prime 1},\ldots,e^{\prime t})\mapsto(\pi(e_0^{kT}s'+s^Te^{\prime k}))_k`$.

One might fear that repeating until acceptance skews the real entry, since some targets accept more often than others. But every pass draws a new fresh key, and so moves to a new target. Averaged over fresh keys, almost every $u$ accepts about equally often.

**Lemma C4 (rejection is free).** Fix a sign and a good key, independent of $M$. Let $Z(u)$ be the probability that one pass accepts, and let $`X_M^2=\mathrm{Var}_uZ/2\bar{a}^2`$. Let $\nu=2c_q\max_p\mu_p^{n/2}$, where $\mu_p$ is the largest mass of a residue of $`D_{\tau}`$ modulo the prime $p\mid q$. Then

```math
\mathrm{Hel}(\text{real},\text{ideal})\le X_M+\sqrt{\delta_s},\qquad\Pr_u[Z<\bar{a}/2]\le 8X_M^2,\qquad\mathbb{E}_MX_M^2\le\bar{M}\nu/2.
```

One may take $B_s^2=t\frac{L}{2}\tau^2(y+2\sqrt{yz}+2z)$, with $y=4n/L$ and $z=\ln(tL/2\delta_s)$.

*Proof.* Let $\alpha(\cdot)$ be the probability of acceptance at a given target. Then $Z(u)=\mathbb{E}\alpha(u-b)>0$, where the mean is over the fresh key $b$, and $`\mathbb{E}_uZ=\bar{a}`$.

Let $P_1$ be the joint mass of a uniform $u$ and one accepted pass. The real distribution is $P_1/Z(u)$. Its fidelity with $P_1/\bar{a}$ is $`\mathbb{E}_u\sqrt{Z/\bar{a}}`$, so the two are within $X_M$ in Hel, by Lemma B1(e). In one pass, $u-b$ is uniform and independent of $(s,e_0)$. So by (T2), $P_1/\bar{a}$ is the ideal distribution before we condition on $B_s$. Lemma B1(d) now gives the first claim. The second is Chebyshev's inequality.

For the third, take two independent fresh keys $b$ and $b'$, with secrets $s$ and $s'$. Then

```math
\mathbb{E}_M\mathrm{Var}Z=\mathbb{E}(\alpha(u-b)-\bar{a})(\alpha(u-b')-\bar{a}).
```

If the entries of $s-s'$ generate $R_q$, then by Lemma B3(c) the two targets are independent and uniform over the choice of $(M,u)$, and the term is 0. Otherwise it is at most $`\mathrm{Var}\,\alpha\le\bar{a}`$. Entries that fail to generate $R_q$ all lie in one of its $2c_q$ maximal ideals, which has probability at most $\nu$ by Lemma B3(b).

It remains to bound $B_s$. The projection $\pi$ is linear over the subring $R'=\mathbb{Z}[X^{d/L}]$. So $\pi[e_0^T\mid s^T]$ is a row of $2n/L$ elements of $R'$, which up to monomials are the components of $(e_0,s)$. Its squared norm is the maximum, over $L/2$ conjugate pairs of embeddings, of the sum of their squared moduli. The real and imaginary parts of an embedding are orthogonal forms of squared length $L/2$, so each such sum is $L/2$ times the squared norm of a projection of rank $y$. Apply Lemma B2(b) and a union bound.

For $t>1$ the vectors $M_k^{\pm}(s-s')$ are jointly uniform, so the three claims hold as they stand. The squared norm of the stacked map is at most the sum of the squared norms of its $t$ blocks, and the union bound runs over $tL/2$ sums. $\square$

The proof will also program a hash a second way, as the image $Cx$ of a short vector under a random matrix. This is a leftover hash lemma for $R_q$.

**Lemma C5 (short preimages under a random matrix).** Let $x\in R^{m'}$ have independent coefficients $-1,0,1$ with masses $\frac{1}{4},\frac{1}{2},\frac{1}{4}$, conditioned on a set of mass at least $1/2$ on which $\Vert\pi[x^T]\Vert\le B_x$ and the entries of $x$ generate $R_q$. For a uniform $C\in R_q^{\kappa\times m'}$,

```math
\mathbb{E}_C\mathrm{Hel}^2(Cx,\text{uniform})\le\varepsilon_C^2:=\sum_J2^{-k(J)(m'-\kappa\log_2q)},
```

where $J$ runs over the ideals of Lemma B3.

*Proof.* By Lemma B1(e), $`2\,\mathrm{Hel}^2\le q^n\Pr[Cx=Cx']-1`$ for an independent copy $x'$. If the entries of $x-x'$ generate $J$, Lemma B3(c) gives $q^n\Pr_C[C(x-x')=0]=N(J)^{\kappa}$, which is 1 for the unit ideal. Now fix $x'$. The conditioning at most doubles masses, so $\Pr[x-x'\in J^{m'}]\le 2\cdot 2^{-k(J)m'}$ by Lemma B3(b) with $\mu_p=1/2$. Bound $N(J)$ by Lemma B3(a), and sum over $J$. $\square$

#### C.4 Security

Once Rec has decoded the sum, the noise of Lemma C1 is public, and it is a linear function of each end's secret. So it acts as a hint. The theorem's main hypothesis says that the added noises, of widths $`\gamma_{+}`$ and $`\gamma_{-}`$, are wide enough for Lemma B5 to absorb such hints.

**Theorem 1 (the lattice edge).** Let $h\ge 2$. Assume (T1) to (T3), and the following condition on the implementation.

- (I) Every sampler and test is specified in integer arithmetic. For every good key, session hash and input, the implemented distribution of one pass, together with the draws of step 2 of Edge, is supported on a set of exact mass at least $1-\delta_t$. On that set its density against the exact distribution lies in $1\pm\delta_I$. Here $\delta_I\le 0.1$ and $\delta_t\le 1/(10\bar{M})$.

Take $(B_s,\delta_s)$ as in C.3, and $(m',B_x)$ such that the set of Lemma C5 has mass at least $1/2$. Suppose that

```math
\frac{1}{\tau^2}+\frac{B_x^2}{\gamma_{+}^2}+\frac{(B_G+B_s+B_x)^2}{\gamma_{-}^2}\le\frac{1}{4\eta^2}.
```

Let $\mu$ be the left side with $B_G/\sqrt{6}$ in place of $B_G$. Let $\varepsilon_2$ be as in Lemma B5 at $N=n+tn+md+tm'd$, and suppose that $\varepsilon_2\le 0.04$. With $\nu$ and $\varepsilon_C$ from Lemmas C4 and C5, put

```math
\Lambda=\lceil\log_2h\rceil,\qquad Q'=\bar{M}\big(\tfrac{3}{2}E+155\big),\qquad\varepsilon_1=\sqrt{\delta_s}+\sqrt{h\bar{M}\nu}+\sqrt{t}\,\varepsilon_C.
```

If $H$ is a quantum random oracle, the advantage $`\varepsilon_{edge}`$ against the edge is at most

```math
4\Lambda Q'\,\mathrm{MLWE}(\kappa,t\kappa+hm+tm',q,\sqrt{2}\eta)+(4\Lambda+3)h(\varepsilon_{key}+\delta_K)+2h\varepsilon_{prf}+\varepsilon_{cr}+\varepsilon_{st},
```

where the statistical term is

```math
\varepsilon_{st}=6(4\Lambda+3)(q_H+E)\varepsilon_1+\sqrt{E}(6\Lambda\varepsilon_2+\delta_I)+2E\bar{M}\delta_t+h^2q^{-n}+\Lambda 2^{-126}+\sqrt{EtL}\,2^{-226}.
```

Here $Q'$ is a budget for the honest passes. So the loss in the first term is linear in the number of passes, and only logarithmic in the number of keys.

The reductions and the simulator compute entries from a private random function. This can be a second oracle, at a polynomial cost per query. Or it can be a $2(q_H+E)$-wise independent function, which [Zhandry](https://eprint.iacr.org/2012/076) shows to be a perfect substitute, at a cost per query that is linear in $q_H+E$. By Lemma B4 it suffices to approximate the distributions of the entries, and any precision can be had at a polylogarithmic cost times $1/\chi(\mathrm{Acc})$. The same holds for their other draws, whose errors add by Lemma B1(b). Cutting off a rejection loop inside a draw is one more error of this kind.

The theorem takes the values of $H$ to be exactly uniform, but a hash gives bits. Suppose that each coefficient is reduced modulo $q$ from a string with $\mathsf{b}$ more bits than $q$ has. Its density against uniform lies in $1\pm 2^{-\mathsf{b}}$. So by Lemmas B1(b), B1(c) and B4, replacing each string by a uniform preimage of a uniform value costs $\sqrt{2tn}\,(q_H+2E)2^{-\mathsf{b}}$, once. [In our sets](../../code/commitments/stateless-sums-balance/edge/samples.out) that is about $2^{-121}$ for each query at $\mathsf{b}=128$, and $\mathsf{b}=200$ keeps it below the $2^{-191}$ of C.5. Our prototype reduces 64 bits, for which the term reaches 1 at about $2^{23}$ to $2^{33}$ queries. Rejection sampling from a long stream avoids the term, up to the cutoff, and is also how $H_c$ of Section D can be uniform on its set.

The game shows no running times. The mean number of passes is about $1/\bar{a}$, which depends on the trapdoor, so the theorem does not cover a party whose time to answer is seen.

*Proof.* A half whose partner is not honest is easy, since the simulator knows its input and only has to do without the trapdoor. The work is to show that the two halves of an honest edge look random, apart from their sum. We do this in two *sweeps*, first over the $-$ halves and then over the $+$ halves.

Each sweep meets the same obstacle. To replace an owner's fresh key by a Module-LWE challenge, the reduction runs the real passes, which need the owner's trapdoor. But the second part of the owner's message is a sample under the partner's key, so that key must be uniform, with no trapdoor. Every honest key plays both roles. We therefore split the keys by one bit of their index at a time, and give trapdoors to one side only. This is where $\Lambda$ comes from.

Write $Q=q_H+E$ and $\xi=\sqrt{h\bar{M}\nu}$. Two arguments recur.

*Stopping.* Let games $\mathcal{A}$ and $\mathcal{B}$ have a testable event "stop", and let $\varepsilon$ bound the gap between the stopped games, whichever bit they output on stopping. Then the gap between the games themselves is at most $`\varepsilon+\Pr_{\mathcal{B}}[\text{stop}]`$.

We will stop when the passes exceed a budget. Put $x=\tfrac{3}{2}E+155$. If passes accept with conditional probability at least $p$, then by a Chernoff bound, $x/p$ passes give fewer than $E$ acceptances with probability at most $e^{-x}(ex/E)^E$. This is below $2^{-130}$ for every $E$: the inequality $\ln y\le\ln c+y/c-1$ at $y=x/E$ and $c=2.39$ bounds its logarithm by $-0.001E-90.14$.

*Switching.* An input of $H$ names its owner, partner and sign through digests, so each set of entries that we switch is fixed once the keys are drawn. Changing a set of entries of good real keys between real and ideal costs $2\sqrt{2}Q(\sqrt{\delta_s}+\xi)$. To see this, fix $M$ and the keys, and apply Lemma B4 with $q_H$ reads of $u$ and one read for each half, made when its edge is first touched and then kept. Then Lemma C4 bounds the maximum over keys and signs, $\mathbb{E}\max X_M\le(2h\cdot\bar{M}\nu/2)^{1/2}=\xi$.

In the same way, conditioning every $u$ on $Z\ge\bar{a}/2$ costs $8Q\xi$. This bounds the probability that some touched half has $`Z<\bar{a}/2`$.

*Game 0 (true randomness and exact samplers).* Two digests *clash* if two honest keys have the same digest, or if a queried key has the digest of a different honest key or of a different key queried earlier. Let $\mathcal{A}$ be the real game. Let $\mathcal{B}$ be the game in which both layers of PRFs are random functions, and every query after a clash is refused. In both, stop on a bad key, on a clash, or after $3Q'$ passes. The stopped games run in bounded time, and differ by at most $`2h\varepsilon_{prf}`$.

When $Z\ge\bar{a}/2$, an implemented pass accepts with probability at least $0.9(1/2-1/10)/\bar{M}>1/(3\bar{M})$. So $\mathcal{B}$ stops with probability at most

```math
h\delta_K+\varepsilon_{cr}+h\varepsilon_{key}+h^2q^{-n}+8Q\xi+2^{-130}.
```

The terms $`h\varepsilon_{key}+h^2q^{-n}`$ cover two equal honest keys. This sum plus $`2h\varepsilon_{prf}`$ is the cost of moving to $\mathcal{B}$. It also bounds the probability $`\varepsilon_{stop}`$ that the real game stops, which Section D uses. We continue from $\mathcal{B}$, where nothing limits or shows the number of passes. The refusals after a clash stay in all later games and in the simulator.

Next, condition the real keys on being good, which costs $h\delta_K$, and make the samplers exact. For this step, stop at a touched half with $`Z<\bar{a}/2`$, which has probability at most $8Q\xi$. The loop of passes outputs the distribution of one pass, restricted to acceptance and normalized. So by Lemma B1(a)–(c), the stopped games differ by at most $`\sqrt{2}\sqrt{E}\,\delta_I/2`$, plus $\delta_t/Z\le 2\bar{M}\delta_t$ for each half.

Index the honest keys $0,\ldots,h-1$ in order of creation. Sample both halves of an honest edge when it is first touched, except for $\Delta$, which is drawn when the half is answered. Nothing else depends on the input.

*Game 1 (no trapdoors).* Switch every entry with an honest owner to ideal. No trapdoor is now used, so we can make every honest $B'$ uniform, at a cost of $`h(\varepsilon_{key}+\delta_K)`$. A half whose partner is not honest stays ideal for good. Its message is computed from its entry, its input, and the partner's public key and hash, whatever those are.

*Stages.* A sweep fixes a sign, and runs one stage $(\ell,\beta)$ for each $`\ell<\Lambda`$ and $`\beta\in\{0,1\}`$. Let $S$ be the set of indices whose bit $\ell$ is $\beta$. The stage treats the halves of that sign whose owner is in $S$, whose partner is honest, and for which $\ell$ is the first bit where the two indices differ. So the partner is not in $S$, and every half of that sign between honest keys is treated in exactly one stage.

Each sweep will write the output of a pass as a function of a Module-LWE sample $[A\mid I]\zeta$, some hints on $\zeta$, and independent randomness. The vector $\zeta$ collects the Gaussians of width $\tau$ in that pass, and plays the part of $r$ in Lemma B5. Given this, a stage runs as follows.

0. Give the parties in $S$ good real keys. At this point no passes are run and all halves use only public keys, so this takes $|S|$ key hops, each of cost $`\varepsilon_{key}+\delta_K`$.
1. Switch the treated entries to real, so that $u$ is uniform and the passes run at first touch. Draw $f$ and all the noises of the hints in every pass, which does not change the distribution of any output.
2. Put all treated passes in convolution form. Pre and Acc are a randomized map applied to the fresh key. So by Lemma B5(a), for every $u$ and every history, the output of the loop changes by a density proportional to one in $1\pm 2\varepsilon_2$. This costs $\sqrt{2E}\varepsilon_2$.
3. Number the passes of the stage in time order, and stop after $Q'$ of them. By Lemma B5(b), $Q'$ hybrids make every $[A\mid I]\zeta$ uniform. From its challenge matrix the reduction takes $M$, the block $a$, the uniform $B'$ of each key outside $S$, and in the second sweep a matrix $C$. It generates the trapdoors of $S$ on $a$.
4. Now each pass has a uniform, independent fresh key $b$, and accepts with probability $\bar{a}\ge 1/\bar{M}$. So stopping costs $2^{-130}$.
5. The target $u-b$ is also fresh and uniform. By (T2) we may draw $(e,w)\gets\chi$ given Acc, and set $b=u-e-Bw$ for the owner's key $B$. The dummies of the convolution form are independent of acceptance, so this step is exact. It leaves $u$ unprogrammed and the trapdoor unused.
6. Make the keys of $S$ uniform again.

*First sweep.* The sign is $-$, the owner is $j$, and all $+$ entries are ideal. Let $`\zeta_j=(s_j,e_{0j},f_j)`$ and $A=[M\mid B_i]^T$, so that $[A\mid I]\zeta_j=(b_j,d_j)$. We must express the pad in terms of these. From $`u_i=Ms_i+e_{0i}+e_i+B_iw_i`$ we get

```math
u_i^Ts_j=s_i^Tb_j+w_i^Td_j+G_i\zeta_j,\qquad G_i=[(e_i+e_{0i})^T\mid-s_i^T\mid-w_i^T].
```

So $`\mathrm{pad}_j=-\pi(s_i^Tb_j+w_i^Td_j)+h_0`$, with the single hint $h_0=-\pi G_i\zeta_j+g_j$. Because the entry of $i$ is ideal, $\pi G_i$ has norm at most $B_G+B_s$ and columns of norm at most $B_G/\sqrt{6}+B_s$, for every oracle. From the entry of $j$, the half of $i$ reads only $u_j$.

After the stage, $d_j$ is uniform and $h_0$ is computed from dummies $`(\tilde{s},\tilde{e}_0,\tilde{f},\tilde{g})`$. When the sweep is over, condition these on $`\Vert\pi[\tilde{e}_0^T\mid\tilde{s}^T]\Vert\le B_s`$, at a one-time cost of $E\delta_s$.

*Programming.* The pad of $i$ is a sample under $u_j$, and the adversary can query all of these hashes in superposition. So we derive them all from one matrix, which the reduction can take from its challenge. Draw one uniform $C$, and in every $-$ entry between honest keys set $u_j=Cx$, with a fresh $x$ for each entry. For each fixed $C$ the entries are independent, so Lemma B4 applies, and averaging over $C$ by Lemma C5 gives a cost of $2\sqrt{2}Q\varepsilon_C$.

*Second sweep.* The sign is $+$ and the owner is $i$. Add $`f_c\gets D_{\tau}`$ and $c=C^Ts_i+f_c$ to each pass. Let $`\zeta_i=(s_i,e_{0i},f_i,f_c)`$ and $A=[M^T\mid B_j\mid C]^T$, so that $[A\mid I]\zeta_i=(b_i,d_i,c)$. Then $`\mathrm{pad}_i=\pi(x^Tc)+h'`$, where $h'=-\pi(x^Tf_c)+g_i$.

Since the first sweep, the other pad depends on $\zeta_i$ too. Substituting $b_j=u_j-e_j-B_jw_j$ gives $s_i^Tb_j=u_j^Ts_i-e_j^Ts_i-w_j^T(d_i-f_i)$, and hence

```math
\mathrm{pad}_i+\mathrm{pad}_j-cor=h'+h''-\pi(e_i^T\tilde{s}-w_i^T\tilde{f}),\qquad h''=\pi\big((e_j+\tilde{e}_0)^Ts_i-\tilde{s}^Te_{0i}-w_j^Tf_i+x^Tf_c\big)+\tilde{g}.
```

So there are two hints, $h'$ and $h''$, with independent noises of widths $`\gamma_{+}`$ and $`\gamma_{-}`$. Their matrices are fixed before $\zeta_i$ is drawn. They have norms at most $B_x$ and $B_G+B_s+B_x$, as in the theorem's hypothesis, and their columns keep the diagonal of the precision at most $\mu$. The pair $(e_i,w_i)$ comes from $b_i$ and fresh randomness.

After the stage, $c$ is uniform and enters only through $`\mathrm{pad}_i`$. The entries of $x$ generate $R_q$ and $\pi$ is onto, so $`\mathrm{pad}_i`$ is uniform and independent of the rest, and the displayed equation gives $`\mathrm{pad}_j`$. In the sum $h'+h''$, the vector $x$ cancels. So the edge now reads none of $x$, $u_i$ and $u_j$. When the sweep is over, make $u_j$ uniform again, at a cost of $2\sqrt{2}Q\varepsilon_C$.

*Last step.* On an honest edge, $w_i$ and $w_j$ now come from $\chi$ given Acc, while $d_i$, $d_j$ and the first $y$ to be sent are uniform. The second is fixed by $y_i+y_j=cor+\tilde{N}+\Delta_i+\Delta_j$, where the noise $\tilde{N}$ is computed from the preimages and the dummies. The first $y$ is independent of $\Delta_i$, $\Delta_j$ and $\tilde{N}$.

The inputs enter only through $\Delta_i+\Delta_j$, and this depends on little more than their sum. In one coordinate, with centers $c_i$ and $c_j$, its mass at $x$ is proportional to $`\rho_{\sqrt{32}}(x-c_i-c_j)\rho_{\sqrt{8}}(\mathbb{Z}-c')`$ for some $c'$. The second factor is almost constant, because $`\theta(\sqrt{8})-1<2^{-226}`$. So by Lemmas B1 and B2 we may replace $\Delta_i+\Delta_j$ by $D(32I,\mathrm{enc}(r_i+r_j))$ modulo $q$. This game is the simulator, with the public rounding applied to its output.

*Adding up.* There are $4\Lambda$ stages. The sets $S$ of stages $(\ell,0)$ and $(\ell,1)$ partition the keys, so the stages take $4\Lambda h$ key hops in all. The $4\Lambda+1$ switches, the terms $16Q\xi$ and $E\delta_s$, and the two programming steps total less than $6(4\Lambda+3)Q\varepsilon_1$.

*Several matrices.* For $t>1$, the vector $\zeta$ holds $s$, $f$, all the $e_0^k$ and, in the second sweep, $t$ vectors $f_c^k$. All the identities hold for each $k$, and the hints of the $t$ blocks are stacked. Acc and $B_s$ bound the stacked matrices by definition. Lemma C5 is applied to independent pairs $(C_k,x^k)$, whose squared distances add up to $t\varepsilon_C^2$, and the part of the hints that involves $x$ is block diagonal, of norm at most $B_x$. $\square$

#### C.5 Parameters and sizes

An edge message takes 16 to 23 kB for a 64-bit payload. Construction 2 needs a payload of 4,608 or 6,598 bits (D.1), and then it takes 25 to 86 kB.

Our *smaller* parameter sets aim at the lattice block size of ML-DSA-65, and our *larger* ones at that of ML-DSA-87. Each comes in two rings. One has degree 256, like the ring of ML-KEM and ML-DSA, and the other has a degree so high that rank 1 is enough.

| Set | Payload, bits | Degree $d$ | Rank $\kappa$ | Matrices $t$ | Modulus $q=Pb^l$ | Key width $s_T$ | Key, kB | Edge message, kB |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Smaller | 64 | 256 | 6 | 1 | $31859\cdot 53^2$ | 2 | 61 | 16.0 |
| Smaller | 64 | 2,048 | 1 | 1 | $730637\cdot 1811$ | 0.71 | 7.8 | 19.8 |
| Smaller | 4,608 | 256 | 8 | 3 | $19373\cdot 61^3$ | 0.71 | 197 | 52.7 |
| Smaller | 4,608 | 2,048 | 1 | 1 | $56093\cdot 139^2$ | 0.71 | 15.4 | 25.5 |
| Larger | 64 | 256 | 8 | 1 | $35507\cdot 67^2$ | 2 | 112 | 22.6 |
| Larger | 64 | 2,048 | 1 | 1 | $12037\cdot 59^2$ | 1 | 13.0 | 21.1 |
| Larger | 6,598 | 256 | 10 | 4 | $32771\cdot 83^3$ | 2 | 328 | 85.7 |
| Larger | 6,598 | 4,096 | 1 | 1 | $89597\cdot 157^2$ | 0.71 | 31.8 | 52.3 |

A key holds $l\kappa^2$ ring elements, so rank 1 gives much the shorter key. Every modulus is composite, as it is for [Yu, Jia and Wang](https://eprint.iacr.org/2023/729).

[We compute](../../code/commitments/stateless-sums-balance/edge/params.py) the sizes with $w_i$ at its entropy, and $d_i$ and $y_i$ after rounding. The first set spends 5,713 bytes on $w_i$, 10,109 on $d_i$ and only 128 on $y_i$. The messages of our prototype are a few bytes longer on average (G.2).

We chose the ranks, moduli, key widths and rounding steps to make the message short, at our target for the block size and with a probability of at most $2^{-30}$ that one edge fails to decode. We estimate that probability by treating the terms of the noise as independent and Gaussian, and taking the noise 10% wider than that predicts. It lies between $2^{-34}$ and $2^{-30}$.

An adversary who chooses among many answered sessions can meet a failure with up to their number times this probability. Searching the session hashes first gains it at most $`\varepsilon_{edge}`$. It knows the inputs, so it can test for a failure, and in the simulation of Theorem 1 each honest edge is drawn afresh and reads no hash. So the failure rate is at most $`\varepsilon_{edge}`$ plus $E/2$ times the simulated rate for one edge. An adversary against one edge can simulate the other halves and the oracle by itself, so that rate is within $`\varepsilon_{edge}`$, at $E=2$ and $q_H=0$, of the real rate in that game. With our estimates the bound [reaches 1](../../code/commitments/stateless-sums-balance/edge/samples.out) at $2^{31}$ to $2^{35}$ halves, far below the $2^{64}$ that we take for security below.

**The lattice instances.** Theorem 1 rests on two instances of Module-LWE with the same rank and modulus. The *key instance* makes public keys look uniform, and has width $s_T$. The *session instance* hides the fresh secrets, and has width $\sqrt{2}\eta$. We take $\eta=1.51$ in the smaller sets and $\eta=2.2$ in the larger, so this width is 2.14 or 3.11. All these widths are too narrow for worst-case reductions such as that of [Langlois and Stehlé](https://eprint.iacr.org/2012/090).

Below are the BKZ block sizes for both instances, [computed](../../code/commitments/stateless-sums-balance/edge/blocks.py) with the [core-SVP estimate](../../conventions.md#lattices) of the primal attack. Under that estimate, ML-DSA-65 and ML-DSA-87 come out at 624 and 863, so the key instance of the set with $t=4$ is one short of its target. The remaining columns are explained in the paragraphs that follow.

| Set | Payload, bits | Degree | Block size, key | Block size, session | Loss | Loss times time | Cost | $\varepsilon_2$ |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Smaller | 64 | 256 | 629 | 634 | $2^{75.3}$ | $2^{144}$ | $2^{168}$ | $2^{-75.7}$ |
| Smaller | 64 | 2,048 | 670 | 764 | $2^{76.6}$ | $2^{147}$ | $2^{202}$ | $2^{-79.7}$ |
| Smaller | 4,608 | 256 | 626 | 710 | $2^{89.4}$ | $2^{172}$ | $2^{188}$ | $2^{-75.2}$ |
| Smaller | 4,608 | 2,048 | 678 | 773 | $2^{78.8}$ | $2^{151}$ | $2^{205}$ | $2^{-82.8}$ |
| Larger | 64 | 256 | 868 | 921 | $2^{76.0}$ | $2^{146}$ | $2^{244}$ | $2^{-177.2}$ |
| Larger | 64 | 2,048 | 865 | 1,013 | $2^{78.8}$ | $2^{151}$ | $2^{268}$ | $2^{-192.2}$ |
| Larger | 6,598 | 256 | 862 | 905 | $2^{101.9}$ | $2^{197}$ | $2^{240}$ | $2^{-178.5}$ |
| Larger | 6,598 | 4,096 | 1,549 | 1,816 | $2^{82.6}$ | $2^{159}$ | $2^{481}$ | $2^{-195.2}$ |

The key instance has only $n$ samples, too few for the algorithms that need many. The session instance has a block of rows for each honest key, which makes $2^{32}$ to $2^{34}$ samples for $2^{20}$ keys. We allow the primal attack $2n$ of them, and $4n$ give the same block sizes. [We estimate](../../code/commitments/stateless-sums-balance/edge/samples.py) the other algorithms with unlimited samples, by the formulas of [our script for many samples](../../code/delivery/lwe-diversified-addresses/many_samples.py). Coded BKW costs $2^{370}$ in the first set, which has the least dimension, and the floor for Arora–Ge is $2^{204}$ to $2^{348}$. That floor is above the cost in the table except at degree 4,096, and there it is still far above the loss times the time.

**The loss.** Take $h=2^{20}$ honest keys and $E=2^{64}$ halves, with $\delta_K=2^{-128}$, $\delta_s=2^{-400}$ and $\delta_t=2^{-300}$. The key instance then enters Theorem 1 with a factor of at most $2^{32}$. The session instance enters with the factor $4\Lambda Q'$, which is the loss in the table. [We compute it](../../code/commitments/stateless-sums-balance/edge/params.py) with the bound on $M_r$ from Lemma C3(3), at the best $\lambda$ of a grid, and with $\chi(\mathrm{Acc})\ge 1/2$. That mass is measured: it is 0.52 to 0.57 in [10,000 draws for each set](../../code/commitments/stateless-sums-balance/edge/runs.out), with a standard error of 0.005, and half of it would add one bit to the loss. The bound on $M_r$ is $2^{3.4}$ to $2^{10.7}$, where [sampled keys](../../code/commitments/stateless-sums-balance/edge/rejection.out) have $2^{0.8}$ to $2^{2.6}$.

**The reduction's time.** The reduction also runs the honest passes, up to $Q'$ of them in a stage. To see what that leaves, use the heuristic in Section H of [our quantum extractor for a lattice fold](../quantum-proofs/quantum-lattice-fold-extraction.md). It takes a quantum attacker's advantage at block size $\beta$ to be its running time divided by the core-SVP cost, $2^{0.265\beta}$. The theorem then guarantees something only if the loss times the running time is below that cost. The table gives the loss times $Q'$, which counts a pass as one step and the attacker's own time as nothing, and the cost at the block size of the session instance.

In the smaller sets of degree 256 the margins are $2^{24}$ and $2^{16}$. One call of our sampler makes $(2+l^2)n^2$ multiplications, about $2^{24}$ and $2^{25.5}$ in these sets, so they get no concrete guarantee. The other sets have margins of $2^{42}$ or more, which leave room for the work in a pass.

That count assumes that the reduction has a second oracle. With a $2(q_H+E)$-wise independent function in its place and $q_H\le E$, the running time rises to about $E^2=2^{128}$. Then the product exceeds the cost in all four smaller sets, and comes within $2^{10}$ of it in the larger set with $t=4$. The three larger sets with $t=1$ stay well below their costs, the closest at $2^{204}$ against $2^{244}$.

**The statistical terms.** The table's last column is the error $\varepsilon_2$ of Theorem 1. In the smaller sets, the term in $\varepsilon_2$ lies between $2^{-44}$ and $2^{-36.3}$, so at $2^{64}$ halves the bound is never better than that. In the larger sets it is below $2^{-138}$, and the term in $\delta_K$ takes over at $2^{-101.6}$. In every set, the term for oracle queries is about $(q_H+E)2^{-191}$, and the term in $\delta_t$ is below $2^{-204}$. [The output](../../code/commitments/stateless-sums-balance/edge/params.out) lists all the terms.

That leaves the error of the samplers, $`\sqrt{E}\,\delta_I`$. Keeping it under $2^{-40}$ needs $\delta_I\le 2^{-72}$. A pass and step 2 make fewer than $2^{17}$ one-dimensional draws, whose relative errors add, so each draw may be off by $2^{-89}$. Outside mass $\delta_t$, every draw lies within 22 widths of its center. There an error of $\delta$ widths in the center changes the density by a factor of about $e^{\pm 44\delta}$ at most, and a relative error $\delta$ in the width by about $e^{\pm 968\delta}$, counting the normalization. So the samplers need their centers and widths to about 100 bits, where double precision has 53. Holding the term below the $2^{-101.6}$ of the larger sets takes about 160 bits.

**Widths and rounding.** Theorem 1 lets us trade the width $\tau$ of the secrets against the widths $`\gamma_{\pm}`$ of the added noises, and we choose them to make the total noise of Lemma C1 least. We take $m'=\lceil\kappa\log_2q\rceil+\lceil 1024/d\rceil$, and bounds $B_G$ and $B_x$ that keep over half the mass [in simulation](../../code/commitments/stateless-sums-balance/edge/runs.out). The parameter $\gamma$ of Lemma C3 is 2 in the set with $t=4$, and 1 in the others. [The output](../../code/commitments/stateless-sums-balance/edge/params.out) lists $L$, $B_G$, $B_x$ and the rounding steps of each set, with the widths that follow from them.

In the 64-bit sets, $y_i$ is rounded to 16 levels, and a bit is decoded from the mean distance of its copies on the circle.

A long payload is a string of 768 digits modulo 64 in the smaller sets, and of 1,024 digits modulo 87 in the larger. These sets have $L=d$. At degree 256, each coefficient carries one digit. The higher degrees have coefficients to spare, so they spread the digits with a homomorphic code, which tolerates more noise, and Rec decodes to the nearest codeword.

At degree 4,096, a digit modulo 87 multiplies $(1,6,9,28)$, and the result is scaled by $q/87$. At degree 2,048, three digits modulo 64 multiply $(1,0,0,42,48,35,50,23)$, $(0,1,0,3,6,45,18,52)$ and $(0,0,1,12,31,17,57,31)$, and the sum is scaled by $q/64$. [A search](../../code/commitments/stateless-sums-balance/edge/codes.py) finds both codes, and the first is the best of its form. Modulo $q$, their minimum Euclidean distances are $0.345q$ and $0.256q$, against $q/87$ and $q/64$ without a code. We estimate their failure rates by a union bound over the codewords.

### D. Construction 2: one-message balance

An advert now holds an edge key and a lattice commitment to the party's value, its *early commitment*. At the close, the party makes a *fresh commitment* to each of its shares, and proves that the shares add up to what the early commitment holds. Each edge then opens the sum of the fresh commitments of its two ends. Such an opening is over two thousand numbers long, so we begin by stretching the edge.

In this section $d=256$ and $R=\mathbb{Z}[X]/(X^d+1)$, whichever ring Construction 1 uses inside. We write $|u|$ for the Euclidean norm of the coefficients of $u$, and $\mathrm{rms}(u)=|u|/\sqrt{\dim u}$ for their root mean square. The letter $\sigma$ is a width here. There are again a smaller and a larger parameter set, and where we give two values, the first is that of the smaller.

Two error terms recur. As in Theorem 1, we assume that samplers and tests are specified in integer arithmetic. A *draw* is the randomness of one end in D.1, or one attempt of Adv, Step 1 of an answer or one try of its Step 3 in D.2. We assume that the implemented distribution of a draw, with the outcome of its tests, has density within $1\pm\delta_I$ of exact, outside a set of mass $\delta_t$. By Lemma B1(a)–(c), making $n$ draws exact costs $`\varepsilon_{smp}(n)=\sqrt{n}\,\delta_I+n\delta_t`$. And a reduction that runs Construction 1 stops it at the budget of passes, as in Game 0 of the proof of Theorem 1. We pay the probability $`\varepsilon_{stop}`$ of stopping twice, once to add that rule and once to remove it.

Reductions and simulators also need Gaussians $D(S,c)$ with other centers and covariances, all with $S\ge 4I$. To sample one, draw a continuous Gaussian $y$ with center $c$ and covariance $S-2I$, draw coordinate $i$ from $D(2,y_i)$, and accept with probability $`\prod_i\rho_{\sqrt{2}}(\mathbb{Z}-y_i)/\rho_{\sqrt{2}}(\mathbb{Z})`$, as in Lemma C2. The output has exactly the right distribution, and rejection is rare. Each $S$ comes from $g$ or from a few rows of ring elements, so fast transforms make the time quasi-linear in the dimension. Any precision can be had at a polylogarithmic cost.

#### D.1 Longer payloads

The method is that of hybrid encryption. Each end masks its long input with a Module-LWE sample, and sends only the sample's short secret through Construction 1, which we call the *inner edge*. The inner edge reveals the sum of the two secrets. The masks are linear up to noise, so this is enough to unmask the sum of the two inputs. The secure aggregation of [Bell et al.](https://eprint.iacr.org/2022/1461) masks long inputs by Ring-LWE samples in the same way, removes the masks with the summed key, and treats the sum of the errors as a hint.

An input is a string of $N_3$ digits, with $d\mid N_3$. It lies in $`\mathbb{G}_3=\prod_{l\le N_3}\mathbb{Z}_{p_l}`$, where every $p_l\le p_w$, and is encoded as $`\mathrm{enc}_3(r)_l=q_3r_l/p_l`$ for a prime $q_3\equiv\pm 3\pmod 8$. The setup holds a uniform $`A_3\in R_{q_3}^{(N_3/d)\times\kappa_3}`$, and we put $n_3=d\kappa_3$.

End $i$ takes its randomness from $`\mathrm{PRF}(k'_i;\text{parameters},id,\hat{B}_i,\hat{B}_j)`$, under a separate key. It draws $`(z_i,e_i)\gets D_{2\sqrt{2}\eta'}`$ and $`\Delta_i\gets D(2\eta^{\prime 2}I,\mathrm{enc}_3r_i)`$, and forms the *masked input*

```math
\omega_i=A_3z_i+e_i+\Delta_i\bmod q_3.
```

It sends $\omega_i$ without the 5 low bits of each coordinate, together with the message of the inner edge over $`\mathbb{Z}_p^{n_3}`$ on input $z_i\bmod p$. Rec recovers the sum of the secrets modulo $p$, reads it as a short integer vector $Z$, puts each coordinate of $\omega_i$ and $\omega_j$ at the middle of its interval, and rounds $\omega_i+\omega_j-A_3Z$.

**Lemma D1 (a longer edge).** This is an edge over $`\mathbb{G}_3`$, with advantage

```math
\varepsilon'_{edge}\le h\varepsilon_{prf}+2\varepsilon_{stop}+\varepsilon_{cr}+\varepsilon_{smp}(E)+\varepsilon_{edge}+E\cdot\mathrm{MLWE}(\kappa_3,N_3/d,q_3,\sqrt{2}\eta')+2\sqrt{E(n_3+2N_3)}\,e^{-2\pi^2\eta^{\prime 2}}.
```

*Proof.* Make the randomness true and the samplers exact, and abort if two digests collide. Each half then has one inner input, independent of the inner keys, so we may use the inner edge's simulator. A half whose partner is not honest is computed from its input.

On an honest edge, let $i$ be the end whose message is asked for first. Draw both pairs $(z,e)$ at that moment, and put $\Sigma=(z_i,e_i)+(z_j,e_j)$. The inner simulator needs only $\Sigma$, at the second message, and

```math
\omega_j=[A_3\mid I]\Sigma+\Delta_i+\Delta_j-\omega_i.
```

So $(z_i,e_i)$ enters only through the sample $A_3z_i+e_i$ and through $\Sigma$. We view $\Sigma$ as a hint, with matrix $I$ and noise $(z_j,e_j)$. The precision is $2/(8\eta^{\prime 2})=1/(2\eta')^2$, as Lemma B5 needs with $\eta=\eta'$.

The coordinates are independent, so we can pass to convolution form one coordinate at a time. In one dimension, the density of that form against the true distribution is proportional to $`\rho_{\eta'}(\mathbb{Z}-c)`$ for some $c$. By Lemma B2 this is within $1\pm\varepsilon$ of a constant, where $\varepsilon=\theta(\eta')-1\le 2.01e^{-2\pi^2\eta^{\prime 2}}$. Put all edges in convolution form, and apply Lemma B5(b) to them in the order of their first messages. Now the first masked input to be sent is uniform, and independent of its $\Delta$.

The second depends on the inputs only through $\Delta_i+\Delta_j$. As in the last step of the proof of Theorem 1, replace this by $`D(4\eta^{\prime 2}I,\mathrm{enc}_3(r_i+r_j))`$ modulo $q_3$, which drops a factor $`\rho_{\eta'}(\mathbb{Z}-c')`$ in each coordinate.

There are at most $E/2$ honest edges. On each we have changed $n_3+2N_3$ coordinates, each by at most $\varepsilon/2$ in Hellinger distance, which gives the last term. Dropping low bits is a public map, and costs nothing. $\square$

We take $\eta'=1.7$ or 2.2, the modulus $q_3=16381$ or $26597$, and digits with $p_w=74$ or 108. The secret has rank $\kappa_3=3$ or 4 and is sent modulo $p=64$ or 87, so the inner edge has a payload of 4,608 or 6,598 bits.

**Decoding.** For the true sum $Z$, the vector $\omega_i+\omega_j-A_3Z$ is the encoded sum of the inputs plus noise of width $\sigma_3=(20\eta^{\prime 2}+4^5/6)^{1/2}$, which is 15.1 or 16.4. Its difference from the nearest encoding is the *residual*.

The modulus $p$ is tight, so some coefficient of $Z$ wraps around with probability $2^{-9}$ or $2^{-10}$. A coefficient that has wrapped still looks large. So Rec tries unwrapping up to three of the coefficients of size at least 14 or 22, about 2 or 2.5 times the width of $Z$, and keeps the first choice whose residual has root mean square at most $1.15\sigma_3$. There are 36 or 15 such coefficients on average. [We compute](../../code/commitments/stateless-sums-balance/one-message-balance/failures.py) that the true sum is missing from the choices with probability $2^{-33}$, and that it is refused or rounded wrongly with probability below $2^{-63}$.

When both ends are honest and the true sum is among the choices, a wrong one almost never passes. Only completeness depends on this. The two differ by $pu$, where $u\ne 0$ has at most six nonzero coefficients $\pm 1$ and is independent of $A_3$. A nonzero entry of $u$ has norm at most $6^{d/2}$, by the argument of Lemma D2(iii) below. This is less than $q_3^{d/2}$, so the entry is invertible modulo $q_3$ and $pA_3u$ is uniform, by Lemma B3. For the wrong choice to pass, $pA_3u$ must lie within root mean square $1.15\sigma_3+32$ of an encoding shifted by the Gaussian noise, where the 32 covers the dropped bits. The shift is independent of $A_3$, and counting as in Lemma D2(i) bounds the probability by $`\big(p_w\sqrt{2\pi e}\,(1.15\sigma_3+32)/q_3\big)^{N_3}`$. Over all the choices this is below $2^{-240}$.

#### D.2 The scheme

**The value map.** A share has to be uniform if it is to hide the value, yet our commitments bind only short elements of $R$. We get both by working modulo a short polynomial $g$. The quotient $R/g$ is a large prime field, and each of its elements has many short representatives. [Chen, Laine, Player and Xia](https://eprint.iacr.org/2017/809) reduce modulo $X-b$ to encode integers for homomorphic encryption, and credit the idea to Hoffstein and Silverman.

We take $g=11-X+X^{15}$ or $g=17-X+X^2$, and write either as $g=g_0-X+X^a$. Its norm $N_g$ has 885.6 or 1,046.4 bits, and [is prime](../../code/commitments/stateless-sums-balance/one-message-balance/prime.gp). So reduction modulo $g$ is a ring map $`\varphi:R\to R/g=\mathbb{F}_{N_g}`$.

To find a short representative $f_v$ of an integer $v$, we carry, much as in writing $v$ in base $g_0$. Modulo the first $g$, for example, 11 equals $X-X^{15}$, so 25 becomes $3+2X-2X^{15}$. In general, start from the constant $v$. At position $i=0,1,\ldots$, round the coefficient $x_i$ to the nearest multiple $g_0t_i$, and subtract $t_iX^ig$. The result has $\varphi(f_v)=v$.

For every $v$ in range we have *bound (F)*: $|f_v|\le\beta_f$, where we take $\beta_f=65$ or 45. To see this, bound each carry in turn, starting from $|x_0|\le 2^{51}$. We have $`|x_i|\le|t_{i-1}|+|t_{i-a}|`$ and $|t_i|\le\lfloor(|x_i|+h_0)/g_0\rfloor$, where $h_0=(g_0-1)/2$, and coefficient $i$ of $f_v$ is at most $\min(|x_i|,h_0)$ in size. [We compute](../../code/commitments/stateless-sums-balance/one-message-balance/sets.py) that the carries end at position 227 or 27, before any can wrap around, and that $|f_v|$ is at most 64.9 or 41.0.

**Setup.** There are two primes $q_1,q_2\equiv 5\pmod 8$. Early commitments use a uniform matrix $`[b\mid A]\in R_{q_1}^{\mu_1\times(1+l_1)}`$, and fresh ones use a uniform $`[b'\mid A']\in R_{q_2}^{\mu_2\times(1+l_2)}`$. The oracle $H_c$ is uniform on a set $\mathcal{C}$ of short challenges. We specify this set, and all the widths and bounds, after the algorithms.

The digest $pp_s$ covers what an advert depends on: $par$ from C.1, $q_1$, $b$, $A$ and $g$. The digest $pp$ covers $pp_s$, all other parameters, $K$, the network and the protocol version. Edge is the longer edge of D.1. We write $`\lfloor u\rceil_{\Delta}`$ for rounding the representatives of $u$ to multiples of $\Delta$, where $\Delta$ is itself first rounded to an integer.

**The advert.** A party has a nonce that is unique on the chain, which a spend supplies (G.1). For $ctr=1,2,3$ in turn, Adv derives from $\mathrm{PRF}(seed;pp_s,nonce,v,ctr)$ the keys of the edge, a further PRF key $k''$, and $(r,e)\gets D_1$. With $f=f_v$, it commits as

```math
\tilde{C}=bf+Ar+e,\qquad C=\lfloor\tilde{C}\rceil_{2^9}.
```

It keeps the first $ctr$ for which $\mathrm{rms}(\tilde{C}-C)\le 156$, and gives up if there is none. The advert is $cv=(B,C,pf)$, where $B$ is the edge's public key. The early proof $pf$ has the label $(pp_s,\hat{B})$, and shows knowledge of $(v,f,r)$ with

```math
|v|\le 2^{51},\qquad\varphi(f)=v,\qquad|f|\le\beta_f,\qquad\mathrm{rms}(r)\le 2,\qquad\mathrm{rms}(C-bf-Ar)\le 158.
```

An advert is named by its digest $\widehat{cv}=\mathrm{dig}(\hat{B},C)$. A context consists of $pp$, the sorted digests of adverts with distinct $\hat{B}$, and the message $m$.

**The answer.** Party $i$ refuses a context if its $pp$ is not the party's own, if some $\hat{B}$ is repeated, if $k\notin[2,K]$, if $`\widehat{cv}_i`$ is missing, or if an early proof or a digest is wrong. Otherwise Resp takes four steps. Lists follow the order of the context, and $j_0$ is the last partner of $i$.

*Step 1: share and commit.* With randomness $\mathrm{PRF}(k'';ctx)$, split $v_i$ into shares $`v_{ij}`$ that are uniform in $`\mathbb{F}_{N_g}`$. Give each share a short representative $`x_{ij}\in\varphi^{-1}(v_{ij})`$, drawn with mass proportional to $`\rho_{\tau_x}`$. Draw $`o_{ij}=(\varrho_{ij},\epsilon_{ij})\gets D_{\tau'}`$, and commit, dropping $\nu$ low bits:

```math
\tilde{c}_{ij}=b'x_{ij}+[A'\mid I]o_{ij},\qquad c_{ij}=\lfloor\tilde{c}_{ij}\rceil_{2^{\nu}}.
```

*Step 2: feed the openings to the edges.* Let $`m_{ij}`$ be the message of Edge in the session $`id=\mathrm{dig}(ctx,\{\widehat{cv}_i,\widehat{cv}_j\})`$, on input

```math
(\varrho_{ij}\bmod p_w,\quad x_{ij}\bmod p_1,\quad x_{ij}\bmod p_2).
```

The coefficients of $`x_{ij}`$ are too wide for one digit, so they go as two, with coprime moduli $p_1,p_2\le p_w$. These are 73 and 71 in the smaller set, and 107 and 103 in the larger.

*Step 3: prove that the shares add up.* They add up to $v_i$ exactly when, for some $\kappa\in R$,

```math
\sum_jx_{ij}=f+g\kappa.
```

We prove this by Fiat–Shamir with aborts, as in ML-DSA. The equation costs nothing to check: the masks obey it too, and the verifier uses it to derive the response for the last share, which is never sent.

The witness is $`w=(f,r,e,\kappa,(x_{ij})_{j\ne j_0})`$. Its blocks differ in size, so we give them the weights $`(\gamma_f,1,1,\gamma_{\kappa},\gamma_x)`$. The product $`\langle\cdot,\cdot\rangle_{\gamma}`$ adds up the inner products of the blocks, each divided by the square of its weight, and $`|\cdot|_{\gamma}`$ is its norm. The party makes up to 4,096 tries, each with randomness $`\mathrm{PRF}(k'';ctx,\mathrm{dig}((c_{ij})_j),try)`$, and keeps the first that is not rejected.

1. Draw a mask $`y=(y_f,y_r,y_e,y_{\kappa},(y_{x,j})_{j\ne j_0})`$, in which a block of weight $\gamma$ comes from $`D_{\gamma\sigma}`$. Put $`y_{x,j_0}=y_f+gy_{\kappa}-\sum_{j\ne j_0}y_{x,j}`$. For each partner $j$, also draw $`y_{o,j}\gets D_{\sqrt{2}\Gamma\tau'}`$.
2. Put $`W=\lfloor by_f+Ay_r+y_e\rceil_{3\sigma}`$ and $`W_j=\lfloor b'y_{x,j}+[A'\mid I]y_{o,j}\rceil_{3\sigma_o}`$.
3. Take the challenge $`c=H_c(C_i,ctx,(c_{ij})_j,W,(W_j)_j)`$, and the response $z=y+cw$.
4. Reject if $`|cw|_{\gamma}>T`$. Otherwise continue with probability $`\min\big(1,e^{(|cw|_{\gamma}^2-2\langle z,cw\rangle_{\gamma})/2\sigma^2}/M\big)`$. Reject also if one of the verifier's tests (V1) below fails.
5. Put $`z_{o,j}=(z_{\varrho,j},z_{\epsilon,j})=y_{o,j}+c\,o_{ij}`$. Resp never tests these responses. They leak a little about $`o_{ij}`$, and the proof of hiding treats them as hints. This is how [Kim, Lee, Seo and Song](https://eprint.iacr.org/2023/623) prove knowledge of an opening without rejection.

*Step 4: send.* The answer consists of all the $`c_{ij}`$ and $`m_{ij}`$, and the proof $`(W,(W_j)_j,z_f,z_r,z_{\kappa},(z_{x,j})_{j\ne j_0},(z_{\varrho,j})_j)`$. The edge messages $`m_{ij}`$ are not hashed into the challenge, so the verifier can do without them.

**The close.** For each pair, Fin runs Rec to recover $`X_{ij}=x_{ij}+x_{ji}`$ and $`S_{ij}=\varrho_{ij}+\varrho_{ji}`$. A coefficient of $`S_{ij}`$ may have wrapped modulo $p_w$. So Fin tries unwrapping up to two of the coefficients beyond 2.5 times their width $\sqrt{2}\tau'$, and keeps the first choice that passes the test (V3) below. The closing proof holds the fresh commitments, the parties' proofs and the pairs $`(X_{ij},S_{ij})`$.

**The verifier.** Ver reads the closing proof and each party's $`\hat{B}_i`$, $C_i$ and $pf_i$. It checks each early proof under its label, and enforces the layout rule of A.3. That means $2\le k\le K$, one proof per party, one $`c_{ij}`$ per ordered pair and one $`(X_{ij},S_{ij})`$ per unordered pair, all of the right dimensions, with $C_i$ and $`c_{ij}`$ canonical. Each coefficient of a response, of $`X_{ij}`$ and of $`S_{ij}`$ must lie within the Euclidean radius that the bounds below imply for its block.

Ver then rebuilds $ctx$, refusing a repeated $\hat{B}$, and each party's challenge $c$. It derives $`z_{x,j_0}=z_f+gz_{\kappa}-\sum_{j\ne j_0}z_{x,j}`$ over $\mathbb{Z}$, and computes the noise terms that were not sent, as centered residues:

```math
z_e^{*}=W-bz_f-Az_r+cC_i,\qquad z_{\epsilon,j}^{*}=W_j-b'z_{x,j}-A'z_{\varrho,j}+c\,c_{ij},\qquad Y_{ij}=c_{ij}+c_{ji}-b'X_{ij}-A'S_{ij}.
```

Everything must be short. These are the bounds on the root mean squares, which Ver computes exactly.

| Test | Vectors | Bounds, in the same order |
| --- | --- | --- |
| (V1), for each party | $z_f$, $z_r$, $`z_e^{*}`$ | $1.2\gamma_f\sigma$, $1.05\sigma$, $1.05\sigma_e$ |
| (V1), continued | $`z_{\kappa}`$, each $`z_{x,j}`$ with $j\ne j_0$, $`z_{x,j_0}`$ | $`1.2\gamma_{\kappa}\sigma`$, $1.2\gamma_x\sigma$, $1.2w_x$ |
| (V2), for each party and partner | $`z_{\varrho,j}`$, $`z_{\epsilon,j}^{*}`$ | $1.11\sigma_o$, $`1.10\sigma_{\epsilon}`$ |
| (V3), for each pair | $`X_{ij}`$, $`S_{ij}`$, $`Y_{ij}`$ | $1.32\sqrt{2}\tau_x$, $1.11\sqrt{2}\tau'$, $1.10\sigma_Y$ |

Finally, Ver checks that $`|V|<2^{64}`$ and that

```math
\sum_{i<j}\varphi(X_{ij})=V.
```

On the wire, the challenge and about one correction bit per coefficient stand in for $W$ and the $W_j$. Likewise, the closing proof holds only one commitment of each pair in full. The other, $`c_{ji}`$, is a multiple of $2^{\nu}$ close to $`b'X_{ij}+A'S_{ij}-c_{ij}`$, and given that vector it takes about 0.8 correction bits per coefficient. These are shorter encodings of the same data.

**Widths and bounds.** They all follow from $\eta$ in C.5, $\eta'$ in D.1, the dimensions in D.5 and these constants.

| Constant | Meaning | Smaller set | Larger set |
| --- | --- | --- | --- |
| $t_c$ | Nonzero coefficients of a challenge | 24 | 62 |
| $\Gamma$ | Bound on the spectral norm of a challenge | 11.1 | 18.1 |
| $\alpha$ | Width $\sigma$ of the mask, in units of $T$ | 4 | 5.6 |
| $t$ | Tail allowed in the rejection step, in widths | 13.4 | 18.85 |
| $\delta_T$ | Bound on the probability that $`\vert cw\vert_{\gamma}>T`$ | $2^{-140}$ | $2^{-245}$ |

The shares and their randomness have widths $\tau_x=\sqrt{2}\eta'|g|$ and $`\tau'=\sqrt{12}\,\eta`$. For the rejection step, put $T_0=1.15\sqrt{t_c(l_1+\mu_1)d}$, and let $`T=\sqrt{1.31}\,T_0`$ or $`\sqrt{1.3}\,T_0`$. Then $\sigma=\alpha T$, and $M=e^{t/\alpha+1/2\alpha^2}$ is 29.4 in both sets. The weights are

```math
\gamma_f=\frac{3.5\,g_0\Gamma}{T_0\sqrt{0.05}},\qquad\gamma_{\kappa}=\frac{19.2\,\Gamma\tau_x\sqrt{K-1}}{(g_0-2)T_0\sqrt{0.1}},\qquad\gamma_x=\frac{19.2\,\Gamma\tau_x\sqrt{K-2}}{T_0\sqrt{0.15}}.
```

The fractions under the roots share out $T_0^2$ among the blocks. The proofs do not depend on these constants, because the tail test below and the radii of D.3 use the weights as they are. The remaining widths in the verifier's tests are those of the honest vectors, rounding errors included:

```math
\sigma_e^2=1.75\sigma^2+t_c4^9/12,\qquad w_x^2=\sigma^2(\gamma_f^2+|g|^2\gamma_{\kappa}^2+(K-2)\gamma_x^2),
```

```math
\sigma_o^2=\tau^{\prime 2}(2\Gamma^2+t_c),\qquad\sigma_{\epsilon}^2=1.75\sigma_o^2+t_c4^{\nu}/12,\qquad\sigma_Y^2=2(\tau^{\prime 2}+4^{\nu}/12).
```

**Challenges.** Whether $`|cw|_{\gamma}>T`$ depends on the secret, so it must almost never happen. We therefore admit a challenge only if a Chernoff bound, which anyone can evaluate, shows that it almost never does.

Let $\zeta$ run over the $d$ roots of $X^d+1$, and put $`L_{\zeta}=|c(\zeta)|^2`$. The random part of $`|cw|_{\gamma}^2`$ is bounded by a quadratic form, whose eigenvalues are at most those in a list $\Lambda(c)$. For each $\zeta$ the list holds the following, with $1/\gamma_x^2$ read as 0 when $K=2$:

- $`L_{\zeta}`$, repeated $l_1+\mu_1$ times;
- $`\tau_x^2L_{\zeta}/\gamma_x^2`$, repeated $K-2$ times;
- $`\tau_x^2L_{\zeta}\big(1.05(K-1)/(|g(\zeta)|\gamma_{\kappa})^2+1/\gamma_x^2\big)`$, once.

After allowing for $f$, the room left for this form is

```math
T^{\prime 2}=T^2-(\Gamma\beta_f)^2\Big(\frac{1}{\gamma_f^2}+\frac{21}{(\gamma_{\kappa}\min_{\zeta}|g(\zeta)|)^2}\Big).
```

The set $\mathcal{C}$ consists of the ternary $c$ of weight $t_c$ that pass two tests. The *spectral test* is $`\max_{\zeta}L_{\zeta}\le\Gamma^2`$. The *tail test* is

```math
\min_se^{-sT^{\prime 2}}\prod_{\lambda\in\Lambda(c)}(1-2s\lambda)^{-1/2}\le\delta_T/2,
```

where $s$ runs over $`0<s<1/(2\max\Lambda(c))`$. The pass rates in [samples at $K=2$, 5 and 16](../../code/commitments/stateless-sums-balance/one-message-balance/balance.out) put $|\mathcal{C}|$ at about $2^{132.2}$ or more in the smaller set, and $2^{261.4}$ or more in the larger. [Samples at every $K$](../../code/commitments/stateless-sums-balance/one-message-balance/failures.out) up to 16 give about the same, except $2^{126.7}$ at $K=3$ and $2^{131.1}$ at $K=4$ in the smaller set. So rosters of three or four use $K=5$.

#### D.3 Injectivity by counting

A lattice commitment usually binds because a short kernel vector is hard to find. Ours bind because there is none to find. The matrices are tall, so there are far fewer short vectors than possible commitments, and a uniform matrix is unlikely to send any of them to zero.

"Short" has to cover the vectors that the proof of balance will meet, which are built from responses and from differences of challenges. Put $G=2\Gamma$. A difference $\bar{c}\ne 0$ of two challenges has spectral norm at most $G$, and $|\bar{c}|\le 2\sqrt{t_c}$. We need two sets of vectors $(u,s,e)$, with $u\in R$: the set $`\mathcal{B}_1\subset R^{1+l_1+\mu_1}`$ for early commitments, and $`\mathcal{B}_2\subset R^{1+l_2+\mu_2}`$ for fresh ones. Each is given by three *radii*, which bound the root mean squares of the blocks.

| Block | Radius in $`\mathcal{B}_1`$ | Radius in $`\mathcal{B}_2`$ |
| --- | --- | --- |
| $u$ | $G\beta_f/16+2.4\gamma_f\sigma$ | $G(4.8w_x+1.32\sqrt{2}G\tau_x)$ |
| $s$ | $2G+2.1\sigma$ | $1.11G(4\sigma_o+\sqrt{2}G\tau')$ |
| $e$ | $158G+2.1\sigma_e$ | $`1.10G(4\sigma_{\epsilon}+G\sigma_Y)`$ |

**Lemma D2 (counting short vectors).** Let $q\equiv 5\pmod 8$ be prime. Let $\mathcal{B}$ be such a set, whose blocks have radii $Y_1,Y_2,Y_3$ and dimensions $D_1,D_2,D_3$ over $\mathbb{Z}$, with $`16Y_1<q`$. Put $`n(Y,D)=(\sqrt{2\pi e}\,Y\theta(Y))^D`$.

- (i) $|\mathcal{B}|\le\prod_in(Y_i,D_i)$.
- (ii) For a uniform $[b\mid A]$ with $\mu$ rows, every $(u,s,e)\in\mathcal{B}$ with $bu+As+e\equiv 0\pmod q$ has $u=0$, except with probability $q^{-\mu d}\prod_in(Y_i,D_i)+2q^{-\mu d/2}\prod_in(Y_i/\sqrt{q},D_i)$.
- (iii) Every difference $\bar{c}\ne 0$ of two challenges has $\varphi(\bar{c})\ne 0$, and is invertible modulo $q$ if $q>4t_c$.

*Proof.* (i) A point $x\in\mathbb{Z}^D$ with $|x|^2\le Y^2D$ has $e^{D/2}\rho_Y(x)\ge 1$. So there are at most $e^{D/2}\rho_Y(\mathbb{Z})^D$ such points, and $\rho_Y(\mathbb{Z})=\sqrt{2\pi}Y\theta(Y)$ by Lemma B2.

(ii) Write $q=a_0^2+a_1^2$, and put $`\pi_{\pm}=a_0\pm a_1X^{d/2}`$. Then $`q=\pi_{+}\pi_{-}`$ and each factor has norm $q^{d/2}$, so they generate the two primes over $q$ of Lemma B3. Since $`|\pi_{\pm}(\zeta)|^2=q`$ for every $\zeta$, multiplication by $`\pi_{\pm}`$ is $\sqrt{q}$ times an isometry.

Fix a point of $\mathcal{B}$, and let $J$ be the ideal of $R_q$ generated by the entries of $(u,s)$. Then $bu+As$ is uniform on $J^{\mu}$, and there are three cases.

- If $J=R_q$, the point is in the kernel with probability $q^{-\mu d}$. This gives the first term.
- If $`J=(\pi_{\pm})`$, the point can be in the kernel only if all its entries, those of $e$ too, are multiples of $`\pi_{\pm}`$, and then the probability is $q^{-\mu d/2}$. Dividing by $`\pi_{\pm}`$ gives a point within the radii $Y_i/\sqrt{q}$, and counting those gives the second term.
- If $J=0$, then $u\in qR$. But $`|u|\le 16Y_1<q`$, so $u=0$.

(iii) The mean of $|\bar{c}(\zeta)|^2$ over $\zeta$ is $|\bar{c}|^2$. By the inequality of arithmetic and geometric means, $`0<|\mathrm{Norm}(\bar{c})|\le(2\sqrt{t_c})^d`$. This is $2^{843}$ or $2^{1018.1}$, which is less than $N_g$, so $g$ does not divide $\bar{c}$. Nor does $`\pi_{\pm}`$, because its nonzero multiples have length at least $\sqrt{q}>|\bar{c}|$. $\square$

Let $\delta$ bound three quantities: the probability in (ii) for $`\mathcal{B}_1`$ modulo $q_1$, the same for $`\mathcal{B}_2`$ modulo $q_2$, and $`2|\mathcal{C}|^2|\mathcal{B}_1|q_1^{-\mu_1d}`$, which the proof of non-malleability needs. In the smaller and the larger set alike, [we choose the moduli](../../code/commitments/stateless-sums-balance/one-message-balance/sets.py) so that $\delta\le 2^{-149}$ (D.5). The event in (ii) is decided once, when the setup string is honestly drawn, so an attacker gets no further tries at it.

The setup string takes [13 to 546 kB](../../code/commitments/stateless-sums-balance/edge/samples.out) for the sets of C.5, and [165 to 843 kB](../../code/commitments/stateless-sums-balance/one-message-balance/sizes.out) with the matrices of this section. It may be expanded from a seed that is fixed before the game, by a further domain of the random oracle. The proofs of Theorems 1, 2(b) and 2(c) put Module-LWE challenges into the setup, so they then program that domain, while 2(a) needs only that its values are uniform. The seed must not be the attacker's choice. If it can try seeds with $q'$ queries, and the inputs of $H_c$ hold the seed, the term $2\delta$ of Theorem 2(a) becomes $2\delta(q'+1)$, or $16\delta(q'+1)^2$ for quantum queries by Search (D.4). These reach 1 at $2^{148}$ and $2^{72.5}$, below the figures for the larger set. We give no bound on hiding under such a seed.

#### D.4 Security

Balance rests only on the ideal early proof, the random oracle and an honestly drawn setup string. Hiding and non-malleability also need Module-LWE, a PRF and collision resistance. All three hold against quantum attackers.

**Theorem 2 (one-message balance).** Let $pp$ be drawn honestly and once, with the parameters of D.2 and D.5, and take probabilities over this draw too. Let no two requests for honest adverts use the same seed and nonce. Let $Q$ be the number of answers, so that $E\le 2(K-1)Q$, and put

```math
\varepsilon_{fs}=140\,Q(e^{-t^2/2}+3h\delta_T)+2^{15}Q(q_H+2^{12}Q)\,2^{-282},
```

```math
\varepsilon_0=2h\varepsilon_{prf}+2\varepsilon_{stop}+\varepsilon_{cr}+\varepsilon_{zk}+\varepsilon_{smp}(3h+4097Q)+\varepsilon_{fs}+3h\,\mathrm{MLWE}(l_1,\mu_1,q_1,1)+h^22^{-1700}.
```

(a) Against an adversary with unlimited time and $q_H$ quantum queries, balance fails with probability at most

```math
K\varepsilon_{ext}+2\delta+8(q_H+1)^2/|\mathcal{C}|.
```

(b) The advantage against hiding is at most

```math
\varepsilon_0+\varepsilon'_{edge}+E\cdot\mathrm{MLWE}(l_2,\mu_2,q_2,\sqrt{2}\eta)+\sqrt{E}(\varepsilon_o+\varepsilon_X).
```

Here $`\varepsilon_o=\sqrt{l_2+\mu_2}\,\varepsilon_2`$, with $\varepsilon_2$ as in Lemma B5 at dimension $d$ and $`\tau_{*}^2\mu=(2+t_c/\Gamma^2)/6`$. And $`\varepsilon_X=\sum_{u\ne 0}e^{-\pi^2\tau_x^2|u/g|^2}`$, where $u$ runs over $R$.

(c) Non-malleability fails with probability at most

```math
\varepsilon_0+h\delta+8(q_H+1)^2/|\mathcal{C}|.
```

Nor can the adversary attach another edge key to an honest commitment. A valid advert $`(B^{*},C_i,pf^{*})`$ with an honest $C_i$ and $`B^{*}\ne B_i`$ appears with probability at most $`\varepsilon_0+h\delta+\varepsilon_{ext}`$.

Of the parameters, an advert depends only on those under $pp_s$, so one seed gives the same advert under two values of $K$, or under any two digests $pp$ that share a $pp_s$. The theorem is about a single $pp$, and does not cover that case.

**What the bounds come to.** With the sampled size of $\mathcal{C}$, and $`\varepsilon_{ext}`$ counted as zero, the bound on balance reaches 1 at about $2^{64.6}$ quantum queries in the smaller set, and $2^{129}$ in the larger. For classical queries its last term is only $(q_H+K)/|\mathcal{C}|$.

For hiding, take $h=2^{20}$ adverts, $E=2^{64}$ halves and $Q\le E$ answers, with the errors of C.5. Five instances of Module-LWE enter (b). Those modulo $q_2$ and $q_3$ have a loss of $2^{64}$, the one modulo $q_1$ has a loss of $2^{22}$, and the two of the inner edge have the losses of C.5. As there, we take a quantum attacker's advantage at block size $\beta$ to be its running time divided by $2^{0.265\beta}$.

We count the time of a reduction in multiplications. If it has a second oracle, we charge $2^{24}$ for each half and each oracle query. That pays for fewer than $2^{18}$ one-dimensional draws at high precision, and for the ring products by fast transforms. As in C.5, the attacker's own time counts as nothing beyond its queries. A $2(q_H+E)$-wise independent function in place of that oracle multiplies the charge by $q_H+E$. The reductions for the session instance and for $q_1$ also run up to $Q'$ and $3Q'$ real passes of the inner edge, at $t(2+l^2)n^2+2^{24}$ each. A PRF that is secure against superposition queries can take the place of the second oracle too, at twice its advantage for each run of consecutive Module-LWE hybrids, of which there are fewer than $12\lceil\log_2h\rceil+5$.

The table gives what [we compute](../../code/commitments/stateless-sums-balance/one-message-balance/bounds.py), at the worst of $K=2$, 5 and 16. The statistical terms include those of Theorem 1 and Lemma D1. They are taken at $q_H=0$, and each oracle query adds about $2^{-191}$. Sampler error adds about $2^{38}\delta_I$, which is below them if $\delta_I\le 2^{-78}$ in the smaller set and $\delta_I\le 2^{-136}$ in the larger. Each of the last two columns gives the sum of the Module-LWE terms at $q_H=0$, and then the number of queries at which the bound reaches 1. That number leaves out $`\varepsilon_{prf}`$, $`\varepsilon_{cr}`$ and $`\varepsilon_{zk}`$, so it holds only for PRFs, digests and an early proof that withstand as many queries.

| Set | Degree of the inner edge | Statistical terms | With a second oracle | With an independent function |
| --- | --- | --- | --- | --- |
| Smaller | 256 | $2^{-36.1}$ | no guarantee | no guarantee |
| Smaller | 2,048 | $2^{-39.1}$ | $2^{-14.7}$, $2^{78.7}$ | no guarantee |
| Larger | 256 | $2^{-97.5}$ | $2^{-14.2}$, $2^{113.9}$ | no guarantee |
| Larger | 4,096 | $2^{-97.5}$ | $2^{-76.7}$, $2^{140.7}$ | $2^{-12.7}$, $2^{70.3}$ |

So only the larger set with the inner edge of degree 4,096 has a concrete guarantee on both counts. At degree 256 the session instance of the inner edge sets the limit, and at the higher degrees the instances modulo $q_2$ and $q_3$ do.

The table's figures above $2^{84}$ need longer digests than the 256 bits that our sizes count. With $`\varepsilon_{stop}`$ written out, (b) holds $`13h\varepsilon_{prf}+7\varepsilon_{cr}`$. Take keys of 256 bits too, as in our lattice prototypes. If a key search succeeds with probability $8q_H^22^{-256}$ and a collision search with $q_H^32^{-256}$, these terms reach 1 at about $2^{114}$ and $2^{84}$ quantum queries. To last until $2^{140.7}$, seeds and keys need about 310 bits and digests about 430, which adds 22 bytes for each party to what the verifier reads.

The table also depends on the model of the advantage. If the advantage is the square root of time over cost, only the last row keeps a guarantee, and only with a second oracle. Its Module-LWE terms then total $2^{-6.3}$, and the bound reaches 1 at $2^{76.5}$ queries.

Non-malleability needs only the instance modulo $q_1$ and the key instance of the inner edge. At $q_H=0$, their terms total $2^{-34}$ or less in all four rows with a second oracle. With an independent function they total $2^{-50}$ or less in the larger set, and exceed 1 in the smaller.

**Two facts about quantum oracles.** The first says that nothing beats Grover's search by much. The second says that an attacker does not notice when the oracle changes at a point that it could not have guessed. The proofs of (a) and (c) use the first as Kiltz, Lyubashevsky and Schaffner do for the lossy keys of [Abdalla, Fouque, Lyubashevsky and Tibouchi](https://eprint.iacr.org/2013/856). Hop 3 below deals with the rejected tries, where [Devevey et al.](https://eprint.iacr.org/2023/245) and [Barbosa et al.](https://eprint.iacr.org/2023/246) found a gap in earlier proofs.

- *Search* is Lemma 2.1 of [Kiltz, Lyubashevsky and Schaffner](https://eprint.iacr.org/2017/916). If the entries of an oracle are independent bits of mean at most $\lambda$, then $q$ quantum queries find a 1 with probability at most $8\lambda(q+1)^2$.
- *Reprogramming* is Theorem 1 of [Grilo, Hövelmanns, Hülsing and Majenz](https://eprint.iacr.org/2020/1361). Resample a random oracle at $n$ points, each drawn from an adaptively chosen distribution whose largest mass is at most $p$. Then $q$ quantum queries detect the change with advantage at most $n(\sqrt{qp}+qp/2)$, even given the points and side information about them.

*Proof of (a).* The usual argument rewinds a prover to get responses to two challenges. Our commitments bind statistically, so it is enough that two such responses exist.

Call a challenge *answerable* for an input of $H_c$ if some response to it passes (V1) and (V2). This depends only on the input and the setup. *Mark* an input if it has exactly one answerable challenge, and $H_c$ returns that challenge. The marks are independent bits of mean at most $1/|\mathcal{C}|$.

A query to $H_c$ can be simulated with one query to the marks. It xors one of two known strings into its register, according to the mark, and after a change of basis these strings differ in one bit. Now suppose that an accepted closing proof contains an input with only one answerable challenge. That input is marked, and a reduction with unlimited time can recognize it and output it. By Search, this costs the last term.

Otherwise, each party $i$ has responses to two different challenges. Write bars for their differences, and assume the conclusion of Lemma D2(ii) for both matrices, at a cost of $2\delta$. Subtracting the two definitions of $`z_e^{*}`$ gives

```math
b\bar{z}_f+A\bar{z}_r+\bar{z}_e^{*}=\bar{c}_iC_i.
```

The early proof yields an opening $C_i=bf+Ar+e'$. So $`\bar{c}_i(f,r,e')-(\bar{z}_f,\bar{z}_r,\bar{z}_e^{*})`$ is a kernel vector in $`\mathcal{B}_1`$, and therefore $`\bar{z}_f=\bar{c}_if`$ in $R$. Write $`z_{x,ij}`$ for the response $`z_{x,j}`$ of party $i$. The definition of $`z_{x,j_0}`$, with $\varphi(g)=0$, now gives

```math
\sum_j\varphi(\bar{z}_{x,ij})/\varphi(\bar{c}_i)=v_i,
```

where Lemma D2(iii) allows the division. These quotients play the part of the shares of $i$, and it remains to show that the edges add them correctly.

Put $`\bar{z}_{ij}=(\bar{z}_{x,ij},\bar{z}_{\varrho,ij},\bar{z}_{\epsilon,ij}^{*})`$. As before, $`[b'\mid A'\mid I]\,\bar{z}_{ij}=\bar{c}_ic_{ij}`$, while the same matrix sends $`(X_{ij},S_{ij},Y_{ij})`$ to $`c_{ij}+c_{ji}`$. So

```math
\bar{c}_i\bar{c}_j(X_{ij},S_{ij},Y_{ij})-\bar{c}_j\bar{z}_{ij}-\bar{c}_i\bar{z}_{ji}
```

is a kernel vector. It lies in $`\mathcal{B}_2`$, because $\gamma_x\sigma\le w_x$, so its first block is zero. Hence

```math
\varphi(X_{ij})=\varphi(\bar{z}_{x,ij})/\varphi(\bar{c}_i)+\varphi(\bar{z}_{x,ji})/\varphi(\bar{c}_j).
```

By the layout rule, Ver sums exactly these tested $`X_{ij}`$. Summing over the pairs gives $V\equiv\sum v_i\pmod{N_g}$, and since $`|V-\sum v_i|<N_g`$, the two are equal. $\square$

*Proof of (b) and (c), common part.* Five game hops, of total cost $\varepsilon_0$, take the opening of the early commitment out of the honest proofs, and then make that commitment uniform.

*Hop 1 (true randomness).* Make all the randomness of Adv and Resp true and their samplers exact. Abort if two digests collide, and answer a repeated query with the stored answer. Then simulate the early proofs. By bound (F) of D.2, their statements are true unless $\mathrm{rms}(r)$ or $\mathrm{rms}(e)$ exceeds 2. That has probability below $2^{-1750}$ per draw, because the moment bound in the proof of Lemma B2(b), at $\beta=3/8$, gives $e^{-0.806y}$ in dimension $y\ge 1536$.

*Hop 2 (fresh challenges).* Resample $H_c$ at the input of every try. Given $(y_f,y_r)$, each coefficient of $W$ takes any one value with probability at most 0.87. So Reprogramming applies with $p\le 0.87^{\mu_1d}\le 2^{-565}$, at $n\le 2^{12}Q$ points.

*Hop 3 (rejected tries).* Stop programming the oracle at the rejected tries, one at a time. Given $c$, a try is accepted with probability at most $1/M$. So given $c$, its rejection and everything else, its input takes any one value with probability at most $2p$, and that input is used nowhere else.

Let $\Pi$ be the projector on this input, and let $\psi_l$ be the adversary's state at query $l$ of the unprogrammed run. Changing the oracle there moves the final state by at most $2\sum_l\Vert\Pi\psi_l\Vert$, whose mean is at most $2q_H\sqrt{2p}$. Hops 2 and 3 together cost the second term of $`\varepsilon_{fs}`$.

*Hop 4 (public tries).* Replace each try by a *public* one. It draws a uniform $c$, draws $z$ from the distribution $P$ of the mask $y$, and continues with probability $1/M$. It forms each $`z_{o,j}=y_{o,j}+c\,o_{ij}`$ as Resp does. It then sets

```math
W=\lfloor bz_f+Az_r+z_e-c\tilde{C}\rceil_{3\sigma},\qquad W_j=\lfloor b'z_{x,j}+[A'\mid I]z_{o,j}-c\tilde{c}_{ij}\rceil_{3\sigma_o},
```

and tests (V1). These two identities also hold in a real try. There, if $`|cw|_{\gamma}\le T`$, the response $z$ survives with mass $\min(P(z-cw),P(z)/M)$, and the minimum is $P(z)/M$ unless $`-\langle z,cw\rangle_{\gamma}>t\sigma T`$. So we can couple the two tries to agree unless the public one continues and one of two events occurs: $`-\langle z,cw\rangle_{\gamma}>t\sigma T`$, or $`|cw|_{\gamma}>T`$. Outside the second event, the first has probability at most $e^{-t^2/2}$, by the subgaussian tail of $z$.

For the second, we use

```math
|c\kappa|^2\le 1.05\,\Big|c\sum_jx_{ij}/g\Big|^2+21\,|cf/g|^2.
```

So the event implies that a quadratic form in $r$, $e$ and the $`x_{ij}/\tau_x`$, with eigenvalues dominated by $\Lambda(c)$, exceeds $T^{\prime 2}$. By Lemma B2 these coordinates are 1-subgaussian, up to a total factor of 2 for the cosets on which the $`x_{ij}`$ lie. So by the tail test, the Chernoff bound is at most $\delta_T$ for each $c\in\mathcal{C}$.

The challenge and the shares are fresh, but the adversary chooses which advert answers, and so which $(r,e)$ is used. Fix $c$, and the $s$ that attains the minimum in the tail test. Given $(r,e)$, the Chernoff bound is $e^{s(|cr|^2+|ce|^2)}$ times a factor that serves every $k\le K$ and every $v$. Whichever advert is chosen, this is at most the sum of the bounds for all $3h$ draws of $(r,e)$. Each draw is independent of $c$, so the sum has mean at most $3h\delta_T$. On average at most $`4096/M<140`$ public tries continue for each answer, which gives the first term of $`\varepsilon_{fs}`$.

*Hop 5 (uniform commitments).* Now $(r,e)$ occurs only in $\tilde{C}$, so by Module-LWE we can make all $3h$ values of $\tilde{C}$ uniform. One that Adv keeps is then uniform on a set of density at least $1/2$. The honest $C_i$ are distinct, except with the probability in the last term of $\varepsilon_0$.

*Proof of (b).* What remains is to show that the two fresh commitments on an honest pair reveal only the sum of their shares.

Each half has one input to Edge, independent of the edge keys, so we may use the simulator of Lemma D1. On a pair of honest members it needs only the residues of $`(X_{ij},S_{ij})`$, at the second answer. A corrupt member may copy an honest key $B_j$. But that excludes $`\widehat{cv}_j`$ from the context, so a half addressed to the copy stays a first message, which is simulated from nothing.

When a context is first touched, run the public tries of all its honest members, and leave the programming of the oracle until each one answers. To accept or reject, a public try reads only $\tilde{C}$. So the accepted challenge $c_i$ of each party is independent of every $`o_{ij}`$ and $`y_{o,j}`$.

Take an honest pair, and let $i$ be the member that answers first. Draw the openings and masks of both members on this pair at that moment, and put $`o=o_{ij}`$ and $`\Sigma=o+o_{ji}`$. Write $y_o$ and $z_o$ for the mask and response of $i$ on this pair, and $`y'_o`$ and $`z'_o`$ for those of $j$. Since

```math
\tilde{c}_{ji}=b'X_{ij}+[A'\mid I]\Sigma-\tilde{c}_{ij},
```

the view depends on $o$ only through the sample $[A'\mid I]o$ and three hints with independent noises:

```math
\Sigma=o+o_{ji},\qquad z_o=c_io+y_o,\qquad z'_o-c_j\Sigma=-c_jo+y'_o.
```

The precision is at most $(1+1+\frac{1}{2}+\frac{1}{2})/\tau^{\prime 2}=1/\tau_0^2$, and its diagonal is $(2+t_c/\Gamma^2)/\tau^{\prime 2}$. Given the hints, the $l_2+\mu_2$ ring entries of $o$ are independent. Putting all of them in convolution form, on all pairs, costs at most $\sqrt{E}\varepsilon_o$ by Lemmas B5(a) and B1. Lemma B5(b), in the order of these first answers, then makes each $`\tilde{c}_{ij}`$ uniform.

So the first commitment sent on a pair is uniform, the second needs only $`X_{ij}`$, and $`x_{ij}`$ and $`x_{ji}`$ occur nowhere else. On $`\varphi^{-1}(v_{ij}+v_{ji})`$, the sum $`X_{ij}`$ has mass proportional to $`\rho_{\sqrt{2}\tau_x}(X_{ij})`$ times the mass of a coset of $gR$ under $`\rho_{\tau_x/\sqrt{2}}`$. Lemma B2, in the basis $g,gX,\ldots,gX^{d-1}$, puts this second factor within $1\pm\varepsilon_X$ of a constant, so we may drop it.

The game now uses only the shares for corrupt partners and, at the later answer of each honest pair, $`v_{ij}+v_{ji}`$. The induction of Lemma A1, in $`\mathbb{F}_{N_g}`$, simulates these from the honest sum. $\square$

*Proof of (c).* A uniform commitment has no short opening, even after it is multiplied by a difference of challenges. So a forger can answer at most one challenge in its name.

After hop 5, run Edge and draw the $`x_{ij}`$ and $`o_{ij}`$ honestly. Let $\bar{c}$ be 1 or a nonzero difference of two challenges, which leaves at most $|\mathcal{C}|^2$ choices, and take a point of $`\mathcal{B}_1`$. Since $\bar{c}$ is invertible modulo $q_1$, the probability that $`\bar{c}\tilde{C}_i`$ is the image of this point under $[b\mid A\mid I]$ is at most $2q_1^{-\mu_1d}$. So except with probability $h\delta$, there is no such pair for any honest $i$.

Responses to two challenges, on an input that contains $C_i$, would give such a pair, because

```math
\bar{c}\tilde{C}_i=b\bar{z}_f+A\bar{z}_r+\bar{z}_e^{*}+\bar{c}(\tilde{C}_i-C_i)
```

and $`\mathrm{rms}(\tilde{C}_i-C_i)\le 156\le 158`$. An accepted proof for $C_i$, on a context that $i$ has not answered, has an input at which $H_c$ was not programmed. That input is therefore marked, and Search gives the bound.

For the last claim, $`\hat{B}^{*}\ne\hat{B}_i`$ and the honest commitments are distinct, so no simulated early proof has this label and this $C_i$. Extraction then gives $`\tilde{C}_i=bf+Ar+e''`$ with $\mathrm{rms}(e'')\le 314$. So $`\tilde{C}_i`$ is itself the image of a point of $`\mathcal{B}_1`$, which is the case $\bar{c}=1$. $\square$

#### D.5 Sizes and failures

With two parties, an answer takes 76 kB in the larger set with the inner edge of degree 4,096, the choice that Theorem 2(b) covers on both counts of D.4. The other three choices take 42 to 109 kB. Most of an answer is the message of the inner edge, which the verifier never reads. Answers grow linearly with the number of parties, and the closing proof grows quadratically.

The table is in kB and leaves out the early proofs. [We compute it](../../code/commitments/stateless-sums-balance/one-message-balance/sizes.py) with Gaussian vectors and correction bits counted at their entropy, and with the inner edges of C.5. Each column uses the parameters for $K=k$, a choice that is visible on chain. A party that makes its advert before it knows $k$ is covered by parts (b) and (c) of Theorem 2 only if all closes use one $K$. That costs little. At $K=16$ and the higher degrees, an answer takes 42.1 or 76.7 kB for $k=2$ and 159 or 293 kB for $k=5$, and the verifier reads 32.6 or 48.5 kB and 197 or 292 kB.

| Set | Item | $k=2$ | $k=5$ | $k=16$ |
| --- | --- | --- | --- | --- |
| Smaller | Answer, inner edge of degree 256 | 69.2 | 268 | 996 |
| Smaller | Answer, inner edge of degree 2,048 | 41.9 | 158 | 587 |
| Smaller | Closing proof | 21.5 | 168 | 1,896 |
| Smaller | All that the verifier reads | 32.4 | 196 | 1,982 |
| Larger | Answer, inner edge of degree 256 | 109 | 423 | 1,588 |
| Larger | Answer, inner edge of degree 4,096 | 75.8 | 290 | 1,087 |
| Larger | Closing proof | 30.8 | 240 | 2,803 |
| Larger | All that the verifier reads | 47.4 | 282 | 2,936 |

An advert is the edge's key together with $C$, and $C$ takes 5.4 or 8.3 kB. In the smaller set the advert comes to 202 kB at degree 256 and 20.8 kB at degree 2,048. In the larger it comes to 336 kB at degree 256 and 40.1 kB at degree 4,096.

**The early proof.** A party also receives and checks $k-1$ early proofs, and the verifier all $k$. The early proof has to open $C$ inside a circuit. We count the AND gates for a proof whose verifier draws challenges once the witness is committed. It checks 6 or 11 random combinations of the equations modulo $q_1$, for an error below $2^{-128}$ or $2^{-256}$. With 5 bits for a coefficient of $f$ or $r$, and 10 for one of $C-bf-Ar$, the witness has 37,120 or 52,480 bits. In each combination a bit adds a public constant to a sum, at one gate for each 1 in the constant. That makes 2.7 or 7.3 million gates, and the norms and the value map add 0.3 or 0.5 million. A BLAKE3 call has 10,416 gates, so [the opening costs](../../code/commitments/stateless-sums-balance/one-message-balance/sizes.out) about as much as 290 or 740 calls.

**The lattice instances.** Besides those of the inner edge, there are three instances of Module-LWE, with the same targets for the block size as in C.5, 624 and 863.

| Set | Instance | Rank | Rows | Modulus | Bits dropped | Width | Block size |
| --- | --- | --- | --- | --- | --- | --- | --- |
| Smaller | Early commitment $(l_1,\mu_1,q_1)$ | 6 | 11 | 20,675,789 | 9 | 1 | 632 |
| Smaller | Fresh commitment $(l_2,\mu_2,q_2)$, $K=2$ | 7 | 10 | 1,445,667,989 | 6 | 2.14 | 640 |
| Smaller | The same, $K=5$ | 7 | 10 | 1,602,825,517 | 6 | 2.14 | 636 |
| Smaller | The same, $K=16$ | 7 | 10 | 1,819,898,669 | 6 | 2.14 | 631 |
| Smaller | Masked input $(\kappa_3,N_3/d,q_3)$ | 3 | $l_2+2$ | 16,381 | 5 | 2.40 | 636 |
| Larger | Early commitment | 8 | 16 | 37,657,973 | 9 | 1 | 871 |
| Larger | Fresh commitment, $K=2$ | 9 | 14 | 3,939,101,461 | 6 | 3.11 | 867 |
| Larger | The same, $K=5$ | 9 | 14 | 4,253,383,733 | 6 | 3.11 | 863 |
| Larger | The same, $K=16$ | 10 | 13 | 24,674,950,477 | 6 | 3.11 | 891 |
| Larger | Masked input | 4 | $l_2+2$ | 26,597 | 5 | 3.11 | 895 |

The widths are those of the instances in Lemma D1 and Theorem 2. The block size for the masked input is taken at the largest $l_2$ of its set. [The script](../../code/commitments/stateless-sums-balance/one-message-balance/sets.py) that computes the block sizes also picks $q_1$ and $q_2$. Each is the least prime congruent to 5 modulo 8 at which $\delta\le 2^{-149}$, with $|\mathcal{C}|$ bounded by the number of all ternary elements of weight $t_c$, and each meets the hypothesis $`16Y_1<q`$ of Lemma D2. The ranks, rows and dropped bits of the two commitments are those for which, at the target block size, the verifier reads least, by [a search](../../code/commitments/stateless-sums-balance/one-message-balance/search.py).

**Failures.** An honest pair fails to close if the inner edge decodes wrongly (C.5), if one of the two searches for wrapped coefficients misses, or if (V2) or (V3) refuses honest vectors. [We estimate](../../code/commitments/stateless-sums-balance/one-message-balance/failures.py) the tests on norms by treating the terms of the noise as independent and Gaussian. The search in Fin misses with probability about $2^{-31}$, and (V2) and (V3) each fail with probability below $2^{-32}$. In all, a pair fails with probability just under $2^{-29}$, and a session of 16 parties just under $2^{-22}$. Answers are deterministic, so a retry needs a new context.

A Chernoff bound puts the probability that Adv gives up below $2^{-96}$ when $\tilde{C}$ is uniform, and honest values of $\tilde{C}$ mimic uniform ones by Module-LWE. (V1) rejects an honest response in about 0.3% of tries or fewer, which keeps the probability that Resp gives up below $2^{-200}$.

A dishonest party can also make our close fail without being blamed. It waits for its partner's answer, reads $`\varrho_{ij}`$ from the edge, and uses the same vector as its own. Both proofs verify, but $`S_{ij}`$ is now too long and (V3) fails, with nothing to show which of the two copied the other.

### E. Locks and their neighbors

Construction 1 uses lattices, but what does a one-message sum need in general? It needs a lock (A.2), and a lock is enough if its Open is an ordinary circuit that we can garble. That step cannot be black-box.

IBE gives a lock, NIKE gives a lock, and a lock gives CCA2 encryption. None of these three implications has a black-box converse, although for IBE we show this only for reductions with a fixed polynomial loss, and for the other two only with a uniform setup string.

This section is asymptotic, and its honest parties are classical. Items 1 to 6 and 8 to 11 of Theorem 3 hold with every advantage and failure rate taken against quantum adversaries, including those of the PRFs and other symmetric primitives. Their reductions run the adversary once, on classical calls, and guess one of polynomially many cases, so the [one-run lift](../../12-quantum-proofs.md#the-one-run-lift) applies. Where a primitive has an oracle, they pass the adversary's queries on unread, and add those of the honest work that they do themselves. Items 7 and 12 to 14 are for classical adversaries.

We fix five conventions.

- Two honest keys or adverts coincide with negligible probability, and all bounds omit that event. The group $\mathbb{G}$ has at least two elements.
- The failure rate $`\delta_{sum}`$ of a sum is read as in A.2. It bounds the probability that, in the real game of A.1, Fin errs on some context of honest keys that all its members answer. For the sum of Lemma A1 it exceeds that of the edge by at most $`h\varepsilon_{prf}`$.
- The *completeness error* $\gamma$ of a balance scheme bounds the probability that Ver rejects an honest run at $V=\sum v_i$, for any values in range, $k$ and $m$ that are fixed in advance.
- Failure rates and completeness errors are negligible.
- Labels, session names and identities have prefix-free encodings, like identifiers, and so do the tuples that we use in these roles.

#### E.1 Reductions

Items 1 and 2 of the theorem relate sums and locks, items 3 to 8 place locks among familiar primitives, and items 9 to 11 concern balance schemes. Items 12 to 14, the separations, follow in E.3.

Each primitive's advantage carries its name: $`\varepsilon_{sum}`$, $`\varepsilon_{ibe}`$, $`\varepsilon_{nike}`$ and $`\varepsilon_{cpa}`$, with $`\varepsilon_{gc}`$ for garbled circuits, $`\varepsilon_{ots}`$ for a strong one-time signature, and $`\varepsilon_{bind}`$ and $`\varepsilon_{hide}`$ for a commitment. The advantage in a distinguishing game is the gap. As in A.2, $\delta$ is the failure rate of a lock.

**Theorem 3 (reductions).** The following hold. Items 2, 8 and 10 use the code of a primitive, and the others are black-box.

1. A sum over $\mathbb{G}$ gives a lock for sequences of elements of $\mathbb{G}$ of any fixed length, with $`\varepsilon_{lock}\le 2\varepsilon_{sum}`$ and $`\delta\le\delta_{sum}`$.
2. Take a lock whose Open is a circuit with no oracle, whose messages can hold an element of $\mathbb{G}$ or a wire label, and whose releases and seals have public lengths, $\ell$ bits for a seal. With a PRF and a garbling scheme it gives an edge over $\mathbb{G}$, of advantage at most $`h\varepsilon_{prf}+E((\ell+1)\varepsilon_{lock}+\varepsilon_{gc}+\delta)`$ and failure rate at most $`h\varepsilon_{prf}+\delta`$. By Lemma A1 it then gives a sum.
3. Adaptively secure IBE and a PRF give a lock, with $`\varepsilon_{lock}\le h(\varepsilon_{ibe}+2\varepsilon_{prf})`$. So do a PRF and NIKE that is statically secure against dishonest keys (Definition 16 of [Chotard et al.](https://eprint.iacr.org/2020/197)), with $`\varepsilon_{lock}\le 2\varepsilon_{nike}+2h^2\varepsilon_{prf}`$. Both locks have $\delta=0$ if the primitive is perfectly correct.
4. A lock and a strong one-time signature give CCA2 encryption, of advantage at most $`\varepsilon_{lock}+2\varepsilon_{ots}`$ and decryption error at most $\delta$.
5. Given a PRF and a CPA symmetric cipher, locks are equivalent, with polynomial loss, to the *all-or-nothing encapsulation* of Chotard et al., in which the messages of a group open once every member has sent one under the same label. The game is their symmetric one (Definition 4), with repeated messages and adaptive corruption, in which a challenged sender is never corrupted. A lock gives encapsulation for groups of every size, and encapsulation for groups of any one size $k\ge 2$ gives a lock.
6. Given a PRF, IBE is equivalent to locks that stay secure when the adversary names the sealer of its challenge at the start, and gets that party's secret key. This is the analogue of Remark 21 in the Crypto 2020 version of Chotard et al.
7. No fully black-box construction with a fixed polynomial loss, as the proof defines it, gives IBE from a lock. This rests on Theorem 7.2 of [Zhandry](https://eprint.iacr.org/2022/226), that [Shoup](https://doi.org/10.1007/3-540-69053-0_18)'s generic group with random labels admits no IBE.
8. Let bounds $Q\ge 1$ on the number of answers by each party and $K$ on the size of a context be fixed before key generation. A collision-resistant hash, a PRF, a garbling scheme and CPA encryption whose decryption uses no oracle give sums within these bounds. Conversely, such sums give CPA encryption.
9. A one-message balance scheme gives CPA encryption of any set $M$ of polynomially many values in range. A public key is one advert, and a ciphertext is one advert and one answer. The advantage is at most that against left-or-right hiding at $Q=1$. The decryption error is at most $\gamma$ plus twice the advantage against balance.
10. Take a sum over $`\mathbb{Z}_N`$ with $N>2^{52}K$ that is correct for every setup string and all randomness, a commitment, a PRF, and a second ideal proof made at the close, with errors $`\varepsilon'_{zk}`$ and $`\varepsilon'_{ext}`$ as in A.3. Let the commitment and the sum's Gen and Resp use no oracle, and let both proofs be perfectly complete. These give a one-message scheme with $\gamma=0$. Balance fails with probability at most $`K(\varepsilon_{ext}+\varepsilon'_{ext})+\varepsilon_{bind}`$, and the advantage against hiding is at most $`h\varepsilon_{prf}+\varepsilon_{zk}+\varepsilon'_{zk}+\varepsilon_{sum}+h\varepsilon_{hide}`$.
11. A balance scheme that is non-malleable with $Q$ answers gives an existentially unforgeable $Q$-time signature, with the same advantage and with error $\gamma$. Its key is one advert.

For classical adversaries, the PRFs, symmetric ciphers, garbling schemes and one-time signatures here are no extra assumption. They follow from one-way functions, and so from CPA encryption. Sums, locks, IBE, NIKE and all-or-nothing encapsulation each give that directly: the sender makes a fresh key, as in the proof of item 4. The collision resistance in item 8 is an assumption of its own.

*Proof of 1.* To seal, input the message, and to release, input zero. For the sealer $j$ and the releaser $i$, let $ctx$ list the two keys in increasing order under the label $(id,pk_j)$, and put

```math
\mathrm{Seal}=(ctx,\mathrm{Resp}(sk_j,ctx,\mu)),\qquad\mathrm{Rel}=\mathrm{Resp}(sk_i,ctx,0),\qquad\mathrm{Open}=\mathrm{Fin}.
```

The label names the sealer, so each party has one input per context. The context of the challenge is never completed, so the simulator receives the same inputs whichever message is sealed, and the two ideal games are the same. If a seal fails to open, Fin errs on its context. A longer message takes one context for each component $t$, under the label $(id,t,pk_j)$. All the contexts of the challenge stay incomplete, so both bounds stand, for a sum that is asked that many more queries. $\square$

*Proof of 2.* It is enough to reveal the sum of two random pads $p_i$ and $p_j$, because the ends can then send the *offsets* $r_i-p_i$ and $r_j-p_j$. End $i$ seals its pad. If $j$ published the release, everyone would learn $p_i$ itself. So $j$ hides the release inside a garbled circuit, which opens the seal and adds $p_j$.

To evaluate that circuit we need the wire labels for the bits of the seal, which $j$ has not seen. The lock delivers them, in the other direction: $j$ seals both labels of every wire, and $i$ releases just those that spell its own seal.

In detail, take a garbling scheme that is projective, correct for all randomness and prv.sim-secure, in the terms of [Bellare, Hoang and Rogaway](https://eprint.iacr.org/2012/265). Its simulator gets the circuit and the output. The circuit is public: it maps $(ct,\kappa,p)$ to $\mathrm{Open}(ct,\kappa)+p$, reading as 0 any result of Open that is not in $\mathbb{G}$. Order the keys as strings, so that $`pk_i<pk_j`$. Each end takes its randomness from $\mathrm{PRF}(k;pk',id)$, where $k$ is its own PRF key and $pk'$ is its partner's public key.

- End $i$ draws $p_i\in\mathbb{G}$ and sets $ct=\mathrm{Seal}(sk_i,pk_j,(id,0),p_i)$. It sends $ct$, the releases $\mathrm{Rel}(sk_i,pk_j,(id,t,ct_t))$ for its bits $ct_t$ with $1\le t\le\ell$, and $r_i-p_i$.
- End $j$ draws $p_j$, sets $\kappa=\mathrm{Rel}(sk_j,pk_i,(id,0))$, and garbles the circuit, with labels $`lab_{t,b}`$ on the wires of $ct$. It sends the garbled circuit, the labels that spell $\kappa$ and $p_j$, $`\mathrm{Seal}(sk_j,pk_i,(id,t,b),lab_{t,b})`$ for all $t$ and both bits $b$, and $r_j-p_j$.

Rec opens the labels, evaluates the circuit to get $T=p_i+p_j$, and adds both offsets. It errs only if some seal between honest parties fails to open. With true randomness in place of the PRFs, that has probability at most $\delta$.

The edge's simulator holds all the honest keys, and computes a half with a corrupt partner from its input. Make the randomness true, and treat the honest edges in order of first touch. At first touch, draw only $p_i$, $p_j$ and $ct$, which do not depend on the inputs. Rel is called only when its party answers. Each edge takes three steps, in which zero is a fixed message of the lock.

1. Seal zero in place of each unused label $`lab_{t,1-ct_t}`$. End $i$ has only one $ct$ for $(pk_j,id)$, so it never releases $(id,t,1-ct_t)$. This costs $`\ell\varepsilon_{lock}`$.
2. Simulate the garbled circuit and the labels in use from the circuit's output. The input $(ct,\kappa,p_j)$ is fixed before the garbling, so selective security is enough. Then replace that output by $T$, which it equals unless $ct$ fails to open. This costs $`\varepsilon_{gc}+\delta`$.
3. Now $\kappa$ is unused, so seal zero in $ct$. This costs $`\varepsilon_{lock}`$.

Each reduction to the lock runs everything else through its oracles. At the end, $T$ and $p_i$ are independent and uniform, and $p_i$ occurs only in the offsets. So the first offset is uniform, and the second is $r_i+r_j-T$ minus the first. $\square$

*Proof of 3.* From IBE, let each party's $pk$ be a master public key. Seal encrypts under $pk_i$ to the identity $(pk_j,id)$, and Rel extracts the key of that identity, with randomness from a PRF. The reduction guesses $i$, and the identity of the challenge is never extracted. Chotard et al. build their encapsulation from IBE in this way (their Section 4). They encrypt under each member's key in turn, with the group and the label as the identity, and each member sends the extracted key with its message.

From NIKE with shared key $`K_{ij}`$, a string that serves as a PRF key, put $`\mathrm{Rel}=\mathrm{PRF}(K_{ij};pk_i,id)`$ and $\mathrm{Seal}=\mu\oplus\mathrm{Rel}$. The NIKE game allows any number of adaptive queries under one hidden bit, so the reduction asks it to test every honest pair, and to reveal every pair with a foreign key. Then it guesses the pair of the challenge. Only the challenge seal uses the input $(pk_i,id)$, since the opposite direction uses $pk_j$. $\square$

*Proof of 4.* We follow the way in which [Freire, Hofheinz, Kiltz and Paterson](https://eprint.iacr.org/2012/732) get CCA2 encryption from NIKE. The public key is $pk_i$. The sender makes a fresh one-time key $vk$ and a fresh lock key $pk_j$, and sends $(vk,pk_j,c,s)$, where $c=\mathrm{Seal}(sk_j,pk_i,vk,\mu)$ and $s$ is a signature on $(pk_j,c)$. Decryption checks $s$ and that $pk_j\ne pk_i$, and then opens $c$ with $\mathrm{Rel}(sk_i,pk_j,vk)$.

A valid decryption query with the challenge's $vk$ is a forgery. Any other takes one call of Rel that the lock's game allows. $\square$

*Proof of 5.* Write $\mathrm{Enc}(sk_j,(x,U,l))$ for an encapsulation of $x$ to the group $U$ under the label $l$. Given Enc, we proceed as in item 1, with $`U=\{pk_i,pk_j\}`$ and $l=(id,pk_j)$. A seal is the encapsulation of $\mu$ by $j$, and a release is the encapsulation of 0 by $i$, with randomness from a PRF. The releaser of the challenge stays silent on $(U,l)$, so the challenge is admissible. If groups must have $k>2$ members, fill $U$ with $k-2$ dummies, whose keys are made from randomness in the setup string. Open speaks for them, the game counts them as dishonest, and Seal and Rel refuse them as partners.

Conversely, given a lock, let Enc refuse if $j\notin U$. Otherwise it picks a key share $s_i$ for each $`i\in U\setminus\{j\}`$, and encrypts $x$ under $\bigoplus_is_i$ with a CPA symmetric scheme. For each such $i$ it also outputs $\mathrm{Seal}(sk_j,pk_i,(U,l),s_i)$ and $\mathrm{Rel}(sk_j,pk_i,(U,l))$. Both $s_i$ and the randomness of its seal come from $\mathrm{PRF}(k_j;pk_i,U,l)$, so repeated messages reuse one seal. If the lock's messages are shorter than a key, each piece of $s_i$ has its own identifier $(U,l,t)$, seal and release.

In an admissible challenge on $(j,U,l)$, the sender $j$ is never corrupted, and some honest $i\ne j$ in $U$ is never corrupted and stays silent on $(U,l)$. So $s_i$ stays sealed, and it hides $x$. We take hybrids over the triples $(j,U,l)$, and split each gap by the pair of $j$ and the least such $i$, at a polynomial loss. The reduction for one pair replaces the PRFs of $i$ and $j$ by random functions. It holds all the other keys, so it can answer corruptions. $\square$

*Proof of 6.* The lock that item 3 makes from IBE never uses the sealer's secret in a seal, and its reduction holds every key but that of $i$. Conversely, make a sealer's key pair $`(pk^{*},sk^{*})`$, and publish $`(pk_i,pk^{*},sk^{*})`$ as the master public key. Extract with $`\mathrm{Rel}(sk_i,pk^{*},id)`$, and encrypt with $`\mathrm{Seal}(sk^{*},pk_i,id,\mu)`$. The IBE game is then the lock's game with two honest keys. $\square$

*Proof of 7.* The generic group has a NIKE, namely Diffie–Hellman, and so it has a lock. Take Shoup's generic group of prime order $p$ between $2^{\lambda}$ and $2^{\lambda+1}$, with random labels of $3\lambda$ bits. For parties with secrets $x$ and $y$, let $`K_{ij}`$ be the first $\lambda$ bits of the label of $g^{xy}$. A foreign key that is not a valid label gives the key 0.

Treat the secrets as formal variables. A string that the group has not returned in full is a valid label with probability $O(2^{-2\lambda})$, even if its first $\lambda$ bits are known. So except with negligible probability, every element that the adversary holds has an exponent that is affine in the variables. A revealed key then comes from a secret times an affine form, which equals $xy$ only for the pair itself. The usual Schwartz–Zippel argument shows that the keys of honest pairs look uniform.

For a $\lambda$-bit $K$, the first $2\lambda$ bits of the label of $g^K$ look uniform to an adversary that neither queries $g^K$ nor guesses the other $\lambda$ bits. This is a length-doubling generator, and the tree of [Goldreich, Goldwasser and Micali](https://doi.org/10.1145/6490.6503) turns it into a PRF. So item 3 gives a lock with $\delta=0$, whose gap is negligible on average over the labels $L$, for every adversary with polynomially many queries. The same holds for the absolute value of the gap. An adversary can play a copy of the game by itself and use the result to orient its answer, which gives the mean of the squared gap.

By a *fixed polynomial loss* we mean the following. At parameter $\lambda$ the construction uses the lock at that parameter, and its error is below a fixed negligible function if the lock never fails. For some constant $c$ and every target $\varepsilon_0$, the reduction makes $(\lambda/\varepsilon_0)^c$ calls, and turns each adversary of advantage at least $\varepsilon_0$ into one of advantage at least $(\varepsilon_0/\lambda)^c$. Such a construction gives a correct IBE scheme in the generic group. By Zhandry's theorem, some adversary with polynomially many queries has an inverse polynomial advantage $\varepsilon$ against it on average over $L$, for infinitely many $\lambda$. Its advantage is at least $\varepsilon/2$ on a fraction $\varepsilon/2$ of the $L$. The reduction with that target then breaks the lock on the same fraction, which is a contradiction. $\square$

*Proof of 8.* We build a lock that is secure in the game of A.2 with at most $t$ releases by each party, after the key-insulated encryption of [Dodis, Katz, Xu and Yung](https://eprint.iacr.org/2002/077). A party publishes a hash key and a list of $u$ encryption keys. The hash of $(pk_j,id)$ under the releaser's hash key has $2\lambda$ bits, and selects a subset of the releaser's list. Seal encrypts xor-shares of $\mu$ under the keys of that subset, and Rel outputs their secret keys. Open decrypts and adds the shares.

The subsets are *cover-free*: none lies in the union of $t$ others. Lemma E1 below gives such a family with $u$ polynomial, in which all the subsets have the same size $p\ge 2$. After $t$ releases with no collision of the hash, some key of the challenge's subset is therefore still unreleased. Splitting by the releaser and by the least such key gives $`\varepsilon_{lock}\le h(u\varepsilon_{cpa}+\varepsilon_{cr})`$. Each share is uniform and encrypted afresh. So if decryption errs with probability $\delta'$ over the key, a uniform message and the randomness, a union over $q$ seals and $hu$ keys gives $\delta\le qhu\delta'$.

The proof of item 2 goes through with one lock for the pads and another for the labels. Take two such locks, both of which read the partner's whole public key as $pk_j$. One has $t=Q(K-1)$ and serves the identifiers $(id,0)$, which fixes $\ell$. The other has $t=Q(K-1)\ell$ and serves the labels. The hybrids of item 2 release only when a party answers, so they respect both bounds. The converse is items 1 and 4 without the signature and the decryption queries. $\square$

Item 8 shows only that such sums exist. Take $Q=1$, $K=2$ and $\lambda=128$, with the CPA scheme inside ML-KEM-768, whose keys and ciphertexts have [1,184 and 1,088 bytes](../../conventions.md#standard-sets). The first list has $p=257$, so it holds $257^2$ keys in 78 MB, and $\ell=257\cdot 8\cdot 1088$. The second holds more than $(255\ell)^2$ keys, which is over $10^{20}$ bytes.

*Proof of 9.* The sender hides the message as its value, and the receiver finds it by finishing the close. Let the public key be $cv_1=\mathrm{Adv}(0)$. A ciphertext is $cv_2=\mathrm{Adv}(\mu)$ together with its answer $y_2$, on the roster of $cv_1$ and $cv_2$ and a fixed $m$.

Decryption computes the other answer and the closing proof, and outputs the first $V\in M$ that verifies. If $\mu$ and some $V\ne\mu$ both verify, one of them differs from the extracted sum, and a guess of which one breaks balance. In the CPA game party 1 never answers, so the hiding game admits the values $(0,\mu_0)$ against $(0,\mu_1)$. Here we use that honest adverts are requested adaptively. $\square$

*Proof of 10.* Let $cv=(pk,\mathrm{Com}(v))$, with an early proof of an opening in range. The answer is $y=\mathrm{Resp}(sk,(\text{keys},ctx),v)$, with a proof that $y$ is correct, whose witness is the randomness of Gen and the opening. The prover's randomness comes from a PRF on $ctx$, under a key outside the witness. The closing proof is the list of answers. Resp and Ver refuse a repeated $pk$, and Resp refuses a roster without its own $cv$. Ver checks the proofs, that $`|V|<N/2`$, and that Fin returns $V$ modulo $N$. An honest run passes, since $`|\sum v_i|\le 2^{51}K<N/2`$.

For balance, extract all the witnesses. The commitment binds, so the early and late values agree. The sum is correct for all randomness, so $\sum v_i\equiv V\pmod N$, and $`|\sum v_i-V|<2^{51}K+N/2<N`$.

For hiding, make the provers' randomness true, simulate the proofs, then simulate the sum, and then commit to zero. A foreign advert that carries an honest $pk_j$ yields a context that $j$ refuses, so the sum's simulator needs no input there. Elsewhere its input is the honest sum, which the game allows. $\square$

Item 10 does not apply to Construction 1, which uses an oracle and is not perfectly correct. That is why Construction 2 checks the recovered sums instead.

*Proof of 11.* Let the verification key be $cv=\mathrm{Adv}(0)$. To sign $m$, make a fresh partner $cv'=\mathrm{Adv}(0)$, run the close for both parties, and output $cv'$ with the closing proof. The verifier runs Ver on the roster of $cv$ and $cv'$, at $V=0$. The reduction plays the partners, and asks for one answer per signature. A forgery makes Ver accept on a context that holds a new $m$, and the signer has answered no such context. $\square$

The cover-free family for item 8 is the classical one of [Kautz and Singleton](https://doi.org/10.1109/tit.1964.1053689) (1964) and of [Erdős, Frankl and Füredi](https://doi.org/10.1007/bf02772959) (1985).

**Lemma E1 (an explicit cover-free family).** Let $t,\lambda\ge 1$ be integers. There are an integer $u\le 16t^2\lambda^2$ and subsets $S_x$ of a set of $u$ elements, one for each $`x\in\{0,1\}^{2\lambda}`$, such that $`S_{x_0}\nsubseteq S_{x_1}\cup\ldots\cup S_{x_t}`$ whenever $`x_0\notin\{x_1,\ldots,x_t\}`$. The set $S_x$ can be computed from $x$ deterministically, in time $\mathrm{poly}(t,\lambda)$.

*Proof.* Let $p$ be the least prime above $t(2\lambda-1)$, so that $`p<4t\lambda`$ by Bertrand's postulate. Read the bits of $x$ as the coefficients of a polynomial over $`\mathbb{F}_p`$, and let $`S_x\subseteq\mathbb{F}_p^2`$ be its graph. The graphs for two different $x$ share at most $2\lambda-1$ points, so $t$ others cannot cover the $p$ points of $`S_{x_0}`$. $\square$

#### E.2 Tools for the separations

Three separations remain. Used as black boxes, sums do not give NIKE, locks do not give sums, and encryption does not give locks. For each, we build an oracle that supplies the first primitive in an ideal form. We then show that an attacker, Eve, with free computation and polynomially many queries, defeats every candidate for the second.

All three attacks rest on the fact that Alice and Bob cannot agree on a key from a random oracle alone. Eve asks every query that they are likely to have made, and after that their views are nearly independent. Our oracles do more than a random oracle, since they can also decrypt. But a decryption returns only what some party put in, so it can be answered from that party's records. The lemmas below use this to take decryption out of a protocol.

**The oracles.** Each oracle has three parts.

- The *product part* gives independent uniform answers. Apart from a plain random oracle $R$, they are three times as long as the query: $l$ bits go to $3l$. A string is *valid* if it is such an answer. A party's *table* lists its queries to this part, with their answers.
- The *structured part* is computed from the product part, and tests or inverts it. If a string has several preimages, it takes the first. A query here is *positive* if the oracle does not reject it.
- A PSPACE oracle gives Eve her computing power.

Some queries carry a circuit, which may itself have oracle gates, as in the separation of [Garg, Mahmoody and Mohammed](https://eprint.iacr.org/2017/943). Its wires are explicit, so the inputs of those gates have total length below the circuit's size $s$. By induction a query of $s$ bits causes at most $s$ nested queries, and all the nested work is at most $s^2$.

For each oracle we will put the parties' algorithms in a normal form, and $z$ is the total bit length of their queries in that form. The setup string is uniform and public, $n\le z$ is the security parameter, and $\varepsilon$ is the error that Eve allows herself.

**Short and long strings.** Each attack fixes a threshold $l_0$. Eve begins by asking the product part on every query of at most $l_0$ bits. We treat the answers as public constants, and the other answers stay independent. A string of at most $3l_0$ bits is *short*, and anyone can invert it from these constants.

A longer string is *long*. Fix any set of answers of the product part. A string of $3l$ bits then has a preimage outside that set with probability at most $2^l2^{-3l}=2^{-2l}$. This bounds two events: that a party submits a valid string which no query of its run has returned, and that an answer has a second preimage. In each attack the parties' algorithms, with all the copies that we run, handle $O(z^2/\varepsilon)$ long strings. So with $2^{l_0}=O(zn^{5/2}/\varepsilon^2)$ these *guessing terms* total less than $\varepsilon^3n^{-5}$, and we leave them out below. Eve's first $O(2^{l_0})$ queries are fewer than her others.

**The attack on a random oracle.** Let Alice and Bob make $n_A$ and $n_B$ queries to an oracle with independent answers. Write $X$ and $Y$ for their views, $\mathcal{Q}(X)$ and $\mathcal{Q}(Y)$ for the points that they query, and $\mathcal{E}$ for the points that Eve queries. The event Good says that she has found every point that they share, $\mathcal{Q}(X)\cap\mathcal{Q}(Y)\subseteq\mathcal{E}$. We use two results of [Barak and Mahmoody](https://eprint.iacr.org/2008/032), whose Definition 2.2 covers such oracles.

- (BM1) If Alice and Bob agree with probability $\alpha$, Eve finds Bob's output with probability $\alpha-\delta$ in $400n_An_B/\delta^2$ queries (their Theorem 3.1). Her algorithm has a parameter $`\varepsilon'<1/10`$. Good fails with probability at most $3\varepsilon'$, and she exceeds $n_An_B/\varepsilon^{\prime 2}$ queries with probability at most $10\varepsilon'$ (Lemmas 3.5 and 3.6).
- (BM2) Suppose that the distribution of $(X,Y)$ is a product distribution conditioned on Good. Suppose also that under it each point outside $\mathcal{E}$ is queried by Alice with probability below $\varepsilon'/n_B$, and by Bob with probability below $\varepsilon'/n_A$. Then $(X,Y)$ is $2\varepsilon'$-close to a product distribution (Lemma 3.11, Remark 3.13 and Corollary 3.14).

**Removing the structured part.** Suppose that Alice wants to decrypt something from Bob's first message. Bob made it, so he could tell her the answer, if only he knew what she would ask. He cannot publish his whole table, which holds his secrets. Instead he runs many *virtual* copies of Alice in his head, and publishes the answers that they needed. This tells Eve nothing, since she could have run the copies herself. And the real Alice rarely needs anything more.

**Lemma E2 (virtual runs).** Suppose that Alice's run depends on Bob only through his first message $m_B$, which he makes alone. Fix the oracle, Bob's view when he sends $m_B$, and $a$ events that these determine. Take $N$ fresh virtual runs of Alice on $m_B$. The probability that Alice triggers an event that none of them triggers is at most $a/(eN)$.

*Proof.* The $N+1$ runs are independent and identically distributed. So an event of probability $p$ contributes $p(1-p)^N\le pe^{-pN}\le 1/(eN)$. $\square$

Call Bob's table when he sends $m_B$ his *first table*. Suppose that every positive structured query of Alice either can be answered from her own table, or triggers one of the $a$ events. Suppose also that each event has an *entry*, a string with three properties. Bob can compute it from his first table, it can be read off any positive query that triggers the event, and it lets Alice answer every such query. We can then *compile* the protocol as follows.

Bob runs the virtual Alices, answering their structured queries from tables. He appends to $m_B$ the list $L_B$ of the entries of the events that they trigger. Alice answers each structured query of her own from her table, or failing that from $L_B$, or failing that negatively. The same is done with the roles exchanged.

The compiled protocol uses only the product part, so BM1 applies to it. To attack the original protocol, Eve samples the lists herself, from the first messages and the real oracle. The joint distribution of the oracle, messages, lists and outputs differs between the two by at most $2a/(eN)$.

**Running a public algorithm.** In a sum, Fin runs after both parties have spoken, and it too makes structured queries. We will let Alice and Bob keep talking in order to answer them. Their views stay nearly independent, as long as Eve keeps asking the likely points.

**Lemma E3 (public continuation).** Run BM1 with parameter $d_0$ on views of $z'$ points each. Then let the public state $w$ grow in steps. A step adds public queries, public randomness, or a message computed from $(w,X)$ or from $(w,Y)$ without queries. After each step, a *learner* asks every point that lies in $\mathcal{Q}(X)\cup\mathcal{Q}(Y)$ with probability at least $\eta$ given $w$, and adds it to $w$, until no such point is left.

The learner asks at most $2z'/\eta$ points in expectation. After each step, the distribution of $(X,Y)$ given $w$ is $\theta(w)$-close to the product of its marginals, and $\Pr[\neg\mathrm{Good}\mid w]\le\theta(w)$, where

```math
\mathbb{E}\theta\le 18d_0+12z'\eta.
```

*Proof.* With conditional probability at least $\eta$, each point asked is a new member of a set of size at most $2z'$. This gives the count.

Good persists as $\mathcal{E}$ grows. On Good, the sets $\mathcal{E}$, $\mathcal{Q}(X)\setminus\mathcal{E}$ and $\mathcal{Q}(Y)\setminus\mathcal{E}$ are disjoint. The weight of $(X,Y,w)$ is then the product of the weights of the randomness, the weights of the answers on these three sets, and two indicators, which say that $w$ is consistent with $X$ and with $Y$. So given $w$ it factors, as BM2 requires.

Let $g=\Pr[\neg\mathrm{Good}\mid w]$. If $g\le 1/2$, every point outside $\mathcal{E}$ has probability below $2\eta$ given Good. By BM2, the distribution is then within $4z'\eta+g$ of some product, and so within three times that of the product of its marginals. Put $\theta=12z'\eta+6g$, which exceeds 1 if $g>1/2$. By BM1, $\mathbb{E}g\le 3d_0$. $\square$

**Fixing one oracle.** So far Eve succeeds on average over the oracle, but a separation needs one oracle under which she defeats every scheme. She gets there by rehearsing. She tests her strategy by playing all the roles herself. If it does badly, she adds everything that she saw to a table $\mathcal{T}$ of known answers, and tries a strategy suited to that table.

**Lemma E4 (one oracle).** Let $D\in[-1,1]$ be a statistic of a game that Eve can play alone, and let $D_O(S)$ be its mean under oracle $O$ and strategy $S$. Suppose that each table $\mathcal{T}$ that her rehearsals produce has, outside probability $\varepsilon n^{-5}$, a strategy $`S_{\mathcal{T}}`$ whose number of queries is independent of $|\mathcal{T}|$ and for which

```math
\mathbb{E}_{O\mid\mathcal{T}}D_O(S_{\mathcal{T}})\le\varepsilon\le 1/3.
```

Suppose also that the structured queries of one game, nested ones included, hold so few long strings that their number times $2^{-2l_0}$ is at most $\varepsilon^3n^{-5}$. Then for almost every $O$, every uniform scheme and almost all $n$, a polynomially bounded Eve achieves $D_O\le 5\varepsilon+n^{-2}$.

*Proof.* Markov's inequality on $1+D_O$ gives $\Pr[D_O\le 3\varepsilon]\ge 2\varepsilon/(1+3\varepsilon)\ge\varepsilon$.

The table $\mathcal{T}$ starts with the short queries. In one rehearsal, Eve plays $O(\log(n/\varepsilon)/\varepsilon^2)$ games. She answers the structured queries of each game herself, from $\mathcal{T}$ and from all the tables of that game. If the average of $D$ is at most $4\varepsilon$, the rehearsal passes and she keeps $`S_{\mathcal{T}}`$. Otherwise she adds the tables to $\mathcal{T}$ and repeats. Her view fixes only points of the product part, so $O$ given her view is $O$ given $\mathcal{T}$.

One of her answers is wrong only if a long string has a preimage outside the tables. On average over $O$ given $\mathcal{T}$, a game goes wrong in this way with probability at most $\varepsilon^3n^{-5}$. By Markov's inequality, that probability is at most $\varepsilon/4$ for the fixed $O$, outside probability $4\varepsilon^2n^{-5}$. Her answers then shift the mean of $D$ by at most $\varepsilon/2$.

By Hoeffding's bound at deviation $\varepsilon/2$, a rehearsal passes with probability at least $\varepsilon/2$, and outside these errors a pass implies $D_O\le 5\varepsilon$. So $O(\log n/\varepsilon)$ rehearsals fail to find such a strategy with probability $O(n^{-4})$. Markov's inequality, the Borel–Cantelli lemma and a union over the countably many schemes finish the proof. $\square$

For the attacks below, we take $D$ to be the indicator that Eve errs, minus the indicator that the scheme does. They meet the lemma's hypotheses. Given $\mathcal{T}$, the product part still has independent answers, and $\mathcal{T}$ joins only Eve's table. Honest runs are independent of $\mathcal{T}$ given $O$. So by Markov's inequality over $\mathcal{T}$, their guessing terms stay below $\varepsilon^2$ outside probability $\varepsilon n^{-5}$. Eve's own structured queries come from runs of the parties' algorithms, which the count of long strings covers.

The security of the primitives that an oracle supplies also passes to almost every $O$. Our simulators query the oracle and do not program it, so an adversary can play both of two games by itself. As in item 7, this bounds the mean of the squared gap over $O$, and Markov's inequality and Borel–Cantelli do the rest.

#### E.3 Separations

These results are asymptotic, and all parties in them are classical. We state the bounds on average over the oracle, and a term $O(\varepsilon)$ in a proof becomes $\varepsilon$ by rescaling. For one fixed oracle, Lemma E4 multiplies the counts by $O(\log^2(n/\varepsilon)/\varepsilon^3)$, and replaces $\varepsilon$ by $5\varepsilon+n^{-2}$ in Eve's probability of success.

**Theorem 3 (continued).**

12. *Black-box sums do not give NIKE.* There is an oracle that supplies one-message sums, and hence locks, and one-message balance schemes with left-or-right hiding. Relative to it, if two parties agree on a key in one flow with probability $\alpha$, Eve finds the key with probability $\alpha-\varepsilon$ in $O(z^4/\varepsilon^4)$ queries. So no relativizing reduction builds NIKE with a uniform setup from these primitives.
13. *Black-box locks do not give sums.* There is an oracle that supplies ideal proofs and locks, and hence CCA2 encryption. Relative to it, take any one-message sum or balance scheme for two parties, each with a uniform bit. Let $\gamma'$ be the failure rate of the sum, or $\gamma$ plus twice the advantage against balance. A passive Eve finds Alice's bit with probability $1-\gamma'-\varepsilon$ in $O(z^8/\varepsilon^6)$ queries. Hiding, even with one answer per party, would allow only $3/4$ plus its advantage. So item 2 cannot be made black-box.
14. *Black-box encryption does not give locks.* There is an oracle that supplies CCA2 encryption, length-expanding trapdoor functions and ideal proofs. Relative to it, take any lock with failure rate $\delta$ whose Gen asks the oracle for $z_g$ key pairs. After $Q=O(z_g/\varepsilon)$ releases to keys of her own, Eve recovers a uniform message from its seal with probability $1-\delta-\varepsilon$ in $O(z^6/\varepsilon^6)$ queries. This does not cover trapdoor permutations.

*Proof of 12.* The oracle is a trusted party that computes any function of committed inputs, once all their owners have consented. But in a single flow, neither party has seen the other's commitment when it speaks. So they cannot both consent to a computation that mixes their secrets.

*The oracle.* A context is $ctx=(cv_1,\ldots,cv_k,f,m)$, where $f$ is a circuit. The product part consists of a commitment $\mathrm{adv}(x)$, a consent $\mathrm{resp}(x,ctx)$ and a random oracle $R$. Write $x_i$ for the preimage of $cv_i$ under adv. The structured part has two tests: $\mathrm{val}(cv)$, that a commitment is valid, and $\mathrm{chk}(ctx,i,y)$, that $y=\mathrm{resp}(x_i,ctx)$. It also has

```math
\mathrm{fin}(ctx,y_1,\ldots,y_k)=f^O(x_1,\ldots,x_k)\quad\text{if every }cv_i\text{ is valid and }\mathrm{resp}(x_i,ctx)=y_i\text{ for all }i,
```

and otherwise fin returns $\bot$.

*What it supplies.* For a balance scheme, take $x=(\rho,v)$ of a fixed length, and let Resp fix $f$ as the sum with range checks. The closing proof is $\sigma=(y_i)$. Ver builds $ctx$ itself, with that $f$, and compares the answer of fin with $V$. A party's value is extracted from its table. For a sum, take $x=\rho$ and $f=\sum_iR(\rho_i,cv_1,\ldots,cv_k,m)$, where these answers of $R$ are uniform in $\mathbb{G}$, and let party $i$ also send an *offset*, its input minus its term of $f$.

An adversary whose queries total $q$ bits causes at most $q$ nested queries. Until one of these names an honest $\rho$ outside an honest $f$, the honest commitments, consents and offsets are fresh uniform strings. A positive query to fin with honest members needs all their answers on that $ctx$. So it runs the honest $f$, and returns a function of the view and the honest sum. This gives left-or-right hiding for the balance scheme. For the sum, the simulator runs honest keys on the input zero, and gives the honest sum to the last one that answers. An honest consent is harder to guess than $\rho$, and an honest commitment has a second preimage with probability at most $2^{-2|x|}$. So the error is $O(qh2^{-|\rho|})$.

For balance, count nested queries in the table of the party that causes them. The extractor can rerun those that matter. A circuit that queries $\mathrm{adv}(x)$ has at least $|x|$ wires, so the consents on its context have at least $3|x|$ bits. Unless one is guessed, they come from queries to resp, which name the circuit's inputs. Balance then fails only if a commitment in the roster is valid but not in the table, or has a second preimage. An honest run of either scheme fails only in the second way. A string of $3|x|$ bits does either with probability at most $2^{-2|x|}$, so these errors are $O((q+h+k)2^{-2|x|})$.

*The attack.* In the normal form, a party queries $\mathrm{adv}(x)$ before $\mathrm{resp}(x,\cdot)$. Before a query to chk or fin, it asks for $\mathrm{resp}(x_i,ctx)$ for every short $cv_i$ that is valid. Also, a party that has queried resp on $ctx$, and holds all the $x_i$, asks for all the $\mathrm{resp}(x_i,ctx)$ and runs $f$ itself. By induction over the queries, every point that is touched, nested or not, then lies in some table.

Before the flow, a positive query to fin has all its $y_i$ in the table of the party that makes it, so that party can run $f$. After the flow, a positive query by Alice to val or chk concerns either her table or a commitment or consent in Bob's first table. That gives $2z$ events, with entries $cv$ and $(ctx,cv_i,y)$. In a positive query to fin, either all the $y_i$ are hers or some $y_i$ is Bob's. In the second case Bob wrote $ctx$ before the flow, so he holds all the $x_i$, and the query is the one string that he has already evaluated. That gives $z$ more events, whose entries are those queries with their answers.

Compile with $N=5z/\varepsilon$. The distribution moves by at most $`6z/(eN)<0.45\varepsilon`$, which we charge once to the agreement and once to Eve's success. Now apply BM1, with $\delta=\varepsilon/20$ and $n_A,n_B=O(z^2/\varepsilon)$. $\square$

*Proof of 13.* The oracle seals messages. Every seal is made by one party alone, so whenever Fin opens one, that party could have announced its contents instead. The whole sum then becomes a public conversation over a random oracle, which leaves the two views independent. But if two bits are independent and their xor is known, both are known.

*The oracle.* A seal carries a public description $pub=(\mathrm{Cre},\mathrm{Chk},st)$. Here $st$ is a statement, and Cre and Chk are circuits with oracle gates: the creator of the seal must satisfy Cre, and its opener must satisfy Chk. The product part consists of $R$ and $\mathrm{seal}(pub,M,u,s)$, for a message $M$, the creator's witness $u$ and randomness $s$. The structured part is

```math
\mathrm{open}(pub,c,wit)=M\quad\text{if }c=\mathrm{seal}(pub,M,u,s)\text{ and }\mathrm{Cre}(st,M,u)=1=\mathrm{Chk}(st,wit),
```

and otherwise open returns $\bot$.

*What it supplies.* A proof of $st$ with witness $u$ is a seal that anyone can open, with $\mathrm{Chk}=1$. For zero knowledge, the setup holds an $l$-bit string, and Cre also accepts any $t$ of $2l$ bits for which $R(t)$ begins with that string. The simulator makes the string from such a $t$. Other witnesses are extracted from the prover's table.

For a lock, put $pk=R(sk)$, with $l$ bits each. A release is the proof of $st=(pk_i,pk_j,id)$ in which Cre tests $R(u)=pk_i$, with randomness $s=R(sk_i,st)$. The lock's seal has $\mathrm{Cre}=1$ and $l$ bits of randomness, and its Chk verifies that proof. Opening never returns $u$ or $s$. So a valid proof of the challenge statement needs a query that names a preimage of $pk_i$ outside the honest Cre, and the advantage is $O(q^2h2^{-l})$. The sealer's secret key is unused in a seal, so by item 6 the oracle even supplies IBE.

*The attack.* Let the inputs $v_A$ and $v_B$ be uniform bits. Then a public algorithm $J$ outputs $v_A\oplus v_B$, except with probability $\gamma'$. For a sum, the bits are encoded as 0 and some $g\ne 0$, and $J$ tests whether Fin returns $g$. For a balance scheme, $J$ runs Fin and then Ver at $V=1$. If Ver accepts there and at the true sum too, balance is broken as in item 9. We count the queries of $J$ in $z$.

In the normal form, whoever makes a seal runs Cre, and whoever opens one runs Chk. Alice depends on Bob only through his key or advert. When she opens a long string $c$ successfully, it is in her table or in Bob's first table. That gives $z$ events, with entries $(pub,c,M)$. Compile with $N=O(z/\varepsilon)$, so that the views have $z'=O(z^2/\varepsilon)$ points. Run BM1, and then run $J$ in public as in Lemma E3, with $d_0=z'\eta=\Theta(\varepsilon^2/z^2)$.

Suppose that $J$ asks to open $c$, and its witness satisfies Chk. We answer from the lists if we can. If $c$ is the answer at a point of $\mathcal{E}$, we run Cre in public, and treat its queries like those of $J$. Otherwise, let $p_A$ and $p_B$ be the probabilities, given $w$, that $c$ is in the table of $X$ and in that of $Y$. It cannot be in both without violating Good, so $p_Ap_B\le 2\theta$. The likelier party, which is a function of $w$, sends the answer from its table. It errs with probability at most $\min(p_A,p_B)\le\sqrt{2\theta}$. The description $pub$ holds both Cre and Chk, so there are at most $z$ such queries, nested ones included. By Jensen's inequality these errors total at most $z\sqrt{2\mathbb{E}\theta}=O(\varepsilon)$.

If there is no error, Eve obtains the same $w$ from the real oracle, without any help from the parties. At the end, $w$ contains the output of $J$. Eve samples a view $Y'$ from the distribution of $Y$ given $w$, and outputs $J\oplus v(Y')$, where $v(Y')$ is Bob's bit in that view. The pair $(X,Y')$ is $\theta$-close to $(X,Y)$, so this is Alice's bit except with probability $\gamma'+O(\varepsilon)$. BM1 takes $z^{\prime 2}/d_0^2=O(z^8/\varepsilon^6)$ queries. That dominates the learner, which we cut off by Markov's inequality.

For the bound of $3/4$, note that $v_A\ne v_B$ half of the time. The inputs $(0,1)$ and $(1,0)$ have the same sum, so hiding leaves Eve to guess in that case. $\square$

This argument stops at any public step whose answer needs both views, and each of our one-message sums has such a step: the garbled decryption of item 2, the query to fin in item 12, and the algebra of Rec in Construction 1.

*Proof of 14.* Let Alice be the party that releases, and Bob the one that seals. Her public key holds only $z_g$ encryption keys. Eve trains herself by collecting releases and watching which secret keys Open uses. After about $z_g/\varepsilon$ releases, one more is unlikely to bring a key that she has not seen, and she can make up the rest of it.

*The oracle.* Start from the oracle of item 13, and allow only $\mathrm{Chk}=1$, which leaves just the proofs. Add key generation $\mathrm{kg}(sk)$ and encryption $e(pk,x)$ to the product part. Add decryption to the structured part, with $d(sk,c)=x$ if $c=e(\mathrm{kg}(sk),x)$.

*What it supplies.* Let $sk$ have $l$ bits. On $l$-bit inputs, $e(pk,\cdot)$ is a trapdoor function with inverse $d(sk,\cdot)$. To encrypt $\mu$, apply $e(pk,\cdot)$ to $(\mu,r)$, with $r$ uniform of $l$ bits. A decryption query can be answered from the adversary's table, or else rejected. The challenge is a fresh uniform string until some query names $r$ or a preimage of $pk$. So both primitives are secure up to $O(q2^{-l})$, against queries that total $q$ bits.

*Training.* In the normal form, a party queries $\mathrm{kg}(sk)$ before $d(sk,\cdot)$, and whoever queries seal runs Cre. The number $z_g$ counts the queries of Gen to kg in that form. A session has a fresh, honestly made sender's key, a uniform identifier of a fixed length and a uniform message. Eve plays the sender in $Q$ sessions, gets Alice's releases, and runs Open. Her keys differ from Bob's, so the lock's game allows these releases.

We read all this as a protocol between two parties, in which the challenge identifier $id$ is public randomness. The view $X$ holds Alice's Gen and the training sessions, with the queries of Open made public, and these form her first flow. It then holds a release $\kappa=\mathrm{Rel}(sk_A,pk_B,id)$, which is never published. The view $Y$ holds Bob's Gen and then his seal $c$ of the message $\mu$. Compile and learn as in item 13. The events concern the tables of the two runs of Gen, and a string $c'=e(\mathrm{kg}(sk),x)$ there has the entry $(sk,c',x)$. A virtual Alice runs only Gen and Rel. So $z'=O(z^2/\varepsilon)$ again.

*A made-up Alice.* Eve samples a view $X'$ of Alice given $w$, and tries the release $\kappa'$ that it holds on $c$. To analyze this, draw $X$, $X'$ and $Y$ independently given $w$, along with a fresh oracle $F$. Let $P$ be $F$ overwritten by the answers in $\mathcal{E}$, $Y$ and $X$, and let $P'$ be the same with $X'$ in place of $X$. Both $(X,Y,P)$ and $(X',Y,P')$ are $O(\theta)$-close to a real run, and $(X',Y,P')$ is independent of $X$. So

```math
\mathrm{Open}^{P'}(c,\kappa')=\mu
```

except with probability $\delta+O(\theta+\varepsilon)$. Eve has $P$, and must simulate this run of Open under $P'$. She sets a threshold $\tau=\varepsilon/z$, and answers each query by the first rule that applies.

1. She answers a product query from $X'$ if she can, and otherwise asks $P$. This is wrong only on $\mathcal{Q}(X)\setminus\mathcal{E}$, which by independence the run meets with probability at most $z\eta$.
2. She answers a query to $d$ or open on a string $c'$ from the table of $X'$, from $\mathcal{E}$ or from the run's own table, if $c'$ is there, running Cre by these rules where she needs it. Under $P'$, any other $c'$ is either invalid or in the table of $Y$.
3. If $c'$ is an answer on $\mathcal{Q}(X)\setminus\mathcal{E}$ with probability at least $\tau$ given $w$, she says $\bot$. If $Y$ holds such a string, then so does $X$ with probability at least $\tau$, which violates Good. So the error over all queries is $O(\theta/\tau)$.
4. If the query is $d(sk,c')$ for a made-up key, $sk\in\mathcal{Q}(X')\setminus\mathcal{E}$, she says $\bot$. This is wrong only if $Y$ holds an encryption to $\mathrm{kg}(sk)$, and by Good it does so without querying $sk$. The virtual Alices in $Y$ see nothing of $X'$, and Bob sees only $pk_A$. So $sk$ is one of the $z_g$ keys of Gen, and Open now queries $\mathrm{kg}(sk)$ although no training run did. Sessions are independent and identically distributed given Gen and the oracle. So, as in Lemma E2, this has probability at most $z_g/(eQ)$ in a real run, and $O(\theta+\varepsilon)$ more under $P'$.
5. Otherwise she asks $P$. A string that is invalid under $P'$ is valid under $P$ with probability at most $\tau$. On Bob's strings the two oracles agree, up to the error of compiling, since his compiled run of Cre is right under both, and they share $\mathrm{kg}(sk)$.

Take $d_0=z'\eta=\Theta(\varepsilon^2/z)$ in Lemma E3, so that $\mathbb{E}\theta=O(\varepsilon^2/z)$. All the errors then total $\delta+O(\varepsilon)$, and BM1 takes $z^{\prime 2}/d_0^2=O(z^6/\varepsilon^6)$ queries. In the left-or-right game, Eve picks a uniform identifier and two different uniform messages, and her gap is at least $1-2\delta-O(\varepsilon)$. $\square$

So a lock that uses encryption as a black box and is secure against $Q$ releases needs $z_g=\Omega(Q)$. The lock of item 8 has $O(Q^2\lambda^2)$ keys.

**Related separations and constructions.** Item 14 follows the training attack by which [Boneh et al.](https://doi.org/10.1109/focs.2008.67) separate IBE from trapdoor permutations ("On the impossibility of basing identity based encryption on trapdoor permutations", FOCS 2008). We rule out a weaker primitive than they do, but from a narrower starting point. The proof of Zhandry's theorem behind item 7 follows, by its own account, the outline of [Papakonstantinou, Rackoff and Vahlis](https://eprint.iacr.org/2012/653), whose model Zhandry places between Maurer's and Shoup's. [Schul-Ganz and Segev](https://eprint.iacr.org/2021/745) prove the separation in Maurer's model, and [Döttling and Garg](https://eprint.iacr.org/2017/543) get IBE from Diffie–Hellman by a construction that is not black-box. Item 13 is close to a theorem of [Applebaum et al.](https://eprint.iacr.org/2020/116), that two-round multiparty computation needs the code of a two-round oblivious transfer, and cannot use it as a black box.

[Rudich](https://doi.org/10.1007/3-540-46766-1_19) (Crypto 1991) showed that key agreement in two flows, used as a black box, does not give key agreement in one. [Montgomery and Patranabis](https://eprint.iacr.org/2024/236) formalize and extend that result, and [Hu, Zhang, Zhang and Ren](https://eprint.iacr.org/2024/1419) separate ideal NIKE from ideal encryption. Item 12 adds that sums do not help.

In item 2, one party's public message unlocks just the labels that the other's garbled circuit needs, as in the protocols of [Benhamouda, Jain, Komargodski and Lin](https://eprint.iacr.org/2021/378) and of [Ananth, Jain, Jin and Malavolta](https://eprint.iacr.org/2021/431).

### F. Construction 3: two-flow balance

Each party commits early to its value and to a seed, and the seed fixes its pads for every roster. In the first flow, partners exchange pads under a KEM. In the second, each announces its padded value, with a *late proof* that it follows from the commitment. We describe that proof first, then the commitment, and then the scheme.

In this section $H$ is a random oracle with classical queries, and $Q$ counts all the queries to it, including those of honest parties and of Ver. The field is $\mathbb{F}=\mathrm{GF}(2^{128})$, with basis $1,X,\ldots,X^{127}$. We read strings of at most 128 bits as elements of $\mathbb{F}$, so $+$ on them is xor. A value $v$ is written as the 52-bit number $v+2^{51}$, and $k\le 2^{12}$.

#### F.1 The late proof

We use the VOLE-in-the-head proof of [Baum et al.](https://eprint.iacr.org/2023/996), with the single seed tree and the proof of work that [Baum, Beullens et al.](https://eprint.iacr.org/2024/490) later added. VOLE stands for vector oblivious linear evaluation. The prover holds a bit vector $U$ and a mask $v$, and the verifier learns only $q=v+\Delta U$, at a challenge $\Delta$ that the prover could not predict. [Note 000006](../../../000006-faest/README.md#how-faest-signs) describes the same proof in FAEST, and calls our trees *repetitions*.

Here is the smallest case. The prover commits to two random strings $r_0$ and $r_1$, and puts $U=r_0+r_1$ and $v=r_1$. The challenge is one bit, and the prover opens the string that it does *not* name. For $\Delta=0$ that is $r_1=v$, and for $\Delta=1$ it is $r_0=v+U$. With $2^{11}$ strings, opening all but one gives 11 bits of $\Delta$ in the same way. Doing this 11 times gives 121 bits, and a small proof of work on the challenge makes up the rest.

Now let $U$ be the witness, and plug $q$ into a constraint of degree $d$, padding its lower terms with powers of $\Delta$. The result is a polynomial in $\Delta$ whose leading coefficient is the constraint's value at $U$. If that value is zero, the prover can announce the polynomial in advance, with degree less than $d$. If it is not, any such announcement is right for at most $d$ values of $\Delta$. This is the QuickSilver test of [Yang, Sarkar, Weng and Wang](https://eprint.iacr.org/2021/076).

**The prover.** The statement $st$ fixes constraints $f_0,f_1,\ldots$, which are polynomials over $`\mathbb{F}_2`$, of degree at most $d$, in $\ell$ witness bits. Put

```math
n_u=\ell+128(d-1)+144,\qquad\tau=11,\qquad N=2^{11},\qquad w=7+\lceil\log_2d\rceil.
```

The $n_u$ bits of $U$ are the witness, $128(d-1)$ bits that mask the announced polynomial, and 144 bits that mask a consistency check.

1. *Commit to seeds.* Expand a 128-bit root, by queries $H(salt,node,seed)$, into $\tau N$ leaves $(t,b)$, where $1\le t\le\tau$ and $`b\in\{0,1\}^{11}`$. We call the leaves with the same $t$ a *tree*. For each leaf, one query $H(salt,t,b,seed)$ gives a 256-bit commitment $`com_{t,b}`$ and a string $`r_{t,b}\in\mathbb{F}_2^{n_u}`$. Put $`u_t=\sum_br_{t,b}`$, and $`V_{t,\beta}=\sum_bb_{\beta}r_{t,b}`$ for $`0\le\beta<11`$.
2. *Tie every tree to the witness.* Let $U$ be the witness followed by the last $n_u-\ell$ bits of $u_1$. Send the corrections $c_t=U+u_t$, leaving out the bits of $c_1$ after the first $\ell$, which are zero. The challenge $ch_1=H(st,salt,H(\text{all }com),(c_t))$ is a 256-bit digest, which one more query expands to a linear map $`\mathcal{H}:\mathbb{F}_2^{n_u}\to\mathbb{F}_2^{144}`$. This map splits the first $n_u-144$ bits into 128-bit words $x_i$, padding the last with zeros, takes $\sum\kappa_ix_i$ and 16 bits of $`\sum\kappa'_ix_i`$ for independent uniform keys in $\mathbb{F}$, and adds the last 144 bits.
3. *Show that the trees agree, and batch the constraints.* Send $\tilde{u}=\mathcal{H}(U)$, and put $`\tilde{V}_{t,\beta}=\mathcal{H}(V_{t,\beta})`$. The challenge $`ch_2=H(ch_1,\tilde{u},(\tilde{V}_{t,\beta}))`$ expands in the same way to independent uniform $\chi_g\in\mathbb{F}$. The batched constraint is $`F=\sum_g\chi_g\sum_{i<128}X^if_{128g+i}`$. Its homogeneous form is $\hat{F}(q,\Delta)=\sum_eF^{(e)}(q)\Delta^{d-e}$, where $F^{(e)}$ is its part of degree $e$.
4. *Announce the polynomial.* Put $`v=\sum_{t,\beta}X^{11(t-1)+\beta}V_{t,\beta}`$, a vector over $\mathbb{F}$. Pack the $128(d-1)$ mask entries of $U$ and $v$, 128 at a time and with weights $X^i$, into pairs $(u^{(j)},v^{(j)})$ for $0\le j\le d-2$. Define $`a=(a_0,\ldots,a_{d-1})`$ by the identity $\hat{F}(v+\Delta U,\Delta)+\sum_j(v^{(j)}+\Delta u^{(j)})\Delta^j=\sum_ea_e\Delta^e$ in $\Delta$. The coefficient of $\Delta^d$ is $F(U)=0$. Send $`a_1,\ldots,a_{d-1}`$.
5. *Open all but one leaf of each tree.* The challenge $ch_3=H(ch_2,a,ctr)$ covers the unsent $a_0$ too, and gives digits $D=(D_t)$ of 11 bits each. Take the least counter $ctr$ for which $w$ further bits of $ch_3$ are zero, and at most 103 nodes suffice to open all the leaves except the $(t,D_t)$. Send those nodes, padded with zeros to 103, the commitments of the $\tau$ hidden leaves, $D$ and the counter.

All fields have a fixed width, so the length of a proof depends only on $pp$ and $k$. The nodes form one binary tree, in which leaf $(t,b)$ has the place $b\tau+t$. [By sampling](../../code/commitments/stateless-sums-balance/counts.out), 103 nodes suffice for about one challenge in 30, so the prover tries about $2^{w+5}$ counters.

**The verifier.** The verifier computes

```math
Q_{t,\beta}=\sum_b(b_{\beta}+D_{t,\beta})r_{t,b}+D_{t,\beta}c_t,\qquad\tilde{V}_{t,\beta}=\mathcal{H}(Q_{t,\beta})+D_{t,\beta}\tilde{u}.
```

The hidden leaf has coefficient zero in the first sum, so it is not needed. The verifier then puts $`\Delta=\sum X^{11(t-1)+\beta}D_{t,\beta}`$ and $`q=\sum X^{11(t-1)+\beta}Q_{t,\beta}`$, packs the mask entries of $q$ into $q^{(j)}$, and solves

```math
\hat{F}(q,\Delta)+\sum_jq^{(j)}\Delta^j=\sum_ea_e\Delta^e
```

for $a_0$. It accepts if the padding is zero and if $ch_3$, recomputed with this $a_0$, shows $D$ and $w$ zeros. So it is the hash of $a_0$ that enforces the equation. For an honest prover $`Q_{t,\beta}=V_{t,\beta}+D_{t,\beta}U`$, so $q=v+\Delta U$ and the verifier accepts.

**Security.** We first exclude two accidents of the oracle. Let $\mathsf{Bad}$ be the event that two queries give the same 256-bit digest, or that a query returns a digest that an earlier query already held in the slot reserved for it. The slots are those of the $com$, their joint digest, $ch_1$, $ch_2$ and $salt$, and of $lab$ and $ctx$ in F.3. Queries for leaves name their position, so each new query faces at most one slot per earlier query. Hence

```math
\Pr[\mathsf{Bad}]\le\varepsilon_0:=2Q^2/2^{256}.
```

**Lemma F1 (the late proof).**

- (a) *Soundness.* Consider proofs whose query for $ch_3$ is not programmed. The probability that $\mathsf{Bad}$ does not occur and such a proof is accepted for an unsatisfiable statement is at most $`\varepsilon_V=Q\big(\binom{\tau}{2}\,2^{-144}+2^{-128}+d\,2^{-w}N^{-\tau}\big)\le 2.001\,Q\,2^{-128}`$.
- (b) *Zero knowledge.* Proofs of true statements, with independent uniform roots and distinct salts, can be simulated by programming only the queries for $ch_3$. The total error is at most $Q2^{-128}+\varepsilon_0$.

*Proof.* (a) The three terms of $\varepsilon_V$ belong to the three challenges. Outside $\mathsf{Bad}$, the query for $ch_3$ determines earlier queries for $ch_2$ and $ch_1$, and all the $com$. Every leaf that the verifier recomputes was queried before $ch_1$, and a challenge is expanded only after it is drawn.

Call tree $t$ *full* if all its commitments had preimages at that time, and then put $U_t=u_t+c_t$. A tree that is not full passes only when $D_t$ is its one missing leaf. If $`U_t\ne U_{t'}`$, then $`\mathcal{H}(U_t+U_{t'})`$ is uniform when some word $x_i$ is nonzero, and is nonzero otherwise. So, except with probability $`\binom{\tau}{2}\,2^{-144}`$ per query for $ch_1$, the full trees with $\mathcal{H}(U_t)=\tilde{u}$ share a single $U$. Let $S$ be the set of these trees.

A full tree outside $S$ must satisfy $`\tilde{V}_{t,\beta}=\mathcal{H}(V_{t,\beta})+D_{t,\beta}(\mathcal{H}(U_t)+\tilde{u})`$, which fixes every bit of $D_t$. So all the digits outside $S$, and their $`Q_{t,\beta}`$, are constants fixed by the input of $ch_2$. If $S$ is empty, only one $D$ can pass. Otherwise put $`V_{t,\beta}^{*}=Q_{t,\beta}+D_{t,\beta}U`$ outside $S$, and $`V^{*}=V`$ on $S$. Then $`q=v^{*}+\Delta U`$ for every $D$ that has the forced digits.

The statement is unsatisfiable, so some $f_i(U)$ is 1, and one of the packed sums in $F$ is nonzero. Hence $F(U)\ne 0$, except with probability $2^{-128}$ per query for $ch_2$. The verifier's equation is then a polynomial equation of degree $d$ in $\Delta$, fixed by the input of $ch_3$, which includes $a_0$. The map $D\mapsto\Delta$ is injective. So at most $d$ values of $D$ pass, and each comes up with probability $2^{-w}N^{-\tau}$.

(b) First draw the outputs of $ch_3$ for all counters up to the successful one, and program them later. The *hidden seeds* are the nodes on the paths to the hidden leaves. Replace the outputs of all queries on them by fresh uniform strings.

The games differ only if someone else queries a hidden seed at its salt and position, or has queried an input of $ch_3$ early. Hidden seeds are now independent of the view, and a query names one salt and position, so the first event has probability at most $Q2^{-128}$. The second needs a fresh 256-bit string, from the chain that leads from $com$ to $ch_2$, to occur in an earlier query. That has probability at most $\varepsilon_0$.

Now each $`r_{t,D_t}`$ is uniform. So the corrections that are sent and the last $n_u-\ell$ bits of $U$ are uniform, and independent of one another and of the opened leaves. Fix the opened leaves and the corrections, and hence $q$. The last 144 bits of $U$ make $\tilde{u}$ uniform. Next,

```math
a_e=A_e+u^{(e-1)}+q^{(e)}+\Delta u^{(e)},
```

where $A_e$ involves no masks, and the last two terms are absent at $e=d-1$. This map from the masks to $`(a_1,\ldots,a_{d-1})`$ is triangular, so these are uniform too. The verifier's equations give $\tilde{V}$ and $a_0$, and no witness has been used. $\square$

#### F.2 The commitment

The late proof has to open the early commitment and expand the seed, so both should use a function that is cheap to prove. We would like balance not to depend on that function's strength. [Naor](https://doi.org/10.1007/bf00196774)'s commitment allows this. It hides a message behind a pseudorandom string, and it binds because there are too few such strings.

Let the *generator* $G(key;label)$ be any fixed function, with a 128-bit key, that makes no query to $H$. It comes with constraints of degree at most $d$ in the key, some auxiliary bits and the output. These must be satisfiable at the output $G(key;label)$, and at no other output. Let $`G_{768}`$ be the first 768 bits of $G$.

A commitment is a pair $(c,\alpha)$, where $`c\in\mathbb{F}_2^{768}`$ and $\alpha$ is a digest whose first 192 bits $\bar{\alpha}$ serve as a label. An *opening* is a key $s_1$ and a message $`\omega=(v,s_2)\in\mathbb{F}_2^{52+128}`$ with

```math
c=G_{768}(s_1;\bar{\alpha})+M\omega.
```

Here $M$ is a public binary matrix, $v$ is the party's value, and $s_2$ is the seed of its pads.

**Lemma F2 (binding).** Let the matrix $M$ in the setup string be independent of $G$, with $M\omega$ uniform for each $\omega\ne 0$.

- (a) Except with probability $2^{-140}$ over $M$, every $(c,\alpha)$ opens to at most one $\omega$.
- (b) A uniform $c$ has an opening with probability at most $2^{-460}$.

*Proof.* (a) Two openings give $`M(\omega+\omega')=G_{768}(s_1;\bar{\alpha})+G_{768}(s'_1;\bar{\alpha})`$. A union bound over $\bar{\alpha}$, $s_1$, $`s'_1`$ and $\omega+\omega'$ gives $2^{192+256+180-768}$. (b) There are only $2^{308}$ pairs $(s_1,\omega)$. $\square$

If the adversary can grind the seed of the setup, the bound in (a) is multiplied by $Q$. When $G$ and $H$ are built on the same permutation, treating $M$ and the challenges as independent of $G$ is a use of the random-oracle heuristic.

#### F.3 The scheme

The parameters $pp$ name the network, the protocol version, $G$, $M$ and every other parameter. The KEM is IND-CCA secure, with advantage $`\varepsilon_{cca}`$. It has 256-bit shared keys, implicit rejection and failure rate $\delta$, and two encapsulations to an honest key collide with probability at most $2^{-255}$.

A roster lists its adverts in strictly increasing order. We name each party by its position, and call each pair of parties an *edge*.

**Advert.** A party derives all its secrets as

```math
(s_1,s_2,\zeta,\text{KEM key},ck)=\mathrm{PRF}(seed;pp,nonce,v),
```

where $\zeta$ is a salt and $ck$ is the key for its later randomness. The seed, $\zeta$, $ck$ and the keys $`K_{ij}`$ below have 256 bits each. The nonce is a digest of the sorted identifiers of the party's actions. Two adverts with the same seed and nonce are equal exactly when their values are, so Theorem 4 assumes that this pair never repeats. Consensus sees to that on chain for a party that spends (G.1). Off chain, whoever sees two adverts for the same actions learns whether their values are equal.

With $pk$ its public KEM key, the party puts $\alpha=H(pp,pk,\zeta)$ and publishes the commitment $cv=(c,\alpha)$, which takes 128 bytes. The early proof shows an opening of $cv$. Partners receive $(pk,\zeta)$ off chain.

**Pads.** The roster's label is $lab=H(pp,\text{roster})$. Party $i$ cuts the stream $`G(s_{2,i};lab,i)`$ into a 64-bit pad $`p_{ij}`$ and a 128-bit mask $`\nu_{ij}`$ for each partner $j$.

**First flow.** For each partner $j$, party $i$ encapsulates a key and binds it to the two adverts:

```math
(ct_{ij},kk)=\mathrm{Enc}(pk_j;\mathrm{PRF}(ck_i;cv_i,cv_j)),\qquad K_{ij}=H(kk,ct_{ij},pp,cv_i,cv_j).
```

Its post to $j$ is $`ct_{ij}`$ and the encrypted pair $`(p_{ij},\nu_{ij})+\mathrm{PRF}(K_{ij};\mathrm{pad},lab)`$. Once all the posts are in, the context is named by $ctx=H(lab,H(\text{all posts}),V,m)$.

**Answer.** Party $i$ reads its incoming posts from the flow that $ctx$ hashes, and takes four steps.

1. *Add the lines.* For each partner $j$, decapsulate its post to a key $`K'_{ji}`$, and decrypt a pair $(p',\nu')$. Put $`s=p_{ij}+p'`$ and $`N'=\nu_{ij}+\nu'`$, the slope and intercept of the sum of the two parties' lines. The edge's challenge is $x=H(lab,\min(i,j),\max(i,j),s,N')\in\mathbb{F}$, and the party's own line takes the value $`y_{ij}=\nu_{ij}+xp_{ij}`$ there.
2. *Pad the value.* Reading the pads as integers, put $`z_i=v_i+\sum_{j>i}p_{ij}-\sum_{j<i}(p_{ij}\oplus s)\bmod 2^{64}`$, where each $s$ is that of its own edge. So on each edge, the earlier party adds its pad and the later one subtracts it.
3. *Prove.* The statement $st$ holds $pp$, $ctx$, $lab$, $i$, $cv_i$, $z_i$ and every $`(s,N',y_{ij})`$. It also holds some *spare bits*, because $G$ makes its output in whole blocks and the constraints cover each block in full. Whatever the commitment and the pads leave unused is made public, since a public bit costs one bit and a witness bit costs 11. The constraints force an opening of $cv_i$, the pads, each $`y_{ij}`$, and $z_i$, the last by the adder of Lemma F4. The proof's root and a nonce $iv$, of 128 bits each, are $\mathrm{PRF}(ck_i;ctx,i,st,\text{prover build})$, and $salt=H(ctx,i,iv)$. The party's *body* is its data for the statement, with the proof.
4. *Lock.* Send $iv$, and the body xored with the stream $`H(ctx,i,iv,(L_{ij})_j)`$, where the $`L_{ij}=\mathrm{PRF}(K_{ij};\mathrm{lock},ctx)`$ are 128-bit *lock shares*. Also send $`\mathrm{PRF}(K'_{ji};\mathrm{lock},ctx)`$ for each $j$, which is a share of that partner's lock.

A party never sends a share of its own lock. So reading its body takes a share from every partner, and an honest partner gives one only by answering the same context. This does the job of the lock of A.2. But it relies on the first flow, which is how a KEM can supply it in spite of item 14 of Theorem 3.

**Refusals.** In both flows, party $i$ sends nothing if the roster is unsorted or lacks $cv_i$, or if some $(pk_j,\zeta_j)$ does not match $\alpha_j$ or holds a key that the KEM rejects as malformed. Nor does it answer if the hashed flow is not exactly one post for each ordered pair, or holds a post in its name that it would not have made.

It may lock only the one string that $(ctx,i)$ and its build determine. On any failure that these do not determine, such as a crash, a timeout or an owner who declines, it sends nothing, neither body nor shares. If any part of the true answer has already left, that counts as having answered.

**Closing.** Fin unlocks the bodies. The closing proof $\sigma$ holds them, each $iv$, and the 32-byte digest $H(\text{all posts})$.

Ver recomputes $lab$ from $pp$ and the roster, and $ctx$ from $lab$, that digest, $V$ and $m$. It also recomputes every $x$, salt and constraint. It then checks the following.

- The roster is in order, $2\le k\le 2^{12}$, and $`-2^{63}\le V<2^{63}`$.
- The layout rule of A.3 holds: there are exactly $k$ bodies, of the lengths that $pp$ and $k$ fix.
- All the early and late proofs verify.
- Each edge has a single pair $(s,N')$, and $`y_{ij}+y_{ji}=N'+xs`$.
- The padded values add up, $\sum z_i=V\bmod 2^{64}$.

An honest run is accepted unless a decapsulation fails, since otherwise $`(p',\nu')=(p_{ji},\nu_{ji})`$ and the pads cancel.

**Theorem 4 (two-flow balance).** Let $H$ be a random oracle with $Q$ classical queries in all, let $G$ and $M$ be as in F.2, and fix one prover build. Let no two requests for honest adverts use the same seed and nonce. Let $n_p\le Q$ count the ordered pairs of honest adverts in which the first makes a post to the second, and let $\varepsilon_G$ be the advantage against $G$ as a PRF under $h$ keys.

- (a) *Balance.* For every such $G$, and against an adversary of unlimited time, balance fails with probability at most $`k\varepsilon_{ext}+\varepsilon_0+\varepsilon_V+Q2^{-128}+2^{-140}`$. This is at most $`k\varepsilon_{ext}+3.001\,Q2^{-128}+2Q^22^{-256}+2^{-140}`$.
- (b) *Hiding.* For any number of answers, the advantage is at most $`\varepsilon_{hid}=\varepsilon_{zk}+2h\varepsilon_{prf}+2\varepsilon_G+h^2(\varepsilon_{cca}+\delta)+n_p\varepsilon_{prf}+2Q2^{-128}+3\varepsilon_0`$.
- (c) *Non-malleability.* It fails with probability at most $`\varepsilon_{hid}+\varepsilon_0+\varepsilon_V+h2^{-460}`$.

*Proof of (a).* The pads are fixed before any challenge $x$ is drawn. Indeed, by Lemma F2(a) each $cv$ determines at most one $(v,s_2)$, and the extracted value is that $v$. By Lemma F1(a), every accepted late statement is satisfiable. Since $G$ has one output per input, and by Lemma F4, $`y_{ij}`$ and $z_i$ are then formed from $v_i$ and from pads and masks that are functions of the roster, $lab$, $i$ and $j$.

Outside $\mathsf{Bad}$, the roster behind $lab$ is known when a query $(lab,i,j,s,N')$ is first made, and that query names one edge. The check on this edge reads

```math
(\nu_{ij}+\nu_{ji}+N')+x(p_{ij}+p_{ji}+s)=0.
```

If $`s\ne p_{ij}+p_{ji}`$, it holds for just one $x$, and so with probability $2^{-128}$ per query. Otherwise $`p_{ji}\oplus s=p_{ij}`$ on every edge $`i<j`$, the pads cancel, and $\sum v_i=V\bmod 2^{64}$. Both sides lie in $[-2^{63},2^{63})$, so they are equal.

*Proof of (b).* Call a context *complete* once all its honest members have answered it. We show that the bodies stay hidden until then, and that afterwards they reveal only the honest sum.

Abort on $\mathsf{Bad}$, at a cost of $\varepsilon_0$. Then $ctx$ names one roster, flow, $V$ and $m$, and the only KEM key accepted for an honest $cv_j$ is $pk_j$. An advert that copies only part of an honest one counts as corrupt, and everything sent to it is computed honestly.

1. *Use true randomness.* Replace the PRF under each seed, and then each $\mathrm{PRF}(ck_i;\cdot)$, by random functions, at a cost of $`2h\varepsilon_{prf}`$. Honest adverts now have independent secrets. Each ordered honest pair now has one ciphertext $`ct_{ij}`$, made with fresh randomness. Each $(ctx,i)$ has one statement, root and $iv$, and so its stream locks only one body.
2. *Make the pairs' keys uniform.* Take the $h(h-1)$ ordered honest pairs in a fixed order. For each, let $j$ look up $kk$ when it receives $`ct_{ij}`$, at a cost of $\delta$. Then replace $kk$ by a uniform string, at a cost of $`\varepsilon_{cca}`$, sending other ciphertexts to the decapsulation oracle. Finally, replace $`H(kk,ct_{ij},pp,\cdot,\cdot)`$ by a private random table. Collisions of ciphertexts, and queries that contain some $kk$, cost $(n_p^2+n_pQ)2^{-256}\le\varepsilon_0$. Now $`K_{ij}`$ is uniform. It is used only by $i$, and by $j$ on a post from $cv_i$ that carries $`ct_{ij}`$. A rerouted ciphertext gives an independent key. An encapsulation to $pk_j$ that is made for a partial copy of $cv_j$ is computed honestly throughout, and its key names the copy.
3. *Make the lock shares uniform.* Replace each $`\mathrm{PRF}(K_{ij};\cdot)`$ by a random function, in order of first use, at a cost of $`\varepsilon_{prf}`$ each. The share $`L_{ij}`$ of a context is output only by $j$, and only with its answer to that context.
4. *Postpone the bodies.* When $i$ answers while some honest $j$ has not, send uniform bits for the locked body. At the last honest answer, compute all the bodies and program the earlier streams. To notice, the adversary must make a query $(ctx,i,iv,\ldots)$ that contains an unreleased $`L_{ij}`$. A query names one $(ctx,i)$, so this costs $Q2^{-128}$. Bodies are now computed only for complete contexts. There every honest member has accepted the posts in its name, so honest ends decrypt each other's true pads. Hence the key stream at $`(K_{ij},lab)`$ is used once, on one plaintext, and the encrypted pairs between honest parties are uniform. Refusals depend only on public data, on the pairs $(pk_j,\zeta_j)$ that the adversary delivers, and on the posts of $i$, which the game makes on demand.
5. *Simulate the proofs.* The early proofs cost $`\varepsilon_{zk}`$. Lemma F1(b) applies to the late proofs, since their statements are true by construction and their salts are distinct.
6. *Replace the generator.* Now $s_1$ is used only as a key of $G$. Replace its outputs by uniform bits, at a cost of $\varepsilon_G$, so that each $c$ is uniform and independent of $\omega$. Then $s_2$ too is only a key, and we replace its streams at the same cost.

What remains is a counting argument. Fix $lab$. The pads toward corrupt parties, the spare bits and the pairs decrypted from corrupt posts do not depend on honest values, and the simulator makes them itself.

On an honest edge $`i<j`$, the map

```math
(p_{ij},p_{ji},\nu_{ij},\nu_{ji})\mapsto(p_{ij},s,N',y_{ij})
```

is a bijection, since $(s,N')$ gives $x$, and then $`\nu_{ij}=y_{ij}+xp_{ij}`$. The other end adds nothing, because $`y_{ji}=N'+xs+y_{ij}`$. So the public triple $`(s,N',y_{ij})`$ is uniform, it is the same in all contexts with this $lab$, and $`p_{ij}`$ is uniform given it.

Up to terms that the simulator knows, $z_i$ is $`v_i+\sum_{j>i}p_{ij}-\sum_{j<i}p_{ji}`$, with $j$ running over honest parties. The pads map homomorphically onto the vectors over $`\mathbb{Z}_{2^{64}}`$ with sum zero, because differences of unit vectors generate these. So each $lab$ has one vector of padded values, and it is uniform given the honest sum. The simulator has that sum by the time that the first context with this $lab$ is complete.

*Proof of (c).* In the last game above, a forger would have to prove a false statement. Contexts are identified by $ctx$, and the winning event can be tested in every game. In the last one, by Lemma F2(b), no honest $cv_i$ has an opening, except with probability $h2^{-460}$.

Suppose that a proof is accepted for an honest member $i$ that has not answered $ctx$. Its $ch_1$ covers $(ctx,i)$. Programmed queries for $ch_3$ lead back only to complete contexts, so this proof's query is not programmed, and Lemma F1(a) applies. $\square$

**What the bounds come to.** Take $h=2^{20}$, so that $`n_p<2^{40}`$, and count $`\varepsilon_{zk}`$ as zero. The reductions sample $H$ lazily and run the honest parties, so each takes about the time $T\ge Q$ of the attacker and the honest parties together. An answer of our prototype makes [122,000 to 510,000 calls to Keccak](../../code/commitments/stateless-sums-balance/sizes.out), so $2^{64}$ answers already take $T$ to about $2^{81}$ or more. If a PRF under a 256-bit key has advantage $T2^{-256}$, the terms for the PRFs total less than $T2^{-215}$. [We compute](../../code/commitments/stateless-sums-balance/bounds.py) the other terms.

- *The generator.* If $G$ has advantage $T2^{-128}$ under one key, the generic bound $\varepsilon_G\le hT2^{-128}$ makes (b) void from $T=2^{107}$. For Xoofff (F.4), a term of this size leads [its designers' claim](https://eprint.iacr.org/2018/767) for $h$ keys. The proof needs less, because no label serves two keys. The honest labels $\bar{\alpha}$ differ except with probability $h^22^{-193}$, and outside $\mathsf{Bad}$ a label $(lab,i)$ names one advert. If we model $G$ as a random function of key and label, an evaluation then tests one key, and $T2^{-128}+h^22^{-193}$ can stand for $\varepsilon_G$. The terms for $G$ and $H$ then reach 1 at about $T=2^{125.6}$ in (b) and $2^{125.2}$ in (c).
- *The KEM.* With [the failure rates of FIPS 203](../../conventions.md#decryption-failures), $h^2\delta$ is $2^{-134.8}$, $2^{-124.8}$ and $2^{-98.8}$ for ML-KEM-1024, 768 and 512. [The core-SVP estimate](../../conventions.md#lattices) gives these sets block sizes of 877, 625 and 405. If we charge Module-LWE $T$ divided by the classical core-SVP cost, its part of $`h^2\varepsilon_{cca}`$ reaches 1 at $T=2^{216}$, $2^{142}$ and $2^{78}$. Proofs of the transform to IND-CCA security, such as Theorem 3.2 of [Hofheinz, Hövelmanns and Kiltz](https://eprint.iacr.org/2017/604), add a term of about $T$ times the failure rate at the worst message. Even at the average rates, $h^2$ times that term reaches 1 at $2^{134.8}$, $2^{124.8}$ and $2^{98.8}$. So under ML-KEM-768 the KEM is level with the generator at best, and ML-KEM-512, with its ciphertext of 0.8 kB, leaves no guarantee at $2^{64}$ answers.

Part (c) does not say that a context has only one valid closing proof. And parts (b) and (c) take each party to make its own early proof: a delegated prover would learn the opening, and hence the pads, and could make the party's late proof for any context.

**A failure must be silent.** Suppose that a party which declines sent a known filler under its lock, in place of the body. That variant of our scheme reveals the party's value without any honest partner answering. The finisher forges the party's incoming posts under keys of its own, so that it knows each $p'$. It collects the filler once and the true answer on a retry, under the same $iv$, and xors the two. The body gives $`p_{ij}=s+p'`$, and then $z_i$ gives $v_i$.

Sending the shares without a body is no safer. They open the partners' bodies, and two such contexts with the same $lab$ can reveal the honest sum although neither is complete. In the games the adversary chooses which answers it gets, so Theorem 4 covers any silence that depends only on public data. Beyond the refusals above, whether a party stays silent must depend on no secret, such as its value or a decrypted pad, since whoever asks sees it. Constructions 1 and 2 need the same care, since a filler given to Edge is a second input (A.1).

**A root must meet only one challenge.** Two proofs on the same root with different digits open every leaf of some tree, which gives $u_t$ and so the witness. One fault that makes our prover skip the least counter is enough, in the manner of the fault attacks of [Groot Bruinderink and Pessl](https://eprint.iacr.org/2018/355) on deterministic signatures. So is a second build that picks its counter differently. In either case both proofs are valid. [Our prototype](../../code/commitments/stateless-sums-balance/attacks.out) runs this attack, the one on the filler, and a close with a false $s$ that only the check on the edge rejects.

Deriving the root and $iv$ from the statement and the name of the build keeps builds apart. Against the fault it takes fresh randomness in the input of that PRF, so that each run has its own root, salt and stream. A wallet that draws it still stores nothing, but its answers no longer repeat.

**Lemma F3 (several builds, or fresh randomness).** Let $iv$ have $\lambda$ bits. In step 5 of F.1, let the prover take any counter that passes the two tests, by a rule that reads only outputs of $ch_3$. Consider two variants of the scheme, in which a run of Resp locks its own true body and nothing else.

- There are several builds with distinct names, each with a deterministic rule of its own.
- Each run of Resp appends $\lambda$ fresh uniform bits to the name of the build, and its rule may use randomness that is independent of everything else.

Let honest parties run Resp $n_r\le Q$ times in all, and at most $R$ times on any one pair $(ctx,i)$. Then Theorem 4, without its single build, holds for both variants, with $n_rR2^{-\lambda}$ added to $`\varepsilon_{hid}`$.

*Proof.* Part (a) concerns only Ver. For (b) and (c), call the name of the build, with any fresh bits, the *tag* of a run. In the first variant, two runs with the same $(ctx,i)$ and tag give the same answer, and we count them as one. At most $n_rR/2$ pairs of runs share their $(ctx,i)$. Such a pair has equal tags with probability at most $2^{-\lambda}$. If the tags differ, then after step 1 its roots and its two $iv$ are independent, and the $iv$ are equal with probability $2^{-\lambda}$. Abort on either event. Now every run has an independent root, a salt of its own and a stream of its own.

The statement and the shares depend only on $(ctx,i)$, so steps 2 and 3 are unchanged. In step 4, postpone the bodies of all runs made before the context is complete. A query on one of their streams still names one $(ctx,i)$ and must contain an unreleased $`L_{ij}`$. In step 5, the proof of Lemma F1(b) uses the least counter only to draw the outputs of $ch_3$ first, and it can draw them in the order in which the rule reads them. All the proofs for one $(ctx,i)$ are then simulated from the same statement, which is all that the counting argument treats. $\square$

For a few builds, $\lambda=128$ is ample. With fresh randomness the adversary can repeat one request, so that $R=n_r$. Then $\lambda=256$ keeps the new term below $\varepsilon_0$, for 16 more bytes per party.

**The generator's keys have 128 bits.** These are $s_1$ and $s_2$, and the same length is used for the roots, the tree seeds and the lock shares. Hiding on chain rests on $G$, and $\varepsilon_G$ is at most $h$ times its advantage under one key. What is on chain lets anyone test a guess of $s_1$, because $`c+G_{768}(s_1;\bar{\alpha})`$ must lie in the image of $M$, and a guess of $s_2$ against any $`y_{ij}`$. Either key gives $v$. So does the seed of a hidden leaf, which can be tested against its commitment and opens its tree. So Grover's search finds a party's value in about $2^{64}$ queries, even from a recorded transaction.

#### F.4 Sizes and prototype

Every bit of the witness costs 11 bits of proof, and most of the witness goes to evaluating $G$. So the generator sets the size.

**The formula.** A proof, with its $iv$, has

```math
\tau(\ell+128d+16)+128\cdot 103+256\tau+288
```

bits. A party's part of $\sigma$ adds 8 bytes for $z_i$, the spare bits, 20 bytes for each partner, since $\sigma$ needs only one triple $(s,N',y)$ per edge, and its share of the 32-byte digest of the posts. The witness has

```math
\ell=308+(\text{bits for }G)+64(k-1)+64\gamma,\qquad\gamma=\Big\lfloor\frac{k-2}{d-1}\Big\rfloor
```

bits. The first 308 are the opening. Each pad takes 64, and the masks take none, because $`\nu_{ij}`$ is linear in $`p_{ij}`$ given $x$ and $`y_{ij}`$. The last term is for adding up $z_i$.

**The adder.** Let $\bar{p}$ be the complement of $p$, so that $-p=\bar{p}+1$ modulo $2^{64}$, and count positions from 1. Step 2 of the answer then says that $k$ words add up to the public word $z_i+2^{51}-(i-1)$. They are $v_i+2^{51}$, the pads toward later partners, and the complements of the $`p_{ij}\oplus s`$ for earlier ones. All their bits are affine in the witness.

The carries of such a sum need no commitment, because they can be recovered from the top column down. What a column passes on and what it leaves in the result give its total, and the total less the column's own bits is the carry that came in.

Take words $a_1,\ldots,a_n$ and $t$ of 64 bits, with $n\le 2^A\le 32$, and write $`a_{j,i}`$ and $t_i$ for their bits. For $i=63,62,\ldots,0$ and $0\le e\le\min(A,63-i)$, define polynomials $`c_{i,e}`$ over $`\mathbb{F}_2`$ in these bits by

```math
P_{i,0}=\prod_j(1+a_{j,i}Y),\qquad c_{i,e}=[Y^{2^e}]P_{i,e}+T_{i,e},\qquad P_{i,e+1}=P_{i,e}\,(1+c_{i,e}Y^{2^e}).
```

Here $[Y^r]$ takes the coefficient of the formal variable's $r$-th power, $`T_{i,0}=t_i`$, and $`T_{i,e}=c_{i+1,e-1}`$ for $e\ge 1$. The constraints are $`c_{i,A}=0`$ for $i\le 63-A$, and $`c_{0,e}=0`$ for $`e<A`$.

**Lemma F4 (the adder).** These 64 constraints have degree at most $2^A$. At bits in $`\{0,1\}`$, they all hold exactly when $\sum_ja_j=t\bmod 2^{64}$.

*Proof.* By induction, in the order of definition, $`[Y^r]P_{i,e}`$ has degree at most $r$, and $`c_{i,e}`$ has degree at most $2^e$.

Now fix the bits. Let $n_i\le 2^A$ count the ones in column $i$. Put $`C_i=\sum c_{i,e}2^e<2^A`$, over the $`e<A`$ for which $`c_{i,e}`$ is defined, and $`C_{64}=0`$. Then $`T_{i,e}`$ is bit $e$ of $`T_i=t_i+2C_{i+1}`$. Over $`\mathbb{F}_2`$ we have $1+Y^{2^e}=(1+Y)^{2^e}$. So $`P_{i,e}=(1+Y)^{S}`$ with $`S=n_i+\sum_{e'<e}c_{i,e'}2^{e'}`$, and its coefficient of $Y^{2^e}$ is bit $e$ of $S$. Thus $`c_{i,e}`$ is the one bit for which $`S+c_{i,e}2^e`$ agrees with $T_i$ at bit $e$, and adding it leaves the lower bits alone. This gives two facts.

- For $`i>63-A`$, $C_i$ is the number below $2^{64-i}$ with $n_i+C_i\equiv T_i\pmod{2^{64-i}}$.
- For $i\le 63-A$, $C_i$ is the number below $2^A$ with $n_i+C_i\equiv T_i\pmod{2^A}$. Also $`c_{i,A}=0`$ exactly when this holds modulo $2^{A+1}$, and so over $\mathbb{Z}$, since both sides are below $2^{A+1}$.

If the constraints hold, then $`2^i(n_i+C_i)\equiv 2^it_i+2^{i+1}C_{i+1}\pmod{2^{64}}`$ for every $i$. Summing over $i$ gives $\sum_ja_j+C_0\equiv t$, and $C_0=0$.

Conversely, let the sum be right. The true carries are $g_0=0$ and $`g_{i+1}=\lfloor(n_i+g_i)/2\rfloor`$. They are below $2^A$ by induction, and $`n_i+g_i=t_i+2g_{i+1}`$. Going down from $i=63$, the two facts give $C_i\equiv g_i\pmod{2^{64-i}}$ for $`i>63-A`$, and $C_i=g_i$ for $i\le 64-A$. So $n_i+C_i=T_i$ for $i\le 63-A$, and $C_0=0$. $\square$

We take $d$ to be a power of two. For $k\le d$, one adder does the whole sum. Otherwise the party commits to the sum of the first $d$ words, adds the next $d-1$ words to it, and so on, which takes $\gamma$ partial sums. Each of the $\gamma+1$ adders is exact modulo $2^{64}$, and so is their chain.

**The generator.** A round of Keccak has degree 2, and its inverse has degree 3. So [Baum et al.](https://eprint.iacr.org/2026/109) commit to every sixth state, and check 4 rounds forward against 2 backward, at degree 16. One call of the 24-round permutation then takes three inner states and the 256 capacity bits of its output, or $3\cdot 1600+256$ bits. The other 1,344 bits of output are a block of $G$, and are either public or linear in the rest of the witness. With 5 rounds forward and 3 backward a call takes $2\cdot 1600+256$, at degree 32. The 12-round permutation of TurboSHAKE ([Bertoni et al.](https://eprint.iacr.org/2023/342)) takes $1600+256$ at degree 16.

One call serves the commitment, and each further call serves 7 partners. So the size hardly grows until the ninth party joins. For SHAKE128 at degree 16 and $k=2$, the witness has 10,484 bits, and [we compute](../../code/commitments/stateless-sums-balance/counts.py) 19.6 kB per party.

Xoofff, a keyed function on the smaller Xoodoo permutation, by [Daemen et al.](https://eprint.iacr.org/2018/767), gives the shortest proofs. At degree 8, a stream of $b$ blocks of 384 bits takes three states and 32 bits for each block after the first, or $3\cdot 384+32(b-1)$ bits. BLAKE3 makes $56\cdot 4$ additions of 32-bit words in a call, each of two or three terms. Putting their results in the witness, except the 512 bits that the output fixes, gives 6,656 bits per call at degree 4. Three calls then give 30.9 kB at $k=2$.

**The prototype.** [Our prototype](../../code/commitments/stateless-sums-balance/README.md) runs the advert, both flows, Fin and Ver, with ML-KEM-1024, an ideal early proof and a few small departures that its README lists. Each entry below is per party, at $k=2$, 8 and 16. [The sizes](../../code/commitments/stateless-sums-balance/sizes.out) are those of the formula, with the witness padded to whole bytes. [The times](../../code/commitments/stateless-sums-balance/close_times.out) are medians of three runs, each a mean over 256 answers, on one core of a Xeon 8375C.

| Generator | Degree | Bytes of $\sigma$ | Resp, ms | Ver, ms |
| --- | --- | --- | --- | --- |
| SHAKE128 | 16 | 19,555; 20,047; 34,957 | 26.7; 28.8; 49.4 | 15.5; 15.4; 26.1 |
| SHAKE128 | 32 | 17,971; 18,463; 28,973 | 36.0; 38.8; 64.5 | 14.3; 14.5; 23.1 |
| TurboSHAKE128 | 16 | 10,755; 11,247; 17,357 | 12.2; 15.1; 23.9 | 5.6; 6.1; 8.8 |
| Xoofff | 8 | 7,263; 8,031; 9,245 | 7.5; 11.2; 14.8 | 3.6; 4.5; 4.8 |

The proof is a poor fit for recursion, because the verifier expands almost every leaf. With the Keccak generators and $k\le 8$, it makes 139,000 to 252,000 calls to the permutation per party.

**Other costs.** The early proof has to evaluate $G$ once. A round of Keccak has 1,600 AND gates, so this adds 38,400 gates to its circuit for SHAKE128 and 19,200 for TurboSHAKE128. Off chain, each party has a KEM key of 1,568 bytes, and posts a 1,568-byte ciphertext and 24 encrypted bytes to each partner. Resp hashes all $k(k-1)$ posts, which come to 382 kB at $k=16$.

**Longer keys and challenges.** Widening the keys of $G$ and the tree seeds to 256 bits would add about 2 kB per party: 16 bytes for each of the 103 opened nodes, and 11 bits for each of 256 more witness bits. To keep the bound of Lemma F2(a), the commitment must then grow from 768 bits to 1,152, which still fits in one Keccak block of 1,344 bits.

Bringing the error of each challenge down to $2^{-256}$ also takes a 256-bit field, with 22 trees and 218 opened nodes, as in the 256-bit parameters of [Baum, Beullens et al.](https://eprint.iacr.org/2024/490) We take 384-bit digests, and derive $M$ as $H(pp,\alpha)$, as our prototype does. The union in Lemma F2(a) then runs over only $kQ$ values of $\alpha$. So a commitment of 1,088 bits, which is one block of SHAKE256, binds except with probability $kQ2^{-268}$, and two Keccak calls still suffice for two parties. [We estimate](../../code/commitments/stateless-sums-balance/counts.py) that each would take 32.9 kB with TurboSHAKE256, or 50.5 kB with SHAKE256. Theorem 4 covers neither version.

### G. State, prototypes and comparison

#### G.1 State

In all three constructions, every secret is a PRF output on the seed, a nonce taken from consensus data, and the request. In Constructions 2 and 3 the value is an input too, so another value gives an independent advert. A restored or cloned wallet therefore repeats its answer, and other requests get independent randomness. The exception is that Construction 3 reuses its pads within a roster and its ciphertexts within a pair, which Theorem 4(b) covers. A bare sum is stateless only if its inputs are fixed by the key and the session (A.1).

**Repeating exactly.** Constructions 1 and 2 need bit-exact samplers, named in the parameters. With equal randomness, one difference in rounding gives two preimages of the same target. That can expose the trapdoor, as [Lin, Tibouchi, Yu and Zhang](https://eprint.iacr.org/2024/1709) show for derandomized Falcon. The prover of Construction 3 works in exact arithmetic and has one free choice, the counter. It must make that choice by a rule that reads only the outputs of $ch_3$. Each named build must also be bit-exact, with a fixed rule, or else append 256 fresh bits to its name in every run and use a 256-bit $iv$ (Lemma F3).

**A party that only receives.** The nonce must be unique by consensus. A spend gives one, but we know of none for a party that only receives. If such a party reuses a nonce with the same value, the same advert appears in two bundles on chain, and links them. So our schemes are stateless for parties that spend. Would a fresh $\zeta$, carried by the request, extend Construction 3 to the others?

#### G.2 The lattice prototypes

**The edge.** [Our prototype](../../code/commitments/stateless-sums-balance/edge/README.md) runs C.1, with the sampler of Lemma C3 and an entropy coder, at all eight sets of C.5. Its samplers and Acc use double precision, so it does not meet condition (I) of Theorem 1.

In each set, all 200 edges of [a run](../../code/commitments/stateless-sums-balance/edge/runs.out) decoded correctly. The width of their noise is within 1% of what C.5 predicts by treating its terms as independent, and a message is 4 to 7 bytes longer than its count, on average. An end makes 3.5 to 9.7 passes in the sets with $t=1$. It makes 32 and 21 in those with $t=3$ and $t=4$, where all $t$ calls of a pass must succeed.

On one core of a Xeon 8375C, an edge message [takes](../../code/commitments/stateless-sums-balance/edge/runs_times.out) about 50 ms in the smaller 64-bit sets and 0.1 s in the larger, and deriving the key takes ten times as long or more. With a long payload, a message takes about 0.1 s at degree 2,048 and 0.6 s at degree 4,096, but 2 to 3.4 s at degree 256.

**Why the digests cover so much.** A deterministic party reuses its randomness whenever two situations hash alike. We left four inputs out of our edge's hashes, one at a time, and each omission allows [an attack](../../code/commitments/stateless-sums-balance/edge/rules.py).

- Without the encoding in $par$, two encodings under one seed reveal the input.
- Without the widths, two samplers whose widths are 1% apart give two short preimages of one target.
- Without $M$, two setup matrices give the trapdoor.
- Without the partner's digest in $H$, one answer by the partner to a malformed key reveals the input.

We ran these attacks in the smaller set of degree 2,048. None wins against the edge as specified.

**One-message balance.** [A second prototype](../../code/commitments/stateless-sums-balance/one-message-balance/balance.cpp) runs Construction 2 at both sets of D.5, with an ideal edge and an ideal early proof. Its samplers too use floating point. In [20 runs](../../code/commitments/stateless-sums-balance/one-message-balance/balance.out) for each set and each of four sizes of roster, every honest close is accepted and every altered one refused. So are closes that colluding parties make to fail a single test of Ver, for each norm bound, each canonical encoding and each rule on rosters.

An answer takes about 30 tries. On one core of a Xeon 8375C, [a try takes](../../code/commitments/stateless-sums-balance/one-message-balance/balance_times.out) 0.7 ms in the smaller set and 1.0 ms in the larger at $k=K=2$, and 5.9 and 7.1 ms at $k=K=16$. Verifying the whole close takes 1.7 and 2.4 ms in the first case, and 104 and 149 ms in the second. These times leave out the edges and the early proofs.

The prototype also shows why the layout rule of A.3 is needed. With that rule switched off in our verifier, a finisher takes honest answers, appends a summand $X$ that nothing tests, and creates $2^{62}$ units of value.

[A third program](../../code/commitments/stateless-sums-balance/one-message-balance/long_edge.py) runs the longer edge of D.1 over an ideal inner edge. Its noise has the predicted width, and it recovers every sum, also when we plant up to three wrapped coefficients.

#### G.3 Lean

[The Lean files](../../lean/commitments/stateless-sums-balance/README.md) check the following parts of the counting and the algebra, at this page's parameters for Constructions 2 and 3.

- *Sums and edges.* Lemma A1 is proved for adaptive adversaries, from the point where the shares are uniform and the edge is simulated. Lemma C1 and the identities of both sweeps in Theorem 1 are proved for $t=1$, and so is the uniformity of the pad when the entries of $x$ generate the ring.
- *Construction 2.* Lean checks Lemma D2 and bound (F), along with the primality of $N_g$, $q_1$ and $q_2$ and the bound $\delta\le 2^{-149}$, in both sets at $K=2$, 5 and 16. Theorem 2(a) is formalized for classical queries with the bound $2^{-148}+(q_H+K)/|\mathcal{C}|$, taking the openings of the early commitments as given. It holds for any nonempty set $\mathcal{C}$ of ternary challenges of weight $t_c$ that pass the spectral test. Lean exhibits 512 such challenges, and the size of our $\mathcal{C}$ comes from the samples of D.2.
- *Construction 3.* Lemmas F2 and F4 are formalized. Taking as given the values, pads and masks that a label fixes before any challenge is drawn, Lean bounds the probability that a wrong total passes by $Q2^{-128}$, for classical queries and with the verifier's counted in $Q$. The count that closes Theorem 4(b) is checked for one label, with an explicit simulator.

The hybrid arguments, non-malleability, the step from hashed labels to fixed pads, the lemmas of Sections B, C.2 and C.3, the bounds for quantum queries, the longer edge, the late proof and Section E are argued only on this page.

#### G.4 Other ways to balance

**Committed pads.** These are analyzed in Proposition 6 of [the page on masked sums](masked-sum-balance.md). Each party opens hashes of its pads in its proof, and the transaction either lists these hashes or gathers them under one digest. Balance needs only collision resistance and extraction. On that page the pads need state. Could pads that are keyed by the context do without it?

To let parties prove early, as ours do, the pads need a late proof of their own. [Our prototype of it](../../code/commitments/stateless-sums-balance/committed-pads/README.md) lists the hashes and uses [our BLAKE3 proof system](../short-proofs/blake3-leaf-proof.md). The advert is a 32-byte salted hash of the value. The circuit opens it and the $k-1$ listed hashes, adds the pads and hashes the statement. With the call for the simulation trapdoor, that makes 5, 14 and 26 hash calls at $k=2$, 8 and 16. For each $k$ we search for the hiding *shape*, or parameter set of that proof system, that gives the shortest proof with round errors of $2^{-128}$ and in which the prover hashes at most $2^{19}$ times. Each entry below is per party, at these three $k$. The fourth column counts the calls to verify the proof inside another.

| Trees | [kB](../../code/commitments/stateless-sums-balance/committed-pads/sizes.out) | [Proving, ms](../../code/commitments/stateless-sums-balance/committed-pads/pads_times.out) | Hash calls to verify | Verifying, ms |
| --- | --- | --- | --- | --- |
| Binary | 31.1; 34.6; 37.7 | 17.3; 21.2; 22.1 | 672; 727; 779 | 1.29; 1.32; 1.36 |
| Ternary | 33.3; 36.9; 40.0 | 17.2; 20.6; 22.1 | 582; 634; 683 | 1.25; 1.25; 1.33 |

The times are from the machine of F.4. [Eight times the hashing](../../code/commitments/stateless-sums-balance/committed-pads/budgets.out) shortens these proofs by 2.5 to 3.8 kB.

Construction 3 uses the same two flows. With Keccak its proof is 1.6 to 3.1 times smaller than the first row for $k\le 8$, though much harder to verify recursively. The proof systems explain much of the gap. Committed pads draw level with Construction 3 at $k=2$ under the proof of F.1, to within 0.4 kB. As $k$ grows they lose ground, because our layout for them spends a Keccak call on each listed hash. [Counting the calls](../../code/commitments/stateless-sums-balance/counts.py) puts committed pads at 64.7 kB for $k=8$ with SHAKE128 at degree 16, and Construction 3 at 20.0 kB. With TurboSHAKE128 the two figures are 29.5 and 11.2 kB.

**Lattice NIKE.** With NIKE there is no need for a KEM flow. A sum then takes 8 bytes per party for every $k$, and committed pads with listed hashes close in one flow. The cost lies in the keys.

A key of [Swoosh](https://eprint.iacr.org/2023/271) has 8,192 coefficients of 27 bytes, or 221 kB. It serves one role in the exchange, so parties without fixed roles publish two, or 442 kB. As its authors note, a Ring-LWE variant needs only one. At the same dimension and modulus that key also takes 221 kB, and rounding only 256 coefficients of the product keeps their bound on failures. That is the natural rival for our edge of degree 2,048, which has rank 1.

Against dishonest keys, Swoosh also needs a proof for each key that is extractable online. Its authors put a proof without online extraction at about 89 kB, and we count one such proof. The table, which [we compute](../../code/commitments/stateless-sums-balance/swoosh.py) from the sizes above, compares a party's whole upload, when each key serves one session. Construction 1 is set against Swoosh's keys and that proof. Construction 2 is set against the keys and the shorter late proof for committed pads, with the proof for the key left to the ideal early proof.

| Our edge | Swoosh keys | Construction 1 uploads less | Construction 2 uploads less |
| --- | --- | --- | --- |
| Smaller sets, degree 256 | two, 442 kB | up to $k=30$ | up to $k=5$ |
| Smaller sets, degree 256 | one, 221 kB | up to $k=16$ | never |
| Smaller sets, degree 2,048 | one, 221 kB | up to $k=16$ | up to $k=6$ |
| Larger sets, degrees 2,048 and 4,096 | one, 221 kB | up to $k=15$ | up to $k=3$ |

The smaller sets of degree 256 carry no concrete guarantee of hiding (C.5). The two sides are also at different levels of security. Swoosh's authors put its instance at 120 bits with the lattice estimator, and [the core-SVP estimate](../../conventions.md#lattices), which counts a single sieve call and sets our targets at 624 and 863, gives it a block size of 328. At the same modulus, which they sized for failures within $2^{120}$ queries, twice the dimension gives 858 and one key of 442 kB. Against that key, with the same proofs, the last row becomes $k=25$ and $k=6$. Reusing keys favors Swoosh, since the answer of Construction 2 is larger than the pads' late proof for every $k$ from 2 to 16.

**Two parties who take turns.** At $k=2$, each party learns the other's value from $V$ anyway. So one can send its opening under a KEM key from the other's advert, with a ciphertext of 0.8 to 1.6 kB, and the other can close alone. This is the star form on [the page on masked sums](masked-sum-balance.md). It too takes one message from each party, though it gives up non-malleability, and one message has to wait for the other. Ours can be sent at the same time.

**The barriers.** Theorem 1 of [the barriers for value commitments](value-commitment-barriers.md) says that hidden balance, over a public channel with known senders, implies key agreement. Accordingly, hiding in all our constructions rests on Module-LWE or a KEM. For one message, items 1, 4, 9, 13 and 14 of our Theorem 3 raise the requirement to encryption, and for sums to locks.

The other two barriers do not apply. Theorems 2a and 2b there bound the size of the group when the verifier reads only the sum of the commitments, and our verifiers read each one. Theorem 3 there bounds the length of a close. It needs the values to be hidden from attackers with bounded oracle queries but unlimited time. The commitments of Constructions 2 and 3 bind statistically and use no oracle to hide, so such an attacker opens them.
